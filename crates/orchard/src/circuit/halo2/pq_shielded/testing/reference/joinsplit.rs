//! Evaluate JoinSplit claims from hash preimages and public inputs.
//! Recompute note commitments and ownership independently of the circuit's assignments.
use super::Fp;
use crate::hardware_wallet::ONE_TIME_RIVK_DOMAIN;
use crate::pq_shielded::gadget::prf_expand::{INTERNAL_RIVK_DOMAIN, PSI_DOMAIN};
use crate::pq_shielded::ironwood_joinsplit::{
    BALANCE_ROW, FIELD_BYTES, NULLIFIER_ROW, PRIMARY_COLUMN, RecoveryPath,
    tests::layout::{BALANCE_COLUMN, ROOT_ROW, commitment_row, with_leaf},
    tree::ROOT_LIMBS,
};
use crate::{
    backend::{
        ff::{Field, FromUniformBytes, PrimeField},
        group::{Group, GroupEncoding},
        pasta_curves::{arithmetic::CurveExt, pallas},
        sinsemilla::CommitDomain,
    },
    constants::fixed_bases::{COMMIT_IVK_PERSONALIZATION, NOTE_COMMITMENT_PERSONALIZATION},
    keys::Scope,
    note::{PRF_EXPAND_PERSONALIZATION, ZIP2005_ORCHARD_QR_RCM_DOMAIN_SEPARATOR},
    spec::{extract_p, mod_r_p, prf_nf},
};
use alloc::{string::String, vec::Vec};

/// `PRF^expand`, from the whole preimage.
pub(in super::super::super) fn prf_expand(preimage: &[u8]) -> [u8; 64] {
    *blake2b_simd::Params::new()
        .personal(PRF_EXPAND_PERSONALIZATION)
        .hash(preimage)
        .as_array()
}

fn field(bytes: &[u8]) -> Result<Fp, String> {
    let bytes = bytes.try_into().expect("32 bytes");
    Option::from(Fp::from_repr(bytes)).ok_or_else(|| "a noncanonical field element".into())
}

fn point(bytes: &[u8]) -> Result<pallas::Point, String> {
    let bytes = bytes.try_into().expect("32 bytes");
    Option::from(pallas::Point::from_bytes(bytes)).ok_or_else(|| "an invalid point".into())
}

/// The low `count` bits of an encoding.
fn bits(bytes: &[u8], count: usize) -> impl Iterator<Item = bool> + '_ {
    (0..count).map(|i| bytes[i / 8] >> (i % 8) & 1 != 0)
}

/// The number of bits that a Sinsemilla message takes of a field element.
const FIELD_BITS: usize = 255;

/// The parts of a note, from the preimages of its `psi` and its `rcm`.
struct NoteParts<'a> {
    g_d: &'a [u8],
    pk_d: &'a [u8],
    value: u64,
    rho: &'a [u8],
    psi: &'a [u8],
}

impl<'a> NoteParts<'a> {
    fn new(calls: &'a [Vec<u8>; 2]) -> Result<Self, String> {
        let [psi_call, rcm_call] = calls;
        let (rseed, rest) = rcm_call.split_at(FIELD_BYTES);
        let (domain, rest) = rest.split_at(1);
        let (g_d, rest) = rest.split_at(FIELD_BYTES);
        let (pk_d, rest) = rest.split_at(FIELD_BYTES);
        let (value, rest) = rest.split_at(size_of::<u64>());
        let (rho, psi) = rest.split_at(FIELD_BYTES);
        if domain != [ZIP2005_ORCHARD_QR_RCM_DOMAIN_SEPARATOR]
            || *psi_call != [rseed, &[PSI_DOMAIN], rho].concat()
        {
            return Err("psi and rcm are not of one note".into());
        }
        Ok(Self {
            g_d,
            pk_d,
            value: u64::from_le_bytes(value.try_into().expect("8 bytes")),
            rho,
            psi,
        })
    }

    /// The note commitment, whose `psi` and `rcm` derive from the rest.
    fn commitment(&self, calls: &[Vec<u8>; 2]) -> Result<pallas::Point, String> {
        if field(self.psi)? != Fp::from_uniform_bytes(&prf_expand(&calls[0])) {
            return Err("psi does not derive from the seed".into());
        }
        let value = self.value.to_le_bytes();
        let message = bits(self.g_d, 256)
            .chain(bits(self.pk_d, 256))
            .chain(bits(&value, 64))
            .chain(bits(self.rho, FIELD_BITS))
            .chain(bits(self.psi, FIELD_BITS));
        let rcm = pallas::Scalar::from_uniform_bytes(&prf_expand(&calls[1]));
        let commitment = CommitDomain::new(NOTE_COMMITMENT_PERSONALIZATION).commit(message, &rcm);
        Option::from(commitment).ok_or_else(|| "an exceptional commitment".into())
    }
}

/// The value balance that the notes give, or none if a proof cannot state it.
fn balance(notes: &[[Vec<u8>; 2]], is_input: impl Fn(usize) -> bool) -> Result<i64, String> {
    let mut total = 0i128;
    for (index, calls) in notes.iter().enumerate() {
        let value = i128::from(NoteParts::new(calls)?.value);
        total += if is_input(index) { value } else { -value };
    }
    total
        .try_into()
        .map_err(|_| "the balance is out of range".into())
}

fn encode(balance: i64) -> Fp {
    let magnitude = Fp::from(balance.unsigned_abs());
    if balance < 0 { -magnitude } else { magnitude }
}

/// What a JoinSplit of `N` inputs and `M` outputs says.
pub(in super::super::super) struct ReferenceClaim<'a, const N: usize, const M: usize> {
    /// The preimage of the internal `rivk`, which has all the keys.
    pub(in super::super::super) internal_rivk: &'a [u8],
    /// The preimage of the one-time `rivk`, which has all the keys and what names it.
    pub(in super::super::super) one_time_rivk: &'a [u8],
    /// Whether the one-time key stands in the place of the internal one. Without it, either
    /// may.
    pub(in super::super::super) one_time: Option<bool>,
    /// The preimages of the `psi` and `rcm` of each input and then its output.
    pub(in super::super::super) notes: &'a [Vec<u8>],
    pub(in super::super::super) paths: &'a [RecoveryPath; N],
    /// The scope that each input names. Without them, an address under either is right.
    pub(in super::super::super) scopes: Option<&'a [Scope; N]>,
    pub(in super::super::super) instance: &'a [Vec<Fp>],
}

impl<const N: usize, const M: usize> ReferenceClaim<'_, N, M> {
    fn calls(&self) -> Vec<[Vec<u8>; 2]> {
        let (calls, rest) = self.notes.as_chunks::<2>();
        assert!(rest.is_empty() && calls.len() == N + M);
        calls.to_vec()
    }

    /// Whether the note at `index` of [`Self::calls`] is an input.
    fn is_input(index: usize) -> bool {
        index >= 2 * M || index.is_multiple_of(2)
    }

    /// The public balance of the notes. No cell exposes it. If there is none, the balance
    /// is zero and the proof has to be refused.
    pub(in super::super::super) fn balance(&self) -> Fp {
        balance(&self.calls(), Self::is_input).map_or(Fp::ZERO, encode)
    }

    /// Checks the claim of the JoinSplit, and returns `ak`, `nk` and `rivk_ext`, for the
    /// caller to check who may spend with them.
    pub(in super::super::super) fn holds(&self) -> Result<[u8; 3 * FIELD_BYTES], String> {
        let (rivk, rest) = self.internal_rivk.split_at(FIELD_BYTES);
        let (domain, ak_nk) = rest.split_at(1);
        if domain != [INTERNAL_RIVK_DOMAIN] {
            return Err("the internal rivk has another domain".into());
        }
        let (ak, nk) = ak_nk.split_at(FIELD_BYTES);
        field(ak)?;
        let nk_field = field(nk)?;
        let external: Option<pallas::Scalar> =
            pallas::Scalar::from_repr(rivk.try_into().expect("32 bytes")).into();
        let external = external.ok_or("a noncanonical rivk")?;
        let (one_time_keys, _suffix) = self.one_time_rivk.split_at(self.internal_rivk.len());
        if one_time_keys != [rivk, &[ONE_TIME_RIVK_DOMAIN], ak_nk].concat() {
            return Err("the one-time rivk is of other keys".into());
        }
        // The keys that an input which names the internal scope may be under.
        let second = [(self.internal_rivk, false), (self.one_time_rivk, true)]
            .into_iter()
            .filter(|(_, one_time)| self.one_time.is_none_or(|named| named == *one_time))
            .map(|(preimage, _)| {
                let rivk = pallas::Scalar::from_uniform_bytes(&prf_expand(preimage));
                (Scope::Internal, rivk)
            });
        let rivks = core::iter::once((Scope::External, external)).chain(second);
        let ivks = rivks.map(|(scope, rivk)| {
            let message = bits(ak, FIELD_BITS).chain(bits(nk, FIELD_BITS));
            let ivk = CommitDomain::new(COMMIT_IVK_PERSONALIZATION).short_commit(message, &rivk);
            let ivk = Option::<Fp>::from(ivk).filter(|ivk| *ivk != Fp::ZERO)?;
            Some((scope, ivk))
        });
        let ivks: Option<Vec<_>> = ivks.collect();
        let ivks = ivks.ok_or("a viewing key is zero")?;

        let primary = &self.instance[PRIMARY_COLUMN];
        let calls = self.calls();
        let mut inputs = 0;
        let mut outputs = 0;
        for (index, call) in calls.iter().enumerate() {
            let note = NoteParts::new(call)?;
            let commitment = note.commitment(call)?;
            let (g_d, pk_d) = (point(note.g_d)?, point(note.pk_d)?);
            if bool::from(g_d.is_identity()) {
                return Err("a diversified base is the identity".into());
            }
            let cmx = extract_p(&commitment);
            let rho = field(note.rho)?;
            if Self::is_input(index) {
                let named = self.scopes.map(|scopes| scopes[inputs]);
                let owned = (ivks.iter())
                    .filter(|(scope, _)| named.is_none_or(|named| named == *scope))
                    .any(|(_, ivk)| g_d * mod_r_p(*ivk) == pk_d);
                if !owned {
                    return Err(alloc::format!("input {inputs} is not the wallet's"));
                }
                // `K^Orchard`, by its definition.
                let k = pallas::Point::hash_to_curve("z.cash:Orchard")(b"K");
                let scalar = mod_r_p(prf_nf(nk_field, rho) + field(note.psi)?);
                let nullifier = extract_p(&(k * scalar + commitment));
                if primary[NULLIFIER_ROW + inputs] != nullifier {
                    return Err(alloc::format!("input {inputs} has another nullifier"));
                }
                let path = with_leaf(&self.paths[inputs], &cmx.to_repr(), note.rho);
                if note.value != 0
                    && path.root().limbs() != primary[ROOT_ROW..ROOT_ROW + ROOT_LIMBS]
                {
                    return Err(alloc::format!("input {inputs} is not in the tree"));
                }
                inputs += 1;
            } else {
                if primary[NULLIFIER_ROW + outputs] != rho {
                    return Err(alloc::format!("output {outputs} has another rho"));
                }
                if primary[commitment_row(N) + outputs] != cmx {
                    return Err(alloc::format!("output {outputs} has another commitment"));
                }
                outputs += 1;
            }
        }
        let balance = balance(&calls, Self::is_input)?;
        if self.instance[BALANCE_COLUMN][BALANCE_ROW] != encode(balance) {
            return Err("the public balance is not that of the notes".into());
        }
        Ok([ak, nk, rivk].concat().try_into().expect("96 bytes"))
    }
}
