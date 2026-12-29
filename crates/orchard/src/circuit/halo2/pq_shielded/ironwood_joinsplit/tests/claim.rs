//! JoinSplits that a test can make false in one place, and a native account of what a
//! JoinSplit claims.
//!
//! The account reads what the binary circuit hashes and the public inputs, and nothing that
//! the field circuit computes. It uses the crate's hashes and curve and none of its note or
//! key types, whose rules it states again.

use alloc::{string::String, vec::Vec};

use proptest::prelude::*;
use rand::{SeedableRng, rngs::StdRng};

use super::super::{
    BALANCE_COLUMN, BALANCE_ROW, FIELD_BYTES, INTERNAL_RIVK_DOMAIN, InputNote, LegacyLeaf,
    NULLIFIER_ROW, OutputNote, PRIMARY_COLUMN, ROOT_ROW, RecoveryAnchor, RecoveryPath,
    RecoveryTree, commitment_row, prf_expand::PSI_DOMAIN, tree::ROOT_LIMBS,
};
use crate::{
    Note, NoteVersion,
    backend::{
        ff::{Field, FromUniformBytes, PrimeField},
        group::{Curve, Group, GroupEncoding},
        halo2_proofs::circuit::Value,
        pasta_curves::{arithmetic::CurveExt, pallas},
        sinsemilla::CommitDomain,
    },
    constants::fixed_bases::{COMMIT_IVK_PERSONALIZATION, NOTE_COMMITMENT_PERSONALIZATION},
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{
        Nullifier, PRF_EXPAND_PERSONALIZATION, RandomSeed, Rho,
        ZIP2005_ORCHARD_QR_RCM_DOMAIN_SEPARATOR,
    },
    spec::{extract_p, mod_r_p, prf_nf},
    value::NoteValue,
};

type Fp = pallas::Base;

/// The most zatoshis that can exist.
const MAX_MONEY: u64 = 21_000_000 * 100_000_000;

/// The values that a JoinSplit starts from. An input without a value is a dummy.
#[derive(Clone, Debug)]
pub(in super::super::super) struct Shape {
    pub(in super::super::super) seed: u64,
    pub(in super::super::super) inputs: Vec<u64>,
    pub(in super::super::super) outputs: Vec<u64>,
}

fn arb_value() -> impl Strategy<Value = u64> {
    prop_oneof![
        4 => Just(0),
        1 => Just(1),
        1 => Just(MAX_MONEY),
        1 => Just(i64::MAX as u64),
        1 => Just(u64::MAX),
        3 => 2..=MAX_MONEY,
    ]
}

/// Any number of real inputs, and values at the edges of what the circuit takes.
pub(in super::super::super) fn arb_shape(
    inputs: usize,
    outputs: usize,
) -> impl Strategy<Value = Shape> {
    use proptest::collection::vec;
    (
        any::<u64>(),
        vec(arb_value(), inputs),
        vec(arb_value(), outputs),
    )
        .prop_map(|(seed, inputs, outputs)| Shape {
            seed,
            inputs,
            outputs,
        })
}

/// One thing to change in an honest JoinSplit. Each index is taken modulo the number of
/// notes, and each byte or level modulo the number of those.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in super::super::super) enum Edit {
    Nothing,
    /// The note of an input has one more or one less zatoshi than the one in the tree.
    InputValue(usize),
    /// The note of an input has another `rho`, and so another nullifier.
    InputRho(usize),
    /// The note of an input has another `rseed`.
    InputSeed(usize),
    /// The note of an input is at an address of another wallet, and is in the tree.
    InputOwner(usize),
    /// The input says that its address is under the other viewing key of the wallet.
    InputScope(usize),
    /// The path of an input starts elsewhere. The circuit is told the root that it leads to.
    Position(usize, u32),
    /// One sibling on the path of an input differs, and the circuit is told the root.
    Sibling(usize, usize),
    /// The same two, where the circuit is told that they still lead to the anchor.
    ForgedPosition(usize, u32),
    ForgedSibling(usize, usize),
    /// The note of an output has another `rho` than the nullifier at its index.
    OutputRho(usize),
    /// Two inputs spend one note. The statement permits it, and the checks around it do not.
    SameNote,
    /// Part of the viewing key, `ak`, `nk` or `rivk_ext`, is another wallet's.
    Key(usize),
    /// A public input is one more than the witness exposes, by column and row.
    Public(usize, usize),
}

/// A strategy for each kind of edit.
pub(in super::super::super) fn arb_edits() -> Vec<BoxedStrategy<Edit>> {
    let index = || 0..10usize;
    let bit = || (index(), 0..u32::BITS);
    let level = || (index(), 0..32usize);
    vec![
        Just(Edit::Nothing).boxed(),
        index().prop_map(Edit::InputValue).boxed(),
        index().prop_map(Edit::InputRho).boxed(),
        index().prop_map(Edit::InputSeed).boxed(),
        index().prop_map(Edit::InputOwner).boxed(),
        index().prop_map(Edit::InputScope).boxed(),
        bit().prop_map(|(i, bit)| Edit::Position(i, bit)).boxed(),
        level()
            .prop_map(|(i, level)| Edit::Sibling(i, level))
            .boxed(),
        bit()
            .prop_map(|(i, bit)| Edit::ForgedPosition(i, bit))
            .boxed(),
        level()
            .prop_map(|(i, level)| Edit::ForgedSibling(i, level))
            .boxed(),
        index().prop_map(Edit::OutputRho).boxed(),
        Just(Edit::SameNote).boxed(),
        (0..3usize).prop_map(Edit::Key).boxed(),
        (0..3usize, 0..16usize)
            .prop_map(|(column, row)| Edit::Public(column, row))
            .boxed(),
    ]
}

/// A JoinSplit with its private inputs.
pub(in super::super::super) struct Claim<const N: usize, const M: usize> {
    /// The keys that the circuit is told. The notes are at addresses of `Self::new`'s.
    pub(in super::super::super) fvk: FullViewingKey,
    pub(in super::super::super) notes: ([InputNote; N], [OutputNote; M]),
    pub(in super::super::super) anchor: RecoveryAnchor,
    /// The viewing key that each input says its address is under.
    pub(in super::super::super) scopes: [Scope; N],
    /// The paths that the binary circuit is given.
    pub(in super::super::super) paths: [RecoveryPath; N],
}

impl<const N: usize, const M: usize> Claim<N, M> {
    /// A JoinSplit of `shape` under `fvk`, with `edit` applied.
    pub(in super::super::super) fn new(fvk: &FullViewingKey, shape: &Shape, edit: Edit) -> Self {
        let mut rng = StdRng::seed_from_u64(shape.seed);
        let other = FullViewingKey::from(&SpendingKey::random(&mut rng));
        let at = |index: usize, wanted: usize| index == wanted % N;

        let mut spent: [(Note, Scope); N] = core::array::from_fn(|index| {
            let scope = [Scope::External, Scope::Internal][(shape.seed as usize + index) % 2];
            let owner = if matches!(edit, Edit::InputOwner(i) if at(index, i)) {
                &other
            } else {
                fvk
            };
            let recipient = owner.address(Diversifier::from_bytes([index as u8; 11]), scope);
            let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
            let value = NoteValue::from_raw(shape.inputs[index]);
            (
                Note::new(recipient, value, rho, NoteVersion::V3, &mut rng),
                scope,
            )
        });
        if edit == Edit::SameNote {
            spent[N - 1] = spent[0];
        }

        // Another wallet's note is first in the tree, and every note with a value follows.
        let (_, _, stranger) = Note::dummy(&mut rng, None, NoteVersion::V3);
        let leaves = core::iter::once(&stranger).chain(spent.iter().map(|(note, _)| note));
        let tree = RecoveryTree::build(leaves.map(LegacyLeaf::from)).expect("a tree of notes");
        let anchor = tree.anchor();
        let mut told: [RecoveryPath; N] = core::array::from_fn(|index| {
            let leaf = LegacyLeaf::from(&spent[index].0);
            if spent[index].0.value() == NoteValue::ZERO {
                RecoveryPath::dummy(leaf)
            } else {
                (tree.path(index as u32 + 1, leaf)).expect("the path of a leaf")
            }
        });

        for (index, (note, scope)) in spent.iter_mut().enumerate() {
            let parts = (note.value(), note.rho(), *note.rseed());
            let (value, rho, rseed) = match edit {
                Edit::InputValue(i) if at(index, i) => {
                    (NoteValue::from_raw(parts.0.inner() ^ 1), parts.1, parts.2)
                }
                Edit::InputRho(i) if at(index, i) => {
                    let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
                    (parts.0, rho, parts.2)
                }
                Edit::InputSeed(i) if at(index, i) => {
                    let mut rseed = *parts.2.as_bytes();
                    rseed[0] ^= 1;
                    let rseed = RandomSeed::from_bytes(rseed, &parts.1).expect("a seed");
                    (parts.0, parts.1, rseed)
                }
                _ => parts,
            };
            *note = Note::from_parts(note.recipient(), value, rho, rseed, NoteVersion::V3)
                .expect("a note");
            if matches!(edit, Edit::InputScope(i) if at(index, i)) {
                *scope = match scope {
                    Scope::External => Scope::Internal,
                    Scope::Internal => Scope::External,
                };
            }
            told[index].leaf = LegacyLeaf::from(&*note).encoded();
        }

        let mut paths = told.clone();
        match edit {
            Edit::Position(i, bit) | Edit::ForgedPosition(i, bit) => {
                turn(&mut paths[i % N], bit);
            }
            Edit::Sibling(i, level) | Edit::ForgedSibling(i, level) => {
                let sibling = &mut paths[i % N].siblings[level];
                let mut changed = sibling.unwrap_or_default();
                changed[0] ^= 1;
                *sibling = Some(changed);
            }
            _ => {}
        }
        // A circuit does not compare the root of an input without a value with the anchor,
        // so there is nothing to forge.
        let forges = |i: usize| spent[i % N].0.value() != NoteValue::ZERO;
        if !matches!(edit, Edit::ForgedPosition(i, _) | Edit::ForgedSibling(i, _) if forges(i)) {
            told = paths.clone();
        }

        let recipient = other.address(Diversifier::from_bytes([7; 11]), Scope::External);
        let outputs = core::array::from_fn(|index| {
            // What the input reveals under the keys that the circuit is told, which `Key`
            // changes below. The circuit then takes another `rho` for the output.
            let mut rho =
                Rho::from_nf_old(spent[index].0.nullifier(&edited_key(fvk, &other, edit)));
            if matches!(edit, Edit::OutputRho(i) if index == i % M) {
                rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
            }
            let value = NoteValue::from_raw(shape.outputs[index]);
            OutputNote::known(&Note::new(recipient, value, rho, NoteVersion::V3, &mut rng))
        });
        let scopes = spent.each_ref().map(|(_, scope)| *scope);
        let mut told = told.into_iter();
        let inputs = spent.map(|(note, scope)| InputNote {
            note: Value::known(note),
            g_d: Value::known(note.recipient().g_d().to_affine()),
            path: told.next(),
            scope: Value::known(scope),
        });
        Self {
            fvk: edited_key(fvk, &other, edit),
            notes: (inputs, outputs),
            anchor,
            scopes,
            paths,
        }
    }

    /// The public inputs of the JoinSplit before they follow the witness: the anchor, and
    /// zeros.
    pub(in super::super::super) fn instance(&self, sighash: &[Fp]) -> Vec<Vec<Fp>> {
        let mut primary = self.anchor.limbs().to_vec();
        primary.resize(commitment_row(N) + M, Fp::ZERO);
        alloc::vec![primary, sighash.to_vec(), alloc::vec![Fp::ZERO]]
    }
}

/// The notes of `claim` for a prover whose cells say something else. Each output takes the
/// `rho` that the public nullifier at its index gives. Each path starts from the leaf in
/// the cells, given as the commitment and the `rho`, so that the circuit is told the root
/// that it leads to. Returns none if the notes agree with the cells.
pub(in super::super::super) fn follow_cells<const N: usize, const M: usize>(
    claim: impl FnOnce() -> Claim<N, M>,
    instance: &[Vec<Fp>],
    leaves: &[[Fp; 2]; N],
) -> Option<([InputNote; N], [OutputNote; M])> {
    let nullifiers = &instance[PRIMARY_COLUMN][NULLIFIER_ROW..NULLIFIER_ROW + N];
    let claim = claim();
    let leaves = leaves.map(|[cmx, rho]| -> [u8; 2 * FIELD_BYTES] {
        let leaf = [cmx.to_repr(), rho.to_repr()].concat();
        leaf.try_into().expect("two field elements")
    });
    let (mut inputs, mut outputs) = claim.notes;
    let mut same = claim.paths.iter().map(|path| path.leaf).eq(leaves);
    for (output, nullifier) in outputs.iter().zip(nullifiers) {
        output
            .rho
            .map(|rho| same &= rho.to_bytes() == nullifier.to_repr());
    }
    if same {
        return None;
    }
    for (input, leaf) in inputs.iter_mut().zip(leaves) {
        input.path.as_mut().expect("a path").leaf = leaf;
    }
    for (output, nullifier) in outputs.iter_mut().zip(nullifiers) {
        let nullifier = Nullifier::from_bytes(&nullifier.to_repr()).expect("a nullifier");
        output.rho = Value::known(Rho::from_nf_old(nullifier));
    }
    Some((inputs, outputs))
}

/// Moves a path to a position that differs in one bit. A sibling on the left always exists.
fn turn(path: &mut RecoveryPath, bit: u32) {
    path.position ^= 1 << bit;
    let sibling = &mut path.siblings[bit as usize];
    *sibling = Some(sibling.unwrap_or_default());
}

fn edited_key(fvk: &FullViewingKey, other: &FullViewingKey, edit: Edit) -> FullViewingKey {
    match edit {
        Edit::Key(part) => mixed_key(fvk, other, part),
        _ => fvk.clone(),
    }
}

/// `fvk` with one part, `ak`, `nk` or `rivk_ext`, of another wallet.
pub(in super::super::super) fn mixed_key(
    fvk: &FullViewingKey,
    other: &FullViewingKey,
    part: usize,
) -> FullViewingKey {
    let mut keys = fvk.to_bytes();
    let part = part * FIELD_BYTES..(part + 1) * FIELD_BYTES;
    keys[part.clone()].copy_from_slice(&other.to_bytes()[part]);
    FullViewingKey::from_bytes(&keys).expect("a viewing key")
}

/// Applies [`Edit::Public`] to public inputs that follow a witness.
pub(in super::super::super) fn edit_public(edit: Edit, instance: &mut [Vec<Fp>]) {
    if let Edit::Public(column, row) = edit {
        let count = instance.len();
        let column = &mut instance[column % count];
        let count = column.len();
        column[row % count] += Fp::ONE;
    }
}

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
pub(in super::super::super) struct Told<'a, const N: usize, const M: usize> {
    /// The preimage of the internal `rivk`, which has all the keys.
    pub(in super::super::super) internal_rivk: &'a [u8],
    /// The preimages of the `psi` and `rcm` of each input and then its output.
    pub(in super::super::super) notes: &'a [Vec<u8>],
    pub(in super::super::super) paths: &'a [RecoveryPath; N],
    /// The scope that each input names. Without them, an address under either is right.
    pub(in super::super::super) scopes: Option<&'a [Scope; N]>,
    pub(in super::super::super) instance: &'a [Vec<Fp>],
}

impl<const N: usize, const M: usize> Told<'_, N, M> {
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
        let internal = pallas::Scalar::from_uniform_bytes(&prf_expand(self.internal_rivk));
        let ivks = [external, internal].map(|rivk| {
            let message = bits(ak, FIELD_BITS).chain(bits(nk, FIELD_BITS));
            let ivk = CommitDomain::new(COMMIT_IVK_PERSONALIZATION).short_commit(message, &rivk);
            Option::<Fp>::from(ivk).filter(|ivk| *ivk != Fp::ZERO)
        });
        let [Some(external), Some(internal)] = ivks else {
            return Err("a viewing key is zero".into());
        };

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
                let owned = [(Scope::External, external), (Scope::Internal, internal)]
                    .into_iter()
                    .filter(|(scope, _)| named.is_none_or(|named| named == *scope))
                    .any(|(_, ivk)| g_d * mod_r_p(ivk) == pk_d);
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
                let mut path = self.paths[inputs].clone();
                path.leaf[..FIELD_BYTES].copy_from_slice(&cmx.to_repr());
                path.leaf[FIELD_BYTES..].copy_from_slice(note.rho);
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
