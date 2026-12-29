//! The SaplingRecovery statement outside a circuit. The witnesses of both relations come
//! from it, and the tests compare it with the Sapling protocol's own code.

use alloc::vec::Vec;

use blake2b_simd::Params as Blake2bParams;
use blake2s_simd::Params as Blake2sParams;
use jubjub::{AffinePoint, ExtendedPoint, Fq, Fr};
use sapling::{
    constants::{
        CRH_IVK_PERSONALIZATION, GH_FIRST_BLOCK, KEY_DIVERSIFICATION_PERSONALIZATION,
        NOTE_COMMITMENT_RANDOMNESS_GENERATOR, NULLIFIER_POSITION_GENERATOR,
        PEDERSEN_HASH_CHUNKS_PER_GENERATOR, PEDERSEN_HASH_GENERATORS, PRF_NF_PERSONALIZATION,
        SPENDING_KEY_GENERATOR,
    },
    pedersen_hash::{Personalization, pedersen_hash},
};

use crate::backend::ff::{Field, PrimeField};
use crate::backend::group::Curve;
use crate::backend::halo2_gadgets::utilities::hinoki::{
    blake2b::binary::message_bits,
    edwards::{FIXED_WINDOW, FixedWindow, VARIABLE_WINDOW},
};
use crate::hardware_wallet::KEY_BYTES;
use crate::note::PRF_EXPAND_PERSONALIZATION;
use crate::once::OnceTable;

use super::super::{
    gadget::static_tree::{DEPTH, StaticPath},
    ironwood_joinsplit::{FIELD_BYTES, WORD_BYTES},
};

pub(super) const DIVERSIFIER_BYTES: usize = 11;
/// The lead byte of a note plaintext whose `rseed` field holds `rcm` itself.
pub(super) const BEFORE_ZIP_212: u8 = 0x01;
/// The lead byte of a note plaintext whose `rcm` is derived from its `rseed`.
pub(super) const AFTER_ZIP_212: u8 = 0x02;
/// The bits of `ivk`: `CRH^ivk` drops the last five bits of its hash.
pub(super) const IVK_BITS: usize = 251;
/// The bits of a scalar below the order of Jubjub's subgroup.
pub(super) const SCALAR_BITS: usize = Fr::NUM_BITS as usize;

// The inputs of `PRF^expand`.
pub(super) const ASK_DOMAIN: u8 = 0x00;
pub(super) const RCM_DOMAIN: u8 = 0x04;
pub(super) const ZIP32_CHILD_DOMAIN: u8 = 0x11;
pub(super) const ZIP32_ASK_DOMAIN: u8 = 0x13;

/// The personalization of `PRF^nfSaplingDummy`, which hashes what an input without a value
/// reveals in place of a nullifier.
///
/// Such an input proves no membership, and its `nk` is a witness. Under `PRF^nfSapling`,
/// one who can find discrete logarithms could give it the `nk`, the commitment and the
/// position of a note of another key, and reveal the nullifier of that note, which its
/// owner could then not recover.
pub(super) const DUMMY_NF_PERSONALIZATION: &[u8; 8] = b"ZcashDnf";

/// The digits of a scalar in the multiplication of a fixed base.
pub(super) const SCALAR_DIGITS: usize = SCALAR_BITS / FIXED_WINDOW;
/// The digits of `ivk` in the multiplication of a variable base.
pub(super) const IVK_DIGITS: usize = IVK_BITS.div_ceil(VARIABLE_WINDOW);
/// The digits of a position in the multiplication of a fixed base.
pub(super) const POSITION_DIGITS: usize = DEPTH.div_ceil(FIXED_WINDOW);
/// The bits that `NoteCommit^Sapling` hashes: six of personalization, the value and two
/// encoded points.
const COMMIT_BITS: usize = 6 + u64::BITS as usize + 2 * FIELD_BYTES * 8;
/// A digit of a Pedersen hash holds two chunks of three bits.
const CHUNK_BITS: usize = FIXED_WINDOW / 2;
const COMMIT_DIGITS: usize = COMMIT_BITS / FIXED_WINDOW;

/// `PRF^expand`.
fn prf_expand(key: &[u8; KEY_BYTES], input: &[u8]) -> [u8; 64] {
    let mut hash = Blake2bParams::new()
        .hash_length(64)
        .personal(PRF_EXPAND_PERSONALIZATION)
        .to_state();
    hash.update(key).update(input);
    *hash.finalize().as_array()
}

/// A personalized BLAKE2s-256 hash.
fn blake2s(personalization: &[u8; 8], parts: &[&[u8]]) -> [u8; FIELD_BYTES] {
    let mut hash = Blake2sParams::new()
        .hash_length(FIELD_BYTES)
        .personal(personalization)
        .to_state();
    for part in parts {
        hash.update(part);
    }
    *hash.finalize().as_array()
}

/// The words of a little-endian integer.
pub(super) fn words<const N: usize>(bytes: &[u8]) -> [u64; N] {
    core::array::from_fn(|word| u64::from_le_bytes(bytes.as_chunks::<WORD_BYTES>().0[word]))
}

/// The first `count` digits of `window` bits of a sequence of bits, least significant
/// first.
pub(super) fn digits(bits: impl IntoIterator<Item = bool>, window: usize, count: usize) -> Vec<u8> {
    let bits: Vec<bool> = bits.into_iter().collect();
    let digit = |bits: &[bool]| {
        (0..)
            .zip(bits)
            .map(|(bit, &set)| u8::from(set) << bit)
            .sum()
    };
    let mut digits: Vec<u8> = bits.chunks(window).map(digit).collect();
    digits.resize(count, 0);
    digits
}

/// The digits of a scalar in the multiplication of a fixed base.
pub(super) fn scalar_digits(scalar: &Fr) -> Vec<u8> {
    digits(message_bits(&scalar.to_repr()), FIXED_WINDOW, SCALAR_DIGITS)
}

/// How the spend authorizing key is derived.
#[derive(Clone)]
pub(super) enum SpendAuthority {
    /// From a spending key, as in § 4.2.2 of the protocol specification.
    SpendingKey([u8; KEY_BYTES]),
    /// By one hardened step of ZIP 32 from the parts of a parent's extended spending key.
    Zip32 {
        ask: Fr,
        nsk: Fr,
        ovk: [u8; KEY_BYTES],
        dk: [u8; KEY_BYTES],
        chain_code: [u8; KEY_BYTES],
        /// The index of the child, whose hardened bit is set.
        index: u32,
    },
    /// The key itself, from no secret. Only a statement within the pre-quantum spend limit
    /// takes it.
    Underived(Fr),
}

impl SpendAuthority {
    /// The output of `PRF^expand` that the derivation reduces, and the `ask` that it gives.
    pub(super) fn ask(&self) -> ([u8; 64], Fr) {
        match self {
            Self::SpendingKey(sk) => {
                let digest = prf_expand(sk, &[ASK_DOMAIN]);
                (digest, Fr::from_bytes_wide(&digest))
            }
            Self::Zip32 {
                ask,
                nsk,
                ovk,
                dk,
                chain_code,
                index,
            } => {
                let input = [
                    &[ZIP32_CHILD_DOMAIN][..],
                    &ask.to_repr(),
                    &nsk.to_repr(),
                    ovk,
                    dk,
                    &index.to_le_bytes(),
                ]
                .concat();
                let i = prf_expand(chain_code, &input);
                let i_l = i[..KEY_BYTES].try_into().expect("half of the output");
                let digest = prf_expand(&i_l, &[ZIP32_ASK_DOMAIN]);
                (digest, Fr::from_bytes_wide(&digest) + ask)
            }
            // The relation still derives a key, from a parent with this `ask` and zeros,
            // and does not use it.
            Self::Underived(ask) => {
                let parent = Self::Zip32 {
                    ask: *ask,
                    nsk: Fr::ZERO,
                    ovk: [0; KEY_BYTES],
                    dk: [0; KEY_BYTES],
                    chain_code: [0; KEY_BYTES],
                    index: 1 << 31,
                };
                (parent.ask().0, *ask)
            }
        }
    }

    /// `ak`, the key that validates a spend authorization.
    pub(super) fn ak(&self) -> AffinePoint {
        ExtendedPoint::from(SPENDING_KEY_GENERATOR * self.ask().1).to_affine()
    }
}

/// The private inputs for one Sapling note.
#[derive(Clone)]
pub(super) struct InputNote {
    /// A point whose multiple by the cofactor is the nullifier deriving key.
    pub(super) pre_nk: AffinePoint,
    pub(super) lead_byte: u8,
    pub(super) diversifier: [u8; DIVERSIFIER_BYTES],
    pub(super) value: u64,
    pub(super) rseed: [u8; KEY_BYTES],
    /// The path from the leaf of the note, which holds its ephemeral key, to the anchor.
    pub(super) path: StaticPath,
}

/// What the statement derives for one input.
#[derive(Clone)]
pub(super) struct Opened {
    pub(super) nk: AffinePoint,
    pub(super) ivk: Fr,
    pub(super) epk: AffinePoint,
    /// The shared secret of the key agreement.
    pub(super) secret: AffinePoint,
    /// The point that the hash of the diversifier encodes, whose multiple by the cofactor
    /// is the diversified base.
    pub(super) hashed: AffinePoint,
    pub(super) g_d: AffinePoint,
    pub(super) pk_d: AffinePoint,
    /// The integer that `rcm` reduces, in little-endian order.
    pub(super) rcm_integer: [u8; 64],
    pub(super) rcm: Fr,
    pub(super) cm: AffinePoint,
    /// The mixing Pedersen hash of the commitment and the position.
    pub(super) rho: AffinePoint,
    pub(super) nullifier: [u8; FIELD_BYTES],
}

impl InputNote {
    /// Open the note under the key that `ak` validates. `None` if its ephemeral key or the
    /// hash of its diversifier encodes no point, if its diversified base or `ivk` is zero,
    /// or if its `rcm` is no scalar. Neither the leaf nor the path is checked.
    pub(super) fn open(&self, ak: &AffinePoint) -> Option<Opened> {
        let cofactor = |point: AffinePoint| point.mul_by_cofactor().to_affine();
        let epk = AffinePoint::from_bytes(self.path.leaf.epk).into_option()?;
        let nk = cofactor(self.pre_nk);
        let mut ivk = blake2s(CRH_IVK_PERSONALIZATION, &[&ak.to_bytes(), &nk.to_bytes()]);
        ivk[FIELD_BYTES - 1] &= (1 << (IVK_BITS % 8)) - 1;
        let ivk = Fr::from_repr(ivk).into_option()?;
        let secret = cofactor((ExtendedPoint::from(epk) * ivk).to_affine());

        let hash = blake2s(
            KEY_DIVERSIFICATION_PERSONALIZATION,
            &[GH_FIRST_BLOCK, &self.diversifier],
        );
        let hashed = AffinePoint::from_bytes(hash).into_option()?;
        let g_d = cofactor(hashed);
        let pk_d = (ExtendedPoint::from(g_d) * ivk).to_affine();
        if bool::from(g_d.is_identity() | ivk.is_zero()) {
            return None;
        }

        let mut rcm_integer = [0; 64];
        let rcm = match self.lead_byte {
            BEFORE_ZIP_212 => {
                rcm_integer[..KEY_BYTES].copy_from_slice(&self.rseed);
                Fr::from_repr(self.rseed).into_option()?
            }
            AFTER_ZIP_212 => {
                rcm_integer = prf_expand(&self.rseed, &[RCM_DOMAIN]);
                Fr::from_bytes_wide(&rcm_integer)
            }
            _ => return None,
        };
        let contents = [
            &self.value.to_le_bytes()[..],
            &g_d.to_bytes(),
            &pk_d.to_bytes(),
        ]
        .concat();
        let hash = pedersen_hash(Personalization::NoteCommitment, message_bits(&contents));
        let cm = ExtendedPoint::from(hash + NOTE_COMMITMENT_RANDOMNESS_GENERATOR * rcm);
        let position = Fr::from(u64::from(self.path.position));
        let rho = (cm + NULLIFIER_POSITION_GENERATOR * position).to_affine();
        let personalization = if self.value == 0 {
            DUMMY_NF_PERSONALIZATION
        } else {
            PRF_NF_PERSONALIZATION
        };
        let nullifier = blake2s(personalization, &[&nk.to_bytes(), &rho.to_bytes()]);
        Some(Opened {
            nk,
            ivk,
            epk,
            secret,
            hashed,
            g_d,
            pk_d,
            rcm_integer,
            rcm,
            cm: cm.to_affine(),
            rho,
            nullifier,
        })
    }

    /// The digits of the fixed points of `NoteCommit^Sapling`: those of the Pedersen hash
    /// and then those of `rcm`.
    pub(super) fn commit_digits(&self, opened: &Opened) -> Vec<u8> {
        let contents = [
            &self.value.to_le_bytes()[..],
            &opened.g_d.to_bytes(),
            &opened.pk_d.to_bytes(),
        ]
        .concat();
        let personalization = Personalization::NoteCommitment.get_bits();
        let bits = personalization.into_iter().chain(message_bits(&contents));
        let mut digits = digits(bits, FIXED_WINDOW, COMMIT_DIGITS);
        digits.extend(scalar_digits(&opened.rcm));
        digits
    }
}

/// The constant `d` of Jubjub.
pub(super) fn edwards_d() -> Fq {
    -(Fq::from(10240) * Fq::from(10241).invert().expect("nonzero"))
}

/// The window whose digit `i` selects `points[i]`.
fn window(points: &mut [ExtendedPoint]) -> FixedWindow {
    let points: Vec<_> = jubjub::batch_normalize(points)
        .map(|point| (point.get_u(), point.get_v()))
        .collect();
    FixedWindow::new(edwards_d(), &points)
}

/// What `make` gives for each number below `count`, in order.
///
/// The windows of a base each take a few hundred conversions of a
/// coordinate to its limbs, and nothing of one another. They are made the
/// first time a circuit is synthesized, when nothing else of its key or
/// proof has begun, so they are made on several threads where there are
/// any. Those are threads of their own: [`Bases::get`] makes the windows
/// inside a cell, and a thread of the pool that waited there for the pool
/// could take up other work that asks for the cell, and wait for itself.
fn each<T: Send>(count: usize, make: impl Fn(usize) -> T + Sync) -> Vec<T> {
    #[cfg(feature = "multicore")]
    {
        use core::sync::atomic::{AtomicUsize, Ordering};

        const THREADS: usize = 8;
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
        let threads = threads.min(THREADS).min(count);
        if threads > 1 {
            let next = AtomicUsize::new(0);
            let take = || {
                let mut made = Vec::new();
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    if index >= count {
                        break made;
                    }
                    made.push((index, make(index)));
                }
            };
            let mut made: Vec<(usize, T)> = std::thread::scope(|scope| {
                let others: Vec<_> = (1..threads).map(|_| scope.spawn(take)).collect();
                let mut made = take();
                for other in others {
                    made.extend(other.join().expect("a window is made without a panic"));
                }
                made
            });
            made.sort_unstable_by_key(|&(index, _)| index);
            return made.into_iter().map(|(_, made)| made).collect();
        }
    }
    (0..count).map(make).collect()
}

/// The windows of the multiples of `base` by a scalar of `count` digits.
fn multiples(base: ExtendedPoint, count: usize) -> Vec<FixedWindow> {
    // The base of a digit is that of the digit before, times the number of
    // the points of a window.
    let next = |base: &ExtendedPoint| Some((0..FIXED_WINDOW).fold(*base, |base, _| base.double()));
    let bases: Vec<_> = core::iter::successors(Some(base), next)
        .take(count)
        .collect();
    each(count, |digit| {
        let mut points = Vec::with_capacity(1 << FIXED_WINDOW);
        let mut point = ExtendedPoint::identity();
        for _ in 0..1 << FIXED_WINDOW {
            points.push(point);
            point += bases[digit];
        }
        window(&mut points)
    })
}

/// The windows of a Pedersen hash of `count` digits, each of two chunks.
fn pedersen(count: usize) -> Vec<FixedWindow> {
    // A chunk's base is its generator's multiple by 16 for each chunk before it in its
    // segment.
    let bases: Vec<ExtendedPoint> = PEDERSEN_HASH_GENERATORS
        .iter()
        .flat_map(|generator| {
            let mut base = ExtendedPoint::from(*generator);
            (0..PEDERSEN_HASH_CHUNKS_PER_GENERATOR).map(move |_| {
                let chunk = base;
                for _ in 0..CHUNK_BITS + 1 {
                    base = base.double();
                }
                chunk
            })
        })
        .take(2 * count)
        .collect();
    // A chunk of bits `(a, b, c)` encodes `(1 + a + 2 b) (1 - 2 c)`.
    let term = |base: ExtendedPoint, chunk: usize| {
        let multiple = (0..=chunk & 3).fold(ExtendedPoint::identity(), |sum, _| sum + base);
        if chunk & 4 == 0 { multiple } else { -multiple }
    };
    let pairs = bases.as_chunks::<2>().0;
    each(pairs.len(), |pair| {
        let [first, second] = pairs[pair];
        let mut points: Vec<_> = (0..1 << FIXED_WINDOW)
            .map(|digit| term(first, digit & 7) + term(second, digit >> CHUNK_BITS))
            .collect();
        window(&mut points)
    })
}

/// The fixed points of the statement, as the windows of the sums that select them.
pub(super) struct Bases {
    /// `[ask] G`.
    pub(super) spend: Vec<FixedWindow>,
    /// `NoteCommit^Sapling`: the Pedersen hash, and then `[rcm] R`.
    pub(super) commit: Vec<FixedWindow>,
    /// `[pos] J`.
    pub(super) position: Vec<FixedWindow>,
}

impl Bases {
    /// The windows, which are built once.
    pub(super) fn get() -> &'static Self {
        static BASES: OnceTable<Bases> = OnceTable::new();
        BASES.get_or_init(|| {
            let mut commit = pedersen(COMMIT_DIGITS);
            commit.extend(multiples(
                NOTE_COMMITMENT_RANDOMNESS_GENERATOR.into(),
                SCALAR_DIGITS,
            ));
            Self {
                spend: multiples(SPENDING_KEY_GENERATOR.into(), SCALAR_DIGITS),
                commit,
                position: multiples(NULLIFIER_POSITION_GENERATOR.into(), POSITION_DIGITS),
            }
        })
    }
}
