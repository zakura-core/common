//! Private BitZ opening for the bit sumcheck over the fp64 extension.
//!
//! The data lanes check two integer column folds. Spare lanes check the
//! Pallas bridge under three fresh prime projections and the recomposition
//! of the two extension coordinates. All auxiliary leaves are affine in bits of
//! pads committed alongside the witness.

mod integer_folds;
mod prime_fingerprints;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    feature = "experimental-field"
))]
mod residue_avx2;

#[cfg(all(test, feature = "device-key"))]
pub(crate) use integer_folds::with_image_cache;

use alloc::{boxed::Box, vec, vec::Vec};
use core::num::NonZeroU32;
#[cfg(feature = "std")]
use std::time::Instant;

use ff::{Field, FromUniformBytes, PrimeField};
use pasta_curves::pallas::Base as Fp;

use self::{
    integer_folds::{
        POWERS, Powers, fold_claim, fold_claim_from_weights, integer_folds_prefix, row_images,
    },
    prime_fingerprints::Canonical,
};
use super::{
    ARITHMETIC_FOLDS, Exchange, F, FOLD_LANES, FOLD_LOG, Packed, Shape, SumClaimGf, Weights, beep,
    equality_table, gkr,
};
use crate::{
    fp64_field::{Fq2, MODULUS},
    multicore::prelude::*,
    proof::reductions::masked_pallas,
};

pub(crate) const LIMB_BITS: usize = 20;
pub(crate) const LIMBS: usize = 255_usize.div_ceil(LIMB_BITS);
pub(crate) const COLUMNS: usize = 2 * LIMBS - 1;

const WORD_BITS: usize = 128;
const COORDINATES: usize = ARITHMETIC_FOLDS;
const CONGRUENCES: usize = prime_fingerprints::COUNT + COORDINATES;
/// Bounds the quotient and the number of summands in each congruence.
/// Every exact integer check then has absolute residual below 2^90.
const QUOTIENT_BITS: usize = 24;
const QUOTIENT_LIMIT: u64 = 1 << QUOTIENT_BITS;
const QUOTIENT_BYTES: usize = QUOTIENT_BITS.div_ceil(8);

#[derive(Clone, Copy)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Layout {
    pub(crate) shape: Shape,
    first_bit: usize,
    pallas: masked_pallas::Layout,
    active_columns: usize,
    pub(crate) column_bits: usize,
}

impl Layout {
    pub(crate) fn new(
        mut shape: Shape,
        witness_bits: usize,
        pallas: masked_pallas::Layout,
        column_bits: usize,
        arithmetic_bits: Option<usize>,
    ) -> Option<Self> {
        // Keep the row count used for binary placement. A full witness grid
        // can leave too little space for the bridge pads. Widen it until the
        // pads and auxiliary lanes fit, recomputing the fold and round counts.
        let layout = loop {
            let active_columns =
                arithmetic_bits.map_or(shape.columns(), |bits| bits.div_ceil(shape.rows()).max(1));
            let layout = Self {
                shape,
                first_bit: witness_bits.next_multiple_of(WORD_BITS),
                pallas,
                active_columns,
                column_bits,
            };
            if shape.columns() >= CONGRUENCES && layout.end_word() <= 1 << shape.log_packed_len() {
                break layout;
            }
            shape = Shape::new(shape.log_rows(), shape.columns_log + 1)?;
        };
        let pallas_terms = COLUMNS * column_bits + pallas.words() * 256 + QUOTIENT_BITS;
        let fp64_terms = layout.folds() * layout.fold_bits()
            + layout.shape.log_bits() * 2 * WORD_BITS
            + COLUMNS * column_bits;
        let max_leaves = pallas_terms.max(fp64_terms) + QUOTIENT_BITS + 1;
        (layout.active_columns <= shape.columns()
            && column_bits > 0
            && column_bits <= 63
            && max_leaves <= 2 * shape.rows()
            && max_leaves < QUOTIENT_LIMIT as usize)
            .then_some(layout)
    }

    fn folds(self) -> usize {
        self.active_columns * COORDINATES
    }

    fn lane(self, index: usize) -> usize {
        let fold = index / self.active_columns;
        let column = index % self.active_columns;
        fold * self.shape.columns() + column
    }

    fn announcement_index(self, lane: usize) -> Option<usize> {
        let fold = lane / self.shape.columns();
        let column = lane % self.shape.columns();
        (fold < COORDINATES && column < self.active_columns)
            .then_some(fold * self.active_columns + column)
    }

    pub(crate) fn active_columns(self) -> usize {
        self.active_columns
    }

    pub(crate) fn first_bit(self) -> usize {
        self.first_bit
    }

    fn fold_bits(self) -> usize {
        u64::BITS as usize + self.shape.log_rows()
    }

    pub(super) fn integer_bytes(self) -> usize {
        // One masked fold per active column and coordinate, a Pallas
        // quotient, and one quotient per congruence.
        self.folds() * self.fold_bits().div_ceil(8) + (1 + CONGRUENCES) * QUOTIENT_BYTES
    }

    pub(crate) fn column_start(self) -> usize {
        self.first_bit + self.folds() * WORD_BITS
    }

    fn round_start(self) -> usize {
        (self.column_start() + COLUMNS * 64).next_multiple_of(WORD_BITS)
    }

    fn pallas_start(self) -> usize {
        self.round_start() + self.shape.log_bits() * 2 * WORD_BITS
    }

    fn quotient_start(self) -> usize {
        self.pallas_start() + self.pallas.words() * 256
    }

    pub(super) fn end_word(self) -> usize {
        (self.quotient_start() + (CONGRUENCES + 1) * 64).div_ceil(WORD_BITS)
    }

    pub(super) fn gkr_layout(self) -> gkr::MaskLayout {
        let arity = self.shape.columns_log + FOLD_LOG + self.shape.log_rows();
        gkr::MaskLayout::new(self.shape).with_tree(arity, 1)
    }

    pub(crate) fn pad_in_place(self, witness: &mut Packed) -> Option<PadMasks> {
        let start = self.first_bit / 64;
        let end = 2 * self.end_word();
        let tail = witness.words.get_mut(start..end)?;
        if tail.iter().any(|&word| word != 0) {
            return None;
        }
        let randomness = beep::random_fields(tail.len() / 2)?;
        for (slot, pad) in tail.as_chunks_mut::<2>().0.iter_mut().zip(randomness) {
            let bytes = pad.to_bytes();
            slot[0] = u64::from_le_bytes(bytes[..8].try_into().unwrap());
            slot[1] = u64::from_le_bytes(bytes[8..].try_into().unwrap());
        }
        let mut rounds = vec![[Fq2::ZERO; 2]; self.shape.log_bits()];
        let start = self.round_start() / 64;
        for (i, pad) in rounds.as_flattened_mut().iter_mut().enumerate() {
            let slot = &mut witness.words[start + 2 * i..][..2];
            loop {
                let bytes = core::array::from_fn(|j| slot[j / 8].to_le_bytes()[j % 8]);
                if let Some(value) = Fq2::from_bytes(&bytes) {
                    *pad = value;
                    break;
                }
                let bytes = beep::random_fields(1)?[0].to_bytes();
                for (word, bytes) in slot.iter_mut().zip(bytes.as_chunks::<8>().0) {
                    *word = u64::from_le_bytes(*bytes);
                }
            }
        }
        let random = beep::random_fields(self.pallas.words() * 4)?;
        let (chunks, _) = random.as_chunks::<4>();
        let mut arithmetic: Vec<_> = chunks
            .iter()
            .map(|chunk| {
                let mut entropy = [0; 64];
                for (block, field) in entropy.as_chunks_mut().0.iter_mut().zip(chunk) {
                    *block = field.to_bytes();
                }
                Fp::from_uniform_bytes(&entropy)
            })
            .collect();
        self.pallas.prepare(&mut arithmetic);
        let start = self.pallas_start() / 64;
        let (slots, _) = witness.words[start..].as_chunks_mut::<4>();
        for (slot, pad) in slots.iter_mut().zip(&arithmetic) {
            for (word, bytes) in slot.iter_mut().zip(pad.to_repr().as_chunks::<8>().0) {
                *word = u64::from_le_bytes(*bytes);
            }
        }
        Some(PadMasks { rounds, arithmetic })
    }
}

pub(crate) struct PadMasks {
    pub(crate) rounds: Vec<[Fq2; 2]>,
    pub(crate) arithmetic: Vec<Fp>,
}

pub(crate) struct Claim<'a> {
    pub(crate) rows: &'a [Vec<u128>; COORDINATES],
    /// The low-memory prover's row weights as the low and high factors of
    /// their equality table, in place of `rows`.
    pub(crate) row_factors: Option<(&'a [Fq2], &'a [Fq2])>,
    pub(crate) columns: &'a [Fq2],
    pub(crate) terminal: Fq2,
    pub(crate) round_weights: &'a [Fq2],
    pub(crate) bridge_weights: &'a [Fq2; COLUMNS],
    pub(crate) announced_columns: &'a [u64; COLUMNS],
    pub(crate) pallas_target: Fp,
    pub(crate) pallas_weights: &'a [Fp],
}

pub(super) struct Prover<'a> {
    pub(super) data: &'a Packed,
    pub(super) padded: &'a Packed,
    pub(super) masks: &'a [F],
}

struct Tree {
    lane: usize,
    factors: Vec<Factor>,
}

fn low_bits(bits: usize) -> u128 {
    (1u128 << bits) - 1
}

fn word(witness: &Packed, start: usize, bits: usize) -> u128 {
    let lo = u128::from(witness.words[start / 64]);
    let hi = if bits > 64 {
        u128::from(witness.words[start / 64 + 1])
    } else {
        0
    };
    (lo | (hi << 64)) & low_bits(bits)
}

fn negative_image(powers: &Powers, exponent: u128) -> F {
    powers.at(u128::MAX - exponent)
}

fn masked_quotient(
    exchange: &mut Exchange<'_>,
    start: usize,
    value: Option<(&Packed, u64)>,
) -> Option<u64> {
    let masked = exchange.integer(QUOTIENT_BYTES, || {
        let (witness, clear) = value.expect("prover quotient");
        u128::from(clear) ^ word(witness, start, QUOTIENT_BITS)
    })?;
    (masked < u128::from(QUOTIENT_LIMIT)).then_some(masked as u64)
}

/// The part of a congruence check that needs no transcript: the quotient of
/// the prover's sum and a factor for each term, after a place for the
/// factor of the target. Several checks prepare theirs at the same time.
struct PreparedCongruence<'a> {
    clear: Option<(&'a Packed, u64)>,
    factors: Vec<Factor>,
}

fn prepare_congruence<'a>(
    powers: &Powers,
    terms: &[(usize, u64)],
    target: u64,
    modulus: u64,
    witness: Option<&'a Packed>,
) -> Option<PreparedCongruence<'a>> {
    let clear = if let Some(w) = witness {
        let sum: u128 = terms
            .iter()
            .filter(|&&(bit, _)| w.bit(bit))
            .map(|&(_, coefficient)| u128::from(coefficient))
            .sum();
        if sum % u128::from(modulus) != u128::from(target) {
            return None;
        }
        Some((w, u64::try_from(sum / u128::from(modulus)).ok()?))
    } else {
        None
    };
    let mut factors = Vec::with_capacity(terms.len() + QUOTIENT_BITS + 1);
    factors.push(Factor::constant(F::ONE));
    if crate::binary_field::opt_f_enabled() {
        const CHUNK: usize = 64;
        let mut exps = [0u64; CHUNK];
        let mut imgs = [F::ZERO; CHUNK];
        for chunk in terms.chunks(CHUNK) {
            for (e, &(_, coeff)) in exps.iter_mut().zip(chunk) {
                *e = coeff;
            }
            powers.word_images_batch(&exps[..chunk.len()], &mut imgs[..chunk.len()]);
            for (&(bit, _), &img) in chunk.iter().zip(&imgs[..chunk.len()]) {
                factors.push(Factor::power(bit, img));
            }
        }
    } else {
        factors.extend(
            terms
                .iter()
                .map(|&(bit, coefficient)| Factor::power(bit, powers.word_image(coefficient))),
        );
    }
    Some(PreparedCongruence { clear, factors })
}

/// Encode a small-field congruence as one bounded integer product check.
/// The prover fixes the quotient with a precommitted XOR pad. The signed
/// integer check has magnitude far below the binary group's order.
fn congruence(
    exchange: &mut Exchange<'_>,
    powers: &Powers,
    prepared: PreparedCongruence<'_>,
    target: u64,
    modulus: u64,
    pad: usize,
) -> Option<Vec<Factor>> {
    let PreparedCongruence { clear, mut factors } = prepared;
    let masked = masked_quotient(exchange, pad, clear)?;
    factors[0] = Factor::constant(negative_image(
        powers,
        u128::from(target) + u128::from(modulus) * u128::from(masked),
    ));
    for i in 0..QUOTIENT_BITS {
        let exponent = u128::from(modulus) << i;
        let image = if (masked >> i) & 1 == 0 {
            negative_image(powers, exponent)
        } else {
            powers.at(exponent)
        };
        factors.push(Factor::power(pad + i, image));
    }
    Some(factors)
}

fn pallas_bridge(layout: Layout, claim: &Claim<'_>) -> (Vec<(usize, Canonical)>, Canonical) {
    let mut terms = Vec::with_capacity(COLUMNS * layout.column_bits + 256 * layout.pallas.words());
    let mut target = claim.pallas_target;
    let mut weight = Fp::ONE;
    let radix = Fp::from(1u64 << LIMB_BITS);
    for (i, &masked) in claim.announced_columns.iter().enumerate() {
        target -= weight * Fp::from(masked);
        let start = layout.column_start() + 64 * i;
        let mut coefficient = weight;
        for j in 0..layout.column_bits {
            let signed = if (masked >> j) & 1 == 0 {
                coefficient
            } else {
                -coefficient
            };
            terms.push((start + j, Canonical::new(signed)));
            coefficient = coefficient.double();
        }
        weight *= radix;
    }
    let modulus = Canonical::modulus();
    for (i, &pad_weight) in claim.pallas_weights.iter().enumerate() {
        if pad_weight == Fp::ZERO {
            continue;
        }
        let start = layout.pallas_start() + 256 * i;
        let mut coefficient = Canonical::new(-pad_weight);
        for j in 0..256 {
            terms.push((start + j, coefficient));
            coefficient = coefficient.double(modulus);
        }
    }
    (terms, Canonical::new(target))
}

fn fingerprint_bridge(
    exchange: &mut Exchange<'_>,
    layout: Layout,
    powers: &Powers,
    claim: &Claim<'_>,
    witness: Option<&Packed>,
) -> Option<Vec<Vec<Factor>>> {
    let (terms, target) = pallas_bridge(layout, claim);
    let quotient = if let Some(w) = witness {
        let mut sum = prime_fingerprints::Sum::default();
        for &(bit, coefficient) in &terms {
            if w.bit(bit) {
                sum.add(coefficient);
            }
        }
        Some((w, sum.quotient(target, terms.len() as u64)?))
    } else {
        None
    };
    let pad = layout.quotient_start();
    // Both the columns and this masked quotient are bound before sampling
    // the primes. A false equality has a single fixed integer residual.
    let announced = masked_quotient(exchange, pad, quotient)?;
    let modulus = Canonical::modulus();
    let primes = prime_fingerprints::sample(&mut exchange.transcript);
    // The residues and factors of a prime need nothing of the others. Only
    // the masked quotients go to the transcript, in the order of the primes.
    let prepare = |prime: prime_fingerprints::Prime| {
        let q = u128::from(prime.modulus);
        let p = u128::from(prime.residue(modulus));
        let rhs = ((u128::from(prime.residue(target)) + p * u128::from(announced)) % q) as u64;
        let mut residues: Vec<_> = terms
            .iter()
            .map(|&(bit, value)| (bit, prime.residue(value)))
            .collect();
        for j in 0..QUOTIENT_BITS {
            let residue = (p << j) % q;
            let coefficient = if (announced >> j) & 1 == 0 {
                (q - residue) % q
            } else {
                residue
            };
            residues.push((pad + j, coefficient as u64));
        }
        let prepared = prepare_congruence(powers, &residues, rhs, prime.modulus, witness);
        (prepared, rhs, prime.modulus)
    };
    // The verifier keeps to the calling thread.
    let prepared: Vec<_> = if witness.is_some() {
        primes.into_par_iter().map(prepare).collect()
    } else {
        primes.into_iter().map(prepare).collect()
    };
    prepared
        .into_iter()
        .enumerate()
        .map(|(i, (prepared, rhs, modulus))| {
            congruence(
                exchange,
                powers,
                prepared?,
                rhs,
                modulus,
                pad + 64 * (1 + i),
            )
        })
        .collect()
}

struct Fp64Equation {
    target: Fq2,
    terms: [Vec<(usize, u64)>; COORDINATES],
}

impl Fp64Equation {
    fn append(&mut self, bit: usize, width: usize, mut weight: Fq2, complemented: u128) {
        for offset in 0..width {
            let signed = if (complemented >> offset) & 1 == 0 {
                weight
            } else {
                Fq2::ZERO - weight
            };
            for (terms, coefficient) in self.terms.iter_mut().zip(signed.coordinates()) {
                if coefficient != 0 {
                    terms.push((bit + offset, coefficient as u64));
                }
            }
            weight = weight.double();
        }
    }
}

fn fp64_equation(layout: Layout, claim: &Claim<'_>, announced: &[u128]) -> Fp64Equation {
    let u = Fq2::from_coordinates([0, 1]);
    let columns = layout.active_columns;
    let mut equation = Fp64Equation {
        target: claim.terminal,
        terms: Default::default(),
    };
    for (i, &masked) in announced.iter().enumerate() {
        let col = claim.columns[i % columns];
        let weight = if i < columns { col } else { col * u };
        equation.target = equation.target - weight.scale(masked);
        equation.append(
            layout.first_bit + WORD_BITS * i,
            layout.fold_bits(),
            weight,
            masked,
        );
    }
    for (i, &weight) in claim.round_weights.iter().enumerate() {
        let start = layout.round_start() + WORD_BITS * i;
        equation.append(start, 64, weight, 0);
        equation.append(start + 64, 64, weight * u, 0);
    }
    for (i, (&weight, &masked)) in claim
        .bridge_weights
        .iter()
        .zip(claim.announced_columns)
        .enumerate()
    {
        equation.append(
            layout.column_start() + 64 * i,
            layout.column_bits,
            weight,
            masked.into(),
        );
    }
    equation
}

/// Canonical 4-word little-endian representation of a Pallas base field element.
#[inline(always)]
fn canonical_words(value: Fp) -> [u64; 4] {
    let bytes = value.to_repr();
    let words = bytes.as_chunks::<8>().0;
    core::array::from_fn(|i| u64::from_le_bytes(words[i]))
}

fn pallas_modulus_words() -> [u64; 4] {
    let mut prime = canonical_words(-Fp::ONE);
    // Pallas has an odd modulus, so this increment cannot carry.
    prime[0] += 1;
    prime
}

#[cfg(test)]
fn double_pallas_words(words: [u64; 4], modulus: [u64; 4]) -> ([u64; 4], bool) {
    let mut carry = 0u64;
    let doubled: [u64; 4] = words.map(|word| {
        let next = (word << 1) | carry;
        carry = word >> 63;
        next
    });
    debug_assert_eq!(carry, 0);
    let mut borrow = false;
    let reduced = core::array::from_fn(|i| {
        let (difference, first) = doubled[i].overflowing_sub(modulus[i]);
        let (difference, second) = difference.overflowing_sub(u64::from(borrow));
        borrow = first || second;
        difference
    });
    if borrow {
        (doubled, false)
    } else {
        (reduced, true)
    }
}

fn mul_pallas_low<const N: usize, const M: usize>(words: [u64; N], low: [u64; 2]) -> [u64; M] {
    assert_eq!(M, N + 2);
    let mut result = [0; M];
    for (i, word) in words.into_iter().map(u128::from).enumerate() {
        let a = word * u128::from(low[0]) + u128::from(result[i]);
        result[i] = a as u64;
        let b = word * u128::from(low[1]) + u128::from(result[i + 1]) + (a >> 64);
        result[i + 1] = b as u64;
        result[i + 2] = (b >> 64) as u64;
    }
    result
}

/// Return the 255 subtraction flags of the modular doubling chain.
///
/// For `p = 2^254 + t`, the flags in reverse order are the quotient of
/// `2^255 * x` by `p`. With `n = 2*x`, that quotient is
/// `n - ceil(n*t / p)`. The difference between dividing `n*t` by
/// `2^254` and dividing by `p` is below `2*t*t / 2^254`, which is less
/// than one. Write `n*t = q*2^254 + r`. The ceiling is `q + 1` when
/// `r > q*t`, and `q` otherwise.
fn pallas_doubling_flags(words: [u64; 4], modulus: [u64; 4]) -> [u64; 4] {
    const TOP_SHIFT: u32 = Fp::NUM_BITS - 1 - 3 * u64::BITS;
    const SPILL_SHIFT: u32 = u64::BITS - TOP_SHIFT;
    const TOP: u64 = 1 << TOP_SHIFT;
    debug_assert_eq!(modulus[3], TOP);
    debug_assert_eq!(modulus[2], 0);
    debug_assert!(modulus[1] < TOP);
    let mut carry = 0;
    let n = words.map(|word| {
        let shifted = (word << 1) | carry;
        carry = word >> 63;
        shifted
    });
    debug_assert_eq!(carry, 0);
    let low = [modulus[0], modulus[1]];
    let product: [u64; 6] = mul_pallas_low(n, low);
    let quotient = [
        (product[3] >> TOP_SHIFT) | (product[4] << SPILL_SHIFT),
        (product[4] >> TOP_SHIFT) | (product[5] << SPILL_SHIFT),
    ];
    debug_assert_eq!(product[5] >> TOP_SHIFT, 0);
    let remainder = [product[0], product[1], product[2], product[3] & (TOP - 1)];
    let limit: [u64; 4] = mul_pallas_low(quotient, low);
    let round_up = remainder.iter().rev().gt(limit.iter().rev());
    let (low, carry) = quotient[0].overflowing_add(u64::from(round_up));
    let delta = [low, quotient[1] + u64::from(carry), 0, 0];
    let mut borrow = false;
    let quotient: [u64; 4] = core::array::from_fn(|i| {
        let (word, first) = n[i].overflowing_sub(delta[i]);
        let (word, second) = word.overflowing_sub(u64::from(borrow));
        borrow = first || second;
        word
    });
    debug_assert!(!borrow);
    let reversed = [quotient[3], quotient[2], quotient[1], quotient[0]].map(u64::reverse_bits);
    [
        (reversed[0] >> 1) | (reversed[1] << 63),
        (reversed[1] >> 1) | (reversed[2] << 63),
        (reversed[2] >> 1) | (reversed[3] << 63),
        reversed[3] >> 1,
    ]
}

/// A 256-bit doubling chain `c_j = 2^j * (-pad_weight) mod p`, storing the
/// initial canonical element and the 1-bit `subtracted_p` flag for each step.
struct PallasChain {
    start: usize,
    base: Canonical,
    subtracted_p: [u64; 4],
}

struct PallasBridgeChains {
    column_terms: Vec<(usize, Canonical)>,
    chains: Vec<PallasChain>,
    target: Canonical,
}

/// Thresholds on `r` for reaching `q` and `2*q` after doubling.
///
/// The rows correspond to adding zero or `qp` to `2*r`.
fn residue_thresholds(q: u64, qp: u64) -> [[u64; 2]; 2] {
    [[q.div_ceil(2), q], [(q - qp).div_ceil(2), q - qp / 2]]
}

/// Return the residue and quotient of `2*r + sub_p*qp` modulo `q`.
/// The caller supplies the corresponding thresholds. The residue fits
/// in a word after subtracting zero, one, or two copies of `q`.
#[inline(always)]
fn step_residue_mod_q(
    r: u64,
    sub_p: usize,
    q: u64,
    qp: u64,
    [first, second]: [u64; 2],
) -> (u64, usize) {
    let q_sub = usize::from(r >= first) + usize::from(r >= second);
    let correction = qp & 0u64.wrapping_sub(sub_p as u64);
    let residue = r
        .wrapping_mul(2)
        .wrapping_add(correction)
        .wrapping_sub(q.wrapping_mul(q_sub as u64));
    (residue, q_sub)
}

fn pallas_bridge_chains_verifier(layout: Layout, claim: &Claim<'_>) -> PallasBridgeChains {
    let mut column_terms = Vec::with_capacity(COLUMNS * layout.column_bits);
    let mut target = claim.pallas_target;
    let mut weight = Fp::ONE;
    let radix = Fp::from(1u64 << LIMB_BITS);
    for (i, &masked) in claim.announced_columns.iter().enumerate() {
        target -= weight * Fp::from(masked);
        let start = layout.column_start() + 64 * i;
        let mut coefficient = weight;
        for j in 0..layout.column_bits {
            let signed = if (masked >> j) & 1 == 0 {
                coefficient
            } else {
                -coefficient
            };
            column_terms.push((start + j, Canonical::new(signed)));
            coefficient = coefficient.double();
        }
        weight *= radix;
    }
    let modulus_words = pallas_modulus_words();
    let mut chains = Vec::with_capacity(claim.pallas_weights.len());
    for (i, &pad_weight) in claim.pallas_weights.iter().enumerate() {
        if pad_weight == Fp::ZERO {
            continue;
        }
        let start = layout.pallas_start() + 256 * i;
        let neg_weight = -pad_weight;
        let base = Canonical::new(neg_weight);
        let subtracted_p = pallas_doubling_flags(canonical_words(neg_weight), modulus_words);
        chains.push(PallasChain {
            start,
            base,
            subtracted_p,
        });
    }
    PallasBridgeChains {
        column_terms,
        chains,
        target: Canonical::new(target),
    }
}

struct Fp64Chain {
    start: usize,
    initial: u64,
    complemented: u128,
}

struct Fp64Chains {
    fold_chains: [Vec<Fp64Chain>; COORDINATES],
    round_chains: [Vec<Fp64Chain>; COORDINATES],
    bridge_chains: [Vec<Fp64Chain>; COORDINATES],
    targets: [u64; COORDINATES],
}

fn build_fp64_chains(layout: Layout, claim: &Claim<'_>, announced: &[u128]) -> Fp64Chains {
    let u = Fq2::from_coordinates([0, 1]);
    let columns = layout.active_columns;
    let mut target = claim.terminal;
    let mut fold_chains: [Vec<Fp64Chain>; COORDINATES] = Default::default();
    let mut round_chains: [Vec<Fp64Chain>; COORDINATES] = Default::default();
    let mut bridge_chains: [Vec<Fp64Chain>; COORDINATES] = Default::default();

    for (i, &masked) in announced.iter().enumerate() {
        let col = claim.columns[i % columns];
        let weight = if i < columns { col } else { col * u };
        target = target - weight.scale(masked);
        let [c0, c1] = weight.coordinates().map(|v| v as u64);
        let start = layout.first_bit + WORD_BITS * i;
        if c0 != 0 {
            fold_chains[0].push(Fp64Chain {
                start,
                initial: c0,
                complemented: masked,
            });
        }
        if c1 != 0 {
            fold_chains[1].push(Fp64Chain {
                start,
                initial: c1,
                complemented: masked,
            });
        }
    }
    for (i, &weight) in claim.round_weights.iter().enumerate() {
        let start = layout.round_start() + WORD_BITS * i;
        let [c0, c1] = weight.coordinates().map(|v| v as u64);
        if c0 != 0 {
            round_chains[0].push(Fp64Chain {
                start,
                initial: c0,
                complemented: 0,
            });
        }
        if c1 != 0 {
            round_chains[1].push(Fp64Chain {
                start,
                initial: c1,
                complemented: 0,
            });
        }
        let wu = weight * u;
        let [u0, u1] = wu.coordinates().map(|v| v as u64);
        if u0 != 0 {
            round_chains[0].push(Fp64Chain {
                start: start + 64,
                initial: u0,
                complemented: 0,
            });
        }
        if u1 != 0 {
            round_chains[1].push(Fp64Chain {
                start: start + 64,
                initial: u1,
                complemented: 0,
            });
        }
    }
    for (i, (&weight, &masked)) in claim
        .bridge_weights
        .iter()
        .zip(claim.announced_columns)
        .enumerate()
    {
        let start = layout.column_start() + 64 * i;
        let [c0, c1] = weight.coordinates().map(|v| v as u64);
        if c0 != 0 {
            bridge_chains[0].push(Fp64Chain {
                start,
                initial: c0,
                complemented: masked.into(),
            });
        }
        if c1 != 0 {
            bridge_chains[1].push(Fp64Chain {
                start,
                initial: c1,
                complemented: masked.into(),
            });
        }
    }

    Fp64Chains {
        fold_chains,
        round_chains,
        bridge_chains,
        targets: target.coordinates().map(|v| v as u64),
    }
}

/// Fused single-core verifier path: reads transcript messages before GKR
/// without allocating `Vec<Factor>`, projects all fold, Pallas-fingerprint,
/// and fp64-equation doubling chains directly into sparse `padding` and
/// `target`, and computes the fold claim directly from integer weights without
/// materializing the full `row_images` tables.
fn reduce_verifier(
    exchange: &mut Exchange<'_>,
    layout: Layout,
    claim: &Claim<'_>,
) -> Option<SumClaimGf<'static>> {
    let powers = &*POWERS;
    let shape = layout.shape;
    let shape_rows = shape.rows();
    let columns = shape.columns();
    let active_columns = layout.active_columns;
    let fold_bits = layout.fold_bits();
    let width_bytes = fold_bits.div_ceil(8);

    let masked_folds = exchange.fixed_width_group(width_bytes, layout.folds(), |_, _| None)?;
    let mut announced = Vec::with_capacity(layout.folds());
    for bytes in masked_folds {
        let mut encoded = [0; size_of::<u128>()];
        encoded[..width_bytes].copy_from_slice(bytes);
        let masked = u128::from_le_bytes(encoded);
        if masked > low_bits(fold_bits) {
            return None;
        }
        announced.push(masked);
    }

    let pad = layout.quotient_start();
    let pallas_announced = masked_quotient(exchange, pad, None)?;
    let primes = prime_fingerprints::sample(&mut exchange.transcript);
    let mut prime_masked_quots = [0u64; prime_fingerprints::COUNT];
    for (i, slot) in prime_masked_quots.iter_mut().enumerate() {
        *slot = masked_quotient(exchange, pad + 64 * (1 + i), None)?;
    }
    let mut fp64_masked_quots = [0u64; COORDINATES];
    for (i, slot) in fp64_masked_quots.iter_mut().enumerate() {
        *slot = masked_quotient(
            exchange,
            pad + 64 * (1 + prime_fingerprints::COUNT + i),
            None,
        )?;
    }

    let point = exchange.challenge(shape.columns_log + FOLD_LOG)?;
    let root = equality_table(&point)
        .into_iter()
        .enumerate()
        .fold(F::ZERO, |sum, (i, weight)| {
            let value = layout
                .announcement_index(i)
                .map_or(F::ONE, |index| powers.at(announced[index]));
            sum + weight * value
        });
    let mut masks = gkr::transcript_masks::State::new(layout.gkr_layout(), None);
    let (data_point, branch, terminal) = gkr::reduce_witness_with_auxiliary(
        exchange,
        shape,
        active_columns,
        gkr::Images::Stored(&[]),
        None,
        point,
        gkr::transcript_masks::Affine::public(root),
        &mut masks,
        gkr::WitnessProducts::Reuse,
    )?;
    let (mut target, mask_weights) = masks.finish(exchange, terminal)?;
    let (lane_point, row_point) = data_point.split_at(shape.columns_log + FOLD_LOG);
    let lanes = equality_table(lane_point);
    let row_low = equality_table(row_point);
    let branches = [F::ONE + branch, branch];
    let mut padding = vec![F::ZERO; layout.end_word() * WORD_BITS - layout.first_bit];
    let first_bit = layout.first_bit;

    // 1. Fold trees: each fold i lives on lane `width + layout.lane(i)`.
    let n_fold_rows = fold_bits.min(shape_rows);
    for (i, &masked) in announced.iter().enumerate() {
        let scale = branches[1] * lanes[layout.lane(i)];
        let base_pad = layout.first_bit + WORD_BITS * i - first_bit;
        let mut j = 0;
        while j + 4 <= n_fold_rows {
            let imgs = core::array::from_fn::<_, 4, _>(|k| {
                let bit = j + k;
                let img = if (masked >> bit) & 1 == 0 {
                    powers.pow2_neg(bit)
                } else {
                    powers.pow2_pos(bit)
                };
                img + F::ONE
            });
            let rw = [row_low[j], row_low[j + 1], row_low[j + 2], row_low[j + 3]];
            let scaled = crate::binary_field::independent_products(rw, [scale; 4]);
            let contribs = crate::binary_field::independent_products(scaled, imgs);
            for k in 0..4 {
                padding[base_pad + j + k] += contribs[k];
            }
            j += 4;
        }
        while j < n_fold_rows {
            let img = if (masked >> j) & 1 == 0 {
                powers.pow2_neg(j)
            } else {
                powers.pow2_pos(j)
            };
            padding[base_pad + j] += (scale * row_low[j]) * (img + F::ONE);
            j += 1;
        }
    }

    // 2. Three Pallas prime fingerprint congruences, fused across all 3 primes.
    {
        let PallasBridgeChains {
            column_terms,
            chains,
            target: pallas_target,
        } = pallas_bridge_chains_verifier(layout, claim);
        let chain_terms = chains.len() * 256;
        let total_len = 1 + column_terms.len() + chain_terms + 2 * QUOTIENT_BITS;
        if total_len > 2 * shape_rows {
            return None;
        }
        let modulus = Canonical::modulus();
        let mut q64 = [0u64; prime_fingerprints::COUNT];
        let mut q_minus_p64 = [0u64; prime_fingerprints::COUNT];
        let mut q128 = [0u128; prime_fingerprints::COUNT];
        let mut p128 = [0u128; prime_fingerprints::COUNT];
        let mut scale_lo = [F::ZERO; prime_fingerprints::COUNT];
        let mut scale_hi = [F::ZERO; prime_fingerprints::COUNT];
        let mut step_consts = [[F::ONE; 6]; prime_fingerprints::COUNT];
        let mut thresholds = [[[0; 2]; 2]; prime_fingerprints::COUNT];
        for p_idx in 0..prime_fingerprints::COUNT {
            let prime = primes[p_idx];
            q64[p_idx] = prime.modulus;
            let p_mod_q = prime.residue(modulus);
            q_minus_p64[p_idx] = prime.modulus - p_mod_q;
            thresholds[p_idx] = residue_thresholds(prime.modulus, q_minus_p64[p_idx]);
            q128[p_idx] = u128::from(prime.modulus);
            p128[p_idx] = u128::from(p_mod_q);
            let qp128 = u128::from(q_minus_p64[p_idx]);
            let lane = COORDINATES * columns + p_idx;
            scale_lo[p_idx] = branches[0] * lanes[lane];
            scale_hi[p_idx] = branches[1] * lanes[lane];
            let rhs = ((u128::from(prime.residue(pallas_target))
                + p128[p_idx] * u128::from(pallas_announced))
                % q128[p_idx]) as u64;
            let const_val = negative_image(
                powers,
                u128::from(rhs) + q128[p_idx] * u128::from(prime_masked_quots[p_idx]),
            );
            target += (scale_lo[p_idx] * row_low[0]) * (const_val + F::ONE);
            step_consts[p_idx] = [
                F::ONE,
                powers.at(u128::MAX - q128[p_idx]),
                F::ONE,
                powers.at(qp128),
                powers.at(u128::MAX - p128[p_idx]),
                powers.at(u128::MAX - (q128[p_idx] + p128[p_idx])),
            ];
        }
        let scale_lo_sum = scale_lo[0] + scale_lo[1] + scale_lo[2];
        let scale_hi_sum = scale_hi[0] + scale_hi[1] + scale_hi[2];

        // 2a. Column terms, fused across all 3 primes.
        {
            const CHUNK: usize = 64;
            let mut exps = [[0u64; CHUNK]; prime_fingerprints::COUNT];
            let mut imgs = [[F::ZERO; CHUNK]; prime_fingerprints::COUNT];
            for (chunk_idx, chunk) in column_terms.chunks(CHUNK).enumerate() {
                let n = chunk.len();
                for p_idx in 0..prime_fingerprints::COUNT {
                    let prime = primes[p_idx];
                    for (i, &(_, value)) in chunk.iter().enumerate() {
                        exps[p_idx][i] = prime.residue(value);
                    }
                    powers.word_images_batch(&exps[p_idx][..n], &mut imgs[p_idx][..n]);
                }
                let base_pos = 1 + chunk_idx * CHUNK;
                for i in 0..n {
                    let pos = base_pos + i;
                    let (rw, sc, sc_sum) = if pos < shape_rows {
                        (row_low[pos], scale_lo, scale_lo_sum)
                    } else {
                        (row_low[pos - shape_rows], scale_hi, scale_hi_sum)
                    };
                    let mut ps = crate::binary_field::ProductSum::default();
                    ps.add(sc[0], imgs[0][i]);
                    ps.add(sc[1], imgs[1][i]);
                    ps.add(sc[2], imgs[2][i]);
                    padding[chunk[i].0 - first_bit] += rw * (ps.sum() + sc_sum);
                }
            }
        }

        // 2b. Pallas pad doubling chains, fused across all 3 primes.
        if !chains.is_empty() {
            const BATCH: usize = 8;
            const LANES: usize = BATCH * prime_fingerprints::COUNT;
            #[cfg(all(
                target_arch = "x86_64",
                target_feature = "avx2",
                feature = "experimental-field"
            ))]
            let avx2_steps: [_; prime_fingerprints::COUNT] =
                core::array::from_fn(|i| residue_avx2::Step::new(q64[i], q_minus_p64[i]));
            let chain_base_pos = 1 + column_terms.len();
            let mut r = [0u64; LANES];
            let mut img = [F::ZERO; LANES];
            let mut sq = [F::ZERO; LANES];
            let mut mult = [F::ONE; LANES];
            for (batch_idx, batch) in chains.chunks(BATCH).enumerate() {
                let b = batch.len();
                let active = b * prime_fingerprints::COUNT;
                let batch_pos = chain_base_pos + batch_idx * BATCH * 256;
                for p_idx in 0..prime_fingerprints::COUNT {
                    let prime = primes[p_idx];
                    for (k, chain) in batch.iter().enumerate() {
                        r[p_idx * b + k] = prime.residue(chain.base);
                    }
                }
                powers.word_images_batch(&r[..active], &mut img[..active]);
                let all_below = batch_pos + b * 256 <= shape_rows;
                let all_above = batch_pos >= shape_rows;
                #[cfg(all(
                    target_arch = "x86_64",
                    target_feature = "avx2",
                    feature = "experimental-field"
                ))]
                let flags = (b == BATCH).then(|| {
                    core::array::from_fn::<_, 4, _>(|limb| {
                        core::array::from_fn::<_, BATCH, _>(|k| batch[k].subtracted_p[limb])
                    })
                });
                for j in 0..256 {
                    let limb = j >> 6;
                    let bit = j & 63;
                    if (all_below || all_above) && b == BATCH {
                        let (sc, sc_sum, row_off) = if all_below {
                            (scale_lo, scale_lo_sum, batch_pos + j)
                        } else {
                            (scale_hi, scale_hi_sum, batch_pos - shape_rows + j)
                        };
                        let mut combined = [F::ZERO; BATCH];
                        let mut rw = [F::ZERO; BATCH];
                        for k in 0..BATCH {
                            let mut ps = crate::binary_field::ProductSum::default();
                            ps.add(sc[0], img[k]);
                            ps.add(sc[1], img[BATCH + k]);
                            ps.add(sc[2], img[2 * BATCH + k]);
                            combined[k] = ps.sum() + sc_sum;
                            rw[k] = row_low[row_off + k * 256];
                        }
                        let c0 = crate::binary_field::independent_products(
                            [rw[0], rw[1], rw[2], rw[3]],
                            [combined[0], combined[1], combined[2], combined[3]],
                        );
                        let c1 = crate::binary_field::independent_products(
                            [rw[4], rw[5], rw[6], rw[7]],
                            [combined[4], combined[5], combined[6], combined[7]],
                        );
                        for k in 0..4 {
                            padding[batch[k].start + j - first_bit] += c0[k];
                            padding[batch[4 + k].start + j - first_bit] += c1[k];
                        }
                    } else {
                        for (k, chain) in batch.iter().enumerate() {
                            let pos = batch_pos + k * 256 + j;
                            let (rw_v, sc, sc_sum) = if pos < shape_rows {
                                (row_low[pos], scale_lo, scale_lo_sum)
                            } else {
                                (row_low[pos - shape_rows], scale_hi, scale_hi_sum)
                            };
                            let mut ps = crate::binary_field::ProductSum::default();
                            ps.add(sc[0], img[k]);
                            ps.add(sc[1], img[b + k]);
                            ps.add(sc[2], img[2 * b + k]);
                            padding[chain.start + j - first_bit] += rw_v * (ps.sum() + sc_sum);
                        }
                    }
                    if j < 255 {
                        crate::binary_field::square_slice(&img[..active], &mut sq[..active]);
                        for p_idx in 0..prime_fingerprints::COUNT {
                            let q = q64[p_idx];
                            let qp = q_minus_p64[p_idx];
                            let consts = &step_consts[p_idx];
                            let base_lane = p_idx * b;
                            #[cfg(all(
                                target_arch = "x86_64",
                                target_feature = "avx2",
                                feature = "experimental-field"
                            ))]
                            if let Some(flags) = flags.as_ref() {
                                const WIDTH: usize = residue_avx2::WIDTH;
                                let (r, _) = r[base_lane..base_lane + b].as_chunks_mut::<WIDTH>();
                                let (mult, _) =
                                    mult[base_lane..base_lane + b].as_chunks_mut::<WIDTH>();
                                let (flags, _) = flags[limb].as_chunks::<WIDTH>();
                                for ((r, mult), flags) in r.iter_mut().zip(mult).zip(flags) {
                                    let indices = avx2_steps[p_idx].advance(r, flags, bit);
                                    for (out, index) in mult.iter_mut().zip(indices) {
                                        *out = consts[index as usize];
                                    }
                                }
                                continue;
                            }
                            for (k, chain) in batch.iter().enumerate() {
                                let idx = base_lane + k;
                                let sub_p = ((chain.subtracted_p[limb] >> bit) & 1) as usize;
                                let (next_r, q_sub) = step_residue_mod_q(
                                    r[idx],
                                    sub_p,
                                    q,
                                    qp,
                                    thresholds[p_idx][sub_p],
                                );
                                r[idx] = next_r;
                                mult[idx] = consts[sub_p * 3 + q_sub];
                            }
                        }
                        crate::binary_field::mul_slices(
                            &sq[..active],
                            &mult[..active],
                            &mut img[..active],
                        );
                    }
                }
            }
        }

        // 2c. Quotient pad terms + congruence quotient bits (48 terms per prime).
        {
            let q_base = 1 + column_terms.len() + chain_terms;
            for p_idx in 0..prime_fingerprints::COUNT {
                let q = q128[p_idx];
                let p = p128[p_idx];
                let mut exps = [0u64; QUOTIENT_BITS];
                let mut imgs = [F::ZERO; QUOTIENT_BITS];
                for (j, exp) in exps.iter_mut().enumerate() {
                    let residue = (p << j) % q;
                    *exp = if (pallas_announced >> j) & 1 == 0 {
                        (q - residue) % q
                    } else {
                        residue
                    } as u64;
                }
                powers.word_images_batch(&exps, &mut imgs);
                for (j, &img) in imgs.iter().enumerate() {
                    let pos = q_base + j;
                    let w = if pos < shape_rows {
                        scale_lo[p_idx] * row_low[pos]
                    } else {
                        scale_hi[p_idx] * row_low[pos - shape_rows]
                    };
                    padding[pad + j - first_bit] += w * (img + F::ONE);
                }
                let q_pad = pad + 64 * (1 + p_idx);
                let masked = prime_masked_quots[p_idx];
                for j in 0..QUOTIENT_BITS {
                    let exponent = q << j;
                    let img = if (masked >> j) & 1 == 0 {
                        negative_image(powers, exponent)
                    } else {
                        powers.at(exponent)
                    };
                    let pos = q_base + QUOTIENT_BITS + j;
                    let w = if pos < shape_rows {
                        scale_lo[p_idx] * row_low[pos]
                    } else {
                        scale_hi[p_idx] * row_low[pos - shape_rows]
                    };
                    padding[q_pad + j - first_bit] += w * (img + F::ONE);
                }
            }
        }
    }

    // 3. Two fp64 equation congruences, projected directly from doubling chains.
    {
        let Fp64Chains {
            fold_chains,
            round_chains,
            bridge_chains,
            targets,
        } = build_fp64_chains(layout, claim, &announced);
        let c_sub_mod = powers.neg_fp64_modulus();
        for coord in 0..COORDINATES {
            let n_fold = fold_chains[coord].len() * fold_bits;
            let n_round = round_chains[coord].len() * 64;
            let n_bridge = bridge_chains[coord].len() * layout.column_bits;
            let total_terms = n_fold + n_round + n_bridge;
            if 1 + total_terms + QUOTIENT_BITS > 2 * shape_rows {
                return None;
            }
            let lane = COORDINATES * columns + prime_fingerprints::COUNT + coord;
            let scale_lo = branches[0] * lanes[lane];
            let scale_hi = branches[1] * lanes[lane];
            let masked = fp64_masked_quots[coord];
            let const_val = negative_image(
                powers,
                u128::from(targets[coord]) + u128::from(MODULUS) * u128::from(masked),
            );
            target += (scale_lo * row_low[0]) * (const_val + F::ONE);

            let project_complemented = |chains: &[Fp64Chain],
                                        group_width: usize,
                                        base_pos: usize,
                                        padding: &mut [F]| {
                const BATCH: usize = 8;
                let mut c = [0u64; BATCH];
                let mut neg_c = [0u64; BATCH];
                let mut pos_img = [F::ZERO; BATCH];
                let mut neg_img = [F::ZERO; BATCH];
                let mut sq_pos = [F::ZERO; BATCH];
                let mut sq_neg = [F::ZERO; BATCH];
                let mut to_mul = [F::ZERO; BATCH];
                let mut mulled = [F::ZERO; BATCH];
                let mut sub_flags = [false; BATCH];
                let mut rw_buf = [F::ZERO; BATCH];
                let mut coeff_buf = [F::ZERO; BATCH];
                for (batch_idx, batch) in chains.chunks(BATCH).enumerate() {
                    let b = batch.len();
                    for (k, chain) in batch.iter().enumerate() {
                        c[k] = chain.initial;
                        neg_c[k] = MODULUS - chain.initial;
                    }
                    powers.word_images_batch(&c[..b], &mut pos_img[..b]);
                    powers.word_images_batch(&neg_c[..b], &mut neg_img[..b]);
                    let batch_pos = base_pos + batch_idx * BATCH * group_width;
                    let all_below = batch_pos + b * group_width <= shape_rows;
                    for j in 0..group_width {
                        if all_below {
                            for (k, chain) in batch.iter().enumerate() {
                                let comp = ((chain.complemented >> j) & 1) != 0;
                                coeff_buf[k] =
                                    (if comp { neg_img[k] } else { pos_img[k] }) + F::ONE;
                                rw_buf[k] = row_low[batch_pos + k * group_width + j];
                            }
                            crate::binary_field::mul_scalar_in_place(&mut rw_buf[..b], scale_lo);
                            crate::binary_field::mul_assign_slice(
                                &mut rw_buf[..b],
                                &coeff_buf[..b],
                            );
                            for (k, chain) in batch.iter().enumerate() {
                                padding[chain.start + j - first_bit] += rw_buf[k];
                            }
                        } else {
                            for (k, chain) in batch.iter().enumerate() {
                                let comp = ((chain.complemented >> j) & 1) != 0;
                                let img = if comp { neg_img[k] } else { pos_img[k] };
                                let pos = batch_pos + k * group_width + j;
                                let w = if pos < shape_rows {
                                    scale_lo * row_low[pos]
                                } else {
                                    scale_hi * row_low[pos - shape_rows]
                                };
                                padding[chain.start + j - first_bit] += w * (img + F::ONE);
                            }
                        }
                        if j + 1 < group_width {
                            crate::binary_field::square_slice(&pos_img[..b], &mut sq_pos[..b]);
                            crate::binary_field::square_slice(&neg_img[..b], &mut sq_neg[..b]);
                            for k in 0..b {
                                let (doubled, carry) = c[k].overflowing_add(c[k]);
                                let sub = carry | (doubled >= MODULUS);
                                c[k] = if sub {
                                    doubled.wrapping_sub(MODULUS)
                                } else {
                                    doubled
                                };
                                sub_flags[k] = sub;
                                to_mul[k] = if sub { sq_pos[k] } else { sq_neg[k] };
                            }
                            crate::binary_field::mul_scalar_into(
                                &to_mul[..b],
                                &mut mulled[..b],
                                c_sub_mod,
                            );
                            for k in 0..b {
                                let sub = sub_flags[k];
                                pos_img[k] = if sub { mulled[k] } else { sq_pos[k] };
                                neg_img[k] = if sub { sq_neg[k] } else { mulled[k] };
                            }
                        }
                    }
                }
            };

            project_complemented(&fold_chains[coord], fold_bits, 1, &mut padding);
            // Round chains have `complemented == 0`.
            {
                const BATCH: usize = 8;
                let mut c = [0u64; BATCH];
                let mut pos_img = [F::ZERO; BATCH];
                let mut sq = [F::ZERO; BATCH];
                let mut mult = [F::ONE; BATCH];
                let mut rw_buf = [F::ZERO; BATCH];
                let mut coeff_buf = [F::ZERO; BATCH];
                let base_pos = 1 + n_fold;
                for (batch_idx, batch) in round_chains[coord].chunks(BATCH).enumerate() {
                    let b = batch.len();
                    for (k, chain) in batch.iter().enumerate() {
                        c[k] = chain.initial;
                    }
                    powers.word_images_batch(&c[..b], &mut pos_img[..b]);
                    let batch_pos = base_pos + batch_idx * BATCH * 64;
                    let all_below = batch_pos + b * 64 <= shape_rows;
                    for j in 0..64 {
                        if all_below {
                            for k in 0..b {
                                coeff_buf[k] = pos_img[k] + F::ONE;
                                rw_buf[k] = row_low[batch_pos + k * 64 + j];
                            }
                            crate::binary_field::mul_scalar_in_place(&mut rw_buf[..b], scale_lo);
                            crate::binary_field::mul_assign_slice(
                                &mut rw_buf[..b],
                                &coeff_buf[..b],
                            );
                            for (k, chain) in batch.iter().enumerate() {
                                padding[chain.start + j - first_bit] += rw_buf[k];
                            }
                        } else {
                            for (k, chain) in batch.iter().enumerate() {
                                let pos = batch_pos + k * 64 + j;
                                let w = if pos < shape_rows {
                                    scale_lo * row_low[pos]
                                } else {
                                    scale_hi * row_low[pos - shape_rows]
                                };
                                padding[chain.start + j - first_bit] += w * (pos_img[k] + F::ONE);
                            }
                        }
                        if j < 63 {
                            crate::binary_field::square_slice(&pos_img[..b], &mut sq[..b]);
                            for k in 0..b {
                                let (doubled, carry) = c[k].overflowing_add(c[k]);
                                let sub = carry || doubled >= MODULUS;
                                c[k] = if sub {
                                    doubled.wrapping_sub(MODULUS)
                                } else {
                                    doubled
                                };
                                mult[k] = if sub { c_sub_mod } else { F::ONE };
                            }
                            crate::binary_field::mul_slices(
                                &sq[..b],
                                &mult[..b],
                                &mut pos_img[..b],
                            );
                        }
                    }
                }
            }
            project_complemented(
                &bridge_chains[coord],
                layout.column_bits,
                1 + n_fold + n_round,
                &mut padding,
            );

            // Congruence quotient bits for fp64 coord.
            let q_pad = pad + 64 * (1 + prime_fingerprints::COUNT + coord);
            for j in 0..QUOTIENT_BITS {
                let exponent = u128::from(MODULUS) << j;
                let img = if (masked >> j) & 1 == 0 {
                    negative_image(powers, exponent)
                } else {
                    powers.at(exponent)
                };
                let pos = 1 + total_terms + j;
                let w = if pos < shape_rows {
                    scale_lo * row_low[pos]
                } else {
                    scale_hi * row_low[pos - shape_rows]
                };
                padding[q_pad + j - first_bit] += w * (img + F::ONE);
            }
        }
    }

    let mut result = fold_claim_from_weights(
        shape,
        powers,
        claim.rows,
        &data_point,
        branches[0],
        Some(row_low),
        target,
    )?;
    let [(rows, columns)] = result.terms.as_mut_slice() else {
        unreachable!()
    };
    columns[active_columns..].fill(F::ZERO);
    {
        let mut bit = layout.first_bit;
        let mut remaining = padding.as_mut_slice();
        while !remaining.is_empty() {
            let col = bit / shape_rows;
            let row = bit % shape_rows;
            let len = (shape_rows - row).min(remaining.len());
            let (part, rest) = remaining.split_at_mut(len);
            let col_w = columns[col];
            if col_w != F::ZERO {
                if crate::binary_field::opt_f_enabled() {
                    const CHUNK: usize = 256;
                    let mut tmp = [F::ZERO; CHUNK];
                    for (p, r) in part
                        .chunks_mut(CHUNK)
                        .zip(rows[row..row + len].chunks(CHUNK))
                    {
                        let n = p.len();
                        crate::binary_field::mul_add_scalar_into(p, r, &mut tmp[..n], col_w);
                        p.copy_from_slice(&tmp[..n]);
                    }
                } else {
                    for (weight, &r) in part.iter_mut().zip(&rows[row..row + len]) {
                        *weight += r * col_w;
                    }
                }
            }
            remaining = rest;
            bit += len;
        }
    }
    result
        .terms
        .extend(padding_terms(shape, layout.first_bit, &padding));
    result.mask_weights = mask_weights;
    Some(result)
}

pub(super) fn reduce(
    exchange: &mut Exchange<'_>,
    layout: Layout,
    claim: &Claim<'_>,
    prover: Option<Prover<'_>>,
) -> Option<SumClaimGf<'static>> {
    if prover.is_none() {
        return reduce_verifier(exchange, layout, claim);
    }
    // The verifier runs this too, and must not need a clock.
    #[cfg(feature = "std")]
    let timing = prover.is_some() && std::env::var_os("HALO2_BITZ_OPENING_TIMINGS").is_some();
    #[cfg(feature = "std")]
    let now = || timing.then(Instant::now);
    #[cfg(feature = "std")]
    let start = now();
    let powers = &*POWERS;
    let shape = layout.shape;
    let columns = shape.columns();
    let active_columns = layout.active_columns;
    let width = columns * FOLD_LANES;
    let (folds, row_factors) = match (claim.row_factors, prover.as_ref()) {
        (Some(factors), Some(p)) => (
            Some(integer_folds::factored_folds(
                p.data,
                shape,
                factors,
                active_columns,
            )),
            Some(factors),
        ),
        _ => (
            prover
                .as_ref()
                .map(|p| integer_folds_prefix(p.data, shape, claim.rows, active_columns)),
            None,
        ),
    };
    // Only the low-memory prover passes row factors, so the verifier never
    // takes a low-memory branch.
    let lowmem = row_factors.is_some();
    let padded = prover.as_ref().map(|p| p.padded);
    let mut announced = Vec::with_capacity(layout.folds());
    let mut trees = Vec::with_capacity(layout.folds() + 2 * CONGRUENCES);
    let bits = layout.fold_bits();
    let width_bytes = bits.div_ceil(8);
    let masked_folds = exchange.fixed_width_group(width_bytes, layout.folds(), |i, dst| {
        let start = layout.first_bit + WORD_BITS * i;
        let masked = folds.as_ref().unwrap()[i % active_columns][i / active_columns]
            ^ word(padded.unwrap(), start, bits);
        if masked > low_bits(bits) {
            return None;
        }
        dst.copy_from_slice(&masked.to_le_bytes()[..width_bytes]);
        Some(())
    })?;
    for (i, bytes) in masked_folds.enumerate() {
        let start = layout.first_bit + WORD_BITS * i;
        let mut encoded = [0; size_of::<u128>()];
        encoded[..width_bytes].copy_from_slice(bytes);
        let masked = u128::from_le_bytes(encoded);
        if masked > low_bits(bits) {
            return None;
        }
        announced.push(masked);
        let factors = (0..bits)
            .map(|j| {
                let exponent = 1u128 << j;
                let image = if (masked >> j) & 1 == 0 {
                    negative_image(powers, exponent)
                } else {
                    powers.at(exponent)
                };
                Factor::power(start + j, image)
            })
            .collect();
        trees.push(Tree {
            lane: width + layout.lane(i),
            factors,
        });
    }
    #[cfg(feature = "std")]
    let folded = now();
    // The fp64 equation needs nothing of the fingerprints, so the prover
    // prepares its two checks beside them.
    let prepare_equation = || {
        let equation = fp64_equation(layout, claim, &announced);
        let targets = equation.target.coordinates().map(|target| target as u64);
        let prepared = core::array::from_fn::<_, COORDINATES, _>(|i| {
            prepare_congruence(powers, &equation.terms[i], targets[i], MODULUS, padded)
        });
        (prepared, targets)
    };
    let (checks, (equation, targets)) = if prover.is_some() {
        crate::multicore::join(
            || fingerprint_bridge(exchange, layout, powers, claim, padded),
            prepare_equation,
        )
    } else {
        let checks = fingerprint_bridge(exchange, layout, powers, claim, padded);
        (checks, prepare_equation())
    };
    let mut checks = checks?;
    for (i, (prepared, target)) in equation.into_iter().zip(targets).enumerate() {
        let start = layout.quotient_start() + 64 * (1 + prime_fingerprints::COUNT + i);
        checks.push(congruence(
            exchange, powers, prepared?, target, MODULUS, start,
        )?);
    }
    // The third data lane has unit images. Use five of its columns for
    // the congruences, with both branches available for long checks.
    for (i, mut factors) in checks.into_iter().enumerate() {
        if factors.len() > 2 * shape.rows() {
            return None;
        }
        let lane = COORDINATES * columns + i;
        if factors.len() > shape.rows() {
            let tail = factors.split_off(shape.rows());
            trees.push(Tree {
                lane: width + lane,
                factors: tail,
            });
        }
        trees.push(Tree { lane, factors });
    }
    #[cfg(feature = "std")]
    let prepared = now();
    let stored;
    let computed;
    let images = match row_factors {
        Some(factors) => {
            let cache = integer_folds::ImageCache::new(powers, factors, shape.rows());
            computed = move |fold: usize, row: usize| cache.image(powers, factors, fold, row);
            gkr::Images::Computed(2, &computed)
        }
        None => {
            stored = row_images(powers, claim.rows);
            #[cfg(feature = "hinoki-trace")]
            if let Some(p) = &prover {
                use crate::trace::{fields, numbers};
                let f = "run/forest";
                numbers(
                    f,
                    &[
                        shape.log_rows(),
                        shape.columns_log,
                        active_columns,
                        stored.len(),
                    ],
                );
                for rows in &stored {
                    fields(f, rows);
                }
                numbers(f, &[trees.len()]);
                for tree in &trees {
                    numbers(f, &[tree.lane, tree.factors.len()]);
                    let leaves: Vec<_> = tree.factors.iter().map(|&x| x.value(p.padded)).collect();
                    fields(f, &leaves);
                }
            }
            gkr::Images::Stored(&stored)
        }
    };
    let point = exchange.challenge(shape.columns_log + FOLD_LOG)?;
    let root = equality_table(&point)
        .into_iter()
        .enumerate()
        .fold(F::ZERO, |sum, (i, weight)| {
            let value = layout
                .announcement_index(i)
                .map_or(F::ONE, |index| powers.at(announced[index]));
            sum + weight * value
        });
    let sources: Vec<Box<dyn Fn(usize) -> F + Sync + '_>> = match (&prover, lowmem) {
        (Some(p), true) => trees
            .iter()
            .map(|tree| {
                let padded = p.padded;
                Box::new(move |i: usize| tree.factors[i].value(padded))
                    as Box<dyn Fn(usize) -> F + Sync>
            })
            .collect(),
        _ => Vec::new(),
    };
    let aux = prover.as_ref().map(|p| {
        let trees = trees
            .iter()
            .enumerate()
            .map(|(i, tree)| {
                if lowmem {
                    return gkr::AuxiliaryTree::lazy(tree.lane, tree.factors.len(), &*sources[i]);
                }
                let leaves = tree
                    .factors
                    .iter()
                    .map(|&factor| factor.value(p.padded))
                    .collect();
                gkr::AuxiliaryTree::new(tree.lane, leaves)
            })
            .collect();
        (p.data, trees)
    });
    let mut masks =
        gkr::transcript_masks::State::new(layout.gkr_layout(), prover.as_ref().map(|p| p.masks));
    let (data_point, branch, terminal) = gkr::reduce_witness_with_auxiliary(
        exchange,
        shape,
        active_columns,
        images,
        aux,
        point,
        gkr::transcript_masks::Affine::public(root),
        &mut masks,
        if lowmem {
            gkr::WitnessProducts::Stream
        } else {
            gkr::WitnessProducts::Reuse
        },
    )?;
    let (mut target, mask_weights) = masks.finish(exchange, terminal)?;
    drop(sources);
    let (lane_point, row_point) = data_point.split_at(shape.columns_log + FOLD_LOG);
    let lanes = equality_table(lane_point);
    // The low-memory prover keeps the row weights as two factors.
    let (row_low, row_high, row_split) = if lowmem {
        integer_folds::split_equality(row_point)
    } else {
        (equality_table(row_point), Vec::new(), 0)
    };
    let row_weight = |i: usize| {
        if lowmem {
            row_low[i & (row_low.len() - 1)] * row_high[i >> row_split]
        } else {
            row_low[i]
        }
    };
    let branches = [F::ONE + branch, branch];
    let mut padding = vec![F::ZERO; layout.end_word() * WORD_BITS - layout.first_bit];
    for tree in trees {
        let scale = branches[tree.lane / width] * lanes[tree.lane % width];
        let rows = if lowmem {
            tree.factors.len()
        } else {
            row_low.len()
        };
        for (i, factor) in tree.factors.into_iter().enumerate().take(rows) {
            target += project_factor(
                factor,
                scale * row_weight(i),
                layout.first_bit,
                &mut padding,
            );
        }
    }
    drop(row_low);
    let mut result = fold_claim(shape, images, &data_point, target)?;
    let [(rows, columns)] = result.terms.as_mut_slice() else {
        unreachable!()
    };
    columns[active_columns..].fill(F::ZERO);
    if crate::binary_field::opt_f_enabled() {
        crate::binary_field::mul_scalar_in_place(rows, branches[0]);
    } else {
        rows.iter_mut().for_each(|row| *row *= branches[0]);
    }
    // The data forest sees zeroes at pad addresses. Remove its weights
    // there before opening the actual padded witness.
    for (offset, weight) in padding.iter_mut().enumerate() {
        let bit = layout.first_bit + offset;
        *weight += rows[bit % shape.rows()] * columns[bit / shape.rows()];
    }
    if lowmem {
        result.sparse = (layout.first_bit, padding);
    } else {
        result
            .terms
            .extend(padding_terms(shape, layout.first_bit, &padding));
    }
    result.mask_weights = mask_weights;
    #[cfg(feature = "std")]
    if let (Some(start), Some(folded), Some(prepared)) = (start, folded, prepared) {
        eprintln!(
            "fp64_opening folds_ms={:.3} fingerprints_ms={:.3} gkr_ms={:.3}",
            (folded - start).as_secs_f64() * 1e3,
            (prepared - folded).as_secs_f64() * 1e3,
            prepared.elapsed().as_secs_f64() * 1e3,
        );
    }
    Some(result)
}

#[derive(Clone, Copy)]
struct Factor {
    // Constants have no address. A bit factor is one plus its coefficient
    // times the bit at this nonzero, one-based address.
    address: Option<NonZeroU32>,
    coefficient: [u8; 16],
}

impl Factor {
    const fn constant(value: F) -> Self {
        Self {
            address: None,
            coefficient: value.bits().to_le_bytes(),
        }
    }

    fn power(bit: usize, selected: F) -> Self {
        let address = u32::try_from(bit + 1).expect("BitZ witness addresses fit u32");
        Self {
            address: NonZeroU32::new(address),
            coefficient: (selected + F::ONE).to_bytes(),
        }
    }

    fn value(self, witness: &Packed) -> F {
        let coefficient = F::from_bytes(self.coefficient);
        match self.address {
            Some(bit) if witness.bit((bit.get() - 1) as usize) => F::ONE + coefficient,
            Some(_) => F::ONE,
            None => coefficient,
        }
    }
}

fn project_factor(factor: Factor, weight: F, start: usize, weights: &mut [F]) -> F {
    let coefficient = F::from_bytes(factor.coefficient);
    match factor.address {
        Some(bit) => {
            if coefficient != F::ZERO {
                weights[(bit.get() - 1) as usize - start] += weight * coefficient;
            }
            F::ZERO
        }
        None if coefficient == F::ONE => F::ZERO,
        None => weight * (coefficient + F::ONE),
    }
}

fn padding_terms(shape: Shape, start: usize, weights: &[F]) -> Vec<Weights> {
    let mut terms = Vec::new();
    let mut column = start / shape.rows();
    let mut row = start % shape.rows();
    let mut remaining = weights;
    while !remaining.is_empty() {
        let len = (shape.rows() - row).min(remaining.len());
        let (part, rest) = remaining.split_at(len);
        let mut rows = vec![F::ZERO; shape.rows()];
        rows[row..row + len].copy_from_slice(part);
        let mut columns = vec![F::ZERO; shape.columns()];
        columns[column] = F::ONE;
        terms.push((rows, columns));
        remaining = rest;
        column += 1;
        row = 0;
    }
    terms
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{pcs::Wire, transcript::Blake2sTranscript};

    #[test]
    fn residue_thresholds_match_modular_doubling() {
        let mut state = 0x94d0_49aa_2536_bdf3u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for q in [1 << 63, (1 << 63) + 1, u64::MAX - 58, u64::MAX]
            .into_iter()
            .chain((0..256).map(|_| next() | (1 << 63)))
        {
            for qp in [0, 1, q / 2, q - 1, q] {
                let thresholds = residue_thresholds(q, qp);
                for (sub_p, [first, second]) in thresholds.into_iter().enumerate() {
                    for r in [0, first.saturating_sub(1), first, second - 1, second, q - 1] {
                        if r >= q {
                            continue;
                        }
                        let doubled = 2 * u128::from(r) + sub_p as u128 * u128::from(qp);
                        assert_eq!(
                            step_residue_mod_q(r, sub_p, q, qp, [first, second]),
                            (
                                (doubled % u128::from(q)) as u64,
                                (doubled / u128::from(q)) as usize
                            ),
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn quotient_flags_match_canonical_doublings() {
        let modulus = pallas_modulus_words();
        let check = |value| {
            let mut words = canonical_words(value);
            let flags = pallas_doubling_flags(words, modulus);
            for i in 0..Fp::NUM_BITS as usize {
                let (next, reduced) = double_pallas_words(words, modulus);
                assert_eq!((flags[i / 64] >> (i % 64)) & 1, u64::from(reduced));
                words = next;
            }
            assert_eq!(flags[3] >> 63, 0);
        };
        for value in [
            Fp::ZERO,
            Fp::ONE,
            -Fp::ONE,
            -Fp::from(2),
            Fp::from_raw([0, 0, 0, 1 << 62]),
        ] {
            check(value);
        }
        let mut state = 0x370c_92bf_5111_d4beu64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for _ in 0..4096 {
            check(Fp::from_raw(core::array::from_fn(|_| next())));
        }
    }

    #[test]
    fn integer_product_binds_the_masked_quotient() {
        let mut witness = Packed::new(128);
        witness.words[0] = 3;
        let pad_address = 64;
        witness.words[1] = 0x55;
        let terms = [(0, MODULUS - 9), (1, 12)];
        let mut exchange = Exchange {
            transcript: Blake2sTranscript::with_domain("test private congruence"),
            wire: Wire::new(),
            compact_work: false,
        };
        let prepared = prepare_congruence(&POWERS, &terms, 3, MODULUS, Some(&witness)).unwrap();
        let factors =
            congruence(&mut exchange, &POWERS, prepared, 3, MODULUS, pad_address).unwrap();
        let product = |witness: &Packed| {
            factors
                .iter()
                .fold(F::ONE, |value, factor| value * factor.value(witness))
        };
        assert_eq!(product(&witness), F::ONE);
        witness.words[1] ^= 1;
        assert_ne!(product(&witness), F::ONE);
        witness.words[1] ^= 1;
        witness.words[0] ^= 1;
        assert_ne!(product(&witness), F::ONE);
    }
}
