//! Private BitZ opening for the bit sumcheck over the fp64 extension.
//!
//! The data lanes check two integer column folds. Spare lanes check the
//! Pallas bridge under three fresh prime projections and the recomposition
//! of the two extension coordinates. All auxiliary leaves are affine in bits of
//! pads committed alongside the witness.

mod integer_folds;
mod prime_fingerprints;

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
        POWERS, Powers, fold_claim_from_images, fold_claim_from_weights, integer_folds_prefix,
        row_images,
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

    pub(crate) fn pad(self, data: &Packed) -> Option<Padding> {
        let mut witness = Packed {
            words: data.words.clone(),
        };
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
        Some(Padding {
            witness,
            rounds,
            arithmetic,
        })
    }
}

pub(crate) struct Padding {
    pub(crate) witness: Packed,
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

#[cfg(test)]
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

#[inline(always)]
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

/// A 256-bit doubling chain `c_j = 2^j * (-pad_weight) mod p`, storing the
/// initial canonical element and the 1-bit `subtracted_p` flag for each step.
struct PallasChain {
    start: usize,
    base: Canonical,
    subtracted_p: [u64; 4],
}

struct PallasBridge {
    column_terms: Vec<(usize, Canonical)>,
    chains: Vec<PallasChain>,
    target: Canonical,
    quotient: Option<u64>,
}

/// Pure-u64 step for `(2 * r + sub_p * (q - p_mod_q)) mod q` when `2^63 <= q < 2^64`.
/// Returns `(next_r, q_sub)` where `q_sub in 0..=2`.
#[inline(always)]
fn step_residue_mod_q(r: u64, sub_p: usize, q: u64, qp: u64) -> (u64, usize) {
    let (d0, c0) = r.overflowing_add(r);
    let (mut rem, mut carry) = if sub_p != 0 {
        let (d1, c1) = d0.overflowing_add(qp);
        (d1, u8::from(c0) + u8::from(c1))
    } else {
        (d0, u8::from(c0))
    };
    let mut q_sub = 0usize;
    if carry != 0 || rem >= q {
        let (next, borrow) = rem.overflowing_sub(q);
        rem = next;
        carry -= u8::from(borrow);
        q_sub += 1;
    }
    if carry != 0 || rem >= q {
        rem = rem.wrapping_sub(q);
        q_sub += 1;
    }
    (rem, q_sub)
}

fn pallas_bridge_chains(
    layout: Layout,
    claim: &Claim<'_>,
    witness: Option<&Packed>,
) -> PallasBridge {
    let mut column_terms = Vec::with_capacity(COLUMNS * layout.column_bits);
    let mut target = claim.pallas_target;
    let mut weight = Fp::ONE;
    let radix = Fp::from(1u64 << LIMB_BITS);
    let mut prover_sum = witness.map(|_| prime_fingerprints::Sum::default());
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
            let canonical = Canonical::new(signed);
            if let (Some(w), Some(sum)) = (witness, prover_sum.as_mut())
                && w.bit(start + j)
            {
                sum.add(canonical);
            }
            column_terms.push((start + j, canonical));
            coefficient = coefficient.double();
        }
        weight *= radix;
    }
    let modulus = Canonical::modulus();
    let modulus_words = pallas_modulus_words();
    let build_verifier_chain = |(i, &pad_weight): (usize, &Fp)| -> Option<PallasChain> {
        if pad_weight == Fp::ZERO {
            return None;
        }
        let start = layout.pallas_start() + 256 * i;
        let neg_weight = -pad_weight;
        let base = Canonical::new(neg_weight);
        let mut words = canonical_words(neg_weight);
        let mut subtracted_p = [0u64; 4];
        for (limb, slot) in subtracted_p.iter_mut().enumerate() {
            let mut mask = 0u64;
            let limit = if limb < 3 { 64 } else { 63 };
            for bit in 0..limit {
                let (next, sub) = double_pallas_words(words, modulus_words);
                mask |= u64::from(sub) << bit;
                words = next;
            }
            *slot = mask;
        }
        Some(PallasChain {
            start,
            base,
            subtracted_p,
        })
    };
    let chains: Vec<PallasChain> = if let (Some(w), Some(sum)) = (witness, prover_sum.as_mut()) {
        let mut chains = Vec::with_capacity(claim.pallas_weights.len());
        for (i, &pad_weight) in claim.pallas_weights.iter().enumerate() {
            if pad_weight == Fp::ZERO {
                continue;
            }
            let start = layout.pallas_start() + 256 * i;
            let neg_weight = -pad_weight;
            let base = Canonical::new(neg_weight);
            let mut words = canonical_words(neg_weight);
            let mut subtracted_p = [0u64; 4];
            let mut canonical = base;
            let base_word = start / 64;
            for (limb, slot) in subtracted_p.iter_mut().enumerate() {
                let wbits = w.words[base_word + limb];
                let mut mask = 0u64;
                for bit in 0..64 {
                    if (wbits >> bit) & 1 != 0 {
                        sum.add(canonical);
                    }
                    if limb < 3 || bit < 63 {
                        let (next, sub) = double_pallas_words(words, modulus_words);
                        mask |= u64::from(sub) << bit;
                        words = next;
                        canonical = canonical.double(modulus);
                    }
                }
                *slot = mask;
            }
            chains.push(PallasChain {
                start,
                base,
                subtracted_p,
            });
        }
        chains
    } else {
        #[cfg(feature = "multicore")]
        if claim.pallas_weights.len() >= 64 && crate::multicore::current_num_threads() > 1 {
            const CHUNK: usize = 16;
            claim
                .pallas_weights
                .par_chunks(CHUNK)
                .enumerate()
                .flat_map_iter(|(chunk_idx, chunk)| {
                    let base = chunk_idx * CHUNK;
                    chunk
                        .iter()
                        .enumerate()
                        .filter_map(move |(off, w)| build_verifier_chain((base + off, w)))
                })
                .collect()
        } else {
            claim
                .pallas_weights
                .iter()
                .enumerate()
                .filter_map(build_verifier_chain)
                .collect()
        }
        #[cfg(not(feature = "multicore"))]
        claim
            .pallas_weights
            .iter()
            .enumerate()
            .filter_map(build_verifier_chain)
            .collect()
    };
    let total_terms = (column_terms.len() + chains.len() * 256) as u64;
    let target = Canonical::new(target);
    let quotient = prover_sum.and_then(|sum| sum.quotient(target, total_terms));
    PallasBridge {
        column_terms,
        chains,
        target,
        quotient,
    }
}

fn fingerprint_bridge(
    exchange: &mut Exchange<'_>,
    layout: Layout,
    powers: &Powers,
    claim: &Claim<'_>,
    witness: Option<&Packed>,
) -> Option<Vec<Vec<Factor>>> {
    let PallasBridge {
        column_terms,
        chains,
        target,
        quotient: prover_quotient,
    } = pallas_bridge_chains(layout, claim, witness);
    let quotient = if let Some(w) = witness {
        Some((w, prover_quotient?))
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
        let q = prime.modulus;
        let q128 = u128::from(q);
        let p_mod_q = prime.residue(modulus);
        let p128 = u128::from(p_mod_q);
        let rhs =
            ((u128::from(prime.residue(target)) + p128 * u128::from(announced)) % q128) as u64;
        let chain_terms = chains.len() * 256;
        let total_terms = column_terms.len() + chain_terms + QUOTIENT_BITS;
        let mut factors = vec![Factor::constant(F::ONE); 1 + total_terms + QUOTIENT_BITS];
        factors.truncate(1 + total_terms);
        let mut sum = 0u128;

        // 1. Column terms (small, ~1.5k terms): compute via word_images_batch.
        {
            const CHUNK: usize = 64;
            let mut exps = [0u64; CHUNK];
            let mut imgs = [F::ZERO; CHUNK];
            for (chunk_idx, chunk) in column_terms.chunks(CHUNK).enumerate() {
                let n = chunk.len();
                for (i, &(bit, value)) in chunk.iter().enumerate() {
                    let res = prime.residue(value);
                    exps[i] = res;
                    if let Some(w) = witness
                        && w.bit(bit)
                    {
                        sum += u128::from(res);
                    }
                }
                powers.word_images_batch(&exps[..n], &mut imgs[..n]);
                let base_idx = 1 + chunk_idx * CHUNK;
                for i in 0..n {
                    factors[base_idx + i] = Factor::power(chunk[i].0, imgs[i]);
                }
            }
        }

        // 2. Pallas pad doubling chains (~37k terms): step 8 chains in parallel
        // with NEON square_slice + mul_slices using branchless per-prime constants.
        {
            let q_minus_p_u64 = q - p_mod_q;
            let q_minus_p = u128::from(q_minus_p_u64);
            let step_consts = [
                F::ONE,
                powers.at(u128::MAX - q128),
                F::ONE,
                powers.at(q_minus_p),
                powers.at(u128::MAX - p128),
                powers.at(u128::MAX - (q128 + p128)),
            ];
            const BATCH: usize = 8;
            let mut r = [0u64; BATCH];
            let mut img = [F::ZERO; BATCH];
            let mut sq = [F::ZERO; BATCH];
            let mut mult = [F::ONE; BATCH];
            let mut w_words = [[0u64; 4]; BATCH];
            let chain_base_offset = 1 + column_terms.len();
            for (batch_idx, batch) in chains.chunks(BATCH).enumerate() {
                let b = batch.len();
                for (k, chain) in batch.iter().enumerate() {
                    r[k] = prime.residue(chain.base);
                    if let Some(w) = witness {
                        let base_word = chain.start / 64;
                        w_words[k] = [
                            w.words[base_word],
                            w.words[base_word + 1],
                            w.words[base_word + 2],
                            w.words[base_word + 3],
                        ];
                    }
                }
                powers.word_images_batch(&r[..b], &mut img[..b]);
                let batch_factor_base = chain_base_offset + batch_idx * BATCH * 256;
                for j in 0..256 {
                    let limb = j >> 6;
                    let bit = j & 63;
                    for (k, chain) in batch.iter().enumerate() {
                        factors[batch_factor_base + k * 256 + j] =
                            Factor::power(chain.start + j, img[k]);
                        if witness.is_some() && ((w_words[k][limb] >> bit) & 1) != 0 {
                            sum += u128::from(r[k]);
                        }
                    }
                    if j < 255 {
                        crate::binary_field::square_slice(&img[..b], &mut sq[..b]);
                        for (k, chain) in batch.iter().enumerate() {
                            let sub_p = ((chain.subtracted_p[limb] >> bit) & 1) as usize;
                            let (next_r, q_sub) = step_residue_mod_q(r[k], sub_p, q, q_minus_p_u64);
                            r[k] = next_r;
                            mult[k] = step_consts[sub_p * 3 + q_sub];
                        }
                        crate::binary_field::mul_slices(&sq[..b], &mult[..b], &mut img[..b]);
                    }
                }
            }
        }

        // 3. Quotient pad terms (24 terms).
        {
            let mut exps = [0u64; QUOTIENT_BITS];
            let mut imgs = [F::ZERO; QUOTIENT_BITS];
            for (j, exp) in exps.iter_mut().enumerate() {
                let residue = (p128 << j) % q128;
                let coefficient = if (announced >> j) & 1 == 0 {
                    (q128 - residue) % q128
                } else {
                    residue
                } as u64;
                *exp = coefficient;
                if let Some(w) = witness
                    && w.bit(pad + j)
                {
                    sum += u128::from(coefficient);
                }
            }
            powers.word_images_batch(&exps, &mut imgs);
            let q_base = 1 + column_terms.len() + chain_terms;
            for j in 0..QUOTIENT_BITS {
                factors[q_base + j] = Factor::power(pad + j, imgs[j]);
            }
        }

        let clear = if let Some(w) = witness {
            if sum % q128 != u128::from(rhs) {
                return (None, rhs, q);
            }
            match u64::try_from(sum / q128).ok() {
                Some(quot) => Some((w, quot)),
                None => return (None, rhs, q),
            }
        } else {
            None
        };
        (Some(PreparedCongruence { clear, factors }), rhs, q)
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

struct Fp64Chain {
    start: usize,
    initial: u64,
    complemented: u128,
}

fn prepare_fp64_group_complemented(
    powers: &Powers,
    chains: &[Fp64Chain],
    width: usize,
    witness: Option<&Packed>,
    factors: &mut [Factor],
    sum: &mut u128,
) {
    const BATCH: usize = 8;
    let c_sub_mod = powers.neg_fp64_modulus();
    let mut c = [0u64; BATCH];
    let mut neg_c = [0u64; BATCH];
    let mut pos = [F::ZERO; BATCH];
    let mut neg = [F::ZERO; BATCH];
    let mut sq_pos = [F::ZERO; BATCH];
    let mut sq_neg = [F::ZERO; BATCH];
    let mut to_mul = [F::ZERO; BATCH];
    let mut mulled = [F::ZERO; BATCH];
    let mut sub_flags = [false; BATCH];

    for (batch_idx, batch) in chains.chunks(BATCH).enumerate() {
        let b = batch.len();
        for (k, chain) in batch.iter().enumerate() {
            c[k] = chain.initial;
            neg_c[k] = MODULUS - chain.initial;
        }
        powers.word_images_batch(&c[..b], &mut pos[..b]);
        powers.word_images_batch(&neg_c[..b], &mut neg[..b]);
        let batch_base = batch_idx * BATCH * width;
        for j in 0..width {
            for (k, chain) in batch.iter().enumerate() {
                let comp = ((chain.complemented >> j) & 1) != 0;
                let img = if comp { neg[k] } else { pos[k] };
                factors[batch_base + k * width + j] = Factor::power(chain.start + j, img);
                if let Some(w) = witness
                    && w.bit(chain.start + j)
                {
                    let coeff = if comp { MODULUS - c[k] } else { c[k] };
                    *sum += u128::from(coeff);
                }
            }
            if j + 1 < width {
                crate::binary_field::square_slice(&pos[..b], &mut sq_pos[..b]);
                crate::binary_field::square_slice(&neg[..b], &mut sq_neg[..b]);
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
                crate::binary_field::mul_scalar_into(&to_mul[..b], &mut mulled[..b], c_sub_mod);
                for k in 0..b {
                    let sub = sub_flags[k];
                    pos[k] = if sub { mulled[k] } else { sq_pos[k] };
                    neg[k] = if sub { sq_neg[k] } else { mulled[k] };
                }
            }
        }
    }
}

fn prepare_fp64_group_plain(
    powers: &Powers,
    chains: &[Fp64Chain],
    width: usize,
    witness: Option<&Packed>,
    factors: &mut [Factor],
    sum: &mut u128,
) {
    const BATCH: usize = 8;
    let c_sub_mod = powers.neg_fp64_modulus();
    let mut c = [0u64; BATCH];
    let mut pos = [F::ZERO; BATCH];
    let mut sq = [F::ZERO; BATCH];
    let mut mult = [F::ONE; BATCH];

    for (batch_idx, batch) in chains.chunks(BATCH).enumerate() {
        let b = batch.len();
        for (k, chain) in batch.iter().enumerate() {
            c[k] = chain.initial;
        }
        powers.word_images_batch(&c[..b], &mut pos[..b]);
        let batch_base = batch_idx * BATCH * width;
        for j in 0..width {
            for (k, chain) in batch.iter().enumerate() {
                factors[batch_base + k * width + j] = Factor::power(chain.start + j, pos[k]);
                if let Some(w) = witness
                    && w.bit(chain.start + j)
                {
                    *sum += u128::from(c[k]);
                }
            }
            if j + 1 < width {
                crate::binary_field::square_slice(&pos[..b], &mut sq[..b]);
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
                crate::binary_field::mul_slices(&sq[..b], &mult[..b], &mut pos[..b]);
            }
        }
    }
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
        let [c0, c1] = weight.raw_coordinates();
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
        let [c0, c1] = weight.raw_coordinates();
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
        let [u0, u1] = wu.raw_coordinates();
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
        let [c0, c1] = weight.raw_coordinates();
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
        targets: target.raw_coordinates(),
    }
}

fn prepare_fp64_equation<'a>(
    layout: Layout,
    powers: &Powers,
    claim: &Claim<'_>,
    announced: &[u128],
    witness: Option<&'a Packed>,
) -> (
    [Option<PreparedCongruence<'a>>; COORDINATES],
    [u64; COORDINATES],
) {
    let Fp64Chains {
        fold_chains,
        round_chains,
        bridge_chains,
        targets,
    } = build_fp64_chains(layout, claim, announced);
    let fold_bits = layout.fold_bits();
    let build_coord = |coord: usize| -> Option<PreparedCongruence<'a>> {
        let n_fold = fold_chains[coord].len() * fold_bits;
        let n_round = round_chains[coord].len() * 64;
        let n_bridge = bridge_chains[coord].len() * layout.column_bits;
        let total_terms = n_fold + n_round + n_bridge;
        let mut factors = vec![Factor::constant(F::ONE); 1 + total_terms + QUOTIENT_BITS];
        factors.truncate(1 + total_terms);
        let mut sum = 0u128;
        prepare_fp64_group_complemented(
            powers,
            &fold_chains[coord],
            fold_bits,
            witness,
            &mut factors[1..1 + n_fold],
            &mut sum,
        );
        prepare_fp64_group_plain(
            powers,
            &round_chains[coord],
            64,
            witness,
            &mut factors[1 + n_fold..1 + n_fold + n_round],
            &mut sum,
        );
        prepare_fp64_group_complemented(
            powers,
            &bridge_chains[coord],
            layout.column_bits,
            witness,
            &mut factors[1 + n_fold + n_round..1 + total_terms],
            &mut sum,
        );
        let clear = if let Some(w) = witness {
            if sum % u128::from(MODULUS) != u128::from(targets[coord]) {
                return None;
            }
            Some((w, u64::try_from(sum / u128::from(MODULUS)).ok()?))
        } else {
            None
        };
        Some(PreparedCongruence { clear, factors })
    };
    let prepared = if witness.is_some() {
        let (p0, p1) = crate::multicore::join(|| build_coord(0), || build_coord(1));
        [p0, p1]
    } else {
        [build_coord(0), build_coord(1)]
    };
    (prepared, targets)
}

/// Fused verifier-only path: reads transcript messages before GKR without
/// allocating `Vec<Factor>`, then projects all fold, Pallas-fingerprint, and
/// fp64-equation doubling chains directly into `padding` and `target`.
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

    let mut announced = Vec::with_capacity(layout.folds());
    for _ in 0..layout.folds() {
        let masked = exchange.integer(fold_bits.div_ceil(8), || unreachable!())?;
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
    // On multicore, overlap single-threaded verifier GKR (~0.47 ms) with
    // precomputing the 2 * shape_rows word images and Pallas doubling chains.
    #[cfg(feature = "multicore")]
    let use_par_overlap = crate::multicore::current_num_threads() > 1 && shape_rows >= 4096;
    #[cfg(not(feature = "multicore"))]
    let use_par_overlap = false;

    let (gkr_out, precomputed) = if use_par_overlap {
        let (gkr_res, pre) = crate::multicore::join(
            || {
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
                let (target, mask_weights) = masks.finish(exchange, terminal)?;
                Some((data_point, branch, target, mask_weights))
            },
            || {
                let (stored, pallas_bridge) = crate::multicore::join(
                    || row_images(powers, claim.rows),
                    || pallas_bridge_chains(layout, claim, None),
                );
                (stored, pallas_bridge)
            },
        );
        (gkr_res?, Some(pre))
    } else {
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
        let (target, mask_weights) = masks.finish(exchange, terminal)?;
        ((data_point, branch, target, mask_weights), None)
    };
    let (data_point, branch, mut target, mask_weights) = gkr_out;
    let (precomputed_images, precomputed_pallas) = match precomputed {
        Some((imgs, pb)) => (Some(imgs), Some(pb)),
        None => (None, None),
    };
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
        let PallasBridge {
            column_terms,
            chains,
            target: pallas_target,
            ..
        } = precomputed_pallas.unwrap_or_else(|| pallas_bridge_chains(layout, claim, None));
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
        for p_idx in 0..prime_fingerprints::COUNT {
            let prime = primes[p_idx];
            q64[p_idx] = prime.modulus;
            let p_mod_q = prime.residue(modulus);
            q_minus_p64[p_idx] = prime.modulus - p_mod_q;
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

        // 2b. Pallas pad doubling chains, fused across all 3 primes (BATCH = 8 -> 24 NEON lanes).
        // Each chain owns a disjoint 256-bit window in `padding`, so batches run in parallel.
        if !chains.is_empty() {
            const BATCH: usize = 8;
            const LANES: usize = BATCH * prime_fingerprints::COUNT;
            let chain_base_pos = 1 + column_terms.len();
            let eval_batch = |batch: &[PallasChain],
                              batch_pos: usize,
                              slice_base: usize,
                              pad_slice: &mut [F]| {
                let b = batch.len();
                let active = b * prime_fingerprints::COUNT;
                let mut r = [0u64; LANES];
                let mut img = [F::ZERO; LANES];
                let mut sq = [F::ZERO; LANES];
                let mut mult = [F::ONE; LANES];
                for p_idx in 0..prime_fingerprints::COUNT {
                    let prime = primes[p_idx];
                    for (k, chain) in batch.iter().enumerate() {
                        r[p_idx * b + k] = prime.residue(chain.base);
                    }
                }
                powers.word_images_batch(&r[..active], &mut img[..active]);
                let all_below = batch_pos + b * 256 <= shape_rows;
                let all_above = batch_pos >= shape_rows;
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
                            pad_slice[batch[k].start + j - slice_base] += c0[k];
                            pad_slice[batch[4 + k].start + j - slice_base] += c1[k];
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
                            pad_slice[chain.start + j - slice_base] += rw_v * (ps.sum() + sc_sum);
                        }
                    }
                    if j < 255 {
                        crate::binary_field::square_slice(&img[..active], &mut sq[..active]);
                        for p_idx in 0..prime_fingerprints::COUNT {
                            let q = q64[p_idx];
                            let qp = q_minus_p64[p_idx];
                            let consts = &step_consts[p_idx];
                            let base_lane = p_idx * b;
                            for (k, chain) in batch.iter().enumerate() {
                                let idx = base_lane + k;
                                let sub_p = ((chain.subtracted_p[limb] >> bit) & 1) as usize;
                                let (next_r, q_sub) = step_residue_mod_q(r[idx], sub_p, q, qp);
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
            };
            #[cfg(feature = "multicore")]
            if chains.len() >= 2 * BATCH && crate::multicore::current_num_threads() > 1 {
                // Split `padding` into disjoint mutable regions matching each batch's bit range.
                let mut rest_start = chains[0].start;
                let mut rest = &mut padding[rest_start - first_bit..];
                let mut tasks = Vec::with_capacity(chains.len().div_ceil(BATCH));
                for (batch_idx, batch) in chains.chunks(BATCH).enumerate() {
                    let batch_start = batch[0].start;
                    let (_, tail) = rest.split_at_mut(batch_start - rest_start);
                    let batch_end = batch.last().unwrap().start + 256;
                    let (part, next_rest) = tail.split_at_mut(batch_end - batch_start);
                    tasks.push((
                        batch,
                        chain_base_pos + batch_idx * BATCH * 256,
                        batch_start,
                        part,
                    ));
                    rest = next_rest;
                    rest_start = batch_end;
                }
                tasks
                    .into_par_iter()
                    .for_each(|(batch, batch_pos, slice_base, part)| {
                        eval_batch(batch, batch_pos, slice_base, part);
                    });
            } else {
                for (batch_idx, batch) in chains.chunks(BATCH).enumerate() {
                    eval_batch(
                        batch,
                        chain_base_pos + batch_idx * BATCH * 256,
                        first_bit,
                        &mut padding,
                    );
                }
            }
            #[cfg(not(feature = "multicore"))]
            for (batch_idx, batch) in chains.chunks(BATCH).enumerate() {
                eval_batch(
                    batch,
                    chain_base_pos + batch_idx * BATCH * 256,
                    first_bit,
                    &mut padding,
                );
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

    let mut result = if let Some(stored) = precomputed_images {
        fold_claim_from_images(
            shape,
            gkr::Images::Stored(&stored),
            &data_point,
            branches[0],
            Some(row_low),
            target,
        )?
    } else {
        fold_claim_from_weights(
            shape,
            powers,
            claim.rows,
            &data_point,
            branches[0],
            Some(row_low),
            target,
        )?
    };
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
    let Some(prover) = prover else {
        return reduce_verifier(exchange, layout, claim);
    };
    #[cfg(feature = "std")]
    let timing = std::env::var_os("HALO2_BITZ_OPENING_TIMINGS").is_some();
    #[cfg(feature = "std")]
    let now = || timing.then(Instant::now);
    #[cfg(feature = "std")]
    let start = now();
    let powers = &*POWERS;
    let shape = layout.shape;
    let columns = shape.columns();
    let active_columns = layout.active_columns;
    let width = columns * FOLD_LANES;
    let (folds, row_factors) = match claim.row_factors {
        Some(factors) => (
            integer_folds::factored_folds(prover.data, shape, factors, active_columns),
            Some(factors),
        ),
        None => (
            integer_folds_prefix(prover.data, shape, claim.rows, active_columns),
            None,
        ),
    };
    let lowmem = row_factors.is_some();
    let padded = Some(prover.padded);
    let mut announced = Vec::with_capacity(layout.folds());
    let mut trees = Vec::with_capacity(layout.folds() + 2 * CONGRUENCES);
    for i in 0..layout.folds() {
        let start = layout.first_bit + WORD_BITS * i;
        let bits = layout.fold_bits();
        let masked = exchange.integer(bits.div_ceil(8), || {
            folds[i % active_columns][i / active_columns] ^ word(prover.padded, start, bits)
        })?;
        if masked > low_bits(bits) {
            return None;
        }
        announced.push(masked);
        let factors = (0..bits)
            .map(|j| {
                let image = if (masked >> j) & 1 == 0 {
                    powers.pow2_neg(j)
                } else {
                    powers.pow2_pos(j)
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
    let (checks, (equation, targets)) = crate::multicore::join(
        || fingerprint_bridge(exchange, layout, powers, claim, padded),
        || prepare_fp64_equation(layout, powers, claim, &announced, padded),
    );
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
    let sources: Vec<Box<dyn Fn(usize) -> F + Sync + '_>> = if lowmem {
        trees
            .iter()
            .map(|tree| {
                let padded = prover.padded;
                Box::new(move |i: usize| tree.factors[i].value(padded))
                    as Box<dyn Fn(usize) -> F + Sync>
            })
            .collect()
    } else {
        Vec::new()
    };
    let aux = {
        let aux_trees = if lowmem {
            trees
                .iter()
                .enumerate()
                .map(|(i, tree)| {
                    gkr::AuxiliaryTree::lazy(tree.lane, tree.factors.len(), &*sources[i])
                })
                .collect()
        } else {
            let build = |tree: &Tree| {
                let leaves = tree
                    .factors
                    .iter()
                    .map(|&factor| factor.value(prover.padded))
                    .collect();
                gkr::AuxiliaryTree::new(tree.lane, leaves)
            };
            #[cfg(feature = "multicore")]
            if crate::multicore::current_num_threads() > 1 {
                trees.par_iter().map(build).collect()
            } else {
                trees.iter().map(build).collect()
            }
            #[cfg(not(feature = "multicore"))]
            trees.iter().map(build).collect()
        };
        Some((prover.data, aux_trees))
    };
    let mut masks = gkr::transcript_masks::State::new(layout.gkr_layout(), Some(prover.masks));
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
        if !lowmem && crate::binary_field::opt_f_enabled() {
            let len = tree.factors.len().min(row_low.len());
            let mut i = 0;
            while i + 4 <= len {
                let f = &tree.factors[i..i + 4];
                let rw = [row_low[i], row_low[i + 1], row_low[i + 2], row_low[i + 3]];
                let coeffs = core::array::from_fn::<_, 4, _>(|k| {
                    let c = F::from_bytes(f[k].coefficient);
                    if f[k].address.is_some() {
                        c
                    } else {
                        c + F::ONE
                    }
                });
                let scaled = crate::binary_field::independent_products(rw, [scale; 4]);
                let vals = crate::binary_field::independent_products(scaled, coeffs);
                for k in 0..4 {
                    match f[k].address {
                        Some(bit) => {
                            padding[(bit.get() - 1) as usize - layout.first_bit] += vals[k]
                        }
                        None => target += vals[k],
                    }
                }
                i += 4;
            }
            while i < len {
                target += project_factor(
                    tree.factors[i],
                    scale * row_low[i],
                    layout.first_bit,
                    &mut padding,
                );
                i += 1;
            }
        } else {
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
    }
    let eq_rows = if lowmem {
        drop(row_low);
        None
    } else {
        Some(row_low)
    };
    let mut result =
        fold_claim_from_images(shape, images, &data_point, branches[0], eq_rows, target)?;
    let [(rows, columns)] = result.terms.as_mut_slice() else {
        unreachable!()
    };
    columns[active_columns..].fill(F::ZERO);
    // The data forest sees zeroes at pad addresses. Remove its weights
    // there before opening the actual padded witness.
    {
        let shape_rows = shape.rows();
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

    #[test]
    fn doubling_chains_match_direct_word_images() {
        let powers = &*POWERS;
        let modulus = Canonical::modulus();
        let modulus_words = pallas_modulus_words();
        let mut transcript = Blake2sTranscript::with_domain("doubling chain test");
        let primes = prime_fingerprints::sample(&mut transcript);

        for sample in [Fp::ONE, -Fp::ONE, Fp::from(u64::MAX), -Fp::from(7u64)] {
            let mut words = canonical_words(sample);
            let mut canonical = Canonical::new(sample);
            let mut sub_bits = [0u64; 4];
            let mut expected_canon = Vec::with_capacity(256);
            for j in 0..256 {
                expected_canon.push(canonical);
                if j < 255 {
                    let (next, sub) = double_pallas_words(words, modulus_words);
                    sub_bits[j >> 6] |= u64::from(sub) << (j & 63);
                    words = next;
                    canonical = canonical.double(modulus);
                }
            }
            for prime in primes {
                let q128 = u128::from(prime.modulus);
                let p128 = u128::from(prime.residue(modulus));
                let q_minus_p = q128 - p128;
                let two_q = q128 << 1;
                let consts = [
                    F::ONE,
                    powers.at(u128::MAX - q128),
                    F::ONE,
                    powers.at(q_minus_p),
                    powers.at(u128::MAX - p128),
                    powers.at(u128::MAX - (q128 + p128)),
                ];
                let mut r = prime.residue(Canonical::new(sample));
                let mut img = powers.word_image(r);
                for (j, &c) in expected_canon.iter().enumerate() {
                    let expected_r = prime.residue(c);
                    assert_eq!(r, expected_r, "residue mismatch at j={j}");
                    assert_eq!(
                        img,
                        powers.word_image(expected_r),
                        "image mismatch at j={j}"
                    );
                    if j < 255 {
                        let sub_p = ((sub_bits[j >> 6] >> (j & 63)) & 1) as usize;
                        let d_adj = (u128::from(r) << 1) + (sub_p as u128) * q_minus_p;
                        let ge1 = usize::from(d_adj >= q128);
                        let ge2 = usize::from(d_adj >= two_q);
                        let next_r_ref = (d_adj - ((ge1 + ge2) as u128) * q128) as u64;
                        let (next_r, q_sub) =
                            step_residue_mod_q(r, sub_p, prime.modulus, q_minus_p as u64);
                        assert_eq!(next_r, next_r_ref);
                        assert_eq!(q_sub, ge1 + ge2);
                        r = next_r;
                        img = img.square() * consts[sub_p * 3 + q_sub];
                    }
                }
                // Boundary check: maximum residue r = q - 1 with sub_p = 1.
                let max_r = prime.modulus - 1;
                let d_max = (u128::from(max_r) << 1) + q_minus_p;
                let g1 = usize::from(d_max >= q128);
                let g2 = usize::from(d_max >= two_q);
                assert_eq!(
                    step_residue_mod_q(max_r, 1, prime.modulus, q_minus_p as u64),
                    ((d_max - ((g1 + g2) as u128) * q128) as u64, g1 + g2)
                );
            }
        }
    }
}
