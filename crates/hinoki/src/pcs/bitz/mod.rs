//! Private BitZ opening for the bit sumcheck over the fp64 extension.
//!
//! The data lanes check two integer row folds. Spare lanes check the
//! Pallas bridge under three fresh prime projections and the recomposition
//! of the two extension coordinates. All auxiliary leaves are affine in bits of
//! pads committed alongside the witness.

mod integer_folds;
mod prime_fingerprints;

#[cfg(feature = "multicore")]
use std::sync::atomic::{AtomicUsize, Ordering};
use std::{num::NonZeroU32, time::Instant};

use ff::{Field, FromUniformBytes, PrimeField};
use pasta_curves::pallas::Base as Fp;

use self::{
    integer_folds::{POWERS, Powers, integer_folds_prefix, row_claim, row_images},
    prime_fingerprints::Canonical,
};
use super::{
    ARITHMETIC_FOLDS, Exchange, F, FOLD_LANES, FOLD_LOG, Packed, Shape, SumClaimGf, Weights, beep,
    equality_table, gkr,
};
#[cfg(feature = "multicore")]
use crate::multicore::prelude::*;
use crate::{
    fp64_field::{Fq2, MODULUS},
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
#[cfg_attr(feature = "device-key", derive(serde::Serialize, serde::Deserialize))]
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
                let bytes = std::array::from_fn(|j| slot[j / 8].to_le_bytes()[j % 8]);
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

#[derive(Clone, Copy)]
pub(crate) enum RowWeights<'a> {
    U128(&'a [Vec<u128>; COORDINATES]),
    U64(&'a [Vec<u64>; COORDINATES]),
}

pub(crate) struct Claim<'a> {
    pub(crate) rows: RowWeights<'a>,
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

/// Encode a small-field congruence as one bounded integer product check.
/// The prover fixes the quotient with a precommitted XOR pad. The signed
/// integer check has magnitude far below the binary group's order.
fn congruence(
    exchange: &mut Exchange<'_>,
    powers: &Powers,
    terms: &[(usize, u64)],
    target: u64,
    modulus: u64,
    pad: usize,
    witness: Option<&Packed>,
) -> Option<Vec<Factor>> {
    let clear = if let Some(w) = witness {
        let sum: u128 = {
            #[cfg(feature = "multicore")]
            let use_par = terms.len() >= 4096
                && cfg!(feature = "experimental-circuit")
                && crate::multicore::current_num_threads() > 1;
            #[cfg(feature = "multicore")]
            if use_par {
                let chunk = terms.len().div_ceil(12).max(2048);
                terms
                    .par_chunks(chunk)
                    .map(|chunk| {
                        chunk
                            .iter()
                            .filter(|&&(bit, _)| w.bit(bit))
                            .map(|&(_, coefficient)| u128::from(coefficient))
                            .sum::<u128>()
                    })
                    .sum()
            } else {
                terms
                    .iter()
                    .filter(|&&(bit, _)| w.bit(bit))
                    .map(|&(_, coefficient)| u128::from(coefficient))
                    .sum()
            }
            #[cfg(not(feature = "multicore"))]
            terms
                .iter()
                .filter(|&&(bit, _)| w.bit(bit))
                .map(|&(_, coefficient)| u128::from(coefficient))
                .sum()
        };
        if sum % u128::from(modulus) != u128::from(target) {
            return None;
        }
        Some((w, u64::try_from(sum / u128::from(modulus)).ok()?))
    } else {
        None
    };
    let masked = masked_quotient(exchange, pad, clear)?;
    let mut factors = Vec::with_capacity(terms.len() + QUOTIENT_BITS + 1);
    factors.push(Factor::constant(negative_image(
        powers,
        u128::from(target) + u128::from(modulus) * u128::from(masked),
    )));
    #[cfg(feature = "multicore")]
    let par_terms = terms.len() >= 2048
        && cfg!(feature = "experimental-circuit")
        && crate::multicore::current_num_threads() > 1;
    #[cfg(not(feature = "multicore"))]
    let par_terms = false;
    if par_terms {
        #[cfg(feature = "multicore")]
        {
            let use_f = crate::binary_field::opt_f_enabled();
            let min_len = terms.len().div_ceil(12).max(2048);
            if use_f {
                let parts: Vec<Vec<Factor>> = terms
                    .par_chunks(min_len)
                    .map(|part| {
                        let mut out = Vec::with_capacity(part.len());
                        const CHUNK: usize = 64;
                        let mut exps = [0u64; CHUNK];
                        let mut imgs = [F::ZERO; CHUNK];
                        for chunk in part.chunks(CHUNK) {
                            for (e, &(_, coeff)) in exps.iter_mut().zip(chunk) {
                                *e = coeff;
                            }
                            powers
                                .word_images_batch(&exps[..chunk.len()], &mut imgs[..chunk.len()]);
                            for (&(bit, _), &img) in chunk.iter().zip(&imgs[..chunk.len()]) {
                                out.push(Factor::power(bit, img));
                            }
                        }
                        out
                    })
                    .collect();
                for part in parts {
                    factors.extend(part);
                }
            } else {
                factors.par_extend(
                    terms
                        .par_iter()
                        .with_min_len(min_len)
                        .map(|&(bit, coefficient)| {
                            Factor::power(bit, powers.word_image(coefficient))
                        }),
                );
            }
        }
    } else if crate::binary_field::opt_f_enabled() {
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
    #[cfg(feature = "multicore")]
    if claim.pallas_weights.len() >= 16
        && cfg!(feature = "experimental-circuit")
        && crate::multicore::current_num_threads() > 1
    {
        let pallas_start = layout.pallas_start();
        let min_len = claim.pallas_weights.len().div_ceil(12).max(2);
        let blocks: Vec<Vec<(usize, Canonical)>> = claim
            .pallas_weights
            .par_iter()
            .enumerate()
            .with_min_len(min_len)
            .filter_map(|(i, &pad_weight)| {
                if pad_weight == Fp::ZERO {
                    return None;
                }
                let start = pallas_start + 256 * i;
                let mut coefficient = Canonical::new(-pad_weight);
                let mut block = Vec::with_capacity(256);
                for j in 0..256 {
                    block.push((start + j, coefficient));
                    coefficient = coefficient.double(modulus);
                }
                Some(block)
            })
            .collect();
        for block in blocks {
            terms.extend(block);
        }
        return (terms, Canonical::new(target));
    }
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

struct PallasPadRun {
    word_idx: usize,
    start: usize,
    initial: Canonical,
    sub_bits: [u64; 4],
}

struct PallasBridgeCompact {
    column_terms: Vec<(usize, Canonical)>,
    pad_runs: Vec<PallasPadRun>,
    target: Canonical,
    witness_sum: Option<prime_fingerprints::Sum>,
}

fn pallas_bridge_compact(
    layout: Layout,
    claim: &Claim<'_>,
    witness: Option<&Packed>,
) -> PallasBridgeCompact {
    let mut column_terms = Vec::with_capacity(COLUMNS * layout.column_bits);
    let mut target = claim.pallas_target;
    let mut weight = Fp::ONE;
    let radix = Fp::from(1u64 << LIMB_BITS);
    let mut witness_sum = witness.map(|_| prime_fingerprints::Sum::default());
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
            if let (Some(w), Some(sum)) = (witness, &mut witness_sum)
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
    let pallas_start = layout.pallas_start();
    let build_run =
        |i: usize, pad_weight: Fp| -> Option<(PallasPadRun, Option<prime_fingerprints::Sum>)> {
            if pad_weight == Fp::ZERO {
                return None;
            }
            let start = pallas_start + 256 * i;
            let initial = Canonical::new(-pad_weight);
            let mut cur = initial;
            let mut sub_bits = [0u64; 4];
            let mut local_sum = witness.map(|_| prime_fingerprints::Sum::default());
            for j in 0..256 {
                if let (Some(w), Some(sum)) = (witness, &mut local_sum)
                    && w.bit(start + j)
                {
                    sum.add(cur);
                }
                let (next, sub) = cur.double_with_borrow(modulus);
                if sub {
                    sub_bits[j / 64] |= 1u64 << (j % 64);
                }
                cur = next;
            }
            Some((
                PallasPadRun {
                    word_idx: i,
                    start,
                    initial,
                    sub_bits,
                },
                local_sum,
            ))
        };

    #[cfg(feature = "multicore")]
    let runs_and_sums: Vec<_> =
        if claim.pallas_weights.len() >= 16 && crate::multicore::current_num_threads() > 1 {
            claim
                .pallas_weights
                .par_iter()
                .enumerate()
                .filter_map(|(i, &w)| build_run(i, w))
                .collect()
        } else {
            claim
                .pallas_weights
                .iter()
                .enumerate()
                .filter_map(|(i, &w)| build_run(i, w))
                .collect()
        };
    #[cfg(not(feature = "multicore"))]
    let runs_and_sums: Vec<_> = claim
        .pallas_weights
        .iter()
        .enumerate()
        .filter_map(|(i, &w)| build_run(i, w))
        .collect();

    let mut pad_runs = Vec::with_capacity(runs_and_sums.len());
    for (run, local_sum) in runs_and_sums {
        if let (Some(sum), Some(local)) = (&mut witness_sum, local_sum) {
            sum.add_sum(&local);
        }
        pad_runs.push(run);
    }
    PallasBridgeCompact {
        column_terms,
        pad_runs,
        target: Canonical::new(target),
        witness_sum,
    }
}

#[allow(clippy::too_many_arguments)]
fn build_prime_factors_verifier(
    powers: &Powers,
    bridge: &PallasBridgeCompact,
    announced: u64,
    pad: usize,
    modulus: Canonical,
    prime: prime_fingerprints::Prime,
    prime_idx: usize,
    masked: u64,
) -> Vec<Factor> {
    let column_terms = &bridge.column_terms;
    let pad_runs = &bridge.pad_runs;
    let target = bridge.target;
    let q = u128::from(prime.modulus);
    let p_u64 = prime.residue(modulus);
    let p = u128::from(p_u64);
    let rhs = ((u128::from(prime.residue(target)) + p * u128::from(announced)) % q) as u64;
    let col_len = column_terms.len();
    let pad_terms_len = pad_runs.len() * 256;
    let total_len = 1 + col_len + pad_terms_len + 2 * QUOTIENT_BITS;
    let mut factors = vec![Factor::constant(F::ZERO); total_len];

    // 1. Constant factor
    factors[0] = Factor::constant(negative_image(
        powers,
        u128::from(rhs) + u128::from(prime.modulus) * u128::from(masked),
    ));

    // 2. Column terms
    {
        let out = &mut factors[1..1 + col_len];
        const CHUNK: usize = 64;
        let mut exps = [0u64; CHUNK];
        let mut imgs = [F::ZERO; CHUNK];
        for (chunk_terms, chunk_out) in column_terms.chunks(CHUNK).zip(out.chunks_mut(CHUNK)) {
            let n = chunk_terms.len();
            for (e, &(_, c)) in exps[..n].iter_mut().zip(chunk_terms) {
                *e = prime.residue(c);
            }
            powers.word_images_batch(&exps[..n], &mut imgs[..n]);
            for (dst, (&(bit, _), &img)) in
                chunk_out.iter_mut().zip(chunk_terms.iter().zip(&imgs[..n]))
            {
                *dst = Factor::power(bit, img);
            }
        }
    }

    // 3. Pallas pad runs via zero-mul borrow-bit doubling + batched word images
    let fill_run = |run: &PallasPadRun, out_run: &mut [Factor]| {
        let mut exps = [0u64; 256];
        let mut imgs = [F::ZERO; 256];
        let mut r = prime.residue(run.initial);
        for (j, exp) in exps.iter_mut().enumerate() {
            *exp = r;
            let sub = (run.sub_bits[j / 64] >> (j % 64)) & 1 != 0;
            r = prime.double_sub_mod(r, p_u64, sub);
        }
        powers.word_images_batch(&exps, &mut imgs);
        for j in 0..256 {
            out_run[j] = Factor::power(run.start + j, imgs[j]);
        }
    };
    let pad_slice = &mut factors[1 + col_len..1 + col_len + pad_terms_len];
    #[cfg(feature = "multicore")]
    if pad_runs.len() >= 8 && crate::multicore::current_num_threads() > 1 {
        pad_runs
            .par_iter()
            .zip(pad_slice.par_chunks_exact_mut(256))
            .for_each(|(run, out_run)| fill_run(run, out_run));
    } else {
        for (run, out_run) in pad_runs.iter().zip(pad_slice.chunks_exact_mut(256)) {
            fill_run(run, out_run);
        }
    }
    #[cfg(not(feature = "multicore"))]
    for (run, out_run) in pad_runs.iter().zip(pad_slice.chunks_exact_mut(256)) {
        fill_run(run, out_run);
    }

    // 4. Announced quotient terms
    let q_start = 1 + col_len + pad_terms_len;
    let mut q_exps = [0u64; QUOTIENT_BITS];
    let mut q_imgs = [F::ZERO; QUOTIENT_BITS];
    for (j, exp) in q_exps.iter_mut().enumerate() {
        let residue = (p << j) % q;
        let coefficient = if (announced >> j) & 1 == 0 {
            (q - residue) % q
        } else {
            residue
        };
        *exp = coefficient as u64;
    }
    powers.word_images_batch(&q_exps, &mut q_imgs);
    for j in 0..QUOTIENT_BITS {
        factors[q_start + j] = Factor::power(pad + j, q_imgs[j]);
    }

    // 5. Masked quotient terms for this prime
    let m_start = q_start + QUOTIENT_BITS;
    let prime_pad = pad + 64 * (1 + prime_idx);
    for j in 0..QUOTIENT_BITS {
        let exponent = u128::from(prime.modulus) << j;
        let image = if (masked >> j) & 1 == 0 {
            negative_image(powers, exponent)
        } else {
            powers.at(exponent)
        };
        factors[m_start + j] = Factor::power(prime_pad + j, image);
    }

    factors
}

fn fingerprint_bridge(
    exchange: &mut Exchange<'_>,
    layout: Layout,
    powers: &Powers,
    claim: &Claim<'_>,
    witness: Option<&Packed>,
) -> Option<Vec<Vec<Factor>>> {
    if cfg!(feature = "experimental-circuit") {
        let bridge = pallas_bridge_compact(layout, claim, witness);
        let total_terms = bridge.column_terms.len() + bridge.pad_runs.len() * 256;
        let quotient = if let (Some(w), Some(sum)) = (witness, &bridge.witness_sum) {
            Some((w, sum.quotient(bridge.target, total_terms as u64)?))
        } else {
            None
        };
        let pad = layout.quotient_start();
        let announced = masked_quotient(exchange, pad, quotient)?;
        let modulus = Canonical::modulus();
        let primes = prime_fingerprints::sample(&mut exchange.transcript);

        if witness.is_none() {
            // Read all masked quotients sequentially in exact transcript order,
            // then build all three primes' factor vectors in parallel.
            let mut masked_qs = [0u64; prime_fingerprints::COUNT];
            for (i, dst) in masked_qs.iter_mut().enumerate() {
                *dst = masked_quotient(exchange, pad + 64 * (1 + i), None)?;
            }
            #[cfg(feature = "multicore")]
            if crate::multicore::current_num_threads() > 1 {
                let checks: Vec<Vec<Factor>> = primes
                    .into_par_iter()
                    .enumerate()
                    .map(|(i, prime)| {
                        build_prime_factors_verifier(
                            powers,
                            &bridge,
                            announced,
                            pad,
                            modulus,
                            prime,
                            i,
                            masked_qs[i],
                        )
                    })
                    .collect();
                return Some(checks);
            }
            return Some(
                primes
                    .into_iter()
                    .enumerate()
                    .map(|(i, prime)| {
                        build_prime_factors_verifier(
                            powers,
                            &bridge,
                            announced,
                            pad,
                            modulus,
                            prime,
                            i,
                            masked_qs[i],
                        )
                    })
                    .collect(),
            );
        }

        // Prover path: also uses borrow-bit doubling to avoid 120k Montgomery residues.
        return primes
            .into_iter()
            .enumerate()
            .map(|(i, prime)| {
                let q = u128::from(prime.modulus);
                let p_u64 = prime.residue(modulus);
                let p = u128::from(p_u64);
                let rhs = ((u128::from(prime.residue(bridge.target)) + p * u128::from(announced))
                    % q) as u64;
                let mut residues = Vec::with_capacity(total_terms + QUOTIENT_BITS);
                for &(bit, value) in &bridge.column_terms {
                    residues.push((bit, prime.residue(value)));
                }
                for run in &bridge.pad_runs {
                    let mut r = prime.residue(run.initial);
                    for j in 0..256 {
                        residues.push((run.start + j, r));
                        let sub = (run.sub_bits[j / 64] >> (j % 64)) & 1 != 0;
                        r = prime.double_sub_mod(r, p_u64, sub);
                    }
                }
                for j in 0..QUOTIENT_BITS {
                    let residue = (p << j) % q;
                    let coefficient = if (announced >> j) & 1 == 0 {
                        (q - residue) % q
                    } else {
                        residue
                    };
                    residues.push((pad + j, coefficient as u64));
                }
                congruence(
                    exchange,
                    powers,
                    &residues,
                    rhs,
                    prime.modulus,
                    pad + 64 * (1 + i),
                    witness,
                )
            })
            .collect();
    }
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
    prime_fingerprints::sample(&mut exchange.transcript)
        .into_iter()
        .enumerate()
        .map(|(i, prime)| {
            let q = u128::from(prime.modulus);
            let p = u128::from(prime.residue(modulus));
            let rhs = ((u128::from(prime.residue(target)) + p * u128::from(announced)) % q) as u64;
            let mut residues: Vec<_> = {
                #[cfg(feature = "multicore")]
                if terms.len() >= 2048
                    && cfg!(feature = "experimental-circuit")
                    && crate::multicore::current_num_threads() > 1
                {
                    let mut out = Vec::with_capacity(terms.len() + QUOTIENT_BITS);
                    let min_len = terms.len().div_ceil(12).max(2048);
                    out.par_extend(
                        terms
                            .par_iter()
                            .with_min_len(min_len)
                            .map(|&(bit, value)| (bit, prime.residue(value))),
                    );
                    out
                } else {
                    let mut out = Vec::with_capacity(terms.len() + QUOTIENT_BITS);
                    out.extend(
                        terms
                            .iter()
                            .map(|&(bit, value)| (bit, prime.residue(value))),
                    );
                    out
                }
                #[cfg(not(feature = "multicore"))]
                {
                    let mut out = Vec::with_capacity(terms.len() + QUOTIENT_BITS);
                    out.extend(
                        terms
                            .iter()
                            .map(|&(bit, value)| (bit, prime.residue(value))),
                    );
                    out
                }
            };
            for j in 0..QUOTIENT_BITS {
                let residue = (p << j) % q;
                let coefficient = if (announced >> j) & 1 == 0 {
                    (q - residue) % q
                } else {
                    residue
                };
                residues.push((pad + j, coefficient as u64));
            }
            congruence(
                exchange,
                powers,
                &residues,
                rhs,
                prime.modulus,
                pad + 64 * (1 + i),
                witness,
            )
        })
        .collect()
}

struct Fp64Equation {
    target: Fq2,
    terms: [Vec<(usize, u64)>; COORDINATES],
    folds_end: [usize; COORDINATES],
    rounds_end: [usize; COORDINATES],
}

impl Fp64Equation {
    fn append(&mut self, bit: usize, width: usize, mut weight: Fq2, complemented: u128) {
        for offset in 0..width {
            let signed = if (complemented >> offset) & 1 == 0 {
                weight
            } else {
                Fq2::ZERO - weight
            };
            let coords = signed.raw_coordinates();
            for (terms, coefficient) in self.terms.iter_mut().zip(coords) {
                if coefficient != 0 {
                    terms.push((bit + offset, coefficient));
                }
            }
            weight = weight.double();
        }
    }
}

fn fp64_equation(layout: Layout, claim: &Claim<'_>, announced: &[u128]) -> Fp64Equation {
    let u = Fq2::from_coordinates([0, 1]);
    let columns = layout.active_columns;
    let cap = if cfg!(feature = "experimental-circuit") {
        layout.folds() * layout.fold_bits()
            + claim.round_weights.len() * 128
            + COLUMNS * layout.column_bits
    } else {
        0
    };
    let mut equation = Fp64Equation {
        target: claim.terminal,
        terms: [Vec::with_capacity(cap), Vec::with_capacity(cap)],
        folds_end: [0; COORDINATES],
        rounds_end: [0; COORDINATES],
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
    equation.folds_end = [equation.terms[0].len(), equation.terms[1].len()];
    for (i, &weight) in claim.round_weights.iter().enumerate() {
        let start = layout.round_start() + WORD_BITS * i;
        equation.append(start, 64, weight, 0);
        equation.append(start + 64, 64, weight * u, 0);
    }
    equation.rounds_end = [equation.terms[0].len(), equation.terms[1].len()];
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

/// Deferred verifier check inputs used by [`VerifierProjection::project_direct`]
/// to accumulate auxiliary tree weights directly into one `padding` vector
/// without materializing `Vec<Factor>` trees or per-worker scratch pads.
struct VerifierChecks {
    bridge: PallasBridgeCompact,
    announced_q: u64,
    primes: [prime_fingerprints::Prime; prime_fingerprints::COUNT],
    prime_masked: [u64; prime_fingerprints::COUNT],
    equation: Fp64Equation,
    fp64_masked: [u64; COORDINATES],
}

struct VerifierProjection<'a> {
    layout: Layout,
    powers: &'a Powers,
    branches: [F; 2],
    lanes: &'a [F],
    row_low: &'a [F],
    shape_rows: usize,
    columns: usize,
}

impl VerifierProjection<'_> {
    #[inline]
    fn congruence_scales(&self, cong_idx: usize) -> (F, F) {
        let lane = COORDINATES * self.columns + cong_idx;
        (
            self.branches[0] * self.lanes[lane],
            self.branches[1] * self.lanes[lane],
        )
    }

    #[inline]
    fn branch_weight(&self, k: usize, scale0: F, scale1: F) -> F {
        if k < self.shape_rows {
            scale0 * self.row_low[k]
        } else {
            scale1 * self.row_low[k - self.shape_rows]
        }
    }

    fn project_sorted_chunk(
        &self,
        chunk: &[(usize, u64)],
        k_base: usize,
        scale0: F,
        scale1: F,
        slice_start: usize,
        dst_pad: &mut [F],
    ) {
        const BATCH: usize = 64;
        let mut exps = [0u64; BATCH];
        let mut imgs = [F::ZERO; BATCH];
        let mut prods = [F::ZERO; BATCH];
        let mut pos = 0;
        while pos < chunk.len() {
            let k = k_base + pos;
            let (scale, row_off, max_in_branch) = if k < self.shape_rows {
                (scale0, k, self.shape_rows - k)
            } else {
                (scale1, k - self.shape_rows, chunk.len() - pos)
            };
            let n = (chunk.len() - pos).min(BATCH).min(max_in_branch);
            let sub = &chunk[pos..pos + n];
            for (e, &(_, coeff)) in exps[..n].iter_mut().zip(sub) {
                *e = coeff;
            }
            self.powers.word_images_batch(&exps[..n], &mut imgs[..n]);
            for v in &mut imgs[..n] {
                *v += F::ONE;
            }
            crate::binary_field::mul_slices(
                &self.row_low[row_off..row_off + n],
                &imgs[..n],
                &mut prods[..n],
            );
            crate::binary_field::mul_scalar_in_place(&mut prods[..n], scale);
            for (&(bit, _), &prod) in sub.iter().zip(&prods[..n]) {
                dst_pad[bit - slice_start] += prod;
            }
            pos += n;
        }
    }

    fn project_sorted_terms(
        &self,
        terms: &[(usize, u64)],
        k_base: usize,
        scale0: F,
        scale1: F,
        region_start: usize,
        region_pad: &mut [F],
    ) {
        if terms.is_empty() {
            return;
        }
        #[cfg(feature = "multicore")]
        if terms.len() >= 2048 && crate::multicore::current_num_threads() > 1 {
            struct TermJob<'a> {
                slice: &'a [(usize, u64)],
                k_base: usize,
                slice_start: usize,
                dst: &'a mut [F],
            }
            let chunk_size = terms.len().div_ceil(12).max(1024);
            let mut jobs = Vec::with_capacity(terms.len().div_ceil(chunk_size));
            let mut rest_pad = region_pad;
            let mut cursor_bit = region_start;
            let mut offset = 0;
            while offset < terms.len() {
                let end = (offset + chunk_size).min(terms.len());
                let slice = &terms[offset..end];
                let first_b = slice[0].0;
                let last_b = slice[slice.len() - 1].0;
                let (_, tail) = rest_pad.split_at_mut(first_b - cursor_bit);
                let (dst, next_rest) = tail.split_at_mut(last_b - first_b + 1);
                jobs.push(TermJob {
                    slice,
                    k_base: k_base + offset,
                    slice_start: first_b,
                    dst,
                });
                rest_pad = next_rest;
                cursor_bit = last_b + 1;
                offset = end;
            }
            jobs.into_par_iter().for_each(|job| {
                self.project_sorted_chunk(
                    job.slice,
                    job.k_base,
                    scale0,
                    scale1,
                    job.slice_start,
                    job.dst,
                );
            });
            return;
        }
        self.project_sorted_chunk(terms, k_base, scale0, scale1, region_start, region_pad);
    }

    #[allow(clippy::too_many_arguments)]
    fn project_pallas_run_3primes(
        &self,
        run: &PallasPadRun,
        k_base: usize,
        primes: &[prime_fingerprints::Prime; prime_fingerprints::COUNT],
        p_u64: &[u64; prime_fingerprints::COUNT],
        scales0: &[F; prime_fingerprints::COUNT],
        scales1: &[F; prime_fingerprints::COUNT],
        dst_run: &mut [F],
    ) {
        debug_assert_eq!(dst_run.len(), 256);
        let split = if k_base >= self.shape_rows {
            0
        } else if k_base + 256 <= self.shape_rows {
            256
        } else {
            self.shape_rows - k_base
        };
        let mut exps = [0u64; 256];
        let mut imgs = [F::ZERO; 256];
        let mut comb = [F::ZERO; 256];
        for p_idx in 0..prime_fingerprints::COUNT {
            let prime = primes[p_idx];
            let p_mod = p_u64[p_idx];
            let mut r = prime.residue(run.initial);
            for (j, exp) in exps.iter_mut().enumerate() {
                *exp = r;
                let sub = (run.sub_bits[j / 64] >> (j % 64)) & 1 != 0;
                r = prime.double_sub_mod(r, p_mod, sub);
            }
            self.powers.word_images_batch(&exps, &mut imgs);
            for v in &mut imgs {
                *v += F::ONE;
            }
            if split > 0 {
                crate::binary_field::mul_add_scalar_in_place(
                    &mut comb[..split],
                    &imgs[..split],
                    scales0[p_idx],
                );
            }
            if split < 256 {
                crate::binary_field::mul_add_scalar_in_place(
                    &mut comb[split..],
                    &imgs[split..],
                    scales1[p_idx],
                );
            }
        }
        if split > 0 {
            crate::binary_field::mul_slices(
                &self.row_low[k_base..k_base + split],
                &comb[..split],
                &mut dst_run[..split],
            );
        }
        if split < 256 {
            let r1 = k_base + split - self.shape_rows;
            crate::binary_field::mul_slices(
                &self.row_low[r1..r1 + (256 - split)],
                &comb[split..],
                &mut dst_run[split..],
            );
        }
    }

    fn project_direct(
        &self,
        announced: &[u128],
        checks: &VerifierChecks,
        target: &mut F,
    ) -> Vec<F> {
        let layout = self.layout;
        let pad_len = layout.end_word() * WORD_BITS - layout.first_bit;
        let mut padding = vec![F::ZERO; pad_len];

        let col_off = layout.column_start() - layout.first_bit;
        let round_off = layout.round_start() - layout.first_bit;
        let pallas_off = layout.pallas_start() - layout.first_bit;
        let quot_off = layout.quotient_start() - layout.first_bit;

        let (pad_prefix, rest) = padding.split_at_mut(pallas_off);
        let (pad_pallas, pad_quot) = rest.split_at_mut(quot_off - pallas_off);
        let (pad_folds, prefix_rest) = pad_prefix.split_at_mut(col_off);
        let (pad_cols, pad_rounds) = prefix_rest.split_at_mut(round_off - col_off);

        let modulus = Canonical::modulus();
        let p_u64: [u64; prime_fingerprints::COUNT] =
            std::array::from_fn(|p_idx| checks.primes[p_idx].residue(modulus));
        let mut p_scales0 = [F::ZERO; prime_fingerprints::COUNT];
        let mut p_scales1 = [F::ZERO; prime_fingerprints::COUNT];
        for p_idx in 0..prime_fingerprints::COUNT {
            let (s0, s1) = self.congruence_scales(p_idx);
            p_scales0[p_idx] = s0;
            p_scales1[p_idx] = s1;
        }
        let col_len = checks.bridge.column_terms.len();
        let q_start = 1 + col_len + checks.bridge.pad_runs.len() * 256;

        let project_pallas = || {
            let mut jobs: Vec<(&PallasPadRun, usize, &mut [F])> =
                Vec::with_capacity(checks.bridge.pad_runs.len());
            let mut rest_pallas = pad_pallas;
            let mut cursor_word = 0usize;
            for (r_idx, run) in checks.bridge.pad_runs.iter().enumerate() {
                let skip_words = run.word_idx - cursor_word;
                let (_, tail) = rest_pallas.split_at_mut(skip_words * 256);
                let (dst, next_rest) = tail.split_at_mut(256);
                jobs.push((run, 1 + col_len + r_idx * 256, dst));
                rest_pallas = next_rest;
                cursor_word = run.word_idx + 1;
            }
            #[cfg(feature = "multicore")]
            if jobs.len() >= 8 && crate::multicore::current_num_threads() > 1 {
                jobs.into_par_iter().for_each(|(run, k_base, dst)| {
                    self.project_pallas_run_3primes(
                        run,
                        k_base,
                        &checks.primes,
                        &p_u64,
                        &p_scales0,
                        &p_scales1,
                        dst,
                    );
                });
                return;
            }
            for (run, k_base, dst) in jobs {
                self.project_pallas_run_3primes(
                    run,
                    k_base,
                    &checks.primes,
                    &p_u64,
                    &p_scales0,
                    &p_scales1,
                    dst,
                );
            }
        };

        let project_other = || -> F {
            let mut local_target = F::ZERO;

            // 1. Fold trees (lane = width + layout.lane(i) -> branch 1).
            let fold_bits = layout.fold_bits().min(self.row_low.len());
            {
                let mut coeffs = [F::ZERO; WORD_BITS];
                let mut prods = [F::ZERO; WORD_BITS];
                for (i, &masked) in announced.iter().enumerate() {
                    let scale = self.branches[1] * self.lanes[layout.lane(i)];
                    for (j, dst) in coeffs[..fold_bits].iter_mut().enumerate() {
                        *dst = self.powers.bit_image(j, (masked >> j) & 1 != 0) + F::ONE;
                    }
                    crate::binary_field::mul_slices(
                        &self.row_low[..fold_bits],
                        &coeffs[..fold_bits],
                        &mut prods[..fold_bits],
                    );
                    crate::binary_field::mul_scalar_in_place(&mut prods[..fold_bits], scale);
                    let dst = &mut pad_folds[WORD_BITS * i..WORD_BITS * i + fold_bits];
                    for (d, &p) in dst.iter_mut().zip(&prods[..fold_bits]) {
                        *d += p;
                    }
                }
            }

            // 2. Three prime congruences: constant, column_terms, announced_q, prime_masked.
            let col_start = layout.column_start();
            for p_idx in 0..prime_fingerprints::COUNT {
                let prime = checks.primes[p_idx];
                let s0 = p_scales0[p_idx];
                let s1 = p_scales1[p_idx];
                let q = u128::from(prime.modulus);
                let p = u128::from(p_u64[p_idx]);
                let rhs = ((u128::from(prime.residue(checks.bridge.target))
                    + p * u128::from(checks.announced_q))
                    % q) as u64;
                let const_val = negative_image(
                    self.powers,
                    u128::from(rhs) + q * u128::from(checks.prime_masked[p_idx]),
                );
                local_target += s0 * self.row_low[0] * (const_val + F::ONE);

                // Column terms (k = 1..1 + col_len).
                const BATCH: usize = 64;
                let mut exps = [0u64; BATCH];
                let mut imgs = [F::ZERO; BATCH];
                let mut prods = [F::ZERO; BATCH];
                let mut pos = 0;
                while pos < col_len {
                    let k = 1 + pos;
                    let (scale, row_off, max_in_branch) = if k < self.shape_rows {
                        (s0, k, self.shape_rows - k)
                    } else {
                        (s1, k - self.shape_rows, col_len - pos)
                    };
                    let n = (col_len - pos).min(BATCH).min(max_in_branch);
                    let sub = &checks.bridge.column_terms[pos..pos + n];
                    for (e, &(_, c)) in exps[..n].iter_mut().zip(sub) {
                        *e = prime.residue(c);
                    }
                    self.powers.word_images_batch(&exps[..n], &mut imgs[..n]);
                    for v in &mut imgs[..n] {
                        *v += F::ONE;
                    }
                    crate::binary_field::mul_slices(
                        &self.row_low[row_off..row_off + n],
                        &imgs[..n],
                        &mut prods[..n],
                    );
                    crate::binary_field::mul_scalar_in_place(&mut prods[..n], scale);
                    for (&(bit, _), &prod) in sub.iter().zip(&prods[..n]) {
                        pad_cols[bit - col_start] += prod;
                    }
                    pos += n;
                }

                // Announced quotient terms (k = q_start..q_start + QUOTIENT_BITS).
                let mut q_exps = [0u64; QUOTIENT_BITS];
                let mut q_imgs = [F::ZERO; QUOTIENT_BITS];
                for (j, exp) in q_exps.iter_mut().enumerate() {
                    let residue = (p << j) % q;
                    let coefficient = if (checks.announced_q >> j) & 1 == 0 {
                        (q - residue) % q
                    } else {
                        residue
                    };
                    *exp = coefficient as u64;
                }
                self.powers.word_images_batch(&q_exps, &mut q_imgs);
                for (j, &img) in q_imgs.iter().enumerate() {
                    let weight = self.branch_weight(q_start + j, s0, s1);
                    pad_quot[j] += weight * (img + F::ONE);
                }

                // Prime masked quotient terms (k = q_start + QUOTIENT_BITS.. +QUOTIENT_BITS).
                let masked = checks.prime_masked[p_idx];
                let q_off = 64 * (1 + p_idx);
                for j in 0..QUOTIENT_BITS {
                    let exponent = u128::from(prime.modulus) << j;
                    let img = if (masked >> j) & 1 == 0 {
                        negative_image(self.powers, exponent)
                    } else {
                        self.powers.at(exponent)
                    };
                    let weight = self.branch_weight(q_start + QUOTIENT_BITS + j, s0, s1);
                    pad_quot[q_off + j] += weight * (img + F::ONE);
                }
            }

            // 3. Two fp64 equation congruences.
            let target_coords = checks.equation.target.raw_coordinates();
            for (coord, &target_coord) in target_coords.iter().enumerate() {
                let (s0, s1) = self.congruence_scales(prime_fingerprints::COUNT + coord);
                let masked = checks.fp64_masked[coord];
                let const_val = negative_image(
                    self.powers,
                    u128::from(target_coord) + u128::from(MODULUS) * u128::from(masked),
                );
                local_target += s0 * self.row_low[0] * (const_val + F::ONE);

                let terms = &checks.equation.terms[coord];
                let folds_end = checks.equation.folds_end[coord];
                let rounds_end = checks.equation.rounds_end[coord];
                self.project_sorted_terms(
                    &terms[..folds_end],
                    1,
                    s0,
                    s1,
                    layout.first_bit,
                    pad_folds,
                );
                self.project_sorted_terms(
                    &terms[folds_end..rounds_end],
                    1 + folds_end,
                    s0,
                    s1,
                    layout.round_start(),
                    pad_rounds,
                );
                self.project_sorted_terms(
                    &terms[rounds_end..],
                    1 + rounds_end,
                    s0,
                    s1,
                    col_start,
                    pad_cols,
                );

                let q_off = 64 * (1 + prime_fingerprints::COUNT + coord);
                for j in 0..QUOTIENT_BITS {
                    let exponent = u128::from(MODULUS) << j;
                    let img = if (masked >> j) & 1 == 0 {
                        negative_image(self.powers, exponent)
                    } else {
                        self.powers.at(exponent)
                    };
                    let weight = self.branch_weight(1 + terms.len() + j, s0, s1);
                    pad_quot[q_off + j] += weight * (img + F::ONE);
                }
            }

            local_target
        };

        let ((), local_target) = crate::multicore::join(project_pallas, project_other);
        *target += local_target;
        padding
    }
}

pub(super) fn reduce(
    exchange: &mut Exchange<'_>,
    layout: Layout,
    claim: &Claim<'_>,
    prover: Option<Prover<'_>>,
) -> Option<SumClaimGf<'static>> {
    // The verifier runs this too, and must not need a clock.
    let timing = prover.is_some() && std::env::var_os("HALO2_BITZ_OPENING_TIMINGS").is_some();
    let now = || timing.then(Instant::now);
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
            prover.as_ref().map(|p| match claim.rows {
                RowWeights::U128(rows) => integer_folds_prefix(p.data, shape, rows, active_columns),
                RowWeights::U64(rows) => {
                    integer_folds::integer_folds_prefix_u64(p.data, shape, rows, active_columns)
                }
            }),
            None,
        ),
    };
    // Only the low-memory prover passes row factors, so the verifier never
    // takes a low-memory branch.
    let lowmem = row_factors.is_some();
    let padded = prover.as_ref().map(|p| p.padded);
    let verifier_direct =
        cfg!(feature = "experimental-circuit") && prover.is_none() && row_factors.is_none();
    let mut announced = Vec::with_capacity(layout.folds());
    let mut trees = if verifier_direct {
        Vec::new()
    } else {
        Vec::with_capacity(layout.folds() + 2 * CONGRUENCES)
    };
    for i in 0..layout.folds() {
        let start = layout.first_bit + WORD_BITS * i;
        let bits = layout.fold_bits();
        let masked = exchange.integer(bits.div_ceil(8), || {
            folds.as_ref().unwrap()[i % active_columns][i / active_columns]
                ^ word(padded.unwrap(), start, bits)
        })?;
        if masked > low_bits(bits) {
            return None;
        }
        announced.push(masked);
        if !verifier_direct {
            let factors = (0..bits)
                .map(|j| {
                    let image = if cfg!(feature = "experimental-circuit") {
                        powers.bit_image(j, (masked >> j) & 1 != 0)
                    } else {
                        let exponent = 1u128 << j;
                        if (masked >> j) & 1 == 0 {
                            negative_image(powers, exponent)
                        } else {
                            powers.at(exponent)
                        }
                    };
                    Factor::power(start + j, image)
                })
                .collect();
            trees.push(Tree {
                lane: width + layout.lane(i),
                factors,
            });
        }
    }
    let folded = now();
    let verifier_checks = if verifier_direct {
        let bridge = pallas_bridge_compact(layout, claim, None);
        let pad = layout.quotient_start();
        let announced_q = masked_quotient(exchange, pad, None)?;
        let primes = prime_fingerprints::sample(&mut exchange.transcript);
        let mut prime_masked = [0u64; prime_fingerprints::COUNT];
        for (i, dst) in prime_masked.iter_mut().enumerate() {
            *dst = masked_quotient(exchange, pad + 64 * (1 + i), None)?;
        }
        let equation = fp64_equation(layout, claim, &announced);
        let mut fp64_masked = [0u64; COORDINATES];
        for (i, dst) in fp64_masked.iter_mut().enumerate() {
            let start = pad + 64 * (1 + prime_fingerprints::COUNT + i);
            *dst = masked_quotient(exchange, start, None)?;
        }
        let prime_len =
            1 + bridge.column_terms.len() + bridge.pad_runs.len() * 256 + 2 * QUOTIENT_BITS;
        if prime_len > 2 * shape.rows()
            || equation
                .terms
                .iter()
                .any(|terms| 1 + terms.len() + QUOTIENT_BITS > 2 * shape.rows())
        {
            return None;
        }
        Some(VerifierChecks {
            bridge,
            announced_q,
            primes,
            prime_masked,
            equation,
            fp64_masked,
        })
    } else {
        let mut checks = fingerprint_bridge(exchange, layout, powers, claim, padded)?;
        let equation = fp64_equation(layout, claim, &announced);
        for (i, (terms, target)) in equation
            .terms
            .iter()
            .zip(equation.target.coordinates())
            .enumerate()
        {
            let start = layout.quotient_start() + 64 * (1 + prime_fingerprints::COUNT + i);
            checks.push(congruence(
                exchange,
                powers,
                terms,
                target as u64,
                MODULUS,
                start,
                padded,
            )?);
        }
        drop(equation);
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
        None
    };
    let prepared = now();
    let stored;
    let computed;
    let verifier_fused =
        crate::binary_field::opt_f_enabled() && prover.is_none() && row_factors.is_none();
    let images = if verifier_fused {
        gkr::Images::Stored(&[])
    } else {
        match row_factors {
            Some(factors) => {
                computed = move |fold: usize, row: usize| {
                    integer_folds::factored_image(powers, factors, fold, row)
                };
                gkr::Images::Computed(2, &computed)
            }
            None => {
                stored = match claim.rows {
                    RowWeights::U128(rows) => row_images(powers, rows),
                    RowWeights::U64(rows) => integer_folds::row_images_u64(powers, rows),
                };
                gkr::Images::Stored(&stored)
            }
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
    let pad_len = layout.end_word() * WORD_BITS - layout.first_bit;
    let mut padding = if let Some(checks) = verifier_checks {
        let proj = VerifierProjection {
            layout,
            powers,
            branches,
            lanes: &lanes,
            row_low: &row_low,
            shape_rows: shape.rows(),
            columns,
        };
        proj.project_direct(&announced, &checks, &mut target)
    } else if cfg!(feature = "experimental-circuit") && !lowmem {
        project_aux_trees_batched(
            &trees,
            &branches,
            &lanes,
            width,
            &row_low,
            layout.first_bit,
            pad_len,
            &mut target,
        )
    } else {
        let mut padding = vec![F::ZERO; pad_len];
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
        padding
    };
    let mut result = if let Some(factors) = row_factors {
        drop(row_low);
        integer_folds::factored_row_claim(
            shape,
            factors,
            powers,
            &data_point,
            target,
            active_columns,
            branches[0],
        )
    } else if verifier_fused {
        let mut result = integer_folds::fused_row_claim_with_rows(
            shape,
            powers,
            claim.rows,
            &data_point,
            row_low,
            target,
            branches[0],
        )?;
        let [(_, columns)] = result.terms.as_mut_slice() else {
            unreachable!()
        };
        columns[active_columns..].fill(F::ZERO);
        result
    } else {
        drop(row_low);
        let mut result = row_claim(shape, images, &data_point, target)?;
        let [(rows, columns)] = result.terms.as_mut_slice() else {
            unreachable!()
        };
        columns[active_columns..].fill(F::ZERO);
        if crate::binary_field::opt_f_enabled() {
            crate::binary_field::mul_scalar_in_place(rows, branches[0]);
        } else {
            rows.iter_mut().for_each(|row| *row *= branches[0]);
        }
        result
    };
    // The data forest sees zeroes at pad addresses. Remove its weights
    // there before opening the actual padded witness.
    if cfg!(feature = "experimental-circuit") && result.row_term.is_none() {
        let Some((rows, columns)) = result.terms.first() else {
            unreachable!("one row claim term");
        };
        let shape_rows = shape.rows();
        let mut bit = layout.first_bit;
        let mut rem = padding.as_mut_slice();
        while !rem.is_empty() {
            let col = bit / shape_rows;
            let row = bit % shape_rows;
            let span = (shape_rows - row).min(rem.len());
            let (part, rest) = rem.split_at_mut(span);
            let col_val = columns[col];
            if col_val != F::ZERO {
                crate::binary_field::mul_add_scalar_in_place(part, &rows[row..row + span], col_val);
            }
            bit += span;
            rem = rest;
        }
    } else {
        #[cfg(feature = "multicore")]
        if padding.len() >= 4096
            && cfg!(feature = "experimental-circuit")
            && crate::multicore::current_num_threads() > 1
        {
            let first_bit = layout.first_bit;
            let shape_rows = shape.rows();
            let min_len = padding.len().div_ceil(12).max(2048);
            padding
                .par_iter_mut()
                .enumerate()
                .with_min_len(min_len)
                .for_each(|(offset, weight)| {
                    let bit = first_bit + offset;
                    let (row, column) = (bit % shape_rows, bit / shape_rows);
                    *weight += match (&result.row_term, result.terms.first()) {
                        (Some((rows, columns)), _) => rows(row) * columns[column],
                        (None, Some((rows, columns))) => rows[row] * columns[column],
                        (None, None) => unreachable!("one row claim term"),
                    };
                });
        } else {
            for (offset, weight) in padding.iter_mut().enumerate() {
                let bit = layout.first_bit + offset;
                let (row, column) = (bit % shape_rows_val(shape), bit / shape_rows_val(shape));
                *weight += match (&result.row_term, result.terms.first()) {
                    (Some((rows, columns)), _) => rows(row) * columns[column],
                    (None, Some((rows, columns))) => rows[row] * columns[column],
                    (None, None) => unreachable!("one row claim term"),
                };
            }
        }
        #[cfg(not(feature = "multicore"))]
        for (offset, weight) in padding.iter_mut().enumerate() {
            let bit = layout.first_bit + offset;
            let (row, column) = (bit % shape.rows(), bit / shape.rows());
            *weight += match (&result.row_term, result.terms.first()) {
                (Some((rows, columns)), _) => rows(row) * columns[column],
                (None, Some((rows, columns))) => rows[row] * columns[column],
                (None, None) => unreachable!("one row claim term"),
            };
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
        let factors = congruence(
            &mut exchange,
            &POWERS,
            &terms,
            3,
            MODULUS,
            pad_address,
            Some(&witness),
        )
        .unwrap();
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
    fn batched_aux_projection_and_fused_row_claim_match_reference() {
        let shape = Shape::new(11, 3).unwrap(); // 2048 rows x 8 cols
        let width = shape.columns() * FOLD_LANES;
        let row_point: Vec<F> = (0..shape.log_rows())
            .map(|i| F::from_bits(((i + 3) as u128).wrapping_mul(0x9e37_79b9_7f4a_7c15)))
            .collect();
        let row_low = equality_table(&row_point);
        let lane_point: Vec<F> = (0..shape.columns_log + FOLD_LOG)
            .map(|i| F::from_bits(((i + 7) as u128).wrapping_mul(0x2360_ed05_1fc6_5da4)))
            .collect();
        let lanes = equality_table(&lane_point);
        let branch = F::from_bits(0x1234_5678_9abc_def1);
        let branches = [F::ONE + branch, branch];
        let first_bit = 1024usize;
        let pad_len = 4096usize;

        // Build >4096 factors across multiple trees (both Some and None addresses,
        // including zero coefficients and constant F::ONE).
        let mut trees = Vec::new();
        for t in 0..4usize {
            let mut factors = Vec::with_capacity(1500);
            for i in 0..1500usize {
                let f = match i % 7 {
                    0 => Factor::constant(F::ONE),
                    1 => Factor::constant(F::from_bits((i * 131 + t * 17 + 5) as u128)),
                    2 => Factor::power(first_bit + (i * 3 + t) % pad_len, F::ONE), // coeff == 0
                    _ => Factor::power(
                        first_bit + (i * 19 + t * 37) % pad_len,
                        F::from_bits(
                            ((i + 1) as u128).wrapping_mul(0x5851_f42d_4c95_7f2d) ^ (t as u128),
                        ),
                    ),
                };
                factors.push(f);
            }
            trees.push(Tree {
                lane: (t * 5) % (2 * width),
                factors,
            });
        }

        let mut expected_target = F::from_bits(0xdead_beef);
        let mut expected_pad = vec![F::ZERO; pad_len];
        for tree in &trees {
            let scale = branches[tree.lane / width] * lanes[tree.lane % width];
            for (i, &factor) in tree.factors.iter().enumerate().take(row_low.len()) {
                expected_target +=
                    project_factor(factor, scale * row_low[i], first_bit, &mut expected_pad);
            }
        }

        let mut got_target = F::from_bits(0xdead_beef);
        let got_pad = project_aux_trees_batched(
            &trees,
            &branches,
            &lanes,
            width,
            &row_low,
            first_bit,
            pad_len,
            &mut got_target,
        );
        assert_eq!(got_target, expected_target);
        assert_eq!(got_pad, expected_pad);

        // Verify fused_row_claim_with_rows against row_images + row_claim + scale.
        let mut data_point = lane_point;
        data_point.extend_from_slice(&row_point);
        let rows_u64 = [
            (0..shape.rows())
                .map(|i| (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
                .collect::<Vec<_>>(),
            (0..shape.rows())
                .map(|i| (i as u64).wrapping_mul(0x5851_f42d_4c95_7f2d) ^ 0x55aa)
                .collect::<Vec<_>>(),
        ];
        let stored = integer_folds::row_images_u64(&POWERS, &rows_u64);
        let mut expected_claim = row_claim(
            shape,
            gkr::Images::Stored(&stored),
            &data_point,
            expected_target,
        )
        .unwrap();
        expected_claim.terms[0]
            .0
            .iter_mut()
            .for_each(|v| *v *= branches[0]);

        let got_claim = integer_folds::fused_row_claim_with_rows(
            shape,
            &POWERS,
            RowWeights::U64(&rows_u64),
            &data_point,
            row_low,
            expected_target,
            branches[0],
        )
        .unwrap();
        assert_eq!(got_claim.target, expected_claim.target);
        assert_eq!(got_claim.terms, expected_claim.terms);
    }

    #[test]
    fn direct_verifier_projection_matches_reference_including_branch_straddling() {
        use crate::{BinaryCircuit, HinokiKey, InstanceShape, InstanceValue, OpeningProfile};
        use halo2_proofs::{
            circuit::{Layouter, SimpleFloorPlanner, Value},
            plonk::{Advice, Circuit, Column, ConstraintSystem, Error, Instance, Selector},
            poly::Rotation,
        };

        #[derive(Clone)]
        struct Cfg {
            a: Column<Advice>,
            b: Column<Advice>,
            c: Column<Advice>,
            q: Selector,
            pub_col: Column<Instance>,
        }
        struct TinyCircuit;
        impl Circuit<Fp> for TinyCircuit {
            type Config = Cfg;
            type FloorPlanner = SimpleFloorPlanner;
            fn without_witnesses(&self) -> Self {
                Self
            }
            fn configure(meta: &mut ConstraintSystem<Fp>) -> Cfg {
                let a = meta.advice_column();
                let b = meta.advice_column();
                let c = meta.advice_column();
                let q = meta.selector();
                let pub_col = meta.instance_column();
                meta.enable_equality(c);
                meta.enable_equality(pub_col);
                meta.create_gate("mul", |meta| {
                    let q = meta.query_selector(q);
                    let a = meta.query_advice(a, Rotation::cur());
                    let b = meta.query_advice(b, Rotation::cur());
                    let c = meta.query_advice(c, Rotation::cur());
                    vec![
                        q.clone() * (a.clone() * b.clone() - c.clone()),
                        q * (a.clone() * b.clone() * c - a * b * Fp::from(6)),
                    ]
                });
                Cfg {
                    a,
                    b,
                    c,
                    q,
                    pub_col,
                }
            }
            fn synthesize(&self, cfg: Cfg, mut layouter: impl Layouter<Fp>) -> Result<(), Error> {
                let cell = layouter.assign_region(
                    || "r",
                    |mut r| {
                        let mut first = None;
                        for row in 0..64 {
                            cfg.q.enable(&mut r, row)?;
                            r.assign_advice(|| "a", cfg.a, row, || Value::known(Fp::from(2)))?;
                            r.assign_advice(|| "b", cfg.b, row, || Value::known(Fp::from(3)))?;
                            let c =
                                r.assign_advice(|| "c", cfg.c, row, || Value::known(Fp::from(6)))?;
                            if row == 0 {
                                first = Some(c);
                            }
                        }
                        Ok(first.unwrap())
                    },
                )?;
                layouter.constrain_instance(cell.cell(), cfg.pub_col, 0)
            }
        }

        let profile = OpeningProfile {
            ladder: "beep-mask-pallas-compact:4-6",
            row_log: Some(15),
            recursive_k: 4,
            query_grinding: 0,
            final_log: 5,
        };
        let key = HinokiKey::from_circuit_with_separated_binary(
            7,
            &TinyCircuit,
            b"bitz direct test",
            InstanceShape::new([[InstanceValue::Field]]),
            BinaryCircuit::default(),
            profile,
        )
        .unwrap();
        let pallas = key.pallas_layout();
        assert!(pallas.words() >= 20, "pallas.words()={}", pallas.words());

        // Test BOTH normal (all congruences <= shape.rows()) and branch-straddling
        // (prime_len > shape.rows() straddling mid-PallasPadRun, AND fp64_len > shape.rows()
        // straddling mid-equation!) geometries, including zero entries in pallas_weights.
        let mut saw_prime_straddle = false;
        let mut saw_fp64_straddle = false;
        for (rows_log, columns_log, column_bits) in [
            (13, 4, 30), // 8192 rows, 16 cols -> normal (neither straddles)
            (12, 4, 30), // 4096 rows, 16 cols -> BOTH prime_len (~6625) and fp64_len (~7278) straddle 4096!
        ] {
            let shape = Shape::new(rows_log, columns_log).unwrap();
            let witness_bits = 256;
            let layout =
                Layout::new(shape, witness_bits, pallas, column_bits, None).expect("valid layout");
            let shape = layout.shape;
            let columns = shape.columns();
            let width = columns * FOLD_LANES;

            let rows_u64 = [vec![1u64; shape.rows()], vec![2u64; shape.rows()]];
            let col_weights: Vec<Fq2> = (0..layout.active_columns)
                .map(|i| Fq2::from_coordinates([i as u128 * 17 + 5, i as u128 * 11 + 3]))
                .collect();
            let round_weights: Vec<Fq2> = (0..2 * shape.log_bits())
                .map(|i| Fq2::from_coordinates([i as u128 * 29 + 7, i as u128 * 13 + 1]))
                .collect();
            let bridge_weights: [Fq2; COLUMNS] = std::array::from_fn(|i| {
                Fq2::from_coordinates([i as u128 * 31 + 11, i as u128 * 19 + 9])
            });
            let announced_columns: [u64; COLUMNS] = std::array::from_fn(|i| {
                ((i as u64 + 3) * 0x1234_5678) & ((1u64 << column_bits) - 1)
            });
            // Include zero pallas_weights to test non-contiguous run.word_idx gaps!
            let pallas_weights: Vec<Fp> = (0..pallas.words())
                .map(|i| {
                    if i % 7 == 3 {
                        Fp::ZERO
                    } else {
                        Fp::from((i as u64 + 1) * 0x9e37_79b9) * Fp::from(0x5851_f42d)
                    }
                })
                .collect();
            let claim = Claim {
                rows: RowWeights::U64(&rows_u64),
                row_factors: None,
                columns: &col_weights,
                terminal: Fq2::from_coordinates([123_456, 789_012]),
                round_weights: &round_weights,
                bridge_weights: &bridge_weights,
                announced_columns: &announced_columns,
                pallas_target: Fp::from(0xabcd_ef01_2345_6789u64),
                pallas_weights: &pallas_weights,
            };

            let announced: Vec<u128> = (0..layout.folds())
                .map(|i| {
                    ((i as u128 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15))
                        & low_bits(layout.fold_bits())
                })
                .collect();
            let announced_q = 0x12_3456u64 & (QUOTIENT_LIMIT - 1);
            let mut t = Blake2sTranscript::with_domain("direct projection test");
            let primes = prime_fingerprints::sample(&mut t);
            let prime_masked = [0x01_2345, 0x23_4567, 0x34_5678];
            let fp64_masked = [0x11_2233, 0x22_3344];

            let bridge = pallas_bridge_compact(layout, &claim, None);
            let equation = fp64_equation(layout, &claim, &announced);
            let pad = layout.quotient_start();
            let modulus = Canonical::modulus();

            let prime_len =
                1 + bridge.column_terms.len() + bridge.pad_runs.len() * 256 + 2 * QUOTIENT_BITS;
            if prime_len > shape.rows() {
                saw_prime_straddle = true;
            }
            if equation
                .terms
                .iter()
                .any(|terms| 1 + terms.len() + QUOTIENT_BITS > shape.rows())
            {
                saw_fp64_straddle = true;
            }

            // Build reference Factor trees identically to bitz::reduce's reference path.
            let mut ref_trees = Vec::new();
            for (i, &masked) in announced.iter().enumerate() {
                let start = layout.first_bit + WORD_BITS * i;
                let bits = layout.fold_bits();
                let factors = (0..bits)
                    .map(|j| Factor::power(start + j, POWERS.bit_image(j, (masked >> j) & 1 != 0)))
                    .collect();
                ref_trees.push(Tree {
                    lane: width + layout.lane(i),
                    factors,
                });
            }
            let mut ref_checks: Vec<Vec<Factor>> = primes
                .iter()
                .enumerate()
                .map(|(i, &prime)| {
                    build_prime_factors_verifier(
                        &POWERS,
                        &bridge,
                        announced_q,
                        pad,
                        modulus,
                        prime,
                        i,
                        prime_masked[i],
                    )
                })
                .collect();
            for (coord, (terms, target_c)) in equation
                .terms
                .iter()
                .zip(equation.target.coordinates())
                .enumerate()
            {
                let masked = fp64_masked[coord];
                let mut factors = Vec::with_capacity(terms.len() + QUOTIENT_BITS + 1);
                factors.push(Factor::constant(negative_image(
                    &POWERS,
                    target_c + u128::from(MODULUS) * u128::from(masked),
                )));
                for &(bit, coeff) in terms {
                    factors.push(Factor::power(bit, POWERS.word_image(coeff)));
                }
                let q_pad = pad + 64 * (1 + prime_fingerprints::COUNT + coord);
                for j in 0..QUOTIENT_BITS {
                    let exponent = u128::from(MODULUS) << j;
                    let image = if (masked >> j) & 1 == 0 {
                        negative_image(&POWERS, exponent)
                    } else {
                        POWERS.at(exponent)
                    };
                    factors.push(Factor::power(q_pad + j, image));
                }
                ref_checks.push(factors);
            }
            for (i, mut factors) in ref_checks.into_iter().enumerate() {
                assert!(factors.len() <= 2 * shape.rows());
                let lane = COORDINATES * columns + i;
                if factors.len() > shape.rows() {
                    let tail = factors.split_off(shape.rows());
                    ref_trees.push(Tree {
                        lane: width + lane,
                        factors: tail,
                    });
                }
                ref_trees.push(Tree { lane, factors });
            }

            let row_point: Vec<F> = (0..shape.log_rows())
                .map(|i| F::from_bits(((i + 3) as u128).wrapping_mul(0x9e37_79b9_7f4a_7c15)))
                .collect();
            let row_low = equality_table(&row_point);
            let lane_point: Vec<F> = (0..shape.columns_log + FOLD_LOG)
                .map(|i| F::from_bits(((i + 7) as u128).wrapping_mul(0x2360_ed05_1fc6_5da4)))
                .collect();
            let lanes = equality_table(&lane_point);
            let branch = F::from_bits(0x1234_5678_9abc_def1);
            let branches = [F::ONE + branch, branch];

            let pad_len = layout.end_word() * WORD_BITS - layout.first_bit;
            let mut expected_target = F::from_bits(0xfeed_face);
            let mut expected_pad = vec![F::ZERO; pad_len];
            for tree in &ref_trees {
                let scale = branches[tree.lane / width] * lanes[tree.lane % width];
                for (i, &factor) in tree.factors.iter().enumerate().take(row_low.len()) {
                    expected_target += project_factor(
                        factor,
                        scale * row_low[i],
                        layout.first_bit,
                        &mut expected_pad,
                    );
                }
            }

            let checks = VerifierChecks {
                bridge,
                announced_q,
                primes,
                prime_masked,
                equation,
                fp64_masked,
            };
            let proj = VerifierProjection {
                layout,
                powers: &POWERS,
                branches,
                lanes: &lanes,
                row_low: &row_low,
                shape_rows: shape.rows(),
                columns,
            };
            let mut got_target = F::from_bits(0xfeed_face);
            let got_pad = proj.project_direct(&announced, &checks, &mut got_target);

            assert_eq!(got_target, expected_target, "rows_log={rows_log}");
            assert_eq!(got_pad, expected_pad, "rows_log={rows_log}");
        }
        assert!(
            saw_prime_straddle,
            "expected prime congruence to straddle shape.rows()"
        );
        assert!(
            saw_fp64_straddle,
            "expected fp64 congruence to straddle shape.rows()"
        );
    }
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

fn project_factor_slice(
    scale: F,
    row_weights: &[F],
    factors: &[Factor],
    start: usize,
    padding: &mut [F],
    target: &mut F,
) {
    debug_assert_eq!(row_weights.len(), factors.len());
    const CHUNK: usize = 256;
    let mut coeffs = [F::ZERO; CHUNK];
    let mut prods = [F::ZERO; CHUNK];
    let mut base = 0;
    while base < factors.len() {
        let len = (factors.len() - base).min(CHUNK);
        let fchunk = &factors[base..base + len];
        for (dst, factor) in coeffs[..len].iter_mut().zip(fchunk) {
            let c = F::from_bytes(factor.coefficient);
            *dst = match factor.address {
                Some(_) => c,
                None => c + F::ONE,
            };
        }
        crate::binary_field::mul_slices(
            &row_weights[base..base + len],
            &coeffs[..len],
            &mut prods[..len],
        );
        crate::binary_field::mul_scalar_in_place(&mut prods[..len], scale);
        for (factor, &prod) in fchunk.iter().zip(&prods[..len]) {
            match factor.address {
                Some(bit) => {
                    if factor.coefficient != [0u8; 16] {
                        padding[(bit.get() - 1) as usize - start] += prod;
                    }
                }
                None => {
                    *target += prod;
                }
            }
        }
        base += len;
    }
}

#[allow(clippy::too_many_arguments)]
fn project_aux_trees_batched(
    trees: &[Tree],
    branches: &[F; 2],
    lanes: &[F],
    width: usize,
    row_low: &[F],
    first_bit: usize,
    pad_len: usize,
    target: &mut F,
) -> Vec<F> {
    const UNIT: usize = 1024;
    let mut units: Vec<(F, usize, &[Factor])> = Vec::with_capacity(trees.len() + 192);
    #[cfg(feature = "multicore")]
    let mut total_factors = 0usize;
    for tree in trees {
        let scale = branches[tree.lane / width] * lanes[tree.lane % width];
        let take = tree.factors.len().min(row_low.len());
        #[cfg(feature = "multicore")]
        {
            total_factors += take;
        }
        let mut offset = 0;
        while offset < take {
            let end = (offset + UNIT).min(take);
            units.push((scale, offset, &tree.factors[offset..end]));
            offset = end;
        }
    }

    #[cfg(feature = "multicore")]
    {
        let threads = crate::multicore::current_num_threads();
        if threads > 1 && total_factors >= 4096 && units.len() >= 4 {
            let num_workers = threads.min(8).min(units.len());
            let next_unit = AtomicUsize::new(0);
            let mut accs: Vec<(Vec<F>, F)> = (0..num_workers)
                .into_par_iter()
                .map(|_| {
                    let mut local_pad = vec![F::ZERO; pad_len];
                    let mut local_target = F::ZERO;
                    loop {
                        let idx = next_unit.fetch_add(1, Ordering::Relaxed);
                        if idx >= units.len() {
                            break;
                        }
                        let (scale, offset, slice) = units[idx];
                        project_factor_slice(
                            scale,
                            &row_low[offset..offset + slice.len()],
                            slice,
                            first_bit,
                            &mut local_pad,
                            &mut local_target,
                        );
                    }
                    (local_pad, local_target)
                })
                .collect();
            for &(_, local_t) in &accs {
                *target += local_t;
            }
            let (first, rest) = accs.split_first_mut().unwrap();
            first
                .0
                .par_chunks_mut(4096)
                .enumerate()
                .for_each(|(c, dst)| {
                    let start = c * 4096;
                    let end = start + dst.len();
                    for (src, _) in rest.iter() {
                        for (d, &s) in dst.iter_mut().zip(&src[start..end]) {
                            *d += s;
                        }
                    }
                });
            return accs.into_iter().next().unwrap().0;
        }
    }

    let mut padding = vec![F::ZERO; pad_len];
    for (scale, offset, slice) in units {
        project_factor_slice(
            scale,
            &row_low[offset..offset + slice.len()],
            slice,
            first_bit,
            &mut padding,
            target,
        );
    }
    padding
}

#[cfg(feature = "multicore")]
#[inline]
fn shape_rows_val(shape: Shape) -> usize {
    shape.rows()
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
