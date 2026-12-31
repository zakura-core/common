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
    integer_folds::{POWERS, Powers, fold_claim, integer_folds_prefix, row_images},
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

fn finish_congruence(
    powers: &Powers,
    mut factors: Vec<Factor>,
    masked: u64,
    target: u64,
    modulus: u64,
    pad: usize,
) -> Vec<Factor> {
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
    factors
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
    let PreparedCongruence { clear, factors } = prepared;
    let masked = masked_quotient(exchange, pad, clear)?;
    Some(finish_congruence(
        powers, factors, masked, target, modulus, pad,
    ))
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
    let prepared: Vec<_> = primes.into_par_iter().map(prepare).collect();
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

/// Verifier state after replaying the entire BitZ reduction transcript.
/// Advancing the transcript depends only on the layout and proof bytes, so
/// the verifier can compute `completed_verifier_digest()` up front and run
/// the heavy arithmetic projections concurrently with the binary claim.
pub(crate) struct ReplayedReduction {
    announced: Vec<u128>,
    pallas_quotient: u64,
    primes: [prime_fingerprints::Prime; prime_fingerprints::COUNT],
    prime_quots: [u64; prime_fingerprints::COUNT],
    coord_quots: [u64; COORDINATES],
    data_point: Vec<F>,
    branch: F,
    target: F,
    mask_weights: Vec<F>,
}

pub(super) fn replay_verify(
    exchange: &mut Exchange<'_>,
    layout: Layout,
) -> Option<ReplayedReduction> {
    let powers = &*POWERS;
    let shape = layout.shape;
    let bits = layout.fold_bits();
    let width_bytes = bits.div_ceil(8);
    let masked_folds = exchange.fixed_width_group(width_bytes, layout.folds(), |_, _| None)?;
    let mut announced = Vec::with_capacity(layout.folds());
    for bytes in masked_folds {
        let mut encoded = [0; size_of::<u128>()];
        encoded[..width_bytes].copy_from_slice(bytes);
        let masked = u128::from_le_bytes(encoded);
        if masked > low_bits(bits) {
            return None;
        }
        announced.push(masked);
    }
    let pad = layout.quotient_start();
    let pallas_quotient = masked_quotient(exchange, pad, None)?;
    let primes = prime_fingerprints::sample(&mut exchange.transcript);
    let mut prime_quots = [0u64; prime_fingerprints::COUNT];
    for (i, slot) in prime_quots.iter_mut().enumerate() {
        *slot = masked_quotient(exchange, pad + 64 * (1 + i), None)?;
    }
    let mut coord_quots = [0u64; COORDINATES];
    for (i, slot) in coord_quots.iter_mut().enumerate() {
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
        layout.active_columns,
        gkr::Images::Stored(&[]),
        None,
        point,
        gkr::transcript_masks::Affine::public(root),
        &mut masks,
        gkr::WitnessProducts::Reuse,
    )?;
    let (target, mask_weights) = masks.finish(exchange, terminal)?;
    Some(ReplayedReduction {
        announced,
        pallas_quotient,
        primes,
        prime_quots,
        coord_quots,
        data_point,
        branch,
        target,
        mask_weights,
    })
}

pub(super) fn finish_verify(
    replayed: ReplayedReduction,
    layout: Layout,
    claim: &Claim<'_>,
) -> Option<SumClaimGf<'static>> {
    let ReplayedReduction {
        announced,
        pallas_quotient,
        primes,
        prime_quots,
        coord_quots,
        data_point,
        branch,
        mut target,
        mask_weights,
    } = replayed;
    let powers = &*POWERS;
    let shape = layout.shape;
    let columns = shape.columns();
    let active_columns = layout.active_columns;
    let width = columns * FOLD_LANES;
    let bits = layout.fold_bits();
    let pad = layout.quotient_start();
    let modulus = Canonical::modulus();

    let build_prime_checks = || -> Option<Vec<Vec<Factor>>> {
        let (terms, bridge_target) = pallas_bridge(layout, claim);
        primes
            .into_par_iter()
            .enumerate()
            .map(|(i, prime)| {
                let q = u128::from(prime.modulus);
                let p = u128::from(prime.residue(modulus));
                let rhs = ((u128::from(prime.residue(bridge_target))
                    + p * u128::from(pallas_quotient))
                    % q) as u64;
                let mut residues: Vec<_> = terms
                    .iter()
                    .map(|&(bit, value)| (bit, prime.residue(value)))
                    .collect();
                for j in 0..QUOTIENT_BITS {
                    let residue = (p << j) % q;
                    let coefficient = if (pallas_quotient >> j) & 1 == 0 {
                        (q - residue) % q
                    } else {
                        residue
                    };
                    residues.push((pad + j, coefficient as u64));
                }
                let prepared = prepare_congruence(powers, &residues, rhs, prime.modulus, None)?;
                Some(finish_congruence(
                    powers,
                    prepared.factors,
                    prime_quots[i],
                    rhs,
                    prime.modulus,
                    pad + 64 * (1 + i),
                ))
            })
            .collect()
    };
    let build_fp64_checks = || -> Option<[Vec<Factor>; COORDINATES]> {
        let equation = fp64_equation(layout, claim, &announced);
        let targets = equation.target.coordinates().map(|t| t as u64);
        let mut checks = Vec::with_capacity(COORDINATES);
        for i in 0..COORDINATES {
            let prepared =
                prepare_congruence(powers, &equation.terms[i], targets[i], MODULUS, None)?;
            checks.push(finish_congruence(
                powers,
                prepared.factors,
                coord_quots[i],
                targets[i],
                MODULUS,
                pad + 64 * (1 + prime_fingerprints::COUNT + i),
            ));
        }
        checks.try_into().ok()
    };

    let (stored, (prime_checks, fp64_checks)) = crate::multicore::join(
        || row_images(powers, claim.rows),
        || crate::multicore::join(build_prime_checks, build_fp64_checks),
    );
    let mut checks = prime_checks?;
    checks.extend(fp64_checks?);

    let mut trees = Vec::with_capacity(layout.folds() + 2 * CONGRUENCES);
    for (i, &masked) in announced.iter().enumerate() {
        let start = layout.first_bit + WORD_BITS * i;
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

    let images = gkr::Images::Stored(&stored);
    let (lane_point, row_point) = data_point.split_at(shape.columns_log + FOLD_LOG);
    let lanes = equality_table(lane_point);
    let row_weights = equality_table(row_point);
    let branches = [F::ONE + branch, branch];
    let mut padding = vec![F::ZERO; layout.end_word() * WORD_BITS - layout.first_bit];
    for tree in trees {
        let scale = branches[tree.lane / width] * lanes[tree.lane % width];
        for (i, factor) in tree.factors.into_iter().enumerate().take(row_weights.len()) {
            target += project_factor(
                factor,
                scale * row_weights[i],
                layout.first_bit,
                &mut padding,
            );
        }
    }
    drop(row_weights);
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
    for (offset, weight) in padding.iter_mut().enumerate() {
        let bit = layout.first_bit + offset;
        *weight += rows[bit % shape.rows()] * columns[bit / shape.rows()];
    }
    result.sparse = (layout.first_bit, padding);
    result.mask_weights = mask_weights;
    Some(result)
}

pub(super) fn reduce(
    exchange: &mut Exchange<'_>,
    layout: Layout,
    claim: &Claim<'_>,
    prover: Option<Prover<'_>>,
) -> Option<SumClaimGf<'static>> {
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
    let (checks, (equation, targets)) = crate::multicore::join(
        || fingerprint_bridge(exchange, layout, powers, claim, padded),
        prepare_equation,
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
    if lowmem || prover.is_none() {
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
}
