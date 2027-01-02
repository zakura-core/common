//! The masked bridge into the fixed fp64 bit sumcheck.
//!
//! Split each Pallas slot and coefficient into small digits. The verifier
//! batches the resulting bounded integer column identities in Fq² after
//! receiving the XOR-masked column sums.

use alloc::{vec, vec::Vec};
use core::ops::Range;
use ff::PrimeField;
use pasta_curves::pallas::Base as Fp;
use zakura_simd::{Neon, Operation, Simd, X86V4C};

use super::super::proof_encoding::{read_rounds, take, write_rounds};

use super::{
    bit_sumcheck::{BitChunks, Interval},
    masked_pallas,
    sumcheck::{Round, SumcheckField, eq_table, eval_round, replay},
};
use crate::{
    circuit::relation::{Packed, Relation, WordShape},
    fp64_field::{Fq2, Fq2Products},
    multicore::{TheBestReduce, prelude::*},
    pcs::{
        Shape,
        bitz::{self, COLUMNS, LIMB_BITS, LIMBS},
    },
    transcript::Blake2sTranscript,
};

const LIMB_MASK: u64 = (1 << LIMB_BITS) - 1;
const LAST_LIMB_BITS: usize = 255 % LIMB_BITS;

impl SumcheckField for Fq2 {
    const SC_ZERO: Self = Self::ZERO;
    const SC_ONE: Self = Self::ONE;
    type Bytes = [u8; 16];

    fn encode(self) -> Self::Bytes {
        self.to_bytes()
    }

    fn decode(bytes: &mut &[u8]) -> Option<Self> {
        Self::from_bytes(&take(bytes)?)
    }

    fn challenge(transcript: &mut Blake2sTranscript) -> Self {
        Self::sample(transcript)
    }

    fn dot_round_slice(left: &[Self], right: &[Self]) -> [Self; 2] {
        // A worker's share of the tables. Even, so that it holds whole pairs.
        const SHARE: usize = 2048;
        #[cfg(feature = "multicore")]
        let shares = left.par_chunks(SHARE).zip(right.par_chunks(SHARE));
        #[cfg(not(feature = "multicore"))]
        let shares = left.chunks(SHARE).zip(right.chunks(SHARE));
        shares
            .map(|(a, b)| Self::dot_sums(a, b))
            .the_best_reduce(|| [Self::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
    }

    /// Fold both tables in place and sum the next round's products, which
    /// are reduced once.
    fn fold_dot_round_slice(left: &mut Vec<Self>, right: &mut Vec<Self>, at: Self) -> [Self; 2] {
        let len = left.len();
        let mut sums = [Fq2Products::default(); 2];
        let interpolate = |a: Self, b: Self| a + at * (b - a);
        let get = |table: &[Self], i: usize| table.get(i).copied().unwrap_or(Self::ZERO);
        // Each step reads four entries of a table and writes the two that
        // take the place of the first two read by a later step, or its own.
        for i in 0..len.div_ceil(4) {
            let j = 4 * i;
            let a0 = interpolate(left[j], get(left, j + 1));
            let b0 = interpolate(right[j], get(right, j + 1));
            left[2 * i] = a0;
            right[2 * i] = b0;
            let mut a1 = Self::ZERO;
            let mut b1 = Self::ZERO;
            if j + 2 < len {
                a1 = interpolate(left[j + 2], get(left, j + 3));
                b1 = interpolate(right[j + 2], get(right, j + 3));
                left[2 * i + 1] = a1;
                right[2 * i + 1] = b1;
            }
            sums[0].add(a0, b0);
            sums[1].add(a1 - a0, b1 - b0);
        }
        let next = len.div_ceil(2);
        left.truncate(next);
        right.truncate(next);
        sums.map(Fq2Products::sum)
    }

    fn dot_sums(left: &[Self], right: &[Self]) -> [Self; 2] {
        let mut sums = [Fq2Products::default(); 2];
        for (a, b) in left.chunks(2).zip(right.chunks(2)) {
            let a1 = a.get(1).copied().unwrap_or(Self::ZERO);
            let b1 = b.get(1).copied().unwrap_or(Self::ZERO);
            sums[0].add(a[0], b[0]);
            sums[1].add(a1 - a[0], b1 - b[0]);
        }
        sums.map(Fq2Products::sum)
    }
}

#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(in crate::proof) struct Layout {
    // Digits are consecutive within each slot, so only the counts are needed.
    limb_counts: Vec<u8>,
    chunks: BitChunks,
    column_bits: usize,
}

pub(in crate::proof) struct Proof {
    pub(in crate::proof) columns: [u64; COLUMNS],
    rounds: Vec<Round<Fq2>>,
}

pub(in crate::proof) struct Terminal {
    pub(in crate::proof) value: Fq2,
    pub(in crate::proof) point: Vec<Fq2>,
    pub(in crate::proof) weight: Fq2,
    pub(in crate::proof) round_weights: Vec<Fq2>,
    pub(in crate::proof) bridge_weights: [Fq2; COLUMNS],
}

pub(in crate::proof) struct VerifierReplay {
    value: Fq2,
    point: Vec<Fq2>,
    mixes: [Fq2; COLUMNS],
}

impl Layout {
    // The weight evaluation reads one interval per limb, in order. An
    // interval left over would be silently ignored, so refuse such a
    // layout while the key is built rather than on each proof.
    fn new(
        limb_counts: Vec<u8>,
        chunks: BitChunks,
        column_bits: usize,
    ) -> Result<Self, &'static str> {
        if chunks.intervals().len() != limb_counts.iter().map(|&n| usize::from(n)).sum::<usize>() {
            return Err("fp64 limbs and bit intervals differ in number");
        }
        Ok(Self {
            limb_counts,
            chunks,
            column_bits,
        })
    }

    /// The limb count bounds the bridge columns. Size the opening with this
    /// bound before building the bit sumcheck for its final grid.
    pub(in crate::proof) fn with_opening(
        relation: &Relation,
        shape: Shape,
        pallas: masked_pallas::Layout,
    ) -> Result<(Self, bitz::Layout), &'static str> {
        let mut limb_counts = Vec::with_capacity(relation.slots.len());
        let mut words = Vec::new();
        for span in &relation.slots {
            if span.width() > LIMBS * LIMB_BITS {
                return Err("fp64 slot exceeds the limb capacity");
            }
            limb_counts.push(span.width().div_ceil(LIMB_BITS) as u8);
            for offset in (0..span.width()).step_by(LIMB_BITS) {
                words.push(
                    Interval::new(WordShape {
                        bit: span.bit() + offset,
                        width: (span.width() - offset).min(LIMB_BITS) as u8,
                    })
                    .ok_or("fp64 limb exceeds the packed interval bounds")?,
                );
            }
        }
        let bound = words.len() as u128 * u128::from(LIMB_MASK).pow(2);
        let column_bits = bound.checked_ilog2().map_or(1, |log| log as usize + 1);
        // Both the genuine and opened integer columns must fit below q.
        if column_bits > 63 {
            return Err("fp64 bridge column bound exceeds the small field");
        }
        let arithmetic_bits = relation
            .separated_binary
            .as_ref()
            .map(|placement| placement.arithmetic_bits);
        let opening = bitz::Layout::new(shape, relation.bits, pallas, column_bits, arithmetic_bits)
            .ok_or("fp64 bridge pads or product trees do not fit the witness geometry")?;
        let chunks = BitChunks::from_intervals(
            words,
            arithmetic_bits.unwrap_or(relation.bits),
            opening.shape.log_bits(),
        );
        Ok((Self::new(limb_counts, chunks, column_bits)?, opening))
    }

    #[cfg(feature = "std")]
    pub(in crate::proof) fn discard_chunk_index(&mut self) {
        self.chunks.discard_chunk_index();
    }

    /// Consecutive slots with their limbs, in runs that a worker takes whole.
    fn slot_runs(&self) -> Vec<(Range<usize>, Range<usize>)> {
        const SLOTS: usize = 4096;
        let mut limb = 0;
        self.limb_counts
            .chunks(SLOTS)
            .enumerate()
            .map(|(run, counts)| {
                let start = limb;
                limb += counts.iter().map(|&n| usize::from(n)).sum::<usize>();
                (run * SLOTS..run * SLOTS + counts.len(), start..limb)
            })
            .collect()
    }

    /// The slot and digit of each limb of a run, in the order of its limbs.
    fn run_limbs(&self, slots: Range<usize>) -> impl Iterator<Item = (usize, usize)> + '_ {
        slots.flat_map(|slot| {
            (0..usize::from(self.limb_counts[slot])).map(move |digit| (slot, digit))
        })
    }

    fn column_sums(
        &self,
        runs: &[(Range<usize>, Range<usize>)],
        digits: &[[u32; LIMBS]],
        witness: &[u64],
    ) -> [u64; COLUMNS] {
        runs.into_par_iter()
            .map(|(slots, limbs)| {
                let mut sums = [0; COLUMNS];
                for ((slot, digit), limb) in self.run_limbs(slots.clone()).zip(limbs.clone()) {
                    let value = Packed::read_words(witness, self.chunks.interval(limb));
                    let columns = &mut sums[digit..digit + LIMBS];
                    for (&digit, sum) in digits[slot].iter().zip(columns) {
                        *sum += value * u64::from(digit);
                    }
                }
                sums
            })
            .the_best_reduce(
                || [0; COLUMNS],
                |a, b| core::array::from_fn(|i| a[i] + b[i]),
            )
    }

    /// The weight of each limb, slot by slot.
    fn limb_weights(
        &self,
        runs: &[(Range<usize>, Range<usize>)],
        digits: &[[u32; LIMBS]],
        mixes: &[Fq2; COLUMNS],
    ) -> Vec<Fq2> {
        let mut weights = vec![Fq2::ZERO; self.chunks.intervals().len()];
        let mut rest = weights.as_mut_slice();
        let mut parts = Vec::with_capacity(runs.len());
        for (slots, limbs) in runs {
            let (part, tail) = rest.split_at_mut(limbs.len());
            parts.push((slots.clone(), part));
            rest = tail;
        }
        parts.into_par_iter().for_each(|(slots, part)| {
            zakura_simd::dispatch(FillRunWeights {
                limb_counts: &self.limb_counts[slots.clone()],
                digits: &digits[slots],
                mixes,
                out: part,
            });
        });
        weights
    }

    fn mixes(
        &self,
        columns: &[u64; COLUMNS],
        transcript: &mut Blake2sTranscript,
    ) -> Option<[Fq2; COLUMNS]> {
        if columns
            .iter()
            .any(|&column| column >= 1 << self.column_bits)
        {
            return None;
        }
        for column in columns {
            transcript.absorb_slice(&column.to_le_bytes());
        }
        Some(columns.map(|_| Fq2::sample(transcript)))
    }

    pub(in crate::proof) fn prove(
        &self,
        pallas_weights: &[Fp],
        witness: &[u64],
        column_pads: &[u64],
        masks: &[[Fq2; 2]],
        transcript: &mut Blake2sTranscript,
    ) -> Option<(Proof, Terminal)> {
        let digit_table: Vec<_> = pallas_weights.into_par_iter().map(digits).collect();
        let runs = self.slot_runs();
        let clear = self.column_sums(&runs, &digit_table, witness);
        let mask = (1 << self.column_bits) - 1;
        let columns = core::array::from_fn(|i| clear[i] ^ (column_pads[i] & mask));
        let mixes = self.mixes(&columns, transcript)?;
        let weights = self.limb_weights(&runs, &digit_table, &mixes);
        let target = combine_columns(&clear, &mixes);
        let (rounds, point, [weight, _]) = self
            .chunks
            .prove(&weights, witness, target, transcript, masks)
            .ok()?;
        let proof = Proof { columns, rounds };
        let value = proof.rounds.iter().zip(&point).fold(
            combine_columns(&proof.columns, &mixes),
            |value, (round, &at)| eval_round(value, round.coefficients, at),
        );
        Some((proof, terminal(value, point, weight, mixes)))
    }

    pub(in crate::proof) fn replay_verify(
        &self,
        log_bits: usize,
        proof: &Proof,
        transcript: &mut Blake2sTranscript,
    ) -> Option<VerifierReplay> {
        let mixes = self.mixes(&proof.columns, transcript)?;
        let initial = combine_columns(&proof.columns, &mixes);
        let (value, point) = replay(&proof.rounds, log_bits, initial, transcript)?;
        Some(VerifierReplay {
            value,
            point,
            mixes,
        })
    }

    pub(in crate::proof) fn finish_verify(
        &self,
        pallas_weights: &[Fp],
        replay: VerifierReplay,
    ) -> Terminal {
        let weight = self.evaluate_weights(pallas_weights, &replay.mixes, &replay.point);
        terminal(replay.value, replay.point, weight, replay.mixes)
    }

    pub(in crate::proof) fn verify(
        &self,
        pallas_weights: &[Fp],
        log_bits: usize,
        proof: &Proof,
        transcript: &mut Blake2sTranscript,
    ) -> Option<Terminal> {
        let replay = self.replay_verify(log_bits, proof, transcript)?;
        Some(self.finish_verify(pallas_weights, replay))
    }

    fn evaluate_weights(&self, weights: &[Fp], mixes: &[Fq2; COLUMNS], point: &[Fq2]) -> Fq2 {
        let (low, high) = point.split_at(point.len().div_ceil(2));
        let low = eq_table(low);
        let high = eq_table(high);
        let low_len = low.len();
        let mut suffix = vec![Fq2::ZERO; low_len + 1];
        for (i, &value) in low.iter().enumerate().rev() {
            suffix[i] = value + suffix[i + 1].double();
        }
        // A full limb wholly inside one row has the same low-address
        // evaluation in every row. Precompute both full 20-bit limbs and
        // 15-bit terminal limbs of 255-bit slots.
        let full: Vec<_> = suffix
            .windows(LIMB_BITS + 1)
            .map(|w| w[0] - w[LIMB_BITS].scale_pow2(LIMB_BITS as u32))
            .collect();
        let last_full: Vec<_> = suffix
            .windows(LAST_LIMB_BITS + 1)
            .map(|w| w[0] - w[LAST_LIMB_BITS].scale_pow2(LAST_LIMB_BITS as u32))
            .collect();
        let mut rows = vec![Fq2Products::default(); high.len()];
        #[cfg(feature = "multicore")]
        {
            let workers = crate::multicore::current_num_threads();
            if workers > 1 && self.limb_counts.len() >= 8192 {
                let runs = self.slot_runs();
                let per_worker = runs.len().div_ceil(workers);
                let groups: Vec<_> = runs.chunks(per_worker).collect();
                let partial: Vec<Vec<Fq2Products>> = groups
                    .into_par_iter()
                    .map(|group| {
                        let slots = group[0].0.start..group[group.len() - 1].0.end;
                        let limbs = group[0].1.start..group[group.len() - 1].1.end;
                        let mut local_rows = vec![Fq2Products::default(); high.len()];
                        zakura_simd::dispatch(EvaluateWeightsOp {
                            limb_counts: &self.limb_counts[slots.clone()],
                            weights: &weights[slots],
                            chunks: &self.chunks,
                            limb_start: limbs.start,
                            mixes,
                            low: &low,
                            suffix: &suffix,
                            full: &full,
                            last_full: &last_full,
                            rows: &mut local_rows,
                        });
                        local_rows
                    })
                    .collect();
                let mut total = Fq2Products::default();
                for (r, h) in high.into_iter().enumerate() {
                    let mut row_sum = Fq2::ZERO;
                    for local in &partial {
                        row_sum = row_sum + local[r].sum();
                    }
                    total.add(h, row_sum);
                }
                return total.sum();
            }
        }
        // Dispatch ONCE around the entire slot-evaluation loop so there is zero
        // per-slot dispatch overhead and LLVM keeps SIMD vectors live in registers.
        zakura_simd::dispatch(EvaluateWeightsOp {
            limb_counts: &self.limb_counts,
            weights,
            chunks: &self.chunks,
            limb_start: 0,
            mixes,
            low: &low,
            suffix: &suffix,
            full: &full,
            last_full: &last_full,
            rows: &mut rows,
        });
        // `Layout::new` checked that the limbs use every interval.
        let mut total = Fq2Products::default();
        for (h, row) in high.into_iter().zip(rows) {
            total.add(h, row.sum());
        }
        total.sum()
    }
}

// Each 20-bit digit multiplies the four 32-bit halves of a mix coordinate.
// Each product is strictly below 2^52 (so AVX-512 IFMA `VPMADD52LUQ` computes
// it in one fused instruction with zero high-word carry), and summing at most
// 13 such products into a 64-bit lane stays strictly below 2^56.
const _: () = assert!((LIMB_MASK as u128) * (u32::MAX as u128) < (1u128 << 52));
const _: () = assert!((LIMBS as u128) * (LIMB_MASK as u128) * (u32::MAX as u128) < (1u128 << 56));
const _: () = assert!(LIMBS == 13 && COLUMNS == 2 * LIMBS - 1);

#[inline(always)]
fn fq2_from_shifted_u64s(lo0: u64, hi0: u64, lo1: u64, hi1: u64) -> Fq2 {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    {
        Fq2::from_shifted_u64s(lo0, hi0, lo1, hi1)
    }
    #[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
    {
        Fq2::from_coordinates([
            u128::from(lo0) + (u128::from(hi0) << 32),
            u128::from(lo1) + (u128::from(hi1) << 32),
        ])
    }
}

/// Structure-of-arrays 64-bit mix table for portable (`u64_mul_lo32`) and
/// AVX-512 IFMA (`u64_madd52lo`) backends, computing `S::U64_LANES` outputs
/// simultaneously.
// Maximum index read: `start + (LIMBS - 1) + U64_LANES <= 12 + 12 + 8 = 32`.
const WIDE_MIX_LEN: usize = COLUMNS + 8;

struct WideMixTable {
    lo0: [u64; WIDE_MIX_LEN],
    hi0: [u64; WIDE_MIX_LEN],
    lo1: [u64; WIDE_MIX_LEN],
    hi1: [u64; WIDE_MIX_LEN],
}

impl WideMixTable {
    #[inline(always)]
    fn new(mixes: &[Fq2; COLUMNS]) -> Self {
        let raw = mixes.map(Fq2::coordinates);
        Self {
            lo0: core::array::from_fn(|i| raw.get(i).map_or(0, |r| u64::from(r[0] as u32))),
            hi0: core::array::from_fn(|i| raw.get(i).map_or(0, |r| (r[0] >> 32) as u64)),
            lo1: core::array::from_fn(|i| raw.get(i).map_or(0, |r| u64::from(r[1] as u32))),
            hi1: core::array::from_fn(|i| raw.get(i).map_or(0, |r| (r[1] >> 32) as u64)),
        }
    }

    #[inline(always)]
    fn fill_slot_portable<S: Simd>(&self, simd: S, digits: &[u32; LIMBS], out: &mut [Fq2]) {
        assert!(out.len() <= LIMBS);
        let lanes = S::U64_LANES;
        debug_assert!(lanes <= 8);
        if lanes == 4 && out.len() > 4 {
            // Fuse two 4-lane AVX2 halves (8 limbs per pass) so a full 13-limb
            // Pallas slot needs only two passes over `digits` (8 + 5) instead
            // of four, reusing each digit broadcast across 8 outputs.
            let zero = simd.u64_splat(0);
            let mut start = 0usize;
            while start < out.len() {
                let remaining = out.len() - start;
                if remaining > 4 {
                    let mut a_lo0 = zero;
                    let mut a_hi0 = zero;
                    let mut a_lo1 = zero;
                    let mut a_hi1 = zero;
                    let mut b_lo0 = zero;
                    let mut b_hi0 = zero;
                    let mut b_lo1 = zero;
                    let mut b_hi1 = zero;
                    for (i, &digit) in digits.iter().enumerate() {
                        let d = simd.u64_splat(u64::from(digit));
                        let idx0 = start + i;
                        let idx1 = idx0 + 4;
                        a_lo0 = simd.u64_add(
                            a_lo0,
                            simd.u64_mul_lo32(d, simd.u64_load(&self.lo0[idx0..])),
                        );
                        a_hi0 = simd.u64_add(
                            a_hi0,
                            simd.u64_mul_lo32(d, simd.u64_load(&self.hi0[idx0..])),
                        );
                        a_lo1 = simd.u64_add(
                            a_lo1,
                            simd.u64_mul_lo32(d, simd.u64_load(&self.lo1[idx0..])),
                        );
                        a_hi1 = simd.u64_add(
                            a_hi1,
                            simd.u64_mul_lo32(d, simd.u64_load(&self.hi1[idx0..])),
                        );
                        b_lo0 = simd.u64_add(
                            b_lo0,
                            simd.u64_mul_lo32(d, simd.u64_load(&self.lo0[idx1..])),
                        );
                        b_hi0 = simd.u64_add(
                            b_hi0,
                            simd.u64_mul_lo32(d, simd.u64_load(&self.hi0[idx1..])),
                        );
                        b_lo1 = simd.u64_add(
                            b_lo1,
                            simd.u64_mul_lo32(d, simd.u64_load(&self.lo1[idx1..])),
                        );
                        b_hi1 = simd.u64_add(
                            b_hi1,
                            simd.u64_mul_lo32(d, simd.u64_load(&self.hi1[idx1..])),
                        );
                    }
                    let mut s_lo0 = [0u64; 4];
                    let mut s_hi0 = [0u64; 4];
                    let mut s_lo1 = [0u64; 4];
                    let mut s_hi1 = [0u64; 4];
                    simd.u64_store(a_lo0, &mut s_lo0);
                    simd.u64_store(a_hi0, &mut s_hi0);
                    simd.u64_store(a_lo1, &mut s_lo1);
                    simd.u64_store(a_hi1, &mut s_hi1);
                    for k in 0..4 {
                        out[start + k] =
                            fq2_from_shifted_u64s(s_lo0[k], s_hi0[k], s_lo1[k], s_hi1[k]);
                    }
                    simd.u64_store(b_lo0, &mut s_lo0);
                    simd.u64_store(b_hi0, &mut s_hi0);
                    simd.u64_store(b_lo1, &mut s_lo1);
                    simd.u64_store(b_hi1, &mut s_hi1);
                    let tail = (remaining - 4).min(4);
                    for k in 0..tail {
                        out[start + 4 + k] =
                            fq2_from_shifted_u64s(s_lo0[k], s_hi0[k], s_lo1[k], s_hi1[k]);
                    }
                    start += 8;
                } else {
                    let mut acc_lo0 = zero;
                    let mut acc_hi0 = zero;
                    let mut acc_lo1 = zero;
                    let mut acc_hi1 = zero;
                    for (i, &digit) in digits.iter().enumerate() {
                        let d = simd.u64_splat(u64::from(digit));
                        let idx = start + i;
                        acc_lo0 = simd.u64_add(
                            acc_lo0,
                            simd.u64_mul_lo32(d, simd.u64_load(&self.lo0[idx..])),
                        );
                        acc_hi0 = simd.u64_add(
                            acc_hi0,
                            simd.u64_mul_lo32(d, simd.u64_load(&self.hi0[idx..])),
                        );
                        acc_lo1 = simd.u64_add(
                            acc_lo1,
                            simd.u64_mul_lo32(d, simd.u64_load(&self.lo1[idx..])),
                        );
                        acc_hi1 = simd.u64_add(
                            acc_hi1,
                            simd.u64_mul_lo32(d, simd.u64_load(&self.hi1[idx..])),
                        );
                    }
                    let mut b_lo0 = [0u64; 4];
                    let mut b_hi0 = [0u64; 4];
                    let mut b_lo1 = [0u64; 4];
                    let mut b_hi1 = [0u64; 4];
                    simd.u64_store(acc_lo0, &mut b_lo0);
                    simd.u64_store(acc_hi0, &mut b_hi0);
                    simd.u64_store(acc_lo1, &mut b_lo1);
                    simd.u64_store(acc_hi1, &mut b_hi1);
                    for k in 0..remaining {
                        out[start + k] =
                            fq2_from_shifted_u64s(b_lo0[k], b_hi0[k], b_lo1[k], b_hi1[k]);
                    }
                    break;
                }
            }
            return;
        }
        let mut start = 0usize;
        while start < out.len() {
            let zero = simd.u64_splat(0);
            let mut acc_lo0 = zero;
            let mut acc_hi0 = zero;
            let mut acc_lo1 = zero;
            let mut acc_hi1 = zero;
            for (i, &digit) in digits.iter().enumerate() {
                let d = simd.u64_splat(u64::from(digit));
                let idx = start + i;
                acc_lo0 = simd.u64_add(
                    acc_lo0,
                    simd.u64_mul_lo32(d, simd.u64_load(&self.lo0[idx..])),
                );
                acc_hi0 = simd.u64_add(
                    acc_hi0,
                    simd.u64_mul_lo32(d, simd.u64_load(&self.hi0[idx..])),
                );
                acc_lo1 = simd.u64_add(
                    acc_lo1,
                    simd.u64_mul_lo32(d, simd.u64_load(&self.lo1[idx..])),
                );
                acc_hi1 = simd.u64_add(
                    acc_hi1,
                    simd.u64_mul_lo32(d, simd.u64_load(&self.hi1[idx..])),
                );
            }
            let mut b_lo0 = [0u64; 8];
            let mut b_hi0 = [0u64; 8];
            let mut b_lo1 = [0u64; 8];
            let mut b_hi1 = [0u64; 8];
            simd.u64_store(acc_lo0, &mut b_lo0[..lanes]);
            simd.u64_store(acc_hi0, &mut b_hi0[..lanes]);
            simd.u64_store(acc_lo1, &mut b_lo1[..lanes]);
            simd.u64_store(acc_hi1, &mut b_hi1[..lanes]);
            let count = (out.len() - start).min(lanes);
            for k in 0..count {
                out[start + k] = fq2_from_shifted_u64s(b_lo0[k], b_hi0[k], b_lo1[k], b_hi1[k]);
            }
            start += lanes;
        }
    }

    #[inline(always)]
    fn fill_slot_x86_v4c<S: X86V4C>(&self, simd: S, digits: &[u32; LIMBS], out: &mut [Fq2]) {
        assert!(out.len() <= LIMBS);
        debug_assert_eq!(S::U64_LANES, 8);
        if out.is_empty() {
            return;
        }
        let zero = simd.u64_splat(0);
        if out.len() <= 8 {
            // Single 8-lane pass using fused `VPMADD52LUQ` (`u64_madd52lo`).
            let mut acc_lo0 = zero;
            let mut acc_hi0 = zero;
            let mut acc_lo1 = zero;
            let mut acc_hi1 = zero;
            for (i, &digit) in digits.iter().enumerate() {
                let d = simd.u64_splat(u64::from(digit));
                acc_lo0 = simd.u64_madd52lo(acc_lo0, d, simd.u64_load(&self.lo0[i..]));
                acc_hi0 = simd.u64_madd52lo(acc_hi0, d, simd.u64_load(&self.hi0[i..]));
                acc_lo1 = simd.u64_madd52lo(acc_lo1, d, simd.u64_load(&self.lo1[i..]));
                acc_hi1 = simd.u64_madd52lo(acc_hi1, d, simd.u64_load(&self.hi1[i..]));
            }
            let mut b_lo0 = [0u64; 8];
            let mut b_hi0 = [0u64; 8];
            let mut b_lo1 = [0u64; 8];
            let mut b_hi1 = [0u64; 8];
            simd.u64_store(acc_lo0, &mut b_lo0);
            simd.u64_store(acc_hi0, &mut b_hi0);
            simd.u64_store(acc_lo1, &mut b_lo1);
            simd.u64_store(acc_hi1, &mut b_hi1);
            for (k, slot) in out.iter_mut().enumerate() {
                *slot = fq2_from_shifted_u64s(b_lo0[k], b_hi0[k], b_lo1[k], b_hi1[k]);
            }
            return;
        }
        // Full 9..=13-limb slot: fuse both 8-lane halves so each digit splat
        // feeds 8 independent `VPMADD52LUQ` accumulators in parallel.
        let mut a_lo0 = zero;
        let mut a_hi0 = zero;
        let mut a_lo1 = zero;
        let mut a_hi1 = zero;
        let mut b_lo0 = zero;
        let mut b_hi0 = zero;
        let mut b_lo1 = zero;
        let mut b_hi1 = zero;
        for (i, &digit) in digits.iter().enumerate() {
            let d = simd.u64_splat(u64::from(digit));
            a_lo0 = simd.u64_madd52lo(a_lo0, d, simd.u64_load(&self.lo0[i..]));
            a_hi0 = simd.u64_madd52lo(a_hi0, d, simd.u64_load(&self.hi0[i..]));
            a_lo1 = simd.u64_madd52lo(a_lo1, d, simd.u64_load(&self.lo1[i..]));
            a_hi1 = simd.u64_madd52lo(a_hi1, d, simd.u64_load(&self.hi1[i..]));
            b_lo0 = simd.u64_madd52lo(b_lo0, d, simd.u64_load(&self.lo0[8 + i..]));
            b_hi0 = simd.u64_madd52lo(b_hi0, d, simd.u64_load(&self.hi0[8 + i..]));
            b_lo1 = simd.u64_madd52lo(b_lo1, d, simd.u64_load(&self.lo1[8 + i..]));
            b_hi1 = simd.u64_madd52lo(b_hi1, d, simd.u64_load(&self.hi1[8 + i..]));
        }
        let mut s_lo0 = [0u64; 8];
        let mut s_hi0 = [0u64; 8];
        let mut s_lo1 = [0u64; 8];
        let mut s_hi1 = [0u64; 8];
        simd.u64_store(a_lo0, &mut s_lo0);
        simd.u64_store(a_hi0, &mut s_hi0);
        simd.u64_store(a_lo1, &mut s_lo1);
        simd.u64_store(a_hi1, &mut s_hi1);
        for k in 0..8 {
            out[k] = fq2_from_shifted_u64s(s_lo0[k], s_hi0[k], s_lo1[k], s_hi1[k]);
        }
        simd.u64_store(b_lo0, &mut s_lo0);
        simd.u64_store(b_hi0, &mut s_hi0);
        simd.u64_store(b_lo1, &mut s_lo1);
        simd.u64_store(b_hi1, &mut s_hi1);
        for (k, slot) in out[8..].iter_mut().enumerate() {
            *slot = fq2_from_shifted_u64s(s_lo0[k], s_hi0[k], s_lo1[k], s_hi1[k]);
        }
    }
}

/// Structure-of-arrays 32-bit mix table for NEON/ArmV9 widening multiply-add
/// (`Neon::u32_widen_madd_lo` / `Neon::u32_widen_madd_hi` -> `UMLAL` / `UMLAL2`).
// `start <= LIMBS - 1 == 12`, and each dot loads `start..start + 16 <= 28 < 29`.
const NEON_MIX_LEN: usize = COLUMNS + 4;

struct NeonMixTable {
    lo0: [u32; NEON_MIX_LEN],
    hi0: [u32; NEON_MIX_LEN],
    lo1: [u32; NEON_MIX_LEN],
    hi1: [u32; NEON_MIX_LEN],
}

impl NeonMixTable {
    #[inline(always)]
    fn new(mixes: &[Fq2; COLUMNS]) -> Self {
        let raw = mixes.map(Fq2::coordinates);
        Self {
            lo0: core::array::from_fn(|i| raw.get(i).map_or(0, |r| r[0] as u32)),
            hi0: core::array::from_fn(|i| raw.get(i).map_or(0, |r| (r[0] >> 32) as u32)),
            lo1: core::array::from_fn(|i| raw.get(i).map_or(0, |r| r[1] as u32)),
            hi1: core::array::from_fn(|i| raw.get(i).map_or(0, |r| (r[1] >> 32) as u32)),
        }
    }

    #[inline(always)]
    fn dot_loaded<S: Neon>(
        &self,
        simd: S,
        d0: S::U32,
        d1: S::U32,
        d2: S::U32,
        d3: S::U32,
        start: usize,
    ) -> Fq2 {
        let lo0 = &self.lo0[start..start + 16];
        let hi0 = &self.hi0[start..start + 16];
        let lo1 = &self.lo1[start..start + 16];
        let hi1 = &self.hi1[start..start + 16];

        let zero = simd.u64_splat(0);

        let m_lo0 = simd.u32_load(&lo0[0..4]);
        let m_hi0 = simd.u32_load(&hi0[0..4]);
        let m_lo1 = simd.u32_load(&lo1[0..4]);
        let m_hi1 = simd.u32_load(&hi1[0..4]);
        let mut acc_lo0 = simd.u32_widen_madd_lo(zero, d0, m_lo0);
        let mut acc_hi0 = simd.u32_widen_madd_lo(zero, d0, m_hi0);
        let mut acc_lo1 = simd.u32_widen_madd_lo(zero, d0, m_lo1);
        let mut acc_hi1 = simd.u32_widen_madd_lo(zero, d0, m_hi1);
        acc_lo0 = simd.u32_widen_madd_hi(acc_lo0, d0, m_lo0);
        acc_hi0 = simd.u32_widen_madd_hi(acc_hi0, d0, m_hi0);
        acc_lo1 = simd.u32_widen_madd_hi(acc_lo1, d0, m_lo1);
        acc_hi1 = simd.u32_widen_madd_hi(acc_hi1, d0, m_hi1);

        let m_lo0 = simd.u32_load(&lo0[4..8]);
        let m_hi0 = simd.u32_load(&hi0[4..8]);
        let m_lo1 = simd.u32_load(&lo1[4..8]);
        let m_hi1 = simd.u32_load(&hi1[4..8]);
        acc_lo0 = simd.u32_widen_madd_lo(acc_lo0, d1, m_lo0);
        acc_hi0 = simd.u32_widen_madd_lo(acc_hi0, d1, m_hi0);
        acc_lo1 = simd.u32_widen_madd_lo(acc_lo1, d1, m_lo1);
        acc_hi1 = simd.u32_widen_madd_lo(acc_hi1, d1, m_hi1);
        acc_lo0 = simd.u32_widen_madd_hi(acc_lo0, d1, m_lo0);
        acc_hi0 = simd.u32_widen_madd_hi(acc_hi0, d1, m_hi0);
        acc_lo1 = simd.u32_widen_madd_hi(acc_lo1, d1, m_lo1);
        acc_hi1 = simd.u32_widen_madd_hi(acc_hi1, d1, m_hi1);

        let m_lo0 = simd.u32_load(&lo0[8..12]);
        let m_hi0 = simd.u32_load(&hi0[8..12]);
        let m_lo1 = simd.u32_load(&lo1[8..12]);
        let m_hi1 = simd.u32_load(&hi1[8..12]);
        acc_lo0 = simd.u32_widen_madd_lo(acc_lo0, d2, m_lo0);
        acc_hi0 = simd.u32_widen_madd_lo(acc_hi0, d2, m_hi0);
        acc_lo1 = simd.u32_widen_madd_lo(acc_lo1, d2, m_lo1);
        acc_hi1 = simd.u32_widen_madd_lo(acc_hi1, d2, m_hi1);
        acc_lo0 = simd.u32_widen_madd_hi(acc_lo0, d2, m_lo0);
        acc_hi0 = simd.u32_widen_madd_hi(acc_hi0, d2, m_hi0);
        acc_lo1 = simd.u32_widen_madd_hi(acc_lo1, d2, m_lo1);
        acc_hi1 = simd.u32_widen_madd_hi(acc_hi1, d2, m_hi1);

        // `d3` holds `[digits[12], 0, 0, 0]`, so lane 1 contributes 0.
        let m_lo0 = simd.u32_load(&lo0[12..16]);
        let m_hi0 = simd.u32_load(&hi0[12..16]);
        let m_lo1 = simd.u32_load(&lo1[12..16]);
        let m_hi1 = simd.u32_load(&hi1[12..16]);
        acc_lo0 = simd.u32_widen_madd_lo(acc_lo0, d3, m_lo0);
        acc_hi0 = simd.u32_widen_madd_lo(acc_hi0, d3, m_hi0);
        acc_lo1 = simd.u32_widen_madd_lo(acc_lo1, d3, m_lo1);
        acc_hi1 = simd.u32_widen_madd_lo(acc_hi1, d3, m_hi1);

        fq2_from_shifted_u64s(
            simd.u64_sum(acc_lo0),
            simd.u64_sum(acc_hi0),
            simd.u64_sum(acc_lo1),
            simd.u64_sum(acc_hi1),
        )
    }

    #[inline(always)]
    fn fill_slot_neon<S: Neon>(&self, simd: S, digits: &[u32; LIMBS], out: &mut [Fq2]) {
        assert!(out.len() <= LIMBS);
        let d0 = simd.u32_load(&digits[0..4]);
        let d1 = simd.u32_load(&digits[4..8]);
        let d2 = simd.u32_load(&digits[8..12]);
        let d3 = simd.u32_load(&[digits[12], 0, 0, 0]);
        for (start, slot) in out.iter_mut().enumerate() {
            *slot = self.dot_loaded(simd, d0, d1, d2, d3, start);
        }
    }
}

struct FillRunWeights<'a> {
    limb_counts: &'a [u8],
    digits: &'a [[u32; LIMBS]],
    mixes: &'a [Fq2; COLUMNS],
    out: &'a mut [Fq2],
}

impl FillRunWeights<'_> {
    #[inline(always)]
    fn run(self, mut fill_slot: impl FnMut(&[u32; LIMBS], &mut [Fq2])) {
        let mut remaining = self.out;
        for (slot_digits, &count) in self.digits.iter().zip(self.limb_counts) {
            let (out, rest) = remaining.split_at_mut(usize::from(count));
            fill_slot(slot_digits, out);
            remaining = rest;
        }
        debug_assert!(remaining.is_empty());
    }
}

impl<S: Simd> Operation<S> for FillRunWeights<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, simd: S) {
        let table = WideMixTable::new(self.mixes);
        self.run(|digits, out| table.fill_slot_portable(simd, digits, out));
    }

    #[inline(always)]
    fn x86_v4c(self, simd: S)
    where
        S: X86V4C,
    {
        let table = WideMixTable::new(self.mixes);
        self.run(|digits, out| table.fill_slot_x86_v4c(simd, digits, out));
    }

    #[inline(always)]
    fn neon(self, simd: S)
    where
        S: Neon,
    {
        let table = NeonMixTable::new(self.mixes);
        self.run(|digits, out| table.fill_slot_neon(simd, digits, out));
    }
}

struct EvaluateWeightsOp<'a> {
    limb_counts: &'a [u8],
    weights: &'a [Fp],
    chunks: &'a BitChunks,
    limb_start: usize,
    mixes: &'a [Fq2; COLUMNS],
    low: &'a [Fq2],
    suffix: &'a [Fq2],
    full: &'a [Fq2],
    last_full: &'a [Fq2],
    rows: &'a mut [Fq2Products],
}

impl EvaluateWeightsOp<'_> {
    #[inline(always)]
    fn run(self, mut fill_slot: impl FnMut(&[u32; LIMBS], &mut [Fq2])) {
        let low_len = self.low.len();
        let low_mask = low_len - 1;
        let low_log = low_len.ilog2();
        let mut scratch = [Fq2::ZERO; LIMBS];
        let mut limb_idx = self.limb_start;
        for (slot, &count) in self.limb_counts.iter().enumerate() {
            let count = usize::from(count);
            if self.weights[slot] == Fp::SC_ZERO {
                limb_idx += count;
                continue;
            }
            let digits = digits(&self.weights[slot]);
            let slot_weights = &mut scratch[..count];
            fill_slot(&digits, slot_weights);
            for &weight in slot_weights.iter() {
                let word = self.chunks.interval(limb_idx);
                limb_idx += 1;
                let mut bit = word.bit;
                let mut remaining = usize::from(word.width);
                if remaining == 1 {
                    self.rows[bit >> low_log].add(weight, self.low[bit & low_mask]);
                    continue;
                }
                if remaining == LIMB_BITS
                    && let Some(&interval) = self.full.get(bit & low_mask)
                {
                    self.rows[bit >> low_log].add(weight, interval);
                    continue;
                }
                if remaining == LAST_LIMB_BITS
                    && let Some(&interval) = self.last_full.get(bit & low_mask)
                {
                    self.rows[bit >> low_log].add(weight, interval);
                    continue;
                }
                let mut offset = 0usize;
                while remaining != 0 {
                    let start = bit & low_mask;
                    let len = remaining.min(low_len - start);
                    let interval =
                        self.suffix[start] - self.suffix[start + len].scale_pow2(len as u32);
                    let interval = if offset == 0 {
                        interval
                    } else {
                        interval.scale_pow2(offset as u32)
                    };
                    self.rows[bit >> low_log].add(weight, interval);
                    bit += len;
                    remaining -= len;
                    offset += len;
                }
            }
        }
    }
}

impl<S: Simd> Operation<S> for EvaluateWeightsOp<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, simd: S) {
        let table = WideMixTable::new(self.mixes);
        self.run(|digits, out| table.fill_slot_portable(simd, digits, out));
    }

    #[inline(always)]
    fn x86_v4c(self, simd: S)
    where
        S: X86V4C,
    {
        let table = WideMixTable::new(self.mixes);
        self.run(|digits, out| table.fill_slot_x86_v4c(simd, digits, out));
    }

    #[inline(always)]
    fn neon(self, simd: S)
    where
        S: Neon,
    {
        let table = NeonMixTable::new(self.mixes);
        self.run(|digits, out| table.fill_slot_neon(simd, digits, out));
    }
}

#[cfg(test)]
#[inline]
fn limb_weight(digits: &[u32; LIMBS], mixes: &[[u128; 2]; COLUMNS], start: usize) -> Fq2 {
    let mut weighted = [0; 2];
    for (&digit, mix) in digits.iter().zip(&mixes[start..start + LIMBS]) {
        // A mix coordinate is below 2^64, so each product is one multiplication.
        weighted[0] += u128::from(digit) * u128::from(mix[0] as u64);
        weighted[1] += u128::from(digit) * u128::from(mix[1] as u64);
    }
    Fq2::from_coordinates(weighted)
}

fn terminal(value: Fq2, point: Vec<Fq2>, weight: Fq2, mixes: [Fq2; COLUMNS]) -> Terminal {
    let mut round_weights = vec![Fq2::ZERO; 2 * point.len()];
    let mut suffix = Fq2::ONE;
    for (&at, pair) in point.iter().zip(round_weights.as_chunks_mut::<2>().0).rev() {
        pair[0] = suffix * (Fq2::ONE - at.double());
        pair[1] = suffix * at * (at - Fq2::ONE);
        suffix = suffix * at;
    }
    let bridge_weights = mixes.map(|mix| Fq2::ZERO - suffix * mix);
    Terminal {
        value,
        point,
        weight,
        round_weights,
        bridge_weights,
    }
}

fn combine_columns(columns: &[u64; COLUMNS], mixes: &[Fq2; COLUMNS]) -> Fq2 {
    columns
        .iter()
        .zip(mixes)
        .fold(Fq2::ZERO, |sum, (&column, &mix)| {
            sum + mix.scale(u128::from(column))
        })
}

impl Proof {
    pub(in crate::proof) fn encoded_len(log_bits: usize) -> usize {
        let round = 2 * size_of::<<Fq2 as SumcheckField>::Bytes>() + size_of::<u64>();
        size_of::<[u64; COLUMNS]>() + log_bits * round
    }

    pub(in crate::proof) fn write(&self, out: &mut Vec<u8>) {
        for &column in &self.columns {
            out.extend_from_slice(&column.to_le_bytes());
        }
        write_rounds(out, &self.rounds);
    }

    pub(in crate::proof) fn read(mut input: &[u8], log_bits: usize) -> Option<Self> {
        let mut columns = [0; COLUMNS];
        for column in &mut columns {
            *column = u64::from_le_bytes(take(&mut input)?);
        }
        let rounds = read_rounds(&mut input, log_bits)?;
        input.is_empty().then_some(Self { columns, rounds })
    }
}

#[inline]
fn digits(value: &Fp) -> [u32; LIMBS] {
    if *value == Fp::SC_ZERO {
        return [0; LIMBS];
    }
    let repr = value.to_repr();
    let (chunks, _) = repr.as_ref().as_chunks::<8>();
    let w0 = u64::from_le_bytes(chunks[0]);
    let w1 = u64::from_le_bytes(chunks[1]);
    let w2 = u64::from_le_bytes(chunks[2]);
    let w3 = u64::from_le_bytes(chunks[3]);
    [
        (w0 & LIMB_MASK) as u32,
        ((w0 >> 20) & LIMB_MASK) as u32,
        ((w0 >> 40) & LIMB_MASK) as u32,
        (((w0 >> 60) | (w1 << 4)) & LIMB_MASK) as u32,
        ((w1 >> 16) & LIMB_MASK) as u32,
        ((w1 >> 36) & LIMB_MASK) as u32,
        (((w1 >> 56) | (w2 << 8)) & LIMB_MASK) as u32,
        ((w2 >> 12) & LIMB_MASK) as u32,
        ((w2 >> 32) & LIMB_MASK) as u32,
        (((w2 >> 52) | (w3 << 12)) & LIMB_MASK) as u32,
        ((w3 >> 8) & LIMB_MASK) as u32,
        ((w3 >> 28) & LIMB_MASK) as u32,
        ((w3 >> 48) & LIMB_MASK) as u32,
    ]
}

#[test]
fn slot_weights_match_scalar_limb_weights_across_all_simd_backends() {
    use crate::fp64_field::MODULUS;

    #[derive(Clone, Copy)]
    struct FillSlotTestOp<'a> {
        mixes: &'a [Fq2; COLUMNS],
        digits: &'a [u32; LIMBS],
        count: usize,
    }

    impl<S: Simd> Operation<S> for FillSlotTestOp<'_> {
        type Output = Vec<Fq2>;

        fn portable(self, simd: S) -> Vec<Fq2> {
            let mut out = vec![Fq2::ZERO; self.count];
            WideMixTable::new(self.mixes).fill_slot_portable(simd, self.digits, &mut out);
            out
        }

        fn x86_v4c(self, simd: S) -> Vec<Fq2>
        where
            S: X86V4C,
        {
            let mut out = vec![Fq2::ZERO; self.count];
            WideMixTable::new(self.mixes).fill_slot_x86_v4c(simd, self.digits, &mut out);
            out
        }

        fn neon(self, simd: S) -> Vec<Fq2>
        where
            S: Neon,
        {
            let mut out = vec![Fq2::ZERO; self.count];
            NeonMixTable::new(self.mixes).fill_slot_neon(simd, self.digits, &mut out);
            out
        }
    }

    let mixes = core::array::from_fn(|i| {
        Fq2::from_coordinates([
            u128::from(MODULUS - 1 - i as u64),
            u128::from(MODULUS - 1 - (i as u64).wrapping_mul(0x0123_4567_89ab_cdef)),
        ])
    });
    let coordinates = mixes.map(Fq2::coordinates);
    for digits in [
        [0; LIMBS],
        [LIMB_MASK as u32; LIMBS],
        core::array::from_fn(|i| 1 << i),
        core::array::from_fn(|i| ((i as u32).wrapping_mul(0x5_4321) ^ 0xa_bcde) & LIMB_MASK as u32),
    ] {
        let expected: [Fq2; LIMBS] =
            core::array::from_fn(|i| limb_weight(&digits, &coordinates, i));
        for count in 0..=LIMBS {
            let got = zakura_simd::check_dispatch(FillSlotTestOp {
                mixes: &mixes,
                digits: &digits,
                count,
            });
            assert_eq!(got.as_slice(), &expected[..count], "count={count}");
        }
    }
}

#[test]
fn digits_cover_every_pallas_bit() {
    let mut value = Fp::from(1);
    for bit in 0..Fp::NUM_BITS as usize {
        let mut expected = [0; LIMBS];
        expected[bit / LIMB_BITS] = 1 << (bit % LIMB_BITS);
        assert_eq!(digits(&value), expected);
        value = value.double();
    }
}

#[test]
fn streamed_limb_weights_match_individual_bits_across_row_boundaries() {
    let mixes = std::array::from_fn(|i| Fq2::from_coordinates([i as u128 + 1, 19]));
    let weights = [-Fp::from(15), Fp::from(42), Fp::from(0)];
    for log in [6, 9, 10] {
        let point: Vec<_> = (0..log)
            .map(|i| Fq2::from_coordinates([17, i as u128 + 3]))
            .collect();
        let eq = eq_table(&point);
        let mut expected = Fq2::ZERO;
        let mut words = Vec::new();
        for (slot, digit, bit, width) in
            [(0, 0, 0, 20), (0, 1, 20, 20), (1, 0, 41, 17), (2, 0, 60, 1)]
        {
            let weight = digits(&weights[slot])
                .into_iter()
                .enumerate()
                .fold(Fq2::ZERO, |sum, (i, d)| {
                    sum + mixes[digit + i].scale(u128::from(d))
                });
            for k in 0..width {
                expected = expected + (eq[bit + k] * weight).scale(1 << k);
            }
            words.push(
                Interval::new(WordShape {
                    bit,
                    width: width as u8,
                })
                .unwrap(),
            );
        }
        let layout = Layout {
            limb_counts: vec![2, 1, 1],
            chunks: BitChunks::from_intervals(words, 61, log),
            column_bits: 40,
        };
        assert_eq!(layout.evaluate_weights(&weights, &mixes, &point), expected);
    }
}

#[test]
fn short_limb_weights_match_per_bit_evaluation_across_rows() {
    let top = u128::from(crate::fp64_field::MODULUS - 1);
    let mixes = core::array::from_fn(|i| {
        Fq2::from_coordinates([top - 31 * i as u128, top - 59 * i as u128])
    });
    let log = 10;
    let point: Vec<_> = (0..log)
        .map(|i| Fq2::from_coordinates([top - 7 * i as u128, i as u128 + 3]))
        .collect();
    let eq = eq_table(&point);
    // At 32 bits per row, the first two slots straddle a row boundary.
    // The zero slot consumes two intervals. The 255-bit slots have 15-bit
    // terminal limbs that end at, cross, or end before a row boundary.
    let slots = [
        (31, 1, Fp::from(23)),
        (32, 1, -Fp::from(5)),
        (33, LIMB_BITS + 1, Fp::SC_ZERO),
        (65, Fp::NUM_BITS as usize, -Fp::from(3)),
        (326, Fp::NUM_BITS as usize, -Fp::from(7)),
        (608, Fp::NUM_BITS as usize, Fp::from_raw([11, 0, 0, 1])),
    ];
    let witness_bits = slots
        .iter()
        .map(|(bit, width, _)| bit + width)
        .max()
        .unwrap();
    let mut weights = Vec::new();
    let mut limb_counts = Vec::new();
    let mut words = Vec::new();
    let mut expected = Fq2::ZERO;
    for (bit, width, weight) in slots {
        weights.push(weight);
        limb_counts.push(width.div_ceil(LIMB_BITS) as u8);
        let repr = weight.to_repr();
        let bytes: &[u8] = repr.as_ref();
        let mut scalar_digits = [0; LIMBS];
        for i in 0..Fp::NUM_BITS as usize {
            let value = u128::from((bytes[i / 8] >> (i % 8)) & 1);
            scalar_digits[i / LIMB_BITS] |= value << (i % LIMB_BITS);
        }
        for (limb, offset) in (0..width).step_by(LIMB_BITS).enumerate() {
            let limb_bit = bit + offset;
            let limb_width = (width - offset).min(LIMB_BITS);
            words.push(
                Interval::new(WordShape {
                    bit: limb_bit,
                    width: limb_width as u8,
                })
                .unwrap(),
            );
            let mixed = scalar_digits
                .iter()
                .enumerate()
                .fold(Fq2::ZERO, |sum, (i, &digit)| {
                    sum + mixes[limb + i].scale(digit)
                });
            for i in 0..limb_width {
                expected = expected + (eq[limb_bit + i] * mixed).scale(1 << i);
            }
        }
    }

    let chunks = BitChunks::from_intervals(words, witness_bits, log);
    let layout = Layout::new(limb_counts, chunks, 48).unwrap();
    assert_eq!(layout.evaluate_weights(&weights, &mixes, &point), expected);

    // Also verify `EvaluateWeightsOp` directly across all 5 emulated SIMD backends.
    let (low, high) = point.split_at(point.len().div_ceil(2));
    let low = eq_table(low);
    let high = eq_table(high);
    let mut suffix = vec![Fq2::ZERO; low.len() + 1];
    for (i, &value) in low.iter().enumerate().rev() {
        suffix[i] = value + suffix[i + 1].double();
    }
    let full: Vec<_> = suffix
        .windows(LIMB_BITS + 1)
        .map(|w| w[0] - w[LIMB_BITS].scale_pow2(LIMB_BITS as u32))
        .collect();
    let last_full: Vec<_> = suffix
        .windows(LAST_LIMB_BITS + 1)
        .map(|w| w[0] - w[LAST_LIMB_BITS].scale_pow2(LAST_LIMB_BITS as u32))
        .collect();
    zakura_simd::check_consistent(|| {
        struct EvalCheck<'a> {
            layout: &'a Layout,
            weights: &'a [Fp],
            mixes: &'a [Fq2; COLUMNS],
            low: &'a [Fq2],
            high: &'a [Fq2],
            suffix: &'a [Fq2],
            full: &'a [Fq2],
            last_full: &'a [Fq2],
        }
        impl EvalCheck<'_> {
            fn finish(&self, rows: Vec<Fq2Products>) -> Fq2 {
                let mut total = Fq2Products::default();
                for (&h, row) in self.high.iter().zip(rows) {
                    total.add(h, row.sum());
                }
                total.sum()
            }
        }
        impl<S: Simd> Operation<S> for EvalCheck<'_> {
            type Output = Fq2;
            fn portable(self, simd: S) -> Fq2 {
                let mut rows = vec![Fq2Products::default(); self.high.len()];
                EvaluateWeightsOp {
                    limb_counts: &self.layout.limb_counts,
                    weights: self.weights,
                    chunks: &self.layout.chunks,
                    limb_start: 0,
                    mixes: self.mixes,
                    low: self.low,
                    suffix: self.suffix,
                    full: self.full,
                    last_full: self.last_full,
                    rows: &mut rows,
                }
                .portable(simd);
                self.finish(rows)
            }
            fn x86_v4c(self, simd: S) -> Fq2
            where
                S: X86V4C,
            {
                let mut rows = vec![Fq2Products::default(); self.high.len()];
                EvaluateWeightsOp {
                    limb_counts: &self.layout.limb_counts,
                    weights: self.weights,
                    chunks: &self.layout.chunks,
                    limb_start: 0,
                    mixes: self.mixes,
                    low: self.low,
                    suffix: self.suffix,
                    full: self.full,
                    last_full: self.last_full,
                    rows: &mut rows,
                }
                .x86_v4c(simd);
                self.finish(rows)
            }
            fn neon(self, simd: S) -> Fq2
            where
                S: Neon,
            {
                let mut rows = vec![Fq2Products::default(); self.high.len()];
                EvaluateWeightsOp {
                    limb_counts: &self.layout.limb_counts,
                    weights: self.weights,
                    chunks: &self.layout.chunks,
                    limb_start: 0,
                    mixes: self.mixes,
                    low: self.low,
                    suffix: self.suffix,
                    full: self.full,
                    last_full: self.last_full,
                    rows: &mut rows,
                }
                .neon(simd);
                self.finish(rows)
            }
        }
        EvalCheck {
            layout: &layout,
            weights: &weights,
            mixes: &mixes,
            low: &low,
            high: &high,
            suffix: &suffix,
            full: &full,
            last_full: &last_full,
        }
    });
}

#[test]
fn layout_refuses_intervals_the_limbs_leave_over() {
    let words: Vec<_> = [(0, 20), (20, 20), (41, 17)]
        .into_iter()
        .map(|(bit, width)| Interval::new(WordShape { bit, width }).unwrap())
        .collect();
    let chunks = || BitChunks::from_intervals(words.clone(), 61, 6);
    assert!(Layout::new(vec![2, 1], chunks(), 40).is_ok());
    assert_eq!(
        Layout::new(vec![2], chunks(), 40).err(),
        Some("fp64 limbs and bit intervals differ in number")
    );
}

/// The round kernels of the small field keep their products unreduced. They
/// give what reduced arithmetic gives, for tables of every length modulo 4
/// and for the largest elements.
#[test]
fn deferred_round_kernels_match_reduced_arithmetic() {
    use super::sumcheck::{dot_round, fold, fold_dot_round};

    let top = u128::from(crate::fp64_field::MODULUS - 1);
    let element = |i: usize| match i % 5 {
        0 => Fq2::from_coordinates([top, top]),
        1 => Fq2::from_coordinates([top - i as u128, 0]),
        _ => Fq2::from_coordinates([(i * i) as u128 + 3, top - 7 * i as u128]),
    };
    let reduced = |left: &[Fq2], right: &[Fq2]| {
        let mut sums = [Fq2::ZERO; 2];
        for (a, b) in left.chunks(2).zip(right.chunks(2)) {
            let a1 = a.get(1).copied().unwrap_or(Fq2::ZERO);
            let b1 = b.get(1).copied().unwrap_or(Fq2::ZERO);
            sums[0] = sums[0] + a[0] * b[0];
            sums[1] = sums[1] + (a1 - a[0]) * (b1 - b[0]);
        }
        sums
    };
    let at = Fq2::from_coordinates([top - 2, 5]);
    for len in (0..=9).chain([2047, 2048, 2049, 4099]) {
        let left: Vec<_> = (0..len).map(element).collect();
        let right: Vec<_> = (0..len).map(|i| element(3 * i + 1)).collect();
        assert_eq!(dot_round(&left, &right), reduced(&left, &right), "{len}");
        assert_eq!(Fq2::dot_sums(&left, &right), reduced(&left, &right));

        let folded = [fold(left.clone(), at), fold(right.clone(), at)];
        let (mut a, mut b) = (left, right);
        let coefficients = fold_dot_round(&mut a, &mut b, at);
        assert_eq!([a, b], folded, "{len}");
        assert_eq!(coefficients, reduced(&folded[0], &folded[1]), "{len}");
    }
}

#[cfg(feature = "std")]
#[test]
#[ignore = "manual release benchmark for fp64_bit_sumcheck LimbMixes and evaluate_weights"]
fn bench_fp64_bit_sumcheck_weights() {
    use std::{hint::black_box, time::Instant};

    const SLOTS: usize = 32_768;
    const ITERS: usize = 30;
    let mixes: [Fq2; COLUMNS] = core::array::from_fn(|i| {
        Fq2::from_coordinates([
            u128::from(crate::fp64_field::MODULUS - 1 - (i as u64).wrapping_mul(97)),
            u128::from(crate::fp64_field::MODULUS - 1 - (i as u64).wrapping_mul(0x0123_4567_89ab)),
        ])
    });
    let mut weights = Vec::with_capacity(SLOTS);
    let mut limb_counts = Vec::with_capacity(SLOTS);
    let mut words = Vec::new();
    let mut bit = 0usize;
    let mut cur = Fp::from(7);
    let step = Fp::from_raw([
        0x9e37_79b9_7f4a_7c15,
        0x6a09_e667_f3bc_c908,
        0xbb67_ae85_84ca_a73b,
        0x1234_5678_9abc_def0,
    ]);
    for s in 0..SLOTS {
        cur += step;
        // Mix ~80% full 255-bit slots, ~10% zero slots, ~10% 1-bit slots.
        if s % 10 == 0 {
            weights.push(Fp::SC_ZERO);
            limb_counts.push(LIMBS as u8);
            for offset in (0..255).step_by(LIMB_BITS) {
                let width = (255 - offset).min(LIMB_BITS) as u8;
                words.push(Interval::new(WordShape { bit, width }).unwrap());
                bit += usize::from(width);
            }
        } else if s % 10 == 1 {
            weights.push(cur);
            limb_counts.push(1);
            words.push(Interval::new(WordShape { bit, width: 1 }).unwrap());
            bit += 1;
        } else {
            weights.push(cur);
            limb_counts.push(LIMBS as u8);
            for offset in (0..255).step_by(LIMB_BITS) {
                let width = (255 - offset).min(LIMB_BITS) as u8;
                words.push(Interval::new(WordShape { bit, width }).unwrap());
                bit += usize::from(width);
            }
        }
    }
    let log = bit.next_power_of_two().ilog2() as usize;
    let point: Vec<_> = (0..log)
        .map(|i| Fq2::from_coordinates([17 + i as u128, 31 + 7 * i as u128]))
        .collect();
    let chunks = BitChunks::from_intervals(words, bit, log);
    let layout = Layout::new(limb_counts, chunks, 48).unwrap();

    // Warmup
    let expected = layout.evaluate_weights(&weights, &mixes, &point);

    let mut samples = Vec::with_capacity(ITERS);
    for _ in 0..ITERS {
        let t0 = Instant::now();
        let got =
            layout.evaluate_weights(black_box(&weights), black_box(&mixes), black_box(&point));
        samples.push(t0.elapsed());
        assert_eq!(got, expected);
    }
    samples.sort();
    let median_ms = samples[ITERS / 2].as_secs_f64() * 1e3;
    let min_ms = samples[0].as_secs_f64() * 1e3;
    eprintln!(
        "fp64 evaluate_weights ({SLOTS} slots, log={log}): median={median_ms:.3} ms  min={min_ms:.3} ms"
    );
}
