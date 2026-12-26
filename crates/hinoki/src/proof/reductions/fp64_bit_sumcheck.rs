//! The masked bridge into the fixed fp64 bit sumcheck.
//!
//! Split each Pallas slot and coefficient into small digits. The verifier
//! batches the resulting bounded integer column identities in Fq² after
//! receiving the XOR-masked column sums.

use alloc::{vec, vec::Vec};
#[cfg(feature = "multicore")]
use std::sync::{
    OnceLock,
    atomic::{AtomicUsize, Ordering},
};

use ff::{Field, PrimeField};
use pasta_curves::pallas::Base as Fp;

use super::super::proof_encoding::{read_rounds, take, write_rounds};

use super::{
    bit_sumcheck::{BitChunks, Interval},
    masked_pallas,
    sumcheck::{Round, SumcheckField, eq_table, eval_round, replay},
};
#[cfg(feature = "multicore")]
use crate::multicore::prelude::*;
use crate::{
    circuit::relation::{Packed, Relation, WordShape},
    fp64_field::Fq2,
    pcs::{
        Shape,
        bitz::{self, COLUMNS, LIMB_BITS, LIMBS},
    },
    transcript::Blake2sTranscript,
};

const LIMB_MASK: u64 = (1 << LIMB_BITS) - 1;
const TOP_LIMB_BITS: usize = 255 % LIMB_BITS; // 15 for LIMB_BITS = 20
#[cfg(feature = "multicore")]
const STANDARD_FP_FLAG: u32 = 1u32 << 31;
#[cfg(feature = "multicore")]
const OFFSET_MASK: u32 = !STANDARD_FP_FLAG;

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
    #[cfg(feature = "multicore")]
    #[cfg_attr(feature = "device-key", serde(skip))]
    slot_offsets: OnceLock<Vec<u32>>,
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
            #[cfg(feature = "multicore")]
            slot_offsets: OnceLock::new(),
        })
    }

    pub(in crate::proof) fn discard_prover_data(&mut self) {
        self.chunks.discard_prover_data();
    }

    #[cfg(feature = "multicore")]
    fn slot_offsets(&self) -> &[u32] {
        self.slot_offsets.get_or_init(|| {
            let intervals = self.chunks.raw_intervals();
            let mut offsets = Vec::with_capacity(self.limb_counts.len());
            let mut acc = 0usize;
            for &count in &self.limb_counts {
                let count = usize::from(count);
                let mut entry = acc as u32;
                if count == LIMBS && is_standard_fp_intervals(&intervals[acc..acc + LIMBS]) {
                    entry |= STANDARD_FP_FLAG;
                }
                offsets.push(entry);
                acc += count;
            }
            offsets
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

    fn limbs(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.limb_counts
            .iter()
            .enumerate()
            .flat_map(|(slot, &count)| (0..usize::from(count)).map(move |digit| (slot, digit)))
    }

    fn column_sums(&self, digits: &[[u32; LIMBS]], witness: &Packed) -> [u64; COLUMNS] {
        #[cfg(feature = "multicore")]
        if self.limb_counts.len() >= 2048
            && cfg!(feature = "experimental-circuit")
            && crate::multicore::current_num_threads() > 1
        {
            let chunk = (self.limb_counts.len() / 16).max(2048);
            let offsets = self.slot_offsets();
            let intervals = self.chunks.raw_intervals();
            return self
                .limb_counts
                .par_chunks(chunk)
                .enumerate()
                .map(|(chunk_idx, counts)| {
                    let base_slot = chunk_idx * chunk;
                    let mut sums = [0u64; COLUMNS];
                    for (local, &count) in counts.iter().enumerate() {
                        let slot = base_slot + local;
                        let first = (offsets[slot] & OFFSET_MASK) as usize;
                        let slot_digits = &digits[slot];
                        for digit in 0..usize::from(count) {
                            let value = witness.read(intervals[first + digit].word());
                            let columns = &mut sums[digit..digit + LIMBS];
                            for (&d, sum) in slot_digits.iter().zip(columns) {
                                *sum += value * u64::from(d);
                            }
                        }
                    }
                    sums
                })
                .reduce(
                    || [0u64; COLUMNS],
                    |mut a, b| {
                        for (x, y) in a.iter_mut().zip(b) {
                            *x += y;
                        }
                        a
                    },
                );
        }
        let mut sums = [0; COLUMNS];
        for ((slot, digit), word) in self.limbs().zip(self.chunks.intervals()) {
            let value = witness.read(word);
            let columns = &mut sums[digit..digit + LIMBS];
            for (&digit, sum) in digits[slot].iter().zip(columns) {
                *sum += value * u64::from(digit);
            }
        }
        sums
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
        witness: &Packed,
        column_pads: &[u64],
        masks: &[[Fq2; 2]],
        transcript: &mut Blake2sTranscript,
    ) -> Option<(Proof, Terminal)> {
        #[cfg(feature = "multicore")]
        let parallel = cfg!(feature = "experimental-circuit")
            && pallas_weights.len() >= 2048
            && crate::multicore::current_num_threads() > 1;
        let to_digits = if cfg!(feature = "experimental-circuit") {
            digits_fast
        } else {
            digits
        };
        #[cfg(feature = "multicore")]
        let digit_table: Vec<_> = if parallel {
            pallas_weights.par_iter().copied().map(to_digits).collect()
        } else {
            pallas_weights.iter().copied().map(to_digits).collect()
        };
        #[cfg(not(feature = "multicore"))]
        let digit_table: Vec<_> = pallas_weights.iter().copied().map(to_digits).collect();
        let clear = self.column_sums(&digit_table, witness);
        let mask = (1 << self.column_bits) - 1;
        let columns = core::array::from_fn(|i| clear[i] ^ (column_pads[i] & mask));
        let mixes = self.mixes(&columns, transcript)?;
        let coordinates = mixes.map(Fq2::raw_coordinates);
        let total_limbs = self.chunks.intervals().len();
        #[cfg(feature = "multicore")]
        let weights = if parallel {
            const CHUNK: usize = 1024;
            let offsets = self.slot_offsets();
            let mut weights = vec![Fq2::ZERO; total_limbs];
            let mut rest = weights.as_mut_slice();
            let mut slices = Vec::with_capacity(self.limb_counts.len().div_ceil(CHUNK));
            let mut start_slot = 0;
            while start_slot < self.limb_counts.len() {
                let end_slot = (start_slot + CHUNK).min(self.limb_counts.len());
                let first_limb = (offsets[start_slot] & OFFSET_MASK) as usize;
                let end_limb = if end_slot < self.limb_counts.len() {
                    (offsets[end_slot] & OFFSET_MASK) as usize
                } else {
                    total_limbs
                };
                let (part, tail) = rest.split_at_mut(end_limb - first_limb);
                slices.push((start_slot..end_slot, part));
                rest = tail;
                start_slot = end_slot;
            }
            slices.into_par_iter().for_each(|(slot_range, out)| {
                let mut pos = 0;
                for slot in slot_range {
                    let d = &digit_table[slot];
                    for digit in 0..usize::from(self.limb_counts[slot]) {
                        out[pos] = limb_weight(d, &coordinates, digit);
                        pos += 1;
                    }
                }
            });
            weights
        } else {
            let mut weights = Vec::with_capacity(total_limbs);
            weights.extend(
                self.limbs()
                    .map(|(slot, digit)| limb_weight(&digit_table[slot], &coordinates, digit)),
            );
            weights
        };
        #[cfg(not(feature = "multicore"))]
        let weights = {
            let mut weights = Vec::with_capacity(total_limbs);
            weights.extend(
                self.limbs()
                    .map(|(slot, digit)| limb_weight(&digit_table[slot], &coordinates, digit)),
            );
            weights
        };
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

    pub(in crate::proof) fn verify(
        &self,
        pallas_weights: &[Fp],
        log_bits: usize,
        proof: &Proof,
        transcript: &mut Blake2sTranscript,
    ) -> Option<Terminal> {
        let mixes = self.mixes(&proof.columns, transcript)?;
        let initial = combine_columns(&proof.columns, &mixes);
        let (value, point) = replay(&proof.rounds, log_bits, initial, transcript)?;
        let weight = self.evaluate_weights(pallas_weights, &mixes, &point);
        Some(terminal(value, point, weight, mixes))
    }

    fn evaluate_weights(&self, weights: &[Fp], mixes: &[Fq2; COLUMNS], point: &[Fq2]) -> Fq2 {
        let (low, high) = point.split_at(point.len().div_ceil(2));
        let low = eq_table(low);
        let high = eq_table(high);
        let mut suffix = vec![Fq2::ZERO; low.len() + 1];
        for (i, &value) in low.iter().enumerate().rev() {
            suffix[i] = value + suffix[i + 1].double();
        }
        // A full limb wholly inside one row has the same low-address
        // evaluation in every row. Short and split limbs use the suffixes.
        let full: Vec<_> = suffix
            .windows(LIMB_BITS + 1)
            .map(|w| w[0] - w[LIMB_BITS].scale(1 << LIMB_BITS))
            .collect();
        let coordinates = mixes.map(Fq2::raw_coordinates);
        if cfg!(feature = "experimental-circuit") {
            let full_top: Vec<_> = suffix
                .windows(TOP_LIMB_BITS + 1)
                .map(|w| w[0] - w[TOP_LIMB_BITS].scale(1 << TOP_LIMB_BITS))
                .collect();
            let low_log = point.len().div_ceil(2);
            let low_len = low.len();
            debug_assert_eq!(low_len, 1usize << low_log);
            let low_mask = low_len - 1;
            let high_len = high.len();
            let coords0: [[u64; 2]; LIMBS] = coordinates[..LIMBS].try_into().unwrap();
            // Precompute T[s][i] = sum_{k=0..12} mix[i+k]*full[s+20k] + mix[i+12]*full_top[s+240]
            // for every in-row full 255-bit Pallas slot offset `s <= low_len - 255`.
            // Replaces 390 u128 muls + 52 reductions per full Fp slot with 26 u128 muls + 1 reduction!
            let fp_table: Vec<[[u64; 2]; LIMBS]> =
                if low_len >= 255 && self.limb_counts.len() >= 1024 {
                    build_fp_slot_table(mixes, &full, &full_top, low_len)
                } else {
                    Vec::new()
                };
            let max_fp_start = low_len.saturating_sub(255);
            let accumulate_word = |word: WordShape, weight: Fq2, rows: &mut [Fq2]| {
                let mut bit = word.bit;
                let mut remaining = usize::from(word.width);
                if remaining == 1 {
                    let row = &mut rows[bit >> low_log];
                    *row = *row + weight * low[bit & low_mask];
                    return;
                }
                if remaining == LIMB_BITS
                    && let Some(&interval) = full.get(bit & low_mask)
                {
                    let row = &mut rows[bit >> low_log];
                    *row = *row + weight * interval;
                    return;
                }
                if remaining == TOP_LIMB_BITS
                    && let Some(&interval) = full_top.get(bit & low_mask)
                {
                    let row = &mut rows[bit >> low_log];
                    *row = *row + weight * interval;
                    return;
                }
                let mut offset = 0;
                while remaining != 0 {
                    let start = bit & low_mask;
                    let len = remaining.min(low_len - start);
                    let interval = if len == 1 {
                        low[start]
                    } else {
                        suffix[start] - suffix[start + len].scale(1 << len)
                    };
                    let prod = weight * interval;
                    let row = &mut rows[bit >> low_log];
                    *row = *row
                        + if offset == 0 {
                            prod
                        } else {
                            prod.scale(1 << offset)
                        };
                    bit += len;
                    remaining -= len;
                    offset += len;
                }
            };

            #[cfg(feature = "multicore")]
            {
                let threads = crate::multicore::current_num_threads();
                if self.limb_counts.len() >= 2048 && threads > 1 {
                    let offsets = self.slot_offsets();
                    let intervals = self.chunks.raw_intervals();
                    let num_workers = threads.min(self.limb_counts.len().div_ceil(1024));
                    let chunk = (self.limb_counts.len() / (num_workers * 4)).max(512);
                    let num_chunks = self.limb_counts.len().div_ceil(chunk);
                    let next_chunk = AtomicUsize::new(0);
                    let use_fp_table = !fp_table.is_empty();
                    let mut worker_rows: Vec<Vec<Fq2>> = (0..num_workers)
                        .into_par_iter()
                        .map(|_| {
                            let mut rows = vec![Fq2::ZERO; high_len];
                            loop {
                                let c = next_chunk.fetch_add(1, Ordering::Relaxed);
                                if c >= num_chunks {
                                    break;
                                }
                                let start_slot = c * chunk;
                                let end_slot = (start_slot + chunk).min(self.limb_counts.len());
                                for slot in start_slot..end_slot {
                                    let w = weights[slot];
                                    if w == Fp::ZERO {
                                        continue;
                                    }
                                    let count = usize::from(self.limb_counts[slot]);
                                    if count == 0 {
                                        continue;
                                    }
                                    let raw_off = offsets[slot];
                                    let first = (raw_off & OFFSET_MASK) as usize;
                                    let d = digits_fast(w);
                                    if count == 1 {
                                        let word = intervals[first].word();
                                        let weight = fp_slot_dot(&d, &coords0);
                                        if word.width == 1 {
                                            let bit = word.bit;
                                            let row = &mut rows[bit >> low_log];
                                            *row = *row + weight * low[bit & low_mask];
                                        } else {
                                            accumulate_word(word, weight, &mut rows);
                                        }
                                        continue;
                                    }
                                    if use_fp_table && (raw_off & STANDARD_FP_FLAG) != 0 {
                                        let bit0 = intervals[first].word().bit;
                                        let start = bit0 & low_mask;
                                        if start <= max_fp_start {
                                            let row = &mut rows[bit0 >> low_log];
                                            *row = *row + fp_slot_dot(&d, &fp_table[start]);
                                            continue;
                                        }
                                    }
                                    for digit in 0..count {
                                        let word = intervals[first + digit].word();
                                        let weight = limb_weight(&d, &coordinates, digit);
                                        accumulate_word(word, weight, &mut rows);
                                    }
                                }
                            }
                            rows
                        })
                        .collect();
                    let (first, rest) = worker_rows.split_first_mut().unwrap();
                    for other in rest.iter() {
                        for (dst, &src) in first.iter_mut().zip(other) {
                            *dst = *dst + src;
                        }
                    }
                    return high
                        .into_iter()
                        .zip(first.iter().copied())
                        .fold(Fq2::ZERO, |acc, (h, row)| acc + h * row);
                }
            }

            let mut rows = vec![Fq2::ZERO; high_len];
            let mut words = self.chunks.intervals();
            let use_fp_table = !fp_table.is_empty();
            for (slot, &count) in self.limb_counts.iter().enumerate() {
                let count = usize::from(count);
                let w = weights[slot];
                if w == Fp::ZERO {
                    if count > 0 {
                        words.nth(count - 1);
                    }
                    continue;
                }
                let d = digits_fast(w);
                if count == 1 {
                    let word = words.next().expect("one interval per limb");
                    let weight = fp_slot_dot(&d, &coords0);
                    if word.width == 1 {
                        let bit = word.bit;
                        let row = &mut rows[bit >> low_log];
                        *row = *row + weight * low[bit & low_mask];
                    } else {
                        accumulate_word(word, weight, &mut rows);
                    }
                    continue;
                }
                if use_fp_table && count == LIMBS {
                    let batch: [WordShape; LIMBS] =
                        core::array::from_fn(|_| words.next().expect("one interval per limb"));
                    let bit0 = batch[0].bit;
                    let start = bit0 & low_mask;
                    if start <= max_fp_start && is_standard_fp_words(&batch) {
                        let row = &mut rows[bit0 >> low_log];
                        *row = *row + fp_slot_dot(&d, &fp_table[start]);
                        continue;
                    }
                    for (digit, word) in batch.into_iter().enumerate() {
                        let weight = limb_weight(&d, &coordinates, digit);
                        accumulate_word(word, weight, &mut rows);
                    }
                    continue;
                }
                for digit in 0..count {
                    let word = words.next().expect("one interval per limb");
                    let weight = limb_weight(&d, &coordinates, digit);
                    accumulate_word(word, weight, &mut rows);
                }
            }
            return high
                .into_iter()
                .zip(rows)
                .fold(Fq2::ZERO, |acc, (h, row)| acc + h * row);
        }
        let mut rows = vec![Fq2::ZERO; high.len()];
        let mut words = self.chunks.intervals();
        for (slot, &count) in self.limb_counts.iter().enumerate() {
            let digits = digits(weights[slot]);
            for digit in 0..usize::from(count) {
                let word = words.next().expect("one interval per limb");
                let weight = limb_weight(&digits, &coordinates, digit);
                let mut bit = word.bit;
                let mut remaining = usize::from(word.width);
                if remaining == LIMB_BITS
                    && let Some(&interval) = full.get(bit % low.len())
                {
                    let row = &mut rows[bit / low.len()];
                    *row = *row + weight * interval;
                    continue;
                }
                let mut offset = 0;
                while remaining != 0 {
                    let start = bit % low.len();
                    let len = remaining.min(low.len() - start);
                    let interval = suffix[start] - suffix[start + len].scale(1 << len);
                    let row = &mut rows[bit / low.len()];
                    *row = *row + (weight * interval).scale(1 << offset);
                    bit += len;
                    remaining -= len;
                    offset += len;
                }
            }
        }
        // `Layout::new` checked that the limbs use every interval.
        high.into_iter()
            .zip(rows)
            .fold(Fq2::ZERO, |acc, (h, row)| acc + h * row)
    }
}

#[cfg(feature = "multicore")]
#[inline]
fn is_standard_fp_intervals(intervals: &[Interval]) -> bool {
    const { assert!(LIMB_BITS == 20 && LIMBS == 13 && TOP_LIMB_BITS == 15) };
    let bit0 = intervals[0].word().bit;
    for (k, interval) in intervals.iter().enumerate() {
        let w = interval.word();
        let expected_width = if k + 1 == LIMBS {
            TOP_LIMB_BITS as u8
        } else {
            LIMB_BITS as u8
        };
        if w.bit != bit0 + k * LIMB_BITS || w.width != expected_width {
            return false;
        }
    }
    true
}

#[inline]
fn is_standard_fp_words(words: &[WordShape; LIMBS]) -> bool {
    const { assert!(LIMB_BITS == 20 && LIMBS == 13 && TOP_LIMB_BITS == 15) };
    let bit0 = words[0].bit;
    for (k, &w) in words.iter().enumerate() {
        let expected_width = if k + 1 == LIMBS {
            TOP_LIMB_BITS as u8
        } else {
            LIMB_BITS as u8
        };
        if w.bit != bit0 + k * LIMB_BITS || w.width != expected_width {
            return false;
        }
    }
    true
}

/// Build `T[s][i] = sum_{k=0..12} mix[i+k]*full[s+20k] + mix[i+12]*full_top[s+240]`
/// for `s in 0..=low_len - 255` using the O(1)-per-entry shift recurrence
/// `A[s+20][i+1] = A[s][i] - mix[i]*full[s] + mix[i+12]*full[s+240]` across the
/// 20 independent residue classes `s % 20`.
fn build_fp_slot_table(
    mixes: &[Fq2; COLUMNS],
    full: &[Fq2],
    full_top: &[Fq2],
    low_len: usize,
) -> Vec<[[u64; 2]; LIMBS]> {
    const { assert!(LIMB_BITS == 20 && LIMBS == 13 && TOP_LIMB_BITS == 15) };
    let table_len = low_len - 255 + 1;
    let build_residue = |r: usize| -> Vec<[[u64; 2]; LIMBS]> {
        let count = if r < table_len {
            (table_len - 1 - r) / LIMB_BITS + 1
        } else {
            0
        };
        let mut out = Vec::with_capacity(count);
        if count == 0 {
            return out;
        }
        let mut cur = [Fq2::ZERO; LIMBS];
        for (i, slot) in cur.iter_mut().enumerate() {
            let mut sum = Fq2::ZERO;
            for k in 0..(LIMBS - 1) {
                sum = sum + mixes[i + k] * full[r + k * LIMB_BITS];
            }
            *slot = sum;
        }
        let top0 = full_top[r + (LIMBS - 1) * LIMB_BITS];
        out.push(core::array::from_fn(|i| {
            (cur[i] + mixes[i + (LIMBS - 1)] * top0).raw_coordinates()
        }));

        let mut s = r + LIMB_BITS;
        while s < table_len {
            let prev_full = full[s - LIMB_BITS];
            let new_full = full[s - LIMB_BITS + (LIMBS - 1) * LIMB_BITS];
            for i in (1..LIMBS).rev() {
                cur[i] = cur[i - 1] - mixes[i - 1] * prev_full + mixes[i + LIMBS - 2] * new_full;
            }
            let mut c0 = Fq2::ZERO;
            for k in 0..(LIMBS - 1) {
                c0 = c0 + mixes[k] * full[s + k * LIMB_BITS];
            }
            cur[0] = c0;
            let top = full_top[s + (LIMBS - 1) * LIMB_BITS];
            out.push(core::array::from_fn(|i| {
                (cur[i] + mixes[i + (LIMBS - 1)] * top).raw_coordinates()
            }));
            s += LIMB_BITS;
        }
        out
    };

    #[cfg(feature = "multicore")]
    let lanes: Vec<Vec<[[u64; 2]; LIMBS]>> =
        if table_len >= 512 && crate::multicore::current_num_threads() > 1 {
            (0..LIMB_BITS).into_par_iter().map(build_residue).collect()
        } else {
            (0..LIMB_BITS).map(build_residue).collect()
        };
    #[cfg(not(feature = "multicore"))]
    let lanes: Vec<Vec<[[u64; 2]; LIMBS]>> = (0..LIMB_BITS).map(build_residue).collect();

    let mut table = vec![[[0u64; 2]; LIMBS]; table_len];
    for (r, lane) in lanes.into_iter().enumerate() {
        for (step, entry) in lane.into_iter().enumerate() {
            table[r + step * LIMB_BITS] = entry;
        }
    }
    table
}

#[inline]
fn fp_slot_dot(digits: &[u32; LIMBS], table_row: &[[u64; 2]; LIMBS]) -> Fq2 {
    let mut acc = [0u128; 2];
    for i in 0..LIMBS {
        let d = u128::from(digits[i]);
        acc[0] += d * u128::from(table_row[i][0]);
        acc[1] += d * u128::from(table_row[i][1]);
    }
    Fq2::from_coordinates(acc)
}

#[inline]
fn limb_weight(digits: &[u32; LIMBS], mixes: &[[u64; 2]; COLUMNS], start: usize) -> Fq2 {
    let window: &[[u64; 2]; LIMBS] = mixes[start..start + LIMBS].try_into().unwrap();
    let mut weighted = [0u128; 2];
    for i in 0..LIMBS {
        let d = u128::from(digits[i]);
        weighted[0] += d * u128::from(window[i][0]);
        weighted[1] += d * u128::from(window[i][1]);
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
    pub(in crate::proof) fn rounds_len(&self) -> usize {
        self.rounds.len()
    }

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
fn digits_fast(value: Fp) -> [u32; LIMBS] {
    const { assert!(LIMB_BITS == 20 && LIMBS == 13) };
    let repr = value.to_repr();
    let raw = repr.as_ref();
    let w0 = u64::from_le_bytes(raw[0..8].try_into().unwrap());
    let w1 = u64::from_le_bytes(raw[8..16].try_into().unwrap());
    let w2 = u64::from_le_bytes(raw[16..24].try_into().unwrap());
    let w3 = u64::from_le_bytes(raw[24..32].try_into().unwrap());
    const M: u64 = LIMB_MASK;
    [
        (w0 & M) as u32,
        ((w0 >> 20) & M) as u32,
        ((w0 >> 40) & M) as u32,
        (((w0 >> 60) | (w1 << 4)) & M) as u32,
        ((w1 >> 16) & M) as u32,
        ((w1 >> 36) & M) as u32,
        (((w1 >> 56) | (w2 << 8)) & M) as u32,
        ((w2 >> 12) & M) as u32,
        ((w2 >> 32) & M) as u32,
        (((w2 >> 52) | (w3 << 12)) & M) as u32,
        ((w3 >> 8) & M) as u32,
        ((w3 >> 28) & M) as u32,
        ((w3 >> 48) & M) as u32,
    ]
}

fn digits(value: Fp) -> [u32; LIMBS] {
    let repr = value.to_repr();
    core::array::from_fn(|limb| {
        let bit = limb * LIMB_BITS;
        let byte = bit / 8;
        let word = u32::from_le_bytes(core::array::from_fn(|i| {
            repr.as_ref().get(byte + i).copied().unwrap_or(0)
        }));
        (word >> (bit % 8)) & LIMB_MASK as u32
    })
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
            let weight = digits(weights[slot])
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
            #[cfg(feature = "multicore")]
            slot_offsets: OnceLock::new(),
        };
        assert_eq!(layout.evaluate_weights(&weights, &mixes, &point), expected);
    }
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

#[test]
fn fast_digits_and_parallel_evaluate_weights_match_reference() {
    for value in [
        Fp::ZERO,
        Fp::ONE,
        -Fp::ONE,
        Fp::from(u64::MAX),
        Fp::from(0x9e37_79b9_7f4a_7c15u64) * Fp::from(0x5851_f42d_4c95_7f2du64),
        -Fp::from(0x1234_5678_9abc_def1u64),
    ] {
        assert_eq!(digits_fast(value), digits(value));
    }

    // Exercise >2048 slots (parallel path), zero weights, width 1, 15, 20,
    // partial widths, full 255-bit Pallas slots (both in-row fp_table across
    // every s % 20 residue and row-boundary-splitting), and non-standard limbs.
    let mixes = std::array::from_fn(|i| Fq2::from_coordinates([i as u128 * 13 + 7, i as u128 + 3]));
    let log = 18usize; // 262,144 bits -> low_len = 512, high_len = 512
    let point: Vec<_> = (0..log)
        .map(|i| Fq2::from_coordinates([17 + i as u128, i as u128 * 5 + 3]))
        .collect();
    let eq = eq_table(&point);

    let mut limb_counts = Vec::new();
    let mut words = Vec::new();
    let mut weights = Vec::new();
    let mut expected = Fq2::ZERO;
    let mut cursor = 0usize;
    const FULL_FP: [u8; 13] = [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 15];
    for slot in 0..2400usize {
        let w = if slot % 7 == 0 {
            Fp::ZERO
        } else {
            Fp::from((slot as u64 + 1) * 97) * Fp::from(0x1234_5678_9abcu64)
        };
        weights.push(w);
        let widths: &[u8] = match slot % 6 {
            0 => &[1],
            1 => &[15],
            2 => &[20, 15],
            3 => &[7, 13],
            4 => &[20, 20, 1],
            _ => &FULL_FP,
        };
        limb_counts.push(widths.len() as u8);
        let d = digits(w);
        for (digit, &width) in widths.iter().enumerate() {
            let bit = cursor;
            cursor += usize::from(width);
            words.push(Interval::new(WordShape { bit, width }).unwrap());
            let lw = d.iter().enumerate().fold(Fq2::ZERO, |sum, (i, &dig)| {
                sum + mixes[digit + i].scale(u128::from(dig))
            });
            for k in 0..usize::from(width) {
                expected = expected + (eq[bit + k] * lw).scale(1 << k);
            }
        }
    }
    let layout = Layout {
        limb_counts,
        chunks: BitChunks::from_intervals(words, cursor, log),
        column_bits: 50,
        #[cfg(feature = "multicore")]
        slot_offsets: OnceLock::new(),
    };
    assert_eq!(layout.evaluate_weights(&weights, &mixes, &point), expected);

    // Also exercise prove + verify on the >2048-slot layout with STANDARD_FP_FLAG
    // set in slot_offsets, ensuring column_sums and prove mask OFFSET_MASK.
    let mut witness = Packed::new(1 << log);
    for (i, word) in witness.words.iter_mut().enumerate() {
        *word = (i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    let column_pads = [0x1234_5678u64; COLUMNS];
    let masks = vec![[Fq2::ZERO; 2]; log];
    let mut prover_t = Blake2sTranscript::with_domain("fp64 large test");
    let (proof, p_term) = layout
        .prove(&weights, &witness, &column_pads, &masks, &mut prover_t)
        .expect("large prove");
    let mut verifier_t = Blake2sTranscript::with_domain("fp64 large test");
    let v_term = layout
        .verify(&weights, log, &proof, &mut verifier_t)
        .expect("large verify");
    assert_eq!(p_term.value, v_term.value);
    assert_eq!(p_term.point, v_term.point);
    assert_eq!(p_term.weight, v_term.weight);
}
