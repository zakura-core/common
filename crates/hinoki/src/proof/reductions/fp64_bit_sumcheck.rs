//! The masked bridge into the fixed fp64 bit sumcheck.
//!
//! Split each Pallas slot and coefficient into small digits. The verifier
//! batches the resulting bounded integer column identities in Fq² after
//! receiving the XOR-masked column sums.

use alloc::{vec, vec::Vec};
use core::ops::Range;
use ff::PrimeField;
use pasta_curves::pallas::Base as Fp;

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
        const CHUNK: usize = 2048;
        #[cfg(feature = "multicore")]
        let chunks = left.par_chunks(CHUNK).zip(right.par_chunks(CHUNK));
        #[cfg(not(feature = "multicore"))]
        let chunks = left.chunks(CHUNK).zip(right.chunks(CHUNK));
        let [constant, quadratic] = chunks
            .map(|(a, b)| {
                let mut c = Fq2Products::default();
                let mut q = Fq2Products::default();
                let (a_pairs, a_rem) = a.as_chunks::<2>();
                let (b_pairs, b_rem) = b.as_chunks::<2>();
                for (&[a0, a1], &[b0, b1]) in a_pairs.iter().zip(b_pairs) {
                    c.add(a0, b0);
                    q.add(a1 - a0, b1 - b0);
                }
                if let (Some(&a0), Some(&b0)) = (a_rem.first(), b_rem.first()) {
                    c.add(a0, b0);
                    q.add(Self::ZERO - a0, Self::ZERO - b0);
                }
                [c, q]
            })
            .the_best_reduce(
                || [Fq2Products::default(); 2],
                |mut a, b| {
                    a[0].merge(b[0]);
                    a[1].merge(b[1]);
                    a
                },
            );
        [constant.sum(), quadratic.sum()]
    }

    fn fold_dot_round_slice(left: &mut Vec<Self>, right: &mut Vec<Self>, at: Self) -> [Self; 2] {
        let mut constant = Fq2Products::default();
        let mut quadratic = Fq2Products::default();
        let len = left.len();
        let next = len.div_ceil(2);
        let interpolate = |a: Self, b: Self| a + at * (b - a);
        for i in 0..len / 4 {
            let j = 4 * i;
            let a0 = interpolate(left[j], left[j + 1]);
            let a1 = interpolate(left[j + 2], left[j + 3]);
            let b0 = interpolate(right[j], right[j + 1]);
            let b1 = interpolate(right[j + 2], right[j + 3]);
            left[2 * i] = a0;
            left[2 * i + 1] = a1;
            right[2 * i] = b0;
            right[2 * i + 1] = b1;
            constant.add(a0, b0);
            quadratic.add(a1 - a0, b1 - b0);
        }
        let tail = len - len % 4;
        if tail < len {
            let a0 = interpolate(
                left[tail],
                left.get(tail + 1).copied().unwrap_or(Self::ZERO),
            );
            let b0 = interpolate(
                right[tail],
                right.get(tail + 1).copied().unwrap_or(Self::ZERO),
            );
            let mut a1 = Self::ZERO;
            let mut b1 = Self::ZERO;
            if tail + 2 < len {
                a1 = interpolate(left[tail + 2], Self::ZERO);
                b1 = interpolate(right[tail + 2], Self::ZERO);
                left[tail / 2 + 1] = a1;
                right[tail / 2 + 1] = b1;
            }
            left[tail / 2] = a0;
            right[tail / 2] = b0;
            constant.add(a0, b0);
            quadratic.add(a1 - a0, b1 - b0);
        }
        left.truncate(next);
        right.truncate(next);
        [constant.sum(), quadratic.sum()]
    }

    fn fold_dot_chunk_into(
        left: &[Self],
        right: &[Self],
        folded_left: &mut [Self],
        folded_right: &mut [Self],
        at: Self,
    ) -> [Self; 2] {
        let interpolate = |input: &[Self], index: usize| {
            let low = input[index];
            low + at * (input.get(index + 1).copied().unwrap_or(Self::ZERO) - low)
        };
        let mut constant = Fq2Products::default();
        let mut quadratic = Fq2Products::default();
        let (left_pairs, left_tail) = folded_left.as_chunks_mut::<2>();
        let (right_pairs, right_tail) = folded_right.as_chunks_mut::<2>();
        let tail = 4 * left_pairs.len();
        for (i, (a, b)) in left_pairs.iter_mut().zip(right_pairs).enumerate() {
            let start = 4 * i;
            *a = [interpolate(left, start), interpolate(left, start + 2)];
            *b = [interpolate(right, start), interpolate(right, start + 2)];
            constant.add(a[0], b[0]);
            quadratic.add(a[1] - a[0], b[1] - b[0]);
        }
        if let (Some(a), Some(b)) = (left_tail.first_mut(), right_tail.first_mut()) {
            *a = interpolate(left, tail);
            *b = interpolate(right, tail);
            constant.add(*a, *b);
            quadratic.add(*a, *b);
        }
        [constant.sum(), quadratic.sum()]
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

    /// Extract each slot's digits while accumulating its integer columns.
    fn digits_and_column_sums(
        &self,
        runs: &[(Range<usize>, Range<usize>)],
        weights: &[Fp],
        witness: &[u64],
    ) -> (Vec<[u32; LIMBS]>, [u64; COLUMNS]) {
        let mut digit_table = vec![[0; LIMBS]; weights.len()];
        let mut rest = digit_table.as_mut_slice();
        let mut parts = Vec::with_capacity(runs.len());
        for (slots, limbs) in runs {
            let (part, tail) = rest.split_at_mut(slots.len());
            parts.push((slots.clone(), limbs.clone(), part));
            rest = tail;
        }
        let sums = parts
            .into_par_iter()
            .map(|(slots, limbs, part)| {
                let mut sums = [0; COLUMNS];
                let mut limb = limbs.start;
                for (slot, slot_digits) in slots.zip(part) {
                    let count = usize::from(self.limb_counts[slot]);
                    let start = limb;
                    limb += count;
                    let weight = &weights[slot];
                    if *weight == Fp::SC_ZERO {
                        continue;
                    }
                    *slot_digits = digits(weight);
                    for digit in 0..count {
                        let value =
                            Packed::read_words(witness, self.chunks.interval(start + digit));
                        let columns = &mut sums[digit..digit + LIMBS];
                        match value {
                            0 => (),
                            1 => {
                                for (&digit, sum) in slot_digits.iter().zip(columns) {
                                    *sum += u64::from(digit);
                                }
                            }
                            _ => {
                                for (&digit, sum) in slot_digits.iter().zip(columns) {
                                    *sum += value * u64::from(digit);
                                }
                            }
                        }
                    }
                }
                debug_assert_eq!(limb, limbs.end);
                sums
            })
            .the_best_reduce(
                || [0; COLUMNS],
                |a, b| core::array::from_fn(|i| a[i] + b[i]),
            );
        (digit_table, sums)
    }

    /// The weight of each limb, slot by slot.
    fn limb_weights(
        &self,
        runs: &[(Range<usize>, Range<usize>)],
        digits: &[[u32; LIMBS]],
        mixes: &LimbMixes,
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
            let mut remaining = part;
            for slot in slots {
                let (out, rest) = remaining.split_at_mut(usize::from(self.limb_counts[slot]));
                mixes.fill_slot(&digits[slot], out);
                remaining = rest;
            }
            debug_assert!(remaining.is_empty());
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
        let runs = self.slot_runs();
        let (digit_table, clear) = self.digits_and_column_sums(&runs, pallas_weights, witness);
        let mask = (1 << self.column_bits) - 1;
        let columns = core::array::from_fn(|i| clear[i] ^ (column_pads[i] & mask));
        let mixes = self.mixes(&columns, transcript)?;
        let weights = self.limb_weights(&runs, &digit_table, &LimbMixes::new(&mixes));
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
        let low_len = low.len();
        let low_mask = low_len - 1;
        let low_log = low_len.ilog2();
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
        let table = LimbMixes::new(mixes);
        let evaluate = |slots: Range<usize>, start_limb, row_count| {
            let mut scratch = [Fq2::ZERO; LIMBS];
            let mut rows = vec![Fq2Products::default(); row_count];
            let mut words = self.chunks.intervals().skip(start_limb);
            for slot in slots {
                let count = usize::from(self.limb_counts[slot]);
                if weights[slot] == Fp::SC_ZERO {
                    for _ in 0..count {
                        words.next().expect("one interval per limb");
                    }
                    continue;
                }
                let digits = digits(&weights[slot]);
                let slot_weights = &mut scratch[..count];
                table.fill_slot(&digits, slot_weights);
                for &weight in slot_weights.iter() {
                    let word = words.next().expect("one interval per limb");
                    let mut bit = word.bit;
                    let mut remaining = usize::from(word.width);
                    if remaining == 1 {
                        rows[bit >> low_log].add(weight, low[bit & low_mask]);
                        continue;
                    }
                    if remaining == LIMB_BITS
                        && let Some(&interval) = full.get(bit & low_mask)
                    {
                        rows[bit >> low_log].add(weight, interval);
                        continue;
                    }
                    if remaining == LAST_LIMB_BITS
                        && let Some(&interval) = last_full.get(bit & low_mask)
                    {
                        rows[bit >> low_log].add(weight, interval);
                        continue;
                    }
                    let mut offset = 0usize;
                    while remaining != 0 {
                        let start = bit & low_mask;
                        let len = remaining.min(low_len - start);
                        let interval = suffix[start] - suffix[start + len].scale_pow2(len as u32);
                        let interval = if offset == 0 {
                            interval
                        } else {
                            interval.scale_pow2(offset as u32)
                        };
                        rows[bit >> low_log].add(weight, interval);
                        bit += len;
                        remaining -= len;
                        offset += len;
                    }
                }
            }
            // `Layout::new` checked that the limbs use every interval.
            let mut total = Fq2Products::default();
            for (&h, row) in high.iter().zip(rows) {
                total.add(h, row.sum());
            }
            total
        };

        #[cfg(feature = "multicore")]
        {
            let threads = crate::multicore::current_num_threads();
            if threads > 1 && self.limb_counts.len() >= 4096 {
                let slots_per_task = self.limb_counts.len().div_ceil(threads);
                let mut tasks = Vec::with_capacity(threads);
                let mut start_limb = 0;
                for (i, counts) in self.limb_counts.chunks(slots_per_task).enumerate() {
                    let start_slot = i * slots_per_task;
                    tasks.push((start_slot..start_slot + counts.len(), start_limb));
                    start_limb += counts
                        .iter()
                        .map(|&count| usize::from(count))
                        .sum::<usize>();
                }
                // Each task allocates its own row sums. Size them to the last
                // row any interval can reach.
                let row_count = self
                    .chunks
                    .intervals()
                    .map(|word| (word.bit + usize::from(word.width) - 1) >> low_log)
                    .max()
                    .map_or(1, |last| last + 1);
                return tasks
                    .into_par_iter()
                    .map(|(slots, start_limb)| evaluate(slots, start_limb, row_count))
                    .the_best_reduce(Fq2Products::default, |mut a, b| {
                        a.merge(b);
                        a
                    })
                    .sum();
            }
        }
        evaluate(0..self.limb_counts.len(), 0, high.len()).sum()
    }
}

// Each 20-bit digit multiplies the four 32-bit halves of a mix.
// A lane sums at most 13 such products, so it stays below 2^56.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    feature = "experimental-field"
))]
mod avx2 {
    use super::{COLUMNS, Fq2, LIMB_MASK, LIMBS};
    use core::arch::x86_64::*;

    const _: () = assert!((LIMBS as u128) * (LIMB_MASK as u128) * (u32::MAX as u128) < 1 << 56);

    pub(super) struct LimbMixes([__m256i; COLUMNS]);

    impl LimbMixes {
        #[allow(unsafe_code)]
        pub(super) fn new(mixes: &[Fq2; COLUMNS]) -> Self {
            Self(mixes.map(|mix| {
                let [x, y] = mix.coordinates();
                // SAFETY: This module is only compiled for AVX2 targets.
                unsafe {
                    _mm256_setr_epi64x(
                        x as u32 as i64,
                        (x >> 32) as i64,
                        y as u32 as i64,
                        (y >> 32) as i64,
                    )
                }
            }))
        }

        #[inline]
        #[allow(unsafe_code)]
        fn weights<const N: usize>(&self, digits: &[u32; LIMBS], start: usize) -> [Fq2; N] {
            let mixes = &self.0[start..start + LIMBS + N - 1];
            // SAFETY: AVX2 is enabled at compile time. All loads use checked indexing.
            unsafe {
                let mut sums = [_mm256_setzero_si256(); N];
                for (i, &digit) in digits.iter().enumerate() {
                    let d = _mm256_set1_epi32(digit as i32);
                    for (j, sum) in sums.iter_mut().enumerate() {
                        *sum = _mm256_add_epi64(*sum, _mm256_mul_epu32(d, mixes[i + j]));
                    }
                }
                sums.map(|sum| {
                    // The low sum can exceed 32 bits, so add the shifted high sum.
                    let combine =
                        |lo: i64, hi: i64| u128::from(lo as u64) + (u128::from(hi as u64) << 32);
                    Fq2::from_coordinates([
                        combine(
                            _mm256_extract_epi64::<0>(sum),
                            _mm256_extract_epi64::<1>(sum),
                        ),
                        combine(
                            _mm256_extract_epi64::<2>(sum),
                            _mm256_extract_epi64::<3>(sum),
                        ),
                    ])
                })
            }
        }

        #[inline]
        pub(super) fn fill_slot(&self, digits: &[u32; LIMBS], out: &mut [Fq2]) {
            // Adjacent limbs use the same digits with the mixes shifted by one.
            let (pairs, tail) = out.as_chunks_mut::<2>();
            for (i, pair) in pairs.iter_mut().enumerate() {
                *pair = self.weights::<2>(digits, 2 * i);
            }
            if let [last] = tail {
                *last = self.weights::<1>(digits, 2 * pairs.len())[0];
            }
        }
    }
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    feature = "experimental-field"
))]
use avx2::LimbMixes;

// Each 20-bit digit multiplies the four 32-bit halves of a mix using widening
// 32x32->64 NEON `vmull_u32` / `vmlal_u32` / `vmlal_high_u32`. At most 13
// products accumulate into each 64-bit lane (< 2^56).
#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
mod neon {
    use super::{COLUMNS, Fq2, LIMB_MASK, LIMBS};
    use core::arch::aarch64::*;

    const MIX_TABLE_LEN: usize = COLUMNS + 3;
    const _: () = assert!(LIMBS == 13 && COLUMNS == 2 * LIMBS - 1 && MIX_TABLE_LEN > COLUMNS);
    const _: () = assert!((LIMBS as u128) * (LIMB_MASK as u128) * (u32::MAX as u128) < 1 << 56);

    pub(super) struct LimbMixes {
        lo0: [u32; MIX_TABLE_LEN],
        hi0: [u32; MIX_TABLE_LEN],
        lo1: [u32; MIX_TABLE_LEN],
        hi1: [u32; MIX_TABLE_LEN],
    }

    impl LimbMixes {
        pub(super) fn new(mixes: &[Fq2; COLUMNS]) -> Self {
            let raw = mixes.map(Fq2::coordinates);
            Self {
                lo0: core::array::from_fn(|i| raw.get(i).map_or(0, |r| r[0] as u32)),
                hi0: core::array::from_fn(|i| raw.get(i).map_or(0, |r| (r[0] >> 32) as u32)),
                lo1: core::array::from_fn(|i| raw.get(i).map_or(0, |r| r[1] as u32)),
                hi1: core::array::from_fn(|i| raw.get(i).map_or(0, |r| (r[1] >> 32) as u32)),
            }
        }

        #[allow(unsafe_code)]
        #[inline(always)]
        unsafe fn dot_loaded(
            &self,
            d0: uint32x4_t,
            d1: uint32x4_t,
            d2: uint32x4_t,
            d3_lo: uint32x2_t,
            start: usize,
        ) -> Fq2 {
            // SAFETY: Caller guarantees `start + LIMBS <= COLUMNS`. Since
            // `LIMBS == 13` and `MIX_TABLE_LEN == COLUMNS + 3 == 28`, the four
            // loads read indices `start..start + 14 <= 26 < 28`.
            unsafe {
                let p_lo0 = self.lo0.as_ptr().add(start);
                let p_hi0 = self.hi0.as_ptr().add(start);
                let p_lo1 = self.lo1.as_ptr().add(start);
                let p_hi1 = self.hi1.as_ptr().add(start);

                let m_lo0 = vld1q_u32(p_lo0);
                let m_hi0 = vld1q_u32(p_hi0);
                let m_lo1 = vld1q_u32(p_lo1);
                let m_hi1 = vld1q_u32(p_hi1);
                let d0_lo = vget_low_u32(d0);
                let mut acc_lo0 = vmull_u32(d0_lo, vget_low_u32(m_lo0));
                let mut acc_hi0 = vmull_u32(d0_lo, vget_low_u32(m_hi0));
                let mut acc_lo1 = vmull_u32(d0_lo, vget_low_u32(m_lo1));
                let mut acc_hi1 = vmull_u32(d0_lo, vget_low_u32(m_hi1));
                acc_lo0 = vmlal_high_u32(acc_lo0, d0, m_lo0);
                acc_hi0 = vmlal_high_u32(acc_hi0, d0, m_hi0);
                acc_lo1 = vmlal_high_u32(acc_lo1, d0, m_lo1);
                acc_hi1 = vmlal_high_u32(acc_hi1, d0, m_hi1);

                let m_lo0 = vld1q_u32(p_lo0.add(4));
                let m_hi0 = vld1q_u32(p_hi0.add(4));
                let m_lo1 = vld1q_u32(p_lo1.add(4));
                let m_hi1 = vld1q_u32(p_hi1.add(4));
                let d1_lo = vget_low_u32(d1);
                acc_lo0 = vmlal_u32(acc_lo0, d1_lo, vget_low_u32(m_lo0));
                acc_hi0 = vmlal_u32(acc_hi0, d1_lo, vget_low_u32(m_hi0));
                acc_lo1 = vmlal_u32(acc_lo1, d1_lo, vget_low_u32(m_lo1));
                acc_hi1 = vmlal_u32(acc_hi1, d1_lo, vget_low_u32(m_hi1));
                acc_lo0 = vmlal_high_u32(acc_lo0, d1, m_lo0);
                acc_hi0 = vmlal_high_u32(acc_hi0, d1, m_hi0);
                acc_lo1 = vmlal_high_u32(acc_lo1, d1, m_lo1);
                acc_hi1 = vmlal_high_u32(acc_hi1, d1, m_hi1);

                let m_lo0 = vld1q_u32(p_lo0.add(8));
                let m_hi0 = vld1q_u32(p_hi0.add(8));
                let m_lo1 = vld1q_u32(p_lo1.add(8));
                let m_hi1 = vld1q_u32(p_hi1.add(8));
                let d2_lo = vget_low_u32(d2);
                acc_lo0 = vmlal_u32(acc_lo0, d2_lo, vget_low_u32(m_lo0));
                acc_hi0 = vmlal_u32(acc_hi0, d2_lo, vget_low_u32(m_hi0));
                acc_lo1 = vmlal_u32(acc_lo1, d2_lo, vget_low_u32(m_lo1));
                acc_hi1 = vmlal_u32(acc_hi1, d2_lo, vget_low_u32(m_hi1));
                acc_lo0 = vmlal_high_u32(acc_lo0, d2, m_lo0);
                acc_hi0 = vmlal_high_u32(acc_hi0, d2, m_hi0);
                acc_lo1 = vmlal_high_u32(acc_lo1, d2, m_lo1);
                acc_hi1 = vmlal_high_u32(acc_hi1, d2, m_hi1);

                acc_lo0 = vmlal_u32(acc_lo0, d3_lo, vld1_u32(p_lo0.add(12)));
                acc_hi0 = vmlal_u32(acc_hi0, d3_lo, vld1_u32(p_hi0.add(12)));
                acc_lo1 = vmlal_u32(acc_lo1, d3_lo, vld1_u32(p_lo1.add(12)));
                acc_hi1 = vmlal_u32(acc_hi1, d3_lo, vld1_u32(p_hi1.add(12)));

                let pair0 = vpaddq_u64(acc_lo0, acc_hi0);
                let pair1 = vpaddq_u64(acc_lo1, acc_hi1);
                Fq2::from_shifted_u64s(
                    vgetq_lane_u64::<0>(pair0),
                    vgetq_lane_u64::<1>(pair0),
                    vgetq_lane_u64::<0>(pair1),
                    vgetq_lane_u64::<1>(pair1),
                )
            }
        }

        #[allow(unsafe_code)]
        #[inline]
        pub(super) fn fill_slot(&self, digits: &[u32; LIMBS], out: &mut [Fq2]) {
            assert!(out.len() <= LIMBS);
            // SAFETY: `digits` has `LIMBS == 13` elements; `d0..d2` read
            // indices `0..12`, `digits[12]` is lane 0 of `d3_lo`, and every
            // `start < out.len() <= LIMBS` satisfies `start + LIMBS <= COLUMNS`.
            unsafe {
                let d_ptr = digits.as_ptr();
                let d0 = vld1q_u32(d_ptr);
                let d1 = vld1q_u32(d_ptr.add(4));
                let d2 = vld1q_u32(d_ptr.add(8));
                let d3_lo = vset_lane_u32::<0>(digits[12], vdup_n_u32(0));
                for (start, slot) in out.iter_mut().enumerate() {
                    *slot = self.dot_loaded(d0, d1, d2, d3_lo, start);
                }
            }
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
use neon::LimbMixes;

#[cfg(not(any(
    all(
        target_arch = "x86_64",
        target_feature = "avx2",
        feature = "experimental-field"
    ),
    all(target_arch = "aarch64", target_feature = "neon")
)))]
struct LimbMixes([[u128; 2]; COLUMNS]);

#[cfg(not(any(
    all(
        target_arch = "x86_64",
        target_feature = "avx2",
        feature = "experimental-field"
    ),
    all(target_arch = "aarch64", target_feature = "neon")
)))]
impl LimbMixes {
    fn new(mixes: &[Fq2; COLUMNS]) -> Self {
        Self(mixes.map(Fq2::coordinates))
    }

    fn fill_slot(&self, digits: &[u32; LIMBS], out: &mut [Fq2]) {
        for (start, weight) in out.iter_mut().enumerate() {
            *weight = limb_weight(digits, &self.0, start);
        }
    }
}

#[cfg(any(
    test,
    not(any(
        all(
            target_arch = "x86_64",
            target_feature = "avx2",
            feature = "experimental-field"
        ),
        all(target_arch = "aarch64", target_feature = "neon")
    ))
))]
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
fn slot_weights_match_scalar_limb_weights() {
    use crate::fp64_field::MODULUS;
    let mixes = core::array::from_fn(|i| {
        Fq2::from_coordinates([
            u128::from(MODULUS - 1 - i as u64),
            u128::from(MODULUS - 1 - (i as u64).wrapping_mul(0x0123_4567_89ab_cdef)),
        ])
    });
    let table = LimbMixes::new(&mixes);
    let coordinates = mixes.map(Fq2::coordinates);
    for digits in [
        [0; LIMBS],
        [LIMB_MASK as u32; LIMBS],
        core::array::from_fn(|i| 1 << i),
    ] {
        let expected: [Fq2; LIMBS] =
            core::array::from_fn(|i| limb_weight(&digits, &coordinates, i));
        for count in 0..=LIMBS {
            let mut got = [Fq2::ZERO; LIMBS];
            table.fill_slot(&digits, &mut got[..count]);
            assert_eq!(got[..count], expected[..count]);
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
fn fused_digit_extraction_preserves_column_sums() {
    let words = [(0, 3), (5, 3), (10, 5), (15, 1), (18, 1)]
        .map(|(bit, width)| Interval::new(WordShape { bit, width }).unwrap());
    let chunks = BitChunks::from_intervals(words.into(), 19, 5);
    let layout = Layout::new(vec![2, 1, 1, 1], chunks, 44).unwrap();
    let weights = [-Fp::from(17), Fp::SC_ZERO, Fp::from(83), Fp::from(19)];
    let witness = [5 | (1 << 5) | (31 << 10) | (1 << 15)];
    let (table, sums) = layout.digits_and_column_sums(&layout.slot_runs(), &weights, &witness);
    let expected_digits = weights.map(|weight| digits(&weight));
    let mut expected_sums = [0; COLUMNS];
    for (slot, limb, value) in [(0, 0, 5), (0, 1, 1), (2, 0, 1)] {
        for (i, &digit) in expected_digits[slot].iter().enumerate() {
            expected_sums[limb + i] += value * u64::from(digit);
        }
    }
    assert_eq!(table, expected_digits);
    assert_eq!(sums, expected_sums);
}

#[cfg(feature = "multicore")]
#[test]
fn parallel_weight_evaluation_matches_serial_projection() {
    let counts: Vec<u8> = (0..4099).map(|i| (1 + i % 3) as u8).collect();
    let mut bit = 0;
    let mut words = Vec::new();
    for &count in &counts {
        for limb in 0..count {
            let width = [1, LIMB_BITS as u8, LAST_LIMB_BITS as u8][usize::from(limb)];
            words.push(Interval::new(WordShape { bit, width }).unwrap());
            bit += usize::from(width);
        }
    }
    let log = bit.next_power_of_two().ilog2() as usize + 1;
    let layout = Layout::new(counts, BitChunks::from_intervals(words, bit, log), 44).unwrap();
    let weights: Vec<_> = (0..4099u64)
        .map(|i| {
            if i % 11 == 0 {
                Fp::SC_ZERO
            } else {
                -Fp::from(i)
            }
        })
        .collect();
    let mixes = core::array::from_fn(|i| Fq2::from_coordinates([7 + i as u128, 13]));
    let point: Vec<_> = (0..log)
        .map(|i| Fq2::from_coordinates([5, 19 + i as u128]))
        .collect();
    let evaluate = |threads| {
        maybe_rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap()
            .install(|| layout.evaluate_weights(&weights, &mixes, &point))
    };
    assert_eq!(evaluate(1), evaluate(2));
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
