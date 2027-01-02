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
    #[cfg(feature = "benchmark-aligned-fp64")]
    #[cfg_attr(any(feature = "device-key", feature = "device-prover"), serde(skip))]
    aligned_slots: Vec<bool>,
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
            #[cfg(feature = "benchmark-aligned-fp64")]
            aligned_slots: Vec::new(),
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
        let layout = Self::new(limb_counts, chunks, column_bits)?;
        #[cfg(feature = "benchmark-aligned-fp64")]
        let layout = if relation
            .binary
            .projection
            .as_ref()
            .is_some_and(|plan| plan.has_ordinary_slabs())
        {
            let aligned_slots = relation
                .slots
                .iter()
                .map(|slot| {
                    slot.width() == Fp::NUM_BITS as usize
                        && slot.bit().is_multiple_of(u64::BITS as usize)
                })
                .collect();
            Self {
                aligned_slots,
                ..layout
            }
        } else {
            layout
        };
        Ok((layout, opening))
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
        let digit_table: Vec<_> = pallas_weights.into_par_iter().map(digits).collect();
        let runs = self.slot_runs();
        let clear = self.column_sums(&runs, &digit_table, witness);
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
        let mut scratch = [Fq2::ZERO; LIMBS];
        let mut rows = vec![Fq2Products::default(); high.len()];
        // The aligned full-width slots reuse one dot product per row offset.
        #[cfg(feature = "benchmark-aligned-fp64")]
        let mut contracted = if self.aligned_slots.is_empty() {
            Vec::new()
        } else {
            vec![None; low_len / u64::BITS as usize]
        };
        let mut next = 0;
        for (slot, &count) in self.limb_counts.iter().enumerate() {
            let count = usize::from(count);
            let first = next;
            next += count;
            if weights[slot] == Fp::SC_ZERO {
                continue;
            }
            let digits = digits(&weights[slot]);
            #[cfg(feature = "benchmark-aligned-fp64")]
            if self.aligned_slots.get(slot) == Some(&true) {
                let bit = self.chunks.interval(first).bit;
                let start = bit & low_mask;
                if start + Fp::NUM_BITS as usize <= low_len {
                    let terms = contracted[start / u64::BITS as usize].get_or_insert_with(|| {
                        let intervals: [Fq2; LIMBS] = core::array::from_fn(|limb| {
                            let at = start + limb * LIMB_BITS;
                            if limb == LIMBS - 1 {
                                last_full[at]
                            } else {
                                full[at]
                            }
                        });
                        let terms: [Fq2; LIMBS] = core::array::from_fn(|digit| {
                            let mut sum = Fq2Products::default();
                            for (&mix, &interval) in
                                mixes[digit..digit + LIMBS].iter().zip(&intervals)
                            {
                                sum.add(mix, interval);
                            }
                            sum.sum()
                        });
                        #[cfg(all(
                            target_arch = "x86_64",
                            target_feature = "avx2",
                            feature = "experimental-field"
                        ))]
                        {
                            avx2::ContractedMixes::new(terms)
                        }
                        #[cfg(not(all(
                            target_arch = "x86_64",
                            target_feature = "avx2",
                            feature = "experimental-field"
                        )))]
                        terms
                    });
                    let row = &mut rows[bit >> low_log];
                    #[cfg(all(
                        target_arch = "x86_64",
                        target_feature = "avx2",
                        feature = "experimental-field"
                    ))]
                    row.add_unreduced(terms.dot(&digits));
                    #[cfg(not(all(
                        target_arch = "x86_64",
                        target_feature = "avx2",
                        feature = "experimental-field"
                    )))]
                    for (&term, digit) in terms.iter().zip(digits) {
                        row.add_scaled(term, u64::from(digit));
                    }
                    continue;
                }
            }
            let slot_weights = &mut scratch[..count];
            table.fill_slot(&digits, slot_weights);
            for (limb, &weight) in slot_weights.iter().enumerate() {
                let word = self.chunks.interval(first + limb);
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
        for (h, row) in high.into_iter().zip(rows) {
            total.add(h, row.sum());
        }
        total.sum()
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

    #[target_feature(enable = "avx2")]
    fn split(mix: Fq2) -> __m256i {
        let [x, y] = mix.coordinates();
        _mm256_setr_epi64x(
            x as u32 as i64,
            (x >> u32::BITS) as i64,
            y as u32 as i64,
            (y >> u32::BITS) as i64,
        )
    }

    #[cfg(feature = "benchmark-aligned-fp64")]
    #[derive(Clone, Copy)]
    pub(super) struct ContractedMixes([__m256i; LIMBS]);

    #[cfg(feature = "benchmark-aligned-fp64")]
    impl ContractedMixes {
        #[allow(unsafe_code)]
        pub(super) fn new(mixes: [Fq2; LIMBS]) -> Self {
            // SAFETY: This module is compiled only when AVX2 is enabled.
            Self(mixes.map(|mix| unsafe { split(mix) }))
        }

        #[inline]
        #[allow(unsafe_code)]
        pub(super) fn dot(&self, digits: &[u32; LIMBS]) -> [u128; 2] {
            // SAFETY: This module is compiled only when AVX2 is enabled.
            unsafe {
                let mut sums = [_mm256_setzero_si256(); 3];
                for (i, (digit, mix)) in digits.iter().zip(&self.0).enumerate() {
                    let digit = _mm256_set1_epi32(*digit as i32);
                    let sum = &mut sums[i % 3];
                    *sum = _mm256_add_epi64(*sum, _mm256_mul_epu32(digit, *mix));
                }
                let [a, b, c] = sums;
                let sum = _mm256_add_epi64(_mm256_add_epi64(a, b), c);
                let combine =
                    |lo: i64, hi: i64| u128::from(lo as u64) + (u128::from(hi as u64) << u32::BITS);
                [
                    combine(
                        _mm256_extract_epi64::<0>(sum),
                        _mm256_extract_epi64::<1>(sum),
                    ),
                    combine(
                        _mm256_extract_epi64::<2>(sum),
                        _mm256_extract_epi64::<3>(sum),
                    ),
                ]
            }
        }
    }

    #[cfg(all(test, feature = "benchmark-aligned-fp64"))]
    #[test]
    fn contracted_mix_dot_matches_integer_products() {
        let mixes = core::array::from_fn(|i| {
            let top = u128::from(u64::MAX);
            Fq2::from_coordinates([top - 109 * i as u128, top - 131 * i as u128])
        });
        let packed = ContractedMixes::new(mixes);
        for offset in 0..LIMBS {
            let digits = core::array::from_fn(|i| (LIMB_MASK as u32) >> ((i + offset) % 8));
            let mut expected = [0; 2];
            for (mix, digit) in mixes.into_iter().zip(digits) {
                for (coordinate, word) in expected.iter_mut().zip(mix.coordinates()) {
                    *coordinate += word * u128::from(digit);
                }
            }
            assert_eq!(packed.dot(&digits), expected);
        }
    }

    pub(super) struct LimbMixes([__m256i; COLUMNS]);

    impl LimbMixes {
        #[allow(unsafe_code)]
        pub(super) fn new(mixes: &[Fq2; COLUMNS]) -> Self {
            // SAFETY: This module is compiled only when AVX2 is enabled.
            Self(mixes.map(|mix| unsafe { split(mix) }))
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
            #[cfg(feature = "benchmark-aligned-fp64")]
            aligned_slots: Vec::new(),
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

#[cfg(all(test, feature = "benchmark-aligned-fp64"))]
#[test]
fn contracted_slots_match_direct_limb_weights() {
    let log = 16;
    let width = Fp::NUM_BITS as usize;
    let mixes =
        core::array::from_fn(|i| Fq2::from_coordinates([43 * i as u128 + 7, 37 * i as u128 + 13]));
    let point: Vec<_> = (0..log)
        .map(|i| Fq2::from_coordinates([11 * i as u128 + 17, 7 * i as u128 + 19]))
        .collect();
    // The first two slots reuse one offset. The third crosses into the
    // next row and the fourth has zero weight.
    let bits = [0, 256, 576, 1024];
    let intervals = bits
        .iter()
        .flat_map(|&bit| {
            (0..width).step_by(LIMB_BITS).map(move |offset| {
                Interval::new(WordShape {
                    bit: bit + offset,
                    width: (width - offset).min(LIMB_BITS) as u8,
                })
                .unwrap()
            })
        })
        .collect();
    let mut layout = Layout::new(
        vec![LIMBS as u8; bits.len()],
        BitChunks::from_intervals(intervals, bits[3] + width, log),
        48,
    )
    .unwrap();
    let weights = [Fp::from(47), -Fp::from(13), -Fp::from(7), Fp::SC_ZERO];
    let direct = layout.evaluate_weights(&weights, &mixes, &point);
    layout.aligned_slots = vec![true; bits.len()];
    assert_eq!(layout.evaluate_weights(&weights, &mixes, &point), direct);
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
