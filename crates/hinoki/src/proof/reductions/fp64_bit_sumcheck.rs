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
        let table = LimbMixes::new(mixes);
        let mut scratch = [Fq2::ZERO; LIMBS];
        let mut rows = vec![Fq2::ZERO; high.len()];
        let mut words = self.chunks.intervals();
        for (slot, &count) in self.limb_counts.iter().enumerate() {
            let digits = digits(&weights[slot]);
            let slot_weights = &mut scratch[..usize::from(count)];
            table.fill_slot(&digits, slot_weights);
            for &weight in slot_weights.iter() {
                let word = words.next().expect("one interval per limb");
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

#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    feature = "experimental-field"
)))]
struct LimbMixes([[u128; 2]; COLUMNS]);

#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    feature = "experimental-field"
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
    not(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        feature = "experimental-field"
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

fn digits(value: &Fp) -> [u32; LIMBS] {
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
