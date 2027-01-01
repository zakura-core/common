//! Packed witness bit sumcheck kernels for the fp64 proof.

use alloc::{vec, vec::Vec};
#[cfg(test)]
use ff::PrimeField;
#[cfg(test)]
use pasta_curves::pallas::Base as Fp;

use super::sumcheck::{Sumcheck, SumcheckField, eq_table, eval_round, prove_dot_with, prove_round};
use crate::{
    circuit::relation::{Packed, WordShape},
    fp64_field::{Fq2, Fq2Products},
    multicore::{TheBestReduce, prelude::*},
    pcs::MAX_WITNESS_LOG,
    transcript::Blake2sTranscript,
};

const CHUNK_LOG: usize = 18;
const CHUNK_BITS: usize = 1 << CHUNK_LOG;
// A worker's share of the words in a packed round. Its products are reduced
// together.
const SHARE: usize = 1 << 12;
// Fold at most 32 bits per group before building the dense tables.
const MAX_PACKED_ROUNDS: usize = 5;
// A single suffix-nibble pass computes the first five rounds at once, then
// materializes the dense tables at 1/32 of the witness length.
const PACKED_ROUNDS: usize = 5;

/// The witness grid fits in 25 address bits. The remaining bits hold a word width.
#[derive(Clone, Copy)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(super) struct Interval(u32);

impl Interval {
    const ADDRESS_MASK: u32 = (1 << MAX_WITNESS_LOG) - 1;

    pub(super) fn new(word: WordShape) -> Option<Self> {
        (word.bit <= Self::ADDRESS_MASK as usize && (1..=64).contains(&word.width)).then_some(Self(
            (word.bit as u32) | (u32::from(word.width) << MAX_WITNESS_LOG),
        ))
    }

    fn bit(self) -> usize {
        (self.0 & Self::ADDRESS_MASK) as usize
    }

    fn word(self) -> WordShape {
        WordShape {
            bit: self.bit(),
            width: (self.0 >> MAX_WITNESS_LOG) as u8,
        }
    }
}

/// The indices of `words` in the order of their first bits. Words with the
/// same first bit keep the order of their indices.
///
/// A first bit is an address of [`MAX_WITNESS_LOG`] bits, so the words are
/// placed by one half of it and then by the other, which is a few passes
/// over them where a comparison sort makes about twenty.
fn order_by_bit(words: &[Interval]) -> Vec<u32> {
    const DIGIT_BITS: usize = MAX_WITNESS_LOG.div_ceil(2);
    const DIGITS: usize = 1 << DIGIT_BITS;
    let mut order: Vec<u32> = (0..words.len() as u32).collect();
    let last = words.iter().map(|word| word.bit()).max().unwrap_or(0);
    let mut placed = vec![0; order.len()];
    for shift in [0, DIGIT_BITS] {
        // The low half orders the words when no first bit has a high half.
        if shift != 0 && last >> shift == 0 {
            break;
        }
        let digit = |index: u32| (words[index as usize].bit() >> shift) & (DIGITS - 1);
        // Where the words of each digit begin, after those of the digits
        // below it.
        let mut starts = vec![0u32; DIGITS + 1];
        for &index in &order {
            starts[digit(index) + 1] += 1;
        }
        for digit in 1..starts.len() {
            starts[digit] += starts[digit - 1];
        }
        for &index in &order {
            let start = &mut starts[digit(index)];
            placed[*start as usize] = index;
            *start += 1;
        }
        core::mem::swap(&mut order, &mut placed);
    }
    order
}

/// Run the early rounds over packed words, then materialize the smaller
/// folded tables in independent chunks.
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(super) struct BitChunks {
    words: Vec<Interval>,
    order: Vec<u32>,
    offsets: Vec<core::ops::Range<usize>>,
    log: usize,
}

impl BitChunks {
    pub(super) fn from_intervals(mut words: Vec<Interval>, bits: usize, log: usize) -> Self {
        let live = bits.max(1 + (1 << (log - 1)));
        words.shrink_to_fit();
        let order = order_by_bit(&words);
        let offsets = (0..live.div_ceil(CHUNK_BITS))
            .map(|chunk| {
                let start = chunk * CHUNK_BITS;
                let end = start + CHUNK_BITS;
                let preceding = start.saturating_sub(63);
                let first = order.partition_point(|&i| words[i as usize].bit() < preceding);
                let last = order.partition_point(|&i| words[i as usize].bit() < end);
                first..last
            })
            .collect();
        Self {
            words,
            order,
            offsets,
            log,
        }
    }

    /// The interval at `index` of [`Self::intervals`].
    pub(super) fn interval(&self, index: usize) -> WordShape {
        self.words[index].word()
    }

    pub(super) fn intervals(&self) -> impl ExactSizeIterator<Item = WordShape> + '_ {
        self.words.iter().copied().map(Interval::word)
    }

    // The verifier reads the intervals in slot order. Only the prover visits
    // them by chunk.
    #[cfg(feature = "std")]
    pub(super) fn discard_chunk_index(&mut self) {
        self.order = Vec::new();
        self.offsets = Vec::new();
    }

    fn first_round<S: PackedField>(&self, coefficients: &[S], witness: &Packed) -> [S; 2] {
        const EVEN: u64 = 0x5555_5555_5555_5555;
        let swapped = Packed {
            words: (&witness.words)
                .into_par_iter()
                .map(|&word| (word & EVEN) << 1 | (word & !EVEN) >> 1)
                .collect(),
        };
        // For the quadratic term, each weight at i is multiplied by
        // b_i - b_(i xor 1). Word reads batch these sums on the packed bits.
        // The sums are the constant term, and what the quadratic term adds
        // and what it takes away.
        let share = |(words, weights): (&[Interval], &[S])| {
            let mut sums = [S::Products::default(); 3];
            for (&interval, &weight) in words.iter().zip(weights) {
                if S::SKIP_ZERO && weight == S::SC_ZERO {
                    continue;
                }
                let word = interval.word();
                let (value, adjacent) = if word.width == 1 {
                    (
                        u64::from(witness.bit(word.bit)),
                        u64::from(witness.bit(word.bit ^ 1)),
                    )
                } else {
                    (witness.read(word), swapped.read(word))
                };
                let even = if word.bit.is_multiple_of(2) {
                    EVEN
                } else {
                    !EVEN
                };
                S::add_scaled(&mut sums[0], weight, value & even);
                if value >= adjacent {
                    S::add_scaled(&mut sums[1], weight, value - adjacent);
                } else {
                    S::add_scaled(&mut sums[2], weight, adjacent - value);
                }
            }
            let [constant, added, taken] = sums.map(S::products_sum);
            [constant, added - taken]
        };
        #[cfg(feature = "multicore")]
        if self.words.len() >= 2 * SHARE && crate::multicore::current_num_threads() > 1 {
            return self
                .words
                .par_chunks(SHARE)
                .zip(coefficients.par_chunks(SHARE))
                .map(share)
                .the_best_reduce(|| [S::SC_ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
        }
        share((&self.words, coefficients))
    }

    /// Build the `B x B` cross-matrix `M[p][q] = sum_k W_{k*B + p} * b_{k*B + q}`
    /// in a single pass over the weighted intervals, using geometric suffix
    /// decomposition into 4-bit witness-nibble buckets.
    fn block_matrix<S: PackedField, const B: usize, const NIBBLES: usize>(
        &self,
        coefficients: &[S],
        witness: &Packed,
    ) -> Vec<Vec<S>> {
        const { assert!(B <= 32 && B.is_power_of_two() && NIBBLES * 4 == B) };
        let block_mask: u64 = (1u64 << B) - 1;
        let init = || vec![[[S::Acc::default(); 16]; NIBBLES]; B];
        let accumulate = |mut suffix: Vec<[[S::Acc; 16]; NIBBLES]>,
                          (words, coeffs): (&[Interval], &[S])| {
            for (&interval, &coefficient) in words.iter().zip(coeffs) {
                if S::SKIP_ZERO && coefficient == S::SC_ZERO {
                    continue;
                }
                let word = interval.word();
                let mut bit = word.bit;
                let mut rem = usize::from(word.width);
                let mut weight = coefficient;
                while rem != 0 {
                    let block = bit / B;
                    let lo = bit % B;
                    let take = rem.min(B - lo);
                    let hi = lo + take;
                    let word_idx = (block * B) / 64;
                    let word_shift = (block * B) & 63;
                    let bits = ((witness.words[word_idx] >> word_shift) & block_mask) as u32;
                    if bits != 0 {
                        let row_lo = &mut suffix[lo];
                        for (nib, bucket) in row_lo.iter_mut().enumerate() {
                            let m = ((bits >> (4 * nib)) & 15) as usize;
                            S::add_acc(&mut bucket[m], weight);
                        }
                        if hi < B {
                            let neg = S::SC_ZERO - weight.shift_pow2(take as u32);
                            let row_hi = &mut suffix[hi];
                            for (nib, bucket) in row_hi.iter_mut().enumerate() {
                                let m = ((bits >> (4 * nib)) & 15) as usize;
                                S::add_acc(&mut bucket[m], neg);
                            }
                        }
                    }
                    bit += take;
                    rem -= take;
                    if rem != 0 {
                        weight = weight.shift_pow2(take as u32);
                    }
                }
            }
            suffix
        };
        #[cfg(feature = "multicore")]
        let suffix = if self.words.len() >= 2 * SHARE && crate::multicore::current_num_threads() > 1
        {
            self.words
                .par_chunks(SHARE)
                .zip(coefficients.par_chunks(SHARE))
                .fold(init, accumulate)
                .reduce(init, |mut a, b| {
                    for (ra, rb) in a.iter_mut().zip(&b) {
                        for (na, nb) in ra.iter_mut().zip(rb) {
                            for (xa, &xb) in na.iter_mut().zip(nb) {
                                S::merge_acc(xa, xb);
                            }
                        }
                    }
                    a
                })
        } else {
            accumulate(init(), (&self.words, coefficients))
        };
        #[cfg(not(feature = "multicore"))]
        let suffix = accumulate(init(), (&self.words, coefficients));
        // Collapse nibble buckets into per-bit sums S[lo][q], then apply
        // M[p][q] = 2 * M[p - 1][q] + S[p][q].
        let mut matrix = vec![vec![S::SC_ZERO; B]; B];
        for p in 0..B {
            let mut row = vec![S::SC_ZERO; B];
            for (nib, bucket) in suffix[p].iter().enumerate() {
                let mut bit_acc = [S::Acc::default(); 4];
                for (mask, &val) in bucket.iter().enumerate().skip(1) {
                    for (bit, acc) in bit_acc.iter_mut().enumerate() {
                        if (mask >> bit) & 1 != 0 {
                            S::merge_acc(acc, val);
                        }
                    }
                }
                for (bit, acc) in bit_acc.into_iter().enumerate() {
                    row[4 * nib + bit] = S::finish_acc(acc);
                }
            }
            if p > 0 {
                let prev = &matrix[p - 1];
                for (cur, &prev) in row.iter_mut().zip(prev) {
                    *cur = *cur + prev + prev;
                }
            }
            matrix[p] = row;
        }
        matrix
    }

    fn matrix_for_rounds<S: PackedField>(
        &self,
        rounds: usize,
        coefficients: &[S],
        witness: &Packed,
    ) -> Vec<Vec<S>> {
        match rounds {
            2 => self.block_matrix::<S, 4, 1>(coefficients, witness),
            3 => self.block_matrix::<S, 8, 2>(coefficients, witness),
            4 => self.block_matrix::<S, 16, 4>(coefficients, witness),
            5 => self.block_matrix::<S, 32, 8>(coefficients, witness),
            _ => unreachable!("unsupported block matrix round count {rounds}"),
        }
    }

    #[cfg(test)]
    fn packed_round<S: PackedField>(
        &self,
        coefficients: &[S],
        witness: &Packed,
        fold: &ChunkFold<S>,
    ) -> [S; 2] {
        let width = fold.width;
        let pair_width = 2 * width;
        let tables = fold.aligned_round_tables();
        let boundaries = BoundaryResponses::new(fold);
        let pair_round =
            |word: WordShape, start: usize| pair_round(&boundaries, fold, witness, word, start);

        // Add each word's weight contribution independently. The round
        // coefficients are linear in these weights, including overlapping views.
        let share = |(words, coefficients): (&[Interval], &[S])| {
            let mut sums = [S::Products::default(); 2];
            for (&interval, &coefficient) in words.iter().zip(coefficients) {
                if S::SKIP_ZERO && coefficient == S::SC_ZERO {
                    continue;
                }
                let word = interval.word();
                if word.width == 1 {
                    if boundaries.is_some() {
                        let ([a, b], _) = pair_round(word, word.bit & !(pair_width - 1));
                        S::add_product(&mut sums[0], coefficient, a);
                        S::add_product(&mut sums[1], coefficient, b);
                        continue;
                    }
                    let bits = witness.read(WordShape {
                        bit: word.bit & !(pair_width - 1),
                        width: pair_width as u8,
                    });
                    let left = fold.value(bits & ((1 << width) - 1));
                    let right = fold.value(bits >> width);
                    let weight = coefficient * fold.interval[word.bit & (width - 1)][1];
                    if word.bit & width == 0 {
                        S::add_product(&mut sums[0], weight, left);
                        S::add_product(&mut sums[1], weight, left - right);
                    } else {
                        S::add_product(&mut sums[1], weight, right - left);
                    }
                    continue;
                }
                let end = word.bit + usize::from(word.width);
                let first = word.bit / pair_width;
                let last = (end - 1) / pair_width;
                let aligned_start = word.bit.next_multiple_of(pair_width);
                let aligned_end = end - end % pair_width;
                let mut constant = S::Shifted::default();
                let mut quadratic = S::Shifted::default();
                if aligned_start < aligned_end {
                    let width = aligned_end - aligned_start;
                    let bits = witness.read(WordShape {
                        bit: aligned_start,
                        width: width as u8,
                    });
                    for (table, byte) in tables[..width.div_ceil(8)].iter().zip(bits.to_le_bytes())
                    {
                        let [a, b] = table[usize::from(byte)];
                        S::add_shifted(&mut constant, a, 0);
                        S::add_shifted(&mut quadratic, b, 0);
                    }
                    if aligned_start != word.bit {
                        let shift = (aligned_start - word.bit) as u32;
                        constant = S::shift_sum(constant, shift);
                        quadratic = S::shift_sum(quadratic, shift);
                    }
                }
                // Boundary pairs use only the bits in the word for the weights
                // and the whole pair for the witness evaluations.
                if word.bit != aligned_start {
                    let ([a, b], shift) = pair_round(word, first * pair_width);
                    S::add_shifted(&mut constant, a, shift);
                    S::add_shifted(&mut quadratic, b, shift);
                }
                if end != aligned_end && (first != last || word.bit == aligned_start) {
                    let ([a, b], shift) = pair_round(word, last * pair_width);
                    S::add_shifted(&mut constant, a, shift);
                    S::add_shifted(&mut quadratic, b, shift);
                }
                S::add_product(&mut sums[0], coefficient, S::shifted_sum(constant));
                S::add_product(&mut sums[1], coefficient, S::shifted_sum(quadratic));
            }
            sums.map(S::products_sum)
        };
        #[cfg(feature = "multicore")]
        let shares = self
            .words
            .par_chunks(SHARE)
            .zip(coefficients.par_chunks(SHARE));
        #[cfg(not(feature = "multicore"))]
        let shares = self.words.chunks(SHARE).zip(coefficients.chunks(SHARE));
        shares
            .map(share)
            .the_best_reduce(|| [S::SC_ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
    }

    fn fold_into<S: PackedField>(
        &self,
        chunk: usize,
        coefficients: &[S],
        witness: &Packed,
        fold: &ChunkFold<S>,
        weights: &mut [S],
        values: &mut [S],
    ) {
        let start = chunk * CHUNK_BITS;
        let end = start + CHUNK_BITS;
        let width = fold.width;
        for &index in &self.order[self.offsets[chunk].clone()] {
            let index = index as usize;
            let word = self.words[index].word();
            let lo = word.bit.max(start);
            let hi = (word.bit + usize::from(word.width)).min(end);
            if lo < hi {
                let first = (lo - start) / width;
                let last = (hi - 1 - start) / width;
                let coefficient = coefficients[index];
                if S::SKIP_ZERO && coefficient == S::SC_ZERO {
                    continue;
                }
                for (i, weight) in weights[first..=last].iter_mut().enumerate() {
                    *weight = *weight
                        + coefficient * fold.group_weight(word, start + (first + i) * width);
                }
            }
        }
        let mask = u64::MAX >> (64 - width);
        let words = &witness.words[start / 64..end / 64];
        for (output, &word) in values.chunks_exact_mut(64 / width).zip(words) {
            for (i, value) in output.iter_mut().enumerate() {
                *value = fold.value((word >> (i * width)) & mask);
            }
        }
    }

    pub(super) fn prove<S: PackedField>(
        &self,
        coefficients: &[S],
        witness: &Packed,
        mut claim: S,
        transcript: &mut Blake2sTranscript,
        masks: &[[S; 2]],
    ) -> Result<Sumcheck<S>, &'static str> {
        assert!(masks.is_empty() || masks.len() == self.log);
        let message = |round: usize, [constant, quadratic]: [S; 2]| {
            let [a, b] = masks.get(round).copied().unwrap_or([S::SC_ZERO; 2]);
            [constant + a, quadratic + b]
        };
        let low_rounds = if crate::lowmem::active() {
            MAX_PACKED_ROUNDS.min(self.log)
        } else {
            self.log
                .saturating_sub(S::DENSE_LOG)
                .clamp(1, PACKED_ROUNDS)
                .min(self.log)
        };
        let mut rounds = Vec::with_capacity(self.log);
        let mut point = Vec::with_capacity(self.log);
        if low_rounds == 1 {
            let first = self.first_round(coefficients, witness);
            let (round, at) = prove_round(message(0, first), transcript);
            claim = eval_round(claim, first, at);
            rounds.push(round);
            point.push(at);
        } else {
            let matrix = self.matrix_for_rounds(low_rounds, coefficients, witness);
            for i in 0..low_rounds {
                let coeffs = matrix_round(&matrix, &point);
                let (round, at) = prove_round(message(i, coeffs), transcript);
                claim = eval_round(claim, coeffs, at);
                rounds.push(round);
                point.push(at);
            }
        }
        let fold = ChunkFold::new(&point);
        let len = CHUNK_BITS / fold.width;
        let mut left = vec![S::SC_ZERO; len * self.offsets.len()];
        let mut right = vec![S::SC_ZERO; left.len()];
        #[cfg(feature = "multicore")]
        let chunks = left.par_chunks_mut(len).zip(right.par_chunks_mut(len));
        #[cfg(not(feature = "multicore"))]
        let chunks = left.chunks_mut(len).zip(right.chunks_mut(len));
        chunks.enumerate().for_each(|(chunk, (a, b))| {
            self.fold_into(chunk, coefficients, witness, &fold, a, b);
        });
        let (tail, coordinates, values) =
            prove_dot_with(left, right, claim, transcript, |round, coefficients| {
                message(low_rounds + round, coefficients)
            })?;
        rounds.extend(tail);
        point.extend(coordinates);
        Ok((rounds, point, values))
    }
}

/// Evaluate one sumcheck round at `point` from the pre-accumulated block
/// cross-matrix `M[p][q] = sum_k W_{k*B + p} * b_{k*B + q}`.
fn matrix_round<S: SumcheckField>(matrix: &[Vec<S>], point: &[S]) -> [S; 2] {
    let b = matrix.len();
    let eq = eq_table(point);
    let s = eq.len();
    let stride = 2 * s;
    let mut c0 = S::SC_ZERO;
    let mut c2 = S::SC_ZERO;
    for (u, &eu) in eq.iter().enumerate() {
        for (v, &ev) in eq.iter().enumerate() {
            let w = eu * ev;
            let mut s00 = S::SC_ZERO;
            let mut s01 = S::SC_ZERO;
            let mut s10 = S::SC_ZERO;
            let mut s11 = S::SC_ZERO;
            for base in (0..b).step_by(stride) {
                let r0 = &matrix[base + u];
                let r1 = &matrix[base + s + u];
                s00 = s00 + r0[base + v];
                s01 = s01 + r0[base + s + v];
                s10 = s10 + r1[base + v];
                s11 = s11 + r1[base + s + v];
            }
            c0 = c0 + w * s00;
            c2 = c2 + w * (s00 - s01 - s10 + s11);
        }
    }
    [c0, c2]
}

/// The coefficients of a pair of groups, and the power of two they are still
/// to be multiplied by.
#[cfg(test)]
#[inline(always)]
fn pair_round<S: PackedField>(
    boundaries: &Option<BoundaryResponses<S>>,
    fold: &ChunkFold<S>,
    witness: &Packed,
    word: WordShape,
    start: usize,
) -> ([S; 2], u32) {
    match boundaries {
        Some(responses) => (
            responses.round(word, start, witness),
            start.saturating_sub(word.bit) as u32,
        ),
        None => (fold.pair_round(word, start, witness), 0),
    }
}

/// With the low coordinates fixed, a packed group is evaluated
/// directly from its bits and each word interval from its geometric weights.
struct ChunkFold<S> {
    width: usize,
    interval: Vec<Vec<S>>,
    shifted_prefix: Vec<[S; 64]>,
    patterns: Vec<Vec<S>>,
}

impl<S: PackedField> ChunkFold<S> {
    fn new(point: &[S]) -> Self {
        assert!((1..=MAX_PACKED_ROUNDS).contains(&point.len()));
        let eq = eq_table(point);
        let width = eq.len();
        let mut interval = vec![vec![S::SC_ZERO; width + 1]; width];
        for start in 0..width {
            for (i, &weight) in eq[start..].iter().enumerate() {
                interval[start][i + 1] = interval[start][i] + scale(weight, 1 << i);
            }
        }
        let mut shifted_prefix = vec![[S::SC_ZERO; 64]; width + 1];
        for (weights, &prefix) in shifted_prefix.iter_mut().zip(&interval[0]) {
            let mut value = prefix;
            for weight in weights {
                *weight = value;
                value = value + value;
            }
        }
        let patterns = eq
            .chunks(8)
            .map(|byte| {
                let mut patterns = vec![S::SC_ZERO; 1 << byte.len()];
                for (i, &weight) in byte.iter().enumerate() {
                    for mask in 0..1 << i {
                        patterns[mask | (1 << i)] = patterns[mask] + weight;
                    }
                }
                patterns
            })
            .collect();
        Self {
            width,
            interval,
            shifted_prefix,
            patterns,
        }
    }

    /// Within an aligned pair the folded weights are `a` and `2^width * a`.
    /// Both round coefficients are then linear in the witness bits. Tabulate
    /// their contributions for each byte of a word of aligned pairs.
    #[cfg(test)]
    fn aligned_round_tables(&self) -> Vec<[[S; 2]; 256]> {
        let width = self.width;
        let pair_width = 2 * width;
        let step = S::from_word((1u64 << width) - 1);
        let mut tables = vec![[[S::SC_ZERO; 2]; 256]; 8];
        for (byte, table) in tables.iter_mut().enumerate() {
            for bit in 0..8 {
                let index = byte * 8 + bit;
                let offset = index % pair_width;
                let start = index - offset;
                let geometric = self.shifted_prefix[width][start];
                let value = geometric * self.value(1u64 << (index % width));
                let delta = value * step;
                let [constant, quadratic] = if offset < width {
                    [value, S::SC_ZERO - delta]
                } else {
                    [S::SC_ZERO, delta]
                };
                for pattern in 0..1 << bit {
                    let [a, b] = table[pattern];
                    table[pattern | (1 << bit)] = [a + constant, b + quadratic];
                }
            }
        }
        tables
    }

    #[cfg(test)]
    fn pair_round(&self, word: WordShape, start: usize, witness: &Packed) -> [S; 2] {
        let width = self.width;
        let bits = witness.read(WordShape {
            bit: start,
            width: (2 * width) as u8,
        });
        let a = self.group_weight(word, start);
        let b = self.group_weight(word, start + width);
        let left = self.value(bits & ((1 << width) - 1));
        let right = self.value(bits >> width);
        [a * left, (b - a) * (right - left)]
    }

    #[inline]
    fn value(&self, bits: u64) -> S {
        let bytes = bits.to_le_bytes();
        let mut value = self.patterns[0][usize::from(bytes[0])];
        for (byte, table) in bytes[1..].iter().zip(&self.patterns[1..]) {
            value = value + table[usize::from(*byte)];
        }
        value
    }

    #[inline]
    fn group_weight(&self, word: WordShape, start: usize) -> S {
        let lo = start.max(word.bit);
        let hi = (start + self.width).min(word.bit + usize::from(word.width));
        if lo >= hi {
            S::SC_ZERO
        } else if start <= word.bit {
            self.interval[lo - start][hi - lo]
        } else {
            self.shifted_prefix[hi - lo][lo - word.bit]
        }
    }
}

/// Responses for a partial pair of folded groups. For a fixed overlap,
/// a pattern contributes linearly to the constant and quadratic coefficients.
#[cfg(test)]
struct BoundaryResponses<S> {
    width: usize,
    entries: Vec<[S; 2]>,
}

#[cfg(test)]
impl<S: PackedField> BoundaryResponses<S> {
    fn new(fold: &ChunkFold<S>) -> Option<Self> {
        let width = fold.width;
        if width > u8::BITS as usize {
            return None;
        }
        let patterns = 1 << width;
        let pair = 2 * width;
        let mut entries = vec![[S::SC_ZERO; 2]; pair * (pair + 1) / 2 * patterns];
        for hi in 1..=pair {
            for lo in 0..hi {
                let word = WordShape {
                    bit: lo,
                    width: (hi - lo) as u8,
                };
                let left = fold.group_weight(word, 0);
                let delta = fold.group_weight(word, width) - left;
                let offset = (hi * (hi - 1) / 2 + lo) * patterns;
                let table = &mut entries[offset..][..patterns];
                for bit in 0..width {
                    let weight = fold.value(1u64 << bit);
                    let a = left * weight;
                    let b = delta * weight;
                    for pattern in 0..1 << bit {
                        let [c, d] = table[pattern];
                        table[pattern | (1 << bit)] = [c + a, d + b];
                    }
                }
            }
        }
        Some(Self { width, entries })
    }

    /// The round coefficients of the pair at `start`, short of the power of
    /// two that a word starting before the pair multiplies them by.
    #[inline(always)]
    fn round(&self, word: WordShape, start: usize, witness: &Packed) -> [S; 2] {
        let pair = 2 * self.width;
        let lo = word.bit.saturating_sub(start);
        let hi = (word.bit + usize::from(word.width) - start).min(pair);
        let bits = witness.read(WordShape {
            bit: start,
            width: pair as u8,
        }) as usize;
        let patterns = 1 << self.width;
        let offset = (hi * (hi - 1) / 2 + lo) * patterns;
        let [constant, left] = self.entries[offset + (bits & (patterns - 1))];
        let [_, right] = self.entries[offset + (bits >> self.width)];
        [constant, right - left]
    }
}

pub(super) trait PackedField: SumcheckField {
    const DENSE_LOG: usize;
    const SKIP_ZERO: bool;
    /// A short sum of elements times powers of two, reduced once.
    #[cfg(test)]
    type Shifted: Copy + Default;
    /// A sum of products, reduced once.
    type Products: Copy + Default + Send;
    /// Unreduced element accumulator for block-matrix buckets.
    type Acc: Copy + Default + Send;
    #[cfg(test)]
    fn from_word(value: u64) -> Self;
    fn scale_integer(self, factor: i128) -> Self;
    /// Multiply by `2^shift` for `shift < 64`.
    fn shift_pow2(self, shift: u32) -> Self;
    fn add_acc(acc: &mut Self::Acc, value: Self);
    fn merge_acc(a: &mut Self::Acc, b: Self::Acc);
    fn finish_acc(acc: Self::Acc) -> Self;
    /// Add `value * 2^shift`, for a shift below 64.
    #[cfg(test)]
    fn add_shifted(sum: &mut Self::Shifted, value: Self, shift: u32);
    /// Multiply a sum by `2^shift`, for a shift below 64.
    #[cfg(test)]
    fn shift_sum(sum: Self::Shifted, shift: u32) -> Self::Shifted;
    #[cfg(test)]
    fn shifted_sum(sum: Self::Shifted) -> Self;
    #[cfg(test)]
    fn add_product(sum: &mut Self::Products, a: Self, b: Self);
    /// Add `a` times the integer `by`.
    fn add_scaled(sum: &mut Self::Products, a: Self, by: u64);
    fn products_sum(sum: Self::Products) -> Self;
}

#[cfg(test)]
impl PackedField for Fp {
    const DENSE_LOG: usize = 17;
    const SKIP_ZERO: bool = false;

    fn from_word(value: u64) -> Self {
        Self::from(value)
    }

    fn scale_integer(self, factor: i128) -> Self {
        let magnitude = Self::from_u128(factor.unsigned_abs());
        self * if factor < 0 { -magnitude } else { magnitude }
    }

    type Shifted = Self;
    type Products = Self;
    type Acc = Self;

    fn shift_pow2(self, shift: u32) -> Self {
        self * Self::from_u128(1u128 << shift)
    }

    fn add_acc(acc: &mut Self, value: Self) {
        *acc += value;
    }

    fn merge_acc(a: &mut Self, b: Self) {
        *a += b;
    }

    fn finish_acc(acc: Self) -> Self {
        acc
    }

    fn add_shifted(sum: &mut Self, value: Self, shift: u32) {
        *sum += value * Self::from_u128(1 << shift);
    }

    fn shift_sum(sum: Self, shift: u32) -> Self {
        sum * Self::from_u128(1 << shift)
    }

    fn shifted_sum(sum: Self) -> Self {
        sum
    }

    fn add_product(sum: &mut Self, a: Self, b: Self) {
        *sum += a * b;
    }

    fn add_scaled(sum: &mut Self, a: Self, by: u64) {
        *sum += a * Self::from(by);
    }

    fn products_sum(sum: Self) -> Self {
        sum
    }
}

impl PackedField for Fq2 {
    // Use the dense fold sooner for the cheaper two-coordinate field.
    const DENSE_LOG: usize = 18;
    const SKIP_ZERO: bool = true;

    #[cfg(test)]
    fn from_word(value: u64) -> Self {
        Self::from_coordinates([u128::from(value), 0])
    }

    fn scale_integer(self, factor: i128) -> Self {
        let value = self.scale(factor.unsigned_abs());
        if factor < 0 {
            Self::ZERO - value
        } else {
            value
        }
    }

    #[cfg(test)]
    type Shifted = [u128; 2];
    type Products = Fq2Products;
    type Acc = [u128; 2];

    #[inline(always)]
    fn shift_pow2(self, shift: u32) -> Self {
        Self::shift_pow2(self, shift)
    }

    #[inline(always)]
    fn add_acc(acc: &mut [u128; 2], value: Self) {
        value.add_to_acc(acc);
    }

    #[inline(always)]
    fn merge_acc(a: &mut [u128; 2], b: [u128; 2]) {
        a[0] += b[0];
        a[1] += b[1];
    }

    #[inline(always)]
    fn finish_acc(acc: [u128; 2]) -> Self {
        Self::from_coordinates(acc)
    }

    #[cfg(test)]
    #[inline]
    fn add_shifted(sum: &mut [u128; 2], value: Self, shift: u32) {
        Self::add_shifted(sum, value, shift);
    }

    #[cfg(test)]
    #[inline]
    fn shift_sum(sum: [u128; 2], shift: u32) -> [u128; 2] {
        let mut shifted = [0; 2];
        Self::add_shifted(&mut shifted, Self::from_coordinates(sum), shift);
        shifted
    }

    #[cfg(test)]
    #[inline]
    fn shifted_sum(sum: [u128; 2]) -> Self {
        Self::from_coordinates(sum)
    }

    #[cfg(test)]
    #[inline]
    fn add_product(sum: &mut Fq2Products, a: Self, b: Self) {
        sum.add(a, b);
    }

    #[inline]
    fn add_scaled(sum: &mut Fq2Products, a: Self, by: u64) {
        sum.add_scaled(a, by);
    }

    #[inline]
    fn products_sum(sum: Fq2Products) -> Self {
        sum.sum()
    }
}

fn scale<S: PackedField>(value: S, factor: i128) -> S {
    value.scale_integer(factor)
}

#[cfg(test)]
mod tests {
    use super::super::sumcheck::{dot_round, fold};
    use super::*;

    #[cfg(feature = "std")]
    #[test]
    fn discarding_the_chunk_index_keeps_slot_order() {
        let slots = [(CHUNK_BITS, 1), (CHUNK_BITS - 1, 2), (0, 1)];
        let words = slots.map(|(bit, width)| Interval::new(WordShape { bit, width }).unwrap());
        let mut chunks = BitChunks::from_intervals(words.into(), CHUNK_BITS + 1, CHUNK_LOG + 1);
        assert_eq!(chunks.order.len(), slots.len());
        assert_eq!(chunks.offsets.len(), 2);

        chunks.discard_chunk_index();

        assert_eq!(chunks.order.capacity(), 0);
        assert_eq!(chunks.offsets.capacity(), 0);
        assert!(
            chunks
                .intervals()
                .map(|word| (word.bit, word.width))
                .eq(slots)
        );
    }

    /// The order is the one a stable sort by first bit gives, whether or
    /// not a first bit has a high half.
    #[test]
    fn words_are_ordered_by_first_bit_and_then_by_index() {
        let word = |bit: usize| Interval::new(WordShape { bit, width: 1 }).unwrap();
        let top = Interval::ADDRESS_MASK as usize;
        for limit in [1, 100, 1 << 13, (1 << 13) + 1, top + 1] {
            // Many more words than distinct first bits for a small limit.
            let words: Vec<_> = (0..5000usize)
                .map(|i| word(i.wrapping_mul(0x9e37_79b9).rotate_left(7) % limit))
                .chain([word(limit - 1), word(0), word(limit - 1)])
                .collect();
            let mut expected: Vec<u32> = (0..words.len() as u32).collect();
            expected.sort_by_key(|&i| words[i as usize].bit());
            assert_eq!(order_by_bit(&words), expected, "first bits below {limit}");
        }
        assert!(order_by_bit(&[]).is_empty());
    }

    #[test]
    fn packed_rounds_match_dense_rounds() {
        let seeds = [3u64, 17, 41, 71, 101];
        check_packed_rounds(seeds.map(Fp::from));
        check_packed_rounds(
            seeds.map(|seed| Fq2::from_coordinates([u128::from(seed), u128::from(seed + 11)])),
        );
    }

    fn check_packed_rounds<S: PackedField + core::fmt::Debug>(point: [S; MAX_PACKED_ROUNDS]) {
        let witness = Packed {
            words: vec![0xf051_8752_9c65_70fb, 0x82bb_e67a_a4dc_125e],
        };
        let mut words = Vec::new();
        let mut coefficients = Vec::new();
        let mut weights = vec![S::SC_ZERO; 128];

        // Check every start alignment and limb width, including overlapping
        // views and words that cross a packed u64 boundary.
        for bit in 0..64 {
            for width in 1..=64 {
                let coefficient = S::from_word((bit * 13 + width * 19) as u64);
                words.push(
                    Interval::new(WordShape {
                        bit,
                        width: width as u8,
                    })
                    .unwrap(),
                );
                coefficients.push(coefficient);
                let mut weight = coefficient;
                for entry in &mut weights[bit..bit + width] {
                    *entry = *entry + weight;
                    weight = weight + weight;
                }
            }
        }
        let chunks = BitChunks {
            words,
            order: Vec::new(),
            offsets: Vec::new(),
            log: 7,
        };
        let values: Vec<_> = (0..128)
            .map(|bit| S::from_word(u64::from(witness.bit(bit))))
            .collect();
        let expected_rounds: Vec<[S; 2]> = {
            let mut expected = vec![dot_round(&weights, &values)];
            let (mut w, mut v) = (weights.clone(), values.clone());
            for (i, &at) in point.iter().enumerate() {
                w = fold(w, at);
                v = fold(v, at);
                let fold = ChunkFold::new(&point[..=i]);
                let got = chunks.packed_round(&coefficients, &witness, &fold);
                let dense = dot_round(&w, &v);
                assert_eq!(got, dense);
                expected.push(dense);
            }
            expected
        };
        assert_eq!(
            chunks.first_round(&coefficients, &witness),
            expected_rounds[0],
        );
        for low_rounds in 2..=MAX_PACKED_ROUNDS {
            let matrix = chunks.matrix_for_rounds(low_rounds, &coefficients, &witness);
            for j in 0..low_rounds {
                assert_eq!(
                    matrix_round(&matrix, &point[..j]),
                    expected_rounds[j],
                    "low_rounds={low_rounds} round={j}"
                );
            }
        }
    }
}
