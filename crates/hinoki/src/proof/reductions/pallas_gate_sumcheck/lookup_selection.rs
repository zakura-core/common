//! A cubic sumcheck group for a fixed table shared by many 3+3+4 selections.
//!
//! The Boolean axes are the low and middle subset masks, then the query. The first two factors are Boolean-index indicators.
//! They stay supported on one index per query as their coordinates fold.

#[cfg(test)]
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Range;
use ff::Field;
use pasta_curves::{deferred::DeferredField, pallas::Base as Fp};

use super::{Batch, add_coefficients, product_weights};
use crate::circuit::relation::{
    HIGH_BITS, HIGH_SUBSETS, SELECTION_LOG, SIDE_BITS, SIDE_SUBSETS, SplitSelection,
    monomial_coefficients,
};

type Sum = <Fp as DeferredField>::Accumulator;
const ROW_WIDTH: usize = 1 << SELECTION_LOG;

pub(super) struct Prover {
    factors: [Vec<Fp>; 3],
    /// Per-query high table, folded in place from width 64 down to 2 across
    /// rounds 0..SELECTION_LOG so each query owns a disjoint `[Fp; 64]` row.
    high_rows: Vec<[Fp; ROW_WIDTH]>,
    weights: Vec<Fp>,
    prefix: Vec<Fp>,
    addresses: Vec<[Fp; 2 * SIDE_BITS]>,
    round: usize,
}

#[inline]
fn fill_high_row<F: Field>(
    table: &[[F; HIGH_SUBSETS]],
    bits: [F; HIGH_BITS],
    out: &mut [F; ROW_WIDTH],
) {
    let [lo, mid_lo, mid_hi, hi] = bits.map(|bit| !bit.is_zero());
    // Select on bits with a fixed access pattern, hoisting `is_zero` once per query.
    for (row, dst) in table.iter().zip(out.iter_mut()) {
        let half: [F; 8] =
            core::array::from_fn(|i| F::conditional_select(&row[2 * i], &row[2 * i + 1], lo));
        let quarter: [F; 4] =
            core::array::from_fn(|i| F::conditional_select(&half[2 * i], &half[2 * i + 1], mid_lo));
        let a = F::conditional_select(&quarter[0], &quarter[1], mid_hi);
        let b = F::conditional_select(&quarter[2], &quarter[3], mid_hi);
        *dst = F::conditional_select(&a, &b, hi);
    }
}

/// Reduce `vals` of length `2^k` down to `[a, b]` by its suffix with a fixed access pattern.
#[inline]
fn reduce_pair_in_place<F: Field>(vals: &mut [F], suffix: &[F]) -> [F; 2] {
    let mut length = vals.len();
    for bit in suffix {
        let active = !bit.is_zero();
        for i in 0..length / 4 {
            vals[2 * i] = F::conditional_select(&vals[4 * i], &vals[4 * i + 2], active);
            vals[2 * i + 1] = F::conditional_select(&vals[4 * i + 1], &vals[4 * i + 3], active);
        }
        length /= 2;
    }
    [vals[0], vals[1]]
}

/// Select an adjacent pair by its suffix with a fixed access pattern and
/// without zero-initializing a 64-element scratch buffer.
#[inline]
fn select_pair<F: Field>(row: &[F], suffix: &[F]) -> [F; 2] {
    match row.len() {
        64 => {
            let b0 = !suffix[0].is_zero();
            let mut vals: [F; 32] = core::array::from_fn(|idx| {
                let i = idx / 2;
                let j = idx % 2;
                F::conditional_select(&row[4 * i + j], &row[4 * i + j + 2], b0)
            });
            reduce_pair_in_place(&mut vals, &suffix[1..])
        }
        32 => {
            let b0 = !suffix[0].is_zero();
            let mut vals: [F; 16] = core::array::from_fn(|idx| {
                let i = idx / 2;
                let j = idx % 2;
                F::conditional_select(&row[4 * i + j], &row[4 * i + j + 2], b0)
            });
            reduce_pair_in_place(&mut vals, &suffix[1..])
        }
        16 => {
            let b0 = !suffix[0].is_zero();
            let mut vals: [F; 8] = core::array::from_fn(|idx| {
                let i = idx / 2;
                let j = idx % 2;
                F::conditional_select(&row[4 * i + j], &row[4 * i + j + 2], b0)
            });
            reduce_pair_in_place(&mut vals, &suffix[1..])
        }
        8 => {
            let b0 = !suffix[0].is_zero();
            let mut vals: [F; 4] = core::array::from_fn(|idx| {
                let i = idx / 2;
                let j = idx % 2;
                F::conditional_select(&row[4 * i + j], &row[4 * i + j + 2], b0)
            });
            reduce_pair_in_place(&mut vals, &suffix[1..])
        }
        4 => {
            let b0 = !suffix[0].is_zero();
            [
                F::conditional_select(&row[0], &row[2], b0),
                F::conditional_select(&row[1], &row[3], b0),
            ]
        }
        2 => [row[0], row[1]],
        _ => unreachable!("selection high row width is 64 >> round"),
    }
}

/// The indicator supplies either (1 - X) or X in the current round.
#[inline]
fn indicator_round<F: Field>([a, b]: [F; 2], bit: F) -> [F; 2] {
    let active = !bit.is_zero();
    let delta = b - a;
    [
        F::conditional_select(&a, &F::ZERO, active),
        F::conditional_select(&-delta, &delta, active),
    ]
}

#[inline]
fn fold_indicator_elem<F: Field>(factor: &mut F, prefix: &mut F, bit: F, low: F, at: F) {
    let scale = F::conditional_select(&low, &at, !bit.is_zero());
    *factor *= scale;
    *prefix *= scale;
}

/// On an even/odd pair the x and y equations have the same weight
/// across the higher batching coordinates. Contract x and y once.
pub(super) fn mix_coordinates(selection: &SplitSelection, mix: Fp) -> Vec<[Fp; HIGH_SUBSETS]> {
    selection
        .coefficients
        .iter()
        .map(|[x, y]| core::array::from_fn(|i| x[i] + mix * (y[i] - x[i])))
        .collect()
}

impl Prover {
    /// Allocate the prover state without filling `high_rows`, returning the
    /// mixed table and per-query high bits so callers can fill `high_rows`
    /// in a shared parallel pass.
    pub(super) fn prepare_with_high(
        selection: &SplitSelection,
        batch: &Batch,
        witness: &[Fp],
        mut high_rows: Vec<[Fp; ROW_WIDTH]>,
    ) -> (Self, Vec<[Fp; HIGH_SUBSETS]>, Vec<[Fp; HIGH_BITS]>) {
        let value = |slot: Option<u32>| slot.map_or(Fp::ZERO, |slot| witness[slot as usize]);
        let queries = selection.rows.len();
        let mut low = Vec::with_capacity(queries);
        let mut middle = Vec::with_capacity(queries);
        let mut weights = Vec::with_capacity(queries);
        let mut prefix = Vec::with_capacity(queries);
        let mut addresses = Vec::with_capacity(queries);
        let mut high_bits = Vec::with_capacity(queries);
        let coefficients = mix_coordinates(selection, batch.coordinate_mix);
        for row in &selection.rows {
            let l = value(row.low[0]);
            let m = value(row.middle[0]);
            let w = batch.equations[row.equation] + batch.equations[row.equation + 1];
            low.push(l);
            middle.push(m);
            weights.push(w);
            prefix.push(l * m * w);
            addresses.push(core::array::from_fn(|i| {
                if i < SIDE_BITS {
                    value(row.low[1 << i])
                } else {
                    value(row.middle[1 << (i - SIDE_BITS)])
                }
            }));
            high_bits.push(core::array::from_fn(|i| value(row.high[1 << i])));
        }
        high_rows.resize(queries, [Fp::ZERO; ROW_WIDTH]);
        (
            Self {
                factors: [low, middle, Vec::new()],
                high_rows,
                weights,
                prefix,
                addresses,
                round: 0,
            },
            coefficients,
            high_bits,
        )
    }

    pub(super) fn fill_high_slice(
        coefficients: &[[Fp; HIGH_SUBSETS]],
        high_bits: &[[Fp; HIGH_BITS]],
        high_rows: &mut [[Fp; ROW_WIDTH]],
    ) {
        for (&bits, out) in high_bits.iter().zip(high_rows.iter_mut()) {
            fill_high_row(coefficients, bits, out);
        }
    }

    #[cfg(feature = "multicore")]
    pub(super) fn high_rows_mut(&mut self) -> &mut [[Fp; ROW_WIDTH]] {
        &mut self.high_rows
    }

    #[cfg(feature = "multicore")]
    pub(super) fn take_high_rows(&mut self) -> Vec<[Fp; ROW_WIDTH]> {
        core::mem::take(&mut self.high_rows)
    }

    pub(super) fn new(selection: &SplitSelection, batch: &Batch, witness: &[Fp]) -> Self {
        let (mut prover, coefficients, high_bits) =
            Self::prepare_with_high(selection, batch, witness, Vec::new());
        Self::fill_high_slice(&coefficients, &high_bits, &mut prover.high_rows);
        prover
    }

    #[cfg(feature = "multicore")]
    pub(super) fn round(&self) -> usize {
        self.round
    }

    #[cfg(feature = "multicore")]
    pub(super) fn queries(&self) -> usize {
        self.weights.len()
    }

    /// Evaluate the selection's contribution for queries in `range` during the
    /// index rounds (`round < SELECTION_LOG`), using deferred reduction.
    pub(super) fn add_index_range(&self, range: Range<usize>) -> [Fp; 2] {
        debug_assert!(self.round < SELECTION_LOG);
        let round = self.round;
        let width = 1 << (SELECTION_LOG - round);
        let mut s0 = Sum::default();
        let mut s1 = Sum::default();
        for query in range {
            let address = &self.addresses[query];
            let pair = select_pair(&self.high_rows[query][..width], &address[round + 1..]);
            let [constant, quadratic] = indicator_round(pair, address[round]);
            let pref = self.prefix[query];
            Fp::mul_accumulate(&mut s0, &pref, &constant);
            Fp::mul_accumulate(&mut s1, &pref, &quadratic);
        }
        [Fp::reduce(s0), Fp::reduce(s1)]
    }

    pub(super) fn add_coefficients(&self, coefficients: &mut [Fp]) {
        if self.round < SELECTION_LOG {
            let sums = self.add_index_range(0..self.weights.len());
            coefficients[0] += sums[0];
            coefficients[1] += sums[1];
        } else {
            add_coefficients(&self.factors, coefficients);
        }
    }

    /// Fused fold + next-round coefficient accumulation for a disjoint chunk of
    /// queries during rounds `0..SELECTION_LOG - 1` (so the next round is also
    /// an index round).
    pub(super) fn fold_and_add_index_chunk(
        high_rows: &mut [[Fp; ROW_WIDTH]],
        factors: &mut [Fp],
        prefix: &mut [Fp],
        addresses: &[[Fp; 2 * SIDE_BITS]],
        round: usize,
        at: Fp,
    ) -> [Fp; 2] {
        let next_round = round + 1;
        let next_width = 1 << (SELECTION_LOG - next_round);
        let low = Fp::ONE - at;
        let mut s0 = Sum::default();
        let mut s1 = Sum::default();
        for (((row, factor), pref), address) in high_rows
            .iter_mut()
            .zip(factors.iter_mut())
            .zip(prefix.iter_mut())
            .zip(addresses)
        {
            for k in 0..next_width {
                let a = row[2 * k];
                row[k] = a + at * (row[2 * k + 1] - a);
            }
            fold_indicator_elem(factor, pref, address[round], low, at);
            let pair = select_pair(&row[..next_width], &address[next_round + 1..]);
            let [constant, quadratic] = indicator_round(pair, address[next_round]);
            Fp::mul_accumulate(&mut s0, pref, &constant);
            Fp::mul_accumulate(&mut s1, pref, &quadratic);
        }
        [Fp::reduce(s0), Fp::reduce(s1)]
    }

    /// Split mutable slices of `high_rows`, the active indicator (`low` or `middle`),
    /// `prefix`, and `addresses` for parallel fused `fold_and_add_index_chunk`.
    #[cfg(feature = "multicore")]
    #[allow(clippy::type_complexity)]
    pub(super) fn split_for_index_fold_mut(
        &mut self,
    ) -> (
        &mut [[Fp; ROW_WIDTH]],
        &mut [Fp],
        &mut [Fp],
        &[[Fp; 2 * SIDE_BITS]],
        usize,
    ) {
        let round = self.round;
        let factor = if round < SIDE_BITS {
            &mut self.factors[0][..]
        } else {
            &mut self.factors[1][..]
        };
        (
            &mut self.high_rows,
            factor,
            &mut self.prefix,
            &self.addresses,
            round,
        )
    }

    #[cfg(feature = "multicore")]
    pub(super) fn advance_round(&mut self) {
        self.round += 1;
    }

    /// Fused serial fold + next-round coefficient accumulation.
    pub(super) fn fold_and_add(&mut self, at: Fp, coefficients: &mut [Fp]) {
        if self.round + 1 < SELECTION_LOG {
            let round = self.round;
            let factor = if round < SIDE_BITS {
                &mut self.factors[0][..]
            } else {
                &mut self.factors[1][..]
            };
            let [c0, c1] = Self::fold_and_add_index_chunk(
                &mut self.high_rows,
                factor,
                &mut self.prefix,
                &self.addresses,
                round,
                at,
            );
            coefficients[0] += c0;
            coefficients[1] += c1;
            self.round += 1;
        } else {
            self.fold(at);
            self.add_coefficients(coefficients);
        }
    }

    pub(super) fn fold(&mut self, at: Fp) {
        let round = self.round;
        if round < SELECTION_LOG {
            let low = Fp::ONE - at;
            let factor = if round < SIDE_BITS {
                &mut self.factors[0][..]
            } else {
                &mut self.factors[1][..]
            };
            if round + 1 == SELECTION_LOG {
                let mut high = Vec::with_capacity(self.weights.len());
                for ((((row, f), pref), address), &weight) in self
                    .high_rows
                    .iter()
                    .zip(factor.iter_mut())
                    .zip(self.prefix.iter_mut())
                    .zip(&self.addresses)
                    .zip(&self.weights)
                {
                    fold_indicator_elem(f, pref, address[round], low, at);
                    let h = row[0] + at * (row[1] - row[0]);
                    high.push(h * weight);
                }
                self.factors[2] = high;
                // Keep `high_rows` capacity alive when multicore TLS recycling is active.
                #[cfg(feature = "multicore")]
                if crate::lowmem::active() {
                    self.high_rows = Vec::new();
                }
                #[cfg(not(feature = "multicore"))]
                {
                    self.high_rows = Vec::new();
                }
            } else {
                let next_width = 1 << (SELECTION_LOG - round - 1);
                for (((row, f), pref), address) in self
                    .high_rows
                    .iter_mut()
                    .zip(factor.iter_mut())
                    .zip(self.prefix.iter_mut())
                    .zip(&self.addresses)
                {
                    for k in 0..next_width {
                        let a = row[2 * k];
                        row[k] = a + at * (row[2 * k + 1] - a);
                    }
                    fold_indicator_elem(f, pref, address[round], low, at);
                }
            }
        } else {
            let [low, middle, high] = &mut self.factors;
            fold_in_place(low, at);
            fold_in_place(middle, at);
            fold_in_place(high, at);
        }
        self.round += 1;
    }

    pub(super) fn values(&self) -> [Fp; 3] {
        core::array::from_fn(|i| self.factors[i][0])
    }
}

/// Gives the values of `sumcheck::fold` and keeps the allocation.
pub(super) fn fold_in_place(values: &mut Vec<Fp>, at: Fp) {
    let keep = values.len().div_ceil(2);
    for i in 0..keep {
        let a = values[2 * i];
        let b = values.get(2 * i + 1).copied().unwrap_or(Fp::ZERO);
        values[i] = a + at * (b - a);
    }
    values.truncate(keep);
}

fn eq_table_fixed<const N: usize>(point: &[Fp]) -> [Fp; N] {
    let mut table = [Fp::ZERO; N];
    table[0] = Fp::ONE;
    for (i, &at) in point.iter().enumerate() {
        let half = 1 << i;
        let (lo, hi) = table[..2 * half].split_at_mut(half);
        for (l, h) in lo.iter_mut().zip(hi) {
            *h = *l * at;
            *l -= *h;
        }
    }
    table
}

pub(super) struct PreparedProjection<'a> {
    pub(super) selection: &'a SplitSelection,
    low: [Fp; SIDE_SUBSETS],
    middle: [Fp; SIDE_SUBSETS],
    contracted: [Fp; HIGH_SUBSETS],
    query_weights: Vec<Fp>,
}

impl<'a> PreparedProjection<'a> {
    pub(super) fn new(
        selection: &'a SplitSelection,
        point: &[Fp],
        [a, b, c]: [Fp; 3],
        coordinate_mix: Fp,
    ) -> Self {
        let (indices, queries) = point.split_at(SELECTION_LOG);
        let (low_pt, rest) = indices.split_at(SIDE_BITS);
        let (middle_pt, _) = rest.split_at(SIDE_BITS);

        let mut low = eq_table_fixed::<SIDE_SUBSETS>(low_pt).map(|w| [w]);
        monomial_coefficients(&mut low, SIDE_BITS);
        let low = low.map(|[w]| a * w);
        let mut middle = eq_table_fixed::<SIDE_SUBSETS>(middle_pt).map(|w| [w]);
        monomial_coefficients(&mut middle, SIDE_BITS);
        let middle = middle.map(|[w]| b * w);

        let selection_weights = eq_table_fixed::<{ 1 << SELECTION_LOG }>(indices);
        let mut acc_x = [Sum::default(); HIGH_SUBSETS];
        let mut acc_y = [Sum::default(); HIGH_SUBSETS];
        for ([x, y], &weight) in selection.coefficients.iter().zip(&selection_weights) {
            for j in 0..HIGH_SUBSETS {
                Fp::mul_accumulate(&mut acc_x[j], &weight, &x[j]);
                Fp::mul_accumulate(&mut acc_y[j], &weight, &y[j]);
            }
        }
        let mut contracted: [[Fp; 1]; HIGH_SUBSETS] = core::array::from_fn(|j| {
            let rx = Fp::reduce(acc_x[j]);
            let ry = Fp::reduce(acc_y[j]);
            [rx + coordinate_mix * (ry - rx)]
        });
        monomial_coefficients(&mut contracted, HIGH_BITS);
        let contracted = contracted.map(|[w]| c * w);

        let query_weights = product_weights(queries, selection.rows.len());
        Self {
            selection,
            low,
            middle,
            contracted,
            query_weights,
        }
    }

    pub(super) fn project_direct(&self, equations: &[Fp], words: &mut [Fp]) {
        for (row, &query) in self.selection.rows.iter().zip(&self.query_weights) {
            for (&slot, &weight) in row.low.iter().zip(&self.low) {
                if let Some(slot) = slot {
                    words[slot as usize] += query * weight;
                }
            }
            for (&slot, &weight) in row.middle.iter().zip(&self.middle) {
                if let Some(slot) = slot {
                    words[slot as usize] += query * weight;
                }
            }
            let eq_q = query * (equations[row.equation] + equations[row.equation + 1]);
            for (&slot, &coefficient) in row.high.iter().zip(&self.contracted) {
                if let Some(slot) = slot {
                    words[slot as usize] += eq_q * coefficient;
                }
            }
        }
    }

    #[cfg(feature = "multicore")]
    pub(super) fn push_bucketed(
        &self,
        range: Range<usize>,
        equations: &[Fp],
        buckets: &mut [Vec<(u32, Fp)>],
        shift: u32,
    ) {
        for (row, &query) in self.selection.rows[range.clone()]
            .iter()
            .zip(&self.query_weights[range])
        {
            for (&slot, &weight) in row.low.iter().zip(&self.low) {
                if let Some(slot) = slot {
                    buckets[(slot >> shift) as usize].push((slot, query * weight));
                }
            }
            for (&slot, &weight) in row.middle.iter().zip(&self.middle) {
                if let Some(slot) = slot {
                    buckets[(slot >> shift) as usize].push((slot, query * weight));
                }
            }
            let eq_q = query * (equations[row.equation] + equations[row.equation + 1]);
            for (&slot, &coefficient) in row.high.iter().zip(&self.contracted) {
                if let Some(slot) = slot {
                    buckets[(slot >> shift) as usize].push((slot, eq_q * coefficient));
                }
            }
        }
    }
}

#[cfg(test)]
pub(super) fn project(
    selection: &SplitSelection,
    point: &[Fp],
    weights: [Fp; 3],
    batch: &mut Batch,
) {
    let prepared = PreparedProjection::new(selection, point, weights, batch.coordinate_mix);
    prepared.project_direct(&batch.equations, &mut batch.words);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::relation::SelectionRow;
    use crate::proof::reductions::sumcheck::{eq_table, fold};

    fn subset_slots<const N: usize>(index: usize, witness: &mut Vec<Fp>) -> [Option<u32>; N] {
        core::array::from_fn(|mask| {
            let slot = witness.len() as u32;
            let present = mask & index == mask;
            witness.push(Fp::from(u64::from(present)));
            Some(slot)
        })
    }

    #[test]
    fn shared_rounds_and_projection_match_dense_padded_tables() {
        let mut witness = Vec::new();
        let indices = [[5, 7, 11], [1, 3, 8], [0, 4, 5]];
        let mut selection = SplitSelection {
            rows: Vec::new(),
            coefficients: (0..1 << SELECTION_LOG)
                .map(|i| {
                    core::array::from_fn(|coordinate| {
                        core::array::from_fn(|j| {
                            Fp::from(((i + 3) * (j + 7) * (i + j + coordinate * 13 + 19)) as u64)
                        })
                    })
                })
                .collect::<Box<[_]>>()
                .try_into()
                .unwrap(),
        };
        let equation_point = [Fp::from(17), Fp::from(19), Fp::from(23)];
        let equations = eq_table(&equation_point);
        let mut dense = [Vec::new(), Vec::new(), Vec::new()];
        for (q, [low, middle, high]) in indices.into_iter().enumerate() {
            let row = SelectionRow {
                equation: 2 * q,
                low: subset_slots(low, &mut witness),
                middle: subset_slots(middle, &mut witness),
                high: subset_slots(high, &mut witness),
            };
            for (i, coefficients) in selection.coefficients.iter().enumerate() {
                let (l, m) = (i % SIDE_SUBSETS, i / SIDE_SUBSETS);
                dense[0].push(Fp::from(u64::from(l == low)));
                dense[1].push(Fp::from(u64::from(m == middle)));
                dense[2].push(
                    equations[row.equation] * coefficients[0][high]
                        + equations[row.equation + 1] * coefficients[1][high],
                );
            }
            selection.rows.push(row);
        }

        // Three queries require zero padding. Extra rounds arise when another
        // degree group has more terms.
        let point: Vec<_> = (0..SELECTION_LOG + 3)
            .map(|i| Fp::from((i * i + 7) as u64))
            .collect();
        let initial_batch = Batch {
            equations: equations.clone(),
            coordinate_mix: equation_point[0],
            words: vec![Fp::ZERO; witness.len()],
            constant: Fp::ZERO,
        };
        let mut prover = Prover::new(&selection, &initial_batch, &witness);
        let mut expected_got = [Fp::ZERO; 3];
        prover.add_coefficients(&mut expected_got);
        for (round, &challenge) in point.iter().enumerate() {
            let mut expected = [Fp::ZERO; 3];
            add_coefficients(&dense, &mut expected);
            assert_eq!(expected_got, expected);
            for table in &mut dense {
                *table = fold(core::mem::take(table), challenge);
            }
            expected_got = [Fp::ZERO; 3];
            if round + 1 < point.len() {
                prover.fold_and_add(challenge, &mut expected_got);
            } else {
                prover.fold(challenge);
            }
        }
        assert_eq!(prover.values(), dense.map(|factor| factor[0]));
        for i in 0..3 {
            let mut weights = [Fp::ZERO; 3];
            weights[i] = Fp::ONE;
            let mut batch = Batch {
                equations: equations.clone(),
                coordinate_mix: equation_point[0],
                words: vec![Fp::ZERO; witness.len()],
                constant: Fp::ZERO,
            };
            project(&selection, &point, weights, &mut batch);
            let got: Fp = batch.words.iter().zip(&witness).map(|(w, v)| *w * v).sum();
            assert_eq!(got, prover.values()[i]);
        }
    }
}
