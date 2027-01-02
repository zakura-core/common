//! A cubic sumcheck group for a fixed table shared by many 3+3+4 selections.
//!
//! The Boolean axes are the low and middle subset masks, then the query. The first two factors are Boolean-index indicators.
//! They stay supported on one index per query as their coordinates fold.

use alloc::vec::Vec;
use ff::Field;
use pasta_curves::{deferred::DeferredField, pallas::Base as Fp};

use super::{Batch, Sum, add_coefficients, eq_table, product_weights};
use crate::circuit::relation::{
    HIGH_BITS, HIGH_SUBSETS, SELECTION_LOG, SIDE_BITS, SIDE_SUBSETS, SplitSelection, Words,
    monomial_coefficients,
};

pub(super) struct Prover {
    factors: [Vec<Fp>; 3],
    weights: Vec<Fp>,
    addresses: Vec<[Fp; 2 * SIDE_BITS]>,
    round: usize,
}

fn high_values<F: Field>(table: &[[F; HIGH_SUBSETS]], bits: [F; HIGH_BITS], result: &mut Vec<F>) {
    let [lo, mid_lo, mid_hi, hi] = bits.map(|bit| !bit.is_zero());
    // These coefficients are evaluations along the high four coordinates.
    // Select on bits with a fixed access pattern.
    for row in table {
        let half: [F; 8] =
            core::array::from_fn(|i| F::conditional_select(&row[2 * i], &row[2 * i + 1], lo));
        let quarter: [F; 4] =
            core::array::from_fn(|i| F::conditional_select(&half[2 * i], &half[2 * i + 1], mid_lo));
        let a = F::conditional_select(&quarter[0], &quarter[1], mid_hi);
        let b = F::conditional_select(&quarter[2], &quarter[3], mid_hi);
        result.push(F::conditional_select(&a, &b, hi));
    }
}

/// Select an adjacent pair by its suffix with a fixed access pattern.
fn select_pair<F: Field>(row: &[F], suffix: &[F]) -> [F; 2] {
    let mut scratch = [F::ZERO; SIDE_SUBSETS * SIDE_SUBSETS];
    scratch[..row.len()].copy_from_slice(row);
    let mut length = row.len();
    for bit in suffix {
        let active = !bit.is_zero();
        for i in 0..length / 4 {
            for j in 0..2 {
                scratch[2 * i + j] =
                    F::conditional_select(&scratch[4 * i + j], &scratch[4 * i + j + 2], active);
            }
        }
        length /= 2;
    }
    [scratch[0], scratch[1]]
}

/// The indicator supplies either (1 - X) or X in the current round.
fn indicator_round<F: Field>([a, b]: [F; 2], bit: F) -> [F; 2] {
    let active = !bit.is_zero();
    let delta = b - a;
    [
        F::conditional_select(&a, &F::ZERO, active),
        F::conditional_select(&-delta, &delta, active),
    ]
}

#[inline(always)]
fn ct_select_if_nonzero<F: Field>(if_zero: F, if_nonzero: F, bit: F) -> F {
    F::conditional_select(&if_zero, &if_nonzero, !bit.is_zero())
}

fn fold_indicator_fp(factors: &mut [Fp], addresses: &[[Fp; 2 * SIDE_BITS]], round: usize, at: Fp) {
    if let Some(upper) = at.upper_limbs() {
        for (factor, address) in factors.iter_mut().zip(addresses) {
            let f_at = factor.mul_upper_limbs(upper);
            *factor = ct_select_if_nonzero(*factor - f_at, f_at, address[round]);
        }
    } else {
        let low = Fp::ONE - at;
        for (factor, address) in factors.iter_mut().zip(addresses) {
            *factor *= ct_select_if_nonzero(low, at, address[round]);
        }
    }
}

/// On an even/odd pair the x and y equations have the same weight
/// across the higher batching coordinates. Contract x and y once.
fn mix_coordinates(selection: &SplitSelection, mix: Fp) -> Vec<[Fp; HIGH_SUBSETS]> {
    selection
        .coefficients
        .iter()
        .map(|[x, y]| core::array::from_fn(|i| x[i] + mix * (y[i] - x[i])))
        .collect()
}

impl Prover {
    pub(super) fn new(selection: &SplitSelection, batch: &Batch, witness: &[Fp]) -> Self {
        let value = |slot: Option<u32>| slot.map_or(Fp::ZERO, |slot| witness[slot as usize]);
        let queries = selection.rows.len();
        let mut low = Vec::with_capacity(queries);
        let mut middle = Vec::with_capacity(queries);
        let mut weights = Vec::with_capacity(queries);
        let mut addresses = Vec::with_capacity(queries);
        let coefficients = mix_coordinates(selection, batch.coordinate_mix);
        for row in &selection.rows {
            low.push(value(row.low[0]));
            middle.push(value(row.middle[0]));
            addresses.push(core::array::from_fn(|i| {
                if i < SIDE_BITS {
                    value(row.low[1 << i])
                } else {
                    value(row.middle[1 << (i - SIDE_BITS)])
                }
            }));
            weights.push(batch.equations[row.equation] + batch.equations[row.equation + 1]);
        }
        // Most of the work is the high values: a selection from every row
        // of the table for every query.
        let bits: Vec<[Fp; HIGH_BITS]> = (selection.rows.iter())
            .map(|row| core::array::from_fn(|i| value(row.high[1 << i])))
            .collect();
        let high_of = |bits: &[[Fp; HIGH_BITS]]| {
            let mut high = Vec::with_capacity(bits.len() << SELECTION_LOG);
            for &bits in bits {
                high_values(&coefficients, bits, &mut high);
            }
            high
        };
        #[cfg(feature = "multicore")]
        let high = {
            use crate::multicore::prelude::*;
            const QUERIES_PER_PIECE: usize = 1 << 5;
            if queries >= 4 * QUERIES_PER_PIECE && crate::multicore::current_num_threads() > 1 {
                let pieces: Vec<_> = bits.par_chunks(QUERIES_PER_PIECE).map(high_of).collect();
                pieces.concat()
            } else {
                high_of(&bits)
            }
        };
        #[cfg(not(feature = "multicore"))]
        let high = high_of(&bits);
        Self {
            factors: [low, middle, high],
            weights,
            addresses,
            round: 0,
        }
    }

    pub(super) fn add_coefficients(&self, coefficients: &mut [Fp]) {
        let [low, middle, high] = &self.factors;
        if self.round < 2 * SIDE_BITS {
            let width = 1 << (2 * SIDE_BITS - self.round);
            let query = |query: usize| {
                let address = &self.addresses[query];
                let form = &high[query * width..][..width];
                let suffix = &address[self.round + 1..];
                let pair = select_pair(form, suffix);
                let [constant, quadratic] = indicator_round(pair, address[self.round]);
                let prefix = low[query] * middle[query] * self.weights[query];
                [prefix * constant, prefix * quadratic]
            };
            let add = |[a, b]: [Fp; 2], [c, d]: [Fp; 2]| [a + c, b + d];
            let queries = self.weights.len();
            #[cfg(feature = "multicore")]
            let sums = {
                use crate::multicore::prelude::*;
                const QUERIES_PER_PIECE: usize = 1 << 5;
                if queries >= 4 * QUERIES_PER_PIECE && crate::multicore::current_num_threads() > 1 {
                    (0..queries)
                        .into_par_iter()
                        .with_min_len(QUERIES_PER_PIECE)
                        .map(query)
                        .reduce(|| [Fp::ZERO; 2], add)
                } else {
                    (0..queries).map(query).fold([Fp::ZERO; 2], add)
                }
            };
            #[cfg(not(feature = "multicore"))]
            let sums = (0..queries).map(query).fold([Fp::ZERO; 2], add);
            coefficients[0] += sums[0];
            coefficients[1] += sums[1];
        } else {
            add_coefficients(&self.factors, coefficients);
        }
    }

    pub(super) fn fold(&mut self, at: Fp) {
        let [low, middle, high] = &mut self.factors;
        // The high values start as one for each query and row of the table,
        // which is long enough for the workers to share.
        let fold_high = |high: &mut Vec<Fp>| {
            if high.len() >= super::LONG_TABLE && crate::multicore::current_num_threads() > 1 {
                *high = super::fold(core::mem::take(high), at);
            } else {
                fold_in_place(high, at);
            }
        };
        if self.round < SIDE_BITS {
            fold_indicator_fp(low, &self.addresses, self.round, at);
            fold_high(high);
        } else if self.round < 2 * SIDE_BITS {
            fold_indicator_fp(middle, &self.addresses, self.round, at);
            fold_high(high);
            if self.round + 1 == SELECTION_LOG {
                for (coef, &weight) in high.iter_mut().zip(&self.weights) {
                    *coef *= weight;
                }
            }
        } else {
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
    if let Some(upper) = at.upper_limbs() {
        for i in 0..keep {
            let a = values[2 * i];
            let b = values.get(2 * i + 1).copied().unwrap_or(Fp::ZERO);
            values[i] = a + (b - a).mul_upper_limbs(upper);
        }
    } else {
        for i in 0..keep {
            let a = values[2 * i];
            let b = values.get(2 * i + 1).copied().unwrap_or(Fp::ZERO);
            values[i] = a + at * (b - a);
        }
    }
    values.truncate(keep);
}

/// What the terminal claim adds to the slots for a selection, with the
/// weights that its rows share worked out. The rows can then be added in
/// pieces, in any order.
pub(super) struct Projection<'a> {
    selection: &'a SplitSelection,
    low: Vec<[Fp; 1]>,
    middle: Vec<[Fp; 1]>,
    high: [[Fp; 1]; HIGH_SUBSETS],
    queries: Vec<Fp>,
}

impl<'a> Projection<'a> {
    pub(super) fn new(
        selection: &'a SplitSelection,
        point: &[Fp],
        [a, b, c]: [Fp; 3],
        coordinate_mix: Fp,
    ) -> Self {
        let (indices, queries) = point.split_at(SELECTION_LOG);
        let (low, rest) = indices.split_at(SIDE_BITS);
        let (middle, _) = rest.split_at(SIDE_BITS);

        let weights_for_monomials = |at: &[Fp], scale: Fp| {
            let mut weights: Vec<_> = eq_table(at).into_iter().map(|weight| [weight]).collect();
            monomial_coefficients(&mut weights, SIDE_BITS);
            for [weight] in &mut weights {
                *weight *= scale;
            }
            weights
        };
        let low = weights_for_monomials(low, a);
        let middle = weights_for_monomials(middle, b);
        let selection_weights = eq_table(indices);
        // Contract the two coordinates before mixing them, once per entry.
        let mut sums = [[Sum::default(); 2]; HIGH_SUBSETS];
        for ([x, y], weight) in selection.coefficients.iter().zip(selection_weights) {
            for (([sum_x, sum_y], x), y) in sums.iter_mut().zip(x).zip(y) {
                Fp::mul_accumulate(sum_x, &weight, x);
                Fp::mul_accumulate(sum_y, &weight, y);
            }
        }
        let mut high = sums.map(|[x, y]| {
            let x = Fp::reduce(x);
            let y = Fp::reduce(y);
            [x + coordinate_mix * (y - x)]
        });
        monomial_coefficients(&mut high, HIGH_BITS);
        for [coefficient] in &mut high {
            *coefficient *= c;
        }
        Self {
            selection,
            low,
            middle,
            high,
            queries: product_weights(queries, selection.rows.len()),
        }
    }

    /// How many rows the selection has.
    pub(super) fn rows(&self) -> usize {
        self.selection.rows.len()
    }

    /// Add what the rows in `rows` give the slots.
    pub(super) fn add(
        &self,
        rows: core::ops::Range<usize>,
        equations: &[Fp],
        words: &mut impl Words,
    ) {
        let queries = &self.queries[rows.clone()];
        for (row, &query) in self.selection.rows[rows].iter().zip(queries) {
            for (&slot, &[weight]) in row.low.iter().zip(&self.low) {
                if let Some(slot) = slot {
                    words.add(slot, || query * weight);
                }
            }
            for (&slot, &[weight]) in row.middle.iter().zip(&self.middle) {
                if let Some(slot) = slot {
                    words.add(slot, || query * weight);
                }
            }
            let c = query * (equations[row.equation] + equations[row.equation + 1]);
            for (&slot, &[coefficient]) in row.high.iter().zip(&self.high) {
                if let Some(slot) = slot {
                    words.add(slot, || c * coefficient);
                }
            }
        }
    }
}

/// Add what the terminal claim gives the slots for a selection.
pub(super) fn project(
    selection: &SplitSelection,
    point: &[Fp],
    weights: [Fp; 3],
    batch: &mut Batch,
) {
    let projection = Projection::new(selection, point, weights, batch.coordinate_mix);
    let mut words = batch.words.as_mut_slice();
    projection.add(0..projection.rows(), &batch.equations, &mut words);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::relation::SelectionRow;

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
        for &challenge in &point {
            let mut expected = [Fp::ZERO; 3];
            let mut got = [Fp::ZERO; 3];
            add_coefficients(&dense, &mut expected);
            prover.add_coefficients(&mut got);
            assert_eq!(got, expected);
            for table in &mut dense {
                *table = super::super::fold(core::mem::take(table), challenge);
            }
            prover.fold(challenge);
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
