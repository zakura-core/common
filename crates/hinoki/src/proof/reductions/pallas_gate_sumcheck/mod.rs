//! A single Pallas sumcheck for batches of products of affine forms.
//! Grouping terms by degree avoids evaluating padded factors for the
//! quadratic terms.

mod lookup_selection;

use alloc::{vec, vec::Vec};

use ff::Field;
use pasta_curves::{deferred::DeferredField, pallas::Base as Fp};

use super::super::Batch;

use super::{
    masked_pallas::{Affine, Exchange},
    sumcheck::{WORK_BITS, arity, eq_table, fold},
};
#[cfg(feature = "multicore")]
use crate::circuit::relation::scatter_jobs;
use crate::circuit::relation::{BitProduct, Product, ProductRun, Relation, SELECTION_LOG, Words};
use crate::multicore::current_num_threads;
#[cfg(feature = "multicore")]
use crate::multicore::prelude::*;

/// Bits in an upper-limb Pallas challenge.
const UPPER_LIMB_BITS: u32 = 126;

/// Largest round degree that may draw an upper-limb challenge.
///
/// A round of degree `d` errs on at most `d / 2^126` of the challenges, and
/// each attempt costs `2^WORK_BITS` hashes, so the round stays within
/// `2^-128` only while `d <= 2^(WORK_BITS - 2)`. Deriving the bound from
/// `WORK_BITS` keeps the two in step: lowering the work narrows the rounds
/// that take the short challenge, and fewer than two bits fails to build.
const UPPER_LIMB_MAX_DEGREE: usize = 1 << (UPPER_LIMB_BITS + WORK_BITS - 128);

struct Group {
    // The relation's product run, unless the group holds bit products alone.
    run: Option<usize>,
    terms: usize,
    degree: usize,
    bit_groups: usize,
}

pub(super) struct Layout {
    groups: Vec<Group>,
    pub(super) degree: usize,
    pub(super) rounds: usize,
    pub(super) terminals: usize,
    selections: usize,
}

fn bit_product_groups(products: &[BitProduct]) -> impl Iterator<Item = &[BitProduct]> {
    products.chunk_by(|a, b| a.right == b.right)
}

fn weighted_bit_sum<F: Field>(products: &[BitProduct], weights: &[F], values: &[F]) -> F {
    products
        .iter()
        .map(|product| {
            F::conditional_select(
                &F::ZERO,
                &weights[product.equation as usize],
                !values[product.left as usize].is_zero(),
            )
        })
        .sum()
}

/// Every group indexes the equality weights from zero, so the largest group
/// bounds each read.
fn product_terms(groups: &[Group]) -> usize {
    groups
        .iter()
        .map(|group| group.terms + group.bit_groups)
        .max()
        .unwrap_or(0)
}

/// Build the first `len` entries of `eq_table(point)` in the same order.
/// Lookup selections can require more rounds than the product groups, and
/// a relation seldom has a power of two of equations.
pub(in crate::proof) fn product_weights(point: &[Fp], len: usize) -> Vec<Fp> {
    product_weights_scaled(point, len, Fp::ONE)
}

fn product_weights_scaled(point: &[Fp], len: usize, scale: Fp) -> Vec<Fp> {
    if len == 0 {
        return Vec::new();
    }
    let (low, high) = point.split_at(arity(len));
    let mut weights = vec![Fp::ZERO; len];
    // Every retained index has zeroes in the high bits.
    weights[0] = high.iter().fold(scale, |w, &x| match x.upper_limbs() {
        Some(u) => w - w.mul_upper_limbs(u),
        None => w * (Fp::ONE - x),
    });
    for (i, &x) in low.iter().enumerate() {
        let half = 1 << i;
        let (left, right) = weights[..len.min(2 * half)].split_at_mut(half);
        // The last few coordinates double a long table, a pair of entries
        // at a time: the workers share those.
        #[cfg(feature = "multicore")]
        if right.len() >= LONG_TABLE && current_num_threads() > 1 {
            const ENTRIES_PER_PIECE: usize = 1 << 10;
            let (paired, alone) = left.split_at_mut(right.len());
            if let Some(upper) = x.upper_limbs() {
                maybe_rayon::join(
                    || {
                        (paired.par_chunks_mut(ENTRIES_PER_PIECE))
                            .zip(right.par_chunks_mut(ENTRIES_PER_PIECE))
                            .for_each(|(left, right)| {
                                for (a, b) in left.iter_mut().zip(right) {
                                    *b = a.mul_upper_limbs(upper);
                                    *a -= *b;
                                }
                            })
                    },
                    || {
                        alone.par_chunks_mut(ENTRIES_PER_PIECE).for_each(|left| {
                            for a in left {
                                *a -= a.mul_upper_limbs(upper);
                            }
                        })
                    },
                );
            } else {
                let low = Fp::ONE - x;
                maybe_rayon::join(
                    || {
                        (paired.par_chunks_mut(ENTRIES_PER_PIECE))
                            .zip(right.par_chunks_mut(ENTRIES_PER_PIECE))
                            .for_each(|(left, right)| {
                                for (a, b) in left.iter_mut().zip(right) {
                                    *b = *a * x;
                                    *a -= *b;
                                }
                            })
                    },
                    || {
                        alone.par_chunks_mut(ENTRIES_PER_PIECE).for_each(|left| {
                            for a in left {
                                *a *= low;
                            }
                        })
                    },
                );
            }
            continue;
        }
        if let Some(upper) = x.upper_limbs() {
            for (a, b) in left.iter_mut().zip(right.iter_mut()) {
                *b = a.mul_upper_limbs(upper);
                *a -= *b;
            }
            for a in &mut left[right.len()..] {
                *a -= a.mul_upper_limbs(upper);
            }
        } else {
            for (a, b) in left.iter_mut().zip(right.iter_mut()) {
                *b = *a * x;
                *a -= *b;
            }
            // In the last round some left entries have no retained right sibling.
            for a in &mut left[right.len()..] {
                *a *= Fp::ONE - x;
            }
        }
    }
    weights
}

/// The shortest table that the workers share.
pub(super) const LONG_TABLE: usize = 1 << 12;

struct ProverTables {
    gates: Vec<Vec<Vec<Fp>>>,
    selections: Vec<lookup_selection::Prover>,
}

impl ProverTables {
    /// Whether a round is given to the workers. It is while a table of the
    /// gates is long. The workers are then asked once for all the groups and
    /// selections of the round, not once for each long table: waking them
    /// costs as much as a short table does.
    #[cfg(feature = "multicore")]
    fn shared(&self) -> bool {
        current_num_threads() > 1
            && (self.gates.iter().flatten()).any(|table| table.len() >= LONG_TABLE)
    }

    fn coefficients(&self, degree: usize) -> Vec<Fp> {
        // The coefficients of a group or selection, added to `coefficients`.
        let add = |part: usize, coefficients: &mut [Fp]| match self.gates.get(part) {
            Some(group) => add_coefficients(group, coefficients),
            None => self.selections[part - self.gates.len()].add_coefficients(coefficients),
        };
        let parts = self.gates.len() + self.selections.len();
        #[cfg(feature = "multicore")]
        if self.shared() {
            return (0..parts)
                .into_par_iter()
                .map(|part| {
                    let mut coefficients = vec![Fp::ZERO; degree];
                    add(part, &mut coefficients);
                    coefficients
                })
                .reduce(
                    || vec![Fp::ZERO; degree],
                    |mut sums, part| {
                        for (sum, value) in sums.iter_mut().zip(part) {
                            *sum += value;
                        }
                        sums
                    },
                );
        }
        let mut coefficients = vec![Fp::ZERO; degree];
        for part in 0..parts {
            add(part, &mut coefficients);
        }
        coefficients
    }

    fn fold(&mut self, at: Fp) {
        // The workers fold a long table into a new one. A short table is
        // not worth scheduling, and one worker has nobody to share with:
        // those are folded where they are, without a new vector for each.
        #[cfg(feature = "multicore")]
        if self.shared() {
            let tables: Vec<_> = self.gates.iter_mut().flatten().collect();
            let selections = &mut self.selections;
            maybe_rayon::join(
                || {
                    tables.into_par_iter().for_each(|table| {
                        if table.len() >= LONG_TABLE {
                            *table = fold(core::mem::take(table), at);
                        } else {
                            lookup_selection::fold_in_place(table, at);
                        }
                    })
                },
                || {
                    selections
                        .par_iter_mut()
                        .for_each(|selection| selection.fold(at))
                },
            );
            return;
        }
        for table in self.gates.iter_mut().flatten() {
            lookup_selection::fold_in_place(table, at);
        }
        for selection in &mut self.selections {
            selection.fold(at);
        }
    }

    fn values(&self) -> Vec<Fp> {
        self.gates
            .iter()
            .flatten()
            .map(|table| table[0])
            .chain(
                self.selections
                    .iter()
                    .flat_map(lookup_selection::Prover::values),
            )
            .collect()
    }
}

impl Layout {
    pub(super) fn new(relation: &Relation) -> Self {
        let mut groups: Vec<_> = relation
            .product_runs()
            .enumerate()
            .map(|(run, products)| Group {
                run: Some(run),
                terms: products.len(),
                degree: products.degree,
                bit_groups: 0,
            })
            .collect();
        let bit_groups = bit_product_groups(&relation.bit_products).count();
        if bit_groups != 0 {
            match groups.first_mut() {
                Some(group) if group.degree == 2 => group.bit_groups = bit_groups,
                _ => groups.insert(
                    0,
                    Group {
                        run: None,
                        terms: 0,
                        degree: 2,
                        bit_groups,
                    },
                ),
            }
        }
        let selections = relation.selections.len();
        let degree = groups.iter().map(|g| g.degree).max().unwrap_or(2);
        let rounds = arity(product_terms(&groups));
        let selection_rounds = relation
            .selections
            .iter()
            .map(|selection| SELECTION_LOG + arity(selection.rows.len()))
            .max();
        Self {
            degree: if selections == 0 {
                degree
            } else {
                degree.max(3)
            },
            rounds: rounds.max(selection_rounds.unwrap_or(0)),
            terminals: groups.iter().map(|g| g.degree).sum::<usize>() + 3 * selections,
            groups,
            selections,
        }
    }

    pub(super) fn terminal_products(&self) -> usize {
        self.terminals - self.groups.len() - self.selections
    }

    fn fill_product_tables(
        run: ProductRun<'_>,
        relation: &Relation,
        batch: &Batch,
        witness: &[Fp],
        mut write: impl FnMut(usize, usize, Fp),
    ) {
        for (row, (term, forms)) in run.iter().enumerate() {
            let weight = relation
                .scaled_coefficient(term.coefficient, batch.equations[term.equation as usize]);
            for (column, form) in forms.enumerate() {
                let value = relation.evaluate_form(&form, witness);
                let value = if column + 1 == run.degree {
                    value * weight
                } else {
                    value
                };
                write(column, row, value);
            }
        }
    }

    fn tables(&self, relation: &Relation, batch: &Batch, witness: &[Fp]) -> ProverTables {
        let gates = |group: &Group| {
            let mut factors: Vec<_> = (0..group.degree)
                .map(|_| Vec::with_capacity(group.terms + group.bit_groups))
                .collect();
            if let Some(run) = group.run.map(|run| relation.product_run(run)) {
                Self::materialize_run(run, relation, batch, witness, &mut factors);
            }
            if group.bit_groups != 0 {
                for bits in bit_product_groups(&relation.bit_products) {
                    factors[0].push(witness[bits[0].right as usize]);
                    factors[1].push(weighted_bit_sum(bits, &batch.equations, witness));
                }
            }
            factors
        };
        let selection = |selected| lookup_selection::Prover::new(selected, batch, witness);
        // The groups and selections are filled beside one another. A short
        // run of products then takes a worker of its own, and a long one
        // still shares its pieces among those that are free.
        #[cfg(feature = "multicore")]
        if current_num_threads() > 1 {
            let (gates, selections) = maybe_rayon::join(
                || self.groups.par_iter().map(gates).collect(),
                || relation.selections.par_iter().map(selection).collect(),
            );
            return ProverTables { gates, selections };
        }
        ProverTables {
            gates: self.groups.iter().map(gates).collect(),
            selections: relation.selections.iter().map(selection).collect(),
        }
    }

    fn materialize_run(
        run: ProductRun<'_>,
        relation: &Relation,
        batch: &Batch,
        witness: &[Fp],
        factors: &mut [Vec<Fp>],
    ) {
        #[cfg(feature = "multicore")]
        {
            const PRODUCTS_PER_PIECE: usize = 1 << 12;
            if run.len() >= 4 * PRODUCTS_PER_PIECE && current_num_threads() > 1 {
                let mut columns: Vec<_> = factors
                    .iter_mut()
                    .map(|column| {
                        column.resize(run.len(), Fp::ZERO);
                        column.chunks_mut(PRODUCTS_PER_PIECE)
                    })
                    .collect();
                let jobs: Vec<_> = run
                    .pieces(PRODUCTS_PER_PIECE)
                    .map(|piece| {
                        let output: Vec<_> = columns
                            .iter_mut()
                            .map(|column| column.next().expect("one column slice per piece"))
                            .collect();
                        (piece, output)
                    })
                    .collect();
                jobs.into_par_iter().for_each(|(piece, mut output)| {
                    Self::fill_product_tables(
                        piece,
                        relation,
                        batch,
                        witness,
                        |column, row, value| {
                            output[column][row] = value;
                        },
                    );
                });
                return;
            }
        }
        Self::fill_product_tables(run, relation, batch, witness, |column, _, value| {
            factors[column].push(value);
        });
    }

    pub(super) fn reduce_masked(
        &self,
        relation: &Relation,
        batch: &Batch,
        witness: Option<&[Fp]>,
        mut claim: Affine,
        exchange: &mut Exchange<'_>,
    ) -> Option<(Vec<Fp>, Vec<Affine>)> {
        let mut tables = witness.map(|witness| self.tables(relation, batch, witness));
        let mut point = Vec::with_capacity(self.rounds);
        for _ in 0..self.rounds {
            let coefficients = tables
                .as_ref()
                .map(|groups| groups.coefficients(self.degree));
            let masked = (0..self.degree)
                .map(|i| exchange.private(coefficients.as_ref().map(|c| c[i])))
                .collect::<Option<Vec<_>>>()?;
            let at = if self.degree <= UPPER_LIMB_MAX_DEGREE {
                exchange.grind_upper_limb()?
            } else {
                exchange.grind()?
            };
            claim = claim.scale(at);
            claim.add_scaled(&masked[0], Fp::ONE - at.double());
            let mut power = at.square();
            for coefficient in &masked[1..] {
                claim.add_scaled(coefficient, power - at);
                power *= at;
            }
            point.push(at);
            if let Some(tables) = &mut tables {
                tables.fold(at);
            }
        }

        let values = tables.as_ref().map(ProverTables::values);
        let mut next = 0;
        let mut factors = Vec::with_capacity(self.terminals);
        let mut terminal = Affine::public(Fp::ZERO);
        for degree in self.degrees() {
            let mut product = exchange.private(values.as_ref().map(|values| values[next]))?;
            factors.push(product.clone());
            next += 1;
            for _ in 1..degree {
                let factor = exchange.private(values.as_ref().map(|values| values[next]))?;
                next += 1;
                product = exchange.mul(&product, &factor)?;
                factors.push(factor);
            }
            terminal.add_scaled(&product, Fp::ONE);
        }
        terminal.add_scaled(&claim, -Fp::ONE);
        exchange.constrain(terminal);
        Some((point, factors))
    }

    pub(super) fn project_factors(
        &self,
        relation: &Relation,
        point: &[Fp],
        eta: Fp,
        batch: &mut Batch,
        mut project: impl FnMut(usize, Fp),
    ) {
        // Several workers project in a function of their own, which leaves
        // this one as one worker runs it.
        #[cfg(feature = "multicore")]
        if current_num_threads() > 1 {
            return self.project_factors_shared(relation, point, eta, batch, &mut project);
        }
        // Absorb the first eta factor in the equality weights. The first
        // factor can then use its weight directly.
        let eq = product_weights_scaled(point, product_terms(&self.groups), eta);
        let mut next = 0;
        let mut power = Fp::ONE;
        // What weights the factors of each run of products, and a group's
        // bit products.
        let groups: Vec<_> = (self.groups.iter())
            .map(|group| {
                let mut weights = Vec::with_capacity(group.degree);
                for _ in 0..group.degree {
                    let previous = power;
                    power *= eta;
                    weights.push(previous);
                    project(next, power);
                    next += 1;
                }
                let run = group.run.map(|run| relation.product_run(run));
                // `zip` drops the terms a short table cannot weight. Slicing
                // makes that case panic.
                let (run_weights, bit_weights) =
                    eq[..group.terms + group.bit_groups].split_at(group.terms);
                let bits = (group.bit_groups != 0).then_some((weights[0], weights[1], bit_weights));
                let run = run.map(|run| {
                    let last = RunWeights::last(run, relation, weights[run.degree - 1]);
                    (run, RunWeights::new(run_weights, weights, last))
                });
                (run, bits)
            })
            .collect();
        // The weights are worked out as they are added to the slots, a job
        // at a time. Several workers take the jobs, so a long run is cut
        // into pieces.
        let equations = &batch.equations;
        let mut words = batch.words.as_mut_slice();
        for (run, bits) in &groups {
            if let Some((run, weights)) = run {
                Job::Products(*run, weights.eq, weights)
                    .add::<true>(relation, equations, &mut words);
            }
            if let Some((right, left, bit_weights)) = *bits {
                Job::Bits(right, left, bit_weights).add::<true>(relation, equations, &mut words);
            }
        }
        for selected in &relation.selections {
            let weights = core::array::from_fn(|_| {
                power *= eta;
                project(next, power);
                next += 1;
                power
            });
            lookup_selection::project(selected, point, weights, batch);
        }
        // Fewer projected terminals would leave some prover factors out of
        // the verifier's claim. Checked once per call.
        assert_eq!(next, self.terminals, "projected terminal count mismatch");
    }

    /// [`Self::project_factors`] with several workers. They make the equality
    /// weights beside the weights that the products of a run share and those
    /// that the rows of a selection share, and then take the products, the
    /// bit products and the rows of the selections as jobs.
    #[cfg(feature = "multicore")]
    #[inline(never)]
    fn project_factors_shared(
        &self,
        relation: &Relation,
        point: &[Fp],
        eta: Fp,
        batch: &mut Batch,
        project: &mut dyn FnMut(usize, Fp),
    ) {
        // The weight of each factor of a group's products, and of the three
        // terminals of each selection. The equality weights take the first
        // factor of eta, so a factor has the weight of the terminal before
        // its own, and the first factor of all has none.
        let mut next = 0;
        let mut power = Fp::ONE;
        let factors: Vec<Vec<Fp>> = (self.groups.iter())
            .map(|group| {
                (0..group.degree)
                    .map(|_| {
                        let previous = power;
                        power *= eta;
                        project(next, power);
                        next += 1;
                        previous
                    })
                    .collect()
            })
            .collect();
        let selected: Vec<[Fp; 3]> = (relation.selections.iter())
            .map(|_| {
                core::array::from_fn(|_| {
                    power *= eta;
                    project(next, power);
                    next += 1;
                    power
                })
            })
            .collect();
        // Fewer projected terminals would leave some prover factors out of
        // the verifier's claim. Checked once per call.
        assert_eq!(next, self.terminals, "projected terminal count mismatch");

        // The weights that the products of a run share, and those that the
        // rows of a selection share, need no weight of a product. With
        // several workers they are made beside the equality weights.
        let equality = || product_weights_scaled(point, product_terms(&self.groups), eta);
        let mix = batch.coordinate_mix;
        let prepared = || {
            let runs: Vec<_> = (self.groups.iter().zip(&factors))
                .map(|(group, factors)| {
                    group.run.map(|run| {
                        let run = relation.product_run(run);
                        (
                            run,
                            RunWeights::last(run, relation, factors[run.degree - 1]),
                        )
                    })
                })
                .collect();
            let selections: Vec<_> = (relation.selections.iter().zip(&selected))
                .map(|(selection, &weights)| {
                    lookup_selection::Projection::new(selection, point, weights, mix)
                })
                .collect();
            (runs, selections)
        };
        let (eq, (runs, selections)) = maybe_rayon::join(equality, prepared);

        // What weights the factors of each run of products, and a group's
        // bit products.
        let groups: Vec<_> = (self.groups.iter().zip(factors).zip(runs))
            .map(|((group, factors), run)| {
                // `zip` drops the terms a short table cannot weight. Slicing
                // makes that case panic.
                let (run_weights, bit_weights) =
                    eq[..group.terms + group.bit_groups].split_at(group.terms);
                let bits = (group.bit_groups != 0).then_some((factors[0], factors[1], bit_weights));
                let run = run.map(|(run, last)| (run, RunWeights::new(run_weights, factors, last)));
                (run, bits)
            })
            .collect();
        // The weights are worked out as they are added to the slots, a job
        // at a time. Several workers take the jobs, so a long run and the
        // rows of a selection are cut into pieces.
        let equations = &batch.equations;
        let mut jobs = Vec::new();
        for (run, bits) in &groups {
            if let Some((run, weights)) = run {
                const PRODUCTS_PER_JOB: usize = 1 << 11;
                let eq = weights.eq.chunks(PRODUCTS_PER_JOB);
                jobs.extend(
                    (run.pieces(PRODUCTS_PER_JOB).zip(eq))
                        .map(|(run, eq)| Job::Products(run, eq, weights)),
                );
            }
            if let Some((right, left, bit_weights)) = *bits {
                jobs.push(Job::Bits(right, left, bit_weights));
            }
        }
        // The rows of the selections are jobs after those of the groups.
        const ROWS_PER_JOB: usize = 1 << 8;
        let rows: Vec<_> = (selections.iter())
            .flat_map(|selection| {
                let rows = selection.rows();
                (0..rows)
                    .step_by(ROWS_PER_JOB)
                    .map(move |start| (selection, start..rows.min(start + ROWS_PER_JOB)))
            })
            .collect();
        scatter_jobs(
            &mut batch.words,
            jobs.len() + rows.len(),
            |job, words| match job.checked_sub(jobs.len()) {
                // Not the instance of the one worker, which the compiler then
                // keeps inlining where that worker's loop is.
                None => jobs[job].add::<false>(relation, equations, words),
                Some(piece) => {
                    let (selection, rows) = &rows[piece];
                    selection.add(rows.clone(), equations, words)
                }
            },
        );
    }

    fn degrees(&self) -> impl Iterator<Item = usize> + '_ {
        self.groups
            .iter()
            .map(|group| group.degree)
            .chain(core::iter::repeat_n(3, self.selections))
    }
}

/// What weights the factors of the products of a run in the terminal claim.
struct RunWeights<'a> {
    /// The weight of each product.
    eq: &'a [Fp],
    /// The weight of each factor of a product.
    factors: Vec<Fp>,
    first_is_one: bool,
    /// The weight of the last factor times each coefficient that a product
    /// of the run has, at the coefficient's index. A run has few distinct
    /// coefficients for its products, so this spares a product one
    /// multiplication.
    last: Vec<Fp>,
}

impl<'a> RunWeights<'a> {
    /// The weight `weight` of the last factor times each coefficient that a
    /// product of the run has.
    fn last(run: ProductRun<'_>, relation: &Relation, weight: Fp) -> Vec<Fp> {
        let mut last = vec![Fp::ZERO; relation.coefficients().len()];
        let mut known = vec![false; last.len()];
        for (term, _) in run.iter() {
            let index = term.coefficient.index() as usize;
            if !known[index] {
                known[index] = true;
                last[index] = relation.scaled_coefficient(term.coefficient, weight);
            }
        }
        last
    }

    fn new(eq: &'a [Fp], factors: Vec<Fp>, last: Vec<Fp>) -> Self {
        let first_is_one = factors.first() == Some(&Fp::ONE);
        Self {
            eq,
            factors,
            first_is_one,
            last,
        }
    }

    /// The weight that the terminal claim gives each factor of a product
    /// with the weight `w`: the factor's own weight times `w`, and for the
    /// last factor also the weight of the product's equation and the
    /// product's coefficient.
    #[inline]
    fn fill<const SERIAL: bool>(
        &self,
        term: &Product,
        w: Fp,
        equations: &[Fp],
        factors: &mut [Fp],
    ) {
        let (last, earlier) = factors.split_last_mut().expect("a product has a factor");
        if SERIAL && self.first_is_one {
            if let Some((first, rest)) = earlier.split_first_mut() {
                *first = w;
                for (factor, &weight) in rest.iter_mut().zip(&self.factors[1..]) {
                    *factor = weight * w;
                }
            }
        } else {
            for (factor, &weight) in earlier.iter_mut().zip(&self.factors) {
                *factor = weight * w;
            }
        }
        *last =
            w * equations[term.equation as usize] * self.last[term.coefficient.index() as usize];
    }
}

/// Sums that the terminal claim adds to the slots, for a worker to add.
enum Job<'a> {
    /// The products of a run, or of a piece of it, with the weight of each.
    Products(ProductRun<'a>, &'a [Fp], &'a RunWeights<'a>),
    /// The bit products of a group: the weights of their right and left
    /// factors, and of each group of them.
    Bits(Fp, Fp, &'a [Fp]),
}

impl Job<'_> {
    fn add<const SERIAL: bool>(
        &self,
        relation: &Relation,
        equations: &[Fp],
        words: &mut impl Words,
    ) {
        match *self {
            Job::Products(run, eq, weights) => {
                let mut factors = vec![Fp::ZERO; run.degree];
                for ((term, forms), &w) in run.iter().zip(eq) {
                    weights.fill::<SERIAL>(term, w, equations, &mut factors);
                    for (form, &weight) in forms.zip(&factors) {
                        relation.add_scaled_terms_in(words, &form, weight);
                    }
                }
            }
            Job::Bits(right, left, eq) => {
                let right_is_one = SERIAL && right == Fp::ONE;
                for (bits, &w) in bit_product_groups(&relation.bit_products).zip(eq) {
                    words.add(bits[0].right, || if right_is_one { w } else { right * w });
                    let left = left * w;
                    for product in bits {
                        words.add(product.left, || left * equations[product.equation as usize]);
                    }
                }
            }
        }
    }
}

/// A sum of products that are reduced once, as their sum.
type Sum = <Fp as DeferredField>::Accumulator;

/// Add the coefficients of sum_i product_j (a_ji + (b_ji-a_ji) X).
/// Each factor is zero padded on the same Boolean cube.
fn add_coefficients(tables: &[Vec<Fp>], coefficients: &mut [Fp]) {
    let len = tables[0].len();
    #[cfg(feature = "multicore")]
    {
        // A piece is worth a worker's while for the factors of any degree.
        const ENTRIES_PER_PIECE: usize = 1 << 10;
        if len >= 4 * ENTRIES_PER_PIECE && current_num_threads() > 1 {
            let sums = (0..len.div_ceil(ENTRIES_PER_PIECE))
                .into_par_iter()
                .map(|piece| {
                    let start = piece * ENTRIES_PER_PIECE;
                    let mut sums = vec![Fp::ZERO; tables.len()];
                    add_piece_coefficients(
                        tables,
                        start..len.min(start + ENTRIES_PER_PIECE),
                        &mut sums,
                    );
                    sums
                })
                .reduce(
                    || vec![Fp::ZERO; tables.len()],
                    |mut sums, piece| {
                        for (sum, value) in sums.iter_mut().zip(piece) {
                            *sum += value;
                        }
                        sums
                    },
                );
            for (sum, value) in coefficients.iter_mut().zip(sums) {
                *sum += value;
            }
            return;
        }
    }
    add_piece_coefficients(tables, 0..len, coefficients);
}

/// [`add_coefficients`] for the entries in `piece`, which starts at an even
/// one.
///
/// A pair of entries gives each factor as `a + (b - a) X`. The factors
/// before the last are multiplied out into `poly`. The last one's products
/// go straight to the sums of the piece, which are reduced once each: the
/// round sends no coefficient of a single pair. It does not send the linear
/// coefficient at all, so the last factor leaves that one out.
fn add_piece_coefficients(
    tables: &[Vec<Fp>],
    piece: core::ops::Range<usize>,
    coefficients: &mut [Fp],
) {
    let pair = |table: &[Fp], i: usize| {
        let a = table[i];
        (a, table.get(i + 1).copied().unwrap_or(Fp::ZERO))
    };
    let Some((last, earlier)) = tables.split_last() else {
        return;
    };
    let Some((first, middle)) = earlier.split_first() else {
        // One factor has no product to add. Its constant terms are the sum.
        for i in piece.step_by(2) {
            coefficients[0] += last[i];
        }
        return;
    };
    let degree = tables.len();
    let mut poly = vec![Fp::ZERO; degree];
    // The constant coefficient, then those from the quadratic one up.
    let mut sums = vec![Sum::default(); degree];
    for i in piece.step_by(2) {
        let (a0, b0) = pair(first, i);
        poly[0] = a0;
        poly[1] = b0 - a0;
        for (factor, table) in middle.iter().enumerate() {
            let (a, b) = pair(table, i);
            let delta = b - a;
            if factor == 0 {
                // Two factors take three products: the value of the product
                // at one is `b0 * b`, and the middle coefficient is what the
                // outer two leave of it.
                let constant = a0 * a;
                let quadratic = poly[1] * delta;
                poly[1] = b0 * b - constant - quadratic;
                poly[0] = constant;
                poly[2] = quadratic;
                continue;
            }
            let top = factor + 1;
            poly[top + 1] = poly[top] * delta;
            for k in (1..=top).rev() {
                poly[k] = poly[k] * a + poly[k - 1] * delta;
            }
            poly[0] *= a;
        }
        let (a, b) = pair(last, i);
        let delta = b - a;
        let top = degree - 1;
        Fp::mul_accumulate(&mut sums[top], &poly[top], &delta);
        for k in (2..=top).rev() {
            Fp::mul_accumulate(&mut sums[k - 1], &poly[k], &a);
            Fp::mul_accumulate(&mut sums[k - 1], &poly[k - 1], &delta);
        }
        Fp::mul_accumulate(&mut sums[0], &poly[0], &a);
    }
    for (coefficient, sum) in coefficients.iter_mut().zip(sums) {
        *coefficient += Fp::reduce(sum);
    }
}

/// Recover the linear coefficient from h(0) + h(1) = claim.
#[cfg(test)]
fn eval_round(claim: Fp, coefficients: &[Fp], at: Fp) -> Fp {
    let (constant, higher) = coefficients.split_first().unwrap();
    let linear = claim - *constant - constant - higher.iter().sum::<Fp>();
    let tail = higher.iter().rev().fold(Fp::ZERO, |acc, c| acc * at + c);
    *constant + at * (linear + at * tail)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn product_weights_match_every_prefix() {
        let mut point = [2, 3, 5, 7, 11, 13, 17].map(Fp::from);
        point[1] = Fp::from_upper_limbs(3, 5);
        point[5] = Fp::from_upper_limbs(13, 17);
        let scale = Fp::from(19);
        for n in 0..=point.len() {
            let point = &point[..n];
            let full = eq_table(point);
            for len in 0..=full.len() {
                assert_eq!(product_weights(point, len), full[..len]);
                let expected: Vec<_> = full[..len].iter().map(|&w| w * scale).collect();
                assert_eq!(product_weights_scaled(point, len, scale), expected);
            }
        }
    }

    #[test]
    fn product_weights_of_a_long_table_match_its_prefixes() {
        // The workers share the coordinates that double 4,096 entries or
        // more, with and without entries that have no sibling.
        let point: Vec<_> = (0..14).map(|i| Fp::from(3 * i + 2)).collect();
        let full = eq_table(&point);
        for len in [4096, 8191, 8192, 8193, 12_289, 16_384] {
            assert_eq!(product_weights(&point, len), full[..len]);
        }
        // Coordinates past those of the entries are zero in each of them.
        let short = product_weights(&point, 4096);
        assert_eq!(short.len(), 4096);
    }

    #[test]
    fn round_coefficients_and_folds_are_those_of_each_group() {
        // One table is long enough for the workers to share the round.
        let table = |len: usize, seed: u64| -> Vec<Fp> {
            (0..len as u64)
                .map(|i| Fp::from(i * 37 + seed).square())
                .collect()
        };
        let gates = vec![
            vec![table(5001, 1), table(5001, 2)],
            vec![table(300, 3), table(300, 4), table(300, 5)],
            vec![table(3, 6), table(3, 7), table(3, 8), table(3, 9)],
        ];
        let mut tables = ProverTables {
            gates: gates.clone(),
            selections: vec![],
        };
        let mut expected = gates;
        for round in 0..4 {
            let mut coefficients = vec![Fp::ZERO; 4];
            for group in &expected {
                add_coefficients(group, &mut coefficients);
            }
            assert_eq!(tables.coefficients(4), coefficients);
            let at = Fp::from(round + 5);
            for table in expected.iter_mut().flatten() {
                *table = fold(core::mem::take(table), at);
            }
            tables.fold(at);
            assert_eq!(tables.gates, expected);
        }
    }

    #[test]
    fn factored_round_matches_evaluation_on_the_padded_cube() {
        let a = vec![Fp::from(3), Fp::from(8), Fp::from(13)];
        let b = vec![Fp::from(5), Fp::from(2), Fp::from(21)];
        let c = vec![Fp::from(34), Fp::from(1), Fp::from(55)];
        let claim = (0..3).map(|i| a[i] * b[i] * c[i]).sum();
        let tables = [a, b, c];
        let mut coefficients = vec![Fp::ZERO; 4];
        add_coefficients(&tables, &mut coefficients);
        let x = Fp::from(9);
        let folded = tables.map(|table| fold(table, x));
        let expected = (0..2)
            .map(|i| folded[0][i] * folded[1][i] * folded[2][i])
            .sum();
        assert_eq!(eval_round(claim, &coefficients, x), expected);
    }

    /// The coefficients of sum_i product_j (a_ji + (b_ji - a_ji) X), each
    /// product multiplied out a factor at a time.
    fn multiplied_out(tables: &[Vec<Fp>]) -> Vec<Fp> {
        let mut sums = vec![Fp::ZERO; tables.len() + 1];
        for i in (0..tables[0].len()).step_by(2) {
            let mut poly = vec![Fp::ONE];
            for table in tables {
                let a = table[i];
                let delta = table.get(i + 1).copied().unwrap_or(Fp::ZERO) - a;
                let mut next = vec![Fp::ZERO; poly.len() + 1];
                for (k, &c) in poly.iter().enumerate() {
                    next[k] += c * a;
                    next[k + 1] += c * delta;
                }
                poly = next;
            }
            for (sum, c) in sums.iter_mut().zip(poly) {
                *sum += c;
            }
        }
        sums
    }

    #[test]
    fn round_coefficients_are_those_of_the_products_without_the_linear_one() {
        // The longest tables are shared among the workers, and end in a pair
        // with one entry.
        for len in [1, 2, 3, 8, 4095, 5001] {
            for degree in 1..=6 {
                let tables: Vec<Vec<_>> = (0..degree)
                    .map(|j| {
                        (0..len)
                            .map(|i| Fp::from((i * 131 + j * 17 + 3) as u64).square())
                            .collect()
                    })
                    .collect();
                let mut expected = multiplied_out(&tables);
                expected.remove(1);
                // The sums are added to what the coefficients hold.
                let mut coefficients: Vec<_> =
                    (0..degree).map(|k| Fp::from(k as u64 + 7)).collect();
                add_coefficients(&tables, &mut coefficients);
                for (k, (sum, expected)) in coefficients.iter().zip(expected).enumerate() {
                    assert_eq!(*sum, expected + Fp::from(k as u64 + 7));
                }
            }
        }
    }

    #[test]
    fn gate_tables_match_separate_folds() {
        let check = || {
            for len in [0, 1, 2, 3, 4095, 4096, 4097] {
                let mut expected: Vec<_> = (1..=len).map(Fp::from).collect();
                let mut tables = ProverTables {
                    gates: vec![vec![expected.clone()]],
                    selections: vec![],
                };
                for round in 0..14 {
                    let at = Fp::from(round + 3);
                    expected = fold(expected, at);
                    tables.fold(at);
                    assert_eq!(tables.gates[0][0], expected);
                }
            }
        };
        check();
        // One worker folds the long tables in place too.
        #[cfg(feature = "multicore")]
        maybe_rayon::ThreadPoolBuilder::new()
            .num_threads(1)
            .build()
            .unwrap()
            .install(check);
    }
}
