//! A single Pallas sumcheck for batches of products of affine forms.
//! Grouping terms by degree avoids evaluating padded factors for the
//! quadratic terms.

mod lookup_selection;

use alloc::{vec, vec::Vec};
use core::ops::Range;
#[cfg(feature = "multicore")]
use std::sync::atomic::{AtomicUsize, Ordering};

use ff::Field;
use pasta_curves::pallas::Base as Fp;

use super::super::Batch;

use super::{
    masked_pallas::{Affine, Exchange},
    sumcheck::{arity, dot_round, eq_table, eq_table_len, fold},
};
#[cfg(feature = "multicore")]
use crate::circuit::relation::Span;
use crate::circuit::relation::{BitProduct, Relation, SELECTION_LOG, linear_value};
#[cfg(feature = "multicore")]
use crate::multicore::prelude::*;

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

struct ProverTables {
    gates: Vec<Vec<Vec<Fp>>>,
    selections: Vec<lookup_selection::Prover>,
}

impl ProverTables {
    fn coefficients(&self, degree: usize) -> Vec<Fp> {
        let mut coefficients = vec![Fp::ZERO; degree];
        for group in &self.gates {
            add_coefficients(group, &mut coefficients);
        }
        for selection in &self.selections {
            selection.add_coefficients(&mut coefficients);
        }
        coefficients
    }

    fn fold(&mut self, at: Fp) {
        let use_s2 = cfg!(feature = "experimental-circuit");
        for table in self.gates.iter_mut().flatten() {
            if use_s2 && (table.len() < 4096 || crate::multicore::current_num_threads() == 1) {
                let keep = table.len().div_ceil(2);
                for i in 0..keep {
                    let a = table[2 * i];
                    let b = table.get(2 * i + 1).copied().unwrap_or(Fp::ZERO);
                    table[i] = a + at * (b - a);
                }
                table.truncate(keep);
            } else {
                *table = fold(core::mem::take(table), at);
            }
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
        let rounds = arity(
            groups
                .iter()
                .map(|g| g.terms + g.bit_groups)
                .max()
                .unwrap_or(1),
        );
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

    fn tables(&self, relation: &Relation, batch: &Batch, witness: &[Fp]) -> ProverTables {
        let gates = self
            .groups
            .iter()
            .map(|group| {
                #[cfg(feature = "multicore")]
                if group.terms >= 2048
                    && cfg!(feature = "experimental-circuit")
                    && crate::multicore::current_num_threads() > 1
                    && let Some(run) = group.run.map(|run| relation.product_run(run))
                {
                    let deg = group.degree;
                    let mut factors: Vec<Vec<Fp>> = (0..deg)
                        .into_par_iter()
                        .map(|factor_idx| {
                            let mut col = Vec::with_capacity(run.len() + group.bit_groups);
                            if factor_idx + 1 == deg {
                                for (term, mut forms) in run.iter() {
                                    let weight = batch.equations[term.equation as usize]
                                        * relation.coefficient(term.coefficient);
                                    let form = forms.nth(factor_idx).unwrap();
                                    col.push(linear_value(relation.terms(&form), witness) * weight);
                                }
                            } else {
                                for (_, mut forms) in run.iter() {
                                    let form = forms.nth(factor_idx).unwrap();
                                    col.push(linear_value(relation.terms(&form), witness));
                                }
                            }
                            col
                        })
                        .collect();
                    if group.bit_groups != 0 {
                        for bits in bit_product_groups(&relation.bit_products) {
                            factors[0].push(witness[bits[0].right as usize]);
                            factors[1].push(weighted_bit_sum(bits, &batch.equations, witness));
                        }
                    }
                    return factors;
                }
                let mut factors: Vec<_> = (0..group.degree)
                    .map(|_| Vec::with_capacity(group.terms + group.bit_groups))
                    .collect();
                let run = group.run.map(|run| relation.product_run(run));
                for (term, forms) in run.iter().flat_map(|run| run.iter()) {
                    let weight = batch.equations[term.equation as usize]
                        * relation.coefficient(term.coefficient);
                    for (i, (form, table)) in forms.zip(&mut factors).enumerate() {
                        let value = linear_value(relation.terms(&form), witness);
                        table.push(if i + 1 == group.degree {
                            value * weight
                        } else {
                            value
                        });
                    }
                }
                if group.bit_groups != 0 {
                    for bits in bit_product_groups(&relation.bit_products) {
                        factors[0].push(witness[bits[0].right as usize]);
                        factors[1].push(weighted_bit_sum(bits, &batch.equations, witness));
                    }
                }
                factors
            })
            .collect();
        let selections = relation
            .selections
            .iter()
            .map(|selected| lookup_selection::Prover::new(selected, batch, witness))
            .collect();
        ProverTables { gates, selections }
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
            let at = exchange.grind()?;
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
        project: impl FnMut(usize, Fp),
    ) {
        self.project_factors_inner(relation, point, eta, batch, project, false);
    }

    fn project_factors_inner(
        &self,
        relation: &Relation,
        point: &[Fp],
        eta: Fp,
        batch: &mut Batch,
        mut project: impl FnMut(usize, Fp),
        #[allow(unused_variables)] force_parallel: bool,
    ) {
        let mut next = 0;
        let mut power = Fp::ONE;
        let mut group_weights = Vec::with_capacity(self.groups.len());
        for group in &self.groups {
            let mut weights = Vec::with_capacity(group.degree);
            for _ in 0..group.degree {
                power *= eta;
                weights.push(power);
                project(next, power);
                next += 1;
            }
            group_weights.push(weights);
        }
        let mut selections = Vec::with_capacity(relation.selections.len());
        for selected in &relation.selections {
            let weights = core::array::from_fn(|_| {
                power *= eta;
                project(next, power);
                next += 1;
                power
            });
            selections.push(lookup_selection::Prepared::new(
                selected,
                point,
                weights,
                batch.coordinate_mix,
            ));
        }
        // Fewer projected terminals would leave some prover factors out of
        // the verifier's claim. Checked once per call.
        assert_eq!(next, self.terminals, "projected terminal count mismatch");

        let max_eq_len = self
            .groups
            .iter()
            .map(|group| group.terms + group.bit_groups)
            .max()
            .unwrap_or(0);
        let eq = eq_table_len(point, max_eq_len);
        let deferred = batch.deferred;
        let n_slots = relation.slots.len();

        let bit_groups_slices: Vec<&[BitProduct]> = if self.groups.iter().any(|g| g.bit_groups != 0)
        {
            bit_product_groups(&relation.bit_products).collect()
        } else {
            Vec::new()
        };

        let chunk_range = |len: usize, chunk: usize, total: usize| -> Range<usize> {
            let start = len * chunk / total;
            let end = len * (chunk + 1) / total;
            start..end
        };

        let accumulate_chunk = |words: &mut [Fp], chunk: usize, total: usize| {
            if deferred {
                let r = chunk_range(relation.equations.len(), chunk, total);
                for (equation, &weight) in relation.equations[r.clone()]
                    .iter()
                    .zip(&batch.equations[r])
                {
                    relation.add_scaled_terms(words, &equation.linear, weight);
                }
                let bp_r = chunk_range(relation.bit_products.len(), chunk, total);
                for product in &relation.bit_products[bp_r] {
                    words[product.output as usize] -= batch.equations[product.equation as usize];
                }
            }
            for (group, weights) in self.groups.iter().zip(&group_weights) {
                let r = chunk_range(group.terms, chunk, total);
                let run = group
                    .run
                    .map(|run| relation.product_run(run).range(r.clone()));
                for ((term, forms), &w) in run.iter().flat_map(|run| run.iter()).zip(&eq[r]) {
                    let last = relation.scaled_coefficient(
                        term.coefficient,
                        w * batch.equations[term.equation as usize],
                    );
                    for (i, (form, &weight)) in forms.zip(weights).enumerate() {
                        let coefficient = weight * if i + 1 == group.degree { last } else { w };
                        relation.add_scaled_terms(words, &form, coefficient);
                    }
                }
                if group.bit_groups != 0 {
                    let br = chunk_range(bit_groups_slices.len(), chunk, total);
                    let eq_off = group.terms + br.start;
                    for (&bits, &w) in bit_groups_slices[br.clone()]
                        .iter()
                        .zip(&eq[eq_off..eq_off + br.len()])
                    {
                        words[bits[0].right as usize] += weights[0] * w;
                        let w = weights[1] * w;
                        for product in bits {
                            words[product.left as usize] +=
                                w * batch.equations[product.equation as usize];
                        }
                    }
                }
            }
            for selected in &selections {
                let r = chunk_range(selected.row_count(), chunk, total);
                selected.project_range(r, &batch.equations, words);
            }
        };

        #[cfg(feature = "multicore")]
        {
            let threads = crate::multicore::current_num_threads();
            let total_work = self.groups.iter().map(|group| group.terms).sum::<usize>()
                + usize::from(deferred) * (relation.equations.len() + relation.bit_products.len())
                + bit_groups_slices.len()
                + selections.iter().map(|s| s.row_count()).sum::<usize>();
            if force_parallel
                || (cfg!(feature = "experimental-circuit")
                    && threads > 1
                    && n_slots >= 256
                    && total_work >= 4096)
            {
                #[derive(Default)]
                struct StripeBucket {
                    slots: Vec<u32>,
                    vals: Vec<Fp>,
                }

                // Partition slot updates into L2-hot power-of-two stripes (~128 KiB each)
                // so workers never allocate 12 x 5.85 MiB dense buffers (70 MiB mmap/TLB
                // shootdowns) and Phase 2 scatters directly into disjoint slices of ONE
                // `batch.words` allocation with zero dense merge over untouched slots.
                let stripe_size = n_slots.div_ceil(64).next_power_of_two().max(1024);
                let stripe_shift = stripe_size.trailing_zeros();
                let stripe_mask = stripe_size - 1;
                let num_stripes = n_slots.div_ceil(stripe_size);

                let num_workers = threads.clamp(2, 12);
                let num_chunks = num_workers * 4;
                let next_chunk = AtomicUsize::new(0);
                let neg_one = -Fp::ONE;

                let worker_buckets: Vec<Vec<StripeBucket>> = (0..num_workers)
                    .into_par_iter()
                    .map(|_| {
                        let mut buckets: Vec<StripeBucket> =
                            (0..num_stripes).map(|_| StripeBucket::default()).collect();
                        let push = |buckets: &mut [StripeBucket], slot: u32, val: Fp| {
                            let b = &mut buckets[(slot as usize) >> stripe_shift];
                            b.slots.push(slot);
                            b.vals.push(val);
                        };
                        let push_terms =
                            |buckets: &mut [StripeBucket], range: &Span, weight: Fp| {
                                for (slot, coeff) in relation.terms(range) {
                                    let delta = if coeff == Fp::ONE {
                                        weight
                                    } else if coeff == neg_one {
                                        -weight
                                    } else if coeff == Fp::ZERO {
                                        continue;
                                    } else {
                                        weight * coeff
                                    };
                                    push(buckets, slot, delta);
                                }
                            };
                        loop {
                            let c = next_chunk.fetch_add(1, Ordering::Relaxed);
                            if c >= num_chunks {
                                break;
                            }
                            if deferred {
                                let r = chunk_range(relation.equations.len(), c, num_chunks);
                                for (equation, &weight) in relation.equations[r.clone()]
                                    .iter()
                                    .zip(&batch.equations[r])
                                {
                                    push_terms(&mut buckets, &equation.linear, weight);
                                }
                                let bp_r = chunk_range(relation.bit_products.len(), c, num_chunks);
                                for product in &relation.bit_products[bp_r] {
                                    push(
                                        &mut buckets,
                                        product.output,
                                        -batch.equations[product.equation as usize],
                                    );
                                }
                            }
                            for (group, weights) in self.groups.iter().zip(&group_weights) {
                                let r = chunk_range(group.terms, c, num_chunks);
                                let run = group
                                    .run
                                    .map(|run| relation.product_run(run).range(r.clone()));
                                for ((term, forms), &w) in
                                    run.iter().flat_map(|run| run.iter()).zip(&eq[r])
                                {
                                    let last = relation.scaled_coefficient(
                                        term.coefficient,
                                        w * batch.equations[term.equation as usize],
                                    );
                                    for (i, (form, &weight)) in forms.zip(weights).enumerate() {
                                        let coefficient =
                                            weight * if i + 1 == group.degree { last } else { w };
                                        push_terms(&mut buckets, &form, coefficient);
                                    }
                                }
                                if group.bit_groups != 0 {
                                    let br = chunk_range(bit_groups_slices.len(), c, num_chunks);
                                    let eq_off = group.terms + br.start;
                                    for (&bits, &w) in bit_groups_slices[br.clone()]
                                        .iter()
                                        .zip(&eq[eq_off..eq_off + br.len()])
                                    {
                                        push(&mut buckets, bits[0].right, weights[0] * w);
                                        let w = weights[1] * w;
                                        for product in bits {
                                            push(
                                                &mut buckets,
                                                product.left,
                                                w * batch.equations[product.equation as usize],
                                            );
                                        }
                                    }
                                }
                            }
                            for selected in &selections {
                                let r = chunk_range(selected.row_count(), c, num_chunks);
                                selected.project_range_with(r, &batch.equations, |slot, delta| {
                                    push(&mut buckets, slot, delta);
                                });
                            }
                        }
                        buckets
                    })
                    .collect();

                if deferred {
                    batch.words = vec![Fp::ZERO; n_slots];
                    batch.deferred = false;
                }
                batch
                    .words
                    .par_chunks_mut(stripe_size)
                    .enumerate()
                    .for_each(|(s, stripe_words)| {
                        for worker in &worker_buckets {
                            let b = &worker[s];
                            for (&slot, &val) in b.slots.iter().zip(&b.vals) {
                                stripe_words[(slot as usize) & stripe_mask] += val;
                            }
                        }
                    });
                worker_buckets.into_par_iter().for_each(drop);
                return;
            }
        }

        if deferred {
            batch.words = vec![Fp::ZERO; n_slots];
            batch.deferred = false;
        }
        accumulate_chunk(&mut batch.words, 0, 1);
    }

    fn degrees(&self) -> impl Iterator<Item = usize> + '_ {
        self.groups
            .iter()
            .map(|group| group.degree)
            .chain(core::iter::repeat_n(3, self.selections))
    }
}

/// Add the coefficients of sum_i product_j (a_ji + (b_ji-a_ji) X).
/// Each factor is zero padded on the same Boolean cube.
fn add_coefficients(tables: &[Vec<Fp>], coefficients: &mut [Fp]) {
    if let [a, b] = tables {
        let [c0, c2] = dot_round(a, b);
        coefficients[0] += c0;
        coefficients[1] += c2;
        return;
    }
    #[cfg(feature = "multicore")]
    if tables[0].len() >= 4096
        && cfg!(feature = "experimental-circuit")
        && crate::multicore::current_num_threads() > 1
    {
        let len = tables[0].len();
        let chunk = (len.div_ceil(12).max(2048) + 1) & !1;
        let deg = tables.len();
        let total = (0..len.div_ceil(chunk))
            .into_par_iter()
            .map(|chunk_idx| {
                let start = chunk_idx * chunk;
                let end = (start + chunk).min(len);
                let mut poly = vec![Fp::ZERO; deg + 1];
                let mut local = vec![Fp::ZERO; deg];
                for i in (start..end).step_by(2) {
                    let a = tables[0][i];
                    poly[0] = a;
                    poly[1] = tables[0].get(i + 1).copied().unwrap_or(Fp::ZERO) - a;
                    for (degree, table) in tables.iter().enumerate().skip(1) {
                        let a = table[i];
                        let delta = table.get(i + 1).copied().unwrap_or(Fp::ZERO) - a;
                        poly[degree + 1] = poly[degree] * delta;
                        for k in (1..=degree).rev() {
                            poly[k] = poly[k] * a + poly[k - 1] * delta;
                        }
                        poly[0] *= a;
                    }
                    local[0] += poly[0];
                    for (sum, c) in local[1..].iter_mut().zip(&poly[2..]) {
                        *sum += c;
                    }
                }
                local
            })
            .reduce(
                || vec![Fp::ZERO; deg],
                |mut a, b| {
                    for (x, y) in a.iter_mut().zip(b) {
                        *x += y;
                    }
                    a
                },
            );
        for (dst, src) in coefficients.iter_mut().zip(total) {
            *dst += src;
        }
        return;
    }
    let mut poly = vec![Fp::ZERO; tables.len() + 1];
    for i in (0..tables[0].len()).step_by(2) {
        let a = tables[0][i];
        poly[0] = a;
        poly[1] = tables[0].get(i + 1).copied().unwrap_or(Fp::ZERO) - a;
        for (degree, table) in tables.iter().enumerate().skip(1) {
            let a = table[i];
            let delta = table.get(i + 1).copied().unwrap_or(Fp::ZERO) - a;
            poly[degree + 1] = poly[degree] * delta;
            for k in (1..=degree).rev() {
                poly[k] = poly[k] * a + poly[k - 1] * delta;
            }
            poly[0] *= a;
        }
        coefficients[0] += poly[0];
        for (sum, c) in coefficients[1..].iter_mut().zip(&poly[2..]) {
            *sum += c;
        }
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

    #[test]
    fn deferred_and_parallel_project_factors_match_eager_serial() {
        use halo2_proofs::{
            circuit::{Layouter, SimpleFloorPlanner, Value},
            plonk::{Advice, Circuit, Column, ConstraintSystem, Error, Instance, Selector},
            poly::Rotation,
        };

        use crate::{
            BinaryCircuit, InstanceShape, InstanceValue, OpeningProfile,
            proof::{HinokiKey, reductions::sumcheck::sample},
            transcript::Blake2sTranscript,
        };

        #[derive(Clone)]
        struct DeferredBatchCircuit;

        #[derive(Clone)]
        struct DeferredBatchConfig {
            a: Column<Advice>,
            b: Column<Advice>,
            c: Column<Advice>,
            bit: Column<Advice>,
            pub_col: Column<Instance>,
            sel: Selector,
        }

        impl Circuit<Fp> for DeferredBatchCircuit {
            type Config = DeferredBatchConfig;
            type FloorPlanner = SimpleFloorPlanner;

            fn without_witnesses(&self) -> Self {
                Self
            }

            fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
                let a = meta.advice_column();
                let b = meta.advice_column();
                let c = meta.advice_column();
                let bit = meta.advice_column();
                let pub_col = meta.instance_column();
                let sel = meta.selector();
                meta.enable_equality(c);
                meta.enable_equality(pub_col);
                meta.create_gate("mul and bit", |meta| {
                    let s = meta.query_selector(sel);
                    let a = meta.query_advice(a, Rotation::cur());
                    let b = meta.query_advice(b, Rotation::cur());
                    let c = meta.query_advice(c, Rotation::cur());
                    let bit = meta.query_advice(bit, Rotation::cur());
                    let one = halo2_proofs::plonk::Expression::Constant(Fp::ONE);
                    vec![
                        s.clone() * (a.clone() * b - c),
                        s.clone() * bit.clone() * (bit.clone() - one),
                        s * (bit * a),
                    ]
                });
                DeferredBatchConfig {
                    a,
                    b,
                    c,
                    bit,
                    pub_col,
                    sel,
                }
            }

            fn synthesize(
                &self,
                config: Self::Config,
                mut layouter: impl Layouter<Fp>,
            ) -> Result<(), Error> {
                let cell = layouter.assign_region(
                    || "rows",
                    |mut region| {
                        let mut out = None;
                        for i in 0..16u64 {
                            config.sel.enable(&mut region, i as usize)?;
                            let av = Fp::from(i + 2);
                            let bv = Fp::from(3 * i + 5);
                            region.assign_advice(
                                || "a",
                                config.a,
                                i as usize,
                                || Value::known(av),
                            )?;
                            region.assign_advice(
                                || "b",
                                config.b,
                                i as usize,
                                || Value::known(bv),
                            )?;
                            let c = region.assign_advice(
                                || "c",
                                config.c,
                                i as usize,
                                || Value::known(av * bv),
                            )?;
                            region.assign_advice(
                                || "bit",
                                config.bit,
                                i as usize,
                                || Value::known(Fp::ZERO),
                            )?;
                            if i == 0 {
                                out = Some(c);
                            }
                        }
                        Ok(out.unwrap())
                    },
                )?;
                layouter.constrain_instance(cell.cell(), config.pub_col, 0)
            }
        }

        let profile = OpeningProfile {
            ladder: "beep-mask-pallas-compact:4-6",
            row_log: Some(15),
            recursive_k: 4,
            query_grinding: 0,
            final_log: 5,
        };
        let key = HinokiKey::from_circuit_with_separated_binary(
            6,
            &DeferredBatchCircuit,
            b"deferred batch test",
            InstanceShape::new([[InstanceValue::Field]]),
            BinaryCircuit::default(),
            profile,
        )
        .unwrap();
        let instance_vals = [Fp::from(10)];
        let instance: &[&[Fp]] = &[&instance_vals[..]];
        let gates = Layout::new(&key.relation);

        let mut t_point = Blake2sTranscript::with_domain("point");
        let point: Vec<Fp> = (0..gates.rounds).map(|_| sample(&mut t_point)).collect();
        let eta = sample(&mut t_point);

        let run = |deferred: bool, force_parallel: bool| {
            let mut t = Blake2sTranscript::with_domain("batch");
            let mut batch = if deferred {
                key.batch_deferred(instance, &mut t)
            } else {
                key.batch(instance, &mut t)
            };
            let mut projected = Vec::new();
            gates.project_factors_inner(
                &key.relation,
                &point,
                eta,
                &mut batch,
                |i, w| projected.push((i, w)),
                force_parallel,
            );
            (batch.constant, batch.words, projected)
        };

        let expected = run(false, false);
        assert_eq!(run(true, false), expected, "deferred serial");
        assert_eq!(run(false, true), expected, "eager parallel");
        assert_eq!(run(true, true), expected, "deferred parallel");
    }
}
