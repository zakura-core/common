//! A single Pallas sumcheck for batches of products of affine forms.
//! Grouping terms by degree avoids evaluating padded factors for the
//! quadratic terms.

mod lookup_selection;

use alloc::{vec, vec::Vec};
use core::ops::Range;

use ff::Field;
use pasta_curves::{deferred::DeferredField, pallas::Base as Fp};

use super::super::Batch;

use super::{
    masked_pallas::{Affine, Exchange},
    sumcheck::{arity, fold},
};
use crate::circuit::relation::{BitProduct, Product, ProductRun, Relation, SELECTION_LOG};
#[cfg(feature = "multicore")]
use crate::circuit::relation::{bucket_shift, reduce_buckets, with_scatter_buckets};
#[cfg(feature = "multicore")]
use crate::multicore::{current_num_threads, prelude::*};

#[cfg(feature = "multicore")]
#[derive(Default)]
struct ProverBufferPool {
    gates: Vec<Vec<Vec<Fp>>>,
    scratch: Vec<Vec<Vec<Fp>>>,
    sel_high: Vec<Vec<[Fp; 1 << SELECTION_LOG]>>,
    eq: Vec<Fp>,
}

#[cfg(feature = "multicore")]
std::thread_local! {
    static PROVER_POOL: std::cell::RefCell<ProverBufferPool> =
        std::cell::RefCell::new(ProverBufferPool::default());
}

#[cfg(feature = "multicore")]
fn take_prover_pool() -> ProverBufferPool {
    if crate::lowmem::active() {
        return ProverBufferPool::default();
    }
    PROVER_POOL.with(|cell| {
        cell.try_borrow_mut()
            .map(|mut p| ProverBufferPool {
                gates: core::mem::take(&mut p.gates),
                scratch: core::mem::take(&mut p.scratch),
                sel_high: core::mem::take(&mut p.sel_high),
                eq: Vec::new(),
            })
            .unwrap_or_default()
    })
}

#[cfg(feature = "multicore")]
fn return_prover_pool(pool: ProverBufferPool) {
    if crate::lowmem::active() {
        return;
    }
    PROVER_POOL.with(|cell| {
        if let Ok(mut slot) = cell.try_borrow_mut() {
            slot.gates = pool.gates;
            slot.scratch = pool.scratch;
            slot.sel_high = pool.sel_high;
        }
    });
}

#[cfg(feature = "multicore")]
fn with_project_eq<R>(len: usize, f: impl FnOnce(&mut [Fp]) -> R) -> R {
    if crate::lowmem::active() {
        let mut buf = vec![Fp::ZERO; len];
        return f(&mut buf);
    }
    PROVER_POOL.with(|cell| {
        if let Ok(mut pool) = cell.try_borrow_mut() {
            if pool.eq.len() < len {
                pool.eq.resize(len, Fp::ZERO);
            }
            f(&mut pool.eq[..len])
        } else {
            let mut buf = vec![Fp::ZERO; len];
            f(&mut buf)
        }
    })
}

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

#[inline]
fn fill_eq_prefix(point: &[Fp], out: &mut [Fp], seed: Fp) {
    let len = out.len();
    if len == 0 {
        return;
    }
    let (low, high) = point.split_at(arity(len));
    out[0] = high.iter().fold(seed, |w, &x| w * (Fp::ONE - x));
    for (i, &x) in low.iter().enumerate() {
        let half = 1 << i;
        let (left, right) = out[..len.min(2 * half)].split_at_mut(half);
        for (a, b) in left.iter_mut().zip(right.iter_mut()) {
            *b = *a * x;
            *a -= *b;
        }
        if right.len() < half {
            let one_minus_x = Fp::ONE - x;
            for a in &mut left[right.len()..] {
                *a *= one_minus_x;
            }
        }
    }
}

/// Fill `out` with the first `out.len()` entries of `eq_table(point)` scaled by
/// `scale`, in the same order.
///
/// Uses an L1-cache-blocked tensor split for `len > 1024` on both single-core
/// and multicore: expanding the high bits first avoids multiplying omitted
/// tail entries in the final doubling round (saving up to 37% of multiplications
/// on non-power-of-two lengths) and keeps every 512-element chunk in L1D cache.
pub(in crate::proof) fn product_weights_scaled_into(point: &[Fp], out: &mut [Fp], scale: Fp) {
    let len = out.len();
    if len == 0 {
        return;
    }
    let k = arity(len);
    let (low, high) = point.split_at(k);
    let root = high.iter().fold(scale, |w, &x| w * (Fp::ONE - x));
    if k >= 11 {
        let lo_bits = 9usize;
        let chunk = 1usize << lo_bits;
        let n_chunks = len.div_ceil(chunk);
        let mut hi_weights = vec![Fp::ZERO; n_chunks];
        fill_eq_prefix(&low[lo_bits..], &mut hi_weights, root);
        let lo_point = &low[..lo_bits];
        #[cfg(feature = "multicore")]
        if current_num_threads() > 1 {
            out.par_chunks_mut(chunk)
                .zip(hi_weights.par_iter())
                .for_each(|(chunk_out, &seed)| {
                    fill_eq_prefix(lo_point, chunk_out, seed);
                });
            return;
        }
        for (chunk_out, &seed) in out.chunks_mut(chunk).zip(&hi_weights) {
            fill_eq_prefix(lo_point, chunk_out, seed);
        }
        return;
    }
    fill_eq_prefix(low, out, root);
}

/// Lookup selections can require more rounds than the product groups.
/// Build the first `len` entries of `eq_table(point)` scaled by `scale`,
/// in the same order.
pub(in crate::proof) fn product_weights_scaled(point: &[Fp], len: usize, scale: Fp) -> Vec<Fp> {
    if len == 0 {
        return Vec::new();
    }
    let mut weights = vec![Fp::ZERO; len];
    product_weights_scaled_into(point, &mut weights, scale);
    weights
}

/// Build the first `len` entries of `eq_table(point)` in the same order.
pub(in crate::proof) fn product_weights(point: &[Fp], len: usize) -> Vec<Fp> {
    product_weights_scaled(point, len, Fp::ONE)
}

struct ProverTables {
    gates: Vec<Vec<Vec<Fp>>>,
    /// Active length of each gate group (backing `Vec`s stay full-length so
    /// pooled buffers never re-zero on reuse).
    gate_lens: Vec<usize>,
    #[cfg(feature = "multicore")]
    scratch: Vec<Vec<Vec<Fp>>>,
    selections: Vec<lookup_selection::Prover>,
}

impl ProverTables {
    #[cfg(feature = "multicore")]
    fn work_estimate(&self) -> usize {
        let gate_work: usize = self
            .gates
            .iter()
            .zip(&self.gate_lens)
            .map(|(group, &len)| len * group.len())
            .sum();
        let sel_work: usize = self
            .selections
            .iter()
            .map(|sel| {
                let r = sel.round();
                if r < SELECTION_LOG {
                    sel.queries() << (SELECTION_LOG - r)
                } else {
                    sel.queries() * 3
                }
            })
            .sum();
        gate_work + sel_work
    }

    fn coefficients(&self, degree: usize) -> Vec<Fp> {
        #[cfg(feature = "multicore")]
        if current_num_threads() > 1 && self.work_estimate() >= (1 << 12) {
            return self.coefficients_parallel(degree);
        }
        let mut coefficients = vec![Fp::ZERO; degree];
        for (group, &len) in self.gates.iter().zip(&self.gate_lens) {
            add_piece_coefficients(group, 0..len, &mut coefficients);
        }
        for selection in &self.selections {
            selection.add_coefficients(&mut coefficients);
        }
        coefficients
    }

    #[cfg(feature = "multicore")]
    fn coefficients_parallel(&self, degree: usize) -> Vec<Fp> {
        enum Job<'a> {
            Gate(&'a [Vec<Fp>], Range<usize>),
            SelIndex(&'a lookup_selection::Prover, Range<usize>),
            SelDense(&'a lookup_selection::Prover),
        }
        let workers = current_num_threads();
        let mut jobs = Vec::new();
        for (group, &len) in self.gates.iter().zip(&self.gate_lens) {
            if len == 0 {
                continue;
            }
            // Keep piece start even; smaller pieces for higher degree.
            let target = (2048 / group.len().max(1)).max(256) & !1;
            let piece = (len.div_ceil(workers).max(target) + 1) & !1;
            let mut start = 0;
            while start < len {
                let end = (start + piece).min(len);
                jobs.push(Job::Gate(group, start..end));
                start = end;
            }
        }
        for sel in &self.selections {
            if sel.round() < SELECTION_LOG {
                let q = sel.queries();
                let min_chunk = (2048usize >> (SELECTION_LOG - sel.round())).max(32);
                let piece = q.div_ceil(workers).max(min_chunk);
                let mut start = 0;
                while start < q {
                    let end = (start + piece).min(q);
                    jobs.push(Job::SelIndex(sel, start..end));
                    start = end;
                }
            } else {
                jobs.push(Job::SelDense(sel));
            }
        }
        if degree <= 8 {
            let sum = jobs
                .into_par_iter()
                .map(|job| {
                    let mut local = [Fp::ZERO; 8];
                    match job {
                        Job::Gate(group, range) => {
                            add_piece_coefficients(group, range, &mut local[..degree])
                        }
                        Job::SelIndex(sel, range) => {
                            let [c0, c1] = sel.add_index_range(range);
                            local[0] += c0;
                            local[1] += c1;
                        }
                        Job::SelDense(sel) => sel.add_coefficients(&mut local[..degree]),
                    }
                    local
                })
                .reduce(
                    || [Fp::ZERO; 8],
                    |mut acc, piece| {
                        for k in 0..degree {
                            acc[k] += piece[k];
                        }
                        acc
                    },
                );
            return sum[..degree].to_vec();
        }
        jobs.into_par_iter()
            .map(|job| {
                let mut local = vec![Fp::ZERO; degree];
                match job {
                    Job::Gate(group, range) => add_piece_coefficients(group, range, &mut local),
                    Job::SelIndex(sel, range) => {
                        let [c0, c1] = sel.add_index_range(range);
                        local[0] += c0;
                        local[1] += c1;
                    }
                    Job::SelDense(sel) => sel.add_coefficients(&mut local),
                }
                local
            })
            .reduce(
                || vec![Fp::ZERO; degree],
                |mut acc, piece| {
                    for (a, b) in acc.iter_mut().zip(piece) {
                        *a += b;
                    }
                    acc
                },
            )
    }

    /// Fold all tables at `at` and simultaneously compute the next round's
    /// sumcheck coefficients while folded values are hot in registers.
    fn fold_and_coefficients(&mut self, at: Fp, degree: usize) -> Vec<Fp> {
        #[cfg(feature = "multicore")]
        if current_num_threads() > 1 && self.work_estimate() >= 6144 {
            return self.fold_and_coefficients_parallel(at, degree);
        }
        let mut coefficients = vec![Fp::ZERO; degree];
        for (group, len) in self.gates.iter_mut().zip(&mut self.gate_lens) {
            *len = fold_and_add_in_place(group, *len, at, &mut coefficients);
        }
        for selection in &mut self.selections {
            selection.fold_and_add(at, &mut coefficients);
        }
        coefficients
    }

    #[cfg(feature = "multicore")]
    fn fold_and_coefficients_parallel(&mut self, at: Fp, degree: usize) -> Vec<Fp> {
        enum Job<'a> {
            Gate {
                src: &'a [Vec<Fp>],
                src_len: usize,
                dst: Vec<&'a mut [Fp]>,
                pair_start: usize,
            },
            SelIndexFold {
                high_rows: &'a mut [[Fp; 1 << SELECTION_LOG]],
                factors: &'a mut [Fp],
                prefix: &'a mut [Fp],
                addresses: &'a [[Fp; 6]],
                round: usize,
            },
            SelDense(&'a lookup_selection::Prover),
        }

        // Selections exiting the index rounds (or already dense) fold before
        // the parallel coefficient pass. Selections staying inside the index
        // rounds fuse their per-query fold + select_pair into the same dispatch.
        let mut index_sel_indices = Vec::new();
        for (idx, sel) in self.selections.iter_mut().enumerate() {
            if sel.round() + 1 < SELECTION_LOG {
                index_sel_indices.push(idx);
            } else {
                sel.fold(at);
            }
        }

        // Ensure double-buffer scratch is at least `next` long for each group
        // without ever shrinking (so pooled capacity never re-zeroes on reuse).
        if self.scratch.len() < self.gates.len() {
            self.scratch.resize_with(self.gates.len(), Vec::new);
        }
        self.scratch.truncate(self.gates.len());
        for ((group, &src_len), scratch_group) in self
            .gates
            .iter()
            .zip(&self.gate_lens)
            .zip(&mut self.scratch)
        {
            let next = src_len.div_ceil(2);
            if scratch_group.len() < group.len() {
                scratch_group.resize_with(group.len(), Vec::new);
            }
            scratch_group.truncate(group.len());
            for buf in scratch_group {
                if buf.len() < next {
                    buf.resize(next, Fp::ZERO);
                }
            }
        }

        let workers = current_num_threads();
        let mut jobs: Vec<Job<'_>> = Vec::new();
        for ((src_group, &src_len), dst_group) in self
            .gates
            .iter()
            .zip(&self.gate_lens)
            .zip(&mut self.scratch)
        {
            let next = src_len.div_ceil(2);
            if next == 0 {
                continue;
            }
            let total_pairs = next.div_ceil(2);
            let target_pairs = (1024 / src_group.len().max(1)).max(128);
            let pairs_per_chunk = total_pairs.div_ceil(workers).max(target_pairs);
            let elem_chunk = pairs_per_chunk * 2;
            let mut iters: Vec<_> = dst_group
                .iter_mut()
                .map(|col| col[..next].chunks_mut(elem_chunk))
                .collect();
            let mut pair_start = 0;
            while pair_start < total_pairs {
                let dst: Vec<_> = iters
                    .iter_mut()
                    .map(|it| it.next().expect("chunk for each factor"))
                    .collect();
                let chunk_pairs = dst[0].len().div_ceil(2);
                jobs.push(Job::Gate {
                    src: src_group,
                    src_len,
                    dst,
                    pair_start,
                });
                pair_start += chunk_pairs;
            }
        }
        for sel in &mut self.selections {
            if sel.round() + 1 < SELECTION_LOG {
                let q = sel.queries();
                let min_chunk = (2048usize >> (SELECTION_LOG - sel.round())).max(32);
                let piece = q.div_ceil(workers).max(min_chunk);
                let (high_rows, factors, prefix, addresses, round) = sel.split_for_index_fold_mut();
                for (((hr, f), p), addr) in high_rows
                    .chunks_mut(piece)
                    .zip(factors.chunks_mut(piece))
                    .zip(prefix.chunks_mut(piece))
                    .zip(addresses.chunks(piece))
                {
                    jobs.push(Job::SelIndexFold {
                        high_rows: hr,
                        factors: f,
                        prefix: p,
                        addresses: addr,
                        round,
                    });
                }
            } else {
                jobs.push(Job::SelDense(sel));
            }
        }

        let coefficients = if degree <= 8 {
            let sum = jobs
                .into_par_iter()
                .map(|job| {
                    let mut local = [Fp::ZERO; 8];
                    match job {
                        Job::Gate {
                            src,
                            src_len,
                            mut dst,
                            pair_start,
                        } => {
                            fold_and_add_into_chunk(
                                src,
                                src_len,
                                &mut dst,
                                pair_start,
                                at,
                                &mut local[..degree],
                            );
                        }
                        Job::SelIndexFold {
                            high_rows,
                            factors,
                            prefix,
                            addresses,
                            round,
                        } => {
                            let [c0, c1] = lookup_selection::Prover::fold_and_add_index_chunk(
                                high_rows, factors, prefix, addresses, round, at,
                            );
                            local[0] += c0;
                            local[1] += c1;
                        }
                        Job::SelDense(sel) => sel.add_coefficients(&mut local[..degree]),
                    }
                    local
                })
                .reduce(
                    || [Fp::ZERO; 8],
                    |mut acc, piece| {
                        for k in 0..degree {
                            acc[k] += piece[k];
                        }
                        acc
                    },
                );
            sum[..degree].to_vec()
        } else {
            jobs.into_par_iter()
                .map(|job| {
                    let mut local = vec![Fp::ZERO; degree];
                    match job {
                        Job::Gate {
                            src,
                            src_len,
                            mut dst,
                            pair_start,
                        } => {
                            fold_and_add_into_chunk(
                                src, src_len, &mut dst, pair_start, at, &mut local,
                            );
                        }
                        Job::SelIndexFold {
                            high_rows,
                            factors,
                            prefix,
                            addresses,
                            round,
                        } => {
                            let [c0, c1] = lookup_selection::Prover::fold_and_add_index_chunk(
                                high_rows, factors, prefix, addresses, round, at,
                            );
                            local[0] += c0;
                            local[1] += c1;
                        }
                        Job::SelDense(sel) => sel.add_coefficients(&mut local),
                    }
                    local
                })
                .reduce(
                    || vec![Fp::ZERO; degree],
                    |mut acc, piece| {
                        for (a, b) in acc.iter_mut().zip(piece) {
                            *a += b;
                        }
                        acc
                    },
                )
        };

        for idx in index_sel_indices {
            self.selections[idx].advance_round();
        }
        for len in &mut self.gate_lens {
            *len = len.div_ceil(2);
        }
        core::mem::swap(&mut self.gates, &mut self.scratch);
        coefficients
    }

    fn fold(&mut self, at: Fp) {
        for (group, len) in self.gates.iter_mut().zip(&mut self.gate_lens) {
            let keep = len.div_ceil(2);
            for table in group {
                for i in 0..keep {
                    let a = table[2 * i];
                    let b = if 2 * i + 1 < *len {
                        table[2 * i + 1]
                    } else {
                        Fp::ZERO
                    };
                    table[i] = a + at * (b - a);
                }
            }
            *len = keep;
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

    #[cfg(feature = "multicore")]
    fn fill_product_tables(
        run: ProductRun<'_>,
        relation: &Relation,
        batch: &Batch,
        witness: &[Fp],
        output: &mut [&mut [Fp]],
    ) {
        let last_col = run.degree - 1;
        for (row, (term, mut forms)) in run.iter().enumerate() {
            let weight = relation
                .scaled_coefficient(term.coefficient, batch.equations[term.equation as usize]);
            for col in output[..last_col].iter_mut() {
                let form = forms.next().expect("factor form");
                col[row] = relation.evaluate_form(&form, witness);
            }
            let last_form = forms.next().expect("last factor form");
            output[last_col][row] = relation.evaluate_form(&last_form, witness) * weight;
        }
    }

    fn fill_product_tables_push(
        run: ProductRun<'_>,
        relation: &Relation,
        batch: &Batch,
        witness: &[Fp],
        factors: &mut [Vec<Fp>],
    ) {
        let last_col = run.degree - 1;
        for (term, mut forms) in run.iter() {
            let weight = relation
                .scaled_coefficient(term.coefficient, batch.equations[term.equation as usize]);
            for col in factors[..last_col].iter_mut() {
                let form = forms.next().expect("factor form");
                col.push(relation.evaluate_form(&form, witness));
            }
            let last_form = forms.next().expect("last factor form");
            factors[last_col].push(relation.evaluate_form(&last_form, witness) * weight);
        }
    }

    fn tables(&self, relation: &Relation, batch: &Batch, witness: &[Fp]) -> ProverTables {
        #[cfg(feature = "multicore")]
        {
            let workers = current_num_threads();
            let total_work: usize = self
                .groups
                .iter()
                .map(|g| (g.terms + g.bit_groups) * g.degree)
                .sum::<usize>()
                + relation
                    .selections
                    .iter()
                    .map(|s| s.rows.len() << SELECTION_LOG)
                    .sum::<usize>();
            if workers > 1 && total_work >= (1 << 12) {
                enum InitJob<'a> {
                    Run(ProductRun<'a>, Vec<&'a mut [Fp]>),
                    Bits(&'a [&'a [BitProduct]], &'a mut [Fp], &'a mut [Fp]),
                    Sel(
                        &'a [[Fp; 16]],
                        &'a [[Fp; 4]],
                        &'a mut [[Fp; 1 << SELECTION_LOG]],
                    ),
                }
                let mut pool = take_prover_pool();
                let mut gates = core::mem::take(&mut pool.gates);
                if gates.len() < self.groups.len() {
                    gates.resize_with(self.groups.len(), Vec::new);
                }
                gates.truncate(self.groups.len());
                for (group, factors) in self.groups.iter().zip(&mut gates) {
                    let len = group.terms + group.bit_groups;
                    if factors.len() < group.degree {
                        factors.resize_with(group.degree, Vec::new);
                    }
                    factors.truncate(group.degree);
                    for col in factors {
                        if col.len() < len {
                            col.resize(len, Fp::ZERO);
                        }
                    }
                }
                let gate_lens: Vec<usize> =
                    self.groups.iter().map(|g| g.terms + g.bit_groups).collect();
                let bit_groups_vec: Vec<&[BitProduct]> =
                    if self.groups.iter().any(|g| g.bit_groups != 0) {
                        bit_product_groups(&relation.bit_products).collect()
                    } else {
                        Vec::new()
                    };
                let mut pooled_sel_high = core::mem::take(&mut pool.sel_high).into_iter();
                let mut selections = Vec::with_capacity(relation.selections.len());
                let mut sel_coeffs = Vec::with_capacity(relation.selections.len());
                let mut sel_bits = Vec::with_capacity(relation.selections.len());
                for selected in &relation.selections {
                    let reused_high = pooled_sel_high.next().unwrap_or_default();
                    let (prover, coeffs, bits) = lookup_selection::Prover::prepare_with_high(
                        selected,
                        batch,
                        witness,
                        reused_high,
                    );
                    selections.push(prover);
                    sel_coeffs.push(coeffs);
                    sel_bits.push(bits);
                }

                let mut jobs: Vec<InitJob<'_>> = Vec::new();
                for (group, factors) in self.groups.iter().zip(&mut gates) {
                    let mut run_cols = Vec::with_capacity(group.degree);
                    let mut bit_cols = Vec::new();
                    for (col_idx, col) in factors.iter_mut().enumerate() {
                        let (run_part, rest) =
                            col[..group.terms + group.bit_groups].split_at_mut(group.terms);
                        run_cols.push(run_part);
                        if group.bit_groups != 0 && col_idx < 2 {
                            bit_cols.push(rest);
                        }
                    }
                    if let Some(run) = group.run.map(|run| relation.product_run(run))
                        && run.len() > 0
                    {
                        let piece_len = run.len().div_ceil(workers).max(256);
                        let mut iters: Vec<_> = run_cols
                            .into_iter()
                            .map(|c| c.chunks_mut(piece_len))
                            .collect();
                        for piece in run.pieces(piece_len) {
                            let out: Vec<_> = iters
                                .iter_mut()
                                .map(|it| it.next().expect("slice per piece"))
                                .collect();
                            jobs.push(InitJob::Run(piece, out));
                        }
                    }
                    if group.bit_groups != 0 {
                        let mut bit_iter = bit_cols.into_iter();
                        let b0 = bit_iter.next().expect("bit right column");
                        let b1 = bit_iter.next().expect("bit left column");
                        let chunk = group.bit_groups.div_ceil(workers).max(128);
                        for ((gs, o0), o1) in bit_groups_vec
                            .chunks(chunk)
                            .zip(b0.chunks_mut(chunk))
                            .zip(b1.chunks_mut(chunk))
                        {
                            jobs.push(InitJob::Bits(gs, o0, o1));
                        }
                    }
                }
                for ((prover, coeffs), bits) in
                    selections.iter_mut().zip(&sel_coeffs).zip(&sel_bits)
                {
                    let q = bits.len();
                    if q > 0 {
                        let chunk = q.div_ceil(workers).max(16);
                        for (b_chunk, hr_chunk) in bits
                            .chunks(chunk)
                            .zip(prover.high_rows_mut().chunks_mut(chunk))
                        {
                            jobs.push(InitJob::Sel(coeffs, b_chunk, hr_chunk));
                        }
                    }
                }
                jobs.into_par_iter().for_each(|job| match job {
                    InitJob::Run(piece, mut out) => {
                        Self::fill_product_tables(piece, relation, batch, witness, &mut out);
                    }
                    InitJob::Bits(gs, o0, o1) => {
                        for ((bits, s0), s1) in gs.iter().zip(o0).zip(o1) {
                            *s0 = witness[bits[0].right as usize];
                            *s1 = weighted_bit_sum(bits, &batch.equations, witness);
                        }
                    }
                    InitJob::Sel(coeffs, bits, high_rows) => {
                        lookup_selection::Prover::fill_high_slice(coeffs, bits, high_rows);
                    }
                });
                return ProverTables {
                    gates,
                    gate_lens,
                    scratch: pool.scratch,
                    selections,
                };
            }
        }
        let gates: Vec<Vec<Vec<Fp>>> = self
            .groups
            .iter()
            .map(|group| {
                let mut factors: Vec<_> = (0..group.degree)
                    .map(|_| Vec::with_capacity(group.terms + group.bit_groups))
                    .collect();
                if let Some(run) = group.run.map(|run| relation.product_run(run)) {
                    Self::fill_product_tables_push(run, relation, batch, witness, &mut factors);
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
        let gate_lens: Vec<usize> = gates
            .iter()
            .map(|g| g.first().map_or(0, Vec::len))
            .collect();
        ProverTables {
            gates,
            gate_lens,
            #[cfg(feature = "multicore")]
            scratch: Vec::new(),
            selections,
        }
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

        let mut next_coefficients = if self.rounds > 0 {
            tables.as_ref().map(|t| t.coefficients(self.degree))
        } else {
            None
        };

        for round in 0..self.rounds {
            let coefficients = next_coefficients.take();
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
                if round + 1 < self.rounds {
                    next_coefficients = Some(tables.fold_and_coefficients(at, self.degree));
                } else {
                    tables.fold(at);
                }
            }
        }

        let values = tables.as_ref().map(ProverTables::values);
        #[cfg(feature = "multicore")]
        if let Some(mut tables) = tables {
            let sel_high = tables
                .selections
                .iter_mut()
                .map(lookup_selection::Prover::take_high_rows)
                .collect();
            return_prover_pool(ProverBufferPool {
                gates: tables.gates,
                scratch: tables.scratch,
                sel_high,
                eq: Vec::new(),
            });
        }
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
        let eq_len = product_terms(&self.groups);
        let mut next = 0;
        let mut power = Fp::ONE;
        let mut rel_power = Fp::ONE;
        let group_rel_weights: Vec<Vec<Fp>> = self
            .groups
            .iter()
            .map(|group| {
                let mut rel_weights = Vec::with_capacity(group.degree);
                for _ in 0..group.degree {
                    rel_weights.push(rel_power);
                    power *= eta;
                    rel_power = power;
                    project(next, power);
                    next += 1;
                }
                rel_weights
            })
            .collect();
        let selection_weights: Vec<[Fp; 3]> = relation
            .selections
            .iter()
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

        #[cfg(feature = "multicore")]
        if current_num_threads() > 1 && batch.words.len() >= (1 << 13) {
            with_project_eq(eq_len, |eq| {
                // Overlap building `eq` with preparing `RunWeights::last` tables,
                // selection projections, and bit-product group slices.
                let (_, (run_lasts, selections, bit_groups_vec)) = maybe_rayon::join(
                    || product_weights_scaled_into(point, eq, eta),
                    || {
                        let run_lasts: Vec<Option<Vec<Fp>>> = self
                            .groups
                            .iter()
                            .zip(&group_rel_weights)
                            .map(|(group, rel_weights)| {
                                group.run.map(|run_idx| {
                                    let run = relation.product_run(run_idx);
                                    RunWeights::build_last(
                                        run,
                                        relation,
                                        rel_weights[run.degree - 1],
                                    )
                                })
                            })
                            .collect();
                        let selections: Vec<_> = relation
                            .selections
                            .iter()
                            .zip(&selection_weights)
                            .map(|(selected, &weights)| {
                                lookup_selection::PreparedProjection::new(
                                    selected,
                                    point,
                                    weights,
                                    batch.coordinate_mix,
                                )
                            })
                            .collect();
                        let bit_groups_vec: Vec<&[BitProduct]> = if relation.bit_products.is_empty()
                        {
                            Vec::new()
                        } else {
                            bit_product_groups(&relation.bit_products).collect()
                        };
                        (run_lasts, selections, bit_groups_vec)
                    },
                );
                let groups: Vec<_> = self
                    .groups
                    .iter()
                    .zip(group_rel_weights)
                    .zip(run_lasts)
                    .map(|((group, rel_weights), last)| {
                        let run = group.run.map(|run| relation.product_run(run));
                        let (run_weights, bit_weights) =
                            eq[..group.terms + group.bit_groups].split_at(group.terms);
                        let bits = (group.bit_groups != 0).then_some((
                            rel_weights[0],
                            rel_weights[0] == Fp::ONE,
                            rel_weights[1],
                            bit_weights,
                        ));
                        let factors = run.zip(last).map(|(run, last)| {
                            let weights = RunWeights::from_last(run_weights, rel_weights, last);
                            (run, weights)
                        });
                        (factors, bits)
                    })
                    .collect();
                let equations = &batch.equations;
                let workers = current_num_threads();
                let (shift, num_buckets) = bucket_shift(batch.words.len(), workers);
                with_scatter_buckets(workers, num_buckets, |task_buckets| {
                    task_buckets
                        .par_iter_mut()
                        .enumerate()
                        .for_each(|(task, buckets)| {
                            let buckets = &mut buckets[..num_buckets];
                            let mut factor_buf = [Fp::ZERO; 8];
                            let mut wide_buf = Vec::new();
                            for (factors, bits) in &groups {
                                if let Some((run, weights)) = factors {
                                    let len = run.len();
                                    let chunk = len.div_ceil(workers);
                                    let start = (task * chunk).min(len);
                                    let end = (start + chunk).min(len);
                                    if start < end {
                                        let sub = run.slice(start..end);
                                        let eq_slice = &weights.eq[start..end];
                                        let buf: &mut [Fp] = if run.degree <= factor_buf.len() {
                                            &mut factor_buf[..run.degree]
                                        } else {
                                            wide_buf.resize(run.degree, Fp::ZERO);
                                            &mut wide_buf[..run.degree]
                                        };
                                        for ((term, forms), &w) in sub.iter().zip(eq_slice) {
                                            weights.fill(term, w, equations, buf);
                                            for (form, &weight) in forms.zip(buf.iter()) {
                                                relation.push_scaled_terms_bucketed(
                                                    buckets, shift, &form, weight,
                                                );
                                            }
                                        }
                                    }
                                }
                                if let Some((right, right_is_one, left, bit_weights)) = bits {
                                    let len = bit_groups_vec.len();
                                    let chunk = len.div_ceil(workers);
                                    let start = (task * chunk).min(len);
                                    let end = (start + chunk).min(len);
                                    for (&bits, &w) in bit_groups_vec[start..end]
                                        .iter()
                                        .zip(&bit_weights[start..end])
                                    {
                                        let r_slot = bits[0].right;
                                        let r_val = if *right_is_one { w } else { *right * w };
                                        buckets[(r_slot >> shift) as usize].push((r_slot, r_val));
                                        let scaled = *left * w;
                                        for product in bits {
                                            let l_slot = product.left;
                                            buckets[(l_slot >> shift) as usize].push((
                                                l_slot,
                                                scaled * equations[product.equation as usize],
                                            ));
                                        }
                                    }
                                }
                            }
                            for sel in &selections {
                                let len = sel.selection.rows.len();
                                let chunk = len.div_ceil(workers);
                                let start = (task * chunk).min(len);
                                let end = (start + chunk).min(len);
                                if start < end {
                                    sel.push_bucketed(start..end, equations, buckets, shift);
                                }
                            }
                        });
                    reduce_buckets(&mut batch.words, shift, task_buckets);
                });
            });
            return;
        }
        // Fold one factor of `eta` directly into `eq` so group 0's first factor
        // (and bit products' right factor) need no extra multiplication by `eta`.
        let eq = product_weights_scaled(point, eq_len, eta);
        let groups: Vec<_> = self
            .groups
            .iter()
            .zip(group_rel_weights)
            .map(|(group, rel_weights)| {
                let run = group.run.map(|run| relation.product_run(run));
                let (run_weights, bit_weights) =
                    eq[..group.terms + group.bit_groups].split_at(group.terms);
                let bits = (group.bit_groups != 0).then_some((
                    rel_weights[0],
                    rel_weights[0] == Fp::ONE,
                    rel_weights[1],
                    bit_weights,
                ));
                let factors = run.map(|run| {
                    let weights = RunWeights::new(run, relation, run_weights, rel_weights);
                    (run, weights)
                });
                (factors, bits)
            })
            .collect();
        let selections: Vec<_> = relation
            .selections
            .iter()
            .zip(&selection_weights)
            .map(|(selected, &weights)| {
                lookup_selection::PreparedProjection::new(
                    selected,
                    point,
                    weights,
                    batch.coordinate_mix,
                )
            })
            .collect();
        let equations = &batch.equations;
        let mut factor_buf = [Fp::ZERO; 8];
        let mut wide_buf = Vec::new();
        for (factors, bits) in &groups {
            if let Some((run, weights)) = factors {
                let buf: &mut [Fp] = if run.degree <= factor_buf.len() {
                    &mut factor_buf[..run.degree]
                } else {
                    wide_buf.resize(run.degree, Fp::ZERO);
                    &mut wide_buf[..run.degree]
                };
                for ((term, forms), &w) in run.iter().zip(weights.eq) {
                    weights.fill(term, w, equations, buf);
                    for (form, &weight) in forms.zip(buf.iter()) {
                        relation.add_scaled_terms_direct(&mut batch.words, &form, weight);
                    }
                }
            }
            if let Some((right, right_is_one, left, bit_weights)) = bits {
                for (bits, &w) in bit_product_groups(&relation.bit_products).zip(*bit_weights) {
                    batch.words[bits[0].right as usize] +=
                        if *right_is_one { w } else { *right * w };
                    let scaled = *left * w;
                    for product in bits {
                        batch.words[product.left as usize] +=
                            scaled * equations[product.equation as usize];
                    }
                }
            }
        }
        for sel in &selections {
            sel.project_direct(equations, &mut batch.words);
        }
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
    /// The weight of each product (already scaled by `eta`).
    eq: &'a [Fp],
    /// The relative weight of each factor of a product (`eta^(k-1)`).
    factors: Vec<Fp>,
    /// Whether `factors[0] == Fp::ONE` (group 0, saving one multiply per product).
    first_is_one: bool,
    /// The relative weight of the last factor times each coefficient at its index.
    last: Vec<Fp>,
}

impl<'a> RunWeights<'a> {
    fn build_last(run: ProductRun<'_>, relation: &Relation, weight: Fp) -> Vec<Fp> {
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

    fn from_last(eq: &'a [Fp], factors: Vec<Fp>, last: Vec<Fp>) -> Self {
        let first_is_one = factors.first() == Some(&Fp::ONE);
        Self {
            eq,
            factors,
            first_is_one,
            last,
        }
    }

    fn new(run: ProductRun<'_>, relation: &Relation, eq: &'a [Fp], factors: Vec<Fp>) -> Self {
        let last = Self::build_last(run, relation, factors[run.degree - 1]);
        Self::from_last(eq, factors, last)
    }

    #[inline]
    fn fill(&self, term: &Product, w: Fp, equations: &[Fp], factors: &mut [Fp]) {
        let (last, earlier) = factors.split_last_mut().expect("a product has a factor");
        if self.first_is_one {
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

/// A sum of products that are reduced once, as their sum.
type Sum = <Fp as DeferredField>::Accumulator;

/// Add the coefficients of sum_i product_j (a_ji + (b_ji-a_ji) X).
/// Each factor is zero padded on the same Boolean cube.
fn add_coefficients(tables: &[Vec<Fp>], coefficients: &mut [Fp]) {
    let len = tables[0].len();
    #[cfg(feature = "multicore")]
    {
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

#[inline(always)]
fn acc_deg2(sums: &mut [Sum; 2], a0: Fp, b0: Fp, a1: Fp, b1: Fp) {
    let d0 = b0 - a0;
    let d1 = b1 - a1;
    Fp::mul_accumulate(&mut sums[0], &a0, &a1);
    Fp::mul_accumulate(&mut sums[1], &d0, &d1);
}

#[inline(always)]
fn acc_deg3(sums: &mut [Sum; 3], a0: Fp, b0: Fp, a1: Fp, b1: Fp, a2: Fp, b2: Fp) {
    let d0 = b0 - a0;
    let d1 = b1 - a1;
    let p0 = a0 * a1;
    let p2 = d0 * d1;
    let p1 = b0 * b1 - p0 - p2;
    let d2 = b2 - a2;
    Fp::mul_accumulate(&mut sums[0], &p0, &a2);
    Fp::mul_accumulate(&mut sums[1], &p2, &a2);
    Fp::mul_accumulate(&mut sums[1], &p1, &d2);
    Fp::mul_accumulate(&mut sums[2], &p2, &d2);
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn acc_deg4(sums: &mut [Sum; 4], a0: Fp, b0: Fp, a1: Fp, b1: Fp, a2: Fp, b2: Fp, a3: Fp, b3: Fp) {
    let d0 = b0 - a0;
    let d1 = b1 - a1;
    let p0 = a0 * a1;
    let p2 = d0 * d1;
    let p1 = b0 * b1 - p0 - p2;
    let d2 = b2 - a2;
    let d3 = b3 - a3;
    let q0 = a2 * a3;
    let q2 = d2 * d3;
    let q1 = b2 * b3 - q0 - q2;
    Fp::mul_accumulate(&mut sums[0], &p0, &q0);
    Fp::mul_accumulate(&mut sums[1], &p0, &q2);
    Fp::mul_accumulate(&mut sums[1], &p1, &q1);
    Fp::mul_accumulate(&mut sums[1], &p2, &q0);
    Fp::mul_accumulate(&mut sums[2], &p1, &q2);
    Fp::mul_accumulate(&mut sums[2], &p2, &q1);
    Fp::mul_accumulate(&mut sums[3], &p2, &q2);
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn acc_deg5(
    sums: &mut [Sum; 5],
    a0: Fp,
    b0: Fp,
    a1: Fp,
    b1: Fp,
    a2: Fp,
    b2: Fp,
    a3: Fp,
    b3: Fp,
    a4: Fp,
    b4: Fp,
) {
    let d0 = b0 - a0;
    let d1 = b1 - a1;
    let p0 = a0 * a1;
    let p2 = d0 * d1;
    let p1 = b0 * b1 - p0 - p2;
    let d2 = b2 - a2;
    let d3 = b3 - a3;
    let q0 = a2 * a3;
    let q2 = d2 * d3;
    let q1 = b2 * b3 - q0 - q2;
    // 6-multiplication Karatsuba product of two quadratics p * q -> u[0..5].
    let u0 = p0 * q0;
    let u4 = p2 * q2;
    let m11 = p1 * q1;
    let u1 = (p0 + p1) * (q0 + q1) - u0 - m11;
    let u3 = (p1 + p2) * (q1 + q2) - m11 - u4;
    let u2 = (p0 + p2) * (q0 + q2) - u0 - u4 + m11;
    let d4 = b4 - a4;
    Fp::mul_accumulate(&mut sums[0], &u0, &a4);
    Fp::mul_accumulate(&mut sums[1], &u2, &a4);
    Fp::mul_accumulate(&mut sums[1], &u1, &d4);
    Fp::mul_accumulate(&mut sums[2], &u3, &a4);
    Fp::mul_accumulate(&mut sums[2], &u2, &d4);
    Fp::mul_accumulate(&mut sums[3], &u4, &a4);
    Fp::mul_accumulate(&mut sums[3], &u3, &d4);
    Fp::mul_accumulate(&mut sums[4], &u4, &d4);
}

#[inline]
fn acc_generic(pairs: &[(Fp, Fp)], poly: &mut [Fp], sums: &mut [Sum]) {
    let degree = pairs.len();
    let (a0, b0) = pairs[0];
    poly[0] = a0;
    poly[1] = b0 - a0;
    for (factor, &(a, b)) in pairs[1..degree - 1].iter().enumerate() {
        let delta = b - a;
        if factor == 0 {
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
    let (a, b) = pairs[degree - 1];
    let delta = b - a;
    let top = degree - 1;
    Fp::mul_accumulate(&mut sums[top], &poly[top], &delta);
    for k in (2..=top).rev() {
        Fp::mul_accumulate(&mut sums[k - 1], &poly[k], &a);
        Fp::mul_accumulate(&mut sums[k - 1], &poly[k - 1], &delta);
    }
    Fp::mul_accumulate(&mut sums[0], &poly[0], &a);
}

/// [`add_coefficients`] for the entries in `piece`, which starts at an even
/// one.
fn add_piece_coefficients(tables: &[Vec<Fp>], piece: Range<usize>, coefficients: &mut [Fp]) {
    let start = piece.start;
    let end = piece.end;
    if start >= end {
        return;
    }
    let even_end = start + ((end - start) & !1);
    let has_tail = even_end < end;
    match tables {
        [] => {}
        [only] => {
            let mut sum = Fp::ZERO;
            for i in (start..end).step_by(2) {
                sum += only[i];
            }
            coefficients[0] += sum;
        }
        [t0, t1] => {
            let mut sums = [Sum::default(); 2];
            for (c0, c1) in t0[start..even_end]
                .chunks_exact(2)
                .zip(t1[start..even_end].chunks_exact(2))
            {
                acc_deg2(&mut sums, c0[0], c0[1], c1[0], c1[1]);
            }
            if has_tail {
                acc_deg2(&mut sums, t0[even_end], Fp::ZERO, t1[even_end], Fp::ZERO);
            }
            coefficients[0] += Fp::reduce(sums[0]);
            coefficients[1] += Fp::reduce(sums[1]);
        }
        [t0, t1, t2] => {
            let mut sums = [Sum::default(); 3];
            for ((c0, c1), c2) in t0[start..even_end]
                .chunks_exact(2)
                .zip(t1[start..even_end].chunks_exact(2))
                .zip(t2[start..even_end].chunks_exact(2))
            {
                acc_deg3(&mut sums, c0[0], c0[1], c1[0], c1[1], c2[0], c2[1]);
            }
            if has_tail {
                acc_deg3(
                    &mut sums,
                    t0[even_end],
                    Fp::ZERO,
                    t1[even_end],
                    Fp::ZERO,
                    t2[even_end],
                    Fp::ZERO,
                );
            }
            for k in 0..3 {
                coefficients[k] += Fp::reduce(sums[k]);
            }
        }
        [t0, t1, t2, t3] => {
            let mut sums = [Sum::default(); 4];
            for (((c0, c1), c2), c3) in t0[start..even_end]
                .chunks_exact(2)
                .zip(t1[start..even_end].chunks_exact(2))
                .zip(t2[start..even_end].chunks_exact(2))
                .zip(t3[start..even_end].chunks_exact(2))
            {
                acc_deg4(
                    &mut sums, c0[0], c0[1], c1[0], c1[1], c2[0], c2[1], c3[0], c3[1],
                );
            }
            if has_tail {
                acc_deg4(
                    &mut sums,
                    t0[even_end],
                    Fp::ZERO,
                    t1[even_end],
                    Fp::ZERO,
                    t2[even_end],
                    Fp::ZERO,
                    t3[even_end],
                    Fp::ZERO,
                );
            }
            for k in 0..4 {
                coefficients[k] += Fp::reduce(sums[k]);
            }
        }
        [t0, t1, t2, t3, t4] => {
            let mut sums = [Sum::default(); 5];
            for ((((c0, c1), c2), c3), c4) in t0[start..even_end]
                .chunks_exact(2)
                .zip(t1[start..even_end].chunks_exact(2))
                .zip(t2[start..even_end].chunks_exact(2))
                .zip(t3[start..even_end].chunks_exact(2))
                .zip(t4[start..even_end].chunks_exact(2))
            {
                acc_deg5(
                    &mut sums, c0[0], c0[1], c1[0], c1[1], c2[0], c2[1], c3[0], c3[1], c4[0], c4[1],
                );
            }
            if has_tail {
                acc_deg5(
                    &mut sums,
                    t0[even_end],
                    Fp::ZERO,
                    t1[even_end],
                    Fp::ZERO,
                    t2[even_end],
                    Fp::ZERO,
                    t3[even_end],
                    Fp::ZERO,
                    t4[even_end],
                    Fp::ZERO,
                );
            }
            for k in 0..5 {
                coefficients[k] += Fp::reduce(sums[k]);
            }
        }
        _ => {
            let degree = tables.len();
            let mut poly = vec![Fp::ZERO; degree];
            let mut sums = vec![Sum::default(); degree];
            let mut pairs = vec![(Fp::ZERO, Fp::ZERO); degree];
            for i in (start..end).step_by(2) {
                for (pair, table) in pairs.iter_mut().zip(tables) {
                    *pair = (table[i], if i + 1 < end { table[i + 1] } else { Fp::ZERO });
                }
                acc_generic(&pairs, &mut poly, &mut sums);
            }
            for (coefficient, sum) in coefficients.iter_mut().zip(sums) {
                *coefficient += Fp::reduce(sum);
            }
        }
    }
}

#[inline(always)]
fn fold_pair(table: &[Fp], idx: usize, at: Fp) -> (Fp, Fp) {
    let a0 = table[idx];
    let f0 = a0 + at * (table[idx + 1] - a0);
    let a1 = table[idx + 2];
    let f1 = a1 + at * (table[idx + 3] - a1);
    (f0, f1)
}

#[inline]
fn fold_tail_pair(table: &[Fp], len: usize, idx: usize, at: Fp) -> (Fp, Fp, bool) {
    let a0 = table[idx];
    let b0 = if idx + 1 < len {
        table[idx + 1]
    } else {
        Fp::ZERO
    };
    let f0 = a0 + at * (b0 - a0);
    if idx + 2 < len {
        let a1 = table[idx + 2];
        let b1 = if idx + 3 < len {
            table[idx + 3]
        } else {
            Fp::ZERO
        };
        let f1 = a1 + at * (b1 - a1);
        (f0, f1, true)
    } else {
        (f0, Fp::ZERO, false)
    }
}

/// Fused in-place fold + next-round coefficient accumulation for serial or small rounds.
/// Returns the new active length `len.div_ceil(2)` without truncating backing buffers.
fn fold_and_add_in_place(
    tables: &mut [Vec<Fp>],
    first_len: usize,
    at: Fp,
    coefficients: &mut [Fp],
) -> usize {
    if tables.is_empty() || first_len == 0 {
        return 0;
    }
    let next = first_len.div_ceil(2);
    let full_pairs = first_len / 4;
    let has_tail = full_pairs * 4 < first_len;
    match tables {
        [only] => {
            let mut sum = Fp::ZERO;
            for j in 0..full_pairs {
                let (f0, f1) = fold_pair(only, 4 * j, at);
                only[2 * j] = f0;
                only[2 * j + 1] = f1;
                sum += f0;
            }
            if has_tail {
                let (f0, f1, has_second) = fold_tail_pair(only, first_len, 4 * full_pairs, at);
                only[2 * full_pairs] = f0;
                if has_second {
                    only[2 * full_pairs + 1] = f1;
                }
                sum += f0;
            }
            coefficients[0] += sum;
        }
        [t0, t1] => {
            let mut sums = [Sum::default(); 2];
            for j in 0..full_pairs {
                let (a0, b0) = fold_pair(t0, 4 * j, at);
                let (a1, b1) = fold_pair(t1, 4 * j, at);
                t0[2 * j] = a0;
                t0[2 * j + 1] = b0;
                t1[2 * j] = a1;
                t1[2 * j + 1] = b1;
                acc_deg2(&mut sums, a0, b0, a1, b1);
            }
            if has_tail {
                let (a0, b0, h0) = fold_tail_pair(t0, first_len, 4 * full_pairs, at);
                let (a1, b1, _) = fold_tail_pair(t1, first_len, 4 * full_pairs, at);
                t0[2 * full_pairs] = a0;
                t1[2 * full_pairs] = a1;
                if h0 {
                    t0[2 * full_pairs + 1] = b0;
                    t1[2 * full_pairs + 1] = b1;
                }
                acc_deg2(&mut sums, a0, b0, a1, b1);
            }
            coefficients[0] += Fp::reduce(sums[0]);
            coefficients[1] += Fp::reduce(sums[1]);
        }
        [t0, t1, t2] => {
            let mut sums = [Sum::default(); 3];
            for j in 0..full_pairs {
                let (a0, b0) = fold_pair(t0, 4 * j, at);
                let (a1, b1) = fold_pair(t1, 4 * j, at);
                let (a2, b2) = fold_pair(t2, 4 * j, at);
                t0[2 * j] = a0;
                t0[2 * j + 1] = b0;
                t1[2 * j] = a1;
                t1[2 * j + 1] = b1;
                t2[2 * j] = a2;
                t2[2 * j + 1] = b2;
                acc_deg3(&mut sums, a0, b0, a1, b1, a2, b2);
            }
            if has_tail {
                let (a0, b0, h0) = fold_tail_pair(t0, first_len, 4 * full_pairs, at);
                let (a1, b1, _) = fold_tail_pair(t1, first_len, 4 * full_pairs, at);
                let (a2, b2, _) = fold_tail_pair(t2, first_len, 4 * full_pairs, at);
                t0[2 * full_pairs] = a0;
                t1[2 * full_pairs] = a1;
                t2[2 * full_pairs] = a2;
                if h0 {
                    t0[2 * full_pairs + 1] = b0;
                    t1[2 * full_pairs + 1] = b1;
                    t2[2 * full_pairs + 1] = b2;
                }
                acc_deg3(&mut sums, a0, b0, a1, b1, a2, b2);
            }
            for k in 0..3 {
                coefficients[k] += Fp::reduce(sums[k]);
            }
        }
        [t0, t1, t2, t3] => {
            let mut sums = [Sum::default(); 4];
            for j in 0..full_pairs {
                let (a0, b0) = fold_pair(t0, 4 * j, at);
                let (a1, b1) = fold_pair(t1, 4 * j, at);
                let (a2, b2) = fold_pair(t2, 4 * j, at);
                let (a3, b3) = fold_pair(t3, 4 * j, at);
                t0[2 * j] = a0;
                t0[2 * j + 1] = b0;
                t1[2 * j] = a1;
                t1[2 * j + 1] = b1;
                t2[2 * j] = a2;
                t2[2 * j + 1] = b2;
                t3[2 * j] = a3;
                t3[2 * j + 1] = b3;
                acc_deg4(&mut sums, a0, b0, a1, b1, a2, b2, a3, b3);
            }
            if has_tail {
                let (a0, b0, h0) = fold_tail_pair(t0, first_len, 4 * full_pairs, at);
                let (a1, b1, _) = fold_tail_pair(t1, first_len, 4 * full_pairs, at);
                let (a2, b2, _) = fold_tail_pair(t2, first_len, 4 * full_pairs, at);
                let (a3, b3, _) = fold_tail_pair(t3, first_len, 4 * full_pairs, at);
                t0[2 * full_pairs] = a0;
                t1[2 * full_pairs] = a1;
                t2[2 * full_pairs] = a2;
                t3[2 * full_pairs] = a3;
                if h0 {
                    t0[2 * full_pairs + 1] = b0;
                    t1[2 * full_pairs + 1] = b1;
                    t2[2 * full_pairs + 1] = b2;
                    t3[2 * full_pairs + 1] = b3;
                }
                acc_deg4(&mut sums, a0, b0, a1, b1, a2, b2, a3, b3);
            }
            for k in 0..4 {
                coefficients[k] += Fp::reduce(sums[k]);
            }
        }
        [t0, t1, t2, t3, t4] => {
            let mut sums = [Sum::default(); 5];
            for j in 0..full_pairs {
                let (a0, b0) = fold_pair(t0, 4 * j, at);
                let (a1, b1) = fold_pair(t1, 4 * j, at);
                let (a2, b2) = fold_pair(t2, 4 * j, at);
                let (a3, b3) = fold_pair(t3, 4 * j, at);
                let (a4, b4) = fold_pair(t4, 4 * j, at);
                t0[2 * j] = a0;
                t0[2 * j + 1] = b0;
                t1[2 * j] = a1;
                t1[2 * j + 1] = b1;
                t2[2 * j] = a2;
                t2[2 * j + 1] = b2;
                t3[2 * j] = a3;
                t3[2 * j + 1] = b3;
                t4[2 * j] = a4;
                t4[2 * j + 1] = b4;
                acc_deg5(&mut sums, a0, b0, a1, b1, a2, b2, a3, b3, a4, b4);
            }
            if has_tail {
                let (a0, b0, h0) = fold_tail_pair(t0, first_len, 4 * full_pairs, at);
                let (a1, b1, _) = fold_tail_pair(t1, first_len, 4 * full_pairs, at);
                let (a2, b2, _) = fold_tail_pair(t2, first_len, 4 * full_pairs, at);
                let (a3, b3, _) = fold_tail_pair(t3, first_len, 4 * full_pairs, at);
                let (a4, b4, _) = fold_tail_pair(t4, first_len, 4 * full_pairs, at);
                t0[2 * full_pairs] = a0;
                t1[2 * full_pairs] = a1;
                t2[2 * full_pairs] = a2;
                t3[2 * full_pairs] = a3;
                t4[2 * full_pairs] = a4;
                if h0 {
                    t0[2 * full_pairs + 1] = b0;
                    t1[2 * full_pairs + 1] = b1;
                    t2[2 * full_pairs + 1] = b2;
                    t3[2 * full_pairs + 1] = b3;
                    t4[2 * full_pairs + 1] = b4;
                }
                acc_deg5(&mut sums, a0, b0, a1, b1, a2, b2, a3, b3, a4, b4);
            }
            for k in 0..5 {
                coefficients[k] += Fp::reduce(sums[k]);
            }
        }
        _ => {
            for table in tables.iter_mut() {
                table.truncate(first_len);
                *table = fold(core::mem::take(table), at);
            }
            add_piece_coefficients(tables, 0..next, coefficients);
        }
    }
    next
}

/// Fused parallel-chunk fold from `src` into disjoint `dst` slices + next-round
/// coefficient accumulation.
#[cfg(feature = "multicore")]
fn fold_and_add_into_chunk(
    src: &[Vec<Fp>],
    src_len: usize,
    dst: &mut [&mut [Fp]],
    pair_start: usize,
    at: Fp,
    coefficients: &mut [Fp],
) {
    let chunk_len = dst[0].len();
    if chunk_len == 0 {
        return;
    }
    let chunk_pairs = chunk_len.div_ceil(2);
    let src_base = 4 * pair_start;
    let full_pairs = (src_len.saturating_sub(src_base) / 4).min(chunk_pairs);
    let has_tail = full_pairs < chunk_pairs;

    match (src, &mut *dst) {
        ([s0], [d0]) => {
            let mut sum = Fp::ZERO;
            for j in 0..full_pairs {
                let (f0, f1) = fold_pair(s0, src_base + 4 * j, at);
                d0[2 * j] = f0;
                d0[2 * j + 1] = f1;
                sum += f0;
            }
            if has_tail {
                let (f0, f1, h) = fold_tail_pair(s0, src_len, src_base + 4 * full_pairs, at);
                d0[2 * full_pairs] = f0;
                if h {
                    d0[2 * full_pairs + 1] = f1;
                }
                sum += f0;
            }
            coefficients[0] += sum;
        }
        ([s0, s1], [d0, d1]) => {
            let mut sums = [Sum::default(); 2];
            for j in 0..full_pairs {
                let idx = src_base + 4 * j;
                let (a0, b0) = fold_pair(s0, idx, at);
                let (a1, b1) = fold_pair(s1, idx, at);
                d0[2 * j] = a0;
                d0[2 * j + 1] = b0;
                d1[2 * j] = a1;
                d1[2 * j + 1] = b1;
                acc_deg2(&mut sums, a0, b0, a1, b1);
            }
            if has_tail {
                let idx = src_base + 4 * full_pairs;
                let (a0, b0, h) = fold_tail_pair(s0, src_len, idx, at);
                let (a1, b1, _) = fold_tail_pair(s1, src_len, idx, at);
                d0[2 * full_pairs] = a0;
                d1[2 * full_pairs] = a1;
                if h {
                    d0[2 * full_pairs + 1] = b0;
                    d1[2 * full_pairs + 1] = b1;
                }
                acc_deg2(&mut sums, a0, b0, a1, b1);
            }
            coefficients[0] += Fp::reduce(sums[0]);
            coefficients[1] += Fp::reduce(sums[1]);
        }
        ([s0, s1, s2], [d0, d1, d2]) => {
            let mut sums = [Sum::default(); 3];
            for j in 0..full_pairs {
                let idx = src_base + 4 * j;
                let (a0, b0) = fold_pair(s0, idx, at);
                let (a1, b1) = fold_pair(s1, idx, at);
                let (a2, b2) = fold_pair(s2, idx, at);
                d0[2 * j] = a0;
                d0[2 * j + 1] = b0;
                d1[2 * j] = a1;
                d1[2 * j + 1] = b1;
                d2[2 * j] = a2;
                d2[2 * j + 1] = b2;
                acc_deg3(&mut sums, a0, b0, a1, b1, a2, b2);
            }
            if has_tail {
                let idx = src_base + 4 * full_pairs;
                let (a0, b0, h) = fold_tail_pair(s0, src_len, idx, at);
                let (a1, b1, _) = fold_tail_pair(s1, src_len, idx, at);
                let (a2, b2, _) = fold_tail_pair(s2, src_len, idx, at);
                d0[2 * full_pairs] = a0;
                d1[2 * full_pairs] = a1;
                d2[2 * full_pairs] = a2;
                if h {
                    d0[2 * full_pairs + 1] = b0;
                    d1[2 * full_pairs + 1] = b1;
                    d2[2 * full_pairs + 1] = b2;
                }
                acc_deg3(&mut sums, a0, b0, a1, b1, a2, b2);
            }
            for k in 0..3 {
                coefficients[k] += Fp::reduce(sums[k]);
            }
        }
        ([s0, s1, s2, s3], [d0, d1, d2, d3]) => {
            let mut sums = [Sum::default(); 4];
            for j in 0..full_pairs {
                let idx = src_base + 4 * j;
                let (a0, b0) = fold_pair(s0, idx, at);
                let (a1, b1) = fold_pair(s1, idx, at);
                let (a2, b2) = fold_pair(s2, idx, at);
                let (a3, b3) = fold_pair(s3, idx, at);
                d0[2 * j] = a0;
                d0[2 * j + 1] = b0;
                d1[2 * j] = a1;
                d1[2 * j + 1] = b1;
                d2[2 * j] = a2;
                d2[2 * j + 1] = b2;
                d3[2 * j] = a3;
                d3[2 * j + 1] = b3;
                acc_deg4(&mut sums, a0, b0, a1, b1, a2, b2, a3, b3);
            }
            if has_tail {
                let idx = src_base + 4 * full_pairs;
                let (a0, b0, h) = fold_tail_pair(s0, src_len, idx, at);
                let (a1, b1, _) = fold_tail_pair(s1, src_len, idx, at);
                let (a2, b2, _) = fold_tail_pair(s2, src_len, idx, at);
                let (a3, b3, _) = fold_tail_pair(s3, src_len, idx, at);
                d0[2 * full_pairs] = a0;
                d1[2 * full_pairs] = a1;
                d2[2 * full_pairs] = a2;
                d3[2 * full_pairs] = a3;
                if h {
                    d0[2 * full_pairs + 1] = b0;
                    d1[2 * full_pairs + 1] = b1;
                    d2[2 * full_pairs + 1] = b2;
                    d3[2 * full_pairs + 1] = b3;
                }
                acc_deg4(&mut sums, a0, b0, a1, b1, a2, b2, a3, b3);
            }
            for k in 0..4 {
                coefficients[k] += Fp::reduce(sums[k]);
            }
        }
        ([s0, s1, s2, s3, s4], [d0, d1, d2, d3, d4]) => {
            let mut sums = [Sum::default(); 5];
            for j in 0..full_pairs {
                let idx = src_base + 4 * j;
                let (a0, b0) = fold_pair(s0, idx, at);
                let (a1, b1) = fold_pair(s1, idx, at);
                let (a2, b2) = fold_pair(s2, idx, at);
                let (a3, b3) = fold_pair(s3, idx, at);
                let (a4, b4) = fold_pair(s4, idx, at);
                d0[2 * j] = a0;
                d0[2 * j + 1] = b0;
                d1[2 * j] = a1;
                d1[2 * j + 1] = b1;
                d2[2 * j] = a2;
                d2[2 * j + 1] = b2;
                d3[2 * j] = a3;
                d3[2 * j + 1] = b3;
                d4[2 * j] = a4;
                d4[2 * j + 1] = b4;
                acc_deg5(&mut sums, a0, b0, a1, b1, a2, b2, a3, b3, a4, b4);
            }
            if has_tail {
                let idx = src_base + 4 * full_pairs;
                let (a0, b0, h) = fold_tail_pair(s0, src_len, idx, at);
                let (a1, b1, _) = fold_tail_pair(s1, src_len, idx, at);
                let (a2, b2, _) = fold_tail_pair(s2, src_len, idx, at);
                let (a3, b3, _) = fold_tail_pair(s3, src_len, idx, at);
                let (a4, b4, _) = fold_tail_pair(s4, src_len, idx, at);
                d0[2 * full_pairs] = a0;
                d1[2 * full_pairs] = a1;
                d2[2 * full_pairs] = a2;
                d3[2 * full_pairs] = a3;
                d4[2 * full_pairs] = a4;
                if h {
                    d0[2 * full_pairs + 1] = b0;
                    d1[2 * full_pairs + 1] = b1;
                    d2[2 * full_pairs + 1] = b2;
                    d3[2 * full_pairs + 1] = b3;
                    d4[2 * full_pairs + 1] = b4;
                }
                acc_deg5(&mut sums, a0, b0, a1, b1, a2, b2, a3, b3, a4, b4);
            }
            for k in 0..5 {
                coefficients[k] += Fp::reduce(sums[k]);
            }
        }
        (_, dst) => {
            let degree = src.len();
            let mut poly = vec![Fp::ZERO; degree];
            let mut sums = vec![Sum::default(); degree];
            let mut pairs = vec![(Fp::ZERO, Fp::ZERO); degree];
            for j in 0..full_pairs {
                let idx = src_base + 4 * j;
                for ((s, d), pair) in src.iter().zip(dst.iter_mut()).zip(pairs.iter_mut()) {
                    let (f0, f1) = fold_pair(s, idx, at);
                    d[2 * j] = f0;
                    d[2 * j + 1] = f1;
                    *pair = (f0, f1);
                }
                acc_generic(&pairs, &mut poly, &mut sums);
            }
            if has_tail {
                let idx = src_base + 4 * full_pairs;
                for ((s, d), pair) in src.iter().zip(dst.iter_mut()).zip(pairs.iter_mut()) {
                    let (f0, f1, h) = fold_tail_pair(s, src_len, idx, at);
                    d[2 * full_pairs] = f0;
                    if h {
                        d[2 * full_pairs + 1] = f1;
                    }
                    *pair = (f0, f1);
                }
                acc_generic(&pairs, &mut poly, &mut sums);
            }
            for (coefficient, sum) in coefficients.iter_mut().zip(sums) {
                *coefficient += Fp::reduce(sum);
            }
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
    use crate::proof::reductions::sumcheck::{eq_table, fold};

    #[test]
    fn product_weights_match_every_prefix() {
        let point = [2, 3, 5, 7, 11, 13, 17].map(Fp::from);
        for n in 0..=point.len() {
            let point = &point[..n];
            let full = eq_table(point);
            for len in 0..=full.len() {
                assert_eq!(product_weights(point, len), full[..len]);
            }
        }
        // Also exercise the parallel prefix path (k >= 12) with non-power-of-two lengths.
        let large_point: Vec<_> = (2..17).map(Fp::from).collect();
        let full = eq_table(&large_point);
        let scale = Fp::from(37);
        for len in [4095, 4096, 4097, 20493, 32768] {
            let got = product_weights_scaled(&large_point, len, scale);
            let expected: Vec<_> = full[..len].iter().map(|&w| w * scale).collect();
            assert_eq!(got, expected);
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
                for degree in 1..=6 {
                    let init: Vec<Vec<_>> = (0..degree)
                        .map(|d| {
                            (1..=len)
                                .map(|i| Fp::from((i * 31 + d * 19 + 5) as u64))
                                .collect()
                        })
                        .collect();
                    let mut expected = init.clone();
                    let mut tables = ProverTables {
                        gates: vec![init],
                        gate_lens: vec![len],
                        #[cfg(feature = "multicore")]
                        scratch: Vec::new(),
                        selections: vec![],
                    };
                    for round in 0..14 {
                        let at = Fp::from(round + 3);
                        expected = expected.into_iter().map(|t| fold(t, at)).collect();
                        let mut expected_coef = vec![Fp::ZERO; degree];
                        if !expected[0].is_empty() {
                            add_coefficients(&expected, &mut expected_coef);
                        }
                        let got_coef = tables.fold_and_coefficients(at, degree);
                        let active = tables.gate_lens[0];
                        let got_slices: Vec<_> = tables.gates[0]
                            .iter()
                            .map(|t| t[..active].to_vec())
                            .collect();
                        assert_eq!(got_slices, expected);
                        assert_eq!(got_coef, expected_coef);
                    }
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

    #[test]
    fn degree_6_coefficients_ignores_stale_tail_past_active_len() {
        let degree = 6;
        let active_len = 5;
        let backing_len = 8;
        let active_tables: Vec<Vec<Fp>> = (0..degree)
            .map(|d| {
                (0..active_len)
                    .map(|i| Fp::from((i * 17 + d * 13 + 3) as u64))
                    .collect()
            })
            .collect();
        let mut expected = vec![Fp::ZERO; degree];
        add_coefficients(&active_tables, &mut expected);

        // Pad backing buffers with non-zero stale values past `active_len` (simulating PROVER_POOL reuse).
        let stale_tables: Vec<Vec<Fp>> = active_tables
            .iter()
            .enumerate()
            .map(|(d, t)| {
                let mut v = t.clone();
                v.resize(backing_len, Fp::from((999 + d) as u64));
                v
            })
            .collect();
        let tables = ProverTables {
            gates: vec![stale_tables],
            gate_lens: vec![active_len],
            #[cfg(feature = "multicore")]
            scratch: Vec::new(),
            selections: vec![],
        };
        assert_eq!(tables.coefficients(degree), expected);
    }
}
