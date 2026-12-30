//! Additional product trees whose leaves occupy the otherwise unit lanes of
//! the witness forest. The lane index includes a witness/auxiliary coordinate.
//! Store only the prefix of each lane that differs from one.

use super::{F, ProductSum, equality_table, interpolate};
#[cfg(feature = "multicore")]
use crate::multicore::prelude::*;
use alloc::{vec, vec::Vec};

pub(in crate::pcs) struct Tree<'a> {
    lane: usize,
    /// For non-lazy trees, stores actual product values `v` (all internal levels
    /// have exact power-of-two length). For lazy trees, stores `v + 1`.
    levels: Vec<Vec<F>>,
    lazy: Option<Lazy<'a>>,
}

/// A tree that stores only its small upper levels and computes the others
/// from its leaves when the reduction reaches them.
struct Lazy<'a> {
    leaf: usize,
    len: usize,
    leaves: &'a (dyn Fn(usize) -> F + Sync),
}

impl Lazy<'_> {
    /// Products of the leaves congruent modulo the level width, before the
    /// stored offset by one. The leaf level omits the unit padding.
    fn products(&self, level: usize) -> Vec<F> {
        if level >= self.leaf {
            return (0..self.len).map(|i| (self.leaves)(i)).collect();
        }
        let width = 1 << level;
        let mut values = vec![F::ONE; width];
        for i in 0..self.len {
            values[i & (width - 1)] *= (self.leaves)(i);
        }
        values
    }
}

impl<'a> Tree<'a> {
    /// Largest stored level of a lazy tree.
    const STORED_LEVEL: usize = 8;

    /// [`Tree::new`] for `count` leaves read from `leaves`, storing only
    /// the levels of at most `2^STORED_LEVEL` entries.
    pub(in crate::pcs) fn lazy(
        lane: usize,
        count: usize,
        leaves: &'a (dyn Fn(usize) -> F + Sync),
    ) -> Self {
        let len = (0..count)
            .rev()
            .find(|&i| leaves(i) != F::ONE)
            .map_or(1, |i| i + 1);
        let leaf = len.next_power_of_two().trailing_zeros() as usize;
        let lazy = Lazy { leaf, len, leaves };
        let base = leaf.min(Self::STORED_LEVEL);
        let mut stored = lazy.products(base);
        stored.resize(1 << base, F::ONE);
        let mut levels = vec![stored];
        while levels.last().unwrap().len() > 1 {
            let layer = levels.last().unwrap();
            let (lo, hi) = layer.split_at(layer.len() / 2);
            if crate::binary_field::opt_f_enabled() && lo.len() >= 2 {
                let mut next = vec![F::ZERO; lo.len()];
                crate::binary_field::mul_slices(lo, hi, &mut next);
                levels.push(next);
            } else {
                levels.push(lo.iter().zip(hi).map(|(&lo, &hi)| lo * hi).collect());
            }
        }
        levels.reverse();
        let lazy = (leaf > Self::STORED_LEVEL).then_some(lazy);
        if lazy.is_some() {
            for value in levels.iter_mut().flatten() {
                *value += F::ONE;
            }
        }
        Self { lane, levels, lazy }
    }

    pub(in crate::pcs) fn new(lane: usize, mut leaves: Vec<F>) -> Self {
        let len = leaves
            .iter()
            .rposition(|&v| v != F::ONE)
            .map_or(1, |i| i + 1);
        leaves.truncate(len);
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let layer = levels.last().unwrap();
            let half = layer.len().next_power_of_two() / 2;
            let (lo, hi) = layer.split_at(half);
            let mut next = vec![F::ZERO; half];
            if crate::binary_field::opt_f_enabled() && hi.len() >= 2 {
                crate::binary_field::mul_slices(&lo[..hi.len()], hi, &mut next[..hi.len()]);
            } else {
                for ((&l, &h), o) in lo.iter().zip(hi).zip(&mut next) {
                    *o = l * h;
                }
            }
            next[hi.len()..].copy_from_slice(&lo[hi.len()..]);
            levels.push(next);
        }
        levels.reverse();
        Self {
            lane,
            levels,
            lazy: None,
        }
    }

    pub(super) fn root(&self, values: &mut [F]) {
        values[self.lane] = if self.lazy.is_some() {
            self.levels[0][0] + F::ONE
        } else {
            self.levels[0][0]
        };
    }

    /// Returns `(values, split, dense)`. When `dense` is true, `values` has
    /// exact length `2 * split` storing actual field values `v` (not `v + 1`).
    fn take_layer(&mut self, depth: usize, last: bool) -> (Vec<F>, usize, bool) {
        if let Some(lazy) = &self.lazy {
            let leaf = lazy.leaf;
            let level = (depth + 1).min(leaf);
            let values = if level >= self.levels.len() {
                let mut values = lazy.products(level);
                for value in &mut values {
                    *value += F::ONE;
                }
                values
            } else if level < leaf || last {
                core::mem::take(&mut self.levels[level])
            } else {
                self.levels[level].clone()
            };
            let split = if depth < leaf {
                (1 << level) / 2
            } else {
                values.len()
            };
            return (values, split, false);
        }
        let leaf = self.levels.len() - 1;
        let level = (depth + 1).min(leaf);
        let mut values = if level < leaf || last {
            core::mem::take(&mut self.levels[level])
        } else {
            // The leaf prefix is reused at larger depths with a unit sibling.
            self.levels[level].clone()
        };
        if depth < leaf {
            let split = (1 << level) / 2;
            if values.len() == 2 * split {
                (values, split, true)
            } else {
                // Leaf level with a short right half: store offset-by-one so
                // the omitted trailing ones are zero.
                for value in &mut values {
                    *value += F::ONE;
                }
                (values, split, false)
            }
        } else {
            for value in &mut values {
                *value += F::ONE;
            }
            let split = values.len();
            (values, split, false)
        }
    }
}

struct Lane {
    index: usize,
    weight: F,
    values: Vec<F>,
    split: usize,
    active: usize,
    /// True when `values` holds exact `2 * split` actual field values (not
    /// offset by `F::ONE`) and `active == 2^r` at every round.
    dense: bool,
}

impl Lane {
    fn children(&self) -> (&[F], &[F]) {
        let (left, right) = self.values.split_at(self.split);
        (&left[..self.active], &right[..right.len().min(self.active)])
    }

    fn bind(&mut self, half: usize, at: F) {
        let (left, right) = self.values.split_at_mut(self.split);
        if self.dense {
            let (lo_l, hi_l) = left[..self.active].split_at_mut(half);
            let (lo_r, hi_r) = right[..self.active].split_at_mut(half);
            if crate::binary_field::opt_f_enabled() {
                crate::binary_field::bind_halves_in_place(lo_l, hi_l, at);
                crate::binary_field::bind_halves_in_place(lo_r, hi_r, at);
            } else {
                for (lo, &hi) in lo_l.iter_mut().zip(hi_l.iter()) {
                    *lo = interpolate(*lo, hi, at);
                }
                for (lo, &hi) in lo_r.iter_mut().zip(hi_r.iter()) {
                    *lo = interpolate(*lo, hi, at);
                }
            }
            self.active = half;
            return;
        }
        let one_plus_at = F::ONE + at;
        for values in [left, right] {
            let len = values.len().min(self.active);
            let split = half.min(len);
            let (lo, hi) = values[..len].split_at_mut(split);
            let paired = hi.len();
            if crate::binary_field::opt_f_enabled() {
                crate::binary_field::bind_halves_in_place(&mut lo[..paired], hi, at);
                crate::binary_field::mul_scalar_in_place(&mut lo[paired..], one_plus_at);
            } else {
                for (lo, hi) in lo.iter_mut().zip(hi) {
                    *lo = interpolate(*lo, *hi, at);
                }
                for value in &mut lo[paired..] {
                    *value *= one_plus_at;
                }
            }
        }
        self.active = self.active.min(half);
    }

    /// Apply any pending bind and evaluate this round's correction in a single
    /// fused pass for dense lanes.
    fn fold_and_correct(
        &mut self,
        pending: Option<(usize, F)>,
        row_weights: &[F],
        send_one: bool,
    ) -> [F; 2] {
        let half = row_weights.len();
        if self.dense {
            let (left, right) = self.values.split_at_mut(self.split);
            let [e, q] = if let Some((_, at)) = pending {
                debug_assert_eq!(self.active, 4 * half);
                let (l_lo, l_hi) = left[..self.active].split_at_mut(2 * half);
                let (a0, a1) = l_lo.split_at_mut(half);
                let (a2, a3) = l_hi.split_at(half);
                let (r_lo, r_hi) = right[..self.active].split_at_mut(2 * half);
                let (b0, b1) = r_lo.split_at_mut(half);
                let (b2, b3) = r_hi.split_at(half);
                let res = crate::binary_field::gkr_fold_round_block(
                    row_weights,
                    a0,
                    a1,
                    b0,
                    b1,
                    a2,
                    a3,
                    b2,
                    b3,
                    at,
                    send_one,
                );
                self.active = 2 * half;
                res
            } else {
                debug_assert_eq!(self.active, 2 * half);
                let (a0, a1) = left[..self.active].split_at(half);
                let (b0, b1) = right[..self.active].split_at(half);
                crate::binary_field::gkr_eval_block(row_weights, a0, a1, b0, b1, send_one)
            };
            // Equality weights sum to one, so subtracting the implicit unit
            // lane shifts the endpoint by F::ONE.
            return [e + F::ONE, q];
        }
        if let Some((prev_half, at)) = pending {
            self.bind(prev_half, at);
        }
        let (left, right) = self.children();
        let (lo_l, hi_l) = left.split_at(half.min(left.len()));
        let (lo_r, hi_r) = right.split_at(half.min(right.len()));
        let mut terms = [ProductSum::default(), ProductSum::default()];
        if right.is_empty() {
            // A unit child leaves a linear polynomial.
            let endpoint = if send_one { hi_l } else { lo_l };
            let n = row_weights.len().min(endpoint.len());
            if crate::binary_field::opt_f_enabled() && n >= 2 {
                terms[0].add_pairs(&row_weights[..n], &endpoint[..n]);
            } else {
                for (&w, &a) in row_weights.iter().zip(endpoint) {
                    terms[0].add(w, a);
                }
            }
        } else {
            // A truncated or lazy leaf level omits the right child's unit
            // padding, which is stored as zero. Beyond `lo_r.len()` both
            // `lo_r` and `hi_r` are zero, so the quadratic term vanishes and
            // the endpoint reduces to a plain dot product with `row_weights`.
            let len = row_weights.len().min(lo_l.len());
            let r_len = lo_r.len().min(len);
            for i in 0..r_len {
                let w = row_weights[i];
                let a = lo_l[i];
                let b = lo_r[i];
                let a_hi = hi_l.get(i).copied().unwrap_or(F::ZERO);
                let b_hi = hi_r.get(i).copied().unwrap_or(F::ZERO);
                let (end_a, end_b) = if send_one { (a_hi, b_hi) } else { (a, b) };
                terms[0].add(w, end_a + end_b + end_a * end_b);
                terms[1].add(w, (a + a_hi) * (b + b_hi));
            }
            if r_len < len {
                let endpoint = if send_one { hi_l } else { lo_l };
                let end_len = len.min(endpoint.len());
                if r_len < end_len {
                    if crate::binary_field::opt_f_enabled() && end_len - r_len >= 2 {
                        terms[0].add_pairs(&row_weights[r_len..end_len], &endpoint[r_len..end_len]);
                    } else {
                        for (&w, &a) in row_weights[r_len..end_len]
                            .iter()
                            .zip(&endpoint[r_len..end_len])
                        {
                            terms[0].add(w, a);
                        }
                    }
                }
            }
        }
        terms.map(ProductSum::sum)
    }
}

/// For a lane whose padded entries are one, prefix entries store the
/// difference from one. Folding a missing upper half only scales the prefix.
pub(super) struct Layer {
    lanes: Vec<Lane>,
    /// Cached equality table for the current round's row tail, folded in place
    /// by XORing halves between consecutive rounds of the same layer.
    row_weights: Vec<F>,
    /// Deferred `(half, challenge)` from the previous round, fused into the
    /// next round's evaluation pass for dense lanes.
    pending: Option<(usize, F)>,
}

impl Layer {
    pub(super) fn new(trees: &mut [Tree<'_>], depth: usize, last: bool, point: &[F]) -> Self {
        let weights = equality_table(point);
        let lanes = trees
            .iter_mut()
            .map(|tree| {
                let (values, split, dense) = tree.take_layer(depth, last);
                Lane {
                    index: tree.lane,
                    weight: weights[tree.lane],
                    values,
                    split,
                    active: split,
                    dense,
                }
            })
            .collect();
        Self {
            lanes,
            row_weights: Vec::new(),
            pending: None,
        }
    }

    /// Total active elements across all lanes, for deciding whether to overlap
    /// auxiliary work with witness evaluation.
    pub(super) fn total_active(&self) -> usize {
        self.lanes.iter().map(|l| l.active).sum()
    }

    /// Add the change to the row-round coefficients from the auxiliary
    /// lanes. With only unit entries those lanes contribute one at the
    /// endpoint and zero to the quadratic coefficient.
    pub(super) fn correction(&mut self, tail: &[F], send_one: bool) -> [F; 2] {
        self.correction_inner(tail, send_one, true)
    }

    /// Serial variant used when already running concurrently with witness work.
    pub(super) fn correction_serial(&mut self, tail: &[F], send_one: bool) -> [F; 2] {
        self.correction_inner(tail, send_one, false)
    }

    fn correction_inner(&mut self, tail: &[F], send_one: bool, allow_par: bool) -> [F; 2] {
        let target = 1 << tail.len();
        if self.row_weights.is_empty() || self.row_weights.len() < target {
            self.row_weights = equality_table(tail);
        } else {
            while self.row_weights.len() > target {
                let half = self.row_weights.len() / 2;
                let (lo, hi) = self.row_weights.split_at_mut(half);
                for (l, &h) in lo.iter_mut().zip(hi.iter()) {
                    *l += h;
                }
                self.row_weights.truncate(half);
            }
        }
        let pending = self.pending.take();
        let row_weights = &self.row_weights;
        #[cfg(feature = "multicore")]
        if allow_par && crate::multicore::current_num_threads() > 1 {
            let total_active: usize = self.lanes.iter().map(|l| l.active).sum();
            if total_active >= 65536 {
                return self
                    .lanes
                    .par_iter_mut()
                    .map(|lane| {
                        let terms = lane.fold_and_correct(pending, row_weights, send_one);
                        [lane.weight * terms[0], lane.weight * terms[1]]
                    })
                    .reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
            }
        }
        let _ = allow_par;
        let mut total = [ProductSum::default(), ProductSum::default()];
        for lane in &mut self.lanes {
            let terms = lane.fold_and_correct(pending, row_weights, send_one);
            total[0].add(lane.weight, terms[0]);
            total[1].add(lane.weight, terms[1]);
        }
        total.map(ProductSum::sum)
    }

    pub(super) fn bind(&mut self, row_bits: usize, at: F) {
        self.pending = Some((1 << row_bits, at));
    }

    pub(super) fn add_to_children(mut self, left: &mut [F], right: &mut [F]) {
        let pending = self.pending.take();
        for mut lane in self.lanes {
            if let Some((half, at)) = pending {
                lane.bind(half, at);
            }
            let (lo, hi) = lane.children();
            if lane.dense {
                left[lane.index] += lo[0] + F::ONE;
                right[lane.index] += hi[0] + F::ONE;
            } else {
                left[lane.index] += lo.first().copied().unwrap_or(F::ZERO);
                right[lane.index] += hi.first().copied().unwrap_or(F::ZERO);
            }
        }
    }
}
