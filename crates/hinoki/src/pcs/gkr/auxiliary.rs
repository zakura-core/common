//! Additional product trees whose leaves occupy the otherwise unit lanes of
//! the witness forest. The lane index includes a witness/auxiliary coordinate.
//! Store only the prefix of each lane that differs from one.

use super::{F, ProductSum, equality_table, interpolate};
use alloc::{vec, vec::Vec};

pub(in crate::pcs) struct Tree<'a> {
    lane: usize,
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
        for value in levels.iter_mut().flatten() {
            *value += F::ONE;
        }
        Self {
            lane,
            levels,
            lazy: (leaf > Self::STORED_LEVEL).then_some(lazy),
        }
    }

    pub(in crate::pcs) fn new(lane: usize, mut leaves: Vec<F>) -> Self {
        let len = leaves
            .iter()
            .rposition(|&v| v != F::ONE)
            .map_or(1, |i| i + 1);
        leaves.resize(len.next_power_of_two(), F::ONE);
        let mut levels = vec![leaves];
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
        for value in levels.iter_mut().flatten() {
            *value += F::ONE;
        }
        Self {
            lane,
            levels,
            lazy: None,
        }
    }

    pub(super) fn root(&self, values: &mut [F]) {
        values[self.lane] = self.levels[0][0] + F::ONE;
    }

    fn take_layer(&mut self, depth: usize, last: bool) -> (Vec<F>, usize) {
        let leaf = self
            .lazy
            .as_ref()
            .map_or(self.levels.len() - 1, |lazy| lazy.leaf);
        let level = (depth + 1).min(leaf);
        let values = if let Some(lazy) = self.lazy.as_ref().filter(|_| level >= self.levels.len()) {
            let mut values = lazy.products(level);
            for value in &mut values {
                *value += F::ONE;
            }
            values
        } else if level < leaf || last {
            core::mem::take(&mut self.levels[level])
        } else {
            // The leaf prefix is reused at larger depths with a unit sibling.
            self.levels[level].clone()
        };
        let split = if depth < leaf {
            (1 << level) / 2
        } else {
            values.len()
        };
        (values, split)
    }
}

struct Lane {
    index: usize,
    weight: F,
    values: Vec<F>,
    split: usize,
    active: usize,
}

impl Lane {
    fn children(&self) -> (&[F], &[F]) {
        let (left, right) = self.values.split_at(self.split);
        (&left[..self.active], &right[..right.len().min(self.active)])
    }

    fn bind(&mut self, half: usize, at: F) {
        let (left, right) = self.values.split_at_mut(self.split);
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
}

/// For a lane whose padded entries are one, prefix entries store the
/// difference from one. Folding a missing upper half only scales the prefix.
pub(super) struct Layer {
    lanes: Vec<Lane>,
}

impl Layer {
    pub(super) fn new(trees: &mut [Tree<'_>], depth: usize, last: bool, point: &[F]) -> Self {
        let weights = equality_table(point);
        let lanes = trees
            .iter_mut()
            .map(|tree| {
                let (values, split) = tree.take_layer(depth, last);
                Lane {
                    index: tree.lane,
                    weight: weights[tree.lane],
                    values,
                    split,
                    active: split,
                }
            })
            .collect();
        Self { lanes }
    }

    /// Add the change to the row-round coefficients from the auxiliary
    /// lanes. With only unit entries those lanes contribute one at the
    /// endpoint and zero to the quadratic coefficient.
    pub(super) fn correction(&self, tail: &[F], send_one: bool) -> [F; 2] {
        let row_weights = equality_table(tail);
        let half = row_weights.len();
        let mut total = [ProductSum::default(), ProductSum::default()];
        for lane in &self.lanes {
            let (left, right) = lane.children();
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
                // A lazy tree's leaf level omits the right child's unit
                // padding, which is stored as zero.
                for (i, (&w, &a)) in row_weights.iter().zip(lo_l).enumerate() {
                    let b = lo_r.get(i).copied().unwrap_or(F::ZERO);
                    let a_hi = hi_l.get(i).copied().unwrap_or(F::ZERO);
                    let b_hi = hi_r.get(i).copied().unwrap_or(F::ZERO);
                    let (end_a, end_b) = if send_one { (a_hi, b_hi) } else { (a, b) };
                    terms[0].add(w, end_a + end_b + end_a * end_b);
                    terms[1].add(w, (a + a_hi) * (b + b_hi));
                }
            }
            for (sum, term) in total.iter_mut().zip(terms) {
                sum.add(lane.weight, term.sum());
            }
        }
        total.map(ProductSum::sum)
    }

    pub(super) fn bind(&mut self, row_bits: usize, at: F) {
        let half = 1 << row_bits;
        for lane in &mut self.lanes {
            lane.bind(half, at);
        }
    }

    pub(super) fn add_to_children(self, left: &mut [F], right: &mut [F]) {
        for lane in self.lanes {
            let (lo, hi) = lane.children();
            left[lane.index] += lo.first().copied().unwrap_or(F::ZERO);
            right[lane.index] += hi.first().copied().unwrap_or(F::ZERO);
        }
    }
}
