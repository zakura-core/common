//! The public check for fixed BEEP pad placement.
//!
//! This implements the algebraic checks in PQZcash's
//! [PruneCheck](https://github.com/zcash/pqzcash/blob/5ad73a2126a045f1be5a8ffa5cbcca7d996a3bdd/PQZcash/Hinoki/ZK/PruneCheck.lean).
//! Level zero tests independence on the independent reserve. Level one tests
//! independence on the prefix before the block pads. The attempt supplies
//! public challenges, query positions and opening weights.

use alloc::{vec, vec::Vec};

use super::{
    F, FIRST_FOLD_LOG, NovelBasis, ceil_log2,
    fixed_mask::{Layout, RESERVED_PAD_WORDS},
};

/// A tensor functional, from the lowest coordinate bit to the highest.
/// Its coefficient at a coordinate is the product of its set-bit factors.
/// The occupied prefix contains the unit-bit coordinate for every stored
/// factor, so comparison of the factors tests equality on the whole prefix.
#[derive(Clone, PartialEq, Eq)]
struct Point(Vec<F>);

impl Point {
    fn new(basis: &NovelBasis, log: usize, lanes_log: usize, mut point: F) -> Self {
        let mut factors = Vec::with_capacity(log);
        for _ in 0..lanes_log {
            factors.push(point);
            point = point.square();
        }
        factors.extend(basis.factors(log - lanes_log, point));
        Self(factors)
    }

    fn tail(&self) -> Self {
        Self(self.0[1..].to_vec())
    }
}

fn coefficients(factors: &[F], len: usize) -> Vec<F> {
    let mut values = Vec::with_capacity(len);
    values.push(F::ONE);
    for &factor in factors {
        let take = values.len().min(len - values.len());
        for i in 0..take {
            values.push(values[i] * factor);
        }
    }
    debug_assert_eq!(values.len(), len);
    values
}

struct RowBasis {
    pivots: Vec<Option<Vec<F>>>,
    rank: usize,
}

impl RowBasis {
    fn new(width: usize) -> Self {
        Self {
            pivots: vec![None; width],
            rank: 0,
        }
    }

    fn reduce_at(row: &mut [F], pivot_row: &[F]) {
        let scale = row[0];
        for (value, &pivot) in row.iter_mut().zip(pivot_row) {
            *value += scale * pivot;
        }
    }

    /// Insert a row and report whether it increased the rank.
    fn insert(&mut self, mut row: Vec<F>) -> bool {
        debug_assert_eq!(row.len(), self.pivots.len());
        for (index, pivot) in self.pivots.iter_mut().enumerate() {
            let leading = row[index];
            if leading == F::ZERO {
                continue;
            }
            if let Some(pivot) = pivot {
                Self::reduce_at(&mut row[index..], pivot);
            } else {
                let inverse = leading.inverse();
                *pivot = Some(row[index..].iter().map(|&value| value * inverse).collect());
                self.rank += 1;
                return true;
            }
        }
        false
    }

    /// Coordinates in the quotient by the rows already inserted.
    fn remainder(&self, mut row: Vec<F>) -> Vec<F> {
        for (index, pivot) in self.pivots.iter().enumerate() {
            if let Some(pivot) = pivot
                && row[index] != F::ZERO
            {
                Self::reduce_at(&mut row[index..], pivot);
            }
        }
        row.into_iter()
            .zip(&self.pivots)
            .filter_map(|(value, pivot)| pivot.is_none().then_some(value))
            .collect()
    }
}

/// The opened columns span the same subspace in every lane. Eliminate them
/// once and test the other rows in the quotient. Group upper functionals by
/// equality on the whole occupied message.
struct RoundRank {
    columns: Vec<Point>,
    column_span: RowBasis,
    other: RowBasis,
    width: usize,
    lanes_log: usize,
}

impl RoundRank {
    fn new(columns: &[Point], width: usize, lanes_log: usize) -> Option<Self> {
        let mut distinct = Vec::new();
        let mut column_span = RowBasis::new(width);
        for column in columns {
            if !distinct.contains(column) {
                if !column_span.insert(coefficients(&column.0, width)) {
                    return None;
                }
                distinct.push(column.clone());
            }
        }
        let other = RowBasis::new((width - column_span.rank) << lanes_log);
        Some(Self {
            columns: distinct,
            column_span,
            other,
            width,
            lanes_log,
        })
    }

    fn project_tensor(&self, point: &Point) -> Vec<F> {
        let (directions, base) = point.0.split_at(self.lanes_log);
        let base = self.column_span.remainder(coefficients(base, self.width));
        let lanes = coefficients(directions, 1 << self.lanes_log);
        base.iter()
            .flat_map(|&value| lanes.iter().map(move |&lane| value * lane))
            .collect()
    }

    fn insert_grouped<'a>(&mut self, rows: impl IntoIterator<Item = &'a Point>) -> bool {
        let mut distinct = Vec::new();
        for point in rows {
            let (directions, base) = point.0.split_at(self.lanes_log);
            let is_opened_lane = directions.iter().all(|&direction| direction == F::ZERO)
                && self.columns.iter().any(|column| column.0 == base);
            if is_opened_lane || distinct.contains(&point) {
                continue;
            }
            distinct.push(point);
            if !self.insert_tensor(point) {
                return false;
            }
        }
        true
    }

    fn insert_tensor(&mut self, point: &Point) -> bool {
        self.other.insert(self.project_tensor(point))
    }

    fn insert_weight_half(&mut self, weights: &[[F; 2]], half: usize) -> bool {
        let lanes = 1 << self.lanes_log;
        let stride = self.width - self.column_span.rank;
        let mut reduced = vec![F::ZERO; stride * lanes];
        for lane in 0..lanes {
            let column = weights.iter().skip(lane).step_by(lanes).map(|w| w[half]);
            let remainder = self.column_span.remainder(column.collect());
            for (index, value) in remainder.into_iter().enumerate() {
                reduced[index * lanes + lane] = value;
            }
        }
        self.other.insert(reduced)
    }
}

struct Round {
    challenge: F,
    scale: F,
    deep: Vec<(Point, F)>,
    weights: Vec<F>,
}

struct BatchedPoint {
    point: Point,
    weight: F,
    link: Option<F>,
}

fn delta(challenge: F, direction: F) -> F {
    challenge + (F::ONE + challenge) * direction
}

fn link_rank(batched: &[BatchedPoint], challenge: F, last: bool) -> bool {
    let dimension = if last { 3 } else { 2 };
    let mut span = RowBasis::new(dimension);
    for point in batched {
        if let Some(link) = point.link {
            let direction = point.point.0[0];
            let skew = delta(challenge, direction);
            let mut row = vec![link * skew, point.weight * skew];
            if last {
                row.push(point.weight * (F::ONE + direction));
            }
            span.insert(row);
            if span.rank == dimension {
                return true;
            }
        }
    }
    false
}

pub(super) struct FoldCoins<'a> {
    pub(super) challenge: F,
    pub(super) points: &'a [F],
    pub(super) interleaved_log: usize,
    pub(super) batch: &'a [F],
}

pub(super) struct OpeningCheck {
    occupied: usize,
    final_lanes: usize,
    low_words: usize,
    binding: Vec<BatchedPoint>,
    rounds: [Vec<Round>; 2],
    opened: [Vec<Point>; 2],
    switch_pins: Vec<Point>,
    nonzero: bool,
    rejected_zero: bool,
}

impl OpeningCheck {
    pub(super) fn new(layout: &Layout) -> Self {
        Self {
            occupied: layout.message_end(),
            final_lanes: layout.final_lanes,
            low_words: layout.lane_end() / layout.final_lanes,
            binding: Vec::new(),
            rounds: [Vec::new(), Vec::new()],
            opened: [Vec::new(), Vec::new()],
            switch_pins: Vec::new(),
            nonzero: true,
            rejected_zero: false,
        }
    }

    pub(super) fn reject_zero(&mut self) {
        self.rejected_zero = true;
    }

    pub(super) fn rejected_zero(&self) -> bool {
        self.rejected_zero
    }

    pub(super) fn bind(&mut self, basis: &NovelBasis, points: &[F], batch: &[F]) {
        self.nonzero &= !batch.contains(&F::ZERO);
        self.binding = points
            .iter()
            .zip(&batch[1..])
            .map(|(&point, &weight)| BatchedPoint {
                point: Point::new(basis, ceil_log2(self.occupied), FIRST_FOLD_LOG, point),
                weight,
                link: None,
            })
            .collect();
    }

    /// The second-level test reads both halves of the weights before a fold.
    pub(super) fn weights_prefix(&self, level: usize, weights: &[F]) -> Vec<F> {
        if level == 1 && !self.full_support() {
            let lanes = (self.final_lanes >> FIRST_FOLD_LOG) >> self.rounds[1].len();
            weights[..self.low_words * lanes].to_vec()
        } else {
            Vec::new()
        }
    }

    pub(super) fn record_fold(
        &mut self,
        basis: &NovelBasis,
        level: usize,
        coins: FoldCoins<'_>,
        weights: Vec<F>,
    ) {
        let FoldCoins {
            challenge,
            points,
            interleaved_log,
            batch,
        } = coins;
        self.nonzero &= challenge != F::ZERO && !batch.contains(&F::ZERO);
        let folds = self.rounds[0].len() + self.rounds[1].len() + 1;
        let log = ceil_log2(self.occupied >> folds);
        let deep = points
            .iter()
            .zip(&batch[1..])
            .map(|(&point, &scale)| (Point::new(basis, log, interleaved_log, point), scale))
            .collect();
        self.rounds[level].push(Round {
            challenge,
            scale: batch[0],
            deep,
            weights,
        });
    }

    pub(super) fn record_queries(&mut self, basis: &NovelBasis, level: usize, positions: &[usize]) {
        let folds = self.rounds[0].len() + self.rounds[1].len();
        let log = ceil_log2(self.occupied >> folds);
        self.opened[level] = positions
            .iter()
            .map(|&position| Point::new(basis, log, 0, F::from_bits(position as u128)))
            .collect();
    }

    pub(super) fn record_switch(&mut self, basis: &NovelBasis, pins: &[F], batch: &[F]) {
        self.nonzero &= !batch.contains(&F::ZERO);
        let log = ceil_log2(self.occupied >> FIRST_FOLD_LOG);
        self.switch_pins = pins
            .iter()
            .map(|&point| Point::new(basis, log, 0, point))
            .collect();
    }

    fn first_level(&self, mut batched: Vec<BatchedPoint>) -> bool {
        for (fold, round) in self.rounds[0].iter().enumerate() {
            let lanes_log = FIRST_FOLD_LOG - fold - 1;
            if fold != 0 && !link_rank(&batched, round.challenge, lanes_log == 0) {
                return false;
            }
            let Some(mut rank) = RoundRank::new(
                &self.opened[0],
                RESERVED_PAD_WORDS >> FIRST_FOLD_LOG,
                lanes_log,
            ) else {
                return false;
            };
            if !rank.insert_grouped(round.deep.iter().map(|(point, _)| point)) {
                return false;
            }
            for entry in &mut batched {
                let direction = entry.point.0[0];
                let skew = delta(round.challenge, direction);
                entry.point = entry.point.tail();
                if skew == F::ZERO || !rank.insert_tensor(&entry.point) {
                    return false;
                }
                let even = F::ONE + direction;
                let theta = F::ONE + round.challenge * even;
                entry.link = Some(entry.weight * even.square() * skew.inverse());
                entry.weight *= round.scale * theta;
            }
            batched.extend(round.deep.iter().map(|(point, scale)| BatchedPoint {
                point: point.clone(),
                weight: *scale,
                link: None,
            }));
        }
        true
    }

    fn second_level(&self) -> bool {
        let second_log = self.rounds[1].len();
        let last_deep = self.rounds[0]
            .last()
            .unwrap()
            .deep
            .iter()
            .map(|(point, _)| point);
        let mut singles: Vec<_> = self
            .switch_pins
            .iter()
            .chain(&self.opened[0])
            .chain(last_deep)
            .filter(|point| {
                !self.opened[1]
                    .iter()
                    .any(|column| column.0 == point.0[second_log..])
            })
            .cloned()
            .collect();
        for (fold, round) in self.rounds[1].iter().enumerate() {
            let lanes_log = second_log - fold - 1;
            let Some(mut rank) = RoundRank::new(&self.opened[1], self.low_words, lanes_log) else {
                return false;
            };
            let tails: Vec<_> = singles.iter().map(Point::tail).collect();
            if !rank.insert_grouped(round.deep.iter().map(|(point, _)| point).chain(&tails)) {
                return false;
            }
            let halves = round.weights.as_chunks::<2>().0;
            if !rank.insert_weight_half(halves, 0) || !rank.insert_weight_half(halves, 1) {
                return false;
            }
            let carried = singles.iter().enumerate().filter_map(|(i, point)| {
                let direction = point.0[0];
                let shares_tail = singles
                    .iter()
                    .enumerate()
                    .any(|(j, other)| direction != other.0[0] && tails[i] == tails[j]);
                (delta(round.challenge, direction) == F::ZERO || shares_tail)
                    .then(|| tails[i].clone())
            });
            singles = round
                .deep
                .iter()
                .map(|(point, _)| point.clone())
                .chain(carried)
                .collect();
        }
        true
    }

    pub(super) fn accepts(mut self) -> bool {
        let batched = core::mem::take(&mut self.binding);
        self.nonzero && self.first_level(batched) && (self.full_support() || self.second_level())
    }

    /// When there are no shared block pads the first folds send the pads
    /// onto the entire second-stage message (Lean's coversSNoBlockPads).
    fn full_support(&self) -> bool {
        self.low_words * self.final_lanes == self.occupied
    }
}

#[cfg(test)]
mod tests {
    use super::super::interleaved_evaluation_weights;
    use super::*;

    #[test]
    fn points_match_the_prover_basis_on_the_occupied_prefix() {
        let occupied = 35 * 16;
        let log = ceil_log2(occupied);
        let basis = NovelBasis::new(log);
        let point = F::from_bits(0x23);
        for lanes_log in [0, FIRST_FOLD_LOG - 1, FIRST_FOLD_LOG] {
            let actual = Point::new(&basis, log, lanes_log, point);
            let expected = interleaved_evaluation_weights(&basis, log, lanes_log, point);
            assert_eq!(coefficients(&actual.0, occupied), expected[..occupied]);
        }
    }

    #[test]
    fn rank_groups_full_rows_and_keeps_the_opened_column_in_every_lane() {
        let column = Point(vec![F::ONE, F::from_bits(3)]);
        let opened = Point(vec![F::ZERO, F::ONE, F::from_bits(3)]);
        let independent = Point(vec![F::from_bits(2), F::from_bits(5), F::from_bits(7)]);
        let mut rank = RoundRank::new(&[column], 3, 1).unwrap();
        assert!(rank.insert_grouped([&opened, &independent, &independent]));
        assert!(!rank.insert_tensor(&independent));
    }

    #[test]
    fn distinct_full_rows_that_agree_on_the_pad_slice_fail() {
        let first = Point(vec![F::from_bits(2), F::from_bits(3)]);
        let second = Point(vec![F::from_bits(2), F::from_bits(4)]);
        let mut rank = RoundRank::new(&[], 2, 0).unwrap();
        assert!(!rank.insert_grouped([&first, &second]));
    }
}
