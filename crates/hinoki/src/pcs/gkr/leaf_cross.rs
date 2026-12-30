//! Reuse cross sums across the first three rounds on the witness leaves.

use alloc::vec::Vec;

use super::{F, FOLD_LOG, FastBitLinearMap, Forest, ProductSum, equality_table};
use crate::binary_field;
use crate::multicore::TheBestReduce;
#[cfg(feature = "multicore")]
use crate::multicore::prelude::*;

const CORNERS: usize = 8;
const BLOCK_ROWS: usize = 64;

pub(super) struct CrossSums([[F; CORNERS]; CORNERS]);

#[derive(Default)]
struct Accumulator {
    left: [ProductSum; CORNERS],
    right: [ProductSum; CORNERS],
    cross: [[ProductSum; CORNERS]; CORNERS],
}

impl Accumulator {
    fn finish(self) -> [[F; CORNERS]; CORNERS] {
        let left = self.left.map(ProductSum::sum);
        let right = self.right.map(ProductSum::sum);
        let cross = self.cross.map(|row| row.map(ProductSum::sum));
        core::array::from_fn(|i| core::array::from_fn(|j| left[i] + right[j] + cross[i][j]))
    }
}

impl CrossSums {
    pub(super) fn new(forest: &Forest<'_>, point: &[F]) -> Self {
        let (column_point, rest) = point.split_at(forest.shape.columns_log);
        let (fold_point, row_point) = rest.split_at(FOLD_LOG);
        let columns = FastBitLinearMap::new(&equality_table(column_point)[..forest.lanes.columns]);
        let folds = equality_table(fold_point);
        let rows = equality_table(row_point);
        let stride = forest.shape.rows() / (2 * CORNERS);
        #[cfg(feature = "multicore")]
        let blocks = rows.par_chunks(BLOCK_ROWS);
        #[cfg(not(feature = "multicore"))]
        let blocks = rows.chunks(BLOCK_ROWS);

        let mut terms = blocks
            .enumerate()
            .map(|(block, row_weights)| {
                let mut acc = Accumulator::default();
                for (i, &row_weight) in row_weights.iter().enumerate() {
                    let row = block * BLOCK_ROWS + i;
                    let left_rows = core::array::from_fn::<_, CORNERS, _>(|i| row + i * stride);
                    let right_rows = left_rows.map(|r| r + CORNERS * stride);
                    let mut left_sums = [F::ZERO; CORNERS];
                    let mut right_sums = [F::ZERO; CORNERS];
                    let mut intersections = [[F::ZERO; CORNERS]; CORNERS];
                    let col_blocks = forest.lanes.columns.div_ceil(64);
                    macro_rules! eval_single_block {
                        ($n:expr) => {{
                            let left = left_rows.map(|r| forest.mask(r, 0));
                            let right = right_rows.map(|r| forest.mask(r, 0));
                            for i in 0..CORNERS {
                                left_sums[i] = columns.at_u64_fixed::<$n>(left[i]);
                                right_sums[i] = columns.at_u64_fixed::<$n>(right[i]);
                                for (sum, &r) in intersections[i].iter_mut().zip(&right) {
                                    *sum = columns.at_u64_fixed::<$n>(left[i] & r);
                                }
                            }
                        }};
                    }
                    if col_blocks == 1 {
                        match columns.num_tables() {
                            4 => eval_single_block!(4),
                            5 => eval_single_block!(5),
                            6 => eval_single_block!(6),
                            7 => eval_single_block!(7),
                            8 => eval_single_block!(8),
                            _ => {
                                let left = left_rows.map(|r| forest.mask(r, 0));
                                let right = right_rows.map(|r| forest.mask(r, 0));
                                for i in 0..CORNERS {
                                    left_sums[i] = columns.at_u64(0, left[i]);
                                    right_sums[i] = columns.at_u64(0, right[i]);
                                    for (sum, &r) in intersections[i].iter_mut().zip(&right) {
                                        *sum = columns.at_u64(0, left[i] & r);
                                    }
                                }
                            }
                        }
                    } else {
                        for col_block in 0..col_blocks {
                            let left = left_rows.map(|r| forest.mask(r, col_block));
                            let right = right_rows.map(|r| forest.mask(r, col_block));
                            let offset = 8 * col_block;
                            for i in 0..CORNERS {
                                left_sums[i] += columns.at_u64(offset, left[i]);
                                right_sums[i] += columns.at_u64(offset, right[i]);
                                for (sum, &r) in intersections[i].iter_mut().zip(&right) {
                                    *sum += columns.at_u64(offset, left[i] & r);
                                }
                            }
                        }
                    }
                    if binary_field::opt_f_enabled() && forest.images.len() == 2 {
                        let [scale0, scale1] = binary_field::independent_products(
                            [row_weight; 2],
                            [folds[0], folds[1]],
                        );
                        let raw_left0 = left_rows.map(|r| F::ONE + forest.images.at(0, r));
                        let raw_left1 = left_rows.map(|r| F::ONE + forest.images.at(1, r));
                        let mut left0 = [F::ZERO; CORNERS];
                        let mut left1 = [F::ZERO; CORNERS];
                        binary_field::mul_scalar_into(&raw_left0, &mut left0, scale0);
                        binary_field::mul_scalar_into(&raw_left1, &mut left1, scale1);
                        let right0 = right_rows.map(|r| F::ONE + forest.images.at(0, r));
                        let right1 = right_rows.map(|r| F::ONE + forest.images.at(1, r));
                        binary_field::gkr_cross_sums_2fold(
                            &mut acc.left,
                            &mut acc.right,
                            &mut acc.cross,
                            &left0,
                            &right0,
                            scale0,
                            &left1,
                            &right1,
                            scale1,
                            &left_sums,
                            &right_sums,
                            &intersections,
                        );
                    } else {
                        for (fold, &fold_weight) in
                            folds.iter().enumerate().take(forest.images.len())
                        {
                            let scale = row_weight * fold_weight;
                            let left =
                                left_rows.map(|r| (F::ONE + forest.images.at(fold, r)) * scale);
                            let right = right_rows.map(|r| F::ONE + forest.images.at(fold, r));
                            for i in 0..CORNERS {
                                acc.left[i].add(left[i], left_sums[i]);
                                acc.right[i].add(scale * right[i], right_sums[i]);
                                for (j, &r) in right.iter().enumerate() {
                                    acc.cross[i][j].add(left[i], r * intersections[i][j]);
                                }
                            }
                        }
                    }
                }
                acc.finish()
            })
            .the_best_reduce(
                || [[F::ZERO; CORNERS]; CORNERS],
                |mut a, b| {
                    for (x, y) in a.as_flattened_mut().iter_mut().zip(b.into_iter().flatten()) {
                        *x += y;
                    }
                    a
                },
            );
        // Include the constant-one component from the full grid, including
        // the omitted lanes. All Boolean equality weights sum to one.
        for value in terms.as_flattened_mut() {
            *value += F::ONE;
        }
        Self(terms)
    }
}

impl CrossSums {
    /// Contract the corner products with the coordinates above and below
    /// this round. The current coordinate selects its endpoint and slope.
    pub(super) fn round(&self, previous: &[F], remaining: &[F], end: usize) -> [F; 2] {
        let previous: Vec<_> = previous.iter().rev().copied().collect();
        let bound = equality_table(&previous);
        let rest = equality_table(remaining);
        let half = rest.len();
        let stride = 2 * half;
        debug_assert_eq!(bound.len() * stride, CORNERS);
        let mut result = [F::ZERO; 2];
        for (low, &lower_weight) in rest.iter().enumerate() {
            for (a, &left) in bound.iter().enumerate() {
                for (b, &right) in bound.iter().enumerate() {
                    let weight = lower_weight * left * right;
                    let row = a * stride + low;
                    let col = b * stride + low;
                    result[0] += weight * self.0[row + end * half][col + end * half];
                    result[1] += weight
                        * (self.0[row][col]
                            + self.0[row + half][col]
                            + self.0[row][col + half]
                            + self.0[row + half][col + half]);
                }
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Packed, Shape};
    use super::*;

    #[test]
    fn cross_sums_match_three_leaf_rounds() {
        for (column_log, active_columns) in [(0, 1), (2, 3), (6, 44), (7, 88)] {
            let shape = Shape::new(7, column_log).unwrap();
            let mut witness = Packed::new(1 << shape.log_bits());
            for (i, word) in witness.words.iter_mut().enumerate() {
                *word = (i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            }
            let images: Vec<Vec<F>> = (0..super::super::ARITHMETIC_FOLDS)
                .map(|fold| {
                    (0..shape.rows())
                        .map(|row| F::from_bits((row + fold * 83 + 1) as u128 * 0x8514_fc42))
                        .collect()
                })
                .collect();
            let forest = Forest::new(
                shape,
                super::super::Images::Stored(&images),
                &witness,
                active_columns,
                super::super::WitnessProducts::Stream,
            );
            let mut point: Vec<_> = (0..shape.log_bits() + FOLD_LOG - 4)
                .map(|i| F::from_bits((i as u128 + 1) * 0x1_74aa_6845))
                .collect();
            let tail_len = point.len();
            let sums = CrossSums::new(&forest, &point);
            point.extend([F::from_bits(0x3378), F::ZERO, F::from_bits(0x23d6)]);
            let mut challenges = Vec::new();
            for i in 0..3 {
                let end = usize::from(point.pop().unwrap() == F::ZERO);
                let expected = match challenges.as_slice() {
                    [] => forest.leaf_round(&point, end),
                    [first] => forest.leaf_second_round(&point, end, *first),
                    [first, second] => forest.packed_round(
                        super::super::PackedLayer::bound_leaves(*first, *second),
                        &point,
                        end == 1,
                    ),
                    _ => unreachable!(),
                };
                assert_eq!(sums.round(&challenges, &point[tail_len..], end), expected);
                challenges.push(F::from_bits(0xc951 << i));
            }
        }
    }
}
