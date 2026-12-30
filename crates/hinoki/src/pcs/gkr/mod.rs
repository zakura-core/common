//! Batched GKR for the product trees of the integer folds. Tree tables are
//! indexed by column, fold, then row, from least to most significant.

use alloc::{vec, vec::Vec};

use super::{
    super::binary_field::{self, ProductSum, equality_table, interpolate},
    ARITHMETIC_FOLDS, Exchange, F, FOLD_LANES, FOLD_LOG, Packed, Shape,
};
use crate::multicore::{TheBestReduce, prelude::*};

/// Byte-table binary linear form with unrolled 64-bit mask lookup.
pub(super) struct FastBitLinearMap {
    tables: Vec<[F; 256]>,
}

impl FastBitLinearMap {
    pub(super) fn new(coefficients: &[F]) -> Self {
        let tables = coefficients
            .chunks(8)
            .map(|bits| {
                let mut table = [F::ZERO; 256];
                for (i, &bit) in bits.iter().enumerate() {
                    let n = 1 << i;
                    for j in 0..n {
                        table[j + n] = table[j] + bit;
                    }
                }
                for i in (1 << bits.len())..table.len() {
                    table[i] = table[i % (1 << bits.len())];
                }
                table
            })
            .collect();
        Self { tables }
    }

    #[inline(always)]
    pub(super) fn num_tables(&self) -> usize {
        self.tables.len()
    }

    #[inline(always)]
    pub(super) fn at_u64_fixed<const N: usize>(&self, mask: u64) -> F {
        let t = &self.tables;
        match N {
            0 => F::ZERO,
            1 => t[0][(mask & 0xff) as usize],
            2 => t[0][(mask & 0xff) as usize] + t[1][((mask >> 8) & 0xff) as usize],
            3 => {
                t[0][(mask & 0xff) as usize]
                    + t[1][((mask >> 8) & 0xff) as usize]
                    + t[2][((mask >> 16) & 0xff) as usize]
            }
            4 => {
                (t[0][(mask & 0xff) as usize] + t[1][((mask >> 8) & 0xff) as usize])
                    + (t[2][((mask >> 16) & 0xff) as usize] + t[3][((mask >> 24) & 0xff) as usize])
            }
            5 => {
                (t[0][(mask & 0xff) as usize] + t[1][((mask >> 8) & 0xff) as usize])
                    + (t[2][((mask >> 16) & 0xff) as usize] + t[3][((mask >> 24) & 0xff) as usize])
                    + t[4][((mask >> 32) & 0xff) as usize]
            }
            6 => {
                (t[0][(mask & 0xff) as usize] + t[1][((mask >> 8) & 0xff) as usize])
                    + (t[2][((mask >> 16) & 0xff) as usize] + t[3][((mask >> 24) & 0xff) as usize])
                    + (t[4][((mask >> 32) & 0xff) as usize] + t[5][((mask >> 40) & 0xff) as usize])
            }
            7 => {
                (t[0][(mask & 0xff) as usize] + t[1][((mask >> 8) & 0xff) as usize])
                    + (t[2][((mask >> 16) & 0xff) as usize] + t[3][((mask >> 24) & 0xff) as usize])
                    + (t[4][((mask >> 32) & 0xff) as usize] + t[5][((mask >> 40) & 0xff) as usize])
                    + t[6][((mask >> 48) & 0xff) as usize]
            }
            _ => {
                ((t[0][(mask & 0xff) as usize] + t[1][((mask >> 8) & 0xff) as usize])
                    + (t[2][((mask >> 16) & 0xff) as usize] + t[3][((mask >> 24) & 0xff) as usize]))
                    + ((t[4][((mask >> 32) & 0xff) as usize]
                        + t[5][((mask >> 40) & 0xff) as usize])
                        + (t[6][((mask >> 48) & 0xff) as usize]
                            + t[7][((mask >> 56) & 0xff) as usize]))
            }
        }
    }

    #[inline(always)]
    pub(super) fn at_u64(&self, offset: usize, mask: u64) -> F {
        let t = &self.tables[offset..];
        match t.len() {
            0 => F::ZERO,
            1 => t[0][(mask & 0xff) as usize],
            2 => t[0][(mask & 0xff) as usize] + t[1][((mask >> 8) & 0xff) as usize],
            3 => {
                t[0][(mask & 0xff) as usize]
                    + t[1][((mask >> 8) & 0xff) as usize]
                    + t[2][((mask >> 16) & 0xff) as usize]
            }
            4 => {
                (t[0][(mask & 0xff) as usize] + t[1][((mask >> 8) & 0xff) as usize])
                    + (t[2][((mask >> 16) & 0xff) as usize] + t[3][((mask >> 24) & 0xff) as usize])
            }
            5 => {
                (t[0][(mask & 0xff) as usize] + t[1][((mask >> 8) & 0xff) as usize])
                    + (t[2][((mask >> 16) & 0xff) as usize] + t[3][((mask >> 24) & 0xff) as usize])
                    + t[4][((mask >> 32) & 0xff) as usize]
            }
            6 => {
                (t[0][(mask & 0xff) as usize] + t[1][((mask >> 8) & 0xff) as usize])
                    + (t[2][((mask >> 16) & 0xff) as usize] + t[3][((mask >> 24) & 0xff) as usize])
                    + (t[4][((mask >> 32) & 0xff) as usize] + t[5][((mask >> 40) & 0xff) as usize])
            }
            7 => {
                (t[0][(mask & 0xff) as usize] + t[1][((mask >> 8) & 0xff) as usize])
                    + (t[2][((mask >> 16) & 0xff) as usize] + t[3][((mask >> 24) & 0xff) as usize])
                    + (t[4][((mask >> 32) & 0xff) as usize] + t[5][((mask >> 40) & 0xff) as usize])
                    + t[6][((mask >> 48) & 0xff) as usize]
            }
            _ => {
                ((t[0][(mask & 0xff) as usize] + t[1][((mask >> 8) & 0xff) as usize])
                    + (t[2][((mask >> 16) & 0xff) as usize] + t[3][((mask >> 24) & 0xff) as usize]))
                    + ((t[4][((mask >> 32) & 0xff) as usize]
                        + t[5][((mask >> 40) & 0xff) as usize])
                        + (t[6][((mask >> 48) & 0xff) as usize]
                            + t[7][((mask >> 56) & 0xff) as usize]))
            }
        }
    }
}

/// The row images of the integer folds, by fold and row.
#[derive(Clone, Copy)]
pub(super) enum Images<'a> {
    Stored(&'a [Vec<F>]),
    /// Recomputed on each read: `(folds, image)`. The low-memory prover
    /// trades the two row tables for these products.
    Computed(usize, &'a (dyn Fn(usize, usize) -> F + Sync)),
}

impl Images<'_> {
    pub(super) fn len(self) -> usize {
        match self {
            Self::Stored(images) => images.len(),
            Self::Computed(folds, _) => folds,
        }
    }

    /// The image of `fold` at `row`.
    #[inline]
    pub(super) fn at(self, fold: usize, row: usize) -> F {
        match self {
            Self::Stored(images) => images[fold][row],
            Self::Computed(_, image) => image(fold, row),
        }
    }
}

struct Forest<'a> {
    shape: Shape,
    lanes: ActiveLanes,
    images: Images<'a>,
    witness: &'a Packed,
    columns: Vec<Vec<u64>>,
    internal: Vec<Vec<F>>,
    eighth_products: Option<Vec<F>>,
}

#[derive(Clone, Copy)]
struct ActiveLanes {
    full_columns: usize,
    columns: usize,
    folds: usize,
}

impl ActiveLanes {
    fn full(columns_log: usize, folds: usize) -> Self {
        let columns = 1 << columns_log;
        Self {
            full_columns: columns,
            columns,
            folds,
        }
    }

    fn count(self) -> usize {
        self.columns * self.folds
    }

    fn index(self, compact: usize) -> usize {
        let (fold, column) = (compact / self.columns, compact % self.columns);
        fold * self.full_columns + column
    }

    fn compact(self, values: &mut Vec<F>) {
        let width = self.full_columns * FOLD_LANES;
        let rows = values.len() / width;
        let active = self.count();
        for row in 0..rows {
            for fold in 0..self.folds {
                let start = row * width + fold * self.full_columns;
                let destination = row * active + fold * self.columns;
                values.copy_within(start..start + self.columns, destination);
            }
        }
        values.truncate(rows * active);
    }

    fn unit_weight(self, point: &[F]) -> F {
        let (columns, folds) = point.split_at(self.full_columns.ilog2() as usize);
        let omitted_folds = unit_lane_weight(folds, self.folds);
        if self.columns == self.full_columns {
            return omitted_folds;
        }
        let omitted_columns = equality_table(columns)[self.columns..]
            .iter()
            .fold(F::ZERO, |sum, &weight| sum + weight);
        omitted_folds + (F::ONE + omitted_folds) * omitted_columns
    }
}

#[derive(Clone, Copy)]
#[allow(clippy::large_enum_variant)]
enum PackedLayer {
    QuarterProducts,
    EighthProducts,
    BoundPairs(F),
    BoundLeaves { weights: [[F; 4]; 4], groups: usize },
}

impl PackedLayer {
    fn rows(self, shape: Shape) -> usize {
        match self {
            Self::EighthProducts => shape.rows() / 8,
            Self::BoundLeaves { groups, .. } => shape.rows() / (4 * groups),
            _ => shape.rows() / 4,
        }
    }

    fn bound_leaves(first: F, second: F) -> Self {
        let mut weights = [[F::ZERO; 4]; 4];
        weights[0] = [
            (F::ONE + first) * (F::ONE + second),
            (F::ONE + first) * second,
            first * (F::ONE + second),
            first * second,
        ];
        Self::BoundLeaves { weights, groups: 1 }
    }

    fn bind_leaves(self, at: F) -> Self {
        let Self::BoundLeaves { weights, groups } = self else {
            unreachable!("only leaves are linear in the packed bits");
        };
        let mut bound = [[F::ZERO; 4]; 4];
        for (i, weight) in weights[..groups].iter().enumerate() {
            bound[2 * i + 1] = weight.map(|w| w * at);
            bound[2 * i] = core::array::from_fn(|j| weight[j] + bound[2 * i + 1][j]);
        }
        Self::BoundLeaves {
            weights: bound,
            groups: 2 * groups,
        }
    }
}

impl<'a> Forest<'a> {
    fn new(
        shape: Shape,
        images: Images<'a>,
        witness: &'a Packed,
        active_columns: usize,
        products: WitnessProducts,
    ) -> Self {
        let lanes = ActiveLanes {
            columns: active_columns,
            ..ActiveLanes::full(shape.columns_log, images.len())
        };
        // Transpose groups of 64 columns into row masks. Grids with fewer
        // than eight columns can read the bits directly.
        let columns = if active_columns >= 8 {
            let num_blocks = active_columns.div_ceil(64);
            let words = shape.rows() / 64;
            let build_block = |block: usize| {
                let mut rows = vec![0u64; shape.rows()];
                let start = block * 64;
                let end = (start + 64).min(active_columns);
                let columns = &witness.words[start * words..end * words];
                let fill_tiles = |base_tile: usize, out: &mut [u64]| {
                    for (t, chunk) in out.as_chunks_mut::<64>().0.iter_mut().enumerate() {
                        let tile = base_tile + t;
                        for (word, column) in chunk.iter_mut().zip(columns.chunks_exact(words)) {
                            *word = column[tile];
                        }
                        transpose(chunk);
                    }
                };
                #[cfg(feature = "multicore")]
                if num_blocks == 1 && words >= 64 && crate::multicore::current_num_threads() > 1 {
                    const TILES_PER_TASK: usize = 32;
                    rows.par_chunks_mut(64 * TILES_PER_TASK)
                        .enumerate()
                        .for_each(|(chunk_idx, out)| {
                            fill_tiles(chunk_idx * TILES_PER_TASK, out);
                        });
                } else {
                    fill_tiles(0, &mut rows);
                }
                #[cfg(not(feature = "multicore"))]
                fill_tiles(0, &mut rows);
                rows
            };
            if num_blocks > 1 {
                (0..num_blocks).into_par_iter().map(build_block).collect()
            } else {
                (0..num_blocks).map(build_block).collect()
            }
        } else {
            Vec::new()
        };

        let mut forest = Self {
            shape,
            lanes,
            images,
            witness,
            columns,
            internal: Vec::with_capacity(shape.rows_log - 4),
            eighth_products: None,
        };
        let mul_layer = |left: &[F], right: &[F]| -> Vec<F> {
            let mut out = vec![F::ZERO; left.len()];
            if crate::binary_field::opt_f_enabled() {
                #[cfg(feature = "multicore")]
                {
                    const PAR_MIN: usize = 32768;
                    if left.len() >= PAR_MIN && crate::multicore::current_num_threads() > 1 {
                        let threads = crate::multicore::current_num_threads();
                        let chunk = (left.len() / (threads * 2)).max(4096);
                        left.par_chunks(chunk)
                            .zip(right.par_chunks(chunk))
                            .zip(out.par_chunks_mut(chunk))
                            .for_each(|((l, r), o)| binary_field::mul_slices(l, r, o));
                        return out;
                    }
                }
                binary_field::mul_slices(left, right, &mut out);
                out
            } else {
                left.into_par_iter()
                    .zip(right)
                    .map(|(&a, &b)| a * b)
                    .collect()
            }
        };
        // Reuse the eighth products in the reduction when it also uses a
        // dense layer. The streaming path keeps only the smaller parents.
        let rows = shape.rows() / 16;
        let parents = if matches!(products, WitnessProducts::Reuse) {
            let children = forest.materialize_packed_rows(PackedLayer::EighthProducts);
            let (left, right) = children.split_at(children.len() / 2);
            let parents = mul_layer(left, right);
            forest.eighth_products = Some(children);
            parents
        } else {
            forest.fold_packed_rows(
                PackedLayer::EighthProducts,
                rows,
                |row| [row, row + rows],
                |a, b| a * b,
            )
        };
        forest.internal.push(parents);
        for _ in 4..shape.rows_log - 1 {
            let children = forest.internal.last().unwrap();
            let (left, right) = children.split_at(children.len() / 2);
            let layer = mul_layer(left, right);
            forest.internal.push(layer);
        }
        forest
    }

    #[inline]
    fn mask(&self, row: usize, block: usize) -> u64 {
        if self.columns.is_empty() {
            (0..self.lanes.columns).fold(0, |mask, col| {
                mask | (u64::from(self.witness.bit(col * self.shape.rows() + row)) << col)
            })
        } else {
            self.columns[block][row]
        }
    }

    /// At a given row and fold, each binary leaf selects either one or
    /// the row image. Reuse the field values for each bit pattern across
    /// all columns. When `XOR` is true, XOR into `output` instead of overwriting.
    fn fill_leaf_row_mode<const ROWS: usize, const CASES: usize, const XOR: bool>(
        &self,
        output: &mut [F],
        rows: [usize; ROWS],
        cases: [[F; CASES]; ARITHMETIC_FOLDS],
    ) {
        debug_assert!(ROWS <= 4 && CASES == 1 << ROWS);
        let width = self.lanes.columns;
        let n_folds = self.images.len();
        if n_folds == 2 {
            let (out0, out1) = output.split_at_mut(width);
            let table0 = &cases[0];
            let table1 = &cases[1];
            for block in 0..width.div_ceil(64) {
                let mut masks = [0; ROWS];
                for (mask, &row) in masks.iter_mut().zip(&rows) {
                    *mask = self.mask(row, block);
                }
                let cols = 64.min(width - 64 * block);
                let base = block * 64;
                for group in (0..cols).step_by(16) {
                    let mut patterns = 0;
                    for (bit, mask) in masks.iter().enumerate() {
                        patterns |= spread_nibbles(mask >> group) << bit;
                    }
                    for col in group..cols.min(group + 16) {
                        let pattern = (patterns & 15) as usize;
                        let start = base + col;
                        if XOR {
                            out0[start] += table0[pattern];
                            out1[start] += table1[pattern];
                        } else {
                            out0[start] = table0[pattern];
                            out1[start] = table1[pattern];
                        }
                        patterns >>= 4;
                    }
                }
            }
            return;
        }
        for block in 0..width.div_ceil(64) {
            let masks = rows.map(|row| self.mask(row, block));
            let cols = 64.min(width - 64 * block);
            for group in (0..cols).step_by(16) {
                let mut patterns = 0;
                for (bit, mask) in masks.iter().enumerate() {
                    patterns |= spread_nibbles(mask >> group) << bit;
                }
                for col in group..cols.min(group + 16) {
                    let pattern = (patterns & 15) as usize;
                    let start = block * 64 + col;
                    for (fold, table) in cases[..n_folds].iter().enumerate() {
                        if XOR {
                            output[fold * width + start] += table[pattern];
                        } else {
                            output[fold * width + start] = table[pattern];
                        }
                    }
                    patterns >>= 4;
                }
            }
        }
    }

    /// Fused two-group leaf scatter: writes `cases_a[pat_a] + cases_b[pat_b]`
    /// in a single pass over `output` with no read-modify-write.
    fn fill_leaf_row_sum2(
        &self,
        output: &mut [F],
        rows_a: [usize; 4],
        cases_a: [[F; 16]; ARITHMETIC_FOLDS],
        rows_b: [usize; 4],
        cases_b: [[F; 16]; ARITHMETIC_FOLDS],
    ) {
        let width = self.lanes.columns;
        debug_assert_eq!(self.images.len(), 2);
        let (out0, out1) = output.split_at_mut(width);
        let ta0 = &cases_a[0];
        let ta1 = &cases_a[1];
        let tb0 = &cases_b[0];
        let tb1 = &cases_b[1];
        for block in 0..width.div_ceil(64) {
            let mut ma = [0; 4];
            let mut mb = [0; 4];
            for (mask, &row) in ma.iter_mut().zip(&rows_a) {
                *mask = self.mask(row, block);
            }
            for (mask, &row) in mb.iter_mut().zip(&rows_b) {
                *mask = self.mask(row, block);
            }
            let cols = 64.min(width - 64 * block);
            let base = block * 64;
            for group in (0..cols).step_by(16) {
                let mut pa = 0u64;
                let mut pb = 0u64;
                for bit in 0..4 {
                    pa |= spread_nibbles(ma[bit] >> group) << bit;
                    pb |= spread_nibbles(mb[bit] >> group) << bit;
                }
                for col in group..cols.min(group + 16) {
                    let ia = (pa & 15) as usize;
                    let ib = (pb & 15) as usize;
                    let start = base + col;
                    out0[start] = ta0[ia] + tb0[ib];
                    out1[start] = ta1[ia] + tb1[ib];
                    pa >>= 4;
                    pb >>= 4;
                }
            }
        }
    }

    fn fill_leaf_row<const ROWS: usize, const CASES: usize>(
        &self,
        output: &mut [F],
        rows: [usize; ROWS],
        cases: impl Fn([F; ROWS]) -> [F; CASES],
    ) {
        let n_folds = self.images.len();
        let cases: [[F; CASES]; ARITHMETIC_FOLDS] = core::array::from_fn(|i| {
            if i < n_folds {
                let mut images = [F::ZERO; ROWS];
                for (image, &row) in images.iter_mut().zip(&rows) {
                    *image = self.images.at(i, row);
                }
                cases(images)
            } else {
                [F::ONE; CASES]
            }
        });
        self.fill_leaf_row_mode::<ROWS, CASES, false>(output, rows, cases);
    }

    /// A row of the quarter products, each times `scale`.
    fn quarter_products(&self, row: usize, scale: F, output: &mut [F]) {
        let eighth = self.shape.rows() / 8;
        let rows = [row, row + 2 * eighth, row + 4 * eighth, row + 6 * eighth];
        if self.images.len() == 2 && scale == F::ONE {
            let [a0, b0, c0, d0] = rows.map(|r| self.images.at(0, r));
            let [a1, b1, c1, d1] = rows.map(|r| self.images.at(1, r));
            let [ab0, cd0, ab1, cd1] =
                binary_field::independent_products([a0, c0, a1, c1], [b0, d0, b1, d1]);
            let [p5_0, p6_0, p7_0, p9_0, p10_0, p11_0, p13_0, p14_0, p15_0] =
                binary_field::independent_products(
                    [a0, b0, ab0, a0, b0, ab0, a0, b0, ab0],
                    [c0, c0, c0, d0, d0, d0, cd0, cd0, cd0],
                );
            let [p5_1, p6_1, p7_1, p9_1, p10_1, p11_1, p13_1, p14_1, p15_1] =
                binary_field::independent_products(
                    [a1, b1, ab1, a1, b1, ab1, a1, b1, ab1],
                    [c1, c1, c1, d1, d1, d1, cd1, cd1, cd1],
                );
            let cases = [
                [
                    F::ONE,
                    a0,
                    b0,
                    ab0,
                    c0,
                    p5_0,
                    p6_0,
                    p7_0,
                    d0,
                    p9_0,
                    p10_0,
                    p11_0,
                    cd0,
                    p13_0,
                    p14_0,
                    p15_0,
                ],
                [
                    F::ONE,
                    a1,
                    b1,
                    ab1,
                    c1,
                    p5_1,
                    p6_1,
                    p7_1,
                    d1,
                    p9_1,
                    p10_1,
                    p11_1,
                    cd1,
                    p13_1,
                    p14_1,
                    p15_1,
                ],
            ];
            self.fill_leaf_row_mode::<4, 16, false>(output, rows, cases);
            return;
        }
        self.fill_leaf_row(output, rows, |[a, b, c, d]| {
            let [ab, cd] = binary_field::independent_products([a, c], [b, d]);
            let hi = [F::ONE, c, d, cd];
            if scale == F::ONE {
                let lo = [F::ONE, a, b, ab];
                let [p5, p6, p7, p9, p10, p11, p13, p14, p15] = binary_field::independent_products(
                    [a, b, ab, a, b, ab, a, b, ab],
                    [c, c, c, d, d, d, cd, cd, cd],
                );
                [
                    lo[0], lo[1], lo[2], lo[3], hi[1], p5, p6, p7, hi[2], p9, p10, p11, hi[3], p13,
                    p14, p15,
                ]
            } else {
                let [sa, sb, sab, sc, sd, scd] =
                    binary_field::independent_products([a, b, ab, c, d, cd], [scale; 6]);
                let [p5, p6, p7, p9, p10, p11, p13, p14, p15] = binary_field::independent_products(
                    [sa, sb, sab, sa, sb, sab, sa, sb, sab],
                    [c, c, c, d, d, d, cd, cd, cd],
                );
                [
                    scale, sa, sb, sab, sc, p5, p6, p7, sd, p9, p10, p11, scd, p13, p14, p15,
                ]
            }
        });
    }

    fn packed_row(&self, layer: PackedLayer, row: usize, output: &mut [F], scratch: &mut [F]) {
        self.scaled_packed_row(layer, row, F::ONE, output, scratch);
    }

    /// A row of `layer` with each value times `scale`. Every value of a row
    /// comes from a table of a few cases, so the scale costs a product for
    /// each case and none for a value.
    fn scaled_packed_row(
        &self,
        layer: PackedLayer,
        row: usize,
        scale: F,
        output: &mut [F],
        scratch: &mut [F],
    ) {
        let eighth = self.shape.rows() / 8;
        match layer {
            PackedLayer::EighthProducts => {
                self.quarter_products(row, scale, output);
                self.quarter_products(row + eighth, F::ONE, scratch);
                if crate::binary_field::opt_f_enabled() {
                    binary_field::mul_assign_slice(output, scratch);
                } else {
                    for (out, &value) in output.iter_mut().zip(scratch.iter()) {
                        *out *= value;
                    }
                }
            }
            PackedLayer::QuarterProducts => self.quarter_products(row, scale, output),
            PackedLayer::BoundPairs(at) => {
                let r = row + (row & eighth);
                let s_even = if scale == F::ONE {
                    F::ONE + at
                } else {
                    scale * (F::ONE + at)
                };
                let s_odd = if scale == F::ONE { at } else { scale * at };
                let rows = [r, r + eighth, r + 4 * eighth, r + 5 * eighth];
                if self.images.len() == 2 {
                    let [a0, b0, c0, d0] = rows.map(|rr| self.images.at(0, rr));
                    let [a1, b1, c1, d1] = rows.map(|rr| self.images.at(1, rr));
                    let [ac0, bd0, ac1, bd1] =
                        binary_field::independent_products([a0, b0, a1, b1], [c0, d0, c1, d1]);
                    let build = |a, b, c, d, ac, bd| {
                        let [e1, e2, e3, o1, o2, o3] = binary_field::independent_products(
                            [a, c, ac, b, d, bd],
                            [s_even, s_even, s_even, s_odd, s_odd, s_odd],
                        );
                        let even = [s_even, e1, e2, e3];
                        let odd = [s_odd, o1, o2, o3];
                        core::array::from_fn::<_, 16, _>(|i| {
                            let low = (i & 1) | ((i >> 1) & 2);
                            let high = ((i >> 1) & 1) | ((i >> 2) & 2);
                            even[low] + odd[high]
                        })
                    };
                    let cases = [
                        build(a0, b0, c0, d0, ac0, bd0),
                        build(a1, b1, c1, d1, ac1, bd1),
                    ];
                    self.fill_leaf_row_mode::<4, 16, false>(output, rows, cases);
                    return;
                }
                self.fill_leaf_row(output, rows, |[a, b, c, d]| {
                    let [ac, bd] = binary_field::independent_products([a, b], [c, d]);
                    let [e1, e2, e3, o1, o2, o3] = binary_field::independent_products(
                        [a, c, ac, b, d, bd],
                        [s_even, s_even, s_even, s_odd, s_odd, s_odd],
                    );
                    let even = [s_even, e1, e2, e3];
                    let odd = [s_odd, o1, o2, o3];
                    core::array::from_fn::<_, 16, _>(|i| {
                        let low = (i & 1) | ((i >> 1) & 2);
                        let high = ((i >> 1) & 1) | ((i >> 2) & 2);
                        even[low] + odd[high]
                    })
                });
            }
            PackedLayer::BoundLeaves { weights, groups } => {
                // A bound leaf is one plus a linear combination of the bits.
                // Bind the row challenges into the weights before unpacking
                // any columns, and add the contributions of each four-bit group.
                let rows_per_child = eighth / groups;
                let first = row % rows_per_child + (row / rows_per_child) * 4 * eighth;
                let n_folds = self.images.len();
                let build_group_cases_2fold = |leaf_rows: [usize; 4],
                                               scaled_w: [F; 4],
                                               constant: F|
                 -> [[F; 16]; ARITHMETIC_FOLDS] {
                    let imgs0 = leaf_rows.map(|rr| self.images.at(0, rr) + F::ONE);
                    let imgs1 = leaf_rows.map(|rr| self.images.at(1, rr) + F::ONE);
                    let d = binary_field::independent_products(
                        [
                            scaled_w[0],
                            scaled_w[1],
                            scaled_w[2],
                            scaled_w[3],
                            scaled_w[0],
                            scaled_w[1],
                            scaled_w[2],
                            scaled_w[3],
                        ],
                        [
                            imgs0[0], imgs0[1], imgs0[2], imgs0[3], imgs1[0], imgs1[1], imgs1[2],
                            imgs1[3],
                        ],
                    );
                    let build = |deltas: [F; 4]| {
                        let mut cases = [constant; 16];
                        for (bit, delta) in deltas.into_iter().enumerate() {
                            let count = 1 << bit;
                            for i in 0..count {
                                cases[i + count] = cases[i] + delta;
                            }
                        }
                        cases
                    };
                    [
                        build([d[0], d[1], d[2], d[3]]),
                        build([d[4], d[5], d[6], d[7]]),
                    ]
                };
                if groups == 2 && n_folds == 2 {
                    let r0 = first;
                    let r1 = first + rows_per_child;
                    let sw0 = if scale == F::ONE {
                        weights[0]
                    } else {
                        binary_field::independent_products(weights[0], [scale; 4])
                    };
                    let sw1 = if scale == F::ONE {
                        weights[1]
                    } else {
                        binary_field::independent_products(weights[1], [scale; 4])
                    };
                    let rows0 = [r0, r0 + eighth, r0 + 2 * eighth, r0 + 3 * eighth];
                    let rows1 = [r1, r1 + eighth, r1 + 2 * eighth, r1 + 3 * eighth];
                    let cases0 = build_group_cases_2fold(rows0, sw0, scale);
                    let cases1 = build_group_cases_2fold(rows1, sw1, F::ZERO);
                    self.fill_leaf_row_sum2(output, rows0, cases0, rows1, cases1);
                    return;
                }
                for (group, weights) in weights[..groups].iter().enumerate() {
                    let r = first + group * rows_per_child;
                    let scaled_w = if scale == F::ONE {
                        *weights
                    } else {
                        binary_field::independent_products(*weights, [scale; 4])
                    };
                    let constant = if group == 0 { scale } else { F::ZERO };
                    let leaf_rows = [r, r + eighth, r + 2 * eighth, r + 3 * eighth];
                    let cases: [[F; 16]; ARITHMETIC_FOLDS] = if n_folds == 2 {
                        build_group_cases_2fold(leaf_rows, scaled_w, constant)
                    } else {
                        core::array::from_fn(|fold| {
                            if fold < n_folds {
                                let images = leaf_rows.map(|rr| self.images.at(fold, rr) + F::ONE);
                                let deltas = binary_field::independent_products(scaled_w, images);
                                let mut cases = [constant; 16];
                                for (bit, delta) in deltas.into_iter().enumerate() {
                                    let count = 1 << bit;
                                    for i in 0..count {
                                        cases[i + count] = cases[i] + delta;
                                    }
                                }
                                cases
                            } else {
                                [F::ONE; 16]
                            }
                        })
                    };
                    if group == 0 {
                        self.fill_leaf_row_mode::<4, 16, false>(output, leaf_rows, cases);
                    } else {
                        self.fill_leaf_row_mode::<4, 16, true>(output, leaf_rows, cases);
                    }
                }
            }
        }
    }

    fn fold_packed_rows(
        &self,
        layer: PackedLayer,
        rows: usize,
        indices: impl Fn(usize) -> [usize; 2] + Sync,
        combine: impl Fn(F, F) -> F + Sync,
    ) -> Vec<F> {
        let mut output = vec![F::ZERO; rows * self.lanes.count()];
        self.fold_packed_rows_into(layer, indices, combine, &mut output);
        output
    }

    /// The rows of `layer` at each pair of `indices`, interpolated at `at`,
    /// in a table that already has its length. Each row of a pair is made
    /// with its weight in its cases, which leaves a sum for each value.
    fn interpolate_packed_rows_into(
        &self,
        layer: PackedLayer,
        indices: impl Fn(usize) -> [usize; 2] + Sync,
        at: F,
        output: &mut [F],
    ) {
        let width = self.lanes.count();
        let fill_chunk = |base_row: usize, chunk: &mut [F], scratch: &mut Vec<F>| {
            let (other, tmp) = scratch.split_at_mut(width);
            for (offset, values) in chunk.chunks_exact_mut(width).enumerate() {
                let [lo, hi] = indices(base_row + offset);
                self.scaled_packed_row(layer, lo, F::ONE + at, values, tmp);
                self.scaled_packed_row(layer, hi, at, other, tmp);
                for (a, &b) in values.iter_mut().zip(other.iter()) {
                    *a += b;
                }
            }
        };
        #[cfg(feature = "multicore")]
        {
            let total_rows = output.len() / width;
            if total_rows >= 64 && crate::multicore::current_num_threads() > 1 {
                let threads = crate::multicore::current_num_threads();
                let rows_per_task = (total_rows / (threads * 2)).max(32);
                output
                    .par_chunks_mut(rows_per_task * width)
                    .enumerate()
                    .for_each_init(
                        || vec![F::ZERO; 2 * width],
                        |scratch, (chunk_idx, chunk)| {
                            fill_chunk(chunk_idx * rows_per_task, chunk, scratch);
                        },
                    );
                return;
            }
        }
        let mut scratch = vec![F::ZERO; 2 * width];
        fill_chunk(0, output, &mut scratch);
    }

    /// [`Self::fold_packed_rows`] into a table that already has its length.
    fn fold_packed_rows_into(
        &self,
        layer: PackedLayer,
        indices: impl Fn(usize) -> [usize; 2] + Sync,
        combine: impl Fn(F, F) -> F + Sync,
        output: &mut [F],
    ) {
        let width = self.lanes.count();
        let fill_chunk = |base_row: usize, chunk: &mut [F], scratch: &mut Vec<F>| {
            let (other, tmp) = scratch.split_at_mut(width);
            for (offset, values) in chunk.chunks_exact_mut(width).enumerate() {
                let [lo, hi] = indices(base_row + offset);
                self.packed_row(layer, lo, values, tmp);
                self.packed_row(layer, hi, other, tmp);
                for (a, &b) in values.iter_mut().zip(other.iter()) {
                    *a = combine(*a, b);
                }
            }
        };
        #[cfg(feature = "multicore")]
        {
            let total_rows = output.len() / width;
            if total_rows >= 64 && crate::multicore::current_num_threads() > 1 {
                let threads = crate::multicore::current_num_threads();
                let rows_per_task = (total_rows / (threads * 2)).max(32);
                output
                    .par_chunks_mut(rows_per_task * width)
                    .enumerate()
                    .for_each_init(
                        || vec![F::ZERO; 2 * width],
                        |scratch, (chunk_idx, chunk)| {
                            fill_chunk(chunk_idx * rows_per_task, chunk, scratch);
                        },
                    );
                return;
            }
        }
        let mut scratch = vec![F::ZERO; 2 * width];
        fill_chunk(0, output, &mut scratch);
    }

    fn materialize_packed_rows(&self, layer: PackedLayer) -> Vec<F> {
        let mut values = vec![F::ZERO; layer.rows(self.shape) * self.lanes.count()];
        self.fill_packed_rows(layer, 0, &mut values);
        values
    }

    /// Write the rows of `layer` from the row `first` on to `values`, which
    /// holds whole rows.
    fn fill_packed_rows(&self, layer: PackedLayer, first: usize, values: &mut [F]) {
        let width = self.lanes.count();
        let fill_chunk = |base_row: usize, chunk: &mut [F], scratch: &mut Vec<F>| {
            if matches!(layer, PackedLayer::EighthProducts) && crate::binary_field::opt_f_enabled()
            {
                let eighth = self.shape.rows() / 8;
                const BATCH: usize = 4;
                let batch_elems = BATCH * width;
                for (b_idx, out_batch) in chunk.chunks_mut(batch_elems).enumerate() {
                    let scratch_batch = &mut scratch[..out_batch.len()];
                    for (r_off, (o, s)) in out_batch
                        .chunks_exact_mut(width)
                        .zip(scratch_batch.chunks_exact_mut(width))
                        .enumerate()
                    {
                        let row = first + base_row + b_idx * BATCH + r_off;
                        self.quarter_products(row, F::ONE, o);
                        self.quarter_products(row + eighth, F::ONE, s);
                    }
                    binary_field::mul_assign_slice(out_batch, scratch_batch);
                }
                return;
            }
            for (offset, output) in chunk.chunks_exact_mut(width).enumerate() {
                self.packed_row(layer, first + base_row + offset, output, scratch);
            }
        };
        let scratch_len = if matches!(layer, PackedLayer::EighthProducts) {
            4 * width
        } else {
            width
        };
        #[cfg(feature = "multicore")]
        {
            let total_rows = values.len() / width;
            if total_rows >= 64 && crate::multicore::current_num_threads() > 1 {
                let threads = crate::multicore::current_num_threads();
                let rows_per_task = (total_rows / (threads * 2)).max(32);
                values
                    .par_chunks_mut(rows_per_task * width)
                    .enumerate()
                    .for_each_init(
                        || vec![F::ZERO; scratch_len],
                        |scratch, (chunk_idx, chunk)| {
                            fill_chunk(chunk_idx * rows_per_task, chunk, scratch);
                        },
                    );
                return;
            }
        }
        let mut scratch = vec![F::ZERO; scratch_len];
        fill_chunk(0, values, &mut scratch);
    }

    fn packed_round(&self, layer: PackedLayer, point: &[F], send_one: bool) -> [F; 2] {
        let lane_log = self.shape.columns_log + FOLD_LOG;
        let width = self.lanes.count();
        let (lanes, rows) = point.split_at(lane_log);
        let mut low = equality_table(lanes);
        self.lanes.compact(&mut low);
        let weights = RoundWeights {
            low,
            high: equality_table(rows),
            send_one,
            constant: self.lanes.unit_weight(lanes),
            scaled: 0,
        };

        let stride = weights.high.len();
        let eval_chunk = |base_row: usize, high_chunk: &[F], scratch: &mut Vec<F>| -> [F; 2] {
            let (values, tmp) = scratch.split_at_mut(4 * width);
            let mut acc = [F::ZERO; 2];
            for (offset, &weight) in high_chunk.iter().enumerate() {
                let row = base_row + offset;
                for (quadrant, out) in values.chunks_exact_mut(width).enumerate() {
                    self.packed_row(layer, row + quadrant * stride, out, tmp);
                }
                let contrib = if crate::binary_field::opt_f_enabled() {
                    let [e, q] = binary_field::gkr_eval_block(
                        &weights.low,
                        &values[0..width],
                        &values[width..2 * width],
                        &values[2 * width..3 * width],
                        &values[3 * width..4 * width],
                        weights.send_one,
                    );
                    [e * weight, q * weight]
                } else {
                    weights.block(weight, |i| core::array::from_fn(|q| values[q * width + i]))
                };
                acc = add_round(acc, contrib);
            }
            acc
        };
        #[allow(unused_labels)]
        let mut coefficients = 'sum: {
            #[cfg(feature = "multicore")]
            if stride >= 64 && crate::multicore::current_num_threads() > 1 {
                let threads = crate::multicore::current_num_threads();
                let rows_per_task = (stride / (threads * 2)).max(32);
                break 'sum weights
                    .high
                    .par_chunks(rows_per_task)
                    .enumerate()
                    .map_init(
                        || vec![F::ZERO; 5 * width],
                        |scratch, (chunk_idx, chunk)| {
                            eval_chunk(chunk_idx * rows_per_task, chunk, scratch)
                        },
                    )
                    .the_best_reduce(|| [F::ZERO; 2], add_round);
            }
            let mut scratch = vec![F::ZERO; 5 * width];
            eval_chunk(0, &weights.high, &mut scratch)
        };
        coefficients[0] += weights.constant;
        coefficients
    }

    #[cfg(test)]
    fn leaf_layer<const ROWS: usize, const CASES: usize>(
        &self,
        rows: usize,
        offsets: [usize; ROWS],
        base_row: impl Fn(usize) -> usize,
        cases: impl Fn([F; ROWS]) -> [F; CASES],
    ) -> Vec<F> {
        let width = self.lanes.count();
        let mut values = vec![F::ZERO; rows * width];
        for (row, output) in values.chunks_exact_mut(width).enumerate() {
            self.fill_leaf_row(output, offsets.map(|i| base_row(row) + i), &cases);
        }
        values
    }

    fn pair_round_by_column(&self, tail: &[F], end: usize) -> [F; 2] {
        let (column_point, rest) = tail.split_at(self.shape.columns_log);
        let (fold_point, row_point) = rest.split_at(FOLD_LOG);
        let columns = equality_table(column_point);
        let columns = &columns[..self.lanes.columns];
        let folds = equality_table(fold_point);
        let rows = equality_table(row_point);
        let octant = self.shape.rows() / 8;
        let unit = self
            .lanes
            .unit_weight(&tail[..self.shape.columns_log + FOLD_LOG]);

        (&rows)
            .into_par_iter()
            .enumerate()
            .map(|(row, &row_weight)| {
                let cases: [[[F; 4]; 4]; ARITHMETIC_FOLDS] = core::array::from_fn(|fold| {
                    if fold >= self.images.len() {
                        return [[F::ONE; 4]; 4];
                    }
                    core::array::from_fn(|i| {
                        let left = self.images.at(fold, row + i * octant);
                        let right = self.images.at(fold, row + (i + 4) * octant);
                        [F::ONE, left, right, left * right]
                    })
                });
                let mut terms: [[ProductSum; 2]; ARITHMETIC_FOLDS] = Default::default();
                for (block, weights) in columns.chunks(64).enumerate() {
                    let masks = core::array::from_fn::<_, 4, _>(|i| {
                        [
                            self.mask(row + i * octant, block),
                            self.mask(row + (i + 4) * octant, block),
                        ]
                    });
                    for (column, &weight) in weights.iter().enumerate() {
                        let patterns = masks.map(|[low, high]| {
                            (((low >> column) & 1) | (((high >> column) & 1) << 1)) as usize
                        });
                        for (table, [endpoint, quadratic]) in
                            cases[..self.images.len()].iter().zip(&mut terms)
                        {
                            let [a, b, c, d] = core::array::from_fn(|i| table[i][patterns[i]]);
                            let chosen = if end == 0 { a * c } else { b * d };
                            endpoint.add(weight, chosen);
                            quadratic.add(weight, (a + b) * (c + d));
                        }
                    }
                }
                let mut result = [unit, F::ZERO];
                for (&fold_weight, [endpoint, quadratic]) in
                    folds.iter().zip(terms).take(self.images.len())
                {
                    result[0] += endpoint.sum() * fold_weight;
                    result[1] += quadratic.sum() * fold_weight;
                }
                result.map(|value| value * row_weight)
            })
            .the_best_reduce(|| [F::ZERO; 2], add_round)
    }

    /// Evaluate the first row round on pairs of leaves before allocating
    /// dense child tables for the penultimate layer.
    fn pair_round(&self, tail: &[F], end: usize) -> [F; 2] {
        // On narrow tables, iterating over columns costs less than forming
        // all the weighted intersections.
        if self.lanes.columns < 32 {
            return self.pair_round_by_column(tail, end);
        }
        let (column_point, rest) = tail.split_at(self.shape.columns_log);
        let (fold_point, row_point) = rest.split_at(FOLD_LOG);
        let column_weights =
            FastBitLinearMap::new(&equality_table(column_point)[..self.lanes.columns]);
        let fold_weights = equality_table(fold_point);
        let row_weights = equality_table(row_point);
        let octant = self.shape.rows() / 8;
        let unit_fold = unit_lane_weight(fold_point, self.images.len());
        let col_blocks = self.lanes.columns.div_ceil(64);
        let eval_row_intersections =
            |pairs: [[usize; 2]; 4],
             left_endpoint: &mut [F; 3],
             right_endpoint: &mut [F; 3],
             intersections: &mut [[[F; 3]; 2]; 6]| {
                macro_rules! eval_single_block {
                    ($n:expr) => {{
                        let [[a, b], [c, d], [e, f], [g, h]] =
                            pairs.map(|pair| pair.map(|r| self.mask(r, 0)));
                        let left = [a, b, a & b, c, d, c & d];
                        let right = [[e, f, e & f], [g, h, g & h]];
                        for i in 0..3 {
                            left_endpoint[i] = column_weights.at_u64_fixed::<$n>(left[i]);
                            right_endpoint[i] = column_weights.at_u64_fixed::<$n>(right[0][i]);
                        }
                        for (&mask, sums) in left.iter().zip(intersections.iter_mut()) {
                            for (right, sums) in right.iter().zip(sums) {
                                for (&other, sum) in right.iter().zip(sums) {
                                    *sum = column_weights.at_u64_fixed::<$n>(mask & other);
                                }
                            }
                        }
                    }};
                }
                if col_blocks == 1 {
                    match column_weights.num_tables() {
                        4 => eval_single_block!(4),
                        5 => eval_single_block!(5),
                        6 => eval_single_block!(6),
                        7 => eval_single_block!(7),
                        8 => eval_single_block!(8),
                        _ => {
                            let [[a, b], [c, d], [e, f], [g, h]] =
                                pairs.map(|pair| pair.map(|r| self.mask(r, 0)));
                            let left = [a, b, a & b, c, d, c & d];
                            let right = [[e, f, e & f], [g, h, g & h]];
                            for i in 0..3 {
                                left_endpoint[i] = column_weights.at_u64(0, left[i]);
                                right_endpoint[i] = column_weights.at_u64(0, right[0][i]);
                            }
                            for (&mask, sums) in left.iter().zip(intersections.iter_mut()) {
                                for (right, sums) in right.iter().zip(sums) {
                                    for (&other, sum) in right.iter().zip(sums) {
                                        *sum = column_weights.at_u64(0, mask & other);
                                    }
                                }
                            }
                        }
                    }
                } else {
                    for block in 0..col_blocks {
                        let [[a, b], [c, d], [e, f], [g, h]] =
                            pairs.map(|pair| pair.map(|r| self.mask(r, block)));
                        let left = [a, b, a & b, c, d, c & d];
                        let right = [[e, f, e & f], [g, h, g & h]];
                        let off = 8 * block;
                        for i in 0..3 {
                            left_endpoint[i] += column_weights.at_u64(off, left[i]);
                            right_endpoint[i] += column_weights.at_u64(off, right[0][i]);
                        }
                        for (&mask, sums) in left.iter().zip(intersections.iter_mut()) {
                            for (right, sums) in right.iter().zip(sums) {
                                for (&other, sum) in right.iter().zip(sums) {
                                    *sum += column_weights.at_u64(off, mask & other);
                                }
                            }
                        }
                    }
                }
            };
        let eval_chunk = |base_row: usize, chunk: &[F]| -> [F; 2] {
            let mut acc_e = ProductSum::default();
            let mut acc_q = ProductSum::default();
            for (offset, &row_weight) in chunk.iter().enumerate() {
                let row = base_row + offset;
                // Within each child, order the endpoint pair first.
                let pairs = [end, 1 - end, 2 + end, 3 - end]
                    .map(|i| [row + i * octant, row + (i + 4) * octant]);
                let mut left_endpoint = [F::ZERO; 3];
                let mut right_endpoint = [F::ZERO; 3];
                let mut intersections = [[[F::ZERO; 3]; 2]; 6];
                eval_row_intersections(
                    pairs,
                    &mut left_endpoint,
                    &mut right_endpoint,
                    &mut intersections,
                );

                // A pair of leaves expands as 1 + a*x + b*y + a*b*x*y.
                // The ones cancel in the quadratic term. Both coefficients
                // use the same weighted intersections for all integer folds.
                let mut result = [unit_fold, F::ZERO];
                for (fold, &fold_weight) in fold_weights.iter().enumerate().take(self.images.len())
                {
                    let ab: [[F; 2]; 4] =
                        pairs.map(|rows| rows.map(|r| self.images.at(fold, r) + F::ONE));
                    let prods = binary_field::independent_products(
                        [ab[0][0], ab[1][0], ab[2][0], ab[3][0]],
                        [ab[0][1], ab[1][1], ab[2][1], ab[3][1]],
                    );
                    let [left, left_other, right, right_other] =
                        core::array::from_fn(|k| [ab[k][0], ab[k][1], prods[k]]);
                    let mut endpoint = ProductSum::default();
                    let mut quadratic = ProductSum::default();
                    for i in 0..3 {
                        let [a, b] = intersections[i];
                        let mut a_sum = ProductSum::default();
                        let mut b_sum = ProductSum::default();
                        for j in 0..3 {
                            a_sum.add(a[j], right[j]);
                            b_sum.add(b[j], right_other[j]);
                        }
                        let a_sum = a_sum.sum();
                        endpoint.add(left[i], left_endpoint[i] + a_sum);
                        endpoint.add(right[i], right_endpoint[i]);
                        quadratic.add(left[i], a_sum + b_sum.sum());

                        let [a, b] = intersections[3 + i];
                        let mut other = ProductSum::default();
                        for j in 0..3 {
                            other.add(a[j], right[j]);
                            other.add(b[j], right_other[j]);
                        }
                        quadratic.add(left_other[i], other.sum());
                    }
                    result[0] += fold_weight * (F::ONE + endpoint.sum());
                    result[1] += fold_weight * quadratic.sum();
                }
                acc_e.add(result[0], row_weight);
                acc_q.add(result[1], row_weight);
            }
            [acc_e.sum(), acc_q.sum()]
        };
        #[cfg(feature = "multicore")]
        if row_weights.len() >= 128 && crate::multicore::current_num_threads() > 1 {
            let threads = crate::multicore::current_num_threads();
            let rows_per_task = (row_weights.len() / (threads * 2)).max(64);
            return row_weights
                .par_chunks(rows_per_task)
                .enumerate()
                .map(|(chunk_idx, chunk)| eval_chunk(chunk_idx * rows_per_task, chunk))
                .the_best_reduce(|| [F::ZERO; 2], add_round);
        }
        eval_chunk(0, &row_weights)
    }

    #[cfg(test)]
    fn bind_leaf_tables(&self, challenge: F) -> Vec<F> {
        let quarter = self.shape.rows() / 4;
        self.leaf_layer(
            2 * quarter,
            [0, quarter],
            |row| row + (row & quarter),
            |[a, b]| {
                let left = (F::ONE + challenge) * (F::ONE + a);
                let right = challenge * (F::ONE + b);
                [F::ONE, F::ONE + left, F::ONE + right, F::ONE + left + right]
            },
        )
    }

    /// After the first row challenge each leaf is affine in two packed bits.
    /// Sum products of these forms using intersections of their column masks.
    fn leaf_second_round(&self, tail: &[F], end: usize, first: F) -> [F; 2] {
        let (column_point, rest) = tail.split_at(self.shape.columns_log);
        let (fold_point, row_point) = rest.split_at(FOLD_LOG);
        let column_weights =
            FastBitLinearMap::new(&equality_table(column_point)[..self.lanes.columns]);
        let fold_weights = equality_table(fold_point);
        let row_weights = equality_table(row_point);
        let octant = self.shape.rows() / 8;
        let first_weights = [F::ONE + first, F::ONE + first, first, first];
        let active = [end, end + 2];

        (&row_weights)
            .into_par_iter()
            .enumerate()
            .map(|(row, &row_weight)| {
                let left_rows = core::array::from_fn(|i| row + i * octant);
                let right_rows = left_rows.map(|r| r + 4 * octant);
                let mut left_sums = [F::ZERO; 2];
                let mut right_sums = [F::ZERO; 2];
                let mut cross = [[F::ZERO; 4]; 4];
                for block in 0..self.lanes.columns.div_ceil(64) {
                    let left = left_rows.map(|r| self.mask(r, block));
                    let right = right_rows.map(|r| self.mask(r, block));
                    let off = 8 * block;
                    for (i, j) in active.into_iter().enumerate() {
                        left_sums[i] += column_weights.at_u64(off, left[j]);
                        right_sums[i] += column_weights.at_u64(off, right[j]);
                    }
                    for (i, row) in cross.iter_mut().enumerate() {
                        for (j, term) in row.iter_mut().enumerate() {
                            *term += column_weights.at_u64(off, left[i] & right[j]);
                        }
                    }
                }

                let mut result = [unit_lane_weight(fold_point, self.images.len()), F::ZERO];
                for (fold, &fold_weight) in fold_weights.iter().enumerate().take(self.images.len())
                {
                    let coefficients = |rows: [usize; 4]| {
                        core::array::from_fn::<_, 4, _>(|i| {
                            first_weights[i] * (self.images.at(fold, rows[i]) + F::ONE)
                        })
                    };
                    let left = coefficients(left_rows);
                    let right = coefficients(right_rows);
                    let mut endpoint = F::ONE;
                    for (i, j) in active.into_iter().enumerate() {
                        endpoint += left[j] * left_sums[i] + right[j] * right_sums[i];
                    }
                    let mut quadratic = F::ZERO;
                    for i in 0..4 {
                        let even = cross[i][0] * right[0] + cross[i][2] * right[2];
                        let odd = cross[i][1] * right[1] + cross[i][3] * right[3];
                        quadratic += left[i] * (even + odd);
                        if i % 2 == end {
                            endpoint += left[i] * [even, odd][end];
                        }
                    }
                    result[0] += fold_weight * endpoint;
                    result[1] += fold_weight * quadratic;
                }
                result.map(|value| value * row_weight)
            })
            .the_best_reduce(|| [F::ZERO; 2], add_round)
    }

    fn leaf_round(&self, tail: &[F], end: usize) -> [F; 2] {
        let (column_point, rest) = tail.split_at(self.shape.columns_log);
        let (fold_point, row_point) = rest.split_at(FOLD_LOG);
        let column_weights =
            FastBitLinearMap::new(&equality_table(column_point)[..self.lanes.columns]);
        let fold_weights = equality_table(fold_point);
        let row_weights = equality_table(row_point);
        let quarter = self.shape.rows() / 4;

        (&row_weights)
            .into_par_iter()
            .enumerate()
            .map(|(row, &row_weight)| {
                let rows = [row, row + quarter, row + 2 * quarter, row + 3 * quarter];
                let mut column_sums = [F::ZERO; 6];
                for block in 0..self.lanes.columns.div_ceil(64) {
                    let [a, b, c, d] = rows.map(|r| self.mask(r, block));
                    let endpoints = if end == 0 { [a, c] } else { [b, d] };
                    let masks = [endpoints[0], endpoints[1], a & c, a & d, b & c, b & d];
                    let off = 8 * block;
                    for (sum, mask) in column_sums.iter_mut().zip(masks) {
                        *sum += column_weights.at_u64(off, mask);
                    }
                }
                // A leaf has value 1 + delta * bit. Thus the endpoint uses
                // two marginal sums and one intersection. In a difference of
                // two leaves the ones cancel, leaving four intersections for
                // the leading coefficient. The sums are shared by the folds.
                let [left, right, ac, ad, bc, bd] = column_sums;
                let endpoint_intersection = if end == 0 { ac } else { bd };
                let mut result = [unit_lane_weight(fold_point, self.images.len()), F::ZERO];
                for (fold, &fold_weight) in fold_weights.iter().enumerate().take(self.images.len())
                {
                    let [a, b, c, d] = rows.map(|r| self.images.at(fold, r) + F::ONE);
                    let (l, r) = if end == 0 { (a, c) } else { (b, d) };
                    let endpoint = F::ONE + left * l + right * r + endpoint_intersection * (l * r);
                    let quadratic = a * (ac * c + ad * d) + b * (bc * c + bd * d);
                    result[0] += fold_weight * endpoint;
                    result[1] += fold_weight * quadratic;
                }
                result.map(|value| value * row_weight)
            })
            .the_best_reduce(|| [F::ZERO; 2], add_round)
    }
}

/// Put the low 16 mask bits into the low bits of consecutive nibbles.
#[inline]
fn spread_nibbles(mask: u64) -> u64 {
    let mask = mask & 0xffff;
    let mask = (mask | (mask << 24)) & 0x0000_00ff_0000_00ff;
    let mask = (mask | (mask << 12)) & 0x000f_000f_000f_000f;
    let mask = (mask | (mask << 6)) & 0x0303_0303_0303_0303;
    (mask | (mask << 3)) & 0x1111_1111_1111_1111
}

/// Transpose a tile of 64 column words into 64 row masks, with bit zero
/// denoting the first row or column.
fn transpose(words: &mut [u64]) {
    fn swap<const SHIFT: usize>(words: &mut [u64], mask: u64) {
        for group in words.chunks_exact_mut(2 * SHIFT) {
            let (lo, hi) = group.split_at_mut(SHIFT);
            for (lo, hi) in lo.iter_mut().zip(hi) {
                let exchange = ((*lo >> SHIFT) ^ *hi) & mask;
                *lo ^= exchange << SHIFT;
                *hi ^= exchange;
            }
        }
    }
    swap::<32>(words, 0x0000_0000_ffff_ffff);
    swap::<16>(words, 0x0000_ffff_0000_ffff);
    swap::<8>(words, 0x00ff_00ff_00ff_00ff);
    swap::<4>(words, 0x0f0f_0f0f_0f0f_0f0f);
    swap::<2>(words, 0x3333_3333_3333_3333);
    swap::<1>(words, 0x5555_5555_5555_5555);
}

mod auxiliary;
mod leaf_cross;
pub(crate) mod transcript_masks;
pub(super) use auxiliary::Tree as AuxiliaryTree;
pub(super) use transcript_masks::Layout as MaskLayout;
use transcript_masks::{Affine, State as MaskState};

/// Where the reduction takes the products of the packed witness rows from.
#[derive(Clone, Copy)]
pub(super) enum WitnessProducts {
    /// Compute each product layer from the packed rows and keep only the
    /// smaller parents. The low-memory prover uses this mode.
    Stream,
    /// Keep the eighth products from building the tree and use them again in
    /// the reduction. The ordinary prover uses this mode.
    Reuse,
}

struct ExtraLanes<'a> {
    coordinate: F,
    trees: Option<Vec<AuxiliaryTree<'a>>>,
    witness_products: WitnessProducts,
}

/// The first product joins two blocks of lanes. Subsequent layers put that
/// coordinate below the row coordinates, so the packed witness routines still
/// process an ordinary witness row table. The auxiliary lanes contribute
/// corrections to each row sumcheck and are materialized after the row folds.
#[allow(clippy::too_many_arguments)]
pub(super) fn reduce_witness_with_auxiliary(
    exchange: &mut Exchange<'_>,
    shape: Shape,
    active_columns: usize,
    images: Images<'_>,
    prover: Option<(&Packed, Vec<AuxiliaryTree<'_>>)>,
    mut point: Vec<F>,
    mut claim: Affine,
    masks: &mut MaskState<'_>,
    witness_products: WitnessProducts,
) -> Option<(Vec<F>, F, Affine)> {
    let (forest, trees) = prover.map_or((None, None), |(witness, trees)| {
        (
            Some(Forest::new(
                shape,
                images,
                witness,
                active_columns,
                witness_products,
            )),
            Some(trees),
        )
    });
    let width = shape.columns() * FOLD_LANES;
    let mut roots = forest
        .as_ref()
        .zip(trees.as_deref())
        .map(|(forest, trees)| {
            let mut roots = vec![F::ONE; 2 * width];
            let children = forest.internal.last().unwrap();
            let (left, right) = children.split_at(children.len() / 2);
            for (i, (&left, &right)) in left.iter().zip(right).enumerate() {
                roots[forest.lanes.index(i)] = left * right;
            }
            for tree in trees {
                tree.root(&mut roots);
            }
            roots
        });
    let mut layer = FoldedLayer::new(roots.as_deref_mut());
    layer.reduce(exchange, masks, &mut claim, &mut point)?;
    let (joined, coordinate) = finish_layer(exchange, masks, 0, layer.finish(), &claim)?;
    let mut extra = ExtraLanes {
        coordinate,
        trees,
        witness_products,
    };
    let (point, claim) = reduce_forest(exchange, shape, forest, point, joined, masks, &mut extra)?;
    Some((point, extra.coordinate, claim))
}

fn reduce_forest(
    exchange: &mut Exchange<'_>,
    shape: Shape,
    mut forest: Option<Forest<'_>>,
    mut point: Vec<F>,
    mut claim: Affine,
    masks: &mut MaskState<'_>,
    extra: &mut ExtraLanes<'_>,
) -> Option<(Vec<F>, Affine)> {
    let column_and_fold = shape.columns_log + FOLD_LOG;
    // The omitted lanes all have constant-one leaves. Only the prover
    // materializes their complement.
    let lanes = forest.as_ref().map_or(
        ActiveLanes::full(shape.columns_log, ARITHMETIC_FOLDS),
        |forest| forest.lanes,
    );
    let packed_lanes = Some(lanes);
    let mut tables = Tables::default();
    let reuse_products = matches!(extra.witness_products, WitnessProducts::Reuse);
    for depth in 0..shape.rows_log {
        let branch = extra.coordinate;
        let mut auxiliary = extra.trees.as_deref_mut().map(|trees| {
            let mut lanes = point[..column_and_fold].to_vec();
            lanes.push(branch);
            auxiliary::Layer::new(trees, depth, depth + 1 == shape.rows_log, &lanes)
        });
        let mut row_round_with_corr =
            |auxiliary: &mut Option<auxiliary::Layer>,
             point: &mut [F],
             i: usize,
             coefficients: Option<[F; 2]>,
             precomputed_corr: Option<[F; 2]>| {
                let y = point[i];
                let coefficients = coefficients.map(|coefficients| {
                    let correction = match precomputed_corr {
                        Some(corr) => corr,
                        None => auxiliary
                            .as_mut()
                            .unwrap()
                            .correction(&point[column_and_fold..i], y == F::ZERO),
                    };
                    let weight = F::ONE + branch;
                    [
                        coefficients[0] * weight + branch + correction[0],
                        coefficients[1] * weight + correction[1],
                    ]
                });
                let at = reduce_round(exchange, masks, &mut claim, y, coefficients)?;
                if let Some(auxiliary) = auxiliary {
                    auxiliary.bind(i - column_and_fold, at);
                }
                point[i] = at;
                Some(at)
            };
        let mut rounds = point.len();
        let packed = if depth + 1 == shape.rows_log && reuse_products {
            let tail = rounds - 3;
            // Overlap CrossSums with round 0's auxiliary correction.
            let (cross, first_corr) = if let Some(forest) = forest.as_ref() {
                if crate::multicore::current_num_threads() > 1 {
                    let first_round = rounds - 1;
                    let first_tail = &point[column_and_fold..first_round];
                    let send_one = point[first_round] == F::ZERO;
                    let aux = auxiliary.as_mut().unwrap();
                    let (cross, corr) = crate::multicore::join(
                        || leaf_cross::CrossSums::new(forest, &point[..tail]),
                        || aux.correction_serial(first_tail, send_one),
                    );
                    (Some(cross), Some(corr))
                } else {
                    (
                        Some(leaf_cross::CrossSums::new(forest, &point[..tail])),
                        None,
                    )
                }
            } else {
                (None, None)
            };
            let mut challenges = [F::ZERO; 3];
            for i in 0..3 {
                rounds -= 1;
                let end = usize::from(point[rounds] == F::ZERO);
                let coefficients = cross
                    .as_ref()
                    .map(|cross| cross.round(&challenges[..i], &point[tail..rounds], end));
                let pre_corr = if i == 0 { first_corr } else { None };
                challenges[i] = row_round_with_corr(
                    &mut auxiliary,
                    &mut point,
                    rounds,
                    coefficients,
                    pre_corr,
                )?;
            }
            Some(PackedLayer::bound_leaves(challenges[0], challenges[1]).bind_leaves(challenges[2]))
        } else if depth + 1 == shape.rows_log {
            rounds -= 1;
            let coefficients = forest.as_ref().map(|forest| {
                forest.leaf_round(&point[..rounds], usize::from(point[rounds] == F::ZERO))
            });
            let challenge =
                row_round_with_corr(&mut auxiliary, &mut point, rounds, coefficients, None)?;
            rounds -= 1;
            let coefficients = forest.as_ref().map(|forest| {
                forest.leaf_second_round(
                    &point[..rounds],
                    usize::from(point[rounds] == F::ZERO),
                    challenge,
                )
            });
            let second =
                row_round_with_corr(&mut auxiliary, &mut point, rounds, coefficients, None)?;
            Some(PackedLayer::bound_leaves(challenge, second))
        } else if depth + 2 == shape.rows_log {
            rounds -= 1;
            let y = point[rounds];
            let (coefficients, pre_corr) = if let Some(forest) = forest.as_ref() {
                if crate::multicore::current_num_threads() > 1 {
                    let aux = auxiliary.as_mut().unwrap();
                    let (coeff, corr) = crate::multicore::join(
                        || forest.pair_round(&point[..rounds], usize::from(y == F::ZERO)),
                        || aux.correction_serial(&point[column_and_fold..rounds], y == F::ZERO),
                    );
                    (Some(coeff), Some(corr))
                } else {
                    (
                        Some(forest.pair_round(&point[..rounds], usize::from(y == F::ZERO))),
                        None,
                    )
                }
            } else {
                (None, None)
            };
            let challenge =
                row_round_with_corr(&mut auxiliary, &mut point, rounds, coefficients, pre_corr)?;
            Some(PackedLayer::BoundPairs(challenge))
        } else if depth + 3 == shape.rows_log {
            Some(PackedLayer::QuarterProducts)
        } else if depth + 4 == shape.rows_log {
            Some(PackedLayer::EighthProducts)
        } else {
            None
        };
        let cached_products = packed.filter(|layer| {
            reuse_products
                && matches!(
                    layer,
                    PackedLayer::QuarterProducts
                        | PackedLayer::EighthProducts
                        | PackedLayer::BoundPairs(_)
                )
        });
        let mut children = if let Some(layer) = cached_products {
            forest.as_mut().map(|forest| match layer {
                PackedLayer::EighthProducts => Children::Whole(
                    forest
                        .eighth_products
                        .take()
                        .expect("retained witness products"),
                ),
                _ => {
                    // The table of the layer before has the length of half
                    // of this one, so the two halves are filled apart. When
                    // `right` is a fresh allocation, overlap its zeroing with
                    // filling the already-warm `left` table.
                    let rows = layer.rows(shape) / 2;
                    let len = rows * forest.lanes.count();
                    let mut left = tables.take(len);
                    let right = if crate::multicore::current_num_threads() > 1 {
                        let (_, right) = crate::multicore::join(
                            || forest.fill_packed_rows(layer, 0, &mut left),
                            || {
                                let mut right = tables.take(len);
                                forest.fill_packed_rows(layer, rows, &mut right);
                                right
                            },
                        );
                        right
                    } else {
                        let mut right = tables.take(len);
                        forest.fill_packed_rows(layer, 0, &mut left);
                        forest.fill_packed_rows(layer, rows, &mut right);
                        right
                    };
                    Children::Halves(left, right)
                }
            })
        } else if let Some(mut packed) = packed {
            if let PackedLayer::BoundLeaves { .. } = packed {
                // On the low-memory streaming path, reduce through groups = 4
                // before allocating. When reusing tables, groups = 2 already
                // fits in a retained table from the prior depth, avoiding a
                // second 16k-row leaf pass.
                if !reuse_products {
                    while let PackedLayer::BoundLeaves { groups: 1 | 2, .. } = packed {
                        rounds -= 1;
                        let send_one = point[rounds] == F::ZERO;
                        let (coefficients, pre_corr) = if let Some(forest) = forest.as_ref() {
                            if crate::multicore::current_num_threads() > 1 {
                                let aux = auxiliary.as_mut().unwrap();
                                let (coeff, corr) = crate::multicore::join(
                                    || forest.packed_round(packed, &point[..rounds], send_one),
                                    || {
                                        aux.correction_serial(
                                            &point[column_and_fold..rounds],
                                            send_one,
                                        )
                                    },
                                );
                                (Some(coeff), Some(corr))
                            } else {
                                (
                                    Some(forest.packed_round(packed, &point[..rounds], send_one)),
                                    None,
                                )
                            }
                        } else {
                            (None, None)
                        };
                        let at = row_round_with_corr(
                            &mut auxiliary,
                            &mut point,
                            rounds,
                            coefficients,
                            pre_corr,
                        )?;
                        packed = packed.bind_leaves(at);
                    }
                }
                forest.as_ref().map(|forest| {
                    let mut values = tables.take(packed.rows(shape) * forest.lanes.count());
                    forest.fill_packed_rows(packed, 0, &mut values);
                    Children::Whole(values)
                })
            } else {
                // Stream the first round over the source rows. Only materialize
                // the half-sized layer once the challenge is known.
                rounds -= 1;
                let send_one = point[rounds] == F::ZERO;
                let (coefficients, pre_corr) = if let Some(forest) = forest.as_ref() {
                    if crate::multicore::current_num_threads() > 1 {
                        let aux = auxiliary.as_mut().unwrap();
                        let (coeff, corr) = crate::multicore::join(
                            || forest.packed_round(packed, &point[..rounds], send_one),
                            || aux.correction_serial(&point[column_and_fold..rounds], send_one),
                        );
                        (Some(coeff), Some(corr))
                    } else {
                        (
                            Some(forest.packed_round(packed, &point[..rounds], send_one)),
                            None,
                        )
                    }
                } else {
                    (None, None)
                };
                let at = row_round_with_corr(
                    &mut auxiliary,
                    &mut point,
                    rounds,
                    coefficients,
                    pre_corr,
                )?;
                forest.as_ref().map(|forest| {
                    let stride = packed.rows(shape) / 4;
                    let mut values = tables.take(2 * stride * forest.lanes.count());
                    forest.interpolate_packed_rows_into(
                        packed,
                        |row| {
                            let lo = row + (row & stride);
                            [lo, lo + stride]
                        },
                        at,
                        &mut values,
                    );
                    Children::Whole(values)
                })
            }
        } else {
            forest.as_mut().map(|forest| {
                Children::Whole(forest.internal.pop().expect("retained product layer"))
            })
        };
        let mut layer = FoldedLayer::halves(children.as_mut().map(Children::halves));
        // One row round would spend as much on the lane weights as it saves.
        if rounds - column_and_fold >= 2 {
            layer.scale_lanes(&point[..column_and_fold], lanes);
        }
        for i in (column_and_fold..rounds).rev() {
            let send_one = point[i] == F::ZERO;
            let (coefficients, pre_corr) = if layer.children.is_some()
                && crate::multicore::current_num_threads() > 1
                && auxiliary
                    .as_ref()
                    .is_some_and(|aux| aux.total_active() >= 32768)
            {
                let aux = auxiliary.as_mut().unwrap();
                let (coeff, corr) = crate::multicore::join(
                    || layer.coefficients(&point[..i], send_one, packed_lanes),
                    || aux.correction_serial(&point[column_and_fold..i], send_one),
                );
                (coeff, Some(corr))
            } else {
                (
                    layer.coefficients(&point[..i], send_one, packed_lanes),
                    None,
                )
            };
            layer.pending = Some(row_round_with_corr(
                &mut auxiliary,
                &mut point,
                i,
                coefficients,
                pre_corr,
            )?);
        }
        let mut padded = layer.pad(lanes);
        // The low-memory prover frees each table as soon as its layer is done.
        if let Some(children) = children.filter(|_| reuse_products) {
            tables.give(children);
        }
        if let Some(auxiliary) = auxiliary {
            let witness_lanes = padded.as_mut().unwrap();
            let width = shape.columns() * FOLD_LANES;
            let mut lanes = vec![F::ONE; 4 * width];
            let (left, right) = lanes.split_at_mut(2 * width);
            left[..width].copy_from_slice(&witness_lanes[..width]);
            right[..width].copy_from_slice(&witness_lanes[width..]);
            auxiliary.add_to_children(left, right);
            padded = Some(lanes);
        }
        let mut layer = FoldedLayer::new(padded.as_deref_mut());
        let mut lane_point = point[..column_and_fold].to_vec();
        lane_point.push(extra.coordinate);
        layer.reduce(exchange, masks, &mut claim, &mut lane_point)?;
        extra.coordinate = lane_point[column_and_fold];
        point[..column_and_fold].copy_from_slice(&lane_point[..column_and_fold]);
        // The layer that joined the two blocks of lanes had depth zero.
        let (joined, next) = finish_layer(exchange, masks, 1 + depth, layer.finish(), &claim)?;
        claim = joined;
        point.push(next);
    }
    Some((point, claim))
}

fn finish_layer(
    exchange: &mut Exchange<'_>,
    masks: &mut MaskState<'_>,
    depth: usize,
    clear: Option<[F; 2]>,
    claim: &Affine,
) -> Option<(Affine, F)> {
    let [mut left, right] = masks.children(exchange, depth, clear)?;
    masks.product(exchange, depth, &left, &right, claim)?;
    let next = exchange.scalar()?;
    left.scale(F::ONE + next);
    left.add_scaled(&right, next);
    Some((left, next))
}

/// The children of a layer: the left ones and then the right ones.
enum Children {
    Whole(Vec<F>),
    Halves(Vec<F>, Vec<F>),
}

impl Children {
    fn halves(&mut self) -> (&mut [F], &mut [F]) {
        match self {
            Self::Whole(values) => {
                let half = values.len() / 2;
                values.split_at_mut(half)
            }
            Self::Halves(left, right) => (left, right),
        }
    }
}

/// The tables of the layers that are done, which the layers after them
/// fill again. The largest layers have tens of megabytes each, and memory
/// that a proof has not written before costs it a page fault for every page.
#[derive(Default)]
struct Tables(Vec<Vec<F>>);

impl Tables {
    /// A table of `len` values, whatever they are.
    fn take(&mut self, len: usize) -> Vec<F> {
        let fits = (0..self.0.len())
            .filter(|&i| self.0[i].capacity() >= len)
            .min_by_key(|&i| self.0[i].capacity());
        let mut table = fits.map_or_else(Vec::new, |i| self.0.swap_remove(i));
        table.truncate(len);
        table.resize(len, F::ZERO);
        table
    }

    fn give(&mut self, children: Children) {
        match children {
            Children::Whole(table) => self.0.push(table),
            Children::Halves(left, right) => self.0.extend([left, right]),
        }
        // A layer has two tables at most. Keep the largest two.
        self.0
            .sort_by_key(|table| core::cmp::Reverse(table.capacity()));
        self.0.truncate(2);
    }
}

struct FoldedLayer<'a> {
    children: Option<(&'a mut [F], &'a mut [F])>,
    pending: Option<F>,
    /// The inverses of the lane weights that the left children carry.
    scaled: Option<Vec<F>>,
    /// The lane weights, until the first row round has applied them.
    unscaled: Option<Vec<F>>,
}

impl<'a> FoldedLayer<'a> {
    fn new(children: Option<&'a mut [F]>) -> Self {
        Self::halves(children.map(|values| values.split_at_mut(values.len() / 2)))
    }

    fn halves(children: Option<(&'a mut [F], &'a mut [F])>) -> Self {
        Self {
            children,
            pending: None,
            scaled: None,
            unscaled: None,
        }
    }

    /// Have the left children carry the weights of their lanes at
    /// `lane_point`, which stays fixed while the row coordinates are reduced.
    /// The first row round multiplies them in as it reads the children. Each
    /// row round then leaves the lane weights out of its sums, and
    /// [`Self::pad`] divides them out again. A zero weight has no inverse, so
    /// the layer then stays as it is.
    fn scale_lanes(&mut self, lane_point: &[F], lanes: ActiveLanes) {
        if self.children.is_none() {
            return;
        }
        let mut weights = equality_table(lane_point);
        lanes.compact(&mut weights);
        if let Some(inverses) = batch_inverse(&weights) {
            self.scaled = Some(inverses);
            self.unscaled = Some(weights);
        }
    }

    /// Reduce every coordinate of a lane point, from the last to the first.
    fn reduce(
        &mut self,
        exchange: &mut Exchange<'_>,
        masks: &mut MaskState<'_>,
        claim: &mut Affine,
        point: &mut [F],
    ) -> Option<()> {
        for i in (0..point.len()).rev() {
            let y = point[i];
            let coefficients = self.coefficients(&point[..i], y == F::ZERO, None);
            let challenge = reduce_round(exchange, masks, claim, y, coefficients)?;
            self.pending = Some(challenge);
            point[i] = challenge;
        }
        Some(())
    }

    fn coefficients(
        &mut self,
        tail: &[F],
        send_one: bool,
        packed_lanes: Option<ActiveLanes>,
    ) -> Option<[F; 2]> {
        let (left, right) = self.children.take()?;
        let weights = match packed_lanes {
            Some(lanes) if self.scaled.is_some() => RoundWeights::rows(tail, send_one, lanes),
            _ => RoundWeights::new(tail, send_one, packed_lanes),
        };
        let lane_weights = self.unscaled.take();
        let (round, left, right) = match (self.pending, lane_weights) {
            (None, Some(lanes)) => (weights.scale_and_evaluate(left, right, &lanes), left, right),
            (None, None) => (weights.evaluate(left, right), left, right),
            (Some(at), None) => weights.fold_round(left, right, at),
            (Some(_), Some(_)) => unreachable!("the first row round of a layer has no challenge"),
        };
        self.children = Some((left, right));
        Some(round)
    }

    /// Unused fold lanes stay implicit until only one row remains.
    /// Apply the last row challenge and restore the unit entries before
    /// reducing the fold and column coordinates.
    fn pad(self, lanes: ActiveLanes) -> Option<Vec<F>> {
        let (left, right) = self.children?;
        let active = lanes.count();
        let width = lanes.full_columns * FOLD_LANES;
        let mut padded = vec![F::ONE; 2 * width];
        for (row, child) in padded.chunks_exact_mut(width).zip([left, right]) {
            if let Some(at) = self.pending {
                let (lo, hi) = child.split_at(active);
                debug_assert_eq!(hi.len(), active);
                for (i, (&lo, &hi)) in lo.iter().zip(hi).enumerate() {
                    row[lanes.index(i)] = interpolate(lo, hi, at);
                }
            } else {
                for (i, &value) in child.iter().enumerate() {
                    row[lanes.index(i)] = value;
                }
            }
        }
        // Weights that no row round applied are not there to divide out.
        if let (Some(inverses), None) = (&self.scaled, &self.unscaled) {
            for (i, &inverse) in inverses.iter().enumerate() {
                padded[lanes.index(i)] *= inverse;
            }
        }
        Some(padded)
    }

    fn finish(self) -> Option<[F; 2]> {
        let evaluate = |values: &[F]| {
            self.pending
                .map_or(values[0], |at| interpolate(values[0], values[1], at))
        };
        let (left, right) = self.children?;
        Some([evaluate(left), evaluate(right)])
    }
}

/// For q = sum eq(y_tail, x_tail) L R, the incoming claim is
/// (1+y) q(0) + y q(1). Send q's leading coefficient and the endpoint
/// whose complement has nonzero weight.
fn reduce_round(
    exchange: &mut Exchange<'_>,
    masks: &mut MaskState<'_>,
    claim: &mut Affine,
    y: F,
    coefficients: Option<[F; 2]>,
) -> Option<F> {
    let endpoint = masks.round_field(exchange, || coefficients.unwrap()[0])?;
    let high = masks.round_field(exchange, || coefficients.unwrap()[1])?;
    let x = exchange.scalar()?;
    let (prior_weight, endpoint_weight) = if y == F::ZERO {
        (F::ONE + x, x)
    } else {
        let prior_weight = x * y.inverse();
        (prior_weight, F::ONE + x + (F::ONE + y) * prior_weight)
    };
    claim.scale(prior_weight);
    claim.add_scaled(&endpoint, endpoint_weight);
    claim.add_scaled(&high, x * (F::ONE + x));
    Some(x)
}

fn add_round([a, b]: [F; 2], [c, d]: [F; 2]) -> [F; 2] {
    [a + c, b + d]
}

fn unit_lane_weight(fold_point: &[F], active_folds: usize) -> F {
    // The upper two of the four fold lanes hold only ones. With any other
    // split this weight is wrong and an honest proof fails to verify, so
    // check the split in release builds too.
    const { assert!(ARITHMETIC_FOLDS == 2 && FOLD_LANES == 4) };
    assert_eq!(active_folds, ARITHMETIC_FOLDS);
    fold_point[1]
}

/// The longest tables that a round reduces on the calling thread. Asking the
/// workers costs more than such a round takes.
const SHORT_ROUND: usize = 1 << 16;

/// Whether a round over tables of `len` values stays on the calling thread.
fn on_this_thread(len: usize) -> bool {
    len <= SHORT_ROUND || crate::multicore::current_num_threads() <= 1
}

struct RoundWeights {
    low: Vec<F>,
    high: Vec<F>,
    send_one: bool,
    constant: F,
    /// The entries of a block whose left values already carry their low
    /// weights, in which case `low` is empty.
    scaled: usize,
}

/// The inverse of each value, or `None` if one of them is zero.
fn batch_inverse(values: &[F]) -> Option<Vec<F>> {
    let mut product = F::ONE;
    let mut inverses: Vec<F> = values
        .iter()
        .map(|&value| {
            let prefix = product;
            product *= value;
            prefix
        })
        .collect();
    if product == F::ZERO {
        return None;
    }
    let mut inverse = product.inverse();
    for (prefix, &value) in inverses.iter_mut().zip(values).rev() {
        *prefix *= inverse;
        inverse *= value;
    }
    Some(inverses)
}

impl RoundWeights {
    fn new(tail: &[F], send_one: bool, packed_lanes: Option<ActiveLanes>) -> Self {
        let lanes = packed_lanes.unwrap_or(ActiveLanes::full(0, ARITHMETIC_FOLDS));
        let columns_log = lanes.full_columns.ilog2() as usize;
        let row_log = columns_log + FOLD_LOG;
        let row_round = packed_lanes.is_some() && tail.len() >= row_log;
        let mut split = tail.len().div_ceil(2);
        if row_round && (lanes.columns != lanes.full_columns || split > columns_log) {
            // Keep the fold coordinates together. A truncated column
            // interval also needs all column coordinates on the same side.
            split = split.max(row_log);
        }
        let mut low = equality_table(&tail[..split]);
        let mut high = equality_table(&tail[split..]);
        let constant = if row_round {
            // Unit lanes contribute only to the endpoint.
            if split >= row_log {
                lanes.compact(&mut low);
            } else {
                ActiveLanes::full(columns_log - split, lanes.folds).compact(&mut high);
            }
            lanes.unit_weight(&tail[..row_log])
        } else {
            F::ZERO
        };
        Self {
            low,
            high,
            send_one,
            constant,
            scaled: 0,
        }
    }

    /// The weights of a row round over left values that carry the weights
    /// of their lanes. A block is one row of the active lanes.
    fn rows(tail: &[F], send_one: bool, lanes: ActiveLanes) -> Self {
        let row_log = lanes.full_columns.ilog2() as usize + FOLD_LOG;
        Self {
            low: Vec::new(),
            high: equality_table(&tail[row_log..]),
            send_one,
            constant: lanes.unit_weight(&tail[..row_log]),
            scaled: lanes.count(),
        }
    }

    /// Entries of a block.
    fn size(&self) -> usize {
        if self.scaled != 0 {
            self.scaled
        } else {
            self.low.len()
        }
    }

    fn block(&self, high: F, mut load: impl FnMut(usize) -> [F; 4]) -> [F; 2] {
        let mut endpoint = ProductSum::default();
        let mut quadratic = ProductSum::default();
        for (i, &w) in self.low.iter().enumerate() {
            let [a0, a1, b0, b1] = load(i);
            let (a, b) = if self.send_one { (a1, b1) } else { (a0, b0) };
            endpoint.add(w, a * b);
            quadratic.add(w, (a0 + a1) * (b0 + b1));
        }
        [endpoint.sum() * high, quadratic.sum() * high]
    }

    /// [`Self::block`] for whole slices of a block whose left values carry
    /// their lane weights, reusing caller-provided scratch buffers.
    #[allow(clippy::too_many_arguments)]
    fn scaled_block_raw(
        &self,
        a0: &[F],
        a1: &[F],
        b0: &[F],
        b1: &[F],
        left: &mut [F],
        right: &mut [F],
    ) -> [F; 2] {
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "aes",
            target_endian = "little"
        ))]
        {
            let _ = (left, right);
            neon_gkr::eval_scaled_block(a0, a1, b0, b1, self.send_one)
        }
        #[cfg(not(all(
            target_arch = "aarch64",
            target_feature = "aes",
            target_endian = "little"
        )))]
        {
            let (a, b) = if self.send_one { (a1, b1) } else { (a0, b0) };
            let mut endpoint = ProductSum::default();
            endpoint.add_pairs(a, b);
            let mut quadratic = ProductSum::default();
            let step = left.len();
            for start in (0..a0.len()).step_by(step) {
                let len = step.min(a0.len() - start);
                for i in 0..len {
                    left[i] = a0[start + i] + a1[start + i];
                    right[i] = b0[start + i] + b1[start + i];
                }
                quadratic.add_pairs(&left[..len], &right[..len]);
            }
            [endpoint.sum(), quadratic.sum()]
        }
    }

    fn evaluate(&self, a: &[F], b: &[F]) -> [F; 2] {
        let half = a.len() / 2;
        let size = self.size();
        let eval_block_raw = |block: usize, left_buf: &mut [F], right_buf: &mut [F]| -> [F; 2] {
            let start = block * size;
            if self.scaled != 0 {
                return self.scaled_block_raw(
                    &a[start..start + size],
                    &a[start + half..start + half + size],
                    &b[start..start + size],
                    &b[start + half..start + half + size],
                    left_buf,
                    right_buf,
                );
            }
            if binary_field::opt_f_enabled() {
                return binary_field::gkr_eval_block(
                    &self.low,
                    &a[start..start + size],
                    &a[start + half..start + half + size],
                    &b[start..start + size],
                    &b[start + half..start + half + size],
                    self.send_one,
                );
            }
            self.block(F::ONE, |j| {
                let i = start + j;
                [a[i], a[i + half], b[i], b[i + half]]
            })
        };
        let eval_slice = |base: usize, highs: &[F]| -> [F; 2] {
            #[cfg(all(
                target_arch = "aarch64",
                target_feature = "aes",
                target_endian = "little"
            ))]
            if self.scaled != 0 {
                let start = base * size;
                let n = highs.len() * size;
                return neon_gkr::eval_scaled_chunk(
                    &a[start..start + n],
                    &a[start + half..start + half + n],
                    &b[start..start + n],
                    &b[start + half..start + half + n],
                    highs,
                    size,
                    self.send_one,
                );
            }
            let mut left_buf = [F::ZERO; 256];
            let mut right_buf = [F::ZERO; 256];
            let mut acc_e = ProductSum::default();
            let mut acc_q = ProductSum::default();
            for (i, &high) in highs.iter().enumerate() {
                let [e, q] = eval_block_raw(base + i, &mut left_buf, &mut right_buf);
                acc_e.add(e, high);
                acc_q.add(q, high);
            }
            [acc_e.sum(), acc_q.sum()]
        };
        #[allow(unused_labels)]
        let mut coefficients = 'sum: {
            #[cfg(feature = "multicore")]
            if !on_this_thread(a.len()) && self.high.len() >= 32 {
                let threads = crate::multicore::current_num_threads();
                let blocks_per_task = (self.high.len() / (threads * 2)).max(16);
                break 'sum self
                    .high
                    .par_chunks(blocks_per_task)
                    .enumerate()
                    .map(|(chunk_idx, highs)| eval_slice(chunk_idx * blocks_per_task, highs))
                    .the_best_reduce(|| [F::ZERO; 2], add_round);
            }
            eval_slice(0, &self.high)
        };
        coefficients[0] += self.constant;
        coefficients
    }

    /// [`Self::evaluate`] for the first round of [`Self::rows`], which also
    /// multiplies each value of `a` by the weight of its lane.
    fn scale_and_evaluate(&self, a: &mut [F], b: &[F], lanes: &[F]) -> [F; 2] {
        let size = self.size();
        assert_eq!(size, lanes.len());
        let serial = on_this_thread(a.len());
        let half = a.len() / 2;
        let (a0, a1) = a.split_at_mut(half);
        let (b0, b1) = b.split_at(half);
        let eval_chunk =
            |base_block: usize, a0: &mut [F], a1: &mut [F], b0: &[F], b1: &[F]| -> [F; 2] {
                #[cfg(all(
                    target_arch = "aarch64",
                    target_feature = "aes",
                    target_endian = "little"
                ))]
                {
                    let n_blocks = a0.len() / size;
                    neon_gkr::scale_and_eval_scaled_chunk(
                        a0,
                        a1,
                        b0,
                        b1,
                        lanes,
                        &self.high[base_block..base_block + n_blocks],
                        size,
                        self.send_one,
                    )
                }
                #[cfg(not(all(
                    target_arch = "aarch64",
                    target_feature = "aes",
                    target_endian = "little"
                )))]
                {
                    let (mut left_buf, mut right_buf) = ([F::ZERO; 256], [F::ZERO; 256]);
                    let mut acc_e = ProductSum::default();
                    let mut acc_q = ProductSum::default();
                    for (offset, (((a0, a1), b0), b1)) in a0
                        .chunks_exact_mut(size)
                        .zip(a1.chunks_exact_mut(size))
                        .zip(b0.chunks_exact(size))
                        .zip(b1.chunks_exact(size))
                        .enumerate()
                    {
                        binary_field::mul_assign_slice(a0, lanes);
                        binary_field::mul_assign_slice(a1, lanes);
                        let [e, q] =
                            self.scaled_block_raw(a0, a1, b0, b1, &mut left_buf, &mut right_buf);
                        let high = self.high[base_block + offset];
                        acc_e.add(e, high);
                        acc_q.add(q, high);
                    }
                    [acc_e.sum(), acc_q.sum()]
                }
            };
        #[cfg(feature = "multicore")]
        if !serial && self.high.len() >= 32 {
            let threads = crate::multicore::current_num_threads();
            let blocks_per_task = (self.high.len() / (threads * 2)).max(16);
            let chunk_elems = blocks_per_task * size;
            let mut coefficients = a0
                .par_chunks_mut(chunk_elems)
                .zip(a1.par_chunks_mut(chunk_elems))
                .zip(b0.par_chunks(chunk_elems))
                .zip(b1.par_chunks(chunk_elems))
                .enumerate()
                .map(|(chunk_idx, (((a0, a1), b0), b1))| {
                    eval_chunk(chunk_idx * blocks_per_task, a0, a1, b0, b1)
                })
                .the_best_reduce(|| [F::ZERO; 2], add_round);
            coefficients[0] += self.constant;
            return coefficients;
        }
        let _ = serial;
        let mut coefficients = eval_chunk(0, a0, a1, b0, b1);
        coefficients[0] += self.constant;
        coefficients
    }

    /// Apply the previous challenge while accumulating this round's
    /// coefficients, retaining only the folded halves for the next round.
    fn fold_round<'a>(
        &self,
        left: &'a mut [F],
        right: &'a mut [F],
        challenge: F,
    ) -> ([F; 2], &'a mut [F], &'a mut [F]) {
        let serial = on_this_thread(left.len());
        let half = left.len() / 2;
        let (left, left_hi) = left.split_at_mut(half);
        let (right, right_hi) = right.split_at_mut(half);
        let (a0, a1) = left.split_at_mut(half / 2);
        let (a2, a3) = left_hi.split_at(half / 2);
        let (b0, b1) = right.split_at_mut(half / 2);
        let (b2, b3) = right_hi.split_at(half / 2);
        let size = self.size();
        let eval_chunk = |base_block: usize,
                          a0: &mut [F],
                          a1: &mut [F],
                          b0: &mut [F],
                          b1: &mut [F]|
         -> [F; 2] {
            let mut acc_e = ProductSum::default();
            let mut acc_q = ProductSum::default();
            if self.scaled != 0 {
                #[cfg(all(
                    target_arch = "aarch64",
                    target_feature = "aes",
                    target_endian = "little"
                ))]
                {
                    let n_blocks = a0.len() / size;
                    let start = base_block * size;
                    let n = a0.len();
                    return neon_gkr::fold_and_eval_scaled_chunk(
                        a0,
                        a1,
                        b0,
                        b1,
                        &a2[start..start + n],
                        &a3[start..start + n],
                        &b2[start..start + n],
                        &b3[start..start + n],
                        &self.high[base_block..base_block + n_blocks],
                        size,
                        challenge,
                        self.send_one,
                    );
                }
                #[cfg(not(all(
                    target_arch = "aarch64",
                    target_feature = "aes",
                    target_endian = "little"
                )))]
                {
                    let mut left_buf = [F::ZERO; 256];
                    let mut right_buf = [F::ZERO; 256];
                    // Bind 4 consecutive blocks per kernel call to reduce
                    // out-of-line call overhead while staying L1-resident.
                    const SUB_BLOCKS: usize = 4;
                    let sub_elems = SUB_BLOCKS * size;
                    for (sub_idx, (((a0s, a1s), b0s), b1s)) in a0
                        .chunks_mut(sub_elems)
                        .zip(a1.chunks_mut(sub_elems))
                        .zip(b0.chunks_mut(sub_elems))
                        .zip(b1.chunks_mut(sub_elems))
                        .enumerate()
                    {
                        let sub_block0 = base_block + sub_idx * SUB_BLOCKS;
                        let start = sub_block0 * size;
                        let n = a0s.len();
                        binary_field::bind_halves_in_place(a0s, &a2[start..start + n], challenge);
                        binary_field::bind_halves_in_place(a1s, &a3[start..start + n], challenge);
                        binary_field::bind_halves_in_place(b0s, &b2[start..start + n], challenge);
                        binary_field::bind_halves_in_place(b1s, &b3[start..start + n], challenge);
                        for (off, (((a0b, a1b), b0b), b1b)) in a0s
                            .chunks_exact(size)
                            .zip(a1s.chunks_exact(size))
                            .zip(b0s.chunks_exact(size))
                            .zip(b1s.chunks_exact(size))
                            .enumerate()
                        {
                            let [e, q] = self.scaled_block_raw(
                                a0b,
                                a1b,
                                b0b,
                                b1b,
                                &mut left_buf,
                                &mut right_buf,
                            );
                            let high = self.high[sub_block0 + off];
                            acc_e.add(e, high);
                            acc_q.add(q, high);
                        }
                    }
                    return [acc_e.sum(), acc_q.sum()];
                }
            }
            for (offset, (((a0, a1), b0), b1)) in a0
                .chunks_exact_mut(size)
                .zip(a1.chunks_exact_mut(size))
                .zip(b0.chunks_exact_mut(size))
                .zip(b1.chunks_exact_mut(size))
                .enumerate()
            {
                let block = base_block + offset;
                let start = block * size;
                let [e, q] = if binary_field::opt_f_enabled() {
                    binary_field::gkr_fold_round_block(
                        &self.low,
                        a0,
                        a1,
                        b0,
                        b1,
                        &a2[start..start + size],
                        &a3[start..start + size],
                        &b2[start..start + size],
                        &b3[start..start + size],
                        challenge,
                        self.send_one,
                    )
                } else {
                    self.block(F::ONE, |i| {
                        let j = start + i;
                        a0[i] = interpolate(a0[i], a2[j], challenge);
                        a1[i] = interpolate(a1[i], a3[j], challenge);
                        b0[i] = interpolate(b0[i], b2[j], challenge);
                        b1[i] = interpolate(b1[i], b3[j], challenge);
                        [a0[i], a1[i], b0[i], b1[i]]
                    })
                };
                let high = self.high[block];
                acc_e.add(e, high);
                acc_q.add(q, high);
            }
            [acc_e.sum(), acc_q.sum()]
        };
        #[allow(unused_labels)]
        let mut coefficients = 'sum: {
            #[cfg(feature = "multicore")]
            if !serial && self.high.len() >= 32 {
                let threads = crate::multicore::current_num_threads();
                let blocks_per_task = (self.high.len() / (threads * 2)).max(16);
                let chunk_elems = blocks_per_task * size;
                break 'sum a0
                    .par_chunks_mut(chunk_elems)
                    .zip(a1.par_chunks_mut(chunk_elems))
                    .zip(b0.par_chunks_mut(chunk_elems))
                    .zip(b1.par_chunks_mut(chunk_elems))
                    .enumerate()
                    .map(|(chunk_idx, (((a0, a1), b0), b1))| {
                        eval_chunk(chunk_idx * blocks_per_task, a0, a1, b0, b1)
                    })
                    .the_best_reduce(|| [F::ZERO; 2], add_round);
            }
            let _ = serial;
            eval_chunk(0, a0, a1, b0, b1)
        };
        coefficients[0] += self.constant;
        (coefficients, left, right)
    }
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "aes",
    target_endian = "little"
))]
#[allow(unsafe_code)]
mod neon_gkr {
    use super::F;
    use core::arch::aarch64::*;
    use core::mem::transmute;

    #[inline(always)]
    unsafe fn poly_vec() -> uint64x2_t {
        unsafe { vdupq_n_u64(0x87) }
    }

    #[inline(always)]
    unsafe fn zero_vec() -> uint64x2_t {
        unsafe { vdupq_n_u64(0) }
    }

    #[inline(always)]
    unsafe fn eor3(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
        #[cfg(target_feature = "sha3")]
        {
            unsafe { veor3q_u64(a, b, c) }
        }
        #[cfg(not(target_feature = "sha3"))]
        {
            unsafe { veorq_u64(a, veorq_u64(b, c)) }
        }
    }

    #[inline(always)]
    unsafe fn from_f(v: F) -> uint64x2_t {
        unsafe { transmute::<u128, uint64x2_t>(v.bits()) }
    }

    #[inline(always)]
    unsafe fn to_f(v: uint64x2_t) -> F {
        F::from_bits(unsafe { transmute::<uint64x2_t, u128>(v) })
    }

    #[inline(always)]
    unsafe fn load(p: *const F) -> uint64x2_t {
        unsafe { vld1q_u64(p.cast::<u64>()) }
    }

    #[inline(always)]
    unsafe fn store(p: *mut F, v: uint64x2_t) {
        unsafe { vst1q_u64(p.cast::<u64>(), v) }
    }

    #[inline(always)]
    unsafe fn swap64(v: uint64x2_t) -> uint64x2_t {
        unsafe { vextq_u64::<1>(v, v) }
    }

    #[inline(always)]
    unsafe fn pmull_lo(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        unsafe { transmute(vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b))) }
    }

    #[inline(always)]
    unsafe fn pmull_hi(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        unsafe {
            transmute(vmull_high_p64(
                vreinterpretq_p64_u64(a),
                vreinterpretq_p64_u64(b),
            ))
        }
    }

    #[inline(always)]
    unsafe fn reduce_cross(
        lo: uint64x2_t,
        cross: uint64x2_t,
        hi: uint64x2_t,
        poly: uint64x2_t,
        zero: uint64x2_t,
    ) -> uint64x2_t {
        unsafe {
            let upper = pmull_hi(hi, poly);
            let mid = veorq_u64(cross, upper);
            let spill = veorq_u64(hi, swap64(mid));
            let lower = pmull_lo(spill, poly);
            let shifted = vextq_u64::<1>(zero, mid);
            eor3(lo, lower, shifted)
        }
    }

    #[inline(always)]
    unsafe fn mul_const(
        a: uint64x2_t,
        b: uint64x2_t,
        b_sw: uint64x2_t,
        poly: uint64x2_t,
        zero: uint64x2_t,
    ) -> uint64x2_t {
        unsafe {
            let lo = pmull_lo(a, b);
            let hi = pmull_hi(a, b);
            let m0 = pmull_lo(a, b_sw);
            let m1 = pmull_hi(a, b_sw);
            let upper = pmull_hi(hi, poly);
            let mid = eor3(m0, m1, upper);
            let spill = veorq_u64(hi, swap64(mid));
            let lower = pmull_lo(spill, poly);
            let shifted = vextq_u64::<1>(zero, mid);
            eor3(lo, lower, shifted)
        }
    }

    #[inline(always)]
    unsafe fn acc_mul_sw(
        lo: &mut uint64x2_t,
        cross: &mut uint64x2_t,
        hi: &mut uint64x2_t,
        a: uint64x2_t,
        b: uint64x2_t,
        b_sw: uint64x2_t,
    ) {
        unsafe {
            *lo = veorq_u64(*lo, pmull_lo(a, b));
            *hi = veorq_u64(*hi, pmull_hi(a, b));
            *cross = eor3(*cross, pmull_lo(a, b_sw), pmull_hi(a, b_sw));
        }
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    unsafe fn acc_mul2(
        lo: &mut uint64x2_t,
        cross: &mut uint64x2_t,
        hi: &mut uint64x2_t,
        a0: uint64x2_t,
        b0: uint64x2_t,
        a1: uint64x2_t,
        b1: uint64x2_t,
    ) {
        unsafe {
            let b0_sw = swap64(b0);
            let b1_sw = swap64(b1);
            *lo = eor3(*lo, pmull_lo(a0, b0), pmull_lo(a1, b1));
            *hi = eor3(*hi, pmull_hi(a0, b0), pmull_hi(a1, b1));
            let c0 = veorq_u64(pmull_lo(a0, b0_sw), pmull_hi(a0, b0_sw));
            let c1 = veorq_u64(pmull_lo(a1, b1_sw), pmull_hi(a1, b1_sw));
            *cross = eor3(*cross, c0, c1);
        }
    }

    #[inline(always)]
    unsafe fn eval_block_inner<const SEND_ONE: bool>(
        pa0: *const F,
        pa1: *const F,
        pb0: *const F,
        pb1: *const F,
        size: usize,
        poly: uint64x2_t,
        zero: uint64x2_t,
    ) -> (uint64x2_t, uint64x2_t) {
        unsafe {
            let (mut e_lo, mut e_c, mut e_hi) = (zero, zero, zero);
            let (mut q_lo, mut q_c, mut q_hi) = (zero, zero, zero);
            let mut i = 0;
            while i + 2 <= size {
                let va0_0 = load(pa0.add(i));
                let va1_0 = load(pa1.add(i));
                let vb0_0 = load(pb0.add(i));
                let vb1_0 = load(pb1.add(i));
                let va0_1 = load(pa0.add(i + 1));
                let va1_1 = load(pa1.add(i + 1));
                let vb0_1 = load(pb0.add(i + 1));
                let vb1_1 = load(pb1.add(i + 1));
                if SEND_ONE {
                    acc_mul2(&mut e_lo, &mut e_c, &mut e_hi, va1_0, vb1_0, va1_1, vb1_1);
                } else {
                    acc_mul2(&mut e_lo, &mut e_c, &mut e_hi, va0_0, vb0_0, va0_1, vb0_1);
                }
                acc_mul2(
                    &mut q_lo,
                    &mut q_c,
                    &mut q_hi,
                    veorq_u64(va0_0, va1_0),
                    veorq_u64(vb0_0, vb1_0),
                    veorq_u64(va0_1, va1_1),
                    veorq_u64(vb0_1, vb1_1),
                );
                i += 2;
            }
            if i < size {
                let va0 = load(pa0.add(i));
                let va1 = load(pa1.add(i));
                let vb0 = load(pb0.add(i));
                let vb1 = load(pb1.add(i));
                let (ea, eb) = if SEND_ONE { (va1, vb1) } else { (va0, vb0) };
                acc_mul_sw(&mut e_lo, &mut e_c, &mut e_hi, ea, eb, swap64(eb));
                let qa = veorq_u64(va0, va1);
                let qb = veorq_u64(vb0, vb1);
                acc_mul_sw(&mut q_lo, &mut q_c, &mut q_hi, qa, qb, swap64(qb));
            }
            (
                reduce_cross(e_lo, e_c, e_hi, poly, zero),
                reduce_cross(q_lo, q_c, q_hi, poly, zero),
            )
        }
    }

    pub(super) fn eval_scaled_block(
        a0: &[F],
        a1: &[F],
        b0: &[F],
        b1: &[F],
        send_one: bool,
    ) -> [F; 2] {
        let len = a0.len();
        assert_eq!(a1.len(), len);
        assert_eq!(b0.len(), len);
        assert_eq!(b1.len(), len);
        // SAFETY: All four slices have length `len`, and the target guarantees NEON + AES/PMULL.
        unsafe {
            let poly = poly_vec();
            let zero = zero_vec();
            let (e, q) = if send_one {
                eval_block_inner::<true>(
                    a0.as_ptr(),
                    a1.as_ptr(),
                    b0.as_ptr(),
                    b1.as_ptr(),
                    len,
                    poly,
                    zero,
                )
            } else {
                eval_block_inner::<false>(
                    a0.as_ptr(),
                    a1.as_ptr(),
                    b0.as_ptr(),
                    b1.as_ptr(),
                    len,
                    poly,
                    zero,
                )
            };
            [to_f(e), to_f(q)]
        }
    }

    #[inline(never)]
    pub(super) fn eval_scaled_chunk(
        a0: &[F],
        a1: &[F],
        b0: &[F],
        b1: &[F],
        highs: &[F],
        size: usize,
        send_one: bool,
    ) -> [F; 2] {
        let total = highs.len().checked_mul(size).expect("chunk size overflow");
        assert_eq!(a0.len(), total);
        assert_eq!(a1.len(), total);
        assert_eq!(b0.len(), total);
        assert_eq!(b1.len(), total);
        // SAFETY: All four slices have length `highs.len() * size`.
        unsafe {
            let poly = poly_vec();
            let zero = zero_vec();
            let (mut te_lo, mut te_c, mut te_hi) = (zero, zero, zero);
            let (mut tq_lo, mut tq_c, mut tq_hi) = (zero, zero, zero);
            let (pa0, pa1, pb0, pb1) = (a0.as_ptr(), a1.as_ptr(), b0.as_ptr(), b1.as_ptr());
            for (b, &high) in highs.iter().enumerate() {
                let off = b * size;
                let (e, q) = if send_one {
                    eval_block_inner::<true>(
                        pa0.add(off),
                        pa1.add(off),
                        pb0.add(off),
                        pb1.add(off),
                        size,
                        poly,
                        zero,
                    )
                } else {
                    eval_block_inner::<false>(
                        pa0.add(off),
                        pa1.add(off),
                        pb0.add(off),
                        pb1.add(off),
                        size,
                        poly,
                        zero,
                    )
                };
                let vh = from_f(high);
                let vh_sw = swap64(vh);
                acc_mul_sw(&mut te_lo, &mut te_c, &mut te_hi, e, vh, vh_sw);
                acc_mul_sw(&mut tq_lo, &mut tq_c, &mut tq_hi, q, vh, vh_sw);
            }
            [
                to_f(reduce_cross(te_lo, te_c, te_hi, poly, zero)),
                to_f(reduce_cross(tq_lo, tq_c, tq_hi, poly, zero)),
            ]
        }
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    unsafe fn scale_and_eval_chunk_inner<const SEND_ONE: bool>(
        pa0: *mut F,
        pa1: *mut F,
        pb0: *const F,
        pb1: *const F,
        pl: *const F,
        highs: &[F],
        size: usize,
    ) -> [F; 2] {
        unsafe {
            let poly = poly_vec();
            let zero = zero_vec();
            let (mut te_lo, mut te_c, mut te_hi) = (zero, zero, zero);
            let (mut tq_lo, mut tq_c, mut tq_hi) = (zero, zero, zero);
            for (b, &high) in highs.iter().enumerate() {
                let off = b * size;
                let (mut e_lo, mut e_c, mut e_hi) = (zero, zero, zero);
                let (mut q_lo, mut q_c, mut q_hi) = (zero, zero, zero);
                let mut i = 0;
                while i + 2 <= size {
                    let vl0 = load(pl.add(i));
                    let vl1 = load(pl.add(i + 1));
                    let vl0_sw = swap64(vl0);
                    let vl1_sw = swap64(vl1);
                    let na0_0 = mul_const(load(pa0.add(off + i)), vl0, vl0_sw, poly, zero);
                    let na1_0 = mul_const(load(pa1.add(off + i)), vl0, vl0_sw, poly, zero);
                    let na0_1 = mul_const(load(pa0.add(off + i + 1)), vl1, vl1_sw, poly, zero);
                    let na1_1 = mul_const(load(pa1.add(off + i + 1)), vl1, vl1_sw, poly, zero);
                    store(pa0.add(off + i), na0_0);
                    store(pa1.add(off + i), na1_0);
                    store(pa0.add(off + i + 1), na0_1);
                    store(pa1.add(off + i + 1), na1_1);
                    let vb0_0 = load(pb0.add(off + i));
                    let vb1_0 = load(pb1.add(off + i));
                    let vb0_1 = load(pb0.add(off + i + 1));
                    let vb1_1 = load(pb1.add(off + i + 1));
                    if SEND_ONE {
                        acc_mul2(&mut e_lo, &mut e_c, &mut e_hi, na1_0, vb1_0, na1_1, vb1_1);
                    } else {
                        acc_mul2(&mut e_lo, &mut e_c, &mut e_hi, na0_0, vb0_0, na0_1, vb0_1);
                    }
                    acc_mul2(
                        &mut q_lo,
                        &mut q_c,
                        &mut q_hi,
                        veorq_u64(na0_0, na1_0),
                        veorq_u64(vb0_0, vb1_0),
                        veorq_u64(na0_1, na1_1),
                        veorq_u64(vb0_1, vb1_1),
                    );
                    i += 2;
                }
                if i < size {
                    let vl = load(pl.add(i));
                    let vl_sw = swap64(vl);
                    let na0 = mul_const(load(pa0.add(off + i)), vl, vl_sw, poly, zero);
                    let na1 = mul_const(load(pa1.add(off + i)), vl, vl_sw, poly, zero);
                    store(pa0.add(off + i), na0);
                    store(pa1.add(off + i), na1);
                    let vb0 = load(pb0.add(off + i));
                    let vb1 = load(pb1.add(off + i));
                    let (ea, eb) = if SEND_ONE { (na1, vb1) } else { (na0, vb0) };
                    acc_mul_sw(&mut e_lo, &mut e_c, &mut e_hi, ea, eb, swap64(eb));
                    let qa = veorq_u64(na0, na1);
                    let qb = veorq_u64(vb0, vb1);
                    acc_mul_sw(&mut q_lo, &mut q_c, &mut q_hi, qa, qb, swap64(qb));
                }
                let e = reduce_cross(e_lo, e_c, e_hi, poly, zero);
                let q = reduce_cross(q_lo, q_c, q_hi, poly, zero);
                let vh = from_f(high);
                let vh_sw = swap64(vh);
                acc_mul_sw(&mut te_lo, &mut te_c, &mut te_hi, e, vh, vh_sw);
                acc_mul_sw(&mut tq_lo, &mut tq_c, &mut tq_hi, q, vh, vh_sw);
            }
            [
                to_f(reduce_cross(te_lo, te_c, te_hi, poly, zero)),
                to_f(reduce_cross(tq_lo, tq_c, tq_hi, poly, zero)),
            ]
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn scale_and_eval_scaled_chunk(
        a0: &mut [F],
        a1: &mut [F],
        b0: &[F],
        b1: &[F],
        lanes: &[F],
        highs: &[F],
        size: usize,
        send_one: bool,
    ) -> [F; 2] {
        let total = highs.len().checked_mul(size).expect("chunk size overflow");
        assert_eq!(a0.len(), total);
        assert_eq!(a1.len(), total);
        assert_eq!(b0.len(), total);
        assert_eq!(b1.len(), total);
        assert_eq!(lanes.len(), size);
        // SAFETY: All four block slices have length `highs.len() * size` and `lanes.len() == size`.
        unsafe {
            if send_one {
                scale_and_eval_chunk_inner::<true>(
                    a0.as_mut_ptr(),
                    a1.as_mut_ptr(),
                    b0.as_ptr(),
                    b1.as_ptr(),
                    lanes.as_ptr(),
                    highs,
                    size,
                )
            } else {
                scale_and_eval_chunk_inner::<false>(
                    a0.as_mut_ptr(),
                    a1.as_mut_ptr(),
                    b0.as_ptr(),
                    b1.as_ptr(),
                    lanes.as_ptr(),
                    highs,
                    size,
                )
            }
        }
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    unsafe fn fold_and_eval_chunk_inner<const SEND_ONE: bool>(
        pa0: *mut F,
        pa1: *mut F,
        pb0: *mut F,
        pb1: *mut F,
        pa2: *const F,
        pa3: *const F,
        pb2: *const F,
        pb3: *const F,
        highs: &[F],
        size: usize,
        challenge: F,
    ) -> [F; 2] {
        unsafe {
            let poly = poly_vec();
            let zero = zero_vec();
            let vx = from_f(challenge);
            let vx_sw = swap64(vx);
            let (mut te_lo, mut te_c, mut te_hi) = (zero, zero, zero);
            let (mut tq_lo, mut tq_c, mut tq_hi) = (zero, zero, zero);
            for (b, &high) in highs.iter().enumerate() {
                let off = b * size;
                let (mut e_lo, mut e_c, mut e_hi) = (zero, zero, zero);
                let (mut q_lo, mut q_c, mut q_hi) = (zero, zero, zero);
                let mut i = 0;
                while i + 2 <= size {
                    let j0 = off + i;
                    let j1 = j0 + 1;
                    let va0_0 = load(pa0.add(j0));
                    let va1_0 = load(pa1.add(j0));
                    let vb0_0 = load(pb0.add(j0));
                    let vb1_0 = load(pb1.add(j0));
                    let na0_0 = veorq_u64(
                        va0_0,
                        mul_const(veorq_u64(va0_0, load(pa2.add(j0))), vx, vx_sw, poly, zero),
                    );
                    let na1_0 = veorq_u64(
                        va1_0,
                        mul_const(veorq_u64(va1_0, load(pa3.add(j0))), vx, vx_sw, poly, zero),
                    );
                    let nb0_0 = veorq_u64(
                        vb0_0,
                        mul_const(veorq_u64(vb0_0, load(pb2.add(j0))), vx, vx_sw, poly, zero),
                    );
                    let nb1_0 = veorq_u64(
                        vb1_0,
                        mul_const(veorq_u64(vb1_0, load(pb3.add(j0))), vx, vx_sw, poly, zero),
                    );
                    let va0_1 = load(pa0.add(j1));
                    let va1_1 = load(pa1.add(j1));
                    let vb0_1 = load(pb0.add(j1));
                    let vb1_1 = load(pb1.add(j1));
                    let na0_1 = veorq_u64(
                        va0_1,
                        mul_const(veorq_u64(va0_1, load(pa2.add(j1))), vx, vx_sw, poly, zero),
                    );
                    let na1_1 = veorq_u64(
                        va1_1,
                        mul_const(veorq_u64(va1_1, load(pa3.add(j1))), vx, vx_sw, poly, zero),
                    );
                    let nb0_1 = veorq_u64(
                        vb0_1,
                        mul_const(veorq_u64(vb0_1, load(pb2.add(j1))), vx, vx_sw, poly, zero),
                    );
                    let nb1_1 = veorq_u64(
                        vb1_1,
                        mul_const(veorq_u64(vb1_1, load(pb3.add(j1))), vx, vx_sw, poly, zero),
                    );
                    store(pa0.add(j0), na0_0);
                    store(pa1.add(j0), na1_0);
                    store(pb0.add(j0), nb0_0);
                    store(pb1.add(j0), nb1_0);
                    store(pa0.add(j1), na0_1);
                    store(pa1.add(j1), na1_1);
                    store(pb0.add(j1), nb0_1);
                    store(pb1.add(j1), nb1_1);
                    if SEND_ONE {
                        acc_mul2(&mut e_lo, &mut e_c, &mut e_hi, na1_0, nb1_0, na1_1, nb1_1);
                    } else {
                        acc_mul2(&mut e_lo, &mut e_c, &mut e_hi, na0_0, nb0_0, na0_1, nb0_1);
                    }
                    acc_mul2(
                        &mut q_lo,
                        &mut q_c,
                        &mut q_hi,
                        veorq_u64(na0_0, na1_0),
                        veorq_u64(nb0_0, nb1_0),
                        veorq_u64(na0_1, na1_1),
                        veorq_u64(nb0_1, nb1_1),
                    );
                    i += 2;
                }
                if i < size {
                    let j = off + i;
                    let va0 = load(pa0.add(j));
                    let va1 = load(pa1.add(j));
                    let vb0 = load(pb0.add(j));
                    let vb1 = load(pb1.add(j));
                    let na0 = veorq_u64(
                        va0,
                        mul_const(veorq_u64(va0, load(pa2.add(j))), vx, vx_sw, poly, zero),
                    );
                    let na1 = veorq_u64(
                        va1,
                        mul_const(veorq_u64(va1, load(pa3.add(j))), vx, vx_sw, poly, zero),
                    );
                    let nb0 = veorq_u64(
                        vb0,
                        mul_const(veorq_u64(vb0, load(pb2.add(j))), vx, vx_sw, poly, zero),
                    );
                    let nb1 = veorq_u64(
                        vb1,
                        mul_const(veorq_u64(vb1, load(pb3.add(j))), vx, vx_sw, poly, zero),
                    );
                    store(pa0.add(j), na0);
                    store(pa1.add(j), na1);
                    store(pb0.add(j), nb0);
                    store(pb1.add(j), nb1);
                    let (ea, eb) = if SEND_ONE { (na1, nb1) } else { (na0, nb0) };
                    acc_mul_sw(&mut e_lo, &mut e_c, &mut e_hi, ea, eb, swap64(eb));
                    let qa = veorq_u64(na0, na1);
                    let qb = veorq_u64(nb0, nb1);
                    acc_mul_sw(&mut q_lo, &mut q_c, &mut q_hi, qa, qb, swap64(qb));
                }
                let e = reduce_cross(e_lo, e_c, e_hi, poly, zero);
                let q = reduce_cross(q_lo, q_c, q_hi, poly, zero);
                let vh = from_f(high);
                let vh_sw = swap64(vh);
                acc_mul_sw(&mut te_lo, &mut te_c, &mut te_hi, e, vh, vh_sw);
                acc_mul_sw(&mut tq_lo, &mut tq_c, &mut tq_hi, q, vh, vh_sw);
            }
            [
                to_f(reduce_cross(te_lo, te_c, te_hi, poly, zero)),
                to_f(reduce_cross(tq_lo, tq_c, tq_hi, poly, zero)),
            ]
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn fold_and_eval_scaled_chunk(
        a0: &mut [F],
        a1: &mut [F],
        b0: &mut [F],
        b1: &mut [F],
        a2: &[F],
        a3: &[F],
        b2: &[F],
        b3: &[F],
        highs: &[F],
        size: usize,
        challenge: F,
        send_one: bool,
    ) -> [F; 2] {
        let total = highs.len().checked_mul(size).expect("chunk size overflow");
        assert_eq!(a0.len(), total);
        assert_eq!(a1.len(), total);
        assert_eq!(b0.len(), total);
        assert_eq!(b1.len(), total);
        assert_eq!(a2.len(), total);
        assert_eq!(a3.len(), total);
        assert_eq!(b2.len(), total);
        assert_eq!(b3.len(), total);
        // SAFETY: All eight slices have length `highs.len() * size`.
        unsafe {
            if send_one {
                fold_and_eval_chunk_inner::<true>(
                    a0.as_mut_ptr(),
                    a1.as_mut_ptr(),
                    b0.as_mut_ptr(),
                    b1.as_mut_ptr(),
                    a2.as_ptr(),
                    a3.as_ptr(),
                    b2.as_ptr(),
                    b3.as_ptr(),
                    highs,
                    size,
                    challenge,
                )
            } else {
                fold_and_eval_chunk_inner::<false>(
                    a0.as_mut_ptr(),
                    a1.as_mut_ptr(),
                    b0.as_mut_ptr(),
                    b1.as_mut_ptr(),
                    a2.as_ptr(),
                    a3.as_ptr(),
                    b2.as_ptr(),
                    b3.as_ptr(),
                    highs,
                    size,
                    challenge,
                )
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn joined_products_match_the_dense_terminal_evaluation() {
        for mode in [WitnessProducts::Stream, WitnessProducts::Reuse] {
            joined_products_with_column_prefix(4, mode);
            joined_products_with_column_prefix(3, mode);
        }
    }

    fn joined_products_with_column_prefix(active_columns: usize, mode: WitnessProducts) {
        let shape = Shape::new(7, 2).unwrap();
        let width = shape.columns() * FOLD_LANES;
        let active = shape.columns() * ARITHMETIC_FOLDS;
        let mut witness = Packed::new(1 << shape.log_bits());
        for (i, word) in witness.words.iter_mut().enumerate() {
            *word = (17 + i as u64).wrapping_mul(0xa2b6_0434_7e5a_a946);
        }
        let images: [_; ARITHMETIC_FOLDS] = core::array::from_fn(|fold| {
            (0..shape.rows())
                .map(|row| F::from_bits((1 + row + fold * 73) as u128 * 0x1_5566_ee88_ac75))
                .collect::<Vec<_>>()
        });
        let mut dense = vec![vec![F::ONE; shape.rows()]; 2 * width];
        for (lane, column) in dense[..active].iter_mut().enumerate() {
            let (fold, col) = (lane / shape.columns(), lane % shape.columns());
            for (row, value) in column.iter_mut().enumerate() {
                if col < active_columns && witness.bit(col * shape.rows() + row) {
                    *value = images[fold][row];
                }
            }
        }
        let positions = [(active, 128), (width + 1, 13), (width + active, 37)];
        for (lane, len) in positions {
            for (i, v) in dense[lane][..len].iter_mut().enumerate() {
                *v = F::from_bits((i as u128 + 3) * 0x1253_fe11_6071);
            }
        }
        let trees =
            positions.map(|(lane, len)| AuxiliaryTree::new(lane, dense[lane][..len].to_vec()));
        let mut exchange = Exchange {
            transcript: super::super::Blake2sTranscript::with_domain("combined GKR test"),
            wire: super::super::Wire::new(),
            compact_work: true,
        };
        let lane_log = shape.columns_log + FOLD_LOG;
        let challenge = exchange.challenge(lane_log).unwrap();
        let root = equality_table(&challenge)
            .into_iter()
            .zip(dense[..width].iter().zip(&dense[width..]))
            .fold(F::ZERO, |sum, (w, (left, right))| {
                sum + w * left
                    .iter()
                    .chain(right)
                    .fold(F::ONE, |product, &v| product * v)
            });
        // As in the opening, one more layer joins the two blocks of lanes.
        let layout = MaskLayout::new(shape).with_tree(lane_log + shape.rows_log, 1);
        let mut pads: Vec<_> = (0..layout.words())
            .map(|i| F::from_bits((i as u128 + 5) * 0x2f17_93a1_44d5))
            .collect();
        layout.prepare(&mut pads);
        let mut masks = MaskState::new(layout, Some(&pads));
        let (point, branch, reduced) = reduce_witness_with_auxiliary(
            &mut exchange,
            shape,
            active_columns,
            Images::Stored(&images),
            Some((&witness, trees.into())),
            challenge,
            Affine::public(root),
            &mut masks,
            mode,
        )
        .unwrap();
        let mut lane_point = point[..lane_log].to_vec();
        lane_point.push(branch);
        let row_weights = equality_table(&point[lane_log..]);
        let expected = equality_table(&lane_point)
            .into_iter()
            .zip(dense)
            .fold(F::ZERO, |sum, (weight, lane)| {
                sum + weight * super::super::dot(&lane, &row_weights)
            });
        // The announced value and the weighted pads give the clear claim.
        let (announced, weights) = masks.finish(&mut exchange, reduced).unwrap();
        assert_eq!(announced + super::super::dot(&pads, &weights), expected);
    }

    // Scaling the left children by their lane weights must leave every row
    // round and the padded children as they are without it.
    #[test]
    fn scaled_lanes_give_the_same_rounds_and_children() {
        let mut seed = 0x1319_8a2e_0370_7344_u128;
        let mut next = || {
            seed = seed
                .wrapping_mul(0x2545_f491_4f6c_dd1d_0000_0001)
                .wrapping_add(0x9e37_79b9_7f4a_7c15);
            F::from_bits(seed ^ (seed >> 57))
        };
        for (columns_log, active_columns, row_log) in [(2, 4, 3), (3, 5, 4), (0, 1, 2)] {
            let lanes = ActiveLanes {
                columns: active_columns,
                ..ActiveLanes::full(columns_log, ARITHMETIC_FOLDS)
            };
            let lane_log = columns_log + FOLD_LOG;
            let children: Vec<F> = (0..lanes.count() << (row_log + 1))
                .map(|_| next())
                .collect();
            let point: Vec<F> = (0..lane_log + row_log).map(|_| next()).collect();
            let challenges: Vec<F> = (0..row_log).map(|_| next()).collect();
            let run = |scale: bool, point: &[F]| {
                let mut children = children.clone();
                let mut layer = FoldedLayer::new(Some(&mut children));
                if scale {
                    layer.scale_lanes(&point[..lane_log], lanes);
                }
                let scaled = layer.scaled.is_some();
                let mut rounds = Vec::new();
                for (i, &challenge) in (lane_log..point.len()).rev().zip(&challenges) {
                    let send_one = (i - lane_log).is_multiple_of(2);
                    rounds.push(layer.coefficients(&point[..i], send_one, Some(lanes)));
                    layer.pending = Some(challenge);
                }
                (rounds, layer.pad(lanes), scaled)
            };
            let (expected, padded, _) = run(false, &point);
            let (rounds, scaled_padded, scaled) = run(true, &point);
            assert!(scaled);
            assert_eq!(rounds, expected);
            assert_eq!(scaled_padded, padded);

            // A zero lane weight has no inverse. The layer stays unscaled.
            let mut boolean = point.clone();
            boolean[0] = F::ZERO;
            let (expected, padded, _) = run(false, &boolean);
            let (rounds, unscaled_padded, scaled) = run(true, &boolean);
            assert!(!scaled);
            assert_eq!(rounds, expected);
            assert_eq!(unscaled_padded, padded);
        }
    }

    #[test]
    fn batch_inverse_inverts_each_value_and_refuses_zero() {
        let values: Vec<F> = (1..40u128)
            .map(|i| F::from_bits(i * 0x7f4a_7c15_9e37_79b9))
            .collect();
        let inverses = batch_inverse(&values).unwrap();
        for (&value, &inverse) in values.iter().zip(&inverses) {
            assert_eq!(value * inverse, F::ONE);
        }
        assert_eq!(batch_inverse(&[]), Some(Vec::new()));
        let mut values = values;
        values[17] = F::ZERO;
        assert_eq!(batch_inverse(&values), None);
    }

    #[test]
    fn row_weights_match_dense_active_lanes() {
        for columns_log in 0..=8 {
            let width = 1 << columns_log;
            for row_log in 0..=4 {
                let point: Vec<_> = (0..columns_log + FOLD_LOG + row_log)
                    .map(|i| F::from_bits((i + 1) as u128 * 0x39f2_b4c6_ad72))
                    .collect();
                let weights = RoundWeights::new(
                    &point,
                    false,
                    Some(ActiveLanes::full(columns_log, ARITHMETIC_FOLDS)),
                );
                let dense = equality_table(&point);
                let mut active = dense
                    .chunks_exact(width * FOLD_LANES)
                    .flat_map(|row| row[..width * ARITHMETIC_FOLDS].iter().copied());
                for &high in &weights.high {
                    for &low in &weights.low {
                        assert_eq!(active.next(), Some(high * low));
                    }
                }
                assert_eq!(active.next(), None);
                assert_eq!(
                    weights.constant,
                    dense
                        .chunks_exact(width * FOLD_LANES)
                        .fold(F::ZERO, |sum, row| {
                            row[width * ARITHMETIC_FOLDS..]
                                .iter()
                                .fold(sum, |sum, value| sum + *value)
                        }),
                );
            }
        }
    }

    #[test]
    fn packed_leaf_round_matches_dense_products() {
        for columns_log in [0, 2, 3, 4, 5, 6, 7] {
            let shape = Shape::new(7, columns_log).unwrap();
            let mut witness = Packed::new(1 << shape.log_bits());
            for (i, word) in witness.words.iter_mut().enumerate() {
                *word = (17 + i as u64).wrapping_mul(0xa2b6_0434_7e5a_a946);
            }
            let images: [_; ARITHMETIC_FOLDS] = core::array::from_fn(|fold| {
                (0..shape.rows())
                    .map(|row| F::from_bits((1 + row + fold * 73) as u128 * 0x1_5566_ee88_ac75))
                    .collect::<Vec<_>>()
            });
            let forest = Forest::new(
                shape,
                Images::Stored(&images),
                &witness,
                shape.columns(),
                WitnessProducts::Stream,
            );
            let quarter = shape.rows() / 4;
            let tail: Vec<_> = (0..shape.log_bits() + FOLD_LOG - 2)
                .map(|i| F::from_bits((1 + i) as u128 * 0x8514_fc42))
                .collect();
            let eq = equality_table(&tail);
            let width = shape.columns();
            for end in [0, 1] {
                let mut dense = [F::ZERO; 2];
                for row in 0..quarter {
                    for fold in 0..FOLD_LANES {
                        for col in 0..width {
                            let [a, b, c, d] = core::array::from_fn(|offset| {
                                let row = row + offset * quarter;
                                if witness.bit(col * shape.rows() + row) {
                                    images.get(fold).map_or(F::ONE, |image| image[row])
                                } else {
                                    F::ONE
                                }
                            });
                            let index = (row * FOLD_LANES + fold) * width + col;
                            let product = if end == 0 { a * c } else { b * d };
                            dense[0] += product * eq[index];
                            dense[1] += (a + b) * (c + d) * eq[index];
                        }
                    }
                }
                assert_eq!(
                    forest.leaf_round(&tail, end),
                    dense,
                    "columns_log={columns_log}"
                );
            }

            let tail = &tail[..tail.len() - 1];
            let first = F::from_bits(0x8713_fa28);
            let next = F::from_bits(0xa319_a040);
            let leaf_tables = forest.bind_leaf_tables(first);
            let check = |tables: &[F], rounds: [[F; 2]; 2]| {
                let active = width * ARITHMETIC_FOLDS;
                let dense_width = width * FOLD_LANES;
                let mut padded = vec![F::ONE; tables.len() / active * dense_width];
                for (row, input) in padded
                    .chunks_exact_mut(dense_width)
                    .zip(tables.chunks_exact(active))
                {
                    row[..active].copy_from_slice(input);
                }
                let dense_stride = padded.len() / 4;
                let weights = equality_table(tail);
                for end in [0, 1] {
                    let mut expected = [F::ZERO; 2];
                    for (i, &weight) in weights.iter().enumerate() {
                        let [a, b, c, d] = core::array::from_fn(|j| padded[j * dense_stride + i]);
                        let product = if end == 0 { a * c } else { b * d };
                        expected[0] += weight * product;
                        expected[1] += weight * (a + b) * (c + d);
                    }
                    assert_eq!(rounds[end], expected, "columns_log={columns_log}");
                }
                let stride = tables.len() / 4;
                (0..stride)
                    .map(|i| interpolate(tables[i], tables[i + stride], next))
                    .chain(
                        (2 * stride..3 * stride)
                            .map(|i| interpolate(tables[i], tables[i + stride], next)),
                    )
                    .collect::<Vec<_>>()
            };
            assert_eq!(
                forest.materialize_packed_rows(PackedLayer::bound_leaves(first, next)),
                check(
                    &leaf_tables,
                    [0, 1].map(|end| forest.leaf_second_round(tail, end, first))
                ),
            );

            let mut bound = PackedLayer::bound_leaves(first, next);
            let mut dense_leaves = forest.materialize_packed_rows(bound);
            for at in [first, next] {
                let stride = dense_leaves.len() / 4;
                dense_leaves = (0..stride)
                    .chain(2 * stride..3 * stride)
                    .map(|i| interpolate(dense_leaves[i], dense_leaves[i + stride], at))
                    .collect();
                bound = bound.bind_leaves(at);
                assert_eq!(forest.materialize_packed_rows(bound), dense_leaves);
            }

            // The streamed round sees the same four quarters as the
            // materialized layer, including the implicit fourth fold lane.
            for layer in [
                PackedLayer::QuarterProducts,
                PackedLayer::BoundPairs(first),
                PackedLayer::bound_leaves(first, next),
            ] {
                let packed = forest.materialize_packed_rows(layer);
                let (left, right) = packed.split_at(packed.len() / 2);
                for send_one in [false, true] {
                    let point = &tail[..tail.len() - 1];
                    let weights = RoundWeights::new(
                        point,
                        send_one,
                        Some(ActiveLanes::full(columns_log, ARITHMETIC_FOLDS)),
                    );
                    assert_eq!(
                        forest.packed_round(layer, point, send_one),
                        weights.evaluate(left, right)
                    );
                }
            }

            let half = shape.rows() / 2;
            let pair_tables =
                forest.leaf_layer(half, [0, half], |row| row, |[a, b]| [F::ONE, a, b, a * b]);
            assert_eq!(
                forest.materialize_packed_rows(PackedLayer::BoundPairs(next)),
                check(&pair_tables, [0, 1].map(|end| forest.pair_round(tail, end))),
            );
        }
    }

    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "aes",
        target_endian = "little"
    ))]
    #[test]
    fn neon_gkr_scaled_chunks_match_reference_on_edge_sizes() {
        let mut s = 0x1234_5678_9abc_def0_0fed_cba9_8765_4321u128;
        let mut next = || {
            s = s
                .wrapping_mul(0x2360_ed05_1fc6_5da4_4385_df64_9fcc_f645)
                .wrapping_add(1);
            F::from_bits(s ^ (s >> 64))
        };
        let eval_ref =
            |a0: &[F], a1: &[F], b0: &[F], b1: &[F], highs: &[F], size: usize, send_one: bool| {
                let mut te = F::ZERO;
                let mut tq = F::ZERO;
                for (blk, &h) in highs.iter().enumerate() {
                    let mut e = F::ZERO;
                    let mut q = F::ZERO;
                    for i in 0..size {
                        let idx = blk * size + i;
                        e += if send_one {
                            a1[idx] * b1[idx]
                        } else {
                            a0[idx] * b0[idx]
                        };
                        q += (a0[idx] + a1[idx]) * (b0[idx] + b1[idx]);
                    }
                    te += e * h;
                    tq += q * h;
                }
                [te, tq]
            };
        for size in [0usize, 1, 2, 3, 5, 8] {
            for nhighs in [0usize, 1, 3] {
                let n = size * nhighs;
                let highs: Vec<F> = (0..nhighs).map(|_| next()).collect();
                let lanes: Vec<F> = (0..size).map(|_| next()).collect();
                let a0: Vec<F> = (0..n).map(|_| next()).collect();
                let a1: Vec<F> = (0..n).map(|_| next()).collect();
                let b0: Vec<F> = (0..n).map(|_| next()).collect();
                let b1: Vec<F> = (0..n).map(|_| next()).collect();
                let a2: Vec<F> = (0..n).map(|_| next()).collect();
                let a3: Vec<F> = (0..n).map(|_| next()).collect();
                let b2: Vec<F> = (0..n).map(|_| next()).collect();
                let b3: Vec<F> = (0..n).map(|_| next()).collect();
                let at = next();
                for send_one in [false, true] {
                    // eval_scaled_chunk + eval_scaled_block
                    assert_eq!(
                        neon_gkr::eval_scaled_chunk(&a0, &a1, &b0, &b1, &highs, size, send_one),
                        eval_ref(&a0, &a1, &b0, &b1, &highs, size, send_one)
                    );
                    if nhighs == 1 {
                        assert_eq!(
                            neon_gkr::eval_scaled_block(&a0, &a1, &b0, &b1, send_one),
                            eval_ref(&a0, &a1, &b0, &b1, &[F::ONE], size, send_one)
                        );
                    }
                    // scale_and_eval_scaled_chunk
                    let mut sa0 = a0.clone();
                    let mut sa1 = a1.clone();
                    let got_s = neon_gkr::scale_and_eval_scaled_chunk(
                        &mut sa0, &mut sa1, &b0, &b1, &lanes, &highs, size, send_one,
                    );
                    let mut ea0 = a0.clone();
                    let mut ea1 = a1.clone();
                    for blk in 0..nhighs {
                        for i in 0..size {
                            ea0[blk * size + i] *= lanes[i];
                            ea1[blk * size + i] *= lanes[i];
                        }
                    }
                    assert_eq!(sa0, ea0);
                    assert_eq!(sa1, ea1);
                    assert_eq!(
                        got_s,
                        eval_ref(&ea0, &ea1, &b0, &b1, &highs, size, send_one)
                    );
                    // fold_and_eval_scaled_chunk
                    let mut fa0 = a0.clone();
                    let mut fa1 = a1.clone();
                    let mut fb0 = b0.clone();
                    let mut fb1 = b1.clone();
                    let got_f = neon_gkr::fold_and_eval_scaled_chunk(
                        &mut fa0, &mut fa1, &mut fb0, &mut fb1, &a2, &a3, &b2, &b3, &highs, size,
                        at, send_one,
                    );
                    let fold = |x: &[F], y: &[F]| -> Vec<F> {
                        x.iter()
                            .zip(y)
                            .map(|(&u, &v)| interpolate(u, v, at))
                            .collect()
                    };
                    let (ra0, ra1, rb0, rb1) = (
                        fold(&a0, &a2),
                        fold(&a1, &a3),
                        fold(&b0, &b2),
                        fold(&b1, &b3),
                    );
                    assert_eq!((&fa0, &fa1, &fb0, &fb1), (&ra0, &ra1, &rb0, &rb1));
                    assert_eq!(
                        got_f,
                        eval_ref(&ra0, &ra1, &rb0, &rb1, &highs, size, send_one)
                    );
                }
            }
        }
    }
}
