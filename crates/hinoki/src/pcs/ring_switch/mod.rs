//! Reduce the factored bit inner product to one bit MLE evaluation, then
//! ring-switch it into an inner product over the packed witness words.

mod trace_packing;

use alloc::{vec, vec::Vec};

use super::{
    super::binary_field::{self, ProductSum, dot, equality_table, interpolate},
    BinaryMasks, BitLinearMap, Exchange, F, PACKING_LOG, Packed, Shape, SumClaimGf,
};
#[cfg(feature = "std")]
use crate::proof::reductions::binary_sumcheck::{BinaryWeights, ProjectedColumns};
use crate::{
    multicore::{TheBestReduce, prelude::*},
    transcript::Blake2sTranscript,
};

pub(super) use self::trace_packing::MASK_WORDS;

const LANES: usize = 1 << PACKING_LOG;

pub(super) fn proof_len(rounds: usize, work_bytes: usize) -> usize {
    // Two coefficients per round, then the traces and blinded combination.
    // Trace packing samples two further challenge blocks.
    (2 * rounds + LANES + 1) * size_of::<F>() + (rounds + 2) * work_bytes
}

/// The weights and the compact descriptor that determines them.
#[cfg_attr(test, derive(Clone))]
pub(super) struct PackedWeights {
    point: Vec<F>,
    occupied: usize,
    map: Vec<F>,
    coefficients: Vec<F>,
}

struct PackedPoint {
    coordinates: Vec<F>,
    equality: Vec<F>,
    occupied: usize,
}

impl PackedPoint {
    fn new(coordinates: &[F], occupied: usize, prover: bool) -> Self {
        let equality = if prover {
            equality_table(coordinates)
        } else {
            equality_prefix(coordinates, occupied)
        };
        Self {
            coordinates: coordinates.to_vec(),
            equality,
            occupied,
        }
    }
}

/// Build the equality weights for the first `len` packed words.
fn equality_prefix(point: &[F], len: usize) -> Vec<F> {
    if len == 0 {
        return Vec::new();
    }
    let log = len.next_power_of_two().ilog2() as usize;
    let (varying, fixed_zero) = point.split_at(log);
    let mut weights = vec![F::ZERO; len];
    // All coordinates beyond the prefix's highest index are zero.
    weights[0] = fixed_zero.iter().fold(F::ONE, |w, &x| w * (F::ONE + x));
    for (level, &x) in varying.iter().enumerate() {
        let half = 1 << level;
        let paired = half.min(len - half);
        let (lo, hi) = weights[..half + paired].split_at_mut(half);
        let (lo, unpaired) = lo.split_at_mut(paired);
        binary_field::mul_and_xor_scalar(lo, hi, x);
        binary_field::mul_scalar_in_place(unpaired, F::ONE + x);
    }
    weights
}

impl PackedWeights {
    fn new(point: PackedPoint, map: Vec<F>, masks: Vec<F>) -> Self {
        let table = BitLinearMap::new(&map);
        let equality = &point.equality[..point.occupied];
        let mut coefficients = if binary_field::opt_f_enabled() {
            table.apply_slice(equality)
        } else {
            equality
                .into_par_iter()
                .map(|word| table.at(0, &word.to_bytes()))
                .collect()
        };
        coefficients.extend(masks);
        Self {
            point: point.coordinates,
            occupied: point.occupied,
            map,
            coefficients,
        }
    }

    /// Construct a structured BEEP test claim of the requested length.
    #[cfg(test)]
    pub(super) fn for_test(words: usize, mut sample: impl FnMut() -> F) -> Self {
        let occupied = words.saturating_sub(MASK_WORDS);
        let point: Vec<_> = (0..occupied.next_power_of_two().ilog2())
            .map(|_| sample())
            .collect();
        let map = (0..LANES).map(|_| sample()).collect();
        let masks = (occupied..words).map(|_| sample()).collect();
        Self::new(PackedPoint::new(&point, occupied, false), map, masks)
    }

    pub(super) fn absorb(&self, transcript: &mut Blake2sTranscript) {
        transcript.absorb_slice(&(self.occupied as u64).to_le_bytes());
        let masks = &self.coefficients[self.occupied..];
        for fields in [self.point.as_slice(), &self.map, masks] {
            transcript.absorb_slice(&(fields.len() as u64).to_le_bytes());
            transcript.absorb_field_vector(fields);
        }
    }

    #[cfg(feature = "verifier-fingerprint")]
    pub(super) fn coefficients(&self) -> &[F] {
        &self.coefficients
    }

    /// The weights that a descriptor gives: what [`Self::absorb`] writes of them, read back.
    /// `None` for a descriptor that no claim has.
    #[cfg(feature = "verifier-fingerprint")]
    pub(super) fn from_descriptor(
        occupied: usize,
        point: &[F],
        map: Vec<F>,
        masks: Vec<F>,
    ) -> Option<Self> {
        (map.len() == LANES
            && point.len() <= super::MAX_WITNESS_LOG
            && occupied <= 1 << point.len())
        .then(|| Self::new(PackedPoint::new(point, occupied, false), map, masks))
    }

    pub(super) fn into_dense(self) -> Vec<F> {
        self.coefficients
    }
}

pub(super) fn reduce_masked(
    exchange: &mut Exchange<'_>,
    shape: Shape,
    mut claim: SumClaimGf<'_>,
    layout: BinaryMasks,
    prover: Option<(&Packed, &[F])>,
) -> Option<(PackedWeights, F)> {
    let mask_weights = core::mem::take(&mut claim.mask_weights);
    let affine_words = layout.affine_words();
    if mask_weights.len() != affine_words {
        return None;
    }
    let terminal = bit_sumcheck(
        exchange,
        shape,
        claim,
        prover.map(|(witness, _)| witness),
        prover.map(|(_, masks)| &masks[affine_words..affine_words + 2 * layout.rounds]),
    )?;
    reduce_terminal(exchange, terminal, mask_weights, layout, prover)
}

/// The rest of [`reduce_masked`] once the bit sumcheck ends: pack the
/// terminal claim into the trace-packing reduction.
#[inline(never)]
fn reduce_terminal(
    exchange: &mut Exchange<'_>,
    terminal: Terminal,
    mut mask_weights: Vec<F>,
    layout: BinaryMasks,
    prover: Option<(&Packed, &[F])>,
) -> Option<(PackedWeights, F)> {
    #[cfg(feature = "hinoki-trace")]
    {
        crate::trace::fields("run/ring-terminal", &[terminal.weight]);
        crate::trace::fields("run/ring-masks", &mask_weights);
    }
    let (lane_point, packed_point) = terminal.point.split_at(PACKING_LOG);
    let point = PackedPoint::new(packed_point, layout.witness_words, prover.is_some());
    let lane_weights: [F; LANES] = equality_table(lane_point)
        .try_into()
        .unwrap_or_else(|_| unreachable!("one weight per bit of a packed word"));
    let lane_weights = lane_weights.map(|w| w * terminal.weight);
    let slices = prover.map(|(witness, _)| tensor_slices(&point.equality, witness));
    // Include the inherited mask claim as its value times the product of
    // all address coordinates. Its Boolean cube sum is that value, and it
    // affects only the linear coefficient in each round.
    let tail = terminal.point.iter().fold(F::ONE, |acc, &x| acc * x);
    for weight in &mut mask_weights {
        *weight *= tail;
    }
    mask_weights.extend(sumcheck_mask_weights(&terminal.point));
    trace_packing::reduce(
        exchange,
        trace_packing::Claim {
            target: terminal.target,
            point,
            lane_weights: &lane_weights,
            sumcheck_weights: &mask_weights,
        },
        slices.as_ref().zip(prover.map(|(_, pads)| pads)),
    )
}

// An unweighted sum of univariates has zero marginal in early rounds
// in characteristic two. The tail factor keeps each round's mask alive.
// Mask i is (a_i + b_i (X_i^2 + X_i)) * product_{j > i} X_j.
// Its Boolean cube sum is zero for every choice of coefficients.
fn sumcheck_mask_weights(point: &[F]) -> Vec<F> {
    let mut weights = vec![F::ZERO; 2 * point.len()];
    let mut tail = F::ONE;
    for (&x, pair) in point.iter().zip(weights.as_chunks_mut().0).rev() {
        *pair = [tail, tail * (x * x + x)];
        tail *= x;
    }
    weights
}

struct Terminal {
    point: Vec<F>,
    target: F,
    weight: F,
}

fn bit_sumcheck(
    exchange: &mut Exchange<'_>,
    shape: Shape,
    claim: SumClaimGf<'_>,
    witness: Option<&Packed>,
    masks: Option<&[F]>,
) -> Option<Terminal> {
    let Some(witness) = witness else {
        return verify_bit_sumcheck(exchange, shape, claim);
    };
    if crate::lowmem::active() {
        return bit_sumcheck_lowmem(exchange, shape, claim, witness, masks);
    }
    bit_sumcheck_dense(exchange, shape, claim, witness, masks)
}

/// Prove the row rounds, materializing prepared binary columns a round
/// after the packed rounds.
// Not inlined, so a device's small stack does not hold this frame during deeper calls.
#[inline(never)]
fn bit_sumcheck_dense(
    exchange: &mut Exchange<'_>,
    shape: Shape,
    claim: SumClaimGf<'_>,
    witness: &Packed,
    masks: Option<&[F]>,
) -> Option<Terminal> {
    let SumClaimGf {
        terms,
        binary,
        mut target,
        ..
    } = claim;
    #[cfg(not(feature = "std"))]
    let _ = binary;
    #[cfg(feature = "std")]
    let projected = match &binary {
        Some(binary) => Some(binary.columns(shape)?),
        None => None,
    };
    #[cfg(feature = "hinoki-trace")]
    if crate::trace::enabled() {
        trace_ring_weights(shape, &terms, projected.as_ref());
    }
    #[cfg(feature = "std")]
    let mut prepared = projected
        .as_ref()
        .zip(binary.as_ref())
        .map(|(columns, binary)| (columns, projected_patterns(binary, columns, shape, witness)));
    #[allow(unused_mut)]
    let (mut rows, mut columns): (Vec<_>, Vec<_>) = terms.into_iter().unzip();
    let mut combined: Vec<_> = columns
        .iter()
        .map(|weights| RowWitness::new(shape, weights, witness))
        .collect();
    let mut point = Vec::with_capacity(shape.log_bits());
    let mut packed = None;
    // The coefficients of the row tables for the next round, when the
    // previous round bound the tables and summed them in one pass.
    let mut prefetched_coeffs: Option<[F; 2]> = None;
    #[cfg(feature = "multicore")]
    let use_table_par = |tables_len: usize, row_len: usize| {
        let threads = crate::multicore::current_num_threads();
        tables_len > 1 && row_len >= (1 << 12) && threads > 1 && threads <= 12
    };
    while point.len() < shape.log_rows() {
        // The prepared binary columns get their row tables a round after the
        // packed rounds end, bound by every challenge so far. A pass that
        // bound the other tables has their sums for this round already.
        #[cfg(feature = "std")]
        if point.len() == PROJECTED_ROW_ROUNDS
            && let Some((projection, _)) = prepared.take()
        {
            let low = equality_table(&point);
            // The tables' sums for this round, if the other tables have theirs.
            let summed = prefetched_coeffs.is_some();
            let folded = projection.with(&low, |range, scale, write| {
                let scaled: Vec<_> = low.iter().map(|&weight| weight * scale).collect();
                let lookup = BitLinearMap::new(&scaled);
                range
                    .into_par_iter()
                    .map(|column| {
                        let mut row_weights = vec![F::ZERO; shape.rows() / low.len()];
                        write(column, &mut row_weights);
                        let mut columns = vec![F::ZERO; shape.columns()];
                        columns[column] = scale;
                        let mut values = Vec::with_capacity(row_weights.len());
                        for word in column_words(shape, witness, column) {
                            let bytes = word.to_le_bytes();
                            let (blocks, _) = bytes.as_chunks::<2>();
                            values.extend(blocks.iter().map(|block| lookup.at(0, block)));
                        }
                        let sums =
                            summed.then(|| binary_field::sumcheck_dot_round(&values, &row_weights));
                        (row_weights, columns, values, sums)
                    })
                    .collect::<Vec<_>>()
            });
            for (row_weights, column_weights, values, sums) in folded {
                if let Some((coefficients, sums)) = prefetched_coeffs.as_mut().zip(sums) {
                    *coefficients = sum_pair(*coefficients, sums);
                }
                let values = RowWitness::Dense(values);
                rows.push(row_weights);
                columns.push(column_weights);
                combined.push(values);
            }
        }
        // Prepared binary columns have no row table before then, so count
        // the rows from the shape.
        let row_len = shape.rows() >> point.len();
        let coefficients = prefetched_coeffs.take().unwrap_or_else(|| {
            let tables = &combined;
            #[cfg(feature = "multicore")]
            if use_table_par(tables.len(), row_len) {
                // Each table stays on one worker, so the blocks of a table
                // are not shared out again.
                return tables
                    .par_iter()
                    .zip(&rows)
                    .map(|(table, weights)| match &packed {
                        Some(lookup) => table.packed_round(weights, point.len(), lookup),
                        None => table.round_on_worker(weights),
                    })
                    .the_best_reduce(|| [F::ZERO; 2], sum_pair);
            }
            tables
                .iter()
                .zip(&rows)
                .map(|(table, weights)| match &packed {
                    Some(lookup) => table.packed_round(weights, point.len(), lookup),
                    None => table.round(weights),
                })
                .fold([F::ZERO; 2], sum_pair)
        });
        #[cfg(feature = "std")]
        let coefficients = if let Some((_, patterns)) = &prepared {
            let projected = if point.len() < PACKED_ROW_ROUNDS {
                pattern_round(&patterns.sums, &point)
            } else {
                paired_round(patterns, &point)
            };
            sum_pair(coefficients, projected.map(|c| c * patterns.scale))
        } else {
            coefficients
        };
        let challenge = message_round(
            exchange,
            Some(coefficients),
            masks,
            point.len(),
            &mut target,
        )?;
        point.push(challenge);
        // Bind the row tables and sum the next round in one pass. The round
        // that ends the packed rounds takes the path below, which unpacks
        // the tables and materializes the prepared binary columns.
        // Without the field kernels the fused pass is worth its single worker
        // per table when the tables are shared out, and when there is one
        // worker, which loses nothing by it.
        #[cfg(feature = "multicore")]
        let fuse_dense =
            use_table_par(combined.len(), row_len) || crate::multicore::current_num_threads() == 1;
        #[cfg(not(feature = "multicore"))]
        let fuse_dense = true;
        let kernels = crate::binary_field::opt_f_enabled();
        if (kernels || fuse_dense) && row_len > 2 {
            let tables = &mut combined;
            let next_round = point.len();
            if kernels && next_round < PACKED_ROW_ROUNDS {
                let lookup = BitLinearMap::new(&equality_table(&point)).into_first_table();
                let next_half = row_len / 2;
                let width = 1 << next_round;
                let step = |(table, weights): (&mut RowWitness, &mut Vec<F>)| match table {
                    RowWitness::Packed { words, coefficient } => {
                        let [e, q] = binary_field::ring_switch_bind_and_packed_round(
                            words, weights, challenge, &lookup, width,
                        );
                        weights.truncate(next_half);
                        [e * *coefficient, q * *coefficient]
                    }
                    RowWitness::Dense(values) => {
                        let c = binary_field::fold_sumcheck_dot_round(values, weights, challenge);
                        values.truncate(next_half);
                        weights.truncate(next_half);
                        c
                    }
                };
                #[cfg(feature = "multicore")]
                let next_c = if use_table_par(tables.len(), row_len) {
                    tables
                        .par_iter_mut()
                        .zip(&mut rows)
                        .map(step)
                        .the_best_reduce(|| [F::ZERO; 2], sum_pair)
                } else {
                    tables
                        .iter_mut()
                        .zip(&mut rows)
                        .map(step)
                        .fold([F::ZERO; 2], sum_pair)
                };
                #[cfg(not(feature = "multicore"))]
                let next_c = tables
                    .iter_mut()
                    .zip(&mut rows)
                    .map(step)
                    .fold([F::ZERO; 2], sum_pair);
                packed = Some(lookup);
                prefetched_coeffs = Some(next_c);
                continue;
            } else if next_round > PACKED_ROW_ROUNDS {
                let next_half = row_len / 2;
                let step = |(table, weights): (&mut RowWitness, &mut Vec<F>)| match table {
                    RowWitness::Dense(values) => {
                        let c = binary_field::fold_sumcheck_dot_round(values, weights, challenge);
                        values.truncate(next_half);
                        weights.truncate(next_half);
                        c
                    }
                    RowWitness::Packed { .. } => unreachable!("unpacked at PACKED_ROW_ROUNDS"),
                };
                #[cfg(feature = "multicore")]
                let next_c = if use_table_par(tables.len(), row_len) {
                    tables
                        .par_iter_mut()
                        .zip(&mut rows)
                        .map(step)
                        .the_best_reduce(|| [F::ZERO; 2], sum_pair)
                } else {
                    tables
                        .iter_mut()
                        .zip(&mut rows)
                        .map(step)
                        .fold([F::ZERO; 2], sum_pair)
                };
                #[cfg(not(feature = "multicore"))]
                let next_c = tables
                    .iter_mut()
                    .zip(&mut rows)
                    .map(step)
                    .fold([F::ZERO; 2], sum_pair);
                prefetched_coeffs = Some(next_c);
                continue;
            }
        }
        for weights in &mut rows {
            bind(weights, challenge);
        }
        packed = (point.len() <= PACKED_ROW_ROUNDS)
            .then(|| BitLinearMap::new(&equality_table(&point)).into_first_table());
        for table in &mut combined {
            table.advance(
                challenge,
                packed.as_ref().filter(|_| point.len() == PACKED_ROW_ROUNDS),
            );
        }
        if point.len() == PACKED_ROW_ROUNDS {
            packed = None;
        }
    }

    let mut weights = vec![F::ZERO; shape.columns()];
    for (bound, columns) in rows.iter().zip(&columns) {
        for (weight, &column) in weights.iter_mut().zip(columns) {
            *weight += column * bound[0];
        }
    }
    let mut columns = folded_rows(shape, &point, witness);
    while weights.len() > 1 {
        let coefficients = round(&columns, &weights);
        let challenge = message_round(
            exchange,
            Some(coefficients),
            masks,
            point.len(),
            &mut target,
        )?;
        point.push(challenge);
        bind(&mut weights, challenge);
        bind(&mut columns, challenge);
    }
    Some(Terminal {
        point,
        target,
        weight: weights[0],
    })
}

#[cfg(feature = "std")]
const PACKED_ROW_BLOCK: usize = 1 << PACKED_ROW_ROUNDS;
#[cfg(feature = "std")]
const BYTE_PATTERNS: usize = 1 << u8::BITS;
#[cfg(feature = "std")]
const _: () = assert!(PACKED_ROW_BLOCK == u8::BITS as usize);

/// Record the combined Boolean weight function in column-major order.
#[cfg(feature = "hinoki-trace")]
fn trace_ring_weights(
    shape: Shape,
    terms: &[super::Weights],
    projection: Option<&ProjectedColumns<'_>>,
) {
    let mut weights = vec![F::ZERO; shape.rows()];
    let Some(projection) = projection else {
        for column in 0..shape.columns() {
            weights.fill(F::ZERO);
            trace_ring_column(terms, column, &mut weights);
        }
        return;
    };
    // The singleton projection writer leaves shared slots factored. Select
    // even and odd rows separately to expand every contribution in order.
    projection.with(&[F::ONE, F::ZERO], |range, scale, write_even| {
        projection.with(&[F::ZERO, F::ONE], |_, _, write_odd| {
            let mut even = vec![F::ZERO; shape.rows() / 2];
            let mut odd = vec![F::ZERO; shape.rows() / 2];
            for column in 0..shape.columns() {
                weights.fill(F::ZERO);
                if range.contains(&column) {
                    write_even(column, &mut even);
                    write_odd(column, &mut odd);
                    for (pair, (&a, &b)) in weights
                        .as_chunks_mut::<2>()
                        .0
                        .iter_mut()
                        .zip(even.iter().zip(&odd))
                    {
                        pair[0] = a * scale;
                        pair[1] = b * scale;
                    }
                }
                trace_ring_column(terms, column, &mut weights);
            }
        });
    });
}

#[cfg(feature = "hinoki-trace")]
fn trace_ring_column(terms: &[super::Weights], column: usize, weights: &mut [F]) {
    for (rows, columns) in terms {
        let coefficient = columns[column];
        if coefficient != F::ZERO {
            for (&row, weight) in rows.iter().zip(weights.iter_mut()) {
                *weight += row * coefficient;
            }
        }
    }
    crate::trace::fields("run/ring-weights", weights);
}

#[cfg(feature = "std")]
fn column_words(shape: Shape, witness: &Packed, column: usize) -> &[u64] {
    let words = shape.rows() / 64;
    &witness.words[column * words..(column + 1) * words]
}

/// The rounds in which the prepared binary columns have no row tables.
#[cfg(feature = "std")]
const PROJECTED_ROW_ROUNDS: usize = PACKED_ROW_ROUNDS + 1;
#[cfg(feature = "std")]
const _: () = assert!(1 << PROJECTED_ROW_ROUNDS == u16::BITS as usize);

/// What the prepared binary columns add to the rounds that come before their
/// row tables.
#[cfg(feature = "std")]
struct ProjectedPatterns<'a> {
    scale: F,
    /// For each witness bit of a block of eight rows, the weights of the
    /// blocks that have the bit, summed by row of the block.
    sums: Vec<[F; PACKED_ROW_BLOCK]>,
    /// The same sums by the eight witness bits of a block at once, apart for
    /// the even blocks and the odd blocks, and then the weights of every
    /// block by the witness bits of the block it is paired with: the odd
    /// block after an even one, the even block before an odd one.
    paired: [Vec<[F; PACKED_ROW_BLOCK]>; 3],
    /// The shared slots' part of `paired`, before their lane scales.
    shared: Option<crate::circuit::binary_circuit::projection::BytePatterns<'a>>,
}

/// Add the weights of the rows from `row` on to the sums of their places in
/// their blocks of rows. `bits` gives the witness bits of the block that has
/// a row.
#[cfg(feature = "std")]
fn add_run_patterns(
    paired: &mut [Vec<[F; PACKED_ROW_BLOCK]>; 3],
    bits: impl Fn(usize) -> usize,
    row: usize,
    run: &[F],
) {
    let mut add = |row: usize, lane: usize, weights: &[F]| {
        let [even, odd, other] = &mut *paired;
        let own = if (row / PACKED_ROW_BLOCK).is_multiple_of(2) {
            even
        } else {
            odd
        };
        for (sum, &weight) in own[bits(row)][lane..].iter_mut().zip(weights) {
            *sum += weight;
        }
        for (sum, &weight) in other[bits(row ^ PACKED_ROW_BLOCK)][lane..]
            .iter_mut()
            .zip(weights)
        {
            *sum += weight;
        }
    };
    // The rows before the first whole block, the whole blocks, and the rows
    // after the last.
    let head = run.len().min(row.wrapping_neg() % PACKED_ROW_BLOCK);
    let (head, rest) = run.split_at(head);
    let (blocks, tail) = rest.as_chunks::<PACKED_ROW_BLOCK>();
    if !head.is_empty() {
        add(row, row % PACKED_ROW_BLOCK, head);
    }
    let first = row + head.len();
    for (i, weights) in blocks.iter().enumerate() {
        add(first + i * PACKED_ROW_BLOCK, 0, weights);
    }
    if !tail.is_empty() {
        add(first + blocks.len() * PACKED_ROW_BLOCK, 0, tail);
    }
}

#[cfg(feature = "std")]
fn projected_patterns<'a>(
    binary: &'a BinaryWeights<'_>,
    columns: &ProjectedColumns<'_>,
    shape: Shape,
    witness: &Packed,
) -> ProjectedPatterns<'a> {
    const COLUMNS_PER_TASK: usize = 4;
    let (range, scale) = columns.range();
    let empty = || core::array::from_fn(|_| vec![[F::ZERO; PACKED_ROW_BLOCK]; BYTE_PATTERNS]);
    let add = |mut a: [Vec<[F; PACKED_ROW_BLOCK]>; 3], b: [Vec<[F; PACKED_ROW_BLOCK]>; 3]| {
        for (a, b) in a.iter_mut().zip(b) {
            for (out, pattern) in a.iter_mut().zip(b) {
                for (sum, weight) in out.iter_mut().zip(pattern) {
                    *sum += weight;
                }
            }
        }
        a
    };
    // The sums read the weights where the projection keeps them. A column
    // of them is not written out first.
    let paired = (0..range.len().div_ceil(COLUMNS_PER_TASK))
        .into_par_iter()
        .map(|block| {
            let first = range.start + block * COLUMNS_PER_TASK;
            let mut paired = empty();
            for column in first..(first + COLUMNS_PER_TASK).min(range.end) {
                let words = column_words(shape, witness, column);
                let bits = |row: usize| {
                    let shift = row % 64 / PACKED_ROW_BLOCK * PACKED_ROW_BLOCK;
                    usize::from((words[row / 64] >> shift) as u8)
                };
                columns.for_each_run(column, |row, run| {
                    add_run_patterns(&mut paired, bits, row, run);
                });
            }
            paired
        })
        .the_best_reduce(empty, add);
    let shared = binary.shared_patterns(&|byte| {
        let bytes_per_word = size_of::<u64>();
        let word = witness.words[byte / bytes_per_word];
        (word >> (u8::BITS as usize * (byte % bytes_per_word))) as u8
    });
    let mut sums = vec![[F::ZERO; PACKED_ROW_BLOCK]; PACKED_ROW_BLOCK];
    let [even, odd, _] = &paired;
    for (bits, (even, odd)) in even.iter().zip(odd).enumerate() {
        for bit in set_bits(bits as u128) {
            for ((sum, &even), &odd) in sums[bit].iter_mut().zip(even).zip(odd) {
                *sum += even + odd;
            }
        }
    }
    if let Some(shared) = &shared {
        shared.add_bit_sums(&mut sums);
    }
    ProjectedPatterns {
        scale,
        sums,
        paired,
        shared,
    }
}

#[cfg(feature = "std")]
fn pattern_round(sums: &[[F; PACKED_ROW_BLOCK]], point: &[F]) -> [F; 2] {
    let eq = equality_table(point);
    let stride = eq.len();
    let mut endpoint = F::ZERO;
    let mut quadratic = F::ZERO;
    for (bit, weights) in sums.iter().enumerate() {
        for (lane, &weight) in weights.iter().enumerate() {
            if bit / (2 * stride) != lane / (2 * stride) {
                continue;
            }
            let term = eq[bit % stride] * eq[lane % stride] * weight;
            quadratic += term;
            if (bit | lane) & stride == 0 {
                endpoint += term;
            }
        }
    }
    [endpoint, quadratic]
}

/// The round after the packed rounds, which pairs the blocks of eight rows.
/// The challenges in `point` have bound each block to one value, which its
/// eight witness bits choose, and one weight. A block's weight meets its own
/// value and the value of the block it is paired with.
#[cfg(feature = "std")]
fn paired_round(patterns: &ProjectedPatterns<'_>, point: &[F]) -> [F; 2] {
    let eq: [F; PACKED_ROW_BLOCK] = equality_table(point)
        .try_into()
        .unwrap_or_else(|_| unreachable!("a challenge for each packed round"));
    let values = BitLinearMap::new(&eq).into_first_table();
    let mut bound = match &patterns.shared {
        Some(shared) => shared.bound(&eq),
        None => core::array::from_fn(|_| vec![F::ZERO; BYTE_PATTERNS]),
    };
    for (bound, sums) in bound.iter_mut().zip(&patterns.paired) {
        for (bound, sums) in bound.iter_mut().zip(sums) {
            *bound += dot(sums, &eq);
        }
    }
    let [even, odd, other] = &bound;
    let mut endpoint = ProductSum::default();
    let mut quadratic = ProductSum::default();
    for (((&value, &even), &odd), &other) in values.iter().zip(even).zip(odd).zip(other) {
        endpoint.add(value, even);
        quadratic.add(value, even + odd + other);
    }
    [endpoint.sum(), quadratic.sum()]
}

/// Rounds proved from accumulated witness patterns before folding the weights.
const ACCUMULATED_ROUNDS: usize = 4;

/// Prove [`bit_sumcheck`] with a single walk of the projection's schedule.
/// The walk adds the weights to accumulators indexed by the low row bits and
/// the witness pattern of their 16-row block, which give the first four
/// rounds, and keeps them. Those challenges then fold the kept weights into
/// tables of `rows / 16` entries per weighted column. The other terms are
/// proved from row tables of the full height. Every round message equals the
/// dense prover's.
fn bit_sumcheck_lowmem(
    exchange: &mut Exchange<'_>,
    shape: Shape,
    claim: SumClaimGf<'_>,
    witness: &Packed,
    masks: Option<&[F]>,
) -> Option<Terminal> {
    const BLOCK: usize = 1 << ACCUMULATED_ROUNDS;
    let SumClaimGf {
        terms,
        streamed,
        sparse,
        mut target,
        ..
    } = claim;
    let rows_log = shape.log_rows();
    let row_mask = shape.rows() - 1;
    let column_words = shape.rows() / 64;
    let pattern = |address: usize| -> usize {
        let row = address & row_mask;
        let word = witness.words[(address >> rows_log) * column_words + row / 64];
        ((word >> (row & 63 & !(BLOCK - 1))) & 0xffff) as usize
    };

    // M[b][c] = sum over blocks of W(block, b) * w(block, c).
    let mut low = vec![[F::ZERO; 256]; BLOCK];
    let mut high = vec![[F::ZERO; 256]; BLOCK];
    let mut accumulate = |address: usize, weight: F| {
        let b = address & (BLOCK - 1);
        let bits = pattern(address);
        low[b][bits & 0xff] += weight;
        high[b][bits >> 8] += weight;
    };
    for (offset, &weight) in sparse.1.iter().enumerate() {
        accumulate(sparse.0 + offset, weight);
    }
    // The projection's weights by column.
    let mut kept: Vec<Option<Vec<F>>> = vec![None; shape.columns()];
    if let Some(projection) = &streamed {
        // Without a frame of the schedule there is no proof.
        projection
            .for_each(|address, weight| {
                accumulate(address, weight);
                kept[address >> rows_log].get_or_insert_with(|| vec![F::ZERO; shape.rows()])
                    [address & row_mask] += weight;
            })
            .ok()?;
    }
    // On the heap, like `low` and `high`, to keep this frame small on a device.
    let mut m = vec![[F::ZERO; BLOCK]; BLOCK];
    for b in 0..BLOCK {
        for byte in 0..256 {
            for bit in set_bits(byte as u128) {
                m[b][bit] += low[b][byte];
                m[b][8 + bit] += high[b][byte];
            }
        }
    }
    drop((low, high));

    // Row weights, the witness bits they multiply and column weights. Built
    // after the walk, which has freed its own tables by now.
    let mut tables: Vec<_> = terms
        .into_iter()
        .map(|(rows, columns)| {
            let values = combine_columns(shape, &columns, witness);
            (rows, values, columns)
        })
        .collect();
    let tables_round = |tables: &[(Vec<F>, Vec<F>, Vec<F>)]| {
        tables
            .iter()
            .map(|(weights, values, _)| round(values, weights))
            .fold([F::ZERO; 2], sum_pair)
    };
    let bind_tables = |tables: &mut [(Vec<F>, Vec<F>, Vec<F>)], challenge: F| {
        for (weights, values, _) in tables {
            bind(weights, challenge);
            bind(values, challenge);
        }
    };
    let mut point = Vec::with_capacity(shape.log_bits());
    for j in 0..ACCUMULATED_ROUNDS {
        let eq = equality_table(&point);
        let bound = (1 << j) - 1;
        let [mut endpoint, mut quadratic] = tables_round(&tables);
        for (b, row) in m.iter().enumerate() {
            for (c, &value) in row.iter().enumerate() {
                if b >> (j + 1) != c >> (j + 1) || value == F::ZERO {
                    continue;
                }
                let term = eq[b & bound] * eq[c & bound] * value;
                quadratic += term;
                if (b | c) >> j & 1 == 0 {
                    endpoint += term;
                }
            }
        }
        let challenge = message_round(
            exchange,
            Some([endpoint, quadratic]),
            masks,
            point.len(),
            &mut target,
        )?;
        point.push(challenge);
        bind_tables(&mut tables, challenge);
    }

    // Fold the other weights and their witness bits by the first challenges.
    let eq = equality_table(&point);
    let mut folded: Vec<Option<Vec<F>>> = kept
        .into_iter()
        .map(|column| {
            column.map(|weights| {
                let (blocks, _) = weights.as_chunks::<BLOCK>();
                blocks.iter().map(|block| dot(block, &eq)).collect()
            })
        })
        .collect();
    for (offset, &weight) in sparse.1.iter().enumerate() {
        let address = sparse.0 + offset;
        let row = address & row_mask;
        folded[address >> rows_log].get_or_insert_with(|| vec![F::ZERO; shape.rows() / BLOCK])
            [row / BLOCK] += eq[row % BLOCK] * weight;
    }
    let lookup = |offset: usize| -> Vec<F> {
        (0..256)
            .map(|byte: usize| {
                set_bits(byte as u128).fold(F::ZERO, |sum, bit| sum + eq[offset + bit])
            })
            .collect()
    };
    let (low, high) = (lookup(0), lookup(8));
    for (column, weights) in folded.into_iter().enumerate() {
        let Some(weights) = weights else { continue };
        let values = (0..shape.rows() / BLOCK)
            .map(|block| {
                let bits = pattern((column << rows_log) | (block * BLOCK));
                low[bits & 0xff] + high[bits >> 8]
            })
            .collect();
        let mut columns = vec![F::ZERO; shape.columns()];
        columns[column] = F::ONE;
        tables.push((weights, values, columns));
    }
    while point.len() < rows_log {
        let coefficients = tables_round(&tables);
        let challenge = message_round(
            exchange,
            Some(coefficients),
            masks,
            point.len(),
            &mut target,
        )?;
        point.push(challenge);
        bind_tables(&mut tables, challenge);
    }

    let mut weights = vec![F::ZERO; shape.columns()];
    for (bound, _, columns) in &tables {
        for (weight, &column) in weights.iter_mut().zip(columns) {
            *weight += column * bound[0];
        }
    }
    drop(tables);
    let mut columns = folded_rows_factored(shape, &point, witness);
    while weights.len() > 1 {
        let coefficients = round(&columns, &weights);
        let challenge = message_round(
            exchange,
            Some(coefficients),
            masks,
            point.len(),
            &mut target,
        )?;
        point.push(challenge);
        bind(&mut weights, challenge);
        bind(&mut columns, challenge);
    }
    Some(Terminal {
        point,
        target,
        weight: weights[0],
    })
}

/// [`folded_rows`] with the row equality table split into two factors.
fn folded_rows_factored(shape: Shape, point: &[F], witness: &Packed) -> Vec<F> {
    let split = point.len() / 2;
    let low = equality_table(&point[..split]);
    let high = equality_table(&point[split..]);
    let words = shape.rows() / 64;
    witness
        .words
        .chunks_exact(words)
        .map(|column| {
            let mut sums = vec![F::ZERO; high.len()];
            for (i, &bits) in column.iter().enumerate() {
                for bit in set_bits(u128::from(bits)) {
                    let row = i * 64 + bit;
                    sums[row >> split] += low[row & (low.len() - 1)];
                }
            }
            sums.iter()
                .zip(&high)
                .fold(F::ZERO, |sum, (&s, &h)| sum + s * h)
        })
        .collect()
}

#[inline(never)]
fn verify_bit_sumcheck(
    exchange: &mut Exchange<'_>,
    shape: Shape,
    claim: SumClaimGf<'_>,
) -> Option<Terminal> {
    let SumClaimGf {
        terms,
        binary,
        mut target,
        ..
    } = claim;
    let mut point = Vec::with_capacity(shape.log_bits());
    for round in 0..shape.log_bits() {
        point.push(message_round(exchange, None, None, round, &mut target)?);
    }
    let (row_point, column_point) = point.split_at(shape.log_rows());
    let rows = equality_table(row_point);
    let columns = equality_table(column_point);
    let mut weight = terms.into_iter().fold(F::ZERO, |value, (r, c)| {
        let mut col_sum = F::ZERO;
        for (&cw, &cv) in columns.iter().zip(&c) {
            if cv != F::ZERO {
                col_sum += if cv == F::ONE { cw } else { cw * cv };
            }
        }
        if col_sum == F::ZERO {
            return value;
        }
        let Some(start) = r.iter().position(|&v| v != F::ZERO) else {
            return value;
        };
        let end = r.iter().rposition(|&v| v != F::ZERO).unwrap() + 1;
        value + dot(&rows[start..end], &r[start..end]) * col_sum
    });
    if let Some(binary) = binary {
        weight += binary.evaluate(&rows, &columns);
    }
    Some(Terminal {
        point,
        target,
        weight,
    })
}

fn message_round(
    exchange: &mut Exchange<'_>,
    coefficients: Option<[F; 2]>,
    masks: Option<&[F]>,
    round: usize,
    target: &mut F,
) -> Option<F> {
    let mask = |i| masks.map_or(F::ZERO, |pads| pads[2 * round + i]);
    let c0 = exchange.field(|| coefficients.unwrap()[0] + mask(0))?;
    let c2 = exchange.field(|| coefficients.unwrap()[1] + mask(1))?;
    let x = exchange.scalar()?;
    *target = c0 + x * (*target + (x + F::ONE) * c2);
    Some(x)
}

fn round(values: &[F], weights: &[F]) -> [F; 2] {
    #[cfg(feature = "multicore")]
    {
        // A shorter table costs less to sum than to hand to the workers.
        const BLOCK: usize = 1 << 11;
        if crate::multicore::current_num_threads() > 1 && values.len() > BLOCK {
            return values
                .par_chunks(BLOCK)
                .zip(weights.par_chunks(BLOCK))
                .map(|(v, w)| binary_field::sumcheck_dot_round(v, w))
                .the_best_reduce(|| [F::ZERO; 2], sum_pair);
        }
    }
    binary_field::sumcheck_dot_round(values, weights)
}

fn sum_pair([a, b]: [F; 2], [c, d]: [F; 2]) -> [F; 2] {
    [a + c, b + d]
}

fn bind(values: &mut Vec<F>, x: F) {
    if crate::binary_field::opt_f_enabled() {
        binary_field::bind_pairs_in_place(values, x);
        values.truncate(values.len() / 2);
        return;
    }
    for i in 0..values.len() / 2 {
        values[i] = interpolate(values[2 * i], values[2 * i + 1], x);
    }
    values.truncate(values.len() / 2);
}

const PACKED_ROW_ROUNDS: usize = 3;

/// A term with a single nonzero column weight uses one lookup per group
/// of up to eight witness bits before materializing its folded values.
enum RowWitness<'a> {
    Packed { words: &'a [u64], coefficient: F },
    Dense(Vec<F>),
}

impl<'a> RowWitness<'a> {
    fn new(shape: Shape, weights: &[F], witness: &'a Packed) -> Self {
        let mut columns = weights.iter().enumerate().filter(|&(_, &w)| w != F::ZERO);
        if let Some((column, &coefficient)) = columns.next()
            && columns.next().is_none()
        {
            let words = shape.rows() / u64::BITS as usize;
            return Self::Packed {
                words: &witness.words[column * words..(column + 1) * words],
                coefficient,
            };
        }
        Self::Dense(combine_columns(shape, weights, witness))
    }

    /// [`Self::round`] for a caller that shares the tables out itself.
    #[cfg(feature = "multicore")]
    fn round_on_worker(&self, weights: &[F]) -> [F; 2] {
        match self {
            Self::Dense(values) => binary_field::sumcheck_dot_round(values, weights),
            Self::Packed { .. } => self.round(weights),
        }
    }

    fn round(&self, weights: &[F]) -> [F; 2] {
        match self {
            Self::Dense(values) => round(values, weights),
            Self::Packed { words, coefficient } => {
                let select = |weight: F, bits: u64| {
                    F::from_bits(weight.bits() & 0u128.wrapping_sub(u128::from(bits & 1)))
                };
                let mut endpoint = F::ZERO;
                let mut quadratic = F::ZERO;
                let (blocks, _) = weights.as_chunks::<{ u64::BITS as usize }>();
                for (&bits, weights) in words.iter().zip(blocks) {
                    let mut bits = bits;
                    for pair in weights.as_chunks::<2>().0 {
                        endpoint += select(pair[0], bits);
                        quadratic += select(pair[0] + pair[1], bits ^ (bits >> 1));
                        bits >>= 2;
                    }
                }
                [endpoint * *coefficient, quadratic * *coefficient]
            }
        }
    }

    fn packed_round(&self, weights: &[F], rounds: usize, lookup: &[F; 256]) -> [F; 2] {
        let Self::Packed { words, coefficient } = self else {
            return self.round(weights);
        };
        let width = 1 << rounds;
        if crate::binary_field::opt_f_enabled() {
            let [e, q] = binary_field::ring_switch_packed_round(words, weights, lookup, width);
            return [e * *coefficient, q * *coefficient];
        }
        let mut endpoint = ProductSum::default();
        let mut quadratic = ProductSum::default();
        for (&word, weights) in words
            .iter()
            .zip(weights.chunks_exact(u64::BITS as usize / width))
        {
            let mut bits = word;
            for pair in weights.as_chunks::<2>().0 {
                let a0 = lookup[usize::from(bits as u8)];
                let a1 = lookup[usize::from((bits >> width) as u8)];
                endpoint.add(a0, pair[0]);
                quadratic.add(a0 + a1, pair[0] + pair[1]);
                bits >>= 2 * width;
            }
        }
        [
            endpoint.sum() * *coefficient,
            quadratic.sum() * *coefficient,
        ]
    }

    fn advance(&mut self, at: F, unpack: Option<&[F; 256]>) {
        match self {
            Self::Dense(values) => bind(values, at),
            Self::Packed { words, coefficient } => {
                if let Some(lookup) = unpack {
                    let scaled;
                    let lookup = if *coefficient == F::ONE {
                        lookup
                    } else {
                        scaled = lookup.map(|value| value * *coefficient);
                        &scaled
                    };
                    let mut values = Vec::with_capacity(words.len() * u64::BITS as usize / 8);
                    for &word in words.iter() {
                        for byte in word.to_le_bytes() {
                            values.push(lookup[usize::from(byte)]);
                        }
                    }
                    *self = Self::Dense(values);
                }
            }
        }
    }
}

/// The bits of eight bytes with rows and columns exchanged: bit `j` of byte
/// `i` becomes bit `i` of byte `j`.
fn transpose_bytes(mut x: u64) -> u64 {
    let mut swap = |shift: u32, mask: u64| {
        let t = (x ^ (x >> shift)) & mask;
        x ^= t ^ (t << shift);
    };
    swap(7, 0x00aa_00aa_00aa_00aa);
    swap(14, 0x0000_cccc_0000_cccc);
    swap(28, 0x0000_0000_f0f0_f0f0);
    x
}

/// Up to eight weighted columns, and the sum of the weights of each subset.
struct ColumnGroup {
    columns: [Option<usize>; 8],
    sums: [F; 256],
}

impl ColumnGroup {
    fn all(weights: &[F]) -> Vec<Self> {
        let active: Vec<_> = (weights.iter().enumerate())
            .filter(|&(_, &weight)| weight != F::ZERO)
            .collect();
        active
            .chunks(8)
            .map(|group| {
                let mut columns = [None; 8];
                let mut group_weights = [F::ZERO; 8];
                for (i, &(column, &weight)) in group.iter().enumerate() {
                    columns[i] = Some(column);
                    group_weights[i] = weight;
                }
                Self {
                    columns,
                    sums: subset_sums(&group_weights),
                }
            })
            .collect()
    }

    /// Add to each of `rows` the weights of the columns that have its bit,
    /// where `rows` begin at witness word `first` of each column.
    fn add_to(&self, rows: &mut [F], column_words: usize, first: usize, witness: &Packed) {
        for (i, rows) in rows.as_chunks_mut::<64>().0.iter_mut().enumerate() {
            let words = self.columns.map(|column| {
                column.map_or(0, |column| witness.words[column * column_words + first + i])
            });
            if words == [0; 8] {
                continue;
            }
            for (byte, rows) in rows.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                // One byte of each column, then one byte for each row.
                let by_column = words.map(|word| (word >> (8 * byte)) as u8);
                let by_row = transpose_bytes(u64::from_le_bytes(by_column)).to_le_bytes();
                for (row, bits) in rows.iter_mut().zip(by_row) {
                    *row += self.sums[usize::from(bits)];
                }
            }
        }
    }
}

/// For each row, the sum of the weights of the columns whose witness bit is
/// set in that row. Eight columns at a time give one lookup for a row.
fn combine_columns(shape: Shape, weights: &[F], witness: &Packed) -> Vec<F> {
    let mut values = vec![F::ZERO; shape.rows()];
    let words = shape.rows() / 64;
    let groups = ColumnGroup::all(weights);
    #[cfg(feature = "multicore")]
    {
        // A chunk of output rows reads whole witness words and takes 64 KiB.
        // Keep tables with fewer than four chunks on the calling thread.
        const ROWS: usize = 4096;
        if values.len() >= 4 * ROWS && crate::multicore::current_num_threads() > 1 {
            values
                .par_chunks_mut(ROWS)
                .enumerate()
                .for_each(|(chunk, rows)| {
                    for group in &groups {
                        group.add_to(rows, words, chunk * (ROWS / 64), witness);
                    }
                });
            return values;
        }
    }
    for group in &groups {
        group.add_to(&mut values, words, 0, witness);
    }
    values
}

/// The sum of `weights[j]` over the set bits `j` of each byte value.
fn subset_sums(weights: &[F; 8]) -> [F; 256] {
    let mut sums = [F::ZERO; 256];
    for byte in 1..256usize {
        sums[byte] = sums[byte & (byte - 1)] + weights[byte.trailing_zeros() as usize];
    }
    sums
}

/// The inner product of each witness column with the equality table of
/// `point`.
///
/// The table is the outer product of the table of the six lowest coordinates,
/// one witness word, and the table of the rest. A word's sum against the low
/// table is eight lookups, one for each of its bytes, and the high table
/// weighs the words.
fn folded_rows(shape: Shape, point: &[F], witness: &Packed) -> Vec<F> {
    const WORD_LOG: usize = u64::BITS.ilog2() as usize;
    let words = shape.rows() / 64;
    // A shape has a whole word of rows at least.
    let (low, high) = point.split_at(WORD_LOG);
    let low = equality_table(low);
    let high = equality_table(high);
    let (bytes, _) = low.as_chunks::<8>();
    let lookup: Vec<[F; 256]> = bytes.iter().map(subset_sums).collect();
    let lookup: &[[F; 256]; 8] = lookup.as_slice().try_into().unwrap();
    witness
        .words
        .par_chunks_exact(words)
        .map(|column| {
            let mut sum = ProductSum::default();
            for (&bits, &weight) in column.iter().zip(&high) {
                if bits == 0 {
                    continue;
                }
                let mut word = F::ZERO;
                for (table, byte) in lookup.iter().zip(bits.to_le_bytes()) {
                    word += table[usize::from(byte)];
                }
                sum.add(word, weight);
            }
            sum.sum()
        })
        .collect()
}

/// Add to `by_bit[j]` the sum of `sums[byte]` over the bytes that have bit
/// `j`. The sums are consumed.
fn add_sums_by_bit(sums: &mut [F; 256], by_bit: &mut [F; 8]) {
    // Take the bytes with the highest bit, then fold them onto the bytes
    // without it, which leaves a table half as long.
    for bit in (0..8).rev() {
        let (without, with) = sums[..2 << bit].split_at_mut(1 << bit);
        for (without, &with) in without.iter_mut().zip(&*with) {
            by_bit[bit] += with;
            *without += with;
        }
    }
}

/// For each bit of a field element, the sum of the packed witness words whose
/// equality weight has that bit.
///
/// A weight has about 64 bits set. Its 16 bytes each add the word to one of
/// 256 sums instead, and the sums of a byte are split by bit at the end.
fn tensor_slices(eq: &[F], witness: &Packed) -> [F; LANES] {
    const BLOCK: usize = 1 << 13;
    const BYTES: usize = LANES / 8;
    (0..eq.len().div_ceil(BLOCK))
        .into_par_iter()
        .map(|block| {
            let start = block * BLOCK;
            // On the heap: 64 KiB.
            let mut sums = vec![[F::ZERO; 256]; BYTES];
            for (i, &weight) in eq.iter().enumerate().skip(start).take(BLOCK) {
                let bits =
                    u128::from(witness.words[2 * i]) | (u128::from(witness.words[2 * i + 1]) << 64);
                if bits == 0 {
                    continue;
                }
                let word = F::from_bits(bits);
                for (sums, byte) in sums.iter_mut().zip(weight.to_bytes()) {
                    sums[usize::from(byte)] += word;
                }
            }
            let mut slices = [F::ZERO; LANES];
            for (sums, slices) in sums.iter_mut().zip(slices.as_chunks_mut::<8>().0) {
                add_sums_by_bit(sums, slices);
            }
            slices
        })
        .the_best_reduce(
            || [F::ZERO; LANES],
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    *x += y;
                }
                a
            },
        )
}

/// [`tensor_slices`] a weight bit at a time.
#[cfg(test)]
fn tensor_slices_by_bit(eq: &[F], witness: &Packed) -> [F; LANES] {
    let mut slices = [F::ZERO; LANES];
    for (i, &weight) in eq.iter().enumerate() {
        let word = F::from_bits(
            u128::from(witness.words[2 * i]) | (u128::from(witness.words[2 * i + 1]) << 64),
        );
        for bit in set_bits(weight.bits()) {
            slices[bit] += word;
        }
    }
    slices
}

fn set_bits(mut bits: u128) -> impl Iterator<Item = usize> {
    core::iter::from_fn(move || {
        if bits == 0 {
            return None;
        }
        let bit = bits.trailing_zeros() as usize;
        bits &= bits - 1;
        Some(bit)
    })
}

#[cfg(test)]
mod tests {
    use super::super::super::binary_field::dot;
    use super::*;

    #[test]
    fn packed_descriptor_binds_the_truncated_equality_table_and_mask_tail() {
        let point = [F::from_bits(5), F::from_bits(11)];
        let masks = [F::from_bits(19), F::from_bits(37)];
        let map: Vec<_> = (0..LANES)
            .map(|i| F::from_bits(1u128.rotate_left((i as u32 + 17) % 128)))
            .collect();
        let occupied = 3;
        let weights = |point: &[F], occupied, map: Vec<F>, masks: &[F]| {
            PackedWeights::new(
                PackedPoint::new(point, occupied, false),
                map,
                masks.to_vec(),
            )
        };
        let challenge = |weights: &PackedWeights| {
            let mut transcript = Blake2sTranscript::new();
            weights.absorb(&mut transcript);
            transcript.field()
        };

        let packed = weights(&point, occupied, map.clone(), &masks);
        let [x, y] = point;
        let expected: Vec<_> = [
            (F::ONE + x) * (F::ONE + y),
            x * (F::ONE + y),
            (F::ONE + x) * y,
        ]
        .into_iter()
        .map(|word| {
            set_bits(word.bits())
                .map(|i| map[i])
                .fold(F::ZERO, |sum, image| sum + image)
        })
        .chain(masks)
        .collect();
        let initial = challenge(&packed);
        assert_eq!(packed.into_dense(), expected);

        let mut reference = Blake2sTranscript::new();
        reference.absorb_slice(&(occupied as u64).to_le_bytes());
        for fields in [point.as_slice(), &map, &masks] {
            reference.absorb_slice(&(fields.len() as u64).to_le_bytes());
            let bytes: Vec<_> = fields.iter().flat_map(|field| field.to_bytes()).collect();
            reference.absorb_slice(&bytes);
        }
        assert_eq!(initial, reference.field());

        let mut other_map = map.clone();
        other_map[0] += F::ONE;
        for other in [
            weights(&[y, x], occupied, map.clone(), &masks),
            weights(&point, occupied + 1, map.clone(), &masks),
            weights(&point, occupied, other_map, &masks),
            weights(&point, occupied, map, &[masks[1], masks[0]]),
        ] {
            assert_ne!(initial, challenge(&other));
        }
    }

    #[test]
    fn combined_columns_match_individual_bits() {
        let check = || {
            for log_rows in [7, 13, 14, 16] {
                let shape = Shape::new(log_rows, 2).unwrap();
                let mut witness = Packed::new(1 << shape.log_bits());
                for (i, word) in witness.words.iter_mut().enumerate() {
                    *word = (i as u64 + 17).wrapping_mul(0xa2b6_0434_7e5a_a946);
                }
                for active in [0, 1, 3, 4] {
                    let mut weights = vec![F::ZERO; shape.columns()];
                    for (i, w) in weights.iter_mut().rev().take(active).enumerate() {
                        *w = F::from_bits(1 << i);
                    }
                    let values = combine_columns(shape, &weights, &witness);
                    for (row, &value) in values.iter().enumerate() {
                        let mut expected = F::ZERO;
                        for (column, &weight) in weights.iter().enumerate() {
                            let bit = column * shape.rows() + row;
                            if witness.words[bit / 64] >> (bit % 64) & 1 != 0 {
                                expected += weight;
                            }
                        }
                        assert_eq!(value, expected);
                    }
                }
            }
        };
        #[cfg(not(feature = "multicore"))]
        check();
        // The default pool can have one worker, which never splits the rows.
        #[cfg(feature = "multicore")]
        for workers in [1, 4] {
            maybe_rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .unwrap()
                .install(|| {
                    assert_eq!(crate::multicore::current_num_threads(), workers);
                    check();
                });
        }
    }

    #[cfg(feature = "std")]
    fn empty_patterns() -> [Vec<[F; PACKED_ROW_BLOCK]>; 3] {
        core::array::from_fn(|_| vec![[F::ZERO; PACKED_ROW_BLOCK]; BYTE_PATTERNS])
    }

    #[cfg(feature = "std")]
    #[test]
    fn run_patterns_match_the_sum_over_single_rows() {
        let rows = 96;
        let bits = |row: usize| (row / PACKED_ROW_BLOCK * 37 + 5) % BYTE_PATTERNS;
        let weight =
            |row: usize| F::from_bits(0x9e37_79b9_7f4a_7c15u128.rotate_left(row as u32) | 1);
        // Runs that start and end inside a block, on its edges, and within
        // one block.
        for (row, len) in [
            (0, 96),
            (3, 2),
            (3, 5),
            (3, 6),
            (5, 40),
            (8, 16),
            (13, 83),
            (95, 1),
        ] {
            let run: Vec<_> = (row..row + len).map(weight).collect();
            let mut expected = empty_patterns();
            for row in row..row + len {
                let lane = row % PACKED_ROW_BLOCK;
                let block = row / PACKED_ROW_BLOCK;
                expected[block % 2][bits(row)][lane] += weight(row);
                expected[2][bits((block ^ 1) * PACKED_ROW_BLOCK)][lane] += weight(row);
            }
            let mut patterns = empty_patterns();
            add_run_patterns(&mut patterns, bits, row, &run);
            assert!(row + len <= rows);
            assert_eq!(patterns, expected);
        }
    }

    #[cfg(feature = "std")]
    #[test]
    fn paired_round_matches_the_round_of_the_bound_tables() {
        let rows = 1 << 7;
        let bits = |row: usize| (row / PACKED_ROW_BLOCK * 151 + 9) % BYTE_PATTERNS;
        let weights: Vec<_> = (0..rows)
            .map(|row| F::from_bits(0xc2b2_ae3d_27d4_eb4fu128.rotate_left(3 * row as u32) | 1))
            .collect();
        let mut paired = empty_patterns();
        // Two runs, so that a pair of blocks lies across them.
        add_run_patterns(&mut paired, bits, 0, &weights[..24]);
        add_run_patterns(&mut paired, bits, 24, &weights[24..]);
        let point = [
            F::from_bits(3),
            F::from_bits(1 << 77 | 5),
            F::from_bits(1 << 120 | 1 << 9),
        ];
        let eq = equality_table(&point);
        // Each block of rows bound by the packed rounds.
        let (blocks, _) = weights.as_chunks::<PACKED_ROW_BLOCK>();
        let bound_weights: Vec<_> = blocks.iter().map(|block| dot(block, &eq)).collect();
        let bound_values: Vec<_> = (0..blocks.len())
            .map(|block| {
                set_bits(bits(block * PACKED_ROW_BLOCK) as u128)
                    .fold(F::ZERO, |sum, bit| sum + eq[bit])
            })
            .collect();
        let patterns = ProjectedPatterns {
            scale: F::ONE,
            sums: Vec::new(),
            paired,
            shared: None,
        };
        assert_eq!(
            paired_round(&patterns, &point),
            round(&bound_values, &bound_weights)
        );
    }

    #[test]
    fn packed_column_round_matches_dense() {
        let shape = Shape::new(7, 2).unwrap();
        let mut witness = Packed::new(1 << shape.log_bits());
        for (i, word) in witness.words.iter_mut().enumerate() {
            *word = (i as u64 + 17).wrapping_mul(0xa2b6_0434_7e5a_a946);
        }
        let weights: Vec<_> = (0..shape.rows())
            .map(|i| F::from_bits((i as u128 + 1) * 0x8185_c027))
            .collect();
        for col in 0..shape.columns() {
            let mut columns = vec![F::ZERO; shape.columns()];
            columns[col] = F::from_bits((col as u128 + 1) * 0x2a7b);
            let mut dense = combine_columns(shape, &columns, &witness);
            let mut weights = weights.clone();
            let mut packed = RowWitness::new(shape, &columns, &witness);
            assert!(matches!(packed, RowWitness::Packed { .. }));
            assert_eq!(packed.round(&weights), round(&dense, &weights));
            let mut point = Vec::new();
            for i in 0..PACKED_ROW_ROUNDS {
                let challenge = F::from_bits(0x7753_39ea << i);
                point.push(challenge);
                bind(&mut dense, challenge);
                bind(&mut weights, challenge);
                let lookup = BitLinearMap::new(&equality_table(&point)).into_first_table();
                packed.advance(
                    challenge,
                    (point.len() == PACKED_ROW_ROUNDS).then_some(&lookup),
                );
                assert_eq!(
                    packed.packed_round(&weights, point.len(), &lookup),
                    round(&dense, &weights)
                );
            }
            let RowWitness::Dense(values) = packed else {
                unreachable!();
            };
            assert_eq!(values, dense);
        }
    }

    #[test]
    fn mask_rounds_match_the_sum_over_the_boolean_tail() {
        const DIMENSION: usize = 4;
        let pads = [13, 17, 19, 23, 31, 37, 41, 43].map(F::from_bits);
        let point = [5, 3, 11, 47].map(F::from_bits);
        let evaluate = |point: &[F]| dot(&pads, &sumcheck_mask_weights(point));
        let mut target = F::ZERO;
        for (i, &x) in point.iter().enumerate() {
            let round = |at| {
                (0..1 << (DIMENSION - i - 1)).fold(F::ZERO, |sum, tail| {
                    let mut input = point;
                    input[i] = at;
                    for (j, value) in input[i + 1..].iter_mut().enumerate() {
                        *value = F::from_bits(tail >> j & 1);
                    }
                    sum + evaluate(&input)
                })
            };
            assert_eq!(round(F::ZERO) + round(F::ONE), target);
            target = pads[2 * i] + x * (target + (x + F::ONE) * pads[2 * i + 1]);
            assert_eq!(round(x), target);
        }
        assert_eq!(target, evaluate(&point));
    }

    fn test_witness(shape: Shape) -> Packed {
        let mut witness = Packed::new(1 << shape.log_bits());
        for (i, word) in witness.words.iter_mut().enumerate() {
            // Leave some words empty, as the unused columns of a witness are.
            if i % 5 != 3 {
                *word = (i as u64 + 17).wrapping_mul(0xa2b6_0434_7e5a_a946);
            }
        }
        witness
    }

    fn test_point(len: usize) -> Vec<F> {
        (0..len)
            .map(|i| {
                F::from_bits(
                    0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835u128.rotate_left(7 * i as u32) | 1,
                )
            })
            .collect()
    }

    #[test]
    fn folded_rows_match_the_sum_over_single_bits() {
        for log_rows in [7, 9, 13] {
            let shape = Shape::new(log_rows, 3).unwrap();
            let witness = test_witness(shape);
            let point = test_point(log_rows);
            let weights = equality_table(&point);
            let expected: Vec<_> = (0..shape.columns())
                .map(|column| {
                    (0..shape.rows()).fold(F::ZERO, |sum, row| {
                        let bit = column * shape.rows() + row;
                        if witness.words[bit / 64] >> (bit % 64) & 1 != 0 {
                            sum + weights[row]
                        } else {
                            sum
                        }
                    })
                })
                .collect();
            assert_eq!(folded_rows(shape, &point, &witness), expected);
            assert_eq!(folded_rows_factored(shape, &point, &witness), expected);
        }
    }

    #[test]
    fn equality_prefix_matches_the_padded_table() {
        let coordinates = [2, 1, 3, 5, 0, 7].map(F::from_bits);
        for point in (0..=coordinates.len()).map(|len| &coordinates[..len]) {
            let full = equality_table(point);
            for len in 0..=full.len() {
                assert_eq!(equality_prefix(point, len), full[..len]);
            }
        }
    }

    #[test]
    fn tensor_slices_match_the_sum_over_single_bits() {
        // More words than one block of the sum holds.
        for log_words in [0, 5, 14] {
            let shape = Shape::new(PACKING_LOG, log_words).unwrap();
            let witness = test_witness(shape);
            let eq = equality_table(&test_point(log_words));
            assert_eq!(
                tensor_slices(&eq, &witness),
                tensor_slices_by_bit(&eq, &witness)
            );
        }
    }

    #[test]
    fn combined_columns_match_individual_bits_across_groups_of_eight() {
        let shape = Shape::new(8, 5).unwrap();
        let witness = test_witness(shape);
        // Two whole groups and a part of a third, with gaps between columns.
        let mut weights = vec![F::ZERO; shape.columns()];
        for (i, column) in (0..shape.columns())
            .filter(|c| c % 3 != 1)
            .take(19)
            .enumerate()
        {
            weights[column] = test_point(19)[i];
        }
        let values = combine_columns(shape, &weights, &witness);
        for (row, &value) in values.iter().enumerate() {
            let mut expected = F::ZERO;
            for (column, &weight) in weights.iter().enumerate() {
                let bit = column * shape.rows() + row;
                if witness.words[bit / 64] >> (bit % 64) & 1 != 0 {
                    expected += weight;
                }
            }
            assert_eq!(value, expected);
        }
    }

    #[test]
    fn transposed_bytes_exchange_rows_and_columns() {
        let x = 0x8f3a_c5d1_7e24_b609u64;
        let y = transpose_bytes(x);
        for i in 0..8 {
            for j in 0..8 {
                assert_eq!(x >> (8 * i + j) & 1, y >> (8 * j + i) & 1);
            }
        }
        assert_eq!(transpose_bytes(y), x);
    }
}
