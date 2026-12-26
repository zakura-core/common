//! Reduce the factored bit inner product to one bit MLE evaluation, then
//! ring-switch it into an inner product over the packed witness words.

mod trace_packing;

use alloc::{vec, vec::Vec};

use super::{
    super::binary_field::{self, ProductSum, dot, equality_table, interpolate},
    BinaryMasks, BitLinearMap, Exchange, F, PACKING_LOG, Packed, Shape, SumClaimGf,
};
use crate::multicore::{TheBestReduce, prelude::*};
#[cfg(feature = "std")]
use crate::proof::reductions::binary_sumcheck::BinaryWeights;

pub(super) use self::trace_packing::MASK_WORDS;

const LANES: usize = 1 << PACKING_LOG;

pub(super) fn proof_len(rounds: usize, work_bytes: usize) -> usize {
    // Two coefficients per round, then the traces and blinded combination.
    // Trace packing samples two further challenge blocks.
    (2 * rounds + LANES + 1) * size_of::<F>() + (rounds + 2) * work_bytes
}

pub(super) fn reduce_masked(
    exchange: &mut Exchange<'_>,
    shape: Shape,
    mut claim: SumClaimGf<'_>,
    layout: BinaryMasks,
    prover: Option<(&Packed, &[F])>,
) -> Option<(Vec<F>, F)> {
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
    reduce_terminal(exchange, shape, terminal, mask_weights, layout, prover)
}

/// The rest of [`reduce_masked`] once the bit sumcheck ends: pack the
/// terminal claim into the trace-packing reduction.
#[inline(never)]
fn reduce_terminal(
    exchange: &mut Exchange<'_>,
    shape: Shape,
    terminal: Terminal,
    mut mask_weights: Vec<F>,
    layout: BinaryMasks,
    prover: Option<(&Packed, &[F])>,
) -> Option<(Vec<F>, F)> {
    let (packed_eq, lane_weights) = if let Some((lane_eq, mid_eq, columns)) = terminal.verifier_eq {
        let packed_eq = kronecker_eq(&mid_eq, &columns, layout.witness_words);
        let lane_weights = lane_eq.map(|w| w * terminal.weight);
        (packed_eq, lane_weights)
    } else {
        let (lane_point, packed_point) = terminal.point.split_at(PACKING_LOG);
        let packed_eq = if cfg!(feature = "experimental-circuit")
            && prover.is_none_or(|(w, _)| {
                w.words
                    .get(2 * layout.witness_words..)
                    .is_none_or(|tail| tail.iter().all(|&word| word == 0))
            }) {
            let mid_len = shape.log_rows() - PACKING_LOG;
            let (mid_point, col_point) = packed_point.split_at(mid_len);
            let mid_eq = equality_table(mid_point);
            let col_eq = equality_table(col_point);
            kronecker_eq(&mid_eq, &col_eq, layout.witness_words)
        } else {
            equality_table(packed_point)
        };
        let lane_weights: [F; LANES] = equality_table(lane_point)
            .try_into()
            .unwrap_or_else(|_| unreachable!("one weight per bit of a packed word"));
        let lane_weights = lane_weights.map(|w| w * terminal.weight);
        (packed_eq, lane_weights)
    };
    let slices = prover.map(|(witness, _)| tensor_slices(&packed_eq, witness));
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
            word_weights: &packed_eq[..layout.witness_words],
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
    verifier_eq: Option<([F; LANES], Vec<F>, Vec<F>)>,
}

/// Build the truncated Kronecker product `out[c * lo.len() + r] = lo[r] * hi[c]`
/// for indices `0..limit` in a single pass with zero intermediate doubling rounds.
fn kronecker_eq(lo: &[F], hi: &[F], limit: usize) -> Vec<F> {
    if limit == 0 {
        return Vec::new();
    }
    let lo_len = lo.len();
    debug_assert!(lo_len > 0 && limit <= lo_len * hi.len());
    let mut out = vec![F::ZERO; limit];
    let fill_chunk = |base_block: usize, dst: &mut [F]| {
        let mut off = 0usize;
        let mut blk = base_block;
        while off < dst.len() {
            let take = (dst.len() - off).min(lo_len);
            let scalar = hi[blk];
            if binary_field::opt_f_enabled() {
                binary_field::mul_scalar_into(&lo[..take], &mut dst[off..off + take], scalar);
            } else {
                for (o, &l) in dst[off..off + take].iter_mut().zip(&lo[..take]) {
                    *o = l * scalar;
                }
            }
            off += take;
            blk += 1;
        }
    };
    #[cfg(feature = "multicore")]
    if limit >= 32_768 && crate::multicore::current_num_threads() > 1 {
        let total_blocks = limit.div_ceil(lo_len);
        let workers = crate::multicore::current_num_threads().min(12);
        let blocks_per_chunk = total_blocks.div_ceil(workers).max(1);
        let chunk_elems = blocks_per_chunk * lo_len;
        out.par_chunks_mut(chunk_elems)
            .enumerate()
            .for_each(|(chunk_idx, dst)| {
                fill_chunk(chunk_idx * blocks_per_chunk, dst);
            });
        return out;
    }
    fill_chunk(0, &mut out);
    out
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

/// Prove the row rounds, materializing prepared binary columns after
/// the packed rounds.
// Not inlined, so a device's small stack does not hold this frame during deeper calls.
#[inline(never)]
fn bit_sumcheck_dense(
    exchange: &mut Exchange<'_>,
    shape: Shape,
    claim: SumClaimGf<'_>,
    witness: &Packed,
    masks: Option<&[F]>,
) -> Option<Terminal> {
    if claim.binary.is_none() && !claim.terms.is_empty() {
        return bit_sumcheck_rows(exchange, shape, claim, Some(witness), masks);
    }
    let SumClaimGf {
        terms,
        binary,
        mut target,
        ..
    } = claim;
    #[cfg(not(feature = "std"))]
    let _ = binary;
    #[cfg(feature = "std")]
    let mut prepared = if let Some(binary) = binary {
        let (scale, patterns) = projected_patterns(&binary, shape, witness)?;
        Some((binary, scale, patterns))
    } else {
        None
    };
    #[allow(unused_mut)]
    let (mut rows, mut columns): (Vec<_>, Vec<_>) = terms.into_iter().unzip();
    let mut combined: Vec<_> = columns
        .iter()
        .map(|weights| RowWitness::new(shape, weights, witness))
        .collect();
    let mut point = Vec::with_capacity(shape.log_bits());
    let mut packed = None;
    while point.len() < shape.log_rows() {
        let coefficients = combined
            .iter()
            .zip(&rows)
            .map(|(table, weights)| match &packed {
                Some(lookup) => table.packed_round(weights, point.len(), lookup),
                None => table.round(weights),
            })
            .fold([F::ZERO; 2], sum_pair);
        #[cfg(feature = "std")]
        let coefficients = if let Some((_, scale, patterns)) = &prepared {
            let projected = pattern_round(patterns, &point).map(|c| c * *scale);
            sum_pair(coefficients, projected)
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
        #[cfg(feature = "std")]
        if point.len() == PACKED_ROW_ROUNDS
            && let Some((binary, _, _)) = prepared.take()
        {
            let low = equality_table(&point);
            let lookup = BitLinearMap::new(&low).into_first_table();
            let folded = binary.with_columns(shape, &low, |range, scale, write| {
                let lookup = lookup.map(|value| value * scale);
                range
                    .into_par_iter()
                    .map(|column| {
                        let mut row_weights = vec![F::ZERO; shape.rows() / low.len()];
                        write(column, &mut row_weights);
                        let mut columns = vec![F::ZERO; shape.columns()];
                        columns[column] = scale;
                        let values = column_words(shape, witness, column)
                            .iter()
                            .flat_map(|word| word.to_le_bytes())
                            .map(|byte| lookup[usize::from(byte)])
                            .collect();
                        (row_weights, columns, RowWitness::Dense(values))
                    })
                    .collect::<Vec<_>>()
            })?;
            for (row_weights, column_weights, values) in folded {
                rows.push(row_weights);
                columns.push(column_weights);
                combined.push(values);
            }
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
        verifier_eq: None,
    })
}

#[cfg(feature = "std")]
const PACKED_ROW_BLOCK: usize = 1 << PACKED_ROW_ROUNDS;
#[cfg(feature = "std")]
const BYTE_PATTERNS: usize = 1 << u8::BITS;
#[cfg(feature = "std")]
const _: () = assert!(PACKED_ROW_BLOCK == u8::BITS as usize);

#[cfg(feature = "std")]
fn column_words(shape: Shape, witness: &Packed, column: usize) -> &[u64] {
    let words = shape.rows() / 64;
    &witness.words[column * words..(column + 1) * words]
}

#[cfg(feature = "std")]
fn projected_patterns(
    binary: &BinaryWeights<'_>,
    shape: Shape,
    witness: &Packed,
) -> Option<(F, Vec<[F; PACKED_ROW_BLOCK]>)> {
    const COLUMNS_PER_TASK: usize = 4;
    binary.with_columns(shape, &[F::ONE], |range, scale, write| {
        let mut patterns = (0..range.len().div_ceil(COLUMNS_PER_TASK))
            .into_par_iter()
            .map(|block| {
                let first = range.start + block * COLUMNS_PER_TASK;
                let mut patterns = vec![[F::ZERO; PACKED_ROW_BLOCK]; BYTE_PATTERNS];
                let mut weights = vec![F::ZERO; shape.rows()];
                for column in first..(first + COLUMNS_PER_TASK).min(range.end) {
                    write(column, &mut weights);
                    let bytes = column_words(shape, witness, column)
                        .iter()
                        .flat_map(|word| word.to_le_bytes());
                    for (bits, weights) in bytes.zip(weights.as_chunks::<PACKED_ROW_BLOCK>().0) {
                        let sums = &mut patterns[usize::from(bits)];
                        for (sum, &weight) in sums.iter_mut().zip(weights) {
                            *sum += weight;
                        }
                    }
                }
                patterns
            })
            .the_best_reduce(
                || vec![[F::ZERO; PACKED_ROW_BLOCK]; BYTE_PATTERNS],
                |mut a, b| {
                    for (out, pattern) in a.iter_mut().zip(b) {
                        for (sum, weight) in out.iter_mut().zip(pattern) {
                            *sum += weight;
                        }
                    }
                    a
                },
            );
        if let Some(shared) = binary.shared_patterns(&|byte| {
            let bytes_per_word = size_of::<u64>();
            let word = witness.words[byte / bytes_per_word];
            (word >> (u8::BITS as usize * (byte % bytes_per_word))) as u8
        }) {
            for (out, row) in patterns.iter_mut().zip(shared) {
                for (out, weight) in out.iter_mut().zip(row) {
                    *out += weight;
                }
            }
        }
        let mut sums = vec![[F::ZERO; PACKED_ROW_BLOCK]; PACKED_ROW_BLOCK];
        for (bits, weights) in patterns.into_iter().enumerate() {
            for bit in set_bits(bits as u128) {
                for (sum, weight) in sums[bit].iter_mut().zip(weights) {
                    *sum += weight;
                }
            }
        }
        (scale, sums)
    })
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

/// Prove the row rounds of a claim without a prepared projection. Each
/// fused step binds the tables and computes the next round in one pass.
// Not inlined, so a device's small stack does not hold this frame during deeper calls.
#[inline(never)]
fn bit_sumcheck_rows(
    exchange: &mut Exchange<'_>,
    shape: Shape,
    claim: SumClaimGf<'_>,
    witness: Option<&Packed>,
    masks: Option<&[F]>,
) -> Option<Terminal> {
    let SumClaimGf {
        terms, mut target, ..
    } = claim;
    let (mut rows, columns): (Vec<_>, Vec<_>) = terms.into_iter().unzip();
    let mut combined = witness.map(|witness| {
        #[cfg(feature = "multicore")]
        if columns.len() >= 2
            && cfg!(feature = "experimental-circuit")
            && crate::multicore::current_num_threads() > 1
        {
            return columns
                .par_iter()
                .map(|weights| RowWitness::new(shape, weights, witness))
                .collect::<Vec<_>>();
        }
        columns
            .iter()
            .map(|weights| RowWitness::new(shape, weights, witness))
            .collect::<Vec<_>>()
    });
    let mut point = Vec::with_capacity(shape.log_bits());
    let mut packed = None;
    let mut prefetched_coeffs: Option<[F; 2]> = None;
    #[cfg(feature = "multicore")]
    let use_table_par = |tables_len: usize, row_len: usize| {
        let threads = crate::multicore::current_num_threads();
        if cfg!(feature = "experimental-circuit") {
            tables_len > 1 && row_len >= 512 && threads > 1
        } else {
            tables_len > 1 && row_len >= (1 << 12) && threads > 1 && threads <= 12
        }
    };
    while rows[0].len() > 1 {
        let coefficients = prefetched_coeffs.take().or_else(|| {
            combined.as_ref().map(|tables| {
                #[cfg(feature = "multicore")]
                if crate::binary_field::opt_f_enabled()
                    && use_table_par(tables.len(), rows[0].len())
                {
                    return tables
                        .par_iter()
                        .zip(&rows)
                        .map(|(table, weights)| match &packed {
                            Some(lookup) => table.packed_round(weights, point.len(), lookup),
                            None => table.round(weights),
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
            })
        });
        let challenge = message_round(exchange, coefficients, masks, point.len(), &mut target)?;
        point.push(challenge);
        if crate::binary_field::opt_f_enabled()
            && rows[0].len() > 2
            && let Some(tables) = &mut combined
        {
            let next_round = point.len();
            if next_round < PACKED_ROW_ROUNDS {
                let lookup = BitLinearMap::new(&equality_table(&point)).into_first_table();
                let next_half = rows[0].len() / 2;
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
                let next_c = if use_table_par(tables.len(), rows[0].len()) {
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
            } else if next_round == PACKED_ROW_ROUNDS && cfg!(feature = "experimental-circuit") {
                let lookup = BitLinearMap::new(&equality_table(&point)).into_first_table();
                let next_half = rows[0].len() / 2;
                let step = |(table, weights): (&mut RowWitness, &mut Vec<F>)| match table {
                    RowWitness::Packed { words, coefficient } => {
                        binary_field::bind_pairs_in_place(weights, challenge);
                        weights.truncate(next_half);
                        let scaled;
                        let table_lut = if *coefficient == F::ONE {
                            &lookup
                        } else {
                            scaled = lookup.map(|v| v * *coefficient);
                            &scaled
                        };
                        let mut values = Vec::with_capacity(words.len() * (u64::BITS as usize / 8));
                        for &word in words.iter() {
                            for byte in word.to_le_bytes() {
                                values.push(table_lut[usize::from(byte)]);
                            }
                        }
                        let c = binary_field::sumcheck_dot_round(&values, weights);
                        *table = RowWitness::Dense(values);
                        c
                    }
                    RowWitness::Dense(values) => {
                        let c = binary_field::fold_sumcheck_dot_round(values, weights, challenge);
                        values.truncate(next_half);
                        weights.truncate(next_half);
                        c
                    }
                };
                #[cfg(feature = "multicore")]
                let next_c = if use_table_par(tables.len(), rows[0].len()) {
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
                packed = None;
                prefetched_coeffs = Some(next_c);
                continue;
            } else if next_round > PACKED_ROW_ROUNDS {
                let next_half = rows[0].len() / 2;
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
                let next_c = if use_table_par(tables.len(), rows[0].len()) {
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
        if let Some(tables) = &mut combined {
            packed = (point.len() <= PACKED_ROW_ROUNDS)
                .then(|| BitLinearMap::new(&equality_table(&point)).into_first_table());
            for table in tables {
                table.advance(
                    challenge,
                    packed.as_ref().filter(|_| point.len() == PACKED_ROW_ROUNDS),
                );
            }
            if point.len() == PACKED_ROW_ROUNDS {
                packed = None;
            }
        }
    }

    let mut weights = vec![F::ZERO; shape.columns()];
    for (bound, columns) in rows.iter().zip(&columns) {
        for (weight, &column) in weights.iter_mut().zip(columns) {
            *weight += column * bound[0];
        }
    }
    let mut columns = witness.map(|witness| folded_rows(shape, &point, witness));
    while weights.len() > 1 {
        let coefficients = columns.as_ref().map(|table| round(table, &weights));
        let challenge = message_round(exchange, coefficients, masks, point.len(), &mut target)?;
        point.push(challenge);
        bind(&mut weights, challenge);
        if let Some(table) = &mut columns {
            bind(table, challenge);
        }
    }
    Some(Terminal {
        point,
        target,
        weight: weights[0],
        verifier_eq: None,
    })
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
        verifier_eq: None,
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
    let (rows, columns, lane_mid) = if cfg!(feature = "experimental-circuit") {
        let (lane_point, mid_point) = row_point.split_at(PACKING_LOG);
        let lane_eq_vec = equality_table(lane_point);
        let mid_eq = equality_table(mid_point);
        let columns = equality_table(column_point);
        let rows = kronecker_eq(&lane_eq_vec, &mid_eq, shape.rows());
        let lane_eq: [F; LANES] = lane_eq_vec
            .try_into()
            .unwrap_or_else(|_| unreachable!("one weight per bit of a packed word"));
        (rows, columns, Some((lane_eq, mid_eq)))
    } else {
        (
            equality_table(row_point),
            equality_table(column_point),
            None,
        )
    };
    let mut weight = if cfg!(feature = "experimental-circuit") && terms.len() >= 2 {
        let col_dots: Vec<F> = terms.iter().map(|(_, c)| dot(&columns, c)).collect();
        #[cfg(feature = "multicore")]
        let row_dots: Vec<F> = if rows.len() >= 8192 && crate::multicore::current_num_threads() > 1
        {
            let chunk = rows.len().div_ceil(12).max(2048);
            let n_terms = terms.len();
            rows.par_chunks(chunk)
                .enumerate()
                .map(|(chunk_idx, r_chunk)| {
                    let start = chunk_idx * chunk;
                    let end = start + r_chunk.len();
                    terms
                        .iter()
                        .map(|(r, _)| dot(r_chunk, &r[start..end]))
                        .collect::<Vec<_>>()
                })
                .the_best_reduce(
                    || vec![F::ZERO; n_terms],
                    |mut a, b| {
                        for (x, y) in a.iter_mut().zip(b) {
                            *x += y;
                        }
                        a
                    },
                )
        } else {
            terms.iter().map(|(r, _)| dot(&rows, r)).collect()
        };
        #[cfg(not(feature = "multicore"))]
        let row_dots: Vec<F> = terms.iter().map(|(r, _)| dot(&rows, r)).collect();
        row_dots
            .into_iter()
            .zip(col_dots)
            .fold(F::ZERO, |acc, (rd, cd)| acc + rd * cd)
    } else {
        terms.into_iter().fold(F::ZERO, |value, (r, c)| {
            #[cfg(feature = "multicore")]
            let row_dot = if rows.len() >= 8192
                && cfg!(feature = "experimental-circuit")
                && crate::multicore::current_num_threads() > 1
            {
                let chunk = rows.len().div_ceil(12).max(2048);
                rows.par_chunks(chunk)
                    .zip(r.par_chunks(chunk))
                    .map(|(a, b)| dot(a, b))
                    .the_best_reduce(|| F::ZERO, |a, b| a + b)
            } else {
                dot(&rows, &r)
            };
            #[cfg(not(feature = "multicore"))]
            let row_dot = dot(&rows, &r);
            value + row_dot * dot(&columns, &c)
        })
    };
    if let Some(binary) = binary {
        weight += binary.evaluate(&rows, &columns);
    }
    let verifier_eq = lane_mid.map(|(lane_eq, mid_eq)| (lane_eq, mid_eq, columns));
    Some(Terminal {
        point,
        target,
        weight,
        verifier_eq,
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
    if crate::binary_field::opt_f_enabled() {
        #[cfg(feature = "multicore")]
        {
            const BLOCK: usize = 1 << 11;
            if crate::multicore::current_num_threads() > 1 && values.len() > BLOCK {
                return values
                    .par_chunks(BLOCK)
                    .zip(weights.par_chunks(BLOCK))
                    .map(|(v, w)| binary_field::sumcheck_dot_round(v, w))
                    .the_best_reduce(|| [F::ZERO; 2], sum_pair);
            }
        }
        return binary_field::sumcheck_dot_round(values, weights);
    }
    const BLOCK: usize = 1 << 10;
    #[cfg(feature = "multicore")]
    let s2 = cfg!(feature = "experimental-circuit");
    #[cfg(feature = "multicore")]
    if s2 && (values.len() < 4096 || crate::multicore::current_num_threads() == 1) {
        let mut endpoint = ProductSum::default();
        let mut quadratic = ProductSum::default();
        let (pairs, _) = values.as_chunks::<2>();
        for (a, b) in pairs.iter().zip(weights.as_chunks::<2>().0) {
            endpoint.add(a[0], b[0]);
            quadratic.add(a[0] + a[1], b[0] + b[1]);
        }
        return [endpoint.sum(), quadratic.sum()];
    }
    #[cfg(feature = "multicore")]
    let chunk = if s2 {
        (values.len().div_ceil(12).max(BLOCK) + 1) & !1
    } else {
        BLOCK
    };
    #[cfg(feature = "multicore")]
    let blocks = values.par_chunks(chunk).zip(weights.par_chunks(chunk));
    #[cfg(not(feature = "multicore"))]
    let blocks = values.chunks(BLOCK).zip(weights.chunks(BLOCK));
    blocks
        .map(|(values, weights)| {
            let mut endpoint = ProductSum::default();
            let mut quadratic = ProductSum::default();
            let (pairs, _) = values.as_chunks::<2>();
            for (a, b) in pairs.iter().zip(weights.as_chunks::<2>().0) {
                endpoint.add(a[0], b[0]);
                quadratic.add(a[0] + a[1], b[0] + b[1]);
            }
            [endpoint.sum(), quadratic.sum()]
        })
        .the_best_reduce(|| [F::ZERO; 2], sum_pair)
}

fn sum_pair([a, b]: [F; 2], [c, d]: [F; 2]) -> [F; 2] {
    [a + c, b + d]
}

fn bind(values: &mut Vec<F>, x: F) {
    if crate::binary_field::opt_f_enabled() {
        #[cfg(feature = "multicore")]
        if values.len() >= 16384
            && cfg!(feature = "experimental-circuit")
            && crate::multicore::current_num_threads() > 1
        {
            let chunk = (values.len().div_ceil(12).max(4096) + 1) & !1;
            values.par_chunks_mut(chunk).for_each(|part| {
                binary_field::bind_pairs_in_place(part, x);
            });
            let mut dst = chunk / 2;
            let mut src = chunk;
            while src < values.len() {
                let part_len = (values.len() - src).min(chunk);
                let half = part_len / 2;
                values.copy_within(src..src + half, dst);
                dst += half;
                src += part_len;
            }
            values.truncate(dst);
            return;
        }
        binary_field::bind_pairs_in_place(values, x);
        values.truncate(values.len() / 2);
        return;
    }
    #[cfg(feature = "multicore")]
    if values.len() >= 8192
        && cfg!(feature = "experimental-circuit")
        && crate::multicore::current_num_threads() > 1
    {
        let chunk = (values.len().div_ceil(12).max(2048) + 1) & !1;
        let next: Vec<F> = values
            .par_chunks(chunk)
            .flat_map_iter(|part| {
                part.as_chunks::<2>()
                    .0
                    .iter()
                    .map(move |pair| interpolate(pair[0], pair[1], x))
            })
            .collect();
        *values = next;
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

    fn round(&self, weights: &[F]) -> [F; 2] {
        match self {
            Self::Dense(values) => round(values, weights),
            Self::Packed { words, coefficient } => {
                let select = |weight: F, bits: u64| {
                    F::from_bits(weight.bits() & 0u128.wrapping_sub(u128::from(bits & 1)))
                };
                let (blocks, _) = weights.as_chunks::<{ u64::BITS as usize }>();
                #[cfg(feature = "multicore")]
                if words.len() >= 256
                    && cfg!(feature = "experimental-circuit")
                    && crate::multicore::current_num_threads() > 1
                {
                    let chunk = words.len().div_ceil(12).max(64);
                    let [endpoint, quadratic] = words
                        .par_chunks(chunk)
                        .zip(blocks.par_chunks(chunk))
                        .map(|(w_chunk, b_chunk)| {
                            let mut endpoint = F::ZERO;
                            let mut quadratic = F::ZERO;
                            for (&bits, weights) in w_chunk.iter().zip(b_chunk) {
                                let mut bits = bits;
                                for pair in weights.as_chunks::<2>().0 {
                                    endpoint += select(pair[0], bits);
                                    quadratic += select(pair[0] + pair[1], bits ^ (bits >> 1));
                                    bits >>= 2;
                                }
                            }
                            [endpoint, quadratic]
                        })
                        .the_best_reduce(|| [F::ZERO; 2], sum_pair);
                    return [endpoint * *coefficient, quadratic * *coefficient];
                }
                let mut endpoint = F::ZERO;
                let mut quadratic = F::ZERO;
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
        let per_word = u64::BITS as usize / width;
        #[cfg(feature = "multicore")]
        if words.len() >= 256
            && cfg!(feature = "experimental-circuit")
            && crate::multicore::current_num_threads() > 1
        {
            let use_f = crate::binary_field::opt_f_enabled();
            let chunk = words.len().div_ceil(12).max(64);
            let [endpoint, quadratic] = words
                .par_chunks(chunk)
                .zip(weights.par_chunks(chunk * per_word))
                .map(|(w_chunk, wt_chunk)| {
                    if use_f {
                        return binary_field::ring_switch_packed_round(
                            w_chunk, wt_chunk, lookup, width,
                        );
                    }
                    let mut endpoint = ProductSum::default();
                    let mut quadratic = ProductSum::default();
                    for (&word, weights) in w_chunk.iter().zip(wt_chunk.chunks_exact(per_word)) {
                        let mut bits = word;
                        for pair in weights.as_chunks::<2>().0 {
                            let a0 = lookup[usize::from(bits as u8)];
                            let a1 = lookup[usize::from((bits >> width) as u8)];
                            endpoint.add(a0, pair[0]);
                            quadratic.add(a0 + a1, pair[0] + pair[1]);
                            bits >>= 2 * width;
                        }
                    }
                    [endpoint.sum(), quadratic.sum()]
                })
                .the_best_reduce(|| [F::ZERO; 2], sum_pair);
            return [endpoint * *coefficient, quadratic * *coefficient];
        }
        if crate::binary_field::opt_f_enabled() {
            let [e, q] = binary_field::ring_switch_packed_round(words, weights, lookup, width);
            return [e * *coefficient, q * *coefficient];
        }
        let mut endpoint = ProductSum::default();
        let mut quadratic = ProductSum::default();
        for (&word, weights) in words.iter().zip(weights.chunks_exact(per_word)) {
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

fn combine_columns(shape: Shape, weights: &[F], witness: &Packed) -> Vec<F> {
    let words = shape.rows() / 64;
    #[cfg(feature = "multicore")]
    if cfg!(feature = "experimental-circuit")
        && words >= 256
        && crate::multicore::current_num_threads() > 1
    {
        let active: Vec<(usize, F)> = weights
            .iter()
            .enumerate()
            .filter_map(|(col, &w)| (w != F::ZERO).then_some((col, w)))
            .collect();
        let mut values = vec![F::ZERO; shape.rows()];
        if active.is_empty() {
            return values;
        }
        let chunk_words = words.div_ceil(12).max(64);
        values
            .par_chunks_mut(chunk_words * 64)
            .enumerate()
            .for_each(|(c_idx, dst)| {
                let w_start = c_idx * chunk_words;
                let w_len = dst.len() / 64;
                for &(column, weight) in &active {
                    let col_slice = &witness.words[column * words + w_start..][..w_len];
                    for (i, &bits) in col_slice.iter().enumerate() {
                        for bit in set_bits(u128::from(bits)) {
                            dst[i * 64 + bit] += weight;
                        }
                    }
                }
            });
        return values;
    }
    let mut values = vec![F::ZERO; shape.rows()];
    for (column, &weight) in weights
        .iter()
        .enumerate()
        .filter(|&(_, &weight)| weight != F::ZERO)
    {
        for (i, &bits) in witness.words[column * words..][..words].iter().enumerate() {
            for bit in set_bits(u128::from(bits)) {
                values[i * 64 + bit] += weight;
            }
        }
    }
    values
}

fn folded_rows(shape: Shape, point: &[F], witness: &Packed) -> Vec<F> {
    let weights = equality_table(point);
    let words = shape.rows() / 64;
    witness
        .words
        .par_chunks_exact(words)
        .map(|column| {
            column.iter().zip(weights.as_chunks::<64>().0).fold(
                F::ZERO,
                |mut sum, (&bits, weights)| {
                    for bit in set_bits(u128::from(bits)) {
                        sum += weights[bit];
                    }
                    sum
                },
            )
        })
        .collect()
}

fn tensor_slices(eq: &[F], witness: &Packed) -> [F; LANES] {
    const BLOCK: usize = 4096;
    (0..eq.len().div_ceil(BLOCK))
        .into_par_iter()
        .map(|block| {
            let start = block * BLOCK;
            let mut slices = [F::ZERO; LANES];
            for (i, &weight) in eq.iter().enumerate().skip(start).take(BLOCK) {
                let word = F::from_bits(
                    u128::from(witness.words[2 * i]) | (u128::from(witness.words[2 * i + 1]) << 64),
                );
                for bit in set_bits(weight.bits()) {
                    slices[bit] += word;
                }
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

    #[test]
    fn kronecker_eq_and_parallel_bind_match_reference() {
        let point: Vec<F> = (0..17)
            .map(|i| F::from_bits((i as u128 + 3).wrapping_mul(0x9e37_79b9_7f4a_7c15)))
            .collect();
        let full = equality_table(&point);
        let (lo_pt, hi_pt) = point.split_at(9);
        let lo = equality_table(lo_pt);
        let hi = equality_table(hi_pt);
        for limit in [0usize, 1, 511, 512, 513, 31_422, 65_536, 72_083, full.len()] {
            assert_eq!(
                kronecker_eq(&lo, &hi, limit),
                full[..limit],
                "limit={limit}"
            );
        }

        let x = F::from_bits(0xdead_beef_cafe_babe_0123_4567_89ab_cdef);
        let original: Vec<F> = (0..32_768)
            .map(|i| F::from_bits((i as u128 + 1).wrapping_mul(0x1357_9bdf_2468_ace1)))
            .collect();
        let expected: Vec<F> = original
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&[a, b]| interpolate(a, b, x))
            .collect();
        let mut actual = original;
        bind(&mut actual, x);
        assert_eq!(actual, expected);
    }

    #[test]
    fn parallel_combine_columns_and_round3_match_reference() {
        let shape = Shape::new(14, 3).unwrap(); // 16_384 rows, 8 columns
        let total_words = (shape.rows() / 64) * shape.columns();
        let witness = Packed {
            words: (0..total_words)
                .map(|i| (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xa5a5_5a5a_f0f0_0f0f)
                .collect(),
        };
        let col_weights: Vec<F> = (0..shape.columns())
            .map(|c| {
                if c % 2 == 0 {
                    F::from_bits((c as u128 + 5).wrapping_mul(0x1234_5678_9abc_def1))
                } else {
                    F::ZERO
                }
            })
            .collect();
        let actual = combine_columns(shape, &col_weights, &witness);
        let words_per_col = shape.rows() / 64;
        let mut expected = vec![F::ZERO; shape.rows()];
        for (col, &w) in col_weights.iter().enumerate() {
            if w == F::ZERO {
                continue;
            }
            for (i, &bits) in witness.words[col * words_per_col..][..words_per_col]
                .iter()
                .enumerate()
            {
                for bit in set_bits(u128::from(bits)) {
                    expected[i * 64 + bit] += w;
                }
            }
        }
        assert_eq!(actual, expected);

        // Full ring_switch round-trip with multi-column + single-column Packed terms across 16_384 rows
        // (exercises parallel Round 3 Packed->Dense unpack + bind + dot_round).
        let row_a: Vec<F> = (0..shape.rows())
            .map(|i| F::from_bits((i as u128 + 1).wrapping_mul(0x1357_9bdf_2468_ace1)))
            .collect();
        let row_b: Vec<F> = (0..shape.rows())
            .map(|i| F::from_bits((i as u128 + 7).wrapping_mul(0xfedc_ba98_7654_3211)))
            .collect();
        let mut col_single = vec![F::ZERO; shape.columns()];
        col_single[3] = F::from_bits(0x7777_8888_9999_aaaa);
        let target_a: F = actual
            .iter()
            .zip(&row_a)
            .fold(F::ZERO, |acc, (&a, &b)| acc + a * b);
        let single_vals = combine_columns(shape, &col_single, &witness);
        let target_b: F = single_vals
            .iter()
            .zip(&row_b)
            .fold(F::ZERO, |acc, (&a, &b)| acc + a * b);
        let total_target = target_a + target_b;

        let pads: Vec<F> = (0..2 * shape.log_bits())
            .map(|i| F::from_bits((i as u128 + 11).wrapping_mul(0x55aa_33cc_11ee_7799)))
            .collect();

        let claim_p = SumClaimGf::new(
            shape,
            vec![
                (row_a.clone(), col_weights.clone()),
                (row_b.clone(), col_single.clone()),
            ],
            total_target,
        )
        .unwrap();
        let mut ex_p = Exchange {
            transcript: crate::transcript::Blake2sTranscript::with_domain("ring_switch_r3_test"),
            wire: super::super::Wire::new(),
            compact_work: false,
        };
        let term_p = bit_sumcheck(&mut ex_p, shape, claim_p, Some(&witness), Some(&pads))
            .expect("prover bit_sumcheck failed");
        let proof_bytes = ex_p.into_bytes();

        let claim_v = SumClaimGf::new(
            shape,
            vec![(row_a, col_weights), (row_b, col_single)],
            total_target,
        )
        .unwrap();
        let mut ex_v = Exchange {
            transcript: crate::transcript::Blake2sTranscript::with_domain("ring_switch_r3_test"),
            wire: super::super::Wire::Verify(&proof_bytes),
            compact_work: false,
        };
        let term_v = bit_sumcheck(&mut ex_v, shape, claim_v, None, None)
            .expect("verifier bit_sumcheck failed");
        assert_eq!(term_v.point, term_p.point);
        assert_eq!(term_v.target, term_p.target);
        assert_eq!(term_v.weight, term_p.weight);
    }
}
