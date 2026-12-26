//! Batch binary gates and project their terminal claims onto the shared witness.

use alloc::{vec, vec::Vec};

#[cfg(feature = "std")]
use crate::circuit::binary_circuit::projection::{ProjectedSlots, TableWeights, ZeroWeights};
use crate::{
    BinaryCircuit,
    binary_field::{self, F128 as Gf, ProductSum, equality_table as eq_table, interpolate},
    circuit::{
        binary_circuit::{Affine, Operands, Wire},
        relation::{BoundBits, SeparatedBinary},
    },
    multicore::{TheBestReduce, prelude::*},
    pcs::{CircuitMasks, Exchange, MaskState, MaskedCircuit, MaskedValue, Shape, SumClaimGf},
    transcript::Blake2sTranscript,
};

use super::sumcheck::{arity, dot_round, fold_dot_round, par_fold_dot_round};

#[cfg(test)]
fn product_sum(left: &[Gf], right: &[Gf]) -> Gf {
    left.into_par_iter()
        .zip(right)
        .filter_map(|(&a, &b)| (a == Gf::ONE).then_some(b))
        .the_best_reduce(|| Gf::ZERO, |a, b| a + b)
}

pub(crate) fn masked_circuit<'a>(
    exchange: &mut Exchange<'_>,
    circuit: &MaskedCircuit<'a>,
    shape: &Shape,
    layout: CircuitMasks,
    prover: Option<(&Operands, &[Gf])>,
) -> Option<SumClaimGf<'a>> {
    let relation = circuit.relation;
    exchange
        .transcript
        .absorb_slice(b"masked binary gate sumcheck v1");
    let (gates, products) = (relation.gate_count(), relation.product_count());
    let dimension = arity(gates);
    let point = if dimension == 0 {
        Vec::new()
    } else {
        exchange.challenge(dimension)?
    };
    let weights = GateWeights::factored(&point);
    let mut masks = MaskState::new(layout, prover.map(|(_, masks)| masks));
    if prover.is_some_and(|(operands, _)| {
        operands.len() != relation.product_count() + relation.temporary_count()
    }) {
        return None;
    }
    // Only these rounds need the gate of each product.
    let positions = prover.and_then(|_| relation.product_gates());
    let gates = positions.as_deref().unwrap_or(&relation.products);
    let source = prover.map(|(operands, _)| {
        let weights = &weights;
        ProductSource {
            len: products,
            operands: |i: usize| operands.get(i),
            weight: move |i: usize| weights.at(gates[i] as usize),
            fast: Some((gates, weights)),
        }
    });
    let initial = source.as_ref().map(ProductSource::first_round);
    let mut linear = masks.round_field(exchange, || initial.unwrap()[0])?;
    let mut claim = linear.clone();
    let mut coefficients = initial.map(|[_, c0, c2]| [c0, c2]);
    let mut tables = None;
    let rounds = arity(products);
    let mut point = Vec::with_capacity(rounds);
    for round in 0..rounds {
        let constant = masks.round_field(exchange, || coefficients.unwrap()[0])?;
        let quadratic = masks.round_field(exchange, || coefficients.unwrap()[1])?;
        let x = exchange.scalar()?;
        claim.scale(x);
        claim.add_scaled(&constant, Gf::ONE);
        claim.add_scaled(&quadratic, x * (Gf::ONE + x));
        point.push(x);
        coefficients = if round == 0 {
            tables = source.as_ref().map(|source| ProductTables::new(source, x));
            tables.as_ref().map(|tables| tables.packed_round(&point))
        } else {
            tables.as_mut().map(|tables| tables.fold(&point))
        };
    }
    let clear = source.as_ref().map(|source| {
        tables
            .as_ref()
            .map_or_else(|| source.single(), |tables| tables.terminal(&point))
    });
    drop(tables);
    drop(positions);
    let [left, right] = masks.children(exchange, 0, clear)?;
    masks.product(exchange, 0, &left, &right, &claim)?;
    let eta = exchange.scalar()?;
    linear.add_scaled(&left, eta);
    linear.add_scaled(&right, eta * eta);
    if relation.temporary_count() != 0 {
        let reduction = LayerReduction {
            masks,
            linear,
            operands: prover.map(|(operands, _)| operands),
            eta,
        };
        return project_layers(exchange, circuit, shape, weights, &point, reduction);
    }
    let (target, mask_weights) = masks.finish(exchange, linear)?;
    let mut claim = project(
        relation,
        circuit.start,
        shape,
        &weights,
        &point,
        eta,
        target,
        prover.is_none(),
        circuit
            .separated
            .map(|placement| (placement, &mut exchange.transcript)),
    )?;
    claim.mask_weights = mask_weights;
    Some(claim)
}

/// State passed from the ordinary gates to the temporary product layers.
struct LayerReduction<'a> {
    masks: MaskState<'a>,
    linear: MaskedValue,
    eta: Gf,
    // Those of the temporary products follow the others.
    operands: Option<&'a Operands>,
}

fn project_layers<'a>(
    exchange: &mut Exchange<'_>,
    circuit: &MaskedCircuit<'a>,
    shape: &Shape,
    weights: GateWeights,
    point: &[Gf],
    reduction: LayerReduction<'_>,
) -> Option<SumClaimGf<'a>> {
    let relation = circuit.relation;
    let LayerReduction {
        mut masks,
        mut linear,
        operands,
        eta,
    } = reduction;
    let mut product_weights = GateWeights::factored(point);
    for weight in &mut product_weights.hi {
        *weight *= eta;
    }
    let columns = projection_columns(circuit.start, relation.bits, shape, circuit.separated)?;
    let products = relation.product_count();
    #[cfg(feature = "std")]
    if let Some(plan) = &relation.projection {
        // The projection needs the right factors' weights to be products of
        // the other two, so scale all three alike and divide at the end.
        let scale = if eta == Gf::ZERO { Gf::ONE } else { eta };
        let mut gates = weights;
        for v in gates.hi.iter_mut().chain(&mut product_weights.hi) {
            *v *= scale;
        }
        let inverse = scale.inverse();
        let hidden = match operands {
            Some(_) => Some(plan.temporary_weights(
                (&gates.lo, &gates.hi),
                (&product_weights.lo, &product_weights.hi),
            )?),
            None => None,
        };
        let witness = operands
            .zip(hidden.as_deref())
            .map(|(operands, weights)| ProductSource {
                len: weights.len(),
                operands: move |i: usize| operands.get(products + i),
                weight: move |i: usize| weights[i] * inverse,
                fast: None,
            });
        let count = relation.temporary_count();
        let layer = reduce_layer(exchange, &mut masks, &mut linear, 1, count, witness)?;
        drop(hidden);
        let (target, mask_weights) = masks.finish(exchange, linear)?;
        let bindings = circuit
            .separated
            .map(|p| BindingWeights::new(p, &mut exchange.transcript));
        let (binary, target) = grouped_claim(
            circuit,
            &gates,
            &product_weights,
            scale,
            layer,
            bindings,
            target,
        )?;
        let mut claim = SumClaimGf::deferred(binary, target);
        claim.mask_weights = mask_weights;
        return Some(claim);
    }

    let (mut binary_coefficients, mut derived, mut target) =
        gate_coefficients(relation, &weights, &product_weights, eta);
    for (depth, level) in relation.levels.iter().enumerate().rev() {
        for &i in level.affine_forms.iter().rev() {
            let w = derived[i as usize];
            target += accumulate(
                relation,
                &mut binary_coefficients,
                &mut derived,
                &relation.derived[i as usize],
                w,
            );
        }

        if depth == 0 {
            break;
        }
        let nodes = &level.products;
        let weights = &derived;
        let witness = operands.map(|operands| ProductSource {
            len: nodes.len(),
            operands: move |i: usize| operands.get(products + nodes[i] as usize),
            weight: move |i: usize| {
                weights[relation.hidden[nodes[i] as usize].derived_index as usize]
            },
            fast: None,
        });
        let LayerChallenge { coords, rho } = reduce_layer(
            exchange,
            &mut masks,
            &mut linear,
            depth,
            nodes.len(),
            witness,
        )?;
        let eq = eq_table(&coords);
        for (&node, &q) in nodes.iter().zip(&eq) {
            let product = &relation.hidden[node as usize];
            let [u, v] = &product.factors;
            let i = product.derived_index as usize;
            let w = derived[i];
            target += accumulate(
                relation,
                &mut binary_coefficients,
                &mut derived,
                &relation.derived[i],
                w,
            );
            target += accumulate(relation, &mut binary_coefficients, &mut derived, u, q * rho);
            target += accumulate(
                relation,
                &mut binary_coefficients,
                &mut derived,
                v,
                q * rho * rho * w,
            );
        }
    }

    drop(derived);
    let (announced, mask_weights) = masks.finish(exchange, linear)?;
    let bindings = circuit
        .separated
        .map(|p| BindingWeights::new(p, &mut exchange.transcript));
    let mut claim = dense_claim(
        circuit.start,
        shape,
        columns,
        bindings,
        binary_coefficients,
        target + announced,
    )?;
    claim.mask_weights = mask_weights;
    Some(claim)
}

struct LayerChallenge {
    coords: Vec<Gf>,
    rho: Gf,
}

/// Reduce one weighted sum of temporary products to two masked operand claims.
/// Both verifiers replay the same messages without the prover's operands.
fn reduce_layer(
    exchange: &mut Exchange<'_>,
    masks: &mut MaskState<'_>,
    linear: &mut MaskedValue,
    depth: usize,
    count: usize,
    source: Option<
        ProductSource<'_, impl Fn(usize) -> [bool; 2] + Sync, impl Fn(usize) -> Gf + Sync>,
    >,
) -> Option<LayerChallenge> {
    let initial = source.as_ref().map(ProductSource::first_round);
    let mut child = masks.round_field(exchange, || initial.unwrap()[0])?;
    linear.add_scaled(&child, Gf::ONE);
    let mut coords = Vec::new();
    let mut pair = initial.map(|[_, c0, c2]| [c0, c2]);
    let mut tables = None;
    for round in 0..arity(count) {
        let constant = masks.round_field(exchange, || pair.unwrap()[0])?;
        let quadratic = masks.round_field(exchange, || pair.unwrap()[1])?;
        let x = exchange.scalar()?;
        child.scale(x);
        child.add_scaled(&constant, Gf::ONE);
        child.add_scaled(&quadratic, x * (Gf::ONE + x));
        coords.push(x);
        pair = if round == 0 {
            tables = source.as_ref().map(|source| ProductTables::new(source, x));
            tables.as_ref().map(|tables| tables.packed_round(&coords))
        } else {
            tables.as_mut().map(|tables| tables.fold(&coords))
        };
    }
    let clear = source.as_ref().map(|source| {
        tables.as_ref().map_or_else(
            || source.single(),
            |tables: &ProductTables| tables.terminal(&coords),
        )
    });
    let [left, right] = masks.children(exchange, depth, clear)?;
    masks.product(exchange, depth, &left, &right, &child)?;
    let rho = exchange.scalar()?;
    linear.add_scaled(&left, rho);
    linear.add_scaled(&right, rho * rho);

    Some(LayerChallenge { coords, rho })
}

/// Project a single temporary layer through the shared blocks. The weights of
/// the gates and products carry `scale`.
#[cfg(feature = "std")]
fn grouped_claim<'a>(
    circuit: &MaskedCircuit<'a>,
    gates: &GateWeights,
    product_weights: &GateWeights,
    scale: Gf,
    layer: LayerChallenge,
    bindings: Option<BindingWeights<'a>>,
    mut target: Gf,
) -> Option<(BinaryWeights<'a>, Gf)> {
    let q = GateWeights::factored(&layer.coords);
    let rho = layer.rho;
    let (slots, constant) = circuit.relation.projection.as_ref()?.layer_project(
        (&gates.lo, &gates.hi),
        (&product_weights.lo, &product_weights.hi),
        circuit.separated.and_then(|p| p.order.as_ref()),
        Some((&q.lo, &q.hi, scale * rho, rho * rho)),
    )?;
    let inverse = scale.inverse();
    target += constant * inverse;
    if let Some(b) = &bindings {
        target += b.constant_only();
    }
    let binary = BinaryWeights {
        projection: BinaryProjection::Prepared { slots, inverse },
        layout: SlotLayout {
            start: circuit.start,
            bindings,
        },
        scale: Gf::ONE,
    };
    Some((binary, target))
}

/// Split an equality table into its low and high address coordinates.
#[derive(Clone)]
struct GateWeights {
    lo: Vec<Gf>,
    hi: Vec<Gf>,
    split: usize,
}

impl GateWeights {
    fn factored(point: &[Gf]) -> Self {
        let split = point.len().div_ceil(2);
        let (lo, hi) = point.split_at(split);
        Self {
            lo: eq_table(lo),
            hi: eq_table(hi),
            split,
        }
    }

    #[inline]
    fn at(&self, i: usize) -> Gf {
        self.lo[i & (self.lo.len() - 1)] * self.hi[i >> self.split]
    }
}

/// The first sumcheck round can read Boolean operands directly. Allocate the
/// field tables only once those Boolean pairs have been bound.
struct ProductSource<'a, O, W> {
    len: usize,
    operands: O,
    weight: W,
    // The gate of each product and the gates' factored weights, when `weight`
    // is their product. The batched rounds read both tables directly.
    fast: Option<(&'a [u32], &'a GateWeights)>,
}

impl<O: Fn(usize) -> [bool; 2] + Sync, W: Fn(usize) -> Gf + Sync> ProductSource<'_, O, W> {
    fn pair(&self, pair: usize) -> ([bool; 2], [Gf; 2]) {
        let mut left = [false; 2];
        let mut right = [Gf::ZERO; 2];
        for (lane, i) in (2 * pair..self.len).take(2).enumerate() {
            let operand = (self.operands)(i);
            left[lane] = operand[0];
            if operand[1] {
                right[lane] = (self.weight)(i);
            }
        }
        (left, right)
    }

    /// The two factors of a source with one product, which has no rounds.
    fn single(&self) -> [Gf; 2] {
        let ([left, _], [right, _]) = self.pair(0);
        [if left { Gf::ONE } else { Gf::ZERO }, right]
    }

    fn first_round(&self) -> [Gf; 3] {
        let len = self.len;
        let num_pairs = len.div_ceil(2);
        if (cfg!(feature = "experimental-circuit") || crate::binary_field::opt_f_enabled())
            && let Some((gates, weights)) = self.fast
        {
            let w_lo = &weights.lo;
            let w_hi = &weights.hi;
            let w_mask = w_lo.len() - 1;
            let w_split = weights.split;
            let use_simd = crate::binary_field::opt_f_enabled();

            let eval_range = |p_lo: usize, p_hi: usize| -> [Gf; 3] {
                let mut sum_c0 = Gf::ZERO;
                let mut sum_at1 = Gf::ZERO;
                let mut sum_c2 = Gf::ZERO;
                if use_simd {
                    const STRIP: usize = 128;
                    let mut lo_buf = [Gf::ZERO; STRIP];
                    let mut hi_buf = [Gf::ZERO; STRIP];
                    let mut prod_buf = [Gf::ZERO; STRIP];
                    // Bit 0: add to c0, Bit 1: add to at1, Bit 2: add to c2.
                    let mut tag_buf = [0u8; STRIP];
                    let mut n = 0usize;
                    let flush = |n: &mut usize,
                                 lo_buf: &[Gf; STRIP],
                                 hi_buf: &[Gf; STRIP],
                                 prod_buf: &mut [Gf; STRIP],
                                 tag_buf: &[u8; STRIP],
                                 sum_c0: &mut Gf,
                                 sum_at1: &mut Gf,
                                 sum_c2: &mut Gf| {
                        let m = *n;
                        if m == 0 {
                            return;
                        }
                        binary_field::mul_slices(&lo_buf[..m], &hi_buf[..m], &mut prod_buf[..m]);
                        for k in 0..m {
                            let v = prod_buf[k];
                            let tag = tag_buf[k];
                            if tag & 1 != 0 {
                                *sum_c0 += v;
                            }
                            if tag & 2 != 0 {
                                *sum_at1 += v;
                            }
                            if tag & 4 != 0 {
                                *sum_c2 += v;
                            }
                        }
                        *n = 0;
                    };
                    for pair in p_lo..p_hi {
                        let i0 = 2 * pair;
                        let i1 = i0 + 1;
                        let op0 = (self.operands)(i0);
                        let op1 = if i1 < len {
                            (self.operands)(i1)
                        } else {
                            [false; 2]
                        };
                        let a0 = op0[0];
                        let a1 = op1[0];
                        if !a0 && !a1 {
                            continue;
                        }
                        let diff = a0 ^ a1;
                        if op0[1] {
                            let tag = u8::from(a0) | (u8::from(diff) << 2);
                            if tag != 0 {
                                let g = gates[i0] as usize;
                                lo_buf[n] = w_lo[g & w_mask];
                                hi_buf[n] = w_hi[g >> w_split];
                                tag_buf[n] = tag;
                                n += 1;
                                if n == STRIP {
                                    flush(
                                        &mut n,
                                        &lo_buf,
                                        &hi_buf,
                                        &mut prod_buf,
                                        &tag_buf,
                                        &mut sum_c0,
                                        &mut sum_at1,
                                        &mut sum_c2,
                                    );
                                }
                            }
                        }
                        if op1[1] {
                            let tag = (u8::from(a1) << 1) | (u8::from(diff) << 2);
                            if tag != 0 {
                                let g = gates[i1] as usize;
                                lo_buf[n] = w_lo[g & w_mask];
                                hi_buf[n] = w_hi[g >> w_split];
                                tag_buf[n] = tag;
                                n += 1;
                                if n == STRIP {
                                    flush(
                                        &mut n,
                                        &lo_buf,
                                        &hi_buf,
                                        &mut prod_buf,
                                        &tag_buf,
                                        &mut sum_c0,
                                        &mut sum_at1,
                                        &mut sum_c2,
                                    );
                                }
                            }
                        }
                    }
                    flush(
                        &mut n,
                        &lo_buf,
                        &hi_buf,
                        &mut prod_buf,
                        &tag_buf,
                        &mut sum_c0,
                        &mut sum_at1,
                        &mut sum_c2,
                    );
                } else {
                    for pair in p_lo..p_hi {
                        let ([a0, a1], [b0, b1]) = self.pair(pair);
                        let c0 = if a0 { b0 } else { Gf::ZERO };
                        let at1 = if a1 { b1 } else { Gf::ZERO };
                        let c2 = if a0 ^ a1 { b0 + b1 } else { Gf::ZERO };
                        sum_c0 += c0;
                        sum_at1 += at1;
                        sum_c2 += c2;
                    }
                }
                [sum_c0 + sum_at1, sum_c0, sum_c2]
            };

            #[cfg(feature = "multicore")]
            if num_pairs >= 8192 && crate::multicore::current_num_threads() > 1 {
                let chunk = num_pairs.div_ceil(48).max(2048);
                let num_chunks = num_pairs.div_ceil(chunk);
                return (0..num_chunks)
                    .into_par_iter()
                    .map(|c| {
                        let lo = c * chunk;
                        let hi = (lo + chunk).min(num_pairs);
                        eval_range(lo, hi)
                    })
                    .the_best_reduce(
                        || [Gf::ZERO; 3],
                        |a, b| std::array::from_fn(|i| a[i] + b[i]),
                    );
            }
            return eval_range(0, num_pairs);
        }
        (0..num_pairs)
            .into_par_iter()
            .map(|pair| {
                let ([a0, a1], [b0, b1]) = self.pair(pair);
                let c0 = if a0 { b0 } else { Gf::ZERO };
                let at_one = if a1 { b1 } else { Gf::ZERO };
                let c2 = if a0 ^ a1 { b0 + b1 } else { Gf::ZERO };
                [c0 + at_one, c0, c2]
            })
            .the_best_reduce(
                || [Gf::ZERO; 3],
                |a, b| core::array::from_fn(|i| a[i] + b[i]),
            )
    }
}

/// Keep the original left bits packed through three challenges. The folded
/// values then depend on at most eight bits and share one lookup table.
struct ProductTables {
    left_bits: Vec<u8>,
    left: Vec<Gf>,
    right: Vec<Gf>,
    next_left: Vec<Gf>,
    next_right: Vec<Gf>,
}

impl ProductTables {
    const PACKED_ROUNDS: usize = 3;

    fn new<O, W>(source: &ProductSource<'_, O, W>, at: Gf) -> Self
    where
        O: Fn(usize) -> [bool; 2] + Sync,
        W: Fn(usize) -> Gf + Sync,
    {
        let len = source.len;
        let num_bytes = len.div_ceil(8);
        let num_pairs = len.div_ceil(2);
        if (cfg!(feature = "experimental-circuit") || crate::binary_field::opt_f_enabled())
            && let Some((gates, weights)) = source.fast
        {
            let w_lo = &weights.lo;
            let w_hi = &weights.hi;
            let w_mask = w_lo.len() - 1;
            let w_split = weights.split;
            let use_simd = crate::binary_field::opt_f_enabled();

            let mut left_bits = vec![0u8; num_bytes];
            let mut right = vec![Gf::ZERO; num_pairs];

            let fill_chunk = |byte_lo: usize, lb_dst: &mut [u8], r_dst: &mut [Gf]| {
                const STRIP: usize = 128;
                let mut lo_buf = [Gf::ZERO; STRIP];
                let mut hi_buf = [Gf::ZERO; STRIP];
                let mut prod_buf = [Gf::ZERO; STRIP];
                // Packed index: (local_pair << 1) | lane (0 or 1).
                let mut dst_buf = [0usize; STRIP];
                let mut pair_lo = [Gf::ZERO; STRIP];
                let mut pair_hi = [Gf::ZERO; STRIP];
                let mut active_pairs = [0usize; STRIP];
                let mut m = 0usize;

                let base_pair = byte_lo * 4;
                if use_simd {
                    // Process up to 64 pairs (= 16 bytes) at a time so `pair_lo`/`pair_hi` stay L1-hot.
                    let mut b_off = 0usize;
                    while b_off < lb_dst.len() {
                        let b_take = (lb_dst.len() - b_off).min(32);
                        let p_base = b_off * 4;
                        let p_count = (r_dst.len() - p_base).min(b_take * 4);
                        let mut n_mul = 0usize;
                        let mut n_act = 0usize;

                        for k in 0..b_take {
                            let op_base = (byte_lo + b_off + k) * 8;
                            let mut byte = 0u8;
                            for bit in 0..8 {
                                let idx = op_base + bit;
                                if idx < len && (source.operands)(idx)[0] {
                                    byte |= 1u8 << bit;
                                }
                            }
                            lb_dst[b_off + k] = byte;
                        }

                        for lp in 0..p_count {
                            let global_pair = base_pair + p_base + lp;
                            let i0 = 2 * global_pair;
                            let i1 = i0 + 1;
                            let r0 = (source.operands)(i0)[1];
                            let r1 = i1 < len && (source.operands)(i1)[1];
                            if !r0 && !r1 {
                                continue;
                            }
                            let act_idx = n_act;
                            active_pairs[act_idx] = p_base + lp;
                            pair_lo[act_idx] = Gf::ZERO;
                            pair_hi[act_idx] = Gf::ZERO;
                            n_act += 1;
                            if r0 {
                                let g = gates[i0] as usize;
                                lo_buf[n_mul] = w_lo[g & w_mask];
                                hi_buf[n_mul] = w_hi[g >> w_split];
                                dst_buf[n_mul] = act_idx << 1;
                                n_mul += 1;
                                if n_mul == STRIP {
                                    binary_field::mul_slices(&lo_buf, &hi_buf, &mut prod_buf);
                                    for t in 0..STRIP {
                                        let slot = dst_buf[t];
                                        if slot & 1 == 0 {
                                            pair_lo[slot >> 1] = prod_buf[t];
                                        } else {
                                            pair_hi[slot >> 1] = prod_buf[t];
                                        }
                                    }
                                    n_mul = 0;
                                }
                            }
                            if r1 {
                                let g = gates[i1] as usize;
                                lo_buf[n_mul] = w_lo[g & w_mask];
                                hi_buf[n_mul] = w_hi[g >> w_split];
                                dst_buf[n_mul] = (act_idx << 1) | 1;
                                n_mul += 1;
                                if n_mul == STRIP {
                                    binary_field::mul_slices(&lo_buf, &hi_buf, &mut prod_buf);
                                    for t in 0..STRIP {
                                        let slot = dst_buf[t];
                                        if slot & 1 == 0 {
                                            pair_lo[slot >> 1] = prod_buf[t];
                                        } else {
                                            pair_hi[slot >> 1] = prod_buf[t];
                                        }
                                    }
                                    n_mul = 0;
                                }
                            }
                        }
                        if n_mul > 0 {
                            binary_field::mul_slices(
                                &lo_buf[..n_mul],
                                &hi_buf[..n_mul],
                                &mut prod_buf[..n_mul],
                            );
                            for t in 0..n_mul {
                                let slot = dst_buf[t];
                                if slot & 1 == 0 {
                                    pair_lo[slot >> 1] = prod_buf[t];
                                } else {
                                    pair_hi[slot >> 1] = prod_buf[t];
                                }
                            }
                        }
                        if n_act > 0 {
                            // `interpolate(lo, hi, at) = lo + at * (lo + hi)`.
                            for t in 0..n_act {
                                hi_buf[t] = pair_lo[t] + pair_hi[t];
                            }
                            binary_field::mul_add_scalar_into(
                                &pair_lo[..n_act],
                                &hi_buf[..n_act],
                                &mut prod_buf[..n_act],
                                at,
                            );
                            for t in 0..n_act {
                                r_dst[active_pairs[t]] = prod_buf[t];
                            }
                        }
                        b_off += b_take;
                    }
                    let _ = m;
                } else {
                    for (k, byte_out) in lb_dst.iter_mut().enumerate() {
                        let op_base = (byte_lo + k) * 8;
                        let mut byte = 0u8;
                        for bit in 0..8 {
                            let idx = op_base + bit;
                            if idx < len && (source.operands)(idx)[0] {
                                byte |= 1u8 << bit;
                            }
                        }
                        *byte_out = byte;
                    }
                    for (lp, r_out) in r_dst.iter_mut().enumerate() {
                        let (_, [lo, hi]) = source.pair(base_pair + lp);
                        *r_out = interpolate(lo, hi, at);
                    }
                    m += 1;
                    let _ = m;
                }
            };

            #[cfg(feature = "multicore")]
            if num_bytes >= 2048 && crate::multicore::current_num_threads() > 1 {
                let chunk_bytes = num_bytes.div_ceil(48).max(512);
                let chunk_pairs = chunk_bytes * 4;
                left_bits
                    .par_chunks_mut(chunk_bytes)
                    .zip(right.par_chunks_mut(chunk_pairs))
                    .enumerate()
                    .for_each(|(c_idx, (lb, r))| {
                        fill_chunk(c_idx * chunk_bytes, lb, r);
                    });
            } else {
                fill_chunk(0, &mut left_bits, &mut right);
            }
            #[cfg(not(feature = "multicore"))]
            fill_chunk(0, &mut left_bits, &mut right);

            return Self {
                left_bits,
                left: Vec::new(),
                right,
                next_left: Vec::new(),
                next_right: Vec::new(),
            };
        }

        let left_bits = (0..source.len)
            .step_by(8)
            .map(|first| {
                (first..source.len).take(8).fold(0, |byte, i| {
                    byte | (u8::from((source.operands)(i)[0]) << (i - first))
                })
            })
            .collect();
        let right = (0..source.len.div_ceil(2))
            .into_par_iter()
            .map(|pair| {
                let (_, [lo, hi]) = source.pair(pair);
                interpolate(lo, hi, at)
            })
            .collect();
        Self {
            left_bits,
            left: Vec::new(),
            right,
            next_left: Vec::new(),
            next_right: Vec::new(),
        }
    }

    fn lookup(point: &[Gf]) -> [Gf; 256] {
        let mut table = [Gf::ZERO; 256];
        for (i, weight) in eq_table(point).into_iter().enumerate() {
            let width = 1 << i;
            for mask in 0..width {
                table[width + mask] = table[mask] + weight;
            }
        }
        table
    }

    fn packed_left(&self, index: usize, rounds: usize, lookup: &[Gf; 256]) -> Gf {
        let offset = index << rounds;
        let mask = (1 << (1 << rounds)) - 1;
        let byte = usize::from(self.left_bits[offset / 8]);
        lookup[(byte >> (offset % 8)) & mask]
    }

    fn packed_round(&self, point: &[Gf]) -> [Gf; 2] {
        let lookup = Self::lookup(point);
        let use_simd = crate::binary_field::opt_f_enabled();
        let rounds = point.len();
        let eval_slice = |base_pair: usize, part: &[Gf]| -> [Gf; 2] {
            let mut constant = ProductSum::default();
            let mut quadratic = ProductSum::default();
            if use_simd {
                const STRIP: usize = 64;
                let mut a0_buf = [Gf::ZERO; STRIP];
                let mut b0_buf = [Gf::ZERO; STRIP];
                let mut da_buf = [Gf::ZERO; STRIP];
                let mut db_buf = [Gf::ZERO; STRIP];
                let mut n = 0usize;
                for (local_pair, right) in part.chunks(2).enumerate() {
                    let pair = base_pair + local_pair;
                    let a0 = self.packed_left(2 * pair, rounds, &lookup);
                    let (a1, b1) = if let Some(&b1) = right.get(1) {
                        (self.packed_left(2 * pair + 1, rounds, &lookup), b1)
                    } else {
                        (Gf::ZERO, Gf::ZERO)
                    };
                    a0_buf[n] = a0;
                    b0_buf[n] = right[0];
                    da_buf[n] = a0 + a1;
                    db_buf[n] = right[0] + b1;
                    n += 1;
                    if n == STRIP {
                        constant.add_pairs(&a0_buf, &b0_buf);
                        quadratic.add_pairs(&da_buf, &db_buf);
                        n = 0;
                    }
                }
                if n > 0 {
                    constant.add_pairs(&a0_buf[..n], &b0_buf[..n]);
                    quadratic.add_pairs(&da_buf[..n], &db_buf[..n]);
                }
                return [constant.sum(), quadratic.sum()];
            }
            for (local_pair, right) in part.chunks(2).enumerate() {
                let pair = base_pair + local_pair;
                let a0 = self.packed_left(2 * pair, rounds, &lookup);
                let (a1, b1) = if let Some(&b1) = right.get(1) {
                    (self.packed_left(2 * pair + 1, rounds, &lookup), b1)
                } else {
                    (Gf::ZERO, Gf::ZERO)
                };
                constant.add(a0, right[0]);
                quadratic.add(a0 + a1, right[0] + b1);
            }
            [constant.sum(), quadratic.sum()]
        };

        #[cfg(feature = "multicore")]
        if self.right.len() >= 4096
            && cfg!(feature = "experimental-circuit")
            && crate::multicore::current_num_threads() > 1
        {
            let chunk = (self.right.len().div_ceil(48).max(2048) + 1) & !1;
            return self
                .right
                .par_chunks(chunk)
                .enumerate()
                .map(|(chunk_idx, part)| eval_slice(chunk_idx * (chunk / 2), part))
                .the_best_reduce(|| [Gf::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
        }
        eval_slice(0, &self.right)
    }

    fn fold(&mut self, point: &[Gf]) -> [Gf; 2] {
        let at = *point.last().expect("a folding challenge");
        if point.len() > Self::PACKED_ROUNDS {
            if cfg!(feature = "experimental-circuit") {
                return par_fold_dot_round(
                    &mut self.left,
                    &mut self.right,
                    &mut self.next_left,
                    &mut self.next_right,
                    at,
                );
            }
            return fold_dot_round(&mut self.left, &mut self.right, at);
        }
        let len = self.right.len();
        let next = len.div_ceil(2);
        let use_simd = crate::binary_field::opt_f_enabled();
        #[cfg(feature = "multicore")]
        let par = len >= 4096
            && cfg!(feature = "experimental-circuit")
            && crate::multicore::current_num_threads() > 1;
        #[cfg(not(feature = "multicore"))]
        let par = false;
        if par {
            #[cfg(feature = "multicore")]
            {
                let chunk_out = (next.div_ceil(48).max(1024) + 1) & !1;
                let chunk_in = chunk_out * 2;
                self.next_right.resize(next, Gf::ZERO);
                self.right
                    .par_chunks(chunk_in)
                    .zip(self.next_right.par_chunks_mut(chunk_out))
                    .for_each(|(src, dst)| {
                        if use_simd {
                            const BUF: usize = 256;
                            let mut tmp = [Gf::ZERO; BUF];
                            let even = src.len() & !1;
                            let mut off = 0usize;
                            while off < even {
                                let take = (even - off).min(BUF);
                                tmp[..take].copy_from_slice(&src[off..off + take]);
                                binary_field::bind_pairs_in_place(&mut tmp[..take], at);
                                let half = take / 2;
                                dst[off / 2..off / 2 + half].copy_from_slice(&tmp[..half]);
                                off += take;
                            }
                            if src.len() & 1 != 0 {
                                dst[even / 2] = interpolate(src[even], Gf::ZERO, at);
                            }
                        } else {
                            for (out, pair) in dst.iter_mut().zip(src.chunks(2)) {
                                let hi = pair.get(1).copied().unwrap_or(Gf::ZERO);
                                *out = interpolate(pair[0], hi, at);
                            }
                        }
                    });
                std::mem::swap(&mut self.right, &mut self.next_right);
            }
        } else if use_simd {
            let even = len & !1;
            if even >= 2 {
                binary_field::bind_pairs_in_place(&mut self.right[..even], at);
            }
            if len & 1 != 0 {
                let last = self.right[len - 1];
                self.right[even / 2] = interpolate(last, Gf::ZERO, at);
            }
            self.right.truncate(next);
        } else {
            for i in 0..next {
                let lo = self.right[2 * i];
                let hi = self.right.get(2 * i + 1).copied().unwrap_or(Gf::ZERO);
                self.right[i] = interpolate(lo, hi, at);
            }
            self.right.truncate(next);
        }
        if point.len() == Self::PACKED_ROUNDS {
            let lookup = Self::lookup(point);
            let r_len = self.right.len();
            #[cfg(feature = "multicore")]
            if r_len >= 4096
                && cfg!(feature = "experimental-circuit")
                && crate::multicore::current_num_threads() > 1
            {
                // Fuse unpacking `left` from `left_bits` AND computing round-3 `dot_round`
                // in one single parallel pass (zero separate serial `dot_round` pass).
                let rounds = point.len();
                let chunk = (r_len.div_ceil(48).max(1024) + 1) & !1;
                let mut left = vec![Gf::ZERO; r_len];
                let res = left
                    .par_chunks_mut(chunk)
                    .zip(self.right.par_chunks(chunk))
                    .enumerate()
                    .map(|(c_idx, (l_chunk, r_chunk))| {
                        let base = c_idx * chunk;
                        for (k, slot) in l_chunk.iter_mut().enumerate() {
                            *slot = self.packed_left(base + k, rounds, &lookup);
                        }
                        if use_simd {
                            binary_field::sumcheck_dot_round(l_chunk, r_chunk)
                        } else {
                            let mut c0 = ProductSum::default();
                            let mut c2 = ProductSum::default();
                            for (a, b) in l_chunk.chunks(2).zip(r_chunk.chunks(2)) {
                                let a1 = a.get(1).copied().unwrap_or(Gf::ZERO);
                                let b1 = b.get(1).copied().unwrap_or(Gf::ZERO);
                                c0.add(a[0], b[0]);
                                c2.add(a[0] + a1, b[0] + b1);
                            }
                            [c0.sum(), c2.sum()]
                        }
                    })
                    .the_best_reduce(|| [Gf::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
                self.left = left;
                self.left_bits = Vec::new();
                return res;
            }
            self.left = (0..r_len)
                .map(|i| self.packed_left(i, point.len(), &lookup))
                .collect();
            self.left_bits = Vec::new();
            dot_round(&self.left, &self.right)
        } else {
            self.packed_round(point)
        }
    }

    fn terminal(&self, point: &[Gf]) -> [Gf; 2] {
        let left = if point.len() < Self::PACKED_ROUNDS {
            self.packed_left(0, point.len(), &Self::lookup(point))
        } else {
            self.left[0]
        };
        [left, self.right[0]]
    }
}

/// A prepared projection can supply the prover's folded columns or be
/// evaluated at the verifier's terminal point.
enum BinaryProjection<'a> {
    Forward(BinaryEvaluation<'a>),
    #[cfg(feature = "std")]
    Prepared {
        slots: ProjectedSlots<'a>,
        inverse: Gf,
    },
}

pub(crate) struct BinaryWeights<'a> {
    projection: BinaryProjection<'a>,
    layout: SlotLayout<'a>,
    scale: Gf,
}

struct SlotLayout<'a> {
    start: usize,
    bindings: Option<BindingWeights<'a>>,
}

impl SlotLayout<'_> {
    fn for_each_address(&self, len: usize, visit: impl FnMut(usize, usize)) {
        self.for_each_address_prefix(len, 0, visit);
    }

    fn for_each_address_prefix(
        &self,
        len: usize,
        deferred_len: usize,
        mut visit: impl FnMut(usize, usize),
    ) {
        if let Some(bindings) = &self.bindings {
            if deferred_len == 0 {
                for (bit, n) in bindings.placement.address_runs(len) {
                    visit(bit, n);
                }
            } else {
                let skip = bindings.placement.slot_count() - (len + deferred_len);
                #[cfg(feature = "std")]
                assert!(
                    skip == 0
                        || bindings
                            .placement
                            .order
                            .as_ref()
                            .is_some_and(|o| skip == o.prefix)
                );
                for (bit, n) in bindings.placement.reordered_address_runs(skip..skip + len) {
                    visit(bit, n);
                }
            }
        } else {
            visit(self.start, len);
        }
    }

    // Packed address runs can split a block or span several. Visit each
    // intersection in logical order without flattening either sequence.
    fn for_each_run<'a>(
        &self,
        len: usize,
        blocks: impl Iterator<Item = &'a [Gf]>,
        visit: impl FnMut(usize, &'a [Gf]),
    ) {
        self.for_each_run_prefix(len, 0, blocks, visit);
    }

    fn for_each_run_prefix<'a>(
        &self,
        len: usize,
        deferred_len: usize,
        mut blocks: impl Iterator<Item = &'a [Gf]>,
        mut visit: impl FnMut(usize, &'a [Gf]),
    ) {
        let mut weights: &[Gf] = &[];
        self.for_each_address_prefix(len, deferred_len, |mut bit, mut len| {
            while len != 0 {
                if weights.is_empty() {
                    weights = blocks.next().expect("one coefficient per binary slot");
                }
                let n = len.min(weights.len());
                visit(bit, &weights[..n]);
                weights = &weights[n..];
                bit += n;
                len -= n;
            }
        });
        // Leftover coefficients would be dropped from the claim without any
        // error. Checked once per call, after the loop, not per slot.
        assert!(
            weights.is_empty() && blocks.all(|block| block.is_empty()),
            "binary slot layout left coefficients unplaced"
        );
    }

    // Split at column boundaries before distributing work. Each fragment
    // borrows the coefficients and row weights for a single column.
    #[cfg(feature = "std")]
    fn for_each_fragment<'a>(
        &self,
        slots: &'a ProjectedSlots<'_>,
        rows: &'a [Gf],
        mut visit: impl FnMut(usize, &'a [Gf], &'a [Gf]),
    ) {
        let row_mask = rows.len() - 1;
        let row_log = rows.len().ilog2();
        self.for_each_run_prefix(
            slots.len(),
            slots.deferred_len(),
            slots.ordered(),
            |mut bit, mut coefficients| {
                while !coefficients.is_empty() {
                    let row = bit & row_mask;
                    let len = coefficients.len().min(rows.len() - row);
                    visit(bit >> row_log, &coefficients[..len], &rows[row..row + len]);
                    coefficients = &coefficients[len..];
                    bit += len;
                }
            },
        );
    }

    #[cfg(feature = "std")]
    fn evaluate_slots(
        &self,
        slots: &ProjectedSlots<'_>,
        rows: &[Gf],
        columns: &[Gf],
        sums: &mut [ProductSum],
    ) -> Gf {
        #[cfg(feature = "multicore")]
        if crate::multicore::current_num_threads() > 1
            && (slots.len() > rows.len()
                || (cfg!(feature = "experimental-circuit") && slots.len() >= 8192))
        {
            // Fragments from one column may land on different workers.
            // Apply the column weight to each partial sum before adding.
            let mut fragments = Vec::new();
            const MAX_FRAG: usize = 4096;
            if cfg!(feature = "experimental-circuit") {
                self.for_each_fragment(slots, rows, |column, mut coeffs, mut weights| {
                    while coeffs.len() > MAX_FRAG {
                        let (c_head, c_tail) = coeffs.split_at(MAX_FRAG);
                        let (w_head, w_tail) = weights.split_at(MAX_FRAG);
                        fragments.push((column, c_head, w_head));
                        coeffs = c_tail;
                        weights = w_tail;
                    }
                    if !coeffs.is_empty() {
                        fragments.push((column, coeffs, weights));
                    }
                });
                let chunk_size = fragments.len().div_ceil(12).max(1);
                return fragments
                    .par_chunks(chunk_size)
                    .map(|chunk| {
                        let mut acc = Gf::ZERO;
                        let mut cur_col = usize::MAX;
                        let mut part = ProductSum::default();
                        for &(column, coefficients, weights) in chunk {
                            if column != cur_col {
                                if cur_col != usize::MAX {
                                    acc += std::mem::take(&mut part).sum() * columns[cur_col];
                                }
                                cur_col = column;
                            }
                            part.add_pairs(coefficients, weights);
                        }
                        if cur_col != usize::MAX {
                            acc += part.sum() * columns[cur_col];
                        }
                        acc
                    })
                    .reduce(|| Gf::ZERO, |a, b| a + b);
            }
            self.for_each_fragment(slots, rows, |column, coefficients, weights| {
                fragments.push((column, coefficients, weights));
            });
            return fragments
                .into_par_iter()
                .map(|(column, coefficients, weights)| {
                    let mut part = ProductSum::default();
                    part.add_pairs(coefficients, weights);
                    part.sum() * columns[column]
                })
                .reduce(|| Gf::ZERO, |a, b| a + b);
        }
        self.for_each_fragment(slots, rows, |column, coefficients, weights| {
            sums[column].add_pairs(coefficients, weights);
        });
        fold_columns(sums, columns)
    }
}

// Empty the accumulators so the independent bindings can reuse them.
fn fold_columns(sums: &mut [ProductSum], columns: &[Gf]) -> Gf {
    let mut total = ProductSum::default();
    for (sum, &column) in sums.iter_mut().zip(columns) {
        total.add(core::mem::take(sum).sum(), column);
    }
    total.sum()
}

#[cfg(feature = "std")]
impl<'a> BinaryWeights<'a> {
    /// Supply disjoint columns of the prepared projection. Low row
    /// coordinates can be bound before writing their destination.
    pub(crate) fn with_columns<T>(
        &self,
        shape: Shape,
        low: &[Gf],
        consume: impl FnOnce(core::ops::Range<usize>, Gf, &(dyn Fn(usize, &mut [Gf]) + Sync)) -> T,
    ) -> Option<T> {
        let BinaryProjection::Prepared { slots, inverse } = &self.projection else {
            return None;
        };
        let bindings = self.layout.bindings.as_ref();
        let placement = bindings.map(|b| b.placement);
        let columns = projection_columns(self.layout.start, slots.len(), &shape, placement)?;
        if columns.is_empty() {
            return None;
        }
        let rows = shape.rows();
        let fold = low.len();
        let index = |bit: usize| (bit / rows - columns.start, bit % rows);
        let address = |slot| placement.map_or(self.layout.start + slot, |p| p.address(slot));

        let mut fragments = vec![vec![]; columns.len()];
        self.layout
            .for_each_run(slots.len(), slots.ordered(), |mut bit, mut run| {
                while !run.is_empty() {
                    let (column, row) = index(bit);
                    let n = run.len().min(rows - row);
                    fragments[column].push((row, &run[..n]));
                    bit += n;
                    run = &run[n..];
                }
            });
        let mut additions = vec![vec![]; columns.len()];
        let mut add = |bit, weight| {
            let (column, row) = index(bit);
            let weight = if fold == 1 {
                weight
            } else {
                weight * low[row % fold]
            };
            additions[column].push((row / fold, weight));
        };
        slots.for_each_shared_update(&address, &mut add);
        if let Some(bindings) = bindings {
            if *inverse == Gf::ONE {
                bindings.apply(add);
            } else {
                let scale = inverse.inverse();
                bindings.apply(|bit, weight| add(bit, weight * scale));
            }
        }

        let scale = self.scale * *inverse;
        let with_columns = |write_shared: &(dyn Fn(usize, &mut [Gf]) + Sync)| {
            consume(columns.clone(), scale, &|column, out| {
                out.fill(Gf::ZERO);
                write_shared(column, out);
                for &(row, run) in &fragments[column - columns.start] {
                    if fold == 1 {
                        out[row..row + run.len()].copy_from_slice(run);
                    } else {
                        let mut offset = row;
                        let mut run = run;
                        while !run.is_empty() {
                            let lane = offset % fold;
                            let n = run.len().min(fold - lane);
                            let mut sum = ProductSum::default();
                            sum.add_pairs(&run[..n], &low[lane..lane + n]);
                            out[offset / fold] += sum.sum();
                            offset += n;
                            run = &run[n..];
                        }
                    }
                }
                for &(index, weight) in &additions[column - columns.start] {
                    out[index] += weight;
                }
            })
        };
        // The first pass accounts for shared slots in factored form. The
        // column writer only needs to expand them after the early rounds.
        Some(if fold == 1 {
            with_columns(&|_, _| {})
        } else {
            slots.with_shared_column_writer(low, &address, with_columns)
        })
    }

    /// Sum the factored shared projection by witness-byte pattern.
    pub(crate) fn shared_patterns(
        &self,
        witness: &(impl Fn(usize) -> u8 + Sync),
    ) -> Option<Vec<[Gf; u8::BITS as usize]>> {
        let BinaryProjection::Prepared { slots, .. } = &self.projection else {
            return None;
        };
        let placement = self.layout.bindings.as_ref()?.placement;
        slots.byte_patterns(&|slot| placement.address(slot), witness)
    }
}

impl BinaryWeights<'_> {
    pub(crate) fn scale(&mut self, scalar: Gf) {
        self.scale *= scalar;
    }

    pub(crate) fn evaluate(&self, rows: &[Gf], columns: &[Gf]) -> Gf {
        let row_mask = rows.len() - 1;
        let row_log = rows.len().ilog2();
        let mut sums = Vec::with_capacity(columns.len());
        sums.resize_with(columns.len(), ProductSum::default);
        let mut value = match &self.projection {
            BinaryProjection::Forward(evaluation) => {
                if crate::binary_field::opt_f_enabled() {
                    let mut slots = vec![Gf::ZERO; evaluation.relation.bits];
                    let mut dst = 0usize;
                    self.layout
                        .for_each_address(evaluation.relation.bits, |mut bit, mut len| {
                            while len != 0 {
                                let row = bit & row_mask;
                                let count = len.min(rows.len() - row);
                                let column = columns[bit >> row_log];
                                binary_field::mul_scalar_into(
                                    &rows[row..row + count],
                                    &mut slots[dst..dst + count],
                                    column,
                                );
                                dst += count;
                                bit += count;
                                len -= count;
                            }
                        });
                    debug_assert_eq!(dst, slots.len());
                    evaluation.evaluate(&slots)
                } else {
                    let mut slots = Vec::with_capacity(evaluation.relation.bits);
                    self.layout
                        .for_each_address(evaluation.relation.bits, |mut bit, mut len| {
                            while len != 0 {
                                let row = bit & row_mask;
                                let count = len.min(rows.len() - row);
                                let column = columns[bit >> row_log];
                                slots.extend(rows[row..row + count].iter().map(|&r| column * r));
                                bit += count;
                                len -= count;
                            }
                        });
                    evaluation.evaluate(&slots)
                }
            }
            #[cfg(feature = "std")]
            BinaryProjection::Prepared { slots, inverse } => {
                #[cfg(all(feature = "multicore", feature = "experimental-circuit"))]
                if crate::multicore::current_num_threads() > 1
                    && let Some(bindings) = &self.layout.bindings
                {
                    let sub_count = slots.deferred_sub_count();
                    if sub_count > 0 {
                        // Unified flat dynamic work queue: eliminates nested Rayon joins and
                        // static binary-split stragglers across heterogeneous P/E cores.
                        use std::sync::atomic::{AtomicUsize, Ordering};
                        enum EvalJob {
                            DeferredSub(usize),
                            Shared,
                            Slots,
                            Bindings(usize, usize, usize, usize),
                        }
                        let mut jobs = Vec::with_capacity(sub_count + 16);
                        for lpt_idx in 0..sub_count {
                            jobs.push(EvalJob::DeferredSub(lpt_idx));
                        }
                        jobs.push(EvalJob::Shared);
                        if slots.len() > 0 {
                            jobs.push(EvalJob::Slots);
                        }
                        let bind_chunks = bindings.chunk_plan(6);
                        for (b_start, b_end, start_bit, chunk_bits) in bind_chunks {
                            jobs.push(EvalJob::Bindings(b_start, b_end, start_bit, chunk_bits));
                        }
                        let base_reader = crate::suite::weights(&bindings.seed);
                        let n_jobs = jobs.len();
                        let next = AtomicUsize::new(0);
                        let workers = crate::multicore::current_num_threads().min(n_jobs);
                        let (slot_acc, bind_acc) = (0..workers)
                            .into_par_iter()
                            .map(|_| {
                                let mut s_acc = Gf::ZERO;
                                let mut b_acc = Gf::ZERO;
                                loop {
                                    let idx = next.fetch_add(1, Ordering::Relaxed);
                                    if idx >= n_jobs {
                                        break;
                                    }
                                    match jobs[idx] {
                                        EvalJob::DeferredSub(lpt_idx) => {
                                            s_acc += slots.deferred_eval_sub(
                                                lpt_idx,
                                                rows,
                                                columns,
                                                bindings.placement,
                                            );
                                        }
                                        EvalJob::Shared => {
                                            s_acc +=
                                                slots.shared_value_serial(rows, columns, |i| {
                                                    bindings.placement.address(i)
                                                });
                                        }
                                        EvalJob::Slots => {
                                            let mut local_sums = Vec::with_capacity(columns.len());
                                            local_sums
                                                .resize_with(columns.len(), ProductSum::default);
                                            self.layout.for_each_fragment(
                                                slots,
                                                rows,
                                                |column, coefficients, weights| {
                                                    local_sums[column]
                                                        .add_pairs(coefficients, weights);
                                                },
                                            );
                                            s_acc += fold_columns(&mut local_sums, columns);
                                        }
                                        EvalJob::Bindings(
                                            b_start,
                                            b_end,
                                            start_bit,
                                            chunk_bits,
                                        ) => {
                                            b_acc += bindings.evaluate_chunk(
                                                &base_reader,
                                                rows,
                                                columns,
                                                (b_start, b_end, start_bit, chunk_bits),
                                            );
                                        }
                                    }
                                }
                                (s_acc, b_acc)
                            })
                            .reduce(|| (Gf::ZERO, Gf::ZERO), |a, b| (a.0 + b.0, a.1 + b.1));
                        return (slot_acc * *inverse + bind_acc) * self.scale;
                    }
                    let ((non_deferred, shared), bind_val) = crate::multicore::join(
                        || {
                            crate::multicore::join(
                                || {
                                    let mut local_sums = Vec::with_capacity(columns.len());
                                    local_sums.resize_with(columns.len(), ProductSum::default);
                                    self.layout.evaluate_slots(
                                        slots,
                                        rows,
                                        columns,
                                        &mut local_sums,
                                    )
                                },
                                || {
                                    slots.shared_value(rows, columns, |i| {
                                        bindings.placement.address(i)
                                    })
                                },
                            )
                        },
                        || bindings.evaluate(rows, columns),
                    );
                    return ((non_deferred + shared) * *inverse + bind_val) * self.scale;
                }
                // Restore the slot contribution before adding independent bindings.
                let mut value = self.layout.evaluate_slots(slots, rows, columns, &mut sums);
                if let Some(bindings) = &self.layout.bindings {
                    value += slots.shared_value(rows, columns, |i| bindings.placement.address(i));
                    value += slots.deferred_value(rows, columns, bindings.placement);
                }
                value * *inverse
            }
        };
        if let Some(bindings) = &self.layout.bindings {
            if cfg!(feature = "experimental-circuit") {
                value += bindings.evaluate(rows, columns);
            } else {
                bindings.apply(|bit, coefficient| {
                    sums[bit >> row_log].add(coefficient, rows[bit & row_mask]);
                });
                value += fold_columns(&mut sums, columns);
            }
        }
        value * self.scale
    }
}

/// Evaluate the linear projection by feeding it evaluation-point weights in
/// slot order. This is the transpose identity <A^T w, x> = <w, A x>.
struct BinaryEvaluation<'a> {
    relation: &'a BinaryCircuit,
    gate_weights: GateWeights,
    product_weights: GateWeights,
    eta: Gf,
}

impl<'a> BinaryEvaluation<'a> {
    /// Without `std` a circuit has no plan, so its projection stays forward.
    #[cfg(not(feature = "std"))]
    fn deferred(
        self,
        start: usize,
        bindings: Option<BindingWeights<'a>>,
        _lazy: bool,
    ) -> (BinaryWeights<'a>, Gf) {
        let constant = self.constant();
        let weights = BinaryWeights {
            projection: BinaryProjection::Forward(self),
            layout: SlotLayout { start, bindings },
            scale: Gf::ONE,
        };
        (weights, constant)
    }

    /// Prepare the projection. A `lazy` one may leave a block for the
    /// terminal evaluation, so only [`BinaryWeights::evaluate`] can read it.
    #[cfg(feature = "std")]
    fn deferred(
        self,
        start: usize,
        bindings: Option<BindingWeights<'a>>,
        lazy: bool,
    ) -> (BinaryWeights<'a>, Gf) {
        let order = bindings.as_ref().and_then(|b| b.placement.order.as_ref());
        let weights = |projection| BinaryWeights {
            projection,
            layout: SlotLayout { start, bindings },
            scale: Gf::ONE,
        };
        let Some(plan) = self.relation.projection.as_ref() else {
            let constant = self.constant();
            return (weights(BinaryProjection::Forward(self)), constant);
        };

        // The original weights are g, l and l * (eta * g). Scaling both
        // tables by eta gives G, L and L * G, all scaled by the same eta.
        // Only the high halves change. Undo the scale on the constant here
        // and on the slot contribution at the terminal evaluation.
        // With zero eta both product coefficients already vanish, so
        // leave the gate weights unscaled and use the same index layout.
        let scale = if self.eta == Gf::ZERO {
            Gf::ONE
        } else {
            self.eta
        };
        let mut gates = self.gate_weights;
        let mut products = self.product_weights;
        if self.eta != Gf::ZERO {
            for high in gates.hi.iter_mut().chain(&mut products.hi) {
                *high *= scale;
            }
        }
        let fast = lazy && cfg!(feature = "experimental-circuit");
        let (slots, constant) = if fast {
            plan.aligned_project_fast(
                (&gates.lo, &gates.hi),
                (&products.lo, &products.hi),
                order,
                order.is_some(),
            )
        } else {
            plan.aligned_project((&gates.lo, &gates.hi), (&products.lo, &products.hi), order)
        }
        .unwrap_or_else(|| {
            if !lazy {
                plan.project(|i| gates.at(i), |i| products.at(i))
            } else if self.eta == Gf::ZERO {
                plan.project_weights(&TableWeights(&gates.lo, &gates.hi), &ZeroWeights)
            } else if cfg!(feature = "experimental-circuit") || crate::binary_field::opt_f_enabled()
            {
                plan.project_weights(
                    &TableWeights(&gates.lo, &gates.hi),
                    &TableWeights(&products.lo, &products.hi),
                )
            } else {
                plan.project(|i| gates.at(i), |i| products.at(i))
            }
        });
        let inverse = scale.inverse();
        (
            weights(BinaryProjection::Prepared { slots, inverse }),
            constant * inverse,
        )
    }

    fn constant(&self) -> Gf {
        if crate::binary_field::opt_f_enabled() {
            let [gates, left, right] = self.relation.projection_constant_indices();
            let mut total = ProductSum::default();
            // `gates` and `left` indices strictly ascend -> group by high block
            // so each item is a single XOR instead of a full GF(2^128) multiply.
            let g_mask = self.gate_weights.lo.len() - 1;
            let g_split = self.gate_weights.split;
            let mut cur_hi = usize::MAX;
            let mut block_acc = Gf::ZERO;
            for i in gates {
                let hi = i >> g_split;
                if hi != cur_hi {
                    if cur_hi != usize::MAX {
                        total.add(block_acc, self.gate_weights.hi[cur_hi]);
                    }
                    cur_hi = hi;
                    block_acc = Gf::ZERO;
                }
                block_acc += self.gate_weights.lo[i & g_mask];
            }
            if cur_hi != usize::MAX {
                total.add(block_acc, self.gate_weights.hi[cur_hi]);
            }

            let p_mask = self.product_weights.lo.len() - 1;
            let p_split = self.product_weights.split;
            let mut cur_hi = usize::MAX;
            let mut block_acc = Gf::ZERO;
            for i in left {
                let hi = i >> p_split;
                if hi != cur_hi {
                    if cur_hi != usize::MAX {
                        total.add(block_acc, self.product_weights.hi[cur_hi]);
                    }
                    cur_hi = hi;
                    block_acc = Gf::ZERO;
                }
                block_acc += self.product_weights.lo[i & p_mask];
            }
            if cur_hi != usize::MAX {
                total.add(block_acc, self.product_weights.hi[cur_hi]);
            }

            // Pull `eta` outside `right`, group by `(p_hi, g_hi)`, and batch
            // `p_lo * g_lo` via delayed-reduction SIMD `add_pairs`.
            const STRIP: usize = 64;
            let mut p_buf = [Gf::ZERO; STRIP];
            let mut g_buf = [Gf::ZERO; STRIP];
            let mut n = 0usize;
            let mut cur_pair = (usize::MAX, usize::MAX);
            let mut strip_sum = ProductSum::default();
            let mut right_total = ProductSum::default();
            let flush_pair = |cur_pair: (usize, usize),
                              n: &mut usize,
                              p_buf: &[Gf; STRIP],
                              g_buf: &[Gf; STRIP],
                              strip_sum: &mut ProductSum,
                              right_total: &mut ProductSum| {
                if *n > 0 {
                    strip_sum.add_pairs(&p_buf[..*n], &g_buf[..*n]);
                    *n = 0;
                }
                if cur_pair.0 != usize::MAX {
                    let coeff =
                        self.product_weights.hi[cur_pair.0] * self.gate_weights.hi[cur_pair.1];
                    right_total.add(core::mem::take(strip_sum).sum(), coeff);
                }
            };
            let mut push_right = |i: usize, gate: usize| {
                let pair = (i >> p_split, gate >> g_split);
                if pair != cur_pair {
                    flush_pair(
                        cur_pair,
                        &mut n,
                        &p_buf,
                        &g_buf,
                        &mut strip_sum,
                        &mut right_total,
                    );
                    cur_pair = pair;
                }
                p_buf[n] = self.product_weights.lo[i & p_mask];
                g_buf[n] = self.gate_weights.lo[gate & g_mask];
                n += 1;
                if n == STRIP {
                    strip_sum.add_pairs(&p_buf, &g_buf);
                    n = 0;
                }
            };
            if let Some(compact) = &self.relation.compact {
                let mut products = compact.product_gates().enumerate();
                for i in right {
                    let (_, gate) = products
                        .find(|&(product, _)| product == i)
                        .expect("a right-factor constant belongs to a product gate");
                    push_right(i, gate);
                }
            } else {
                for i in right {
                    let gate = self.relation.products[i] as usize;
                    push_right(i, gate);
                }
            }
            flush_pair(
                cur_pair,
                &mut n,
                &p_buf,
                &g_buf,
                &mut strip_sum,
                &mut right_total,
            );
            return total.sum() + self.eta * right_total.sum();
        }
        let [gates, left, right] = self.relation.projection_constant_indices();
        let sum = gates.fold(Gf::ZERO, |sum, i| sum + self.gate_weights.at(i));
        let sum = left.fold(sum, |sum, i| sum + self.product_weights.at(i));
        if let Some(compact) = &self.relation.compact {
            // Both index lists ascend.
            let mut products = compact.product_gates().enumerate();
            return right.fold(sum, |sum, i| {
                let (_, gate) = products
                    .find(|&(product, _)| product == i)
                    .expect("a right-factor constant belongs to a product gate");
                sum + self.product_weights.at(i) * (self.eta * self.gate_weights.at(gate))
            });
        }
        right.fold(sum, |sum, i| {
            let gate = self.relation.products[i] as usize;
            sum + self.product_weights.at(i) * (self.eta * self.gate_weights.at(gate))
        })
    }

    #[inline]
    fn evaluate_affine(&self, affine: &Affine, slots: &[Gf], derived: &[Gf]) -> Gf {
        self.relation.fold_wires(affine, Gf::ZERO, |sum, wire| {
            sum + match wire {
                Wire::Witness(i) => slots[i as usize],
                Wire::Derived(i) => derived[i as usize],
            }
        })
    }

    fn evaluate(&self, slots: &[Gf]) -> Gf {
        assert!(
            self.relation.temporary_count() == 0,
            "linear projection cannot evaluate temporary products"
        );
        let mut derived = Vec::with_capacity(self.relation.derived.len());
        for affine in &self.relation.derived {
            derived.push(self.evaluate_affine(affine, slots, &derived));
        }

        // Divide the gate traversal into contiguous ranges. Each worker
        // reads the same slot and derivation tables.
        let blocks = self
            .relation
            .gates
            .len()
            .div_ceil(self.gate_weights.lo.len());
        let workers = crate::multicore::current_num_threads();
        if workers == 1 || blocks == 0 {
            return self.evaluate_blocks(0..blocks, slots, &derived);
        }
        let batch_size = blocks.div_ceil(4 * workers);
        (0..blocks.div_ceil(batch_size))
            .into_par_iter()
            .map(|i| {
                let start = i * batch_size;
                self.evaluate_blocks(start..(start + batch_size).min(blocks), slots, &derived)
            })
            .the_best_reduce(|| Gf::ZERO, |a, b| a + b)
    }

    fn evaluate_blocks(&self, blocks: core::ops::Range<usize>, slots: &[Gf], derived: &[Gf]) -> Gf {
        let lo = &self.gate_weights.lo;
        let start = blocks.start * lo.len();
        let end = (blocks.end * lo.len()).min(self.relation.gates.len());
        let (mut product, mut gates) = self.relation.gates_in(start..end);

        let mut all = ProductSum::default();
        let mut left_sum = ProductSum::default();
        let product_lo = &self.product_weights.lo;
        let product_hi = &self.product_weights.hi;
        if crate::binary_field::opt_f_enabled() {
            const STRIP: usize = 64;
            let product_mask = product_lo.len() - 1;
            let mut g_val_buf = [Gf::ZERO; STRIP];
            let mut p_w_buf = [Gf::ZERO; STRIP];
            let mut g_w_buf = [Gf::ZERO; STRIP];
            let mut l_val_buf = [Gf::ZERO; STRIP];
            let mut r_val_buf = [Gf::ZERO; STRIP];
            for &hi in &self.gate_weights.hi[blocks] {
                let mut gate_sum = ProductSum::default();
                let mut right_sum = ProductSum::default();
                let right_high = self.eta * hi;
                let mut g_base = 0usize;
                let mut g_len = 0usize;
                let mut p_len = 0usize;
                for (&gate_lo, (gate, factors)) in lo.iter().zip(gates.by_ref()) {
                    g_val_buf[g_len] = slots[gate.output as usize]
                        + self.evaluate_affine(&gate.linear, slots, derived);
                    g_len += 1;
                    if g_len == STRIP {
                        gate_sum.add_pairs(&lo[g_base..g_base + STRIP], &g_val_buf);
                        g_base += STRIP;
                        g_len = 0;
                    }
                    if let Some([left, right]) = factors {
                        let index = product & product_mask;
                        p_w_buf[p_len] = product_lo[index];
                        g_w_buf[p_len] = gate_lo;
                        l_val_buf[p_len] = self.evaluate_affine(left, slots, derived);
                        r_val_buf[p_len] = self.evaluate_affine(right, slots, derived);
                        p_len += 1;
                        let boundary = index + 1 == product_lo.len();
                        if p_len == STRIP || boundary {
                            binary_field::eval_blocks_product_strip(
                                &mut left_sum,
                                &mut right_sum,
                                &p_w_buf[..p_len],
                                &g_w_buf[..p_len],
                                &l_val_buf[..p_len],
                                &r_val_buf[..p_len],
                            );
                            p_len = 0;
                        }
                        if boundary {
                            let high = product_hi[product >> self.product_weights.split];
                            all.add(core::mem::take(&mut left_sum).sum(), high);
                            all.add(core::mem::take(&mut right_sum).sum(), high * right_high);
                        }
                        product += 1;
                    }
                }
                if g_len > 0 {
                    gate_sum.add_pairs(&lo[g_base..g_base + g_len], &g_val_buf[..g_len]);
                }
                if p_len > 0 {
                    binary_field::eval_blocks_product_strip(
                        &mut left_sum,
                        &mut right_sum,
                        &p_w_buf[..p_len],
                        &g_w_buf[..p_len],
                        &l_val_buf[..p_len],
                        &r_val_buf[..p_len],
                    );
                }
                all.add(gate_sum.sum(), hi);
                if product & product_mask != 0 {
                    all.add(
                        right_sum.sum(),
                        product_hi[product >> self.product_weights.split] * right_high,
                    );
                }
            }
            if product & product_mask != 0 {
                all.add(
                    left_sum.sum(),
                    product_hi[product >> self.product_weights.split],
                );
            }
            return all.sum();
        }
        for &hi in &self.gate_weights.hi[blocks] {
            let mut gate_sum = ProductSum::default();
            let mut right_sum = ProductSum::default();
            let right_high = self.eta * hi;
            for (&gate_lo, (gate, factors)) in lo.iter().zip(gates.by_ref()) {
                gate_sum.add(
                    gate_lo,
                    slots[gate.output as usize]
                        + self.evaluate_affine(&gate.linear, slots, derived),
                );
                if let Some([left, right]) = factors {
                    let index = product & (product_lo.len() - 1);
                    let weight = product_lo[index];
                    left_sum.add(weight, self.evaluate_affine(left, slots, derived));
                    right_sum.add(
                        weight * gate_lo,
                        self.evaluate_affine(right, slots, derived),
                    );
                    if index + 1 == product_lo.len() {
                        let high = product_hi[product >> self.product_weights.split];
                        all.add(core::mem::take(&mut left_sum).sum(), high);
                        all.add(core::mem::take(&mut right_sum).sum(), high * right_high);
                    }
                    product += 1;
                }
            }
            all.add(gate_sum.sum(), hi);
            // A partial product block may straddle two gate blocks. Its
            // right factors use this gate block's high weight.
            if product & (product_lo.len() - 1) != 0 {
                all.add(
                    right_sum.sum(),
                    product_hi[product >> self.product_weights.split] * right_high,
                );
            }
        }
        if product & (product_lo.len() - 1) != 0 {
            all.add(
                left_sum.sum(),
                product_hi[product >> self.product_weights.split],
            );
        }
        all.sum()
    }
}

struct BindingWeights<'a> {
    placement: &'a SeparatedBinary,
    seed: [u8; 32],
}

impl<'a> BindingWeights<'a> {
    fn new(placement: &'a SeparatedBinary, transcript: &mut Blake2sTranscript) -> Self {
        // Draw independent coefficients after the witness commitment.
        transcript.absorb_slice(b"Halo2 BitZ binary cell bindings v1");
        let mut seed = [0; 32];
        transcript.fill_sampling_bytes(&mut seed);
        Self { placement, seed }
    }

    /// Compute only the public constant contribution of `BoundBits::Constant` bindings,
    /// seeking directly to constant intervals (zero BLAKE2Xs work when all bindings are cells).
    fn constant_only(&self) -> Gf {
        if !cfg!(feature = "experimental-circuit") {
            return self.apply(|_, _| {});
        }
        let mut constant = Gf::ZERO;
        let mut reader: Option<crate::suite::Reader> = None;
        let mut bit_offset = 0usize;
        let mut buf = [0u8; 256 * 16];
        for binding in &self.placement.bindings {
            if let BoundBits::Constant(value) = &binding.bits {
                let r = reader.get_or_insert_with(|| crate::suite::weights(&self.seed));
                r.set_position((bit_offset * 16) as u64);
                let mut done = 0usize;
                while done < binding.width {
                    let take = (binding.width - done).min(256);
                    r.fill(&mut buf[..take * 16]);
                    for k in 0..take {
                        let i = done + k;
                        if (value[i / 8] >> (i % 8)) & 1 != 0 {
                            constant +=
                                Gf::from_bytes(buf[k * 16..(k + 1) * 16].try_into().unwrap());
                        }
                    }
                    done += take;
                }
            }
            bit_offset += binding.width;
        }
        constant
    }

    #[cfg(feature = "multicore")]
    fn chunk_plan(&self, max_chunks: usize) -> Vec<(usize, usize, usize, usize)> {
        let bindings = &self.placement.bindings;
        if bindings.is_empty() {
            return Vec::new();
        }
        let total_bits: usize = bindings.iter().map(|b| b.width).sum();
        if total_bits < 4096 || max_chunks <= 1 {
            return vec![(0, bindings.len(), 0, total_bits)];
        }
        let target_bits = total_bits.div_ceil(max_chunks).max(1024);
        let mut chunks = Vec::with_capacity(max_chunks);
        let mut b_start = 0usize;
        let mut start_bit = 0usize;
        let mut cur_bits = 0usize;
        for (idx, b) in bindings.iter().enumerate() {
            cur_bits += b.width;
            if cur_bits >= target_bits || idx + 1 == bindings.len() {
                chunks.push((b_start, idx + 1, start_bit, cur_bits));
                start_bit += cur_bits;
                b_start = idx + 1;
                cur_bits = 0;
            }
        }
        chunks
    }

    fn evaluate_chunk(
        &self,
        base_reader: &crate::suite::Reader,
        rows: &[Gf],
        columns: &[Gf],
        (b_start, b_end, start_bit, chunk_bits): (usize, usize, usize, usize),
    ) -> Gf {
        let bindings = &self.placement.bindings;
        let row_len = rows.len();
        let row_mask = row_len - 1;
        let row_log = row_len.trailing_zeros();
        let mut reader = base_reader.clone();
        reader.set_position((start_bit * 16) as u64);
        let mut rem_bytes = chunk_bits * 16;
        let mut buf = [0u8; 4096];
        let mut pos = 0usize;
        let mut len = 0usize;
        let mut w_vals = [Gf::ZERO; 256];
        let mut sums = Vec::with_capacity(columns.len());
        sums.resize_with(columns.len(), ProductSum::default);

        for binding in &bindings[b_start..b_end] {
            let mut done = 0usize;
            while done < binding.width {
                let take = (binding.width - done).min(w_vals.len());
                for w in &mut w_vals[..take] {
                    if pos == len {
                        let fill_len = rem_bytes.min(buf.len());
                        reader.fill(&mut buf[..fill_len]);
                        rem_bytes -= fill_len;
                        pos = 0;
                        len = fill_len;
                    }
                    *w = Gf::from_bytes(buf[pos..pos + 16].try_into().unwrap());
                    pos += 16;
                }
                // Binary side: contiguous runs resolved per SlotOrder segment.
                let mut w_off = 0usize;
                self.placement.for_each_slot_address_run(
                    binding.start + done,
                    take,
                    |mut bit, mut run_len| {
                        while run_len != 0 {
                            let row = bit & row_mask;
                            let n = run_len.min(row_len - row);
                            sums[bit >> row_log]
                                .add_pairs(&w_vals[w_off..w_off + n], &rows[row..row + n]);
                            w_off += n;
                            bit += n;
                            run_len -= n;
                        }
                    },
                );
                debug_assert_eq!(w_off, take);
                // Cell side: always contiguous.
                if let BoundBits::Cell(slot) = &binding.bits {
                    let cell_take = slot.width().saturating_sub(done).min(take);
                    let mut bit = slot.bit() + done;
                    let mut c_off = 0usize;
                    let mut rem = cell_take;
                    while rem != 0 {
                        let row = bit & row_mask;
                        let n = rem.min(row_len - row);
                        sums[bit >> row_log]
                            .add_pairs(&w_vals[c_off..c_off + n], &rows[row..row + n]);
                        c_off += n;
                        bit += n;
                        rem -= n;
                    }
                }
                done += take;
            }
        }
        fold_columns(&mut sums, columns)
    }

    /// Evaluate the binding witness terms directly against `(rows, columns)` using
    /// batched `add_pairs`, segment-resolved `SlotOrder` runs, and parallel BLAKE2Xs chunks.
    fn evaluate(&self, rows: &[Gf], columns: &[Gf]) -> Gf {
        if self.placement.bindings.is_empty() {
            return Gf::ZERO;
        }
        let base_reader = crate::suite::weights(&self.seed);
        #[cfg(feature = "multicore")]
        if crate::multicore::current_num_threads() > 1 {
            let chunks = self.chunk_plan(crate::multicore::current_num_threads().min(12));
            if chunks.len() > 1 {
                return chunks
                    .into_par_iter()
                    .map(|c| self.evaluate_chunk(&base_reader, rows, columns, c))
                    .reduce(|| Gf::ZERO, |a, b| a + b);
            }
        }
        let total_bits: usize = self.placement.bindings.iter().map(|b| b.width).sum();
        self.evaluate_chunk(
            &base_reader,
            rows,
            columns,
            (0, self.placement.bindings.len(), 0, total_bits),
        )
    }

    /// Add all binding terms into column-major `rows_vecs` in parallel and return
    /// the public constant contribution of `BoundBits::Constant` bindings.
    #[cfg(feature = "experimental-circuit")]
    fn add_into_rows(&self, rows_vecs: &mut [Vec<Gf>], first_bit: usize, row_log: usize) -> Gf {
        let bindings = &self.placement.bindings;
        if bindings.is_empty() {
            return Gf::ZERO;
        }
        let row_mask = (1usize << row_log) - 1;
        let base_reader = crate::suite::weights(&self.seed);

        let gen_chunk =
            |(b_start, b_end, start_bit, chunk_bits): (usize, usize, usize, usize)| -> (Vec<(usize, Gf)>, Gf) {
                let mut reader = base_reader.clone();
                reader.set_position((start_bit * 16) as u64);
                let mut rem_bytes = chunk_bits * 16;
                let mut buf = [0u8; 4096];
                let mut pos = 0usize;
                let mut len = 0usize;
                let mut w_vals = [Gf::ZERO; 256];
                let mut updates = Vec::with_capacity(chunk_bits * 2);
                let mut constant = Gf::ZERO;
                for binding in &bindings[b_start..b_end] {
                    let mut done = 0usize;
                    while done < binding.width {
                        let take = (binding.width - done).min(w_vals.len());
                        for w in &mut w_vals[..take] {
                            if pos == len {
                                let fill_len = rem_bytes.min(buf.len());
                                reader.fill(&mut buf[..fill_len]);
                                rem_bytes -= fill_len;
                                pos = 0;
                                len = fill_len;
                            }
                            *w = Gf::from_bytes(buf[pos..pos + 16].try_into().unwrap());
                            pos += 16;
                        }
                        let mut w_off = 0usize;
                        self.placement.for_each_slot_address_run(
                            binding.start + done,
                            take,
                            |bit, run_len| {
                                for k in 0..run_len {
                                    updates.push((bit + k, w_vals[w_off + k]));
                                }
                                w_off += run_len;
                            },
                        );
                        match &binding.bits {
                            BoundBits::Cell(slot) => {
                                let cell_take = slot.width().saturating_sub(done).min(take);
                                for (k, &w) in w_vals[..cell_take].iter().enumerate() {
                                    updates.push((slot.bit() + done + k, w));
                                }
                            }
                            BoundBits::Constant(value) => {
                                for (k, &w) in w_vals[..take].iter().enumerate() {
                                    let i = done + k;
                                    if (value[i / 8] >> (i % 8)) & 1 != 0 {
                                        constant += w;
                                    }
                                }
                            }
                        }
                        done += take;
                    }
                }
                (updates, constant)
            };

        #[cfg(feature = "multicore")]
        let chunks_out: Vec<(Vec<(usize, Gf)>, Gf)> = if crate::multicore::current_num_threads() > 1
        {
            let plan = self.chunk_plan(crate::multicore::current_num_threads().min(12));
            if plan.len() > 1 {
                plan.into_par_iter().map(gen_chunk).collect()
            } else {
                vec![gen_chunk(plan[0])]
            }
        } else {
            let total_bits: usize = bindings.iter().map(|b| b.width).sum();
            vec![gen_chunk((0, bindings.len(), 0, total_bits))]
        };
        #[cfg(not(feature = "multicore"))]
        let chunks_out: Vec<(Vec<(usize, Gf)>, Gf)> = {
            let total_bits: usize = bindings.iter().map(|b| b.width).sum();
            vec![gen_chunk((0, bindings.len(), 0, total_bits))]
        };

        let mut constant = Gf::ZERO;
        let mut by_col: Vec<Vec<(usize, Gf)>> = vec![Vec::new(); rows_vecs.len()];
        for (updates, c) in chunks_out {
            constant += c;
            for (bit, w) in updates {
                let rel = bit - first_bit;
                by_col[rel >> row_log].push((rel & row_mask, w));
            }
        }
        #[cfg(feature = "multicore")]
        if crate::multicore::current_num_threads() > 1 {
            rows_vecs
                .par_iter_mut()
                .zip(&by_col)
                .for_each(|(col_rows, updates)| {
                    for &(row, w) in updates {
                        col_rows[row] += w;
                    }
                });
            return constant;
        }
        for (col_rows, updates) in rows_vecs.iter_mut().zip(&by_col) {
            for &(row, w) in updates {
                col_rows[row] += w;
            }
        }
        constant
    }

    /// Add the witness terms of the bitwise equalities and return their public
    /// constant contribution to the target.
    fn apply(&self, mut add_bit: impl FnMut(usize, Gf)) -> Gf {
        let mut constant = Gf::ZERO;
        let mut weights = crate::suite::weights(&self.seed);
        if crate::hash_opt::enabled() {
            let mut rem_bytes: usize = self.placement.bindings.iter().map(|b| b.width * 16).sum();
            let mut buf = [0u8; 256]; // 16 weights = 8 BLAKE2Xs blocks per AVX2 batch
            let mut pos = 0usize;
            let mut len = 0usize;
            for binding in &self.placement.bindings {
                for i in 0..binding.width {
                    if pos == len {
                        let take = rem_bytes.min(buf.len());
                        weights.fill(&mut buf[..take]);
                        rem_bytes -= take;
                        pos = 0;
                        len = take;
                    }
                    let weight = Gf::from_bytes(buf[pos..pos + 16].try_into().unwrap());
                    pos += 16;
                    add_bit(self.placement.address(binding.start + i), weight);
                    match &binding.bits {
                        BoundBits::Cell(slot) if i < slot.width() => {
                            add_bit(slot.bit() + i, weight)
                        }
                        BoundBits::Constant(value) if value[i / 8] >> (i % 8) & 1 != 0 => {
                            constant += weight;
                        }
                        _ => {}
                    }
                }
            }
            return constant;
        }
        for binding in &self.placement.bindings {
            for i in 0..binding.width {
                let mut weight = [0; 16];
                weights.fill(&mut weight);
                let weight = Gf::from_bytes(weight);
                add_bit(self.placement.address(binding.start + i), weight);
                match &binding.bits {
                    BoundBits::Cell(slot) if i < slot.width() => add_bit(slot.bit() + i, weight),
                    BoundBits::Constant(value) if value[i / 8] >> (i % 8) & 1 != 0 => {
                        constant += weight;
                    }
                    _ => {}
                }
            }
        }
        constant
    }
}

/// The binary projection kept as the circuit and its weights. Each pass
/// regenerates the slot coefficients with a reverse walk.
pub(crate) struct StreamedProjection<'a> {
    evaluation: BinaryEvaluation<'a>,
    placement: &'a SeparatedBinary,
    bindings: BindingWeights<'a>,
    scale: Gf,
}

impl StreamedProjection<'_> {
    pub(crate) fn scale(&mut self, scalar: Gf) {
        self.scale *= scalar;
    }

    /// Visit the scaled weight of every packed address the projection
    /// touches. An address can be visited more than once. Fails if the walk
    /// can't read a schedule frame, after it has visited some addresses.
    pub(crate) fn for_each(&self, mut visit: impl FnMut(usize, Gf)) -> Result<(), &'static str> {
        const DERIVED: u32 = 1 << 31;
        let relation = self.evaluation.relation;
        let weights = &self.evaluation.gate_weights;
        let products = &self.evaluation.product_weights;
        let eta = self.evaluation.eta;
        let scale = self.scale;
        let mut emit = |slot: u32, weight: Gf| {
            if weight != Gf::ZERO {
                visit(self.placement.address(slot as usize), weight * scale);
            }
        };
        // Only a device key streams the projection, and its schedule is compact.
        let compact = relation
            .compact
            .as_ref()
            .expect("a device key's schedule is compact");
        let mut live = crate::lowmem::LiveMap::new(compact.live_peak);
        {
            use crate::lowmem::compact::{DERIVED as TAG, Step};
            debug_assert_eq!(TAG, DERIVED);
            let add = |live: &mut crate::lowmem::LiveMap, wires: &[u32], weight: Gf| {
                for &wire in wires {
                    live.add(wire, weight);
                }
            };
            compact.for_each_backward(|steps, step| match step {
                Step::Gate {
                    index,
                    output,
                    linear,
                    factors,
                } => {
                    let weight = weights.at(index as usize);
                    emit(output, live.take(output) + weight);
                    add(&mut live, steps.wires(linear), weight);
                    if let Some((product, left, right)) = factors {
                        let product_weight = products.at(product as usize);
                        add(&mut live, steps.wires(left), product_weight);
                        add(
                            &mut live,
                            steps.wires(right),
                            product_weight * (eta * weight),
                        );
                    }
                }
                Step::Derived { index, form } => {
                    let weight = live.take(index | DERIVED);
                    if weight != Gf::ZERO {
                        add(&mut live, steps.wires(form), weight);
                    }
                }
                Step::Addition {
                    output,
                    width,
                    carry_width,
                    ..
                } => {
                    for slot in output..output + width + carry_width {
                        emit(slot, live.take(slot));
                    }
                }
            })?;
        }
        live.drain(|key, weight| {
            debug_assert_eq!(key & DERIVED, 0, "derived wires are defined in the walk");
            emit(key, weight);
        });
        self.bindings
            .apply(|bit, weight| visit(bit, weight * scale));
        Ok(())
    }
}

struct Projection {
    rows: Vec<Vec<Gf>>,
    row_log: usize,
    first_bit: usize,
}

impl Projection {
    /// Zero weights for the packed `columns`.
    fn new(shape: &Shape, columns: core::ops::Range<usize>) -> Self {
        let rows = shape.rows();
        Self {
            first_bit: columns.start * rows,
            rows: columns.map(|_| vec![Gf::ZERO; rows]).collect(),
            row_log: shape.log_rows(),
        }
    }

    /// Move the row buffers into the factored opening without copying them.
    fn into_claim<'a>(
        self,
        shape: &Shape,
        columns: core::ops::Range<usize>,
        target: Gf,
    ) -> Option<SumClaimGf<'a>> {
        let mut terms = Vec::with_capacity(self.rows.len());
        for (column, row_weights) in columns.zip(self.rows) {
            let mut column_weights = vec![Gf::ZERO; shape.columns()];
            *column_weights.get_mut(column)? = Gf::ONE;
            terms.push((row_weights, column_weights));
        }
        SumClaimGf::new(*shape, terms, target)
    }

    fn copy_run(&mut self, bit: usize, mut coefficients: &[Gf]) {
        let mut i = bit - self.first_bit;
        let rows = 1 << self.row_log;
        while !coefficients.is_empty() {
            let row = i & (rows - 1);
            let len = coefficients.len().min(rows - row);
            self.rows[i >> self.row_log][row..row + len].copy_from_slice(&coefficients[..len]);
            i += len;
            coefficients = &coefficients[len..];
        }
    }

    fn add_bit(&mut self, bit: usize, coefficient: Gf) {
        let i = bit - self.first_bit;
        let column = i >> self.row_log;
        let row = i & ((1 << self.row_log) - 1);
        self.rows[column][row] += coefficient;
    }
}

fn accumulate(
    relation: &BinaryCircuit,
    coefficients: &mut [Gf],
    derived: &mut [Gf],
    affine: &Affine,
    weight: Gf,
) -> Gf {
    relation.fold_wires(affine, (), |(), wire| match wire {
        Wire::Witness(slot) => coefficients[slot as usize] += weight,
        Wire::Derived(index) => derived[index as usize] += weight,
    });
    if affine.constant() { weight } else { Gf::ZERO }
}

fn projection_columns(
    start: usize,
    bits: usize,
    shape: &Shape,
    placement: Option<&SeparatedBinary>,
) -> Option<core::ops::Range<usize>> {
    let rows = shape.rows();
    let (first, end) = placement.map_or((start, start.checked_add(bits)?), |placement| {
        (placement.projection_start, placement.end)
    });
    if end > (1usize << shape.log_bits()) {
        return None;
    }
    Some(first / rows..end.div_ceil(rows))
}

// Gate contributions are identical before substituting linear or layered definitions.
fn gate_coefficients(
    relation: &BinaryCircuit,
    weights: &GateWeights,
    product_weights: &GateWeights,
    eta: Gf,
) -> (Vec<Gf>, Vec<Gf>, Gf) {
    let mut target = Gf::ZERO;
    // Sum contributions to each circuit slot before projecting the slots
    // to packed addresses. Multiple forms often reference the same slot.
    let mut binary_coefficients = vec![Gf::ZERO; relation.bits];
    let mut derived = vec![Gf::ZERO; relation.derived.len()];
    if crate::binary_field::opt_f_enabled() {
        const STRIP: usize = 64;
        let g_mask = weights.lo.len() - 1;
        let g_split = weights.split;
        let p_mask = product_weights.lo.len() - 1;
        let p_split = product_weights.split;
        let mut g_lo_buf = [Gf::ZERO; STRIP];
        let mut g_hi_buf = [Gf::ZERO; STRIP];
        let mut g_w_buf = [Gf::ZERO; STRIP];
        let mut p_lo_buf = [Gf::ZERO; STRIP];
        let mut p_hi_buf = [Gf::ZERO; STRIP];
        let mut p_w_buf = [Gf::ZERO; STRIP];
        let mut pg_w_buf = [Gf::ZERO; STRIP];
        let mut r_w_buf = [Gf::ZERO; STRIP];
        type GateItem<'a> = (
            &'a crate::circuit::binary_circuit::Gate,
            Option<&'a [Affine; 2]>,
        );
        let mut items: [Option<GateItem<'_>>; STRIP] = [None; STRIP];
        let mut n = 0usize;
        let mut m = 0usize;
        let mut p_gate_idx = [0usize; STRIP];
        let mut product = 0usize;

        #[allow(clippy::too_many_arguments)]
        let flush = |n: &mut usize,
                     m: &mut usize,
                     items: &[Option<GateItem<'_>>; STRIP],
                     g_lo_buf: &[Gf; STRIP],
                     g_hi_buf: &[Gf; STRIP],
                     g_w_buf: &mut [Gf; STRIP],
                     p_lo_buf: &[Gf; STRIP],
                     p_hi_buf: &[Gf; STRIP],
                     p_w_buf: &mut [Gf; STRIP],
                     pg_w_buf: &mut [Gf; STRIP],
                     r_w_buf: &mut [Gf; STRIP],
                     p_gate_idx: &[usize; STRIP],
                     binary_coefficients: &mut [Gf],
                     derived: &mut [Gf],
                     target: &mut Gf| {
            let gn = *n;
            let pm = *m;
            if gn == 0 {
                return;
            }
            binary_field::mul_slices(&g_lo_buf[..gn], &g_hi_buf[..gn], &mut g_w_buf[..gn]);
            if pm > 0 {
                binary_field::mul_slices(&p_lo_buf[..pm], &p_hi_buf[..pm], &mut p_w_buf[..pm]);
                for pk in 0..pm {
                    pg_w_buf[pk] = g_w_buf[p_gate_idx[pk]];
                }
                binary_field::mul_slices(&p_w_buf[..pm], &pg_w_buf[..pm], &mut r_w_buf[..pm]);
                binary_field::mul_scalar_in_place(&mut r_w_buf[..pm], eta);
            }
            let mut pk = 0usize;
            for k in 0..gn {
                let (gate, factors) = items[k].unwrap();
                let weight = g_w_buf[k];
                binary_coefficients[gate.output as usize] += weight;
                *target += accumulate(relation, binary_coefficients, derived, &gate.linear, weight);
                if let Some([left, right]) = factors {
                    *target +=
                        accumulate(relation, binary_coefficients, derived, left, p_w_buf[pk]);
                    *target +=
                        accumulate(relation, binary_coefficients, derived, right, r_w_buf[pk]);
                    pk += 1;
                }
            }
            *n = 0;
            *m = 0;
        };

        for (i, (gate, factors)) in relation.gates_with_products().enumerate() {
            let gi = i;
            g_lo_buf[n] = weights.lo[gi & g_mask];
            g_hi_buf[n] = weights.hi[gi >> g_split];
            items[n] = Some((gate, factors));
            if factors.is_some() {
                debug_assert_eq!(relation.products[product] as usize, i);
                let pi = product;
                p_lo_buf[m] = product_weights.lo[pi & p_mask];
                p_hi_buf[m] = product_weights.hi[pi >> p_split];
                p_gate_idx[m] = n;
                m += 1;
                product += 1;
            }
            n += 1;
            if n == STRIP {
                flush(
                    &mut n,
                    &mut m,
                    &items,
                    &g_lo_buf,
                    &g_hi_buf,
                    &mut g_w_buf,
                    &p_lo_buf,
                    &p_hi_buf,
                    &mut p_w_buf,
                    &mut pg_w_buf,
                    &mut r_w_buf,
                    &p_gate_idx,
                    &mut binary_coefficients,
                    &mut derived,
                    &mut target,
                );
            }
        }
        flush(
            &mut n,
            &mut m,
            &items,
            &g_lo_buf,
            &g_hi_buf,
            &mut g_w_buf,
            &p_lo_buf,
            &p_hi_buf,
            &mut p_w_buf,
            &mut pg_w_buf,
            &mut r_w_buf,
            &p_gate_idx,
            &mut binary_coefficients,
            &mut derived,
            &mut target,
        );
        return (binary_coefficients, derived, target);
    }
    let mut product = 0;
    for (i, (gate, factors)) in relation.gates_with_products().enumerate() {
        let weight = weights.at(i);
        binary_coefficients[gate.output as usize] += weight;
        target += accumulate(
            relation,
            &mut binary_coefficients,
            &mut derived,
            &gate.linear,
            weight,
        );
        if let Some([left, right]) = factors {
            debug_assert_eq!(relation.products[product] as usize, i);
            let product_weight = product_weights.at(product);
            target += accumulate(
                relation,
                &mut binary_coefficients,
                &mut derived,
                left,
                product_weight,
            );
            target += accumulate(
                relation,
                &mut binary_coefficients,
                &mut derived,
                right,
                product_weight * (eta * weight),
            );
            product += 1;
        }
    }
    (binary_coefficients, derived, target)
}

fn dense_claim<'a>(
    start: usize,
    shape: &Shape,
    columns: core::ops::Range<usize>,
    bindings: Option<BindingWeights<'a>>,
    binary_coefficients: Vec<Gf>,
    mut target: Gf,
) -> Option<SumClaimGf<'a>> {
    let layout = SlotLayout { start, bindings };
    let mut coefficients = Projection::new(shape, columns.clone());
    layout.for_each_run(
        binary_coefficients.len(),
        core::iter::once(binary_coefficients.as_slice()),
        |bit, run| coefficients.copy_run(bit, run),
    );
    drop(binary_coefficients);
    if let Some(bindings) = layout.bindings {
        target += bindings.apply(|bit, weight| coefficients.add_bit(bit, weight));
    }
    coefficients.into_claim(shape, columns, target)
}

#[allow(clippy::too_many_arguments)]
fn project<'a>(
    relation: &'a BinaryCircuit,
    start: usize,
    shape: &Shape,
    weights: &GateWeights,
    point: &[Gf],
    eta: Gf,
    mut target: Gf,
    verifier: bool,
    separated: Option<(&'a SeparatedBinary, &mut Blake2sTranscript)>,
) -> Option<SumClaimGf<'a>> {
    // This path substitutes only affine definitions.
    if relation.temporary_count() != 0 {
        return None;
    }
    let placement = separated.as_ref().map(|&(placement, _)| placement);
    let columns = projection_columns(start, relation.bits, shape, placement)?;
    let mut product_weights = GateWeights::factored(point);
    // Both product projections use eta times the product equality weight.
    for weight in &mut product_weights.hi {
        *weight *= eta;
    }
    let bindings =
        separated.map(|(placement, transcript)| BindingWeights::new(placement, transcript));
    // The prover writes an aligned projection straight into the opening's
    // rows. Any other plan takes the prepared projection below.
    #[cfg(feature = "experimental-circuit")]
    if !verifier
        && let Some(plan) = relation.projection.as_ref()
        && plan.is_aligned()
        && let Some(b) = &bindings
    {
        let scale = if eta == Gf::ZERO { Gf::ONE } else { eta };
        let mut scaled_gates = weights.clone();
        let mut scaled_products = product_weights.clone();
        if eta != Gf::ZERO {
            for high in scaled_gates.hi.iter_mut().chain(&mut scaled_products.hi) {
                *high *= scale;
            }
        }
        let inverse = scale.inverse();
        if let Some((mut rows_vecs, constant)) = plan.aligned_project_into_rows(
            (&scaled_gates.lo, &scaled_gates.hi),
            (&scaled_products.lo, &scaled_products.hi),
            inverse,
            b.placement,
            columns.clone(),
            shape.log_rows(),
        ) {
            let bind_const = b.add_into_rows(
                &mut rows_vecs,
                columns.start * shape.rows(),
                shape.log_rows(),
            );
            let mut terms = Vec::with_capacity(rows_vecs.len());
            for (column, row_weights) in columns.zip(rows_vecs) {
                let mut column_weights = vec![Gf::ZERO; shape.columns()];
                *column_weights.get_mut(column)? = Gf::ONE;
                terms.push((row_weights, column_weights));
            }
            return SumClaimGf::new(*shape, terms, target + constant + bind_const);
        }
    }
    #[cfg(feature = "std")]
    let planned = relation.projection.is_some();
    #[cfg(not(feature = "std"))]
    let planned = false;
    if verifier || planned {
        let evaluation = BinaryEvaluation {
            relation,
            gate_weights: weights.clone(),
            product_weights,
            eta,
        };
        let (binary, constant) = evaluation.deferred(start, bindings, verifier);
        target += constant;
        if let Some(bindings) = &binary.layout.bindings {
            target += bindings.constant_only();
        }
        return Some(SumClaimGf::deferred(binary, target));
    }

    if crate::lowmem::active() {
        let placement = placement?;
        let bindings = bindings?;
        let evaluation = BinaryEvaluation {
            relation,
            gate_weights: weights.clone(),
            product_weights,
            eta,
        };
        target += evaluation.constant();
        target += bindings.constant_only();
        return Some(SumClaimGf::streamed(
            StreamedProjection {
                evaluation,
                placement,
                bindings,
                scale: Gf::ONE,
            },
            target,
        ));
    }

    let (mut binary_coefficients, mut derived, constant) =
        gate_coefficients(relation, weights, &product_weights, eta);
    target += constant;
    // Substitute each derived definition once in reverse construction order.
    for (i, affine) in relation.derived.iter().enumerate().rev() {
        let weight = derived[i];
        target += accumulate(
            relation,
            &mut binary_coefficients,
            &mut derived,
            affine,
            weight,
        );
    }
    drop(derived);

    dense_claim(start, shape, columns, bindings, binary_coefficients, target)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AlignedProjection, BinaryCircuitBuilder};

    #[test]
    fn slot_layout_places_every_coefficient() {
        let blocks = [[Gf::ONE; 2], [Gf::ZERO; 2]];
        let layout = SlotLayout {
            start: 5,
            bindings: None,
        };
        let mut visited = vec![];
        layout.for_each_run(4, blocks.iter().map(|b| &b[..]), |bit, w| {
            visited.push((bit, w.len()))
        });
        assert_eq!(visited, [(5, 2), (7, 2)]);
    }

    #[test]
    #[should_panic(expected = "binary slot layout left coefficients unplaced")]
    fn slot_layout_refuses_unplaced_coefficients() {
        let block = [Gf::ONE; 3];
        let layout = SlotLayout {
            start: 0,
            bindings: None,
        };
        layout.for_each_run(2, [&block[..]].into_iter(), |_, _| {});
    }

    // Traverse the original circuit directly, independent of the compiled
    // plan's instruction encoding, rescaling and block layout.
    fn transpose(evaluation: &BinaryEvaluation<'_>) -> (Vec<Gf>, Gf) {
        let relation = evaluation.relation;
        // A full table of derived weights, unlike the prover's window.
        let accumulate = |relation: &BinaryCircuit,
                          slots: &mut [Gf],
                          derived: &mut [Gf],
                          affine: &Affine,
                          weight: Gf| {
            relation.fold_wires(affine, (), |(), wire| match wire {
                Wire::Witness(slot) => slots[slot as usize] += weight,
                Wire::Derived(index) => derived[index as usize] += weight,
            });
            if affine.constant() { weight } else { Gf::ZERO }
        };
        let gate_weights = &evaluation.gate_weights;
        let product_weights = &evaluation.product_weights;
        let eta = evaluation.eta;
        let mut slots = vec![Gf::ZERO; relation.bits];
        let mut derived = vec![Gf::ZERO; relation.derived.len()];
        let mut constant = Gf::ZERO;
        let mut product = 0;
        for (i, (gate, factors)) in relation.gates_with_products().enumerate() {
            let weight = gate_weights.at(i);
            slots[gate.output as usize] += weight;
            constant += accumulate(relation, &mut slots, &mut derived, &gate.linear, weight);
            if let Some([left, right]) = factors {
                let product_weight = product_weights.at(product);
                constant += accumulate(relation, &mut slots, &mut derived, left, product_weight);
                constant += accumulate(
                    relation,
                    &mut slots,
                    &mut derived,
                    right,
                    product_weight * (eta * weight),
                );
                product += 1;
            }
        }
        for (i, affine) in relation.derived.iter().enumerate().rev() {
            let weight = derived[i];
            constant += accumulate(relation, &mut slots, &mut derived, affine, weight);
        }

        (slots, constant)
    }

    #[test]
    fn prepared_coefficients_match_transpose_on_seeded_circuits() {
        use crate::{BinaryWire, binary_field::dot};
        use proptest::{
            prelude::Rng,
            test_runner::{RngAlgorithm, TestRng},
        };

        for seed in 0..=u8::MAX {
            let mut rng = TestRng::from_seed(RngAlgorithm::ChaCha, &[seed; 32]);
            let mut builder = BinaryCircuitBuilder::new();
            let mut wires: Vec<_> = (0..rng.gen_range(2..=8))
                .map(|_| builder.input().unwrap())
                .collect();
            builder.projection_boundary();
            // Include large dependency graphs with hundreds of uneven
            // blocks as well as the small and empty cases.
            let count = if (1..=4).contains(&seed) {
                rng.gen_range(1536..=2048)
            } else {
                rng.gen_range(0..=96)
            };
            for _ in 0..count {
                let mut pick = || wires[rng.gen_range(0..wires.len())].clone();
                let (a, b, c) = (pick(), pick(), pick());
                let mixed = a
                    .clone()
                    .xor(&b)
                    .unwrap()
                    .xor(&BinaryWire::constant(rng.r#gen()))
                    .unwrap();
                let d = builder.derive(mixed).unwrap();
                if rng.gen_bool(0.25) {
                    builder.projection_boundary();
                }
                let factors = match rng.gen_range(0..3) {
                    0 => None,
                    1 => Some([d.clone(), c]),
                    _ => Some([a.clone().xor(&b).unwrap(), a.clone().xor(&c).unwrap()]),
                };
                let out = builder.assign(a, factors).unwrap();
                wires.extend([d, out]);
                if rng.gen_bool(0.25) {
                    builder.projection_boundary();
                }
            }
            let circuit = builder.build().unwrap();
            let eta = match seed % 8 {
                0 => Gf::ZERO,
                1 => Gf::ONE,
                _ => Gf::from_bits(rng.r#gen()),
            };
            let mut coordinates = |n| {
                (0..n)
                    .map(|_| Gf::from_bits(rng.r#gen()))
                    .collect::<Vec<_>>()
            };
            let product_point = coordinates(arity(circuit.product_count()));
            let gate_point = coordinates(arity(circuit.gate_count()));
            let evaluation = |relation| {
                let mut product_weights = GateWeights::factored(&product_point);
                for high in &mut product_weights.hi {
                    *high *= eta;
                }
                BinaryEvaluation {
                    relation,
                    gate_weights: GateWeights::factored(&gate_point),
                    product_weights,
                    eta,
                }
            };
            let tables = circuit.expand();
            let (expected, constant) = transpose(&evaluation(&tables));
            let rows = eq_table(&coordinates(4));
            let cols = eq_table(&coordinates(if count > 96 { 8 } else { 3 }));
            let start = rng.gen_range(0..rows.len());
            let point: Vec<_> = (start..start + circuit.bits)
                .map(|i| rows[i % rows.len()] * cols[i / rows.len()])
                .collect();
            let value = dot(&expected, &point);
            let forward = evaluation(&tables);
            assert_eq!(forward.evaluate(&point), value, "seed {seed}");
            let (mut binary, projected) = evaluation(&circuit).deferred(start, None, true);
            assert_eq!(constant, projected, "seed {seed}");
            let BinaryProjection::Prepared { slots, inverse } = &binary.projection else {
                panic!("a circuit with blocks projects through them");
            };
            let actual: Vec<_> = slots.ordered().flatten().map(|&v| v * *inverse).collect();
            assert_eq!(actual, expected, "seed {seed}");
            let scale = Gf::from_bits(rng.r#gen());
            binary.scale(scale);
            assert_eq!(binary.evaluate(&rows, &cols), value * scale, "seed {seed}");
        }
    }

    #[test]
    fn layered_coefficients_match_dense_transpose_on_seeded_circuits() {
        use crate::BinaryWire;
        use proptest::{
            prelude::Rng,
            test_runner::{RngAlgorithm, TestRng},
        };

        for seed in 0..12u8 {
            let mut rng = TestRng::from_seed(RngAlgorithm::ChaCha, &[seed; 32]);
            let mut builder = BinaryCircuitBuilder::new().require_aligned_projection();
            let mut x = builder.input().unwrap();
            let y = builder.input().unwrap();
            let flags: Vec<bool> = (0..65).map(|_| rng.r#gen()).collect();
            // Odd seeds form a group of sixteen lanes.
            let blocks = if seed % 2 == 0 { 10 } else { 18 };
            let mut last = None;
            for _ in 0..blocks {
                builder.projection_boundary();
                for &flag in &flags {
                    let l = x.clone().xor(&BinaryWire::constant(flag)).unwrap();
                    // One factor is a derived wire. The other is a constant
                    // on some lanes.
                    let d = builder.derive(x.clone().xor(&y).unwrap()).unwrap();
                    let right = if flag {
                        y.clone()
                    } else {
                        BinaryWire::constant(true)
                    };
                    let a = builder.transient(l, [d, right]).unwrap();
                    // The gate reads the temporary in its affine part, as
                    // its left factor and, through a second derived wire, in
                    // its right factor. Each use has its own lane scale.
                    let e = builder.derive(a.clone().xor(&x).unwrap()).unwrap();
                    x = builder.assign(a.clone(), Some([a.clone(), e])).unwrap();
                    last = Some(a);
                }
            }
            // Reading the final temporary across a boundary keeps its block
            // out of the group.
            builder.projection_boundary();
            builder.assign(last.unwrap(), None).unwrap();
            let c = builder.build().unwrap();
            assert_eq!(
                c.aligned_projection().unwrap().grouped_blocks,
                if seed % 2 == 0 { 8 } else { 16 }
            );
            let plan = c.projection.as_ref().unwrap();
            let eta = match seed % 3 {
                0 => Gf::ZERO,
                1 => Gf::ONE,
                _ => Gf::from_bits(rng.r#gen()),
            };
            let rho = if seed < 3 {
                Gf::ZERO
            } else {
                Gf::from_bits(rng.r#gen())
            };
            let mut table = |n| {
                let point: Vec<_> = (0..arity(n)).map(|_| Gf::from_bits(rng.r#gen())).collect();
                GateWeights::factored(&point)
            };
            let tables = c.expand();
            let mut g = table(tables.gates.len());
            let mut l = table(tables.products.len());
            let q = table(tables.hidden.len());
            for high in &mut l.hi {
                *high *= eta;
            }
            // The tables keep the order of construction.
            let orders = plan.permutations();
            let [table_g, table_l, table_q] = [(&g, 0), (&l, 1), (&q, 2)].map(|(weights, i)| {
                let hi = orders[i].iter().map(|&i| weights.at(i as usize)).collect();
                GateWeights {
                    lo: vec![Gf::ONE],
                    hi,
                    split: 0,
                }
            });
            let (mut slots, mut derived, mut constant) =
                gate_coefficients(&tables, &table_g, &table_l, eta);
            // Substitute every definition once, last first. A single layer
            // of temporaries needs no level program in this order.
            let mut temporaries = vec![Gf::ZERO; tables.hidden.len()];
            let mut node = tables.hidden.len();
            for idx in (0..tables.derived.len()).rev() {
                let w = derived[idx];
                let form = &tables.derived[idx];
                constant += accumulate(&tables, &mut slots, &mut derived, form, w);
                if node > 0 && tables.hidden[node - 1].derived_index as usize == idx {
                    node -= 1;
                    temporaries[node] = w;
                    let [left, right] = &tables.hidden[node].factors;
                    let at = table_q.at(node) * rho;
                    constant += accumulate(&tables, &mut slots, &mut derived, left, at);
                    constant += accumulate(&tables, &mut slots, &mut derived, right, at * rho * w);
                }
            }
            assert_eq!(node, 0);
            let scale = if eta == Gf::ZERO { Gf::ONE } else { eta };
            for high in g.hi.iter_mut().chain(&mut l.hi) {
                *high *= scale;
            }
            let gates = (&g.lo[..], &g.hi[..]);
            let products = (&l.lo[..], &l.hi[..]);
            assert!(plan.aligned_project(gates, products, None).is_none());
            let weights = plan.temporary_weights(gates, products).unwrap();
            for (&i, expected) in orders[2].iter().zip(temporaries) {
                assert_eq!(weights[i as usize], expected * scale, "seed {seed}");
            }
            let (actual, offset) = plan
                .layer_project(
                    gates,
                    products,
                    None,
                    Some((&q.lo, &q.hi, scale * rho, rho * rho)),
                )
                .unwrap();
            assert_eq!(offset, constant * scale, "seed {seed}");
            let actual: Vec<_> = actual.ordered().flatten().copied().collect();
            assert_eq!(actual.len(), slots.len());
            for (i, (&value, expected)) in actual.iter().zip(slots).enumerate() {
                assert_eq!(value, expected * scale, "seed {seed}, slot {i}");
            }
        }
    }

    #[test]
    fn forward_evaluation_matches_transposed_projection() {
        use crate::{BinaryWire, binary_field::dot};

        let mut builder = BinaryCircuitBuilder::new();
        let seed = builder.input().unwrap();
        let mut tail = builder.input().unwrap();
        let mut previous = seed.clone();
        for i in 0..71 {
            let mixed = builder.xor(&tail, &previous).unwrap();
            let mixed = builder
                .xor(&mixed, &BinaryWire::constant(i % 3 == 0))
                .unwrap();
            let derived = builder.derive(mixed).unwrap();
            let linear = builder.xor(&derived, &seed).unwrap();
            let factors = (i % 5 != 0).then(|| [derived.clone(), tail.clone()]);
            tail = builder.assign(linear, factors).unwrap();
            previous = derived;
        }
        let relation = builder.build().unwrap();
        let gate_weights = GateWeights::factored(
            &(0..arity(relation.gates.len()))
                .map(|i| Gf::from_bits(7 + 19 * i as u128))
                .collect::<Vec<_>>(),
        );
        let mut product_weights = GateWeights::factored(
            &(0..arity(relation.products.len()))
                .map(|i| Gf::from_bits(3 + 31 * i as u128))
                .collect::<Vec<_>>(),
        );
        let eta = Gf::from_bits(13);
        for high in &mut product_weights.hi {
            *high *= eta;
        }
        let evaluation = BinaryEvaluation {
            relation: &relation,
            gate_weights,
            product_weights,
            eta,
        };
        let (slots, constant) = transpose(&evaluation);
        assert_eq!(evaluation.constant(), constant);
        let point: Vec<_> = (0..relation.bits)
            .map(|i| Gf::from_bits((77 * i as u128 + 2) ^ (1 << (i % 128))))
            .collect();
        assert_eq!(evaluation.evaluate(&point), dot(&slots, &point));
    }

    /// A chain of `blocks` identical blocks of 65 products each, optionally
    /// ending each block with a word addition over its own outputs.
    fn repeated_blocks(
        configure: impl FnOnce(BinaryCircuitBuilder) -> BinaryCircuitBuilder,
        blocks: usize,
        words: bool,
    ) -> BinaryCircuit {
        use crate::BinaryWire;
        let mut b = configure(BinaryCircuitBuilder::new());
        let mut x = b.input().unwrap();
        let y = b.input().unwrap();
        b.projection_boundary();
        for _ in 0..blocks {
            let mut outputs = Vec::new();
            for _ in 0..65 {
                let left = b
                    .derive(x.clone().xor(&BinaryWire::constant(true)).unwrap())
                    .unwrap();
                x = b.assign(x, Some([left, y.clone()])).unwrap();
                outputs.push(x.clone());
            }
            if words {
                let word = |at: usize| std::array::from_fn::<_, 32, _>(|i| outputs[at + i].clone());
                b.add_words(&[&word(0), &word(32)]).unwrap();
            }
            b.projection_boundary();
        }
        b.assign(x, None).unwrap();
        b.build().unwrap()
    }

    /// Compile with a separated binary witness of `rows` packed rows, or
    /// without one when `rows` is `None`.
    fn compile_blocks(
        binary: BinaryCircuit,
        rows: Option<usize>,
    ) -> Result<crate::circuit::relation::Relation, String> {
        use crate::{InstanceShape, circuit::relation::Relation};
        use halo2_proofs::plonk::{ConstraintSystem, backend::Assembly};
        let mut cs = ConstraintSystem::<pasta_curves::pallas::Base>::default();
        cs.advice_column();
        let data = Assembly::new(4, &cs).unwrap().finish(cs);
        let shape = InstanceShape::unbounded([]);
        Relation::compile_binary(&data, shape, binary, false, rows).map_err(|e| e.to_string())
    }

    /// Compile with a separated binary witness of `rows` packed rows, and
    /// say whether the grouped slots were packed with shared coordinates.
    fn packs_grouped_slots(binary: BinaryCircuit, rows: usize) -> Result<bool, String> {
        let relation = compile_blocks(binary, Some(rows))?;
        Ok(relation.separated_binary.unwrap().order.is_some())
    }

    #[cfg(feature = "parallel-projection")]
    fn projection_with_tail(blocks: usize, depth: usize, linked: bool) -> BinaryCircuit {
        // Two chains in the same final block. A single reference to the
        // preceding chain must prevent the split.
        projection_with_chains(blocks, &[(depth, |_| true), (depth + 1, |_| true)], linked)
    }

    /// The length of a chain of gates, and which of its steps read a new
    /// derived form.
    #[cfg(feature = "parallel-projection")]
    type Chain = (usize, fn(usize) -> bool);

    /// Chains of gates in the same final block. If `linked`, each chain
    /// reads the last output of the chain before it.
    #[cfg(feature = "parallel-projection")]
    fn projection_with_chains(blocks: usize, chains: &[Chain], linked: bool) -> BinaryCircuit {
        use crate::BinaryWire;
        let mut b = BinaryCircuitBuilder::new().require_aligned_projection();
        let mut x = b.input().unwrap();
        let y = b.input().unwrap();
        b.projection_boundary();
        for _ in 0..blocks {
            for _ in 0..65 {
                let left = x.clone().xor(&BinaryWire::constant(true)).unwrap();
                x = b.assign(x, Some([left, y.clone()])).unwrap();
            }
            b.projection_boundary();
        }
        let mut link = BinaryWire::constant(false);
        for &(depth, derives) in chains {
            let mut a = b.input().unwrap();
            let c = b.input().unwrap();
            for step in 0..depth {
                let d = a
                    .clone()
                    .xor(&c)
                    .unwrap()
                    .xor(&BinaryWire::constant(step % 3 == 0))
                    .unwrap();
                let d = if derives(step) {
                    b.derive(d).unwrap()
                } else {
                    d
                };
                let left = if step == 0 { d.xor(&link).unwrap() } else { d };
                a = b.assign(a, Some([left, c.clone()])).unwrap();
            }
            if linked {
                link = a;
            }
        }
        b.build().unwrap()
    }

    #[cfg(feature = "parallel-projection")]
    fn with_workers<T: Send>(workers: usize, run: impl FnOnce() -> T + Send) -> T {
        maybe_rayon::ThreadPoolBuilder::new()
            .num_threads(workers)
            .build()
            .unwrap()
            .install(run)
    }

    #[cfg(feature = "parallel-projection")]
    #[test]
    fn only_independent_chains_use_the_parallel_schedule() {
        let check = |workers, linked, expected| {
            let circuit = projection_with_tail(8, 2048, linked);
            let plan = circuit.projection.as_ref().unwrap();
            with_workers(workers, || {
                assert_eq!(plan.use_parallel_projection(), expected)
            });
        };
        check(1, false, false);
        check(2, true, false);
        check(2, false, true);
    }

    #[cfg(feature = "parallel-projection")]
    proptest::proptest! {
        #[test]
        fn aligned_coefficients_match_the_original_gates(
            blocks in 8usize..26,
            depth in 2047usize..2112,
            point in proptest::array::uniform16(proptest::num::u128::ANY),
            scale in proptest::num::u128::ANY,
        ) {
            check_projection(blocks, depth, point.map(Gf::from_bits), Gf::from_bits(scale));
        }
    }

    /// Chains whose derived forms are unevenly spread over the gates. Two
    /// pieces schedule no derived form, and one schedules only its last gate.
    #[cfg(feature = "parallel-projection")]
    fn irregular_chains() -> [Chain; 5] {
        [
            (4200, |_| false),
            (3800, |step| step % 7 == 3 || (step > 3700 && step % 2 == 0)),
            (4200, |_| false),
            (2100, |_| true),
            (4100, |step| step == 4099),
        ]
    }

    #[cfg(feature = "parallel-projection")]
    #[test]
    fn pieces_with_irregular_derivation_steps_match_the_original_gates() {
        let chains = irregular_chains();
        let circuit = projection_with_chains(8, &chains, false);
        let plan = circuit.projection.as_ref().unwrap();
        assert_eq!(plan.parallel_pieces(), Some(chains.len()));
        let point = std::array::from_fn(|i| Gf::from_bits(0x9e37_79b9 * (i as u128 + 3)));
        check_circuit(&circuit, point, Gf::from_bits(41));
        // One wire between two chains leaves the serial walk in charge.
        let linked = projection_with_chains(8, &chains, true);
        assert_eq!(linked.projection.as_ref().unwrap().parallel_pieces(), None);
    }

    #[cfg(feature = "parallel-projection")]
    fn check_projection(blocks: usize, depth: usize, point: [Gf; 16], scale: Gf) {
        check_circuit(&projection_with_tail(blocks, depth, false), point, scale);
    }

    #[cfg(feature = "parallel-projection")]
    fn check_circuit(circuit: &BinaryCircuit, point: [Gf; 16], scale: Gf) {
        let plan = circuit.projection.as_ref().unwrap();
        // Walk the original gates in tables, without reading the compiled plan.
        let original = circuit.expand();
        let [g, l, _] = plan.permutations();
        let gates = GateWeights::factored(&point[..arity(g.len())]);
        let order = plan.slot_order(256, 0, |_| true).unwrap();
        for eta in [Gf::ZERO, Gf::ONE, scale] {
            let mut products = GateWeights::factored(&point[16 - arity(l.len())..]);
            for x in &mut products.hi {
                *x *= eta;
            }
            let mut direct = vec![Gf::ZERO; original.bits];
            let mut derived = vec![Gf::ZERO; original.derived.len()];
            let mut constant = Gf::ZERO;
            let mut product = 0;
            for (i, (gate, factors)) in original.gates_with_products().enumerate() {
                let x = gates.at(g[i] as usize);
                direct[gate.output as usize] += x;
                constant += accumulate(&original, &mut direct, &mut derived, &gate.linear, x);
                if let Some([left, right]) = factors {
                    let y = products.at(l[product] as usize);
                    product += 1;
                    constant += accumulate(&original, &mut direct, &mut derived, left, y);
                    constant += accumulate(&original, &mut direct, &mut derived, right, y * x);
                }
            }
            for (i, form) in original.derived.iter().enumerate().rev() {
                let x = derived[i];
                constant += accumulate(&original, &mut direct, &mut derived, form, x);
            }
            let expected = order.reorder(&direct);
            let rows = eq_table(&point[..8]);
            let cols = eq_table(&point[8..]);
            let mut total = Gf::ZERO;
            for (i, &x) in expected[..order.prefix].iter().enumerate() {
                total += x * rows[i % rows.len()] * cols[i / rows.len()];
            }
            // One worker takes the serial path. The others run the pieces.
            for workers in [1, 2, 5] {
                with_workers(workers, || {
                    assert_eq!(plan.use_parallel_projection(), workers > 1);
                    let project = |order| {
                        plan.aligned_project(
                            (&gates.lo, &gates.hi),
                            (&products.lo, &products.hi),
                            order,
                        )
                        .unwrap()
                    };
                    let (dense, c) = project(None);
                    assert_eq!(c, constant);
                    assert!(dense.ordered().flatten().eq(direct.iter()));
                    let (packed, c) = project(Some(&order));
                    assert_eq!(c, constant);
                    assert!(
                        packed
                            .ordered()
                            .flatten()
                            .eq(expected[order.prefix..].iter())
                    );
                    assert_eq!(packed.shared_value(&rows, &cols, |i| order.index(i)), total);
                });
            }
        }
    }

    #[test]
    fn interleaved_projection_matches_individually_weighted_blocks() {
        // Two group widths, a singleton tail, and imports between blocks.
        let build = |align| {
            repeated_blocks(
                |b| {
                    if align {
                        b.with_aligned_projection()
                    } else {
                        b
                    }
                },
                25,
                false,
            )
        };
        let digest = |c: &BinaryCircuit| {
            let mut h = blake2s_simd::State::new();
            c.absorb(&mut h);
            h.finalize()
        };
        let circuit = build(true);
        assert_ne!(digest(&circuit), digest(&build(false)));
        assert_eq!(digest(&circuit), digest(&build(true)));
        let plan = circuit.projection.as_ref().unwrap();
        let [g, l, _] = plan.permutations();
        for (map, len) in [(&g, circuit.gate_count()), (&l, circuit.product_count())] {
            let mut sorted = map.clone();
            sorted.sort_unstable();
            assert!(sorted.iter().copied().eq(0..len as u32));
            assert!(map != &sorted);
        }
        for eta in [Gf::ZERO, Gf::ONE, Gf::from_bits(41)] {
            for boolean in [true, false] {
                let table = |n, seed: u128, scale| {
                    let point: Vec<_> = (0..arity(n))
                        .map(|i| {
                            let x = seed + i as u128 * 31;
                            Gf::from_bits(if boolean { x & 1 } else { x })
                        })
                        .collect();
                    let mut weights = GateWeights::factored(&point);
                    for w in &mut weights.hi {
                        *w *= scale;
                    }
                    weights
                };
                let gates = table(g.len(), 5, Gf::ONE);
                let products = table(l.len(), 12, eta);
                let (expected, constant) =
                    plan.project(|i| gates.at(g[i] as usize), |i| products.at(l[i] as usize));
                let (actual, value) = plan
                    .aligned_project((&gates.lo, &gates.hi), (&products.lo, &products.hi), None)
                    .unwrap();
                assert_eq!(value, constant);
                assert!(actual.ordered().flatten().eq(expected.ordered().flatten()));
                // Include the ordinary tail, imports from the next block,
                // and groups crossing many packed column boundaries.
                let rows = eq_table(&[Gf::from_bits(17); 6]);
                let cols = eq_table(&[Gf::from_bits(11); 5]);
                let base = rows.len();
                assert!(plan.slot_order(8, base, |_| true).is_err());
                assert!(plan.slot_order(rows.len(), base, |_| false).is_err());
                let order = plan.slot_order(rows.len(), base, |_| true).unwrap();
                let (compact, offset) = plan
                    .aligned_project(
                        (&gates.lo, &gates.hi),
                        (&products.lo, &products.hi),
                        Some(&order),
                    )
                    .unwrap();
                assert_eq!(offset, constant);
                let dense = expected.ordered().flatten().copied().collect::<Vec<_>>();
                let packed = order.reorder(&dense);
                let mut indices = order.reorder(&(0..dense.len()).collect::<Vec<_>>());
                for i in 0..dense.len() {
                    assert_eq!(indices[order.index(i)], i);
                }
                indices.sort_unstable();
                assert!(indices.into_iter().eq(0..dense.len()));
                assert!(compact.ordered().flatten().eq(&packed[order.prefix..]));
                let address = |slot| rows.len() + order.index(slot);
                let mut total = Gf::ZERO;
                for (i, &x) in packed[..order.prefix].iter().enumerate() {
                    total += x * rows[i % rows.len()] * cols[1 + i / rows.len()];
                }
                assert_eq!(compact.shared_value(&rows, &cols, address), total);
            }
        }
    }

    #[test]
    fn slot_order_refuses_a_group_at_a_misaligned_address() {
        let circuit = repeated_blocks(BinaryCircuitBuilder::with_aligned_projection, 25, false);
        let plan = circuit.projection.as_ref().unwrap();
        // Groups of 16 and 8 blocks: each must start at a multiple of its width.
        for base in [128, 144, 256] {
            assert!(plan.slot_order(128, base, |_| true).is_ok(), "base {base}");
        }
        for base in [129, 136, 120] {
            assert_eq!(
                plan.slot_order(128, base, |_| true).err(),
                Some("aligned projection group starts at a misaligned packed address"),
                "base {base}",
            );
        }
    }

    #[test]
    fn aligned_projection_reports_when_no_group_forms() {
        let plain = repeated_blocks(|b| b, 25, false);
        assert_eq!(plain.aligned_projection(), None);
        assert_eq!(packs_grouped_slots(plain, 128), Ok(false));

        // Two blocks are too few to group.
        let few = repeated_blocks(BinaryCircuitBuilder::with_aligned_projection, 2, false);
        assert_eq!(few.aligned_projection(), Some(AlignedProjection::default()));
        assert_eq!(packs_grouped_slots(few, 128), Ok(false));
        let few = repeated_blocks(BinaryCircuitBuilder::require_aligned_projection, 2, false);
        assert_eq!(few.aligned_projection(), Some(AlignedProjection::default()));
        assert_eq!(
            packs_grouped_slots(few, 128),
            Err("aligned projection formed no group of repeated blocks".into())
        );

        // The same holds for a key without a separated binary witness.
        let few = repeated_blocks(BinaryCircuitBuilder::with_aligned_projection, 2, false);
        assert!(compile_blocks(few, None).is_ok());
        let few = repeated_blocks(BinaryCircuitBuilder::require_aligned_projection, 2, false);
        assert_eq!(
            compile_blocks(few, None).err(),
            Some("aligned projection formed no group of repeated blocks".into())
        );
        let grouped = repeated_blocks(BinaryCircuitBuilder::require_aligned_projection, 25, false);
        assert!(compile_blocks(grouped, None).is_ok());
    }

    #[test]
    fn required_alignment_refuses_each_slot_packing_fallback() {
        let preferred = BinaryCircuitBuilder::with_aligned_projection;
        let required = BinaryCircuitBuilder::require_aligned_projection;
        let grouped = |words| AlignedProjection {
            groups: 2,
            grouped_blocks: 24,
            grouped_slots: 24 * (65 + if words { 33 } else { 0 }),
        };
        for configure in [preferred, required] {
            let circuit = repeated_blocks(configure, 25, false);
            assert_eq!(circuit.aligned_projection(), Some(grouped(false)));
            assert_eq!(packs_grouped_slots(circuit, 128), Ok(true));
        }
        // A group of 16 blocks needs at least 16 packed rows.
        let narrow = repeated_blocks(preferred, 25, false);
        assert_eq!(packs_grouped_slots(narrow, 8), Ok(false));
        assert_eq!(
            packs_grouped_slots(repeated_blocks(required, 25, false), 8),
            Err("aligned projection group is wider than the packed rows".into())
        );
        // Word-addition slots stay in the arithmetic region.
        let words = repeated_blocks(preferred, 25, true);
        assert_eq!(words.aligned_projection(), Some(grouped(true)));
        assert_eq!(packs_grouped_slots(words, 128), Ok(false));
        assert_eq!(
            packs_grouped_slots(repeated_blocks(required, 25, true), 128),
            Err("aligned projection group contains a word-addition slot".into())
        );
    }

    #[test]
    fn prepared_projection_matches_forward_evaluation() {
        compare_prepared_projection(|i| i == 68);
    }

    #[test]
    fn prepared_projection_preserves_imports_across_batches() {
        // Exercise reuse of both sets of buffers, including a short batch
        // and edges back to the input and derived-only blocks.
        compare_prepared_projection(|i| i % 7 == 2 || i % 13 == 0);
    }

    fn projection_circuit(cut: impl Fn(usize) -> bool) -> BinaryCircuit {
        use crate::BinaryWire;

        let mut builder = BinaryCircuitBuilder::new();
        let a = builder.input().unwrap();
        let mut b = builder.input().unwrap();
        builder.projection_boundary();
        let mut previous = builder.derive(a.clone().xor(&b).unwrap()).unwrap();
        // A block with derived wires but no new slots, followed by an empty block.
        builder.projection_boundary();
        builder.projection_boundary();
        for i in 0..139 {
            let sum = a.clone().xor(&b).unwrap().xor(&previous).unwrap();
            let next = builder
                .derive(sum.xor(&BinaryWire::constant(i % 3 == 0)).unwrap())
                .unwrap();
            let left = a.clone().xor(&b).unwrap();
            let right = previous.clone().xor(&a).unwrap();
            let factors = match i % 13 {
                0 => None,
                1 => Some([a.clone(), next.clone()]),
                _ => Some([left, right]),
            };
            b = builder.assign(a.clone(), factors).unwrap();
            previous = next;
            if cut(i) {
                builder.projection_boundary();
            }
        }
        builder.build().unwrap()
    }

    #[cfg(feature = "multicore")]
    #[test]
    fn projection_is_identical_across_worker_counts() {
        let circuit = projection_circuit(|i| i % 7 == 2 || i % 13 == 0);
        let plan = circuit.projection.as_ref().unwrap();
        let run = |workers| {
            maybe_rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .unwrap()
                .install(|| {
                    assert_eq!(crate::multicore::current_num_threads(), workers);
                    let (slots, constant) = plan.project(
                        |i| Gf::from_bits(17 * i as u128 + 1),
                        |i| Gf::from_bits(u128::MAX - 29 * i as u128),
                    );
                    (
                        slots.ordered().flatten().copied().collect::<Vec<_>>(),
                        constant,
                    )
                })
        };
        let serial = run(1);
        for workers in [2, 3, 4, 7, 8] {
            assert_eq!(run(workers), serial, "{workers} workers");
        }
    }

    fn compare_prepared_projection(cut: impl Fn(usize) -> bool) {
        let circuit = projection_circuit(cut);
        let tables = circuit.expand();
        let rows = eq_table(&[Gf::from_bits(7); 6]);
        let columns = eq_table(&[Gf::from_bits(11), Gf::from_bits(19)]);
        for eta in [Gf::ZERO, Gf::ONE, Gf::from_bits(31)] {
            let evaluation = |relation| {
                let weights = |x, n| GateWeights::factored(&vec![Gf::from_bits(x); arity(n)]);
                let mut product_weights = weights(23, circuit.product_count());
                for high in &mut product_weights.hi {
                    *high *= eta;
                }
                BinaryEvaluation {
                    relation,
                    gate_weights: weights(5, circuit.gate_count()),
                    product_weights,
                    eta,
                }
            };
            let point: Vec<_> = (3..3 + circuit.bits)
                .map(|i| rows[i % 64] * columns[i / 64])
                .collect();
            let expected = evaluation(&tables).evaluate(&point);
            let constant = evaluation(&tables).constant();
            let (mut binary, projected) = evaluation(&circuit).deferred(3, None, true);
            assert!(matches!(
                binary.projection,
                BinaryProjection::Prepared { .. }
            ));
            assert_eq!(projected, constant);
            binary.scale(Gf::from_bits(17));
            assert_eq!(
                binary.evaluate(&rows, &columns),
                expected * Gf::from_bits(17)
            );
        }
    }

    #[test]
    fn deferred_weights_match_dense_evaluation_across_column_boundaries() {
        let rows = eq_table(&[Gf::from_bits(7); 7]);
        let columns = eq_table(&[Gf::from_bits(11), Gf::from_bits(19)]);
        let start = rows.len() - 3;
        let slots: Vec<_> = (0..260).map(|i| Gf::from_bits(2 * i + 1)).collect();
        let mut expected = Gf::ZERO;
        for (i, &coefficient) in slots.iter().enumerate() {
            let bit = start + i;
            expected += coefficient * rows[bit % rows.len()] * columns[bit / rows.len()];
        }
        // Give the prepared output uneven blocks spanning the column boundaries.
        let mut builder = BinaryCircuitBuilder::new();
        for i in 0..slots.len() {
            if i == 7 || i == 173 || i % 19 == 0 {
                builder.projection_boundary();
            }
            builder
                .assign(crate::BinaryWire::constant(false), None)
                .unwrap();
        }
        let circuit = builder.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        let check = || {
            let (slots, constant) = plan.project(|i| slots[i], |_| unreachable!());
            assert_eq!(constant, Gf::ZERO);
            let mut weights = BinaryWeights {
                projection: BinaryProjection::Prepared {
                    slots,
                    inverse: Gf::ONE,
                },
                layout: SlotLayout {
                    start,
                    bindings: None,
                },
                scale: Gf::ONE,
            };
            let beta = Gf::from_bits(31);
            weights.scale(beta);
            assert_eq!(weights.evaluate(&rows, &columns), expected * beta);
        };
        check();
        // Several independently evaluated fragments share a column.
        // The first slot starts three rows before a column boundary.
        #[cfg(feature = "multicore")]
        for workers in [1, 4, 8] {
            maybe_rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .unwrap()
                .install(check);
        }
    }

    #[test]
    fn streamed_binary_products_match_dense_rounds() {
        let operands: [[bool; 2]; 33] =
            core::array::from_fn(|i| [i.wrapping_mul(17) % 7 < 3, i.wrapping_mul(31) % 11 < 5]);
        let gates: [u32; 33] = core::array::from_fn(|i| (2 * i + (i % 2)) as u32);
        let weights = GateWeights::factored(&[Gf::from_bits(17); 7]);
        let coordinates = [Gf::from_bits(3), Gf::from_bits(4), Gf::from_bits(7)];
        let dense = eq_table(&coordinates);
        let factored = GateWeights::factored(&coordinates);
        assert!(
            dense
                .into_iter()
                .enumerate()
                .all(|(i, value)| factored.at(i) == value)
        );
        for len in 0..=operands.len() {
            let (operands, gates) = (&operands[..len], &gates[..len]);
            let source = ProductSource {
                len,
                operands: |i: usize| operands[i],
                weight: |i: usize| weights.at(gates[i] as usize),
                fast: Some((gates, &weights)),
            };
            let left: Vec<_> = operands
                .iter()
                .map(|value| if value[0] { Gf::ONE } else { Gf::ZERO })
                .collect();
            let right: Vec<_> = operands
                .iter()
                .zip(gates)
                .map(|(value, &gate)| {
                    if value[1] {
                        weights.at(gate as usize)
                    } else {
                        Gf::ZERO
                    }
                })
                .collect();
            let [c0, c2] = dot_round(&left, &right);
            assert_eq!(source.first_round(), [product_sum(&left, &right), c0, c2]);
            if len >= 2 {
                let mut left = left;
                let mut right = right;
                let mut point = vec![Gf::from_bits(0x9c3)];
                let mut tables = ProductTables::new(&source, point[0]);
                fold_dot_round(&mut left, &mut right, point[0]);
                assert_eq!(tables.packed_round(&point), dot_round(&left, &right));
                while left.len() > 1 {
                    let at = [Gf::ZERO, Gf::ONE, Gf::from_bits(0x913a)][point.len() % 3];
                    point.push(at);
                    assert_eq!(
                        tables.fold(&point),
                        fold_dot_round(&mut left, &mut right, at)
                    );
                }
                assert_eq!(tables.terminal(&point), [left[0], right[0]]);
            }
        }
    }

    #[test]
    fn separated_bindings_reject_mismatched_bits() {
        use crate::{
            InstanceShape,
            circuit::relation::{Packed, Relation},
        };
        use halo2_proofs::plonk::{Assignment, ConstraintSystem, backend::Assembly};
        use pasta_curves::pallas::Base as Fp;

        // Advice row 0 is free and row 1 is copied from the fixed value 5.
        let mut cs = ConstraintSystem::default();
        let advice = cs.advice_column();
        let fixed = cs.fixed_column();
        cs.enable_equality(advice);
        cs.enable_equality(fixed);
        let mut assembly = Assembly::new(4, &cs).unwrap();
        assembly
            .assign_fixed(
                || "fixed binding",
                fixed,
                1,
                || halo2_proofs::circuit::Value::known(Fp::from(5)),
            )
            .unwrap();
        assembly.copy(advice.into(), 1, fixed.into(), 1).unwrap();
        let data = assembly.finish(cs);

        // No gates, so the projected claim holds only the bit equalities. The
        // narrower second binding gives the cell a four-bit slot, and the
        // first binding zero-extends it to a byte.
        let mut builder = BinaryCircuitBuilder::new();
        let bits: Vec<_> = (0..16).map(|_| builder.input().unwrap()).collect();
        builder.bind((0, 0), &bits[..8]).unwrap();
        builder.bind((0, 0), &bits[8..12]).unwrap();
        builder.bind((0, 1), &bits[12..]).unwrap();
        let shape = InstanceShape::unbounded([]);
        let relation =
            Relation::compile_binary(&data, shape, builder.build().unwrap(), false, Some(128))
                .expect("separated relation");
        let placement = relation.separated_binary.as_ref().unwrap();
        let BoundBits::Cell(cell) = &placement.bindings[0].bits else {
            panic!("the first binding refers to a committed cell");
        };
        assert_eq!(cell.width(), 4);
        assert!(matches!(placement.bindings[2].bits, BoundBits::Constant(_)));

        let inputs: Vec<_> = [0b0000_1011u16, 0b1011, 0b0101]
            .into_iter()
            .zip([8, 4, 4])
            .flat_map(|(value, width)| (0..width).map(move |i| (value >> i) & 1 != 0))
            .collect();
        let (mut packed, _, _) = relation
            .witness_from_advice(&[], &inputs, |_| Fp::from(0b1011))
            .unwrap();
        let shape = Shape::new(7, 3).unwrap();
        packed.words.resize((1 << shape.log_bits()) / 64, 0);
        let holds = |packed: &Packed| {
            let mut transcript = Blake2sTranscript::with_domain("separated binding test");
            project(
                &relation.binary,
                relation.binary_start,
                &shape,
                &GateWeights::factored(&[]),
                &[],
                Gf::from_bits(7),
                Gf::ZERO,
                false,
                Some((placement, &mut transcript)),
            )
            .unwrap()
            .holds(packed)
        };
        assert!(holds(&packed));

        let binary = |slot: usize| placement.address(slot);
        for bit in [
            // A bound bit, a zero-extended bit, and a bit bound to the constant.
            binary(1),
            binary(6),
            binary(9),
            binary(13),
            // The cell's own slot, which two bindings read.
            cell.bit(),
            cell.bit() + 3,
        ] {
            packed.words[bit / 64] ^= 1 << (bit % 64);
            assert!(!holds(&packed), "bit {bit}");
            packed.words[bit / 64] ^= 1 << (bit % 64);
        }
        assert!(holds(&packed));
    }

    #[test]
    fn binding_weights_fast_paths_match_apply() {
        use crate::{InstanceShape, circuit::relation::Relation};
        use halo2_proofs::plonk::{Assignment, ConstraintSystem, backend::Assembly};
        use pasta_curves::pallas::Base as Fp;

        // Build a separated relation with both cell bindings and constant bindings,
        // and enough total bits (>= 4096) to exercise the parallel chunked BLAKE2Xs path.
        let mut cs = ConstraintSystem::default();
        let advice = cs.advice_column();
        let fixed = cs.fixed_column();
        cs.enable_equality(advice);
        cs.enable_equality(fixed);
        let mut assembly = Assembly::new(8, &cs).unwrap();
        for row in 0..8 {
            assembly
                .assign_fixed(
                    || "fixed",
                    fixed,
                    row,
                    || {
                        halo2_proofs::circuit::Value::known(Fp::from(
                            (row as u64 + 1) * 0x1234_5678,
                        ))
                    },
                )
                .unwrap();
            if row % 2 == 1 {
                assembly
                    .copy(advice.into(), row, fixed.into(), row)
                    .unwrap();
            }
        }
        let data = assembly.finish(cs);

        for with_constants in [false, true] {
            let mut builder = BinaryCircuitBuilder::new();
            let mut bits = Vec::new();
            for _ in 0..6000 {
                bits.push(builder.input().unwrap());
            }
            for k in 0..80 {
                let start = k * 64;
                let row = if with_constants { k % 8 } else { (k % 4) * 2 };
                builder.bind((0, row), &bits[start..start + 64]).unwrap();
            }
            let shape = InstanceShape::unbounded([]);
            let relation =
                Relation::compile_binary(&data, shape, builder.build().unwrap(), false, Some(256))
                    .unwrap();
            let placement = relation.separated_binary.as_ref().unwrap();
            let mut transcript = Blake2sTranscript::with_domain("binding fast path test");
            let bw = BindingWeights::new(placement, &mut transcript);

            assert_eq!(bw.constant_only(), bw.apply(|_, _| {}));

            let rows = eq_table(&[Gf::from_bits(0x1357_9bdf); 8]);
            let cols = eq_table(&[Gf::from_bits(0x2468_ace1); 6]);
            let row_mask = rows.len() - 1;
            let row_log = rows.len().ilog2();
            let mut sums = Vec::with_capacity(cols.len());
            sums.resize_with(cols.len(), ProductSum::default);
            bw.apply(|bit, coeff| {
                sums[bit >> row_log].add(coeff, rows[bit & row_mask]);
            });
            let expected = fold_columns(&mut sums, &cols);
            assert_eq!(
                bw.evaluate(&rows, &cols),
                expected,
                "with_constants={with_constants}"
            );
        }
    }

    #[test]
    fn deferred_tail_binary_weights_evaluate_matches_eager_and_transpose() {
        use crate::{BinaryWire, InstanceShape, circuit::relation::Relation};
        use halo2_proofs::plonk::{ConstraintSystem, backend::Assembly};
        use pasta_curves::pallas::Base as Fp;

        // Build an aligned circuit with 8 grouped blocks + a large self-contained
        // multi-component tail block (`work_len >= 4096`) to trigger TailSplit + DeferredTail.
        let mut b = BinaryCircuitBuilder::new().require_aligned_projection();
        let mut x = b.input().unwrap();
        let y = b.input().unwrap();
        b.projection_boundary();
        for _ in 0..8 {
            for _ in 0..65 {
                let left = b
                    .derive(x.clone().xor(&BinaryWire::constant(true)).unwrap())
                    .unwrap();
                x = b.assign(x, Some([left, y.clone()])).unwrap();
            }
            b.projection_boundary();
        }
        // Four disjoint self-contained chains in blocks.last() (no boundaries between them).
        for chain in 0..4 {
            let mut a = b.input().unwrap();
            let c = b.input().unwrap();
            for step in 0..700 {
                let d = b
                    .derive(
                        a.clone()
                            .xor(&c)
                            .unwrap()
                            .xor(&BinaryWire::constant((chain + step) % 3 == 0))
                            .unwrap(),
                    )
                    .unwrap();
                a = b.assign(a, Some([d, c.clone()])).unwrap();
            }
        }
        let binary = b.build().unwrap();
        let mut cs = ConstraintSystem::<Fp>::default();
        cs.advice_column();
        let data = Assembly::new(4, &cs).unwrap().finish(cs);
        let shape = InstanceShape::unbounded([]);
        let relation = Relation::compile_binary(&data, shape, binary, false, Some(256)).unwrap();
        let placement = relation.separated_binary.as_ref().unwrap();
        let plan = relation.binary.projection.as_ref().unwrap();
        let order = placement.order.as_ref().unwrap();

        let (gates_n, prods_n) = (
            relation.binary.gate_count(),
            relation.binary.product_count(),
        );
        let g_pt: Vec<_> = (0..arity(gates_n))
            .map(|i| Gf::from_bits(11 + 29 * i as u128))
            .collect();
        let p_pt: Vec<_> = (0..arity(prods_n))
            .map(|i| Gf::from_bits(17 + 37 * i as u128))
            .collect();
        let rows = eq_table(&[Gf::from_bits(0x41a3); 8]);
        let cols = eq_table(&[Gf::from_bits(0x9b27); 6]);

        for eta in [Gf::ZERO, Gf::from_bits(0x73c5_1129)] {
            let gate_weights = GateWeights::factored(&g_pt);
            let mut product_weights = GateWeights::factored(&p_pt);
            for hi in &mut product_weights.hi {
                *hi *= eta;
            }
            let scale = if eta == Gf::ZERO { Gf::ONE } else { eta };
            let mut sg = gate_weights.clone();
            let mut sp = product_weights.clone();
            if eta != Gf::ZERO {
                for hi in sg.hi.iter_mut().chain(&mut sp.hi) {
                    *hi *= scale;
                }
            }
            let inverse = scale.inverse();

            let (eager_slots, eager_const) = plan
                .aligned_project((&sg.lo, &sg.hi), (&sp.lo, &sp.hi), Some(order))
                .unwrap();
            let (deferred_slots, deferred_const) = plan
                .aligned_project_fast((&sg.lo, &sg.hi), (&sp.lo, &sp.hi), Some(order), true)
                .unwrap();
            assert!(deferred_slots.deferred_len() > 0);
            assert_eq!(deferred_const, eager_const, "eta={eta:?}");

            let make_bw = |slots| {
                let mut transcript = Blake2sTranscript::with_domain("deferred tail test");
                let bindings = BindingWeights::new(placement, &mut transcript);
                BinaryWeights {
                    projection: BinaryProjection::Prepared { slots, inverse },
                    layout: SlotLayout {
                        start: relation.binary_start,
                        bindings: Some(bindings),
                    },
                    scale: Gf::from_bits(0x55aa),
                }
            };
            let eager_val = make_bw(eager_slots).evaluate(&rows, &cols);
            let deferred_val = make_bw(deferred_slots).evaluate(&rows, &cols);
            assert_eq!(deferred_val, eager_val, "eta={eta:?}");

            // Also verify fused prover `aligned_project_into_rows` + `BindingWeights::add_into_rows`
            // matches `aligned_project` -> `into_dense_scaled` -> `order.reorder` -> `Projection` bit-for-bit.
            #[cfg(feature = "experimental-circuit")]
            {
                let shape = Shape::new(8, 6).unwrap();
                let cols_range = projection_columns(
                    relation.binary_start,
                    relation.binary.bits,
                    &shape,
                    Some(placement),
                )
                .unwrap();
                let mut t1 = Blake2sTranscript::with_domain("fused rows test");
                let b1 = BindingWeights::new(placement, &mut t1);
                let (ref_slots, ref_const) = plan
                    .aligned_project((&sg.lo, &sg.hi), (&sp.lo, &sp.hi), None)
                    .unwrap();
                let ref_dense = order.reorder(&ref_slots.into_dense_scaled(inverse));
                let ref_layout = SlotLayout {
                    start: relation.binary_start,
                    bindings: Some(b1),
                };
                let mut ref_proj = Projection {
                    rows: cols_range
                        .clone()
                        .map(|_| vec![Gf::ZERO; shape.rows()])
                        .collect(),
                    row_log: shape.log_rows(),
                    first_bit: cols_range.start * shape.rows(),
                };
                ref_layout.for_each_run(
                    ref_dense.len(),
                    std::iter::once(ref_dense.as_slice()),
                    |bit, run| ref_proj.copy_run(bit, run),
                );
                let ref_bind_const = ref_layout
                    .bindings
                    .as_ref()
                    .unwrap()
                    .apply(|bit, weight| ref_proj.add_bit(bit, weight));

                let mut t2 = Blake2sTranscript::with_domain("fused rows test");
                let b2 = BindingWeights::new(placement, &mut t2);
                let (mut fused_rows, fused_const) = plan
                    .aligned_project_into_rows(
                        (&sg.lo, &sg.hi),
                        (&sp.lo, &sp.hi),
                        inverse,
                        placement,
                        cols_range.clone(),
                        shape.log_rows(),
                    )
                    .unwrap();
                let bind_const = b2.add_into_rows(
                    &mut fused_rows,
                    cols_range.start * shape.rows(),
                    shape.log_rows(),
                );
                assert_eq!(
                    fused_const + bind_const,
                    ref_const * inverse + ref_bind_const,
                    "eta={eta:?}"
                );
                assert_eq!(fused_rows, ref_proj.rows, "eta={eta:?}");
            }
        }
    }

    #[test]
    fn prover_cached_product_map_and_simd_rounds_match_reference() {
        // Exercises parallel SIMD `first_round`, `ProductTables::new`, `packed_round`,
        // `fold`, and fused round-3 unpack+`dot_round` with a non-trivial `src_idx` permutation.
        let n = 16_389usize;
        let operands: Vec<[bool; 2]> = (0..n)
            .map(|i| {
                let h = (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
                [(h >> 7) & 1 != 0, (h >> 19) & 1 != 0]
            })
            .collect();
        // Bijective permutation `src_idx` of `0..n`.
        let stride = 127usize; // coprime to 16_389 (16_389 = 3 * 5463, not divisible by 127)
        assert_eq!(n % stride, 6);
        let src_idx: Vec<u32> = (0..n).map(|i| ((i * stride) % n) as u32).collect();
        let gates: Vec<u32> = (0..n).map(|i| ((i * 5 + 3) % (1 << 15)) as u32).collect();
        let g_pt: Vec<Gf> = (0..15)
            .map(|i| Gf::from_bits(13 + 41 * i as u128))
            .collect();
        let weights = GateWeights::factored(&g_pt);

        // Read the operands through a permutation, as a planned circuit does.
        let source = ProductSource {
            len: n,
            operands: |i: usize| operands[src_idx[i] as usize],
            weight: |i: usize| weights.at(gates[i] as usize),
            fast: Some((&gates[..], &weights)),
        };
        let mut left: Vec<Gf> = (0..n)
            .map(|i| {
                if operands[src_idx[i] as usize][0] {
                    Gf::ONE
                } else {
                    Gf::ZERO
                }
            })
            .collect();
        let mut right: Vec<Gf> = (0..n)
            .map(|i| {
                if operands[src_idx[i] as usize][1] {
                    weights.at(gates[i] as usize)
                } else {
                    Gf::ZERO
                }
            })
            .collect();

        let [ref_c0, ref_c2] = dot_round(&left, &right);
        assert_eq!(
            source.first_round(),
            [product_sum(&left, &right), ref_c0, ref_c2]
        );

        let challenges: Vec<Gf> = (0..arity(n))
            .map(|i| Gf::from_bits(0x1111_0001 + 0x1010_0103 * i as u128))
            .collect();
        let mut tables = ProductTables::new(&source, challenges[0]);
        let mut ref_pair = fold_dot_round(&mut left, &mut right, challenges[0]);
        assert_eq!(tables.packed_round(&challenges[..1]), ref_pair);
        for r in 1..challenges.len() {
            ref_pair = fold_dot_round(&mut left, &mut right, challenges[r]);
            assert_eq!(tables.fold(&challenges[..=r]), ref_pair, "round={r}");
        }
        assert_eq!(tables.terminal(&challenges), [left[0], right[0]]);
    }
}
