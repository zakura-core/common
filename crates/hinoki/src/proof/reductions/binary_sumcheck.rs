//! Batch binary gates and project their terminal claims onto the shared witness.

use alloc::{vec, vec::Vec};

#[cfg(feature = "std")]
use crate::circuit::binary_circuit::projection::{ProjectedSlots, RegionWeights, TemporaryWeights};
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

use super::sumcheck::{arity, fold_dot_round};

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
    // Only these rounds need the gate of each product. A plan has them as
    // runs of consecutive gates, and the other circuits as a table.
    #[cfg(feature = "std")]
    let runs = prover.and_then(|_| relation.projection.as_ref()?.product_runs());
    #[cfg(feature = "std")]
    let listed = runs.is_none();
    #[cfg(not(feature = "std"))]
    let listed = true;
    let positions = prover
        .filter(|_| listed)
        .and_then(|_| relation.product_gates());
    let gates = positions.as_deref().unwrap_or(&relation.products);
    let source = prover.map(|(operands, _)| ProductSource {
        len: products,
        operands: ContiguousOperands { operands, start: 0 },
        low: &weights.lo[..],
        high: &weights.hi[..],
        index: GateIndex {
            #[cfg(feature = "std")]
            runs,
            gates,
            mask: weights.lo.len() - 1,
            split: weights.split,
        },
    });
    let initial = source.as_ref().map(ProductSource::first_round);
    let mut linear = masks.round_field(exchange, || initial.unwrap()[0])?;
    let mut claim = linear.clone();
    let mut coefficients = initial.map(|[_, c0, c2]| [c0, c2]);
    let mut tables = None;
    let rounds = arity(products);
    let mut point = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        let constant = masks.round_field(exchange, || coefficients.unwrap()[0])?;
        let quadratic = masks.round_field(exchange, || coefficients.unwrap()[1])?;
        let x = exchange.scalar()?;
        claim.scale(x);
        claim.add_scaled(&constant, Gf::ONE);
        claim.add_scaled(&quadratic, x * (Gf::ONE + x));
        point.push(x);
        coefficients = ProductTables::round(&mut tables, source.as_ref(), &point);
    }
    let clear = source.as_ref().map(|source| {
        tables
            .as_ref()
            .map_or_else(|| source.single(), |tables| tables.terminal(&point))
    });
    // The temporary product layer writes its weights where the right
    // factors were, a table of half the products.
    let spare = tables.map_or_else(Vec::new, |tables| tables.right);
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
            spare,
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
    // A finished table of the gate sumcheck, for its allocation.
    spare: Vec<Gf>,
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
        spare,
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
        // The gate sumcheck's table is of no use to this layer, whose
        // weights stay the rows that they are products of.
        drop(spare);
        let hidden = match operands {
            Some(_) => Some(plan.temporary_weights(
                (&gates.lo, &gates.hi),
                (&product_weights.lo, &product_weights.hi),
            )?),
            None => None,
        };
        let witness = operands
            .zip(hidden.as_ref())
            .map(|(operands, weights)| LayerSource {
                operands: ContiguousOperands {
                    operands,
                    start: products,
                },
                weights,
                scale: inverse,
            });
        let count = relation.temporary_count();
        let layer = reduce_layer(exchange, &mut masks, &mut linear, 1, count, witness)?;
        let (target, mask_weights) = masks.finish(exchange, linear)?;
        let bindings = circuit
            .separated
            .map(|p| BindingWeights::new(p, &mut exchange.transcript));
        let (binary, target) = grouped_claim(
            circuit,
            (&gates, &product_weights, scale),
            (layer, hidden.as_ref()),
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
        let witness = operands.map(|operands| ProductSource {
            len: nodes.len(),
            operands: move |i: usize| operands.get(products + nodes[i] as usize),
            low: &derived[..],
            high: &[Gf::ONE][..],
            index: move |i: usize| (relation.hidden[nodes[i] as usize].derived_index as usize, 0),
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
    source: Option<impl Products>,
) -> Option<LayerChallenge> {
    let initial = source.as_ref().map(Products::first_round);
    let mut child = masks.round_field(exchange, || initial.unwrap()[0])?;
    linear.add_scaled(&child, Gf::ONE);
    let mut coords = Vec::new();
    let mut pair = initial.map(|[_, c0, c2]| [c0, c2]);
    let mut tables = None;
    for _ in 0..arity(count) {
        let constant = masks.round_field(exchange, || pair.unwrap()[0])?;
        let quadratic = masks.round_field(exchange, || pair.unwrap()[1])?;
        let x = exchange.scalar()?;
        child.scale(x);
        child.add_scaled(&constant, Gf::ONE);
        child.add_scaled(&quadratic, x * (Gf::ONE + x));
        coords.push(x);
        pair = ProductTables::round(&mut tables, source.as_ref(), &coords);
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
/// the gates and products carry `scale`. The prover has the layer's weights,
/// which were made from them.
#[cfg(feature = "std")]
fn grouped_claim<'a>(
    circuit: &MaskedCircuit<'a>,
    (gates, product_weights, scale): (&GateWeights, &GateWeights, Gf),
    (layer, weights): (LayerChallenge, Option<&TemporaryWeights>),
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
        weights,
    )?;
    let inverse = scale.inverse();
    target += constant * inverse;
    if let Some(b) = &bindings {
        target += b.constant();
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

trait ProductOperands: Sync {
    fn pair(&self, index: usize) -> [bool; 2];

    fn contiguous(&self) -> Option<ContiguousOperands<'_>> {
        None
    }

    fn left_bits(&self, len: usize) -> Vec<u8> {
        (0..len)
            .step_by(u8::BITS as usize)
            .map(|first| {
                (first..len).take(u8::BITS as usize).fold(0, |byte, i| {
                    byte | (u8::from(self.pair(i)[0]) << (i - first))
                })
            })
            .collect()
    }
}

impl<T: Fn(usize) -> [bool; 2] + Sync> ProductOperands for T {
    fn pair(&self, index: usize) -> [bool; 2] {
        self(index)
    }
}

#[derive(Clone, Copy)]
struct ContiguousOperands<'a> {
    operands: &'a Operands,
    start: usize,
}

impl ProductOperands for ContiguousOperands<'_> {
    fn pair(&self, index: usize) -> [bool; 2] {
        self.operands.get(self.start + index)
    }

    fn contiguous(&self) -> Option<ContiguousOperands<'_>> {
        Some(*self)
    }

    fn left_bits(&self, len: usize) -> Vec<u8> {
        self.operands.left_bits(self.start..self.start + len)
    }
}

/// Where the weight of each product is: the entry and the row of product `i`.
/// A worker asks for the products of a stretch in order, and `Cursor` is
/// what it keeps from one to the next.
trait ProductIndex: Sync {
    type Cursor: Default + Send;

    fn at(&self, cursor: &mut Self::Cursor, i: usize) -> (usize, usize);

    /// Where the weight of product `i` is, if the `count` products from it
    /// have consecutive entries in one row.
    #[inline]
    fn consecutive(
        &self,
        _cursor: &mut Self::Cursor,
        _i: usize,
        _count: usize,
    ) -> Option<(usize, usize)> {
        None
    }
}

impl<T: Fn(usize) -> (usize, usize) + Sync> ProductIndex for T {
    type Cursor = ();

    #[inline]
    fn at(&self, (): &mut (), i: usize) -> (usize, usize) {
        self(i)
    }
}

/// The weights of the gate sumcheck's products: the gate of each product,
/// split into the entry and the row of its weight.
struct GateIndex<'a> {
    #[cfg(feature = "std")]
    runs: Option<&'a crate::circuit::binary_circuit::projection::ProductRuns>,
    gates: &'a [u32],
    mask: usize,
    split: usize,
}

impl ProductIndex for GateIndex<'_> {
    #[cfg(feature = "std")]
    type Cursor = crate::circuit::binary_circuit::projection::RunCursor;
    #[cfg(not(feature = "std"))]
    type Cursor = ();

    #[inline]
    fn at(&self, cursor: &mut Self::Cursor, i: usize) -> (usize, usize) {
        #[cfg(feature = "std")]
        if let Some(runs) = self.runs {
            let gate = runs.gate(cursor, i);
            return (gate & self.mask, gate >> self.split);
        }
        let _ = cursor;
        let gate = self.gates[i] as usize;
        (gate & self.mask, gate >> self.split)
    }

    #[inline]
    fn consecutive(
        &self,
        cursor: &mut Self::Cursor,
        i: usize,
        count: usize,
    ) -> Option<(usize, usize)> {
        #[cfg(feature = "std")]
        {
            let gate = self.runs?.consecutive(cursor, i, count)?;
            let entry = gate & self.mask;
            // The gates of a row are its entries in order.
            (count <= self.mask + 1 - entry).then_some((entry, gate >> self.split))
        }
        #[cfg(not(feature = "std"))]
        {
            let _ = (cursor, i, count);
            None
        }
    }
}

/// The weights of products that are in the order of the products, in one row.
#[cfg(feature = "std")]
struct InOrder;

#[cfg(feature = "std")]
impl ProductIndex for InOrder {
    type Cursor = ();

    #[inline]
    fn at(&self, (): &mut (), i: usize) -> (usize, usize) {
        (i, 0)
    }

    #[inline]
    fn consecutive(&self, (): &mut (), i: usize, _count: usize) -> Option<(usize, usize)> {
        Some((i, 0))
    }
}

/// The first sumcheck round can read Boolean operands directly. Allocate the
/// field tables only once those Boolean pairs have been bound.
///
/// The weight of product `i` is `low[entry] * high[row]`, where `index(i)` is
/// `(entry, row)`. The products of a row are adjacent in the gate sumcheck, so
/// each pass adds up entries and multiplies a row's sum by its factor once.
struct ProductSource<'a, O, I> {
    len: usize,
    operands: O,
    low: &'a [Gf],
    high: &'a [Gf],
    index: I,
}

impl<O: ProductOperands, I: ProductIndex> ProductSource<'_, O, I> {
    /// The two factors of a source with at most one product, which has no
    /// rounds.
    fn single(&self) -> [Gf; 2] {
        let ([left, _], [right, _]) = self.pair(0);
        [
            if left { Gf::ONE } else { Gf::ZERO },
            right.map_or(Gf::ZERO, |(entry, row)| self.low[entry] * self.high[row]),
        ]
    }

    /// The left bits of a pair, and the entry and row of each product whose
    /// right bit is set.
    #[inline]
    fn pair(&self, pair: usize) -> ([bool; 2], [Option<(usize, usize)>; 2]) {
        let mut left = [false; 2];
        let mut right = [None; 2];
        for (lane, i) in (2 * pair..self.len).take(2).enumerate() {
            let operand = self.operands.pair(i);
            left[lane] = operand[0];
            if operand[1] {
                right[lane] = Some(self.index.at(&mut I::Cursor::default(), i));
            }
        }
        (left, right)
    }

    fn first_round(&self) -> [Gf; 3] {
        let pairs = self.len.div_ceil(2);
        (0..pairs.div_ceil(PAIRS_PER_TASK))
            .into_par_iter()
            .map(|task| {
                let first = task * PAIRS_PER_TASK;
                // The sum at one, the constant and the quadratic coefficient.
                let mut totals: [ProductSum; 3] = Default::default();
                let mut sums = [Gf::ZERO; 3];
                let mut current = 0;
                let mut cursor = I::Cursor::default();
                let end = (first + PAIRS_PER_TASK).min(pairs);
                let mut add = |(entry, row), at_one, constant, quadratic| {
                    if row != current {
                        for (total, sum) in totals.iter_mut().zip(&mut sums) {
                            total.add(core::mem::take(sum), self.high[current]);
                        }
                        current = row;
                    }
                    let weight = self.low[entry];
                    if at_one {
                        sums[0] += weight;
                    }
                    if constant {
                        sums[1] += weight;
                    }
                    if quadratic {
                        sums[2] += weight;
                    }
                };
                if let Some(packed) = self.operands.contiguous() {
                    let end = (2 * end).min(self.len);
                    // The lane-zero left bits of adjacent products.
                    const EVEN_LEFT: u64 = 0x1111_1111_1111_1111;
                    for start in (2 * first..end).step_by(Operands::PAIRS) {
                        let count = (end - start).min(Operands::PAIRS);
                        let word = packed.operands.word_at(packed.start + start);
                        let word = word & (u64::MAX >> (2 * (Operands::PAIRS - count)));
                        let left = word & Operands::LEFT_MASK;
                        let right = (word >> 1) & Operands::LEFT_MASK;
                        // The quadratic coefficient selects the right bits of
                        // both products whose two left bits differ.
                        let difference = (left ^ (left >> 2)) & EVEN_LEFT;
                        let quadratic = difference | (difference << 2);
                        let mut used = right & (left | quadratic);
                        if used == 0 {
                            continue;
                        }
                        // The weights of a word's products are most often
                        // next to each other.
                        let together = self.index.consecutive(&mut cursor, start, count);
                        while used != 0 {
                            let shift = used.trailing_zeros() as usize;
                            let bit = 1u64 << shift;
                            used &= used - 1;
                            let place = match together {
                                Some((entry, row)) => (entry + shift / 2, row),
                                None => self.index.at(&mut cursor, start + shift / 2),
                            };
                            add(
                                place,
                                left & bit != 0,
                                left & EVEN_LEFT & bit != 0,
                                quadratic & bit != 0,
                            );
                        }
                    }
                } else {
                    for pair in first..end {
                        let ([a0, a1], right) = self.pair(pair);
                        for (lane, product) in right.into_iter().enumerate() {
                            if let Some(product) = product {
                                let at_one = [a0, a1][lane];
                                add(product, at_one, at_one && lane == 0, a0 ^ a1);
                            }
                        }
                    }
                }
                let mut round = [Gf::ZERO; 3];
                for ((out, mut total), sum) in round.iter_mut().zip(totals).zip(sums) {
                    total.add(sum, self.high[current]);
                    *out = total.sum();
                }
                round
            })
            .the_best_reduce(
                || [Gf::ZERO; 3],
                |a, b| core::array::from_fn(|i| a[i] + b[i]),
            )
    }

    /// The entries as the first and the second product of a pair have them
    /// once bound at `at`, with the factors `1 + at` and `at`. A table of
    /// bound entries pays for itself when the products outnumber it.
    fn bound_entries(&self, at: Gf) -> Option<[Vec<Gf>; 2]> {
        (4 * self.low.len() <= self.len).then(|| {
            let hi: Vec<Gf> = self.low.iter().map(|&entry| entry * at).collect();
            let lo: Vec<Gf> = self
                .low
                .iter()
                .zip(&hi)
                .map(|(&entry, &hi)| entry + hi)
                .collect();
            [lo, hi]
        })
    }

    /// The right factor, bound at `at`, of the pair whose first product is
    /// `i`, from the right bit of each of its products. `tables` are the
    /// bound entries, if they were made.
    #[inline]
    fn bound_pair(
        &self,
        tables: Option<&[Vec<Gf>; 2]>,
        state: &mut PairState<I::Cursor>,
        at: Gf,
        i: usize,
        bits: [bool; 2],
    ) -> Gf {
        let (e0, r0) = self.index.at(&mut state.cursor, i);
        let second = (i + 1 != self.len).then(|| self.index.at(&mut state.cursor, i + 1));
        if let Some([lo, hi]) = tables {
            let first = Self::select(lo[e0], bits[0]);
            let Some((e1, r1)) = second else {
                return first * self.high[r0];
            };
            let second = Self::select(hi[e1], bits[1]);
            // The products of a pair are in one row but for the pair
            // that spans two.
            return if r0 == r1 {
                (first + second) * self.high[r0]
            } else {
                first * self.high[r0] + second * self.high[r1]
            };
        }
        // A pair is `b0 * h0 * (1 + at) + b1 * h1 * at` for its entries
        // `b` and row factors `h`.
        let mut sum = ProductSum::default();
        sum.add(
            Self::select(self.low[e0], bits[0]),
            state.scales(self.high, r0, at)[0],
        );
        if let Some((e1, r1)) = second {
            sum.add(
                Self::select(self.low[e1], bits[1]),
                state.scales(self.high, r1, at)[1],
            );
        }
        sum.sum()
    }

    /// The operands, if the two rounds after the first are read from them:
    /// they are packed, and the products outnumber the entries enough for
    /// tables of bound entries.
    fn two_rounds(&self) -> Option<ContiguousOperands<'_>> {
        (self.len >= 2 * Operands::PAIRS && 4 * self.low.len() <= self.len)
            .then(|| self.operands.contiguous())
            .flatten()
    }

    /// [`Products::second_round`]: what [`ProductTables::packed_round`]
    /// gives for the table of [`Self::bound_right`], without the table.
    ///
    /// The right factor of a pair is a sum of entries times its row's
    /// factor, and the round adds up the right factors that each pattern of
    /// left bits multiplies. So a row's sums are of entries, and take its
    /// factor once for each pattern.
    fn second_round(&self, at: Gf) -> Option<[Gf; 2]> {
        const WORD: usize = Operands::PAIRS;
        const PATTERNS: usize = 4;
        let packed = self.two_rounds()?;
        let tables = self.bound_entries(at)?;
        let [lo, hi] = &tables;
        let words = self.len.div_ceil(WORD);
        let words_per_task = 2 * PAIRS_PER_TASK / WORD;
        let sums = (0..words.div_ceil(words_per_task))
            .into_par_iter()
            .map(|task| {
                let mut state = PairState::default();
                // The sums for the constant and the quadratic coefficient:
                // those of the entries of the row in hand, those of the rows
                // before it with their factors, and those of the pairs that
                // were bound one at a time.
                let mut entries = [[Gf::ZERO; PATTERNS]; 2];
                let mut rows: [[ProductSum; PATTERNS]; 2] = Default::default();
                let mut pairs = [[Gf::ZERO; PATTERNS]; 2];
                let mut current = 0;
                for word in (task * words_per_task..words).take(words_per_task) {
                    let first = word * WORD;
                    let count = (self.len - first).min(WORD);
                    let bits = packed.operands.word_at(packed.start + first)
                        & (u64::MAX >> (2 * (WORD - count)));
                    // The left and the right bit of the word's product `j`.
                    let left = |j: usize| (bits >> (2 * j)) as usize & 1;
                    let right = |j: usize| (bits >> (2 * j + 1)) & 1 != 0;
                    // The two left bits of the pair from product `j`.
                    let pattern = |j: usize| left(j) | (left(j + 1) << 1);
                    let together = (count == WORD)
                        .then(|| self.index.consecutive(&mut state.cursor, first, WORD))
                        .flatten();
                    if let Some((entry, row)) = together
                        && let Some(lo) = lo.get(entry..).and_then(<[Gf]>::first_chunk::<WORD>)
                        && let Some(hi) = hi.get(entry..).and_then(<[Gf]>::first_chunk::<WORD>)
                    {
                        if row != current {
                            for (rows, entries) in rows.iter_mut().zip(&mut entries) {
                                for (sum, entries) in rows.iter_mut().zip(entries).skip(1) {
                                    sum.add(core::mem::take(entries), self.high[current]);
                                }
                            }
                            current = row;
                        }
                        for j in (0..WORD).step_by(4) {
                            let first = Self::select(lo[j], right(j))
                                + Self::select(hi[j + 1], right(j + 1));
                            let second = Self::select(lo[j + 2], right(j + 2))
                                + Self::select(hi[j + 3], right(j + 3));
                            entries[0][pattern(j)] += first;
                            entries[1][pattern(j) ^ pattern(j + 2)] += first + second;
                        }
                        continue;
                    }
                    for j in (0..count).step_by(4) {
                        let mut pair = |j: usize| {
                            if j >= count {
                                return Gf::ZERO;
                            }
                            let second = j + 1 != count && right(j + 1);
                            self.bound_pair(
                                Some(&tables),
                                &mut state,
                                at,
                                first + j,
                                [right(j), second],
                            )
                        };
                        let (first, second) = (pair(j), pair(j + 2));
                        // The left bits past the last product are zero.
                        let second_pattern = if j + 2 < WORD { pattern(j + 2) } else { 0 };
                        pairs[0][pattern(j)] += first;
                        pairs[1][pattern(j) ^ second_pattern] += first + second;
                    }
                }
                let mut sums = pairs;
                for ((sums, rows), entries) in sums.iter_mut().zip(rows).zip(entries) {
                    for ((sum, mut row), entries) in sums.iter_mut().zip(rows).zip(entries) {
                        row.add(entries, self.high[current]);
                        *sum += row.sum();
                    }
                }
                sums
            })
            .the_best_reduce(
                || [[Gf::ZERO; PATTERNS]; 2],
                |a, b| core::array::from_fn(|i| core::array::from_fn(|j| a[i][j] + b[i][j])),
            );
        let lookup = ProductTables::lookup(&[at]);
        Some(sums.map(|sums| {
            let mut total = ProductSum::default();
            total.add_pairs(&lookup[1..PATTERNS], &sums[1..]);
            total.sum()
        }))
    }

    /// [`Products::bound_twice`]: the table of [`Self::bound_right`] at the
    /// first challenge, bound at the second, from the operands. Four tables
    /// of entries have both factors, and the four products that a value binds
    /// take their row's factor once.
    fn bound_twice(&self, [at, next]: [Gf; 2]) -> Vec<Gf> {
        const WORD: usize = Operands::PAIRS;
        const FOURS: usize = WORD / 4;
        let (Some(packed), Some(tables)) = (self.two_rounds(), self.bound_entries(at)) else {
            let mut right = self.bound_right(at);
            ProductTables::bind_right_pairs(&mut right, next);
            return right;
        };
        // The entries as each of four products has them once bound twice.
        let twice: [Vec<Gf>; 4] = core::array::from_fn(|k| {
            let factor = if k < 2 { Gf::ONE + next } else { next };
            tables[k % 2].iter().map(|&entry| entry * factor).collect()
        });
        let word = |state: &mut PairState<I::Cursor>, word: usize| {
            let first = word * WORD;
            let count = (self.len - first).min(WORD);
            let bits = packed.operands.word_at(packed.start + first) >> 1;
            // The right bit of the word's product `j`.
            let bit = |j: usize| (bits >> (2 * j)) & 1 != 0;
            let mut values = [Gf::ZERO; FOURS];
            let together = (count == WORD)
                .then(|| self.index.consecutive(&mut state.cursor, first, WORD))
                .flatten();
            let entries =
                |k: usize| -> Option<&[Gf; WORD]> { twice[k].get(together?.0..)?.first_chunk() };
            if let Some((_, row)) = together
                && let (Some(a), Some(b), Some(c), Some(d)) =
                    (entries(0), entries(1), entries(2), entries(3))
            {
                let entries = [a, b, c, d];
                let scale = self.high[row];
                for (four, value) in values.iter_mut().enumerate() {
                    let mut sum = Gf::ZERO;
                    for (k, entries) in entries.iter().enumerate() {
                        sum += Self::select(entries[4 * four + k], bit(4 * four + k));
                    }
                    *value = sum * scale;
                }
                return values;
            }
            for (four, value) in values.iter_mut().enumerate().take(count.div_ceil(4)) {
                let mut pair = |j: usize| {
                    if j >= count {
                        return Gf::ZERO;
                    }
                    let second = j + 1 != count && bit(j + 1);
                    self.bound_pair(Some(&tables), state, at, first + j, [bit(j), second])
                };
                *value = interpolate(pair(4 * four), pair(4 * four + 2), next);
            }
            values
        };
        let words = self.len.div_ceil(WORD);
        #[cfg(feature = "multicore")]
        let values: Vec<[Gf; FOURS]> = (0..words)
            .into_par_iter()
            .with_min_len(2 * PAIRS_PER_TASK / WORD)
            .map_init(PairState::default, word)
            .collect();
        #[cfg(not(feature = "multicore"))]
        let values: Vec<[Gf; FOURS]> = {
            let mut state = PairState::default();
            (0..words).map(|i| word(&mut state, i)).collect()
        };
        let mut values = values.into_flattened();
        values.truncate(self.len.div_ceil(4));
        values
    }

    /// The right factors of each pair of products, bound at `at`.
    ///
    /// The right bits of a pair are witness data, so they select its entries
    /// with a mask and no branch depends on them.
    fn bound_right(&self, at: Gf) -> Vec<Gf> {
        let tables = self.bound_entries(at);
        let tables = tables.as_ref();
        let pair = |state: &mut PairState<I::Cursor>, i: usize, bits: [bool; 2]| {
            self.bound_pair(tables, state, at, i, bits)
        };
        let Some(packed) = self.operands.contiguous() else {
            return self.for_each_pair(PairState::default, |state, i| {
                let second = i + 1 != self.len && self.operands.pair(i + 1)[1];
                pair(state, i, [self.operands.pair(i)[1], second])
            });
        };

        // The operands are packed a word of products at a time, and the
        // weights of a word's products are most often next to each other.
        // Then a word's pairs read the weights in order and share a row.
        const WORD: usize = Operands::PAIRS;
        const PAIRS: usize = WORD / 2;
        let word = |state: &mut PairState<I::Cursor>, word: usize| {
            let first = word * WORD;
            let count = (self.len - first).min(WORD);
            let bits = packed.operands.word_at(packed.start + first) >> 1;
            // The right bit of the word's product `j`.
            let bit = |j: usize| (bits >> (2 * j)) & 1 != 0;
            let mut values = [Gf::ZERO; PAIRS];
            let together = (count == WORD)
                .then(|| self.index.consecutive(&mut state.cursor, first, WORD))
                .flatten();
            if let Some((entry, row)) = together {
                if let Some([lo, hi]) = tables
                    && let Some(lo) = lo.get(entry..).and_then(<[Gf]>::first_chunk::<WORD>)
                    && let Some(hi) = hi.get(entry..).and_then(<[Gf]>::first_chunk::<WORD>)
                {
                    let scale = self.high[row];
                    for (j, value) in values.iter_mut().enumerate() {
                        let first = Self::select(lo[2 * j], bit(2 * j));
                        let second = Self::select(hi[2 * j + 1], bit(2 * j + 1));
                        *value = (first + second) * scale;
                    }
                    return values;
                }
                if tables.is_none()
                    && let Some(low) = self.low.get(entry..).and_then(<[Gf]>::first_chunk::<WORD>)
                {
                    let [first, second] = state.scales(self.high, row, at);
                    for (j, value) in values.iter_mut().enumerate() {
                        let mut sum = ProductSum::default();
                        sum.add(Self::select(low[2 * j], bit(2 * j)), first);
                        sum.add(Self::select(low[2 * j + 1], bit(2 * j + 1)), second);
                        *value = sum.sum();
                    }
                    return values;
                }
            }
            for (j, value) in values.iter_mut().enumerate().take(count.div_ceil(2)) {
                let second = 2 * j + 1 != count && bit(2 * j + 1);
                *value = pair(state, first + 2 * j, [bit(2 * j), second]);
            }
            values
        };
        let words = self.len.div_ceil(WORD);
        #[cfg(feature = "multicore")]
        let values: Vec<[Gf; PAIRS]> = (0..words)
            .into_par_iter()
            .with_min_len(PAIRS_PER_TASK / PAIRS)
            .map_init(PairState::default, word)
            .collect();
        #[cfg(not(feature = "multicore"))]
        let values: Vec<[Gf; PAIRS]> = {
            let mut state = PairState::default();
            (0..words).map(|i| word(&mut state, i)).collect()
        };
        let mut values = values.into_flattened();
        values.truncate(self.len.div_ceil(2));
        values
    }

    /// `value` if `bit` is set, without a branch on it.
    #[inline(always)]
    fn select(value: Gf, bit: bool) -> Gf {
        Gf::from_bits(value.bits() & 0u128.wrapping_sub(u128::from(bit)))
    }

    /// The value of each pair of products from `value`, which is given the
    /// pair's first product, and the state that `state` made for the run of
    /// pairs that a worker takes.
    fn for_each_pair<S>(
        &self,
        state: impl Fn() -> S + Send + Sync,
        value: impl Fn(&mut S, usize) -> Gf + Send + Sync,
    ) -> Vec<Gf> {
        let pairs = self.len.div_ceil(2);
        #[cfg(feature = "multicore")]
        {
            (0..pairs)
                .into_par_iter()
                .with_min_len(PAIRS_PER_TASK)
                .map_init(state, |state, pair| value(state, 2 * pair))
                .collect()
        }
        #[cfg(not(feature = "multicore"))]
        {
            let mut state = state();
            (0..pairs).map(|pair| value(&mut state, 2 * pair)).collect()
        }
    }
}

/// The products that a sumcheck adds up, for the passes that read them before
/// their tables are folded: a left bit of each, and a right factor that is
/// its weight if its right bit is set.
trait Products {
    /// The left bit of each product, a bit for each in order.
    fn left_bits(&self) -> Vec<u8>;

    /// The two factors of at most one product, which has no rounds.
    fn single(&self) -> [Gf; 2];

    /// The sum of the products, then the constant and the quadratic
    /// coefficient of the first round.
    fn first_round(&self) -> [Gf; 3];

    /// The right factors of each pair of products, bound at `at`.
    fn bound_right(&self, at: Gf) -> Vec<Gf>;

    /// The round after the first challenge `at`, if the products give it
    /// without a table of their bound right factors. The table is then made
    /// after the second challenge, at half the size, by [`Self::bound_twice`].
    fn second_round(&self, _at: Gf) -> Option<[Gf; 2]> {
        None
    }

    /// The right factors of each four products, bound at the two challenges
    /// of `point`.
    fn bound_twice(&self, point: [Gf; 2]) -> Vec<Gf> {
        let mut right = self.bound_right(point[0]);
        ProductTables::bind_right_pairs(&mut right, point[1]);
        right
    }
}

impl<O: ProductOperands, I: ProductIndex> Products for ProductSource<'_, O, I> {
    fn left_bits(&self) -> Vec<u8> {
        self.operands.left_bits(self.len)
    }

    fn single(&self) -> [Gf; 2] {
        self.single()
    }

    fn first_round(&self) -> [Gf; 3] {
        self.first_round()
    }

    fn bound_right(&self, at: Gf) -> Vec<Gf> {
        self.bound_right(at)
    }

    fn second_round(&self, at: Gf) -> Option<[Gf; 2]> {
        self.second_round(at)
    }

    fn bound_twice(&self, point: [Gf; 2]) -> Vec<Gf> {
        self.bound_twice(point)
    }
}

/// The temporary products of a plan: their operands after those of the other
/// products, and weights that all lack the factor `scale`.
///
/// The weights of a group are rows of lanes, and a weight is three products
/// of a term of its row and a term of its lane. The passes read the rows
/// without making each weight: a sum of weights in a row takes the three
/// products once, of the row's terms and the sums of the lanes' terms.
#[cfg(feature = "std")]
struct LayerSource<'a> {
    operands: ContiguousOperands<'a>,
    weights: &'a TemporaryWeights,
    scale: Gf,
}

#[cfg(feature = "std")]
impl LayerSource<'_> {
    const EVEN_PRODUCTS: u32 = 0x5555_5555;

    /// The operands of the products from product `start` of the layer.
    fn operands_from(&self, start: usize) -> ContiguousOperands<'_> {
        ContiguousOperands {
            operands: self.operands.operands,
            start: self.operands.start + start,
        }
    }

    /// The products of a stretch that has a weight for each, from `start`.
    fn each<'a>(
        &'a self,
        start: usize,
        weights: &'a [Gf],
    ) -> ProductSource<'a, ContiguousOperands<'a>, InOrder> {
        ProductSource {
            len: weights.len(),
            operands: self.operands_from(start),
            low: weights,
            high: core::slice::from_ref(&self.scale),
            index: InOrder,
        }
    }

    /// Whether every stretch starts at a multiple of four products. The four
    /// products that a table bound twice joins are then in one stretch, so
    /// the stretches are bound one at a time.
    fn in_fours(&self) -> bool {
        self.weights.regions().iter().all(|(start, weights)| {
            #[cfg(feature = "benchmark-slab-layout")]
            if matches!(
                weights,
                RegionWeights::SlabCopy { .. } | RegionWeights::Zero(_)
            ) {
                return false;
            }
            let _ = weights;
            start % 4 == 0
        })
    }

    /// For each four lanes of a group, the sum of the entries of each set of
    /// them, with the set as the index: sixteen sums of three terms. `entry`
    /// gives a lane's.
    fn sums_of_fours(lanes: usize, entry: impl Fn(usize) -> [Gf; 3]) -> Vec<[Gf; 3]> {
        const SETS: usize = 16;
        let mut tables = vec![[Gf::ZERO; 3]; lanes / 4 * SETS];
        for lane in 0..lanes {
            let (table, entry) = (&mut tables[lane / 4 * SETS..][..SETS], entry(lane));
            let bit = 1 << (lane % 4);
            for set in 0..bit {
                table[bit + set] = core::array::from_fn(|t| table[set][t] + entry[t]);
            }
        }
        tables
    }

    /// The weights of a stretch that is not a group of four lanes or more,
    /// one for each product and without the layer's scale, as [`Self::each`]
    /// takes them.
    fn dense(&self, start: usize, weights: &RegionWeights) -> Vec<Gf> {
        (start..start + weights.len())
            .map(|i| self.weights.at(i))
            .collect()
    }

    /// [`Products::second_round`] for the rows of a group from `start`, of
    /// four lanes or more: what [`ProductTables::packed_round`] gives for
    /// their part of the table of [`Products::bound_right`], without the
    /// table.
    ///
    /// A bound right factor is a sum over its lanes of their scales, and the
    /// round adds up the right factors that each pattern of left bits
    /// multiplies. So a row's sums are of scales, which four lanes give by a
    /// table of their sets, and take the row's terms once for each pattern.
    fn second_round_of_rows(
        &self,
        start: usize,
        rows: &[[Gf; 3]],
        scales: &[[Gf; 3]],
        at: Gf,
    ) -> [Gf; 2] {
        const WORD: usize = Operands::PAIRS;
        const PATTERNS: usize = 4;
        let width = scales.len();
        // A pair has its first product's weight times one more than the
        // challenge, and its second product's times the challenge.
        let tables = Self::sums_of_fours(width, |lane| {
            let factor = self.scale * if lane % 2 == 0 { Gf::ONE + at } else { at };
            scales[lane].map(|term| term * factor)
        });
        let operands = self.operands_from(start);
        let rows_per_task = (2 * PAIRS_PER_TASK / width).max(1);
        let sums = (0..rows.len().div_ceil(rows_per_task))
            .into_par_iter()
            .map(|task| {
                let first = task * rows_per_task;
                // For the constant and the quadratic coefficient, the right
                // factors that each pattern of two left bits multiplies.
                let mut totals: [[ProductSum; PATTERNS]; 2] = Default::default();
                for (row, terms) in rows.iter().enumerate().skip(first).take(rows_per_task) {
                    let mut sums = [[[Gf::ZERO; 3]; PATTERNS]; 2];
                    for word in 0..width.div_ceil(WORD) {
                        let count = (width - word * WORD).min(WORD);
                        let product = operands.start + row * width + word * WORD;
                        let [left, right] = operands.operands.sides(product, count);
                        let (tables, _) = tables[word * WORD / 4 * 16..].as_chunks::<16>();
                        for (four, table) in tables.iter().take(count / 4).enumerate() {
                            let left = (left >> (4 * four)) as usize & 0xf;
                            let right = (right >> (4 * four)) as usize & 0xf;
                            // The left bits of the first pair, and those of
                            // the second.
                            let (first, second) = (left & 3, left >> 2);
                            let [constant, quadratic] = &mut sums;
                            for t in 0..3 {
                                constant[first][t] += table[right & 3][t];
                                quadratic[first ^ second][t] += table[right][t];
                            }
                        }
                    }
                    for (totals, sums) in totals.iter_mut().zip(&sums) {
                        for (total, sum) in totals.iter_mut().zip(sums).skip(1) {
                            for (&term, &sum) in terms.iter().zip(sum) {
                                total.add(term, sum);
                            }
                        }
                    }
                }
                totals.map(|totals| totals.map(ProductSum::sum))
            })
            .the_best_reduce(
                || [[Gf::ZERO; PATTERNS]; 2],
                |a, b| core::array::from_fn(|i| core::array::from_fn(|j| a[i][j] + b[i][j])),
            );
        let lookup = ProductTables::lookup(&[at]);
        sums.map(|sums| {
            let mut total = ProductSum::default();
            total.add_pairs(&lookup[1..PATTERNS], &sums[1..]);
            total.sum()
        })
    }

    /// For each stretch that is a group of four lanes or more, the sums of
    /// the scales of each set of four lanes, as each lane has them once bound
    /// at the two challenges: what [`Self::bound_twice_at`] reads.
    fn twice_bound_fours(&self, [at, next]: [Gf; 2]) -> Vec<Vec<[Gf; 3]>> {
        (self.weights.regions().iter())
            .map(|(_, weights)| match weights {
                RegionWeights::Rows { scales, .. } if scales.len() >= 4 => {
                    Self::sums_of_fours(scales.len(), |lane| {
                        let first = if lane % 2 == 0 { Gf::ONE + at } else { at };
                        let second = if lane % 4 < 2 { Gf::ONE + next } else { next };
                        let factor = self.scale * first * second;
                        scales[lane].map(|term| term * factor)
                    })
                }
                _ => Vec::new(),
            })
            .collect()
    }

    /// The value of [`Products::bound_twice`] for the four products from
    /// product `4 * four`, which are in one stretch: `region` is where a
    /// worker last found one, and `tables` are of [`Self::twice_bound_fours`].
    ///
    /// In a group, four lanes give the sum of their scales by the table of
    /// their sets, and the value takes its row's terms once.
    #[inline]
    fn bound_twice_at(
        &self,
        tables: &[Vec<[Gf; 3]>],
        [at, next]: [Gf; 2],
        region: &mut usize,
        four: usize,
    ) -> Gf {
        let regions = self.weights.regions();
        let first = 4 * four;
        let end =
            |region: usize| (regions.get(region + 1)).map_or(self.weights.len(), |next| next.0);
        if first < regions[*region].0 {
            *region = 0;
        }
        while first >= end(*region) {
            *region += 1;
        }
        let (start, weights) = &regions[*region];
        let count = (end(*region) - first).min(4);
        let [_, bits] = (self.operands.operands).sides(self.operands.start + first, count);
        if let RegionWeights::Rows { rows, scales } = weights
            && scales.len() >= 4
        {
            let product = first - start;
            let lane = product & (scales.len() - 1);
            let sums = &tables[*region][lane / 4 * 16 + bits as usize];
            let mut sum = ProductSum::default();
            for (&term, &scale) in rows[product >> scales.len().trailing_zeros()]
                .iter()
                .zip(sums)
            {
                sum.add(term, scale);
            }
            return sum.sum();
        }
        // The two pairs, each bound at the first challenge. A right bit is
        // witness data, so it selects a weight with a mask and no branch
        // depends on it.
        let weight = |k: usize| {
            if k >= count {
                return Gf::ZERO;
            }
            let mask = 0u128.wrapping_sub(u128::from(bits >> k & 1));
            Gf::from_bits(self.weights.at(first + k).bits() & mask) * self.scale
        };
        let pair = |k: usize| interpolate(weight(k), weight(k + 1), at);
        interpolate(pair(0), pair(2), next)
    }

    /// Accumulate the three local terms of a slab copy before taking its scales.
    #[cfg(feature = "benchmark-slab-layout")]
    fn first_round_of_copy(&self, start: usize, rows: &[[Gf; 3]], scales: &[Gf; 3]) -> [Gf; 3] {
        const WORD: usize = Operands::PAIRS;
        let operands = self.operands_from(start);
        let mut sums = [[Gf::ZERO; 3]; 3];
        for (word, rows) in rows.chunks(WORD).enumerate() {
            let [left, right] = operands
                .operands
                .sides(operands.start + word * WORD, rows.len());
            let at_one = left & right;
            let differ = (left ^ (left >> 1)) & Self::EVEN_PRODUCTS;
            let quadratic = (differ | differ << 1) & right;
            for (terms, mut set) in
                sums.iter_mut()
                    .zip([at_one, at_one & Self::EVEN_PRODUCTS, quadratic])
            {
                while set != 0 {
                    let i = set.trailing_zeros() as usize;
                    for (total, &term) in terms.iter_mut().zip(&rows[i]) {
                        *total += term;
                    }
                    set &= set - 1;
                }
            }
        }
        sums.map(|terms| {
            let mut total = ProductSum::default();
            total.add_pairs(&terms, scales);
            total.sum() * self.scale
        })
    }

    /// [`Products::first_round`] for the rows of a group from `start`.
    fn first_round_of_rows(&self, start: usize, rows: &[[Gf; 3]], scales: &[[Gf; 3]]) -> [Gf; 3] {
        const WORD: usize = Operands::PAIRS;
        const BYTE: usize = u8::BITS as usize;
        // The lane-zero bits of adjacent lanes.
        let width = scales.len();
        // The sum of the scales of each set of lanes in a byte of them.
        let mut tables = vec![[Gf::ZERO; 3]; width.div_ceil(BYTE) << BYTE];
        for (lane, scale) in scales.iter().enumerate() {
            let table = &mut tables[(lane / BYTE) << BYTE..][..1 << BYTE];
            let bit = 1 << (lane % BYTE);
            for set in 0..bit {
                table[bit + set] = core::array::from_fn(|t| table[set][t] + scale[t] * self.scale);
            }
        }
        let operands = self.operands_from(start);
        let rows_per_task = (2 * PAIRS_PER_TASK / width).max(1);
        (0..rows.len().div_ceil(rows_per_task))
            .into_par_iter()
            .map(|task| {
                let first = task * rows_per_task;
                let mut totals: [ProductSum; 3] = Default::default();
                for (row, terms) in rows.iter().enumerate().skip(first).take(rows_per_task) {
                    // The lanes whose weights the sum at one, the constant
                    // and the quadratic coefficient add up, as the sums of
                    // their scales.
                    let mut sums = [[Gf::ZERO; 3]; 3];
                    for word in 0..width.div_ceil(WORD) {
                        let count = (width - word * WORD).min(WORD);
                        let product = operands.start + row * width + word * WORD;
                        let [left, right] = operands.operands.sides(product, count);
                        let at_one = left & right;
                        // The quadratic coefficient has the right factors of
                        // both products of a pair whose left bits differ.
                        let differ = (left ^ (left >> 1)) & Self::EVEN_PRODUCTS;
                        let quadratic = (differ | differ << 1) & right;
                        for (sum, lanes) in
                            sums.iter_mut()
                                .zip([at_one, at_one & Self::EVEN_PRODUCTS, quadratic])
                        {
                            for byte in 0..count.div_ceil(BYTE) {
                                let set = (lanes >> (byte * BYTE)) as usize & 0xff;
                                let scales = &tables[((word * WORD / BYTE + byte) << BYTE) + set];
                                for (sum, &scale) in sum.iter_mut().zip(scales) {
                                    *sum += scale;
                                }
                            }
                        }
                    }
                    for (total, sum) in totals.iter_mut().zip(&sums) {
                        for (&term, &sum) in terms.iter().zip(sum) {
                            total.add(term, sum);
                        }
                    }
                }
                totals.map(ProductSum::sum)
            })
            .the_best_reduce(
                || [Gf::ZERO; 3],
                |a, b| core::array::from_fn(|i| a[i] + b[i]),
            )
    }
}

#[cfg(feature = "std")]
impl Products for LayerSource<'_> {
    fn left_bits(&self) -> Vec<u8> {
        self.operands.left_bits(self.weights.len())
    }

    fn single(&self) -> [Gf; 2] {
        if self.weights.len() == 0 {
            return [Gf::ZERO; 2];
        }
        let [left, right] = self.operands.pair(0);
        [
            if left { Gf::ONE } else { Gf::ZERO },
            if right {
                self.weights.at(0) * self.scale
            } else {
                Gf::ZERO
            },
        ]
    }

    fn first_round(&self) -> [Gf; 3] {
        let mut round = [Gf::ZERO; 3];
        for (start, weights) in self.weights.regions() {
            let part = match weights {
                RegionWeights::Rows { rows, scales } => {
                    self.first_round_of_rows(*start, rows, scales)
                }
                #[cfg(feature = "benchmark-slab-layout")]
                RegionWeights::SlabCopy { rows, scales } => {
                    self.first_round_of_copy(*start, rows, scales)
                }
                #[cfg(feature = "benchmark-slab-layout")]
                RegionWeights::Zero(_) => continue,
                RegionWeights::Each(weights) => self.each(*start, weights).first_round(),
            };
            for (total, part) in round.iter_mut().zip(part) {
                *total += part;
            }
        }
        round
    }

    /// The round of each stretch, which are added. A stretch that is not a
    /// group of four lanes or more gives its own from a table.
    fn second_round(&self, at: Gf) -> Option<[Gf; 2]> {
        if !self.in_fours() {
            return None;
        }
        let mut round = [Gf::ZERO; 2];
        for (start, weights) in self.weights.regions() {
            let part = match weights {
                RegionWeights::Rows { rows, scales } if scales.len() >= 4 => {
                    self.second_round_of_rows(*start, rows, scales, at)
                }
                RegionWeights::Each(weights) => {
                    ProductTables::new(&self.each(*start, weights), at).packed_round(&[at])
                }
                #[cfg(feature = "benchmark-slab-layout")]
                RegionWeights::SlabCopy { .. } | RegionWeights::Zero(_) => return None,
                RegionWeights::Rows { .. } => {
                    let dense = self.dense(*start, weights);
                    ProductTables::new(&self.each(*start, &dense), at).packed_round(&[at])
                }
            };
            for (total, part) in round.iter_mut().zip(part) {
                *total += part;
            }
        }
        Some(round)
    }

    /// A value for each four products, from the operands and the weights
    /// with no table bound once before it.
    fn bound_twice(&self, point: [Gf; 2]) -> Vec<Gf> {
        if !self.in_fours() {
            let mut right = self.bound_right(point[0]);
            ProductTables::bind_right_pairs(&mut right, point[1]);
            return right;
        }
        const WORD: usize = Operands::PAIRS;
        const FOURS: usize = WORD / 4;
        let tables = self.twice_bound_fours(point);
        let (len, regions) = (self.weights.len(), self.weights.regions());
        // The values of a word of products. Most words are lanes of one row
        // of a group, or whole rows of it, and read their right bits once.
        let word = |region: &mut usize, word: usize| {
            let first = word * WORD;
            let mut values = [Gf::ZERO; FOURS];
            let end = |region: usize| regions.get(region + 1).map_or(len, |(start, _)| *start);
            if first < regions[*region].0 {
                *region = 0;
            }
            while first >= end(*region) {
                *region += 1;
            }
            let (start, weights) = &regions[*region];
            if let RegionWeights::Rows { rows, scales } = weights
                && scales.len() >= 4
                && first + WORD <= end(*region)
                && (first - start).is_multiple_of(scales.len().min(WORD))
            {
                let [_, bits] = (self.operands.operands).sides(self.operands.start + first, WORD);
                let (width, tables) = (scales.len(), &tables[*region]);
                for (four, value) in values.iter_mut().enumerate() {
                    let product = first - start + 4 * four;
                    let lane = product & (width - 1);
                    let sums = &tables[lane / 4 * 16 + ((bits >> (4 * four)) as usize & 0xf)];
                    let mut sum = ProductSum::default();
                    for (&term, &scale) in rows[product >> width.trailing_zeros()].iter().zip(sums)
                    {
                        sum.add(term, scale);
                    }
                    *value = sum.sum();
                }
                return values;
            }
            let fours = (len - first).min(WORD).div_ceil(4);
            for (four, value) in values.iter_mut().enumerate().take(fours) {
                *value = self.bound_twice_at(&tables, point, region, first / 4 + four);
            }
            values
        };
        let words = len.div_ceil(WORD);
        #[cfg(feature = "multicore")]
        let values: Vec<[Gf; FOURS]> = (0..words)
            .into_par_iter()
            .with_min_len(2 * PAIRS_PER_TASK / WORD)
            .map_init(|| 0, word)
            .collect();
        #[cfg(not(feature = "multicore"))]
        let values: Vec<[Gf; FOURS]> = {
            let mut region = 0;
            (0..words).map(|i| word(&mut region, i)).collect()
        };
        let mut values = values.into_flattened();
        values.truncate(len.div_ceil(4));
        values
    }

    fn bound_right(&self, at: Gf) -> Vec<Gf> {
        const WORD: usize = Operands::PAIRS;
        const PAIRS: usize = WORD / 2;
        let len = self.weights.len();
        let regions = self.weights.regions();
        // The scales of each group's lanes as a pair's two products have
        // them once bound: with the factor `1 + at`, then with `at`.
        let bound: Vec<Vec<[Gf; 3]>> = regions
            .iter()
            .map(|(_, weights)| match weights {
                RegionWeights::Rows { scales, .. } => scales
                    .iter()
                    .enumerate()
                    .map(|(lane, scale)| {
                        let factor = self.scale * if lane % 2 == 0 { Gf::ONE + at } else { at };
                        scale.map(|term| term * factor)
                    })
                    .collect(),
                #[cfg(feature = "benchmark-slab-layout")]
                RegionWeights::SlabCopy { scales, .. } => [Gf::ONE + at, at]
                    .map(|at| scales.map(|term| term * (at * self.scale)))
                    .into(),
                #[cfg(feature = "benchmark-slab-layout")]
                RegionWeights::Zero(_) => Vec::new(),
                RegionWeights::Each(_) => Vec::new(),
            })
            .collect();
        let select = |value: Gf, bit: bool| {
            Gf::from_bits(value.bits() & 0u128.wrapping_sub(u128::from(bit)))
        };
        // The pairs of a word of products. `region` is the stretch of the
        // last word asked for, or the first one.
        let word = |region: &mut usize, word: usize| {
            let first = word * WORD;
            let count = (len - first).min(WORD);
            let bits = self.operands.operands.word_at(self.operands.start + first) >> 1;
            // The right bit of the word's product `j`.
            let bit = |j: usize| (bits >> (2 * j)) & 1 != 0;
            let mut values = [Gf::ZERO; PAIRS];
            let end = |region: usize| regions.get(region + 1).map_or(len, |(start, _)| *start);
            if first < regions[*region].0 {
                *region = 0;
            }
            while first >= end(*region) {
                *region += 1;
            }
            let (start, weights) = &regions[*region];
            if let RegionWeights::Rows { rows, scales } = weights
                && count == WORD
                && first + WORD <= end(*region)
                && (first - start).is_multiple_of(scales.len().min(WORD))
            {
                // A stretch starts at an even product and a row has an even
                // number of lanes, so a pair is two lanes of one row. The
                // word has the lanes of one row, or some whole rows.
                let (bound, width) = (&bound[*region], scales.len());
                let together = width.min(WORD);
                let pairs = values.chunks_exact_mut(together / 2);
                for (part, values) in pairs.enumerate() {
                    let product = first - start + part * together;
                    let lane = product & (width - 1);
                    let terms = rows[product >> width.trailing_zeros()];
                    let bound = &bound[lane..lane + together];
                    let from = part * together;
                    for (j, (value, bound)) in
                        values.iter_mut().zip(bound.as_chunks::<2>().0).enumerate()
                    {
                        let (first, second) = (bit(from + 2 * j), bit(from + 2 * j + 1));
                        let mut sum = ProductSum::default();
                        for t in 0..3 {
                            sum.add(
                                terms[t],
                                select(bound[0][t], first) + select(bound[1][t], second),
                            );
                        }
                        *value = sum.sum();
                    }
                }
                return values;
            }
            #[cfg(feature = "benchmark-slab-layout")]
            if first + count <= end(*region) {
                match weights {
                    RegionWeights::SlabCopy { rows, .. } => {
                        let rows = &rows[first - start..first - start + count];
                        let scales = &bound[*region];
                        for (j, (value, pair)) in values.iter_mut().zip(rows.chunks(2)).enumerate()
                        {
                            let mut sum = ProductSum::default();
                            for (lane, row) in pair.iter().enumerate() {
                                let terms = row.map(|term| select(term, bit(2 * j + lane)));
                                sum.add_pairs(&terms, &scales[lane]);
                            }
                            *value = sum.sum();
                        }
                        return values;
                    }
                    RegionWeights::Zero(_) => return values,
                    RegionWeights::Rows { .. } | RegionWeights::Each(_) => {}
                }
            }
            // A word at the end of a stretch, or with a weight for each
            // product.
            for (j, value) in values.iter_mut().enumerate().take(count.div_ceil(2)) {
                let weight = |k: usize| select(self.weights.at(first + k), bit(k)) * self.scale;
                let second = if 2 * j + 1 == count {
                    Gf::ZERO
                } else {
                    weight(2 * j + 1)
                };
                *value = interpolate(weight(2 * j), second, at);
            }
            values
        };
        let words = len.div_ceil(WORD);
        #[cfg(feature = "multicore")]
        let values: Vec<[Gf; PAIRS]> = (0..words)
            .into_par_iter()
            .with_min_len(PAIRS_PER_TASK / PAIRS)
            .map_init(|| 0, word)
            .collect();
        #[cfg(not(feature = "multicore"))]
        let values: Vec<[Gf; PAIRS]> = {
            let mut region = 0;
            (0..words).map(|i| word(&mut region, i)).collect()
        };
        let mut values = values.into_flattened();
        values.truncate(len.div_ceil(2));
        values
    }
}

/// Pairs of products that one task of a pass reads.
const PAIRS_PER_TASK: usize = 1 << 12;

/// What a worker keeps between the pairs of a stretch: where it is among the
/// weights, and the two scalars of the last row whose products it bound.
struct PairState<C> {
    cursor: C,
    row: usize,
    scales: [Gf; 2],
}

impl<C: Default> Default for PairState<C> {
    fn default() -> Self {
        Self {
            cursor: C::default(),
            row: usize::MAX,
            scales: [Gf::ZERO; 2],
        }
    }
}

impl<C> PairState<C> {
    /// The factors of a pair's first and second product in `row`, which are
    /// `high[row] * (1 + at)` and `high[row] * at`.
    #[inline]
    fn scales(&mut self, high: &[Gf], row: usize, at: Gf) -> [Gf; 2] {
        if row != self.row {
            self.row = row;
            let second = high[row] * at;
            self.scales = [high[row] + second, second];
        }
        self.scales
    }
}

/// Keep the original left bits packed through three challenges. The folded
/// values then depend on at most eight bits and share one lookup table.
struct ProductTables {
    left_bits: Vec<u8>,
    left: Vec<Gf>,
    right: Vec<Gf>,
}

impl ProductTables {
    const PACKED_ROUNDS: usize = 3;

    /// The round after the last challenge of `point`, which is not empty.
    /// The tables are made when the products no longer give a round without
    /// them: after the first challenge, or after the second.
    fn round(
        tables: &mut Option<Self>,
        source: Option<&impl Products>,
        point: &[Gf],
    ) -> Option<[Gf; 2]> {
        if let Some(tables) = tables {
            return Some(tables.fold(point));
        }
        let source = source?;
        let made = match *point {
            [at] => match source.second_round(at) {
                Some(round) => return Some(round),
                None => Self::new(source, at),
            },
            [at, next] => Self {
                left_bits: source.left_bits(),
                left: Vec::new(),
                right: source.bound_twice([at, next]),
            },
            _ => return None,
        };
        Some(tables.insert(made).packed_round(point))
    }

    fn new(source: &impl Products, at: Gf) -> Self {
        let left_bits = source.left_bits();
        let right = source.bound_right(at);
        Self {
            left_bits,
            left: Vec::new(),
            right,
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

    /// The original left bits that the folded value at `index` depends on.
    #[inline]
    fn left_pattern(&self, index: usize, rounds: usize) -> usize {
        let offset = index << rounds;
        let mask = (1 << (1 << rounds)) - 1;
        let byte = usize::from(self.left_bits[offset / 8]);
        (byte >> (offset % 8)) & mask
    }

    fn packed_left(&self, index: usize, rounds: usize, lookup: &[Gf; 256]) -> Gf {
        lookup[self.left_pattern(index, rounds)]
    }

    /// A folded left value is one of at most 256, and the table of them is
    /// linear in the pattern of bits. Add up the right values that each
    /// pattern multiplies, then multiply once for each pattern.
    fn packed_round(&self, point: &[Gf]) -> [Gf; 2] {
        let rounds = point.len();
        let lookup = Self::lookup(point);
        // On the heap, to keep this frame small on a device.
        let patterns = 1 << (1 << rounds);
        // The sums for the pairs of `right`, whose first value is at `first`.
        let sums = |first: usize, right: &[Gf]| {
            let mut constant = vec![Gf::ZERO; patterns];
            let mut quadratic = vec![Gf::ZERO; patterns];
            for (pair, right) in right.chunks(2).enumerate() {
                let index = first + 2 * pair;
                let a0 = self.left_pattern(index, rounds);
                let (a1, b1) = if let Some(&b1) = right.get(1) {
                    (self.left_pattern(index + 1, rounds), b1)
                } else {
                    (0, Gf::ZERO)
                };
                constant[a0] += right[0];
                quadratic[a0 ^ a1] += right[0] + b1;
            }
            [constant, quadratic]
        };
        let sums = 'sums: {
            #[cfg(feature = "multicore")]
            {
                // An even number, so that a task takes whole pairs.
                const ENTRIES_PER_TASK: usize = 1 << 14;
                if self.right.len() >= 2 * ENTRIES_PER_TASK
                    && crate::multicore::current_num_threads() > 1
                {
                    break 'sums self
                        .right
                        .par_chunks(ENTRIES_PER_TASK)
                        .enumerate()
                        .map(|(task, right)| sums(task * ENTRIES_PER_TASK, right))
                        .reduce(
                            || [vec![Gf::ZERO; patterns], vec![Gf::ZERO; patterns]],
                            |mut a, b| {
                                for (a, b) in a.iter_mut().zip(&b) {
                                    for (a, &b) in a.iter_mut().zip(b) {
                                        *a += b;
                                    }
                                }
                                a
                            },
                        );
                }
            }
            sums(0, &self.right)
        };
        sums.map(|sums| {
            let mut total = ProductSum::default();
            total.add_pairs(&lookup[1..patterns], &sums[1..]);
            total.sum()
        })
    }

    fn fold(&mut self, point: &[Gf]) -> [Gf; 2] {
        let at = *point.last().expect("a folding challenge");
        if point.len() > Self::PACKED_ROUNDS {
            return fold_dot_round(&mut self.left, &mut self.right, at);
        }
        Self::bind_right_pairs(&mut self.right, at);
        let round = self.packed_round(point);
        if point.len() == Self::PACKED_ROUNDS {
            let lookup = Self::lookup(point);
            self.left = (0..self.right.len())
                .into_par_iter()
                .map(|i| self.packed_left(i, point.len(), &lookup))
                .collect();
            self.left_bits = Vec::new();
        }
        round
    }

    /// Fold pairs into the front half of each chunk, then compact the bound
    /// chunks in order. Workers operate on disjoint inputs and can reuse the
    /// original allocation.
    fn bind_right_pairs(right: &mut Vec<Gf>, at: Gf) {
        let len = right.len();
        #[cfg(feature = "multicore")]
        {
            const ENTRIES_PER_TASK: usize = 1 << 14;
            if len >= 2 * ENTRIES_PER_TASK && crate::multicore::current_num_threads() > 1 {
                right
                    .par_chunks_mut(ENTRIES_PER_TASK)
                    .for_each(|chunk| Self::bind_right_chunk(chunk, at));
                for start in (ENTRIES_PER_TASK..len).step_by(ENTRIES_PER_TASK) {
                    let bound = (len - start).min(ENTRIES_PER_TASK).div_ceil(2);
                    right.copy_within(start..start + bound, start / 2);
                }
                right.truncate(len.div_ceil(2));
                return;
            }
        }
        Self::bind_right_chunk(right, at);
        right.truncate(len.div_ceil(2));
    }

    fn bind_right_chunk(right: &mut [Gf], at: Gf) {
        let len = right.len();
        let even = len & !1;
        if even != 0 {
            binary_field::bind_pairs_in_place(&mut right[..even], at);
        }
        if len != even {
            right[even / 2] = interpolate(right[even], Gf::ZERO, at);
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
    fn for_each_address(&self, len: usize, mut visit: impl FnMut(usize, usize)) {
        if let Some(bindings) = &self.bindings {
            for (bit, len) in bindings.placement.address_runs(len) {
                visit(bit, len);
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
        mut blocks: impl Iterator<Item = &'a [Gf]>,
        mut visit: impl FnMut(usize, &'a [Gf]),
    ) {
        let mut weights: &[Gf] = &[];
        self.for_each_address(len, |mut bit, mut len| {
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
        self.for_each_run(slots.len(), slots.ordered(), |mut bit, mut coefficients| {
            while !coefficients.is_empty() {
                let row = bit & row_mask;
                let len = coefficients.len().min(rows.len() - row);
                visit(bit >> row_log, &coefficients[..len], &rows[row..row + len]);
                coefficients = &coefficients[len..];
                bit += len;
            }
        });
    }

    #[cfg(feature = "std")]
    fn evaluate_slots(
        &self,
        slots: &ProjectedSlots<'_>,
        rows: &[Gf],
        columns: &[Gf],
        sums: &mut [ProductSum],
    ) -> Gf {
        #[cfg(feature = "benchmark-aligned-fp64")]
        if crate::multicore::current_num_threads() == 1
            && let Some(bindings) = &self.bindings
            && let Some(fragments) = bindings
                .placement
                .terminal_fragments(rows.len(), slots.len())
        {
            slots.add_terminal_fragments(rows, fragments, sums);
            return fold_columns(sums, columns);
        }
        #[cfg(feature = "multicore")]
        if crate::multicore::current_num_threads() > 1 && slots.len() > rows.len() {
            // Fragments from one column may land on different workers.
            // Apply the column weight to each partial sum before adding.
            let mut fragments = Vec::new();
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
    /// The columns of the prepared projection, for [`ProjectedColumns::with`].
    /// `None` unless the projection is prepared and has slots.
    pub(crate) fn columns(&self, shape: Shape) -> Option<ProjectedColumns<'_>> {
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
            additions[column].push((row, weight));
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
        Some(ProjectedColumns {
            weights: self,
            slots,
            columns,
            fragments,
            additions,
            scale: self.scale * *inverse,
        })
    }

    /// Sum the components of the factored shared projection by
    /// witness-byte pattern.
    pub(crate) fn shared_patterns(
        &self,
        witness: &(impl Fn(usize) -> u8 + Sync),
    ) -> Option<crate::circuit::binary_circuit::projection::BytePatterns<'_>> {
        let BinaryProjection::Prepared { slots, .. } = &self.projection else {
            return None;
        };
        let placement = self.layout.bindings.as_ref()?.placement;
        slots.byte_patterns(&|slot| placement.address(slot), witness)
    }
}

/// What the columns of a prepared projection are written from. Preparing it
/// walks every slot run and binding once, on one thread, so the ring switch
/// keeps it for both of its passes.
#[cfg(feature = "std")]
pub(crate) struct ProjectedColumns<'a> {
    weights: &'a BinaryWeights<'a>,
    slots: &'a ProjectedSlots<'a>,
    columns: core::ops::Range<usize>,
    // For each column, its runs of coefficients by first row.
    fragments: Vec<Vec<(usize, &'a [Gf])>>,
    // For each column, the weights that single rows add.
    additions: Vec<Vec<(usize, Gf)>>,
    scale: Gf,
}

#[cfg(feature = "std")]
impl ProjectedColumns<'_> {
    /// The columns that have weights, and the scale of the whole projection.
    pub(crate) fn range(&self) -> (core::ops::Range<usize>, Gf) {
        (self.columns.clone(), self.scale)
    }

    /// Visit the weights of `column` as runs by first row, leaving out the
    /// shared slots. A row's weight is the sum of what is visited for it.
    pub(crate) fn for_each_run(&self, column: usize, mut visit: impl FnMut(usize, &[Gf])) {
        for &(row, run) in &self.fragments[column - self.columns.start] {
            visit(row, run);
        }
        for (row, weight) in &self.additions[column - self.columns.start] {
            visit(*row, core::slice::from_ref(weight));
        }
    }

    /// Supply disjoint columns of the prepared projection. Low row
    /// coordinates can be bound before writing their destination.
    pub(crate) fn with<T>(
        &self,
        low: &[Gf],
        consume: impl FnOnce(core::ops::Range<usize>, Gf, &(dyn Fn(usize, &mut [Gf]) + Sync)) -> T,
    ) -> T {
        let Self {
            weights,
            slots,
            columns,
            fragments,
            additions,
            scale,
        } = self;
        let fold = low.len();
        let placement = weights.layout.bindings.as_ref().map(|b| b.placement);
        let start = weights.layout.start;
        let address = |slot| placement.map_or(start + slot, |p| p.address(slot));
        let with_columns = |write_shared: &(dyn Fn(usize, &mut [Gf]) + Sync)| {
            consume(columns.clone(), *scale, &|column, out| {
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
                for &(row, weight) in &additions[column - columns.start] {
                    if fold == 1 {
                        out[row] += weight;
                    } else {
                        out[row / fold] += weight * low[row % fold];
                    }
                }
            })
        };
        // The first pass accounts for shared slots in factored form. The
        // column writer only needs to expand them after the early rounds.
        if fold == 1 {
            with_columns(&|_, _| {})
        } else {
            slots.with_shared_column_writer(low, &address, with_columns)
        }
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
                // Restore the slot contribution before adding independent bindings.
                let mut value = self.layout.evaluate_slots(slots, rows, columns, &mut sums);
                if let Some(bindings) = &self.layout.bindings {
                    value += slots.shared_value(rows, columns, |i| bindings.placement.address(i));
                }
                value * *inverse
            }
        };
        if let Some(bindings) = &self.layout.bindings {
            bindings.apply(|bit, coefficient| {
                sums[bit >> row_log].add(coefficient, rows[bit & row_mask]);
            });
            value += fold_columns(&mut sums, columns);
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
    ) -> (BinaryWeights<'a>, Gf) {
        let constant = self.constant();
        let weights = BinaryWeights {
            projection: BinaryProjection::Forward(self),
            layout: SlotLayout { start, bindings },
            scale: Gf::ONE,
        };
        (weights, constant)
    }

    #[cfg(feature = "std")]
    fn deferred(
        self,
        start: usize,
        bindings: Option<BindingWeights<'a>>,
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
        for high in gates.hi.iter_mut().chain(&mut products.hi) {
            *high *= scale;
        }
        let (slots, constant) = plan
            .aligned_project((&gates.lo, &gates.hi), (&products.lo, &products.hi), order)
            .unwrap_or_else(|| {
                if crate::binary_field::opt_f_enabled() {
                    plan.project_factored((&gates.lo, &gates.hi), (&products.lo, &products.hi))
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
        #[cfg(feature = "verifier-fingerprint")]
        crate::fingerprint::capture::binding_seed(&seed);
        Self { placement, seed }
    }

    /// Only constant bindings contribute to the public target. A later pass
    /// reads all the weights again to project the witness terms.
    fn constant(&self) -> Gf {
        let mut sum = Gf::ZERO;
        let mut weights = crate::suite::weights(&self.seed);
        let mut offset = 0u64;
        for binding in &self.placement.bindings {
            if let BoundBits::Constant(value) = &binding.bits {
                weights.set_position(offset);
                for i in 0..binding.width {
                    let mut bytes = [0; 16];
                    weights.fill(&mut bytes);
                    if value[i / 8] >> (i % 8) & 1 != 0 {
                        sum += Gf::from_bytes(bytes);
                    }
                }
            }
            // The stream assigns one field element per bit, including cell bits.
            offset += binding.width as u64 * 16;
        }
        sum
    }

    /// Add the witness terms of the bitwise equalities and return their public
    /// constant contribution to the target.
    fn apply(&self, mut add_bit: impl FnMut(usize, Gf)) -> Gf {
        let mut constant = Gf::ZERO;
        let mut weights = crate::suite::weights(&self.seed);
        // Sixteen weights fill eight BLAKE2Xs blocks. Keep the batch across
        // binding boundaries and request only the weights left in the last batch.
        let mut batch = [[0; 16]; 16];
        let mut next = batch.len();
        let mut remaining: u64 = self.placement.bindings.iter().map(|b| b.width as u64).sum();
        for binding in &self.placement.bindings {
            for i in 0..binding.width {
                if next == batch.len() {
                    let count = remaining.min(batch.len() as u64);
                    let bytes = batch[..count as usize].as_flattened_mut();
                    weights.fill(bytes);
                    #[cfg(feature = "verifier-fingerprint")]
                    crate::fingerprint::capture::binding_weight(bytes);
                    remaining -= count;
                    next = 0;
                }
                let weight = Gf::from_bytes(batch[next]);
                next += 1;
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
        #[cfg(feature = "verifier-fingerprint")]
        crate::fingerprint::capture::binding_weights_end();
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
            g_lo_buf[n] = weights.lo[i & g_mask];
            g_hi_buf[n] = weights.hi[i >> g_split];
            items[n] = Some((gate, factors));
            if factors.is_some() {
                debug_assert_eq!(relation.products[product] as usize, i);
                p_lo_buf[m] = product_weights.lo[product & p_mask];
                p_hi_buf[m] = product_weights.hi[product >> p_split];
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
        let (binary, constant) = evaluation.deferred(start, bindings);
        target += constant;
        if let Some(bindings) = &binary.layout.bindings {
            target += bindings.constant();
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
        target += bindings.constant();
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
    use super::super::sumcheck::dot_round;
    use super::*;
    use crate::{AlignedProjection, BinaryCircuitBuilder};

    #[test]
    fn binding_updates_match_individual_weight_reads() {
        use crate::{InstanceShape, circuit::relation::Relation};
        use halo2_proofs::plonk::{ConstraintSystem, backend::Assembly};
        use pasta_curves::pallas::Base as Fp;

        let mut cs = ConstraintSystem::<Fp>::default();
        cs.advice_column();
        let data = Assembly::new(4, &cs).unwrap().finish(cs);
        for count in [15, 16, 17, 33] {
            let mut builder = BinaryCircuitBuilder::new();
            let bits: Vec<_> = (0..count).map(|_| builder.input().unwrap()).collect();
            builder.bind((0, 0), &bits[..7]).unwrap();
            builder.bind((0, 0), &bits[7..]).unwrap();
            let relation = Relation::compile_binary(
                &data,
                InstanceShape::unbounded([]),
                builder.build().unwrap(),
                false,
                Some(128),
            )
            .unwrap();
            let placement = relation.separated_binary.as_ref().unwrap();
            let BoundBits::Cell(cell) = &placement.bindings[0].bits else {
                panic!("expected a cell")
            };
            let weights = BindingWeights {
                placement,
                seed: [7; 32],
            };
            let mut actual = vec![];
            assert_eq!(weights.apply(|bit, w| actual.push((bit, w))), Gf::ZERO);

            let mut stream = crate::suite::weights(&weights.seed);
            let mut expected = vec![];
            for bit in 0..count {
                let mut bytes = [0; 16];
                stream.fill(&mut bytes);
                let weight = Gf::from_bytes(bytes);
                expected.push((placement.address(bit), weight));
                let i = if bit < 7 { bit } else { bit - 7 };
                if i < 7 {
                    expected.push((cell.bit() + i, weight));
                }
            }
            assert_eq!(actual, expected);
        }
    }

    /// A list of where each product's weight is, which says when those of
    /// consecutive products are next to each other in a row.
    struct Listed<'a> {
        places: &'a [(usize, usize)],
        low: usize,
        high: usize,
    }

    impl ProductIndex for &Listed<'_> {
        type Cursor = ();

        fn at(&self, (): &mut (), i: usize) -> (usize, usize) {
            let (entry, row) = self.places[i];
            (entry % self.low, row % self.high)
        }

        fn consecutive(&self, (): &mut (), i: usize, count: usize) -> Option<(usize, usize)> {
            let (entry, row) = self.at(&mut (), i);
            (1..count)
                .all(|k| i + k < self.places.len() && self.at(&mut (), i + k) == (entry + k, row))
                .then_some((entry, row))
        }
    }

    // Each pass over a product source must give the sums and the bound table
    // of the weights taken one product at a time, whatever rows the products
    // of a pair or of a task are in.
    #[test]
    fn factored_product_weights_match_one_weight_per_product() {
        let mut seed = 0x243f_6a88_85a3_08d3_u128;
        let mut next = || {
            seed = seed
                .wrapping_mul(0x2545_f491_4f6c_dd1d_0000_0001)
                .wrapping_add(0x9e37_79b9_7f4a_7c15);
            seed ^ (seed >> 61)
        };
        let low: Vec<Gf> = (0..16).map(|_| Gf::from_bits(next())).collect();
        let high: Vec<Gf> = (0..1 << 11).map(|_| Gf::from_bits(next())).collect();
        let at = Gf::from_bits(next());
        let after = Gf::from_bits(next());
        let mut second_rounds = 0;
        // One more task than a whole number of them, and an odd last pair.
        for len in [1, 2, 3, 64, 65, (2 << 12) + 7, (4 << 12) + 1] {
            let operands: Vec<[bool; 2]> = (0..len)
                .map(|_| {
                    let bits = next();
                    [bits & 1 != 0, bits & 6 != 0]
                })
                .collect();
            // Rows that ascend with a few products each, rows that change at
            // every product, and one row with fewer entries than products.
            let ascending: Vec<_> = (0..len).map(|i| (i % 16, i / 6)).collect();
            let scattered: Vec<_> = (0..len)
                .map(|_| {
                    let bits = next() as usize;
                    (bits % 16, (bits >> 8) % high.len())
                })
                .collect();
            let dense: Vec<_> = (0..len).map(|i| (i % 16, 0)).collect();
            // Rows of many products whose entries are in order, as a word of
            // packed operands finds them, with a break inside some words.
            let rows: Vec<_> = (0..len).map(|i| (i % 1000, i / 1000)).collect();
            let in_order: Vec<_> = (0..len).map(|i| (i, 0)).collect();
            let wide: Vec<Gf> = (0..len).map(|_| Gf::from_bits(next())).collect();
            for (index, low, high) in [
                (&ascending, &low[..], &high[..]),
                (&scattered, &low[..], &high[..]),
                (&dense, &low[..], &high[..1]),
                // Too few products for a table of bound entries.
                (&dense, &high[..], &low[..1]),
                (&rows, &high[..1024], &low[..]),
                (&rows, &high[..1024], &low[..1]),
                (&in_order, &wide[..], &low[..]),
                (&in_order, &wide[..], &low[..1]),
            ] {
                let index = Listed {
                    places: index,
                    low: low.len(),
                    high: high.len(),
                };
                let index = &index;
                let source = ProductSource {
                    len,
                    operands: |i: usize| operands[i],
                    low,
                    high,
                    index,
                };
                let weight = |i: usize| {
                    if i >= len || !operands[i][1] {
                        return Gf::ZERO;
                    }
                    let (entry, row) = index.at(&mut (), i);
                    low[entry] * high[row]
                };
                let left = |i: usize| i < len && operands[i][0];
                let mut expected = [Gf::ZERO; 3];
                let mut bound = Vec::new();
                for pair in 0..len.div_ceil(2) {
                    let (a0, a1) = (left(2 * pair), left(2 * pair + 1));
                    let (b0, b1) = (weight(2 * pair), weight(2 * pair + 1));
                    let c0 = if a0 { b0 } else { Gf::ZERO };
                    expected[0] += c0 + if a1 { b1 } else { Gf::ZERO };
                    expected[1] += c0;
                    if a0 ^ a1 {
                        expected[2] += b0 + b1;
                    }
                    bound.push(interpolate(b0, b1, at));
                }
                assert_eq!(source.first_round(), expected, "{len} products");
                for start in [0, 1, Operands::PAIRS - 1] {
                    let packed: Operands = core::iter::repeat_n([true; 2], start)
                        .chain(operands.iter().copied())
                        .chain(core::iter::repeat_n([true; 2], Operands::PAIRS))
                        .collect();
                    let packed_source = ProductSource {
                        operands: ContiguousOperands {
                            operands: &packed,
                            start,
                        },
                        len,
                        low,
                        high,
                        index,
                    };
                    assert_eq!(
                        packed_source.first_round(),
                        expected,
                        "{len} products at {start}"
                    );
                    assert_eq!(
                        packed_source.bound_right(at),
                        bound,
                        "{len} products at {start}"
                    );
                    // The round after the first challenge and the table
                    // after the second, both read from the operands.
                    let mut twice = bound.clone();
                    ProductTables::bind_right_pairs(&mut twice, after);
                    assert_eq!(
                        packed_source.bound_twice([at, after]),
                        twice,
                        "{len} products at {start}"
                    );
                    if let Some(round) = packed_source.second_round(at) {
                        let tables = ProductTables {
                            left_bits: Products::left_bits(&packed_source),
                            left: Vec::new(),
                            right: bound.clone(),
                        };
                        assert_eq!(
                            round,
                            tables.packed_round(&[at]),
                            "{len} products at {start}"
                        );
                        second_rounds += 1;
                    }
                }
                assert_eq!(source.bound_right(at), bound, "{len} products");
                let [one, weight0] = source.single();
                assert_eq!(one == Gf::ONE, operands[0][0]);
                assert_eq!(weight0, weight(0));
                // A source without products has no weight to read.
                let empty = ProductSource { len: 0, ..source };
                assert_eq!(empty.single(), [Gf::ZERO; 2]);
                assert_eq!(empty.first_round(), [Gf::ZERO; 3]);
            }
        }
        assert_ne!(second_rounds, 0);
    }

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
            let (mut binary, projected) = evaluation(&circuit).deferred(start, None);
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
            // The final seed gives its sixteen-lane group enough rows to
            // split the temporary weight expansion across worker tasks.
            let flags = if seed == 11 { 1041 } else { 65 };
            let flags: Vec<bool> = (0..flags).map(|_| rng.r#gen()).collect();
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
            // Some lanes of an ordinary group reach the final temporary
            // through an affine form in another block. The group's first
            // lane imports a derived value that depends only on slots.
            builder.projection_boundary();
            let last = last.unwrap();
            let through = builder.derive(last.clone().xor(&y).unwrap()).unwrap();
            builder.assign(last, None).unwrap();
            builder.projection_boundary();
            let independent = builder.derive(x.clone().xor(&y).unwrap()).unwrap();
            builder.assign(independent.clone(), None).unwrap();
            for lane in 0..8 {
                builder.projection_boundary();
                let input = if lane % 2 == 0 {
                    &independent
                } else {
                    &through
                };
                let mut state = y.clone();
                for _ in &flags {
                    state = builder
                        .assign(input.clone(), Some([state, y.clone()]))
                        .unwrap();
                }
            }
            // This block only sends weights to witness slots.
            builder.projection_boundary();
            builder.assign(y, None).unwrap();
            let c = builder.build().unwrap();
            assert_eq!(
                c.aligned_projection().unwrap().grouped_blocks,
                if seed % 2 == 0 { 16 } else { 24 }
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
            let weights = || plan.temporary_weights(gates, products).unwrap();
            #[cfg(feature = "multicore")]
            let weights = if seed == 11 {
                maybe_rayon::ThreadPoolBuilder::new()
                    .num_threads(4)
                    .build()
                    .unwrap()
                    .install(weights)
            } else {
                weights()
            };
            #[cfg(not(feature = "multicore"))]
            let weights = weights();
            for (&i, expected) in orders[2].iter().zip(temporaries) {
                assert_eq!(weights.at(i as usize), expected * scale, "seed {seed}");
            }
            // The verifier has no weights of the temporary products, and the
            // prover starts from the registers that it read them from.
            for weights in [None, Some(&weights)] {
                let layer = Some((&q.lo[..], &q.hi[..], scale * rho, rho * rho));
                let (actual, offset) = plan
                    .layer_project(gates, products, None, layer, weights)
                    .unwrap();
                assert_eq!(offset, constant * scale, "seed {seed}");
                let actual: Vec<_> = actual.ordered().flatten().copied().collect();
                assert_eq!(actual.len(), slots.len());
                for (i, (&value, expected)) in actual.iter().zip(&slots).enumerate() {
                    assert_eq!(value, *expected * scale, "seed {seed}, slot {i}");
                }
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
    // The passes over a layer's rows of weights must give what they give
    // with a weight for each product, wherever the rows start among the
    // products and among the words of packed operands.
    #[test]
    fn rows_of_weights_match_a_weight_for_each_product() {
        let seed = core::cell::Cell::new(0x1319_8a2e_0370_7344_u128);
        let next = || {
            let next = (seed.get())
                .wrapping_mul(0x2545_f491_4f6c_dd1d_0000_0001)
                .wrapping_add(0x9e37_79b9_7f4a_7c15);
            seed.set(next);
            next ^ (next >> 61)
        };
        let field = || Gf::from_bits(next());
        let rows = |rows: usize, width: usize| RegionWeights::Rows {
            rows: (0..rows)
                .map(|_| core::array::from_fn(|_| field()))
                .collect(),
            scales: (0..width)
                .map(|_| core::array::from_fn(|_| field()))
                .collect(),
        };
        // Groups as a plan places them, the widest first, then a weight for
        // each of the last products. Then rows that start inside a word.
        let aligned = vec![
            rows(3, 128),
            rows(5, 64),
            rows(2, 32),
            rows(7, 16),
            rows(9, 8),
        ];
        let shifted = vec![
            rows(1, 2),
            rows(3, 4),
            rows(2, 64),
            rows(5, 16),
            rows(40, 2),
        ];
        let each = |len: usize| RegionWeights::Each((0..len).map(|_| field()).collect());
        let mut without_a_table = 0;
        let cases = [
            (aligned, each(37)),
            (shifted, each(6)),
            (vec![each(38)], rows(4, 32)),
            (vec![], each(1)),
            (vec![], rows(1, 2)),
        ];
        #[cfg(feature = "benchmark-slab-layout")]
        let cases = {
            let copy = |len: usize| RegionWeights::SlabCopy {
                rows: (0..len).map(|_| [field(), field(), field()]).collect(),
                scales: [field(), field(), field()],
            };
            cases.into_iter().chain([
                (vec![copy(58), RegionWeights::Zero(18), copy(34)], each(19)),
                (vec![RegionWeights::Zero(44), copy(102), each(2)], copy(3)),
                (vec![], RegionWeights::Zero(1)),
            ])
        };
        for (mut regions, last) in cases {
            regions.push(last);
            let mut len = 0;
            let regions = regions
                .into_iter()
                .map(|region| {
                    let start = len;
                    len += match &region {
                        RegionWeights::Rows { rows, scales } => rows.len() * scales.len(),
                        #[cfg(feature = "benchmark-slab-layout")]
                        RegionWeights::SlabCopy { rows, .. } => rows.len(),
                        #[cfg(feature = "benchmark-slab-layout")]
                        RegionWeights::Zero(len) => *len,
                        RegionWeights::Each(weights) => weights.len(),
                    };
                    (start, region)
                })
                .collect();
            let weights = TemporaryWeights::new(len, regions).unwrap();
            let dense: Vec<Gf> = (0..len).map(|i| weights.at(i)).collect();
            let (scale, at) = (Gf::from_bits(next()), Gf::from_bits(next()));
            let after = Gf::from_bits(next());
            for start in [0, 1, Operands::PAIRS - 1, Operands::PAIRS + 2] {
                let operands: Operands = (0..start + len + Operands::PAIRS)
                    .map(|_| {
                        let bits = next();
                        [bits & 1 != 0, bits & 6 != 0]
                    })
                    .collect();
                let operands = ContiguousOperands {
                    operands: &operands,
                    start,
                };
                let layer = LayerSource {
                    operands,
                    weights: &weights,
                    scale,
                };
                let expected = ProductSource {
                    len,
                    operands,
                    low: &dense,
                    high: &[scale],
                    index: InOrder,
                };
                assert_eq!(Products::first_round(&layer), expected.first_round());
                assert_eq!(Products::bound_right(&layer, at), expected.bound_right(at));
                // The round after the first challenge and the table bound at
                // two are those of the table bound at one, whether or not
                // the stretches are bound one at a time.
                let tables = ProductTables::new(&expected, at);
                let mut twice = expected.bound_right(at);
                ProductTables::bind_right_pairs(&mut twice, after);
                assert_eq!(Products::bound_twice(&layer, [at, after]), twice);
                let second = Products::second_round(&layer, at);
                assert_eq!(second.is_some(), layer.in_fours());
                if let Some(second) = second {
                    assert_eq!(second, tables.packed_round(&[at]));
                    without_a_table += 1;
                }
                assert_eq!(Products::left_bits(&layer), Products::left_bits(&expected));
                if len == 1 {
                    assert_eq!(Products::single(&layer), expected.single());
                }
            }
        }
        assert_ne!(without_a_table, 0);
        // A stretch must start at an even product, after the one before it.
        assert!(TemporaryWeights::new(3, vec![(0, each(3))]).is_some());
        assert!(TemporaryWeights::new(5, vec![(0, each(3)), (3, each(2))]).is_none());
        assert!(TemporaryWeights::new(6, vec![(0, each(2)), (4, each(2))]).is_none());
        assert!(TemporaryWeights::new(9, vec![(0, rows(3, 3))]).is_none());
        assert!(TemporaryWeights::new(4, vec![(0, each(2))]).is_none());
    }

    // The gate sumcheck reads the gate of each product from the runs of a
    // plan, in the order of the products, in any other order, and a word of
    // products at a time.
    #[test]
    fn runs_of_products_give_each_product_its_gate() {
        use crate::{BinaryWire, circuit::binary_circuit::projection::RunCursor};
        // Blocks in which some gates have no product, so that the gates of
        // consecutive products are not always consecutive.
        let mixed = |configure: fn(BinaryCircuitBuilder) -> BinaryCircuitBuilder| {
            let mut b = configure(BinaryCircuitBuilder::new());
            let mut x = b.input().unwrap();
            let y = b.input().unwrap();
            b.projection_boundary();
            for _ in 0..25 {
                for step in 0..80 {
                    x = if step % 11 == 4 {
                        b.assign(x, None).unwrap()
                    } else {
                        let left = x.clone().xor(&BinaryWire::constant(true)).unwrap();
                        b.assign(x, Some([left, y.clone()])).unwrap()
                    };
                }
                b.projection_boundary();
            }
            b.assign(x, None).unwrap();
            b.build().unwrap()
        };
        let mut words = 0;
        for circuit in [
            mixed(|b| b),
            mixed(BinaryCircuitBuilder::with_aligned_projection),
            repeated_blocks(BinaryCircuitBuilder::with_aligned_projection, 25, true),
            repeated_blocks(|b| b, 3, false),
        ] {
            let plan = circuit.projection.as_ref().unwrap();
            let gates = plan.product_gates();
            let runs = plan.product_runs().expect("each product has one place");
            let mut cursor = RunCursor::default();
            for (i, &gate) in gates.iter().enumerate() {
                assert_eq!(runs.gate(&mut cursor, i), gate as usize, "product {i}");
            }
            for i in (0..gates.len())
                .rev()
                .step_by(7)
                .chain((0..gates.len()).step_by(97))
            {
                assert_eq!(runs.gate(&mut cursor, i), gates[i] as usize, "product {i}");
            }
            for i in (0..gates.len()).step_by(3) {
                for count in [1, 2, 32] {
                    if let Some(gate) = runs.consecutive(&mut cursor, i, count) {
                        let expected = (gates[i] as usize..).take(count);
                        assert!(gates[i..i + count].iter().map(|&g| g as usize).eq(expected));
                        assert_eq!(gate, gates[i] as usize);
                        words += usize::from(count == 32);
                    }
                }
            }
        }
        assert_ne!(words, 0);
    }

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

    /// Nine equal blocks of 65 products that each start from two inputs of
    /// their own and import nothing, and a last block that reads one slot
    /// of each.
    fn blocks_with_inputs() -> BinaryCircuit {
        use crate::BinaryWire;
        let mut b = BinaryCircuitBuilder::new().with_aligned_projection();
        let mut outputs = Vec::new();
        for _ in 0..9 {
            let mut x = b.input().unwrap();
            let y = b.input().unwrap();
            for _ in 0..65 {
                let left = b
                    .derive(x.clone().xor(&BinaryWire::constant(true)).unwrap())
                    .unwrap();
                x = b.assign(x, Some([left, y.clone()])).unwrap();
            }
            outputs.push(x);
            b.projection_boundary();
        }
        let mut sum = BinaryWire::constant(false);
        for output in &outputs {
            sum = sum.xor(output).unwrap();
        }
        b.assign(sum, None).unwrap();
        b.build().unwrap()
    }

    #[test]
    fn interleaved_projection_matches_for_a_group_of_blocks_that_hold_inputs() {
        // Eight of the nine blocks make the smallest group. The ninth has
        // the same program and stays on its own.
        let circuit = blocks_with_inputs();
        let layout = circuit.aligned_projection().unwrap();
        assert_eq!((layout.groups, layout.grouped_blocks), (1, 8));
        let plan = circuit.projection.as_ref().unwrap();
        let [g, l, _] = plan.permutations();
        let rows = eq_table(&[Gf::from_bits(17); 6]);
        let cols = eq_table(&[Gf::from_bits(11); 5]);
        let base = rows.len();
        let order = plan.slot_order(rows.len(), base, |_| true).unwrap();
        // The group holds the inputs of its blocks, and they are packed.
        let inputs: Vec<_> = circuit.inputs.iter().map(|&slot| slot as usize).collect();
        assert_eq!(inputs.len(), 18);
        let packed_inputs = inputs
            .iter()
            .filter(|&&slot| order.index(slot) < order.prefix)
            .count();
        assert_eq!(packed_inputs, 16);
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
                // Every gate and product on its own, without the groups.
                let (expected, constant) =
                    plan.project(|i| gates.at(g[i] as usize), |i| products.at(l[i] as usize));
                let dense = expected.ordered().flatten().copied().collect::<Vec<_>>();
                if !boolean && eta != Gf::ZERO {
                    // The comparison below is of weights that the inputs
                    // have. With a zero `eta` no product reads its factors.
                    assert!(inputs.iter().all(|&slot| dense[slot] != Gf::ZERO));
                }
                let (actual, value) = plan
                    .aligned_project((&gates.lo, &gates.hi), (&products.lo, &products.hi), None)
                    .unwrap();
                assert_eq!(value, constant);
                assert!(actual.ordered().flatten().eq(dense.iter()));
                let (compact, offset) = plan
                    .aligned_project(
                        (&gates.lo, &gates.hi),
                        (&products.lo, &products.hi),
                        Some(&order),
                    )
                    .unwrap();
                assert_eq!(offset, constant);
                let packed = order.reorder(&dense);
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
            let (mut binary, projected) = evaluation(&circuit).deferred(3, None);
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
    #[cfg(feature = "multicore")]
    fn disjoint_product_folds_match_pairwise_interpolation() {
        let at = Gf::from_bits(0x9c3);
        let len = (1 << 17) + 35;
        let entries: Vec<_> = (0..len)
            .map(|i| Gf::from_bits((i as u128 + 1).wrapping_mul(0x2515f4914f6cdd1d)))
            .collect();
        let expected: Vec<_> = entries
            .chunks(2)
            .map(|pair| interpolate(pair[0], pair.get(1).copied().unwrap_or(Gf::ZERO), at))
            .collect();
        for workers in [1, 4] {
            let mut actual = entries.clone();
            maybe_rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .unwrap()
                .install(|| ProductTables::bind_right_pairs(&mut actual, at));
            assert_eq!(actual, expected);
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
                low: &weights.lo[..],
                high: &weights.hi[..],
                index: |i: usize| {
                    let gate = gates[i] as usize;
                    (gate & (weights.lo.len() - 1), gate >> weights.split)
                },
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

    fn binding_data(
        value: u64,
    ) -> halo2_proofs::plonk::backend::Assembled<pasta_curves::pallas::Base> {
        use halo2_proofs::plonk::{Assignment, ConstraintSystem, backend::Assembly};
        use pasta_curves::pallas::Base as Fp;

        // Advice row 0 is free and row 1 is copied from the fixed value.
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
                || halo2_proofs::circuit::Value::known(Fp::from(value)),
            )
            .unwrap();
        assembly.copy(advice.into(), 1, fixed.into(), 1).unwrap();
        assembly.finish(cs)
    }

    #[test]
    fn constant_matches_full_binding_pass() {
        use crate::{InstanceShape, circuit::relation::Relation};

        // The fixed value sets bits in both of its bytes.
        let data = binding_data(0x8105);
        for bindings in [
            &[(0, 17)][..],
            &[(1, 16)],
            &[(0, 127), (1, 16), (0, 14), (1, 20)],
        ] {
            let mut builder = BinaryCircuitBuilder::new();
            for &(row, width) in bindings {
                let bits: Vec<_> = (0..width).map(|_| builder.input().unwrap()).collect();
                builder.bind((0, row), &bits).unwrap();
            }
            let relation = Relation::compile_binary(
                &data,
                InstanceShape::unbounded([]),
                builder.build().unwrap(),
                false,
                Some(256),
            )
            .unwrap();
            let placement = relation.separated_binary.as_ref().unwrap();
            let weights = BindingWeights {
                placement,
                seed: [7; 32],
            };
            let constant = weights.constant();
            assert_eq!(constant, weights.apply(|_, _| {}));
            // The weights of the set constant bits do not cancel.
            let binds_constant = bindings.iter().any(|&(row, _)| row == 1);
            assert_eq!(constant != Gf::ZERO, binds_constant);
        }
    }

    #[test]
    fn separated_bindings_reject_mismatched_bits() {
        use crate::{
            InstanceShape,
            circuit::relation::{Packed, Relation},
        };
        use pasta_curves::pallas::Base as Fp;

        let data = binding_data(5);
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
            .witness_from_advice(&[], &inputs, |_| Some(Fp::from(0b1011)))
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
}
