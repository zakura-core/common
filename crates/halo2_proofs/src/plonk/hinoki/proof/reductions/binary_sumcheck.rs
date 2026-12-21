//! Batch binary gates and project their terminal claims onto the shared witness.

use crate::multicore::prelude::*;
use alloc::{vec, vec::Vec};

use crate::multicore::TheBestReduce;
#[cfg(feature = "std")]
use crate::plonk::hinoki::circuit::binary_circuit::projection::ProjectedSlots;
use crate::plonk::hinoki::{
    BinaryCircuit,
    binary_field::{F128 as Gf, ProductSum, equality_table as eq_table, interpolate},
    circuit::{
        binary_circuit::{Affine, Wire},
        relation::{BoundBits, SeparatedBinary},
    },
    pcs::{CircuitMasks, Exchange, MaskState, MaskedCircuit, Shape, SumClaimGf},
    transcript::Blake3Transcript,
};

use super::sumcheck::{arity, dot_round, fold_dot_round};

#[cfg(test)]
fn product_sum(left: &[Gf], right: &[Gf]) -> Gf {
    left.into_par_iter()
        .zip(right)
        .filter_map(|(&a, &b)| (a == Gf::ONE).then_some(b))
        .the_best_reduce(|| Gf::ZERO, |a, b| a + b)
        .unwrap_or(Gf::ZERO)
}

pub(in crate::plonk::hinoki) fn masked_circuit<'a>(
    exchange: &mut Exchange<'_>,
    circuit: &MaskedCircuit<'a>,
    shape: &Shape,
    layout: CircuitMasks,
    prover: Option<(&[[bool; 2]], &[Gf])>,
) -> Option<SumClaimGf<'a>> {
    let relation = circuit.relation;
    exchange
        .transcript
        .absorb_slice(b"masked binary gate sumcheck v1");
    let dimension = arity(relation.gate_count());
    let point = if dimension == 0 {
        Vec::new()
    } else {
        exchange.challenge(dimension)?
    };
    let weights = GateWeights::factored(&point);
    let mut masks = MaskState::new(layout, prover.map(|(_, masks)| masks));
    if prover.is_some_and(|(operands, _)| operands.len() != relation.product_count()) {
        return None;
    }
    // A compacted circuit decodes its product gates only for these rounds.
    let decoded: Vec<u32> = match &relation.compact {
        Some(compact) if prover.is_some() => {
            compact.product_gates().map(|gate| gate as u32).collect()
        }
        _ => Vec::new(),
    };
    let gates = if relation.compact.is_some() {
        &decoded
    } else {
        &relation.products
    };
    let source = prover.map(|(operands, _)| ProductSource {
        operands,
        gates,
        weights: &weights,
    });
    let initial = source.as_ref().map(ProductSource::first_round);
    let mut linear = masks.round_field(exchange, || initial.unwrap()[0])?;
    let mut claim = linear.clone();
    let mut coefficients = initial.map(|[_, c0, c2]| [c0, c2]);
    let mut tables = None;
    let rounds = arity(relation.product_count());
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
        tables.as_ref().map_or_else(
            || {
                let ([left, _], [right, _]) = source.pair(0);
                [if left { Gf::ONE } else { Gf::ZERO }, right]
            },
            |tables| tables.terminal(&point),
        )
    });
    drop(tables);
    drop(decoded);
    let [left, right] = masks.children(exchange, 0, clear)?;
    masks.product(exchange, 0, &left, &right, &claim)?;
    let eta = exchange.scalar()?;
    linear.add_scaled(&left, eta);
    linear.add_scaled(&right, eta * eta);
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
struct ProductSource<'a> {
    operands: &'a [[bool; 2]],
    gates: &'a [u32],
    weights: &'a GateWeights,
}

impl ProductSource<'_> {
    fn pair(&self, pair: usize) -> ([bool; 2], [Gf; 2]) {
        let mut left = [false; 2];
        let mut right = [Gf::ZERO; 2];
        for (lane, operand) in self.operands[2 * pair..].iter().take(2).enumerate() {
            left[lane] = operand[0];
            if operand[1] {
                right[lane] = self.weights.at(self.gates[2 * pair + lane] as usize);
            }
        }
        (left, right)
    }

    fn first_round(&self) -> [Gf; 3] {
        (0..self.operands.len().div_ceil(2))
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
            .unwrap_or([Gf::ZERO; 3])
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

    fn new(source: &ProductSource<'_>, at: Gf) -> Self {
        let left_bits = source
            .operands
            .chunks(8)
            .map(|operands| {
                operands
                    .iter()
                    .enumerate()
                    .fold(0, |byte, (i, operand)| byte | (u8::from(operand[0]) << i))
            })
            .collect();
        let right = (0..source.operands.len().div_ceil(2))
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
        let mut constant = ProductSum::default();
        let mut quadratic = ProductSum::default();
        for (pair, right) in self.right.chunks(2).enumerate() {
            let a0 = self.packed_left(2 * pair, point.len(), &lookup);
            let (a1, b1) = if let Some(&b1) = right.get(1) {
                (self.packed_left(2 * pair + 1, point.len(), &lookup), b1)
            } else {
                (Gf::ZERO, Gf::ZERO)
            };
            constant.add(a0, right[0]);
            quadratic.add(a0 + a1, right[0] + b1);
        }
        [constant.sum(), quadratic.sum()]
    }

    fn fold(&mut self, point: &[Gf]) -> [Gf; 2] {
        let at = *point.last().expect("a folding challenge");
        if point.len() > Self::PACKED_ROUNDS {
            return fold_dot_round(&mut self.left, &mut self.right, at);
        }
        let len = self.right.len();
        for i in 0..len.div_ceil(2) {
            let lo = self.right[2 * i];
            let hi = self.right.get(2 * i + 1).copied().unwrap_or(Gf::ZERO);
            self.right[i] = interpolate(lo, hi, at);
        }
        self.right.truncate(len.div_ceil(2));
        if point.len() == Self::PACKED_ROUNDS {
            let lookup = Self::lookup(point);
            self.left = (0..self.right.len())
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

/// Dense coefficients belong to the prover. The verifier either evaluates
/// the circuit at the terminal point or holds a rescaled projection.
enum BinaryProjection<'a> {
    Forward(BinaryEvaluation<'a>),
    #[cfg(feature = "std")]
    Prepared {
        slots: ProjectedSlots<'a>,
        inverse: Gf,
    },
}

pub(in crate::plonk::hinoki) struct BinaryWeights<'a> {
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
            for (bit, len) in bindings.placement.address_runs() {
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
        debug_assert!(weights.is_empty() && blocks.all(|block| block.is_empty()));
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

impl BinaryWeights<'_> {
    pub(in crate::plonk::hinoki) fn scale(&mut self, scalar: Gf) {
        self.scale *= scalar;
    }

    pub(in crate::plonk::hinoki) fn evaluate(&self, rows: &[Gf], columns: &[Gf]) -> Gf {
        let row_mask = rows.len() - 1;
        let row_log = rows.len().ilog2();
        let mut sums = Vec::with_capacity(columns.len());
        sums.resize_with(columns.len(), ProductSum::default);
        let mut value = match &self.projection {
            BinaryProjection::Forward(evaluation) => {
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
            #[cfg(feature = "std")]
            BinaryProjection::Prepared { slots, inverse } => {
                // Restore the slot contribution before adding independent bindings.
                self.layout.evaluate_slots(slots, rows, columns, &mut sums) * *inverse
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
        let weights = |projection| BinaryWeights {
            projection,
            layout: SlotLayout { start, bindings },
            scale: Gf::ONE,
        };
        let Some(plan) = self
            .relation
            .projection
            .as_ref()
            .filter(|_| self.eta != Gf::ZERO)
        else {
            let constant = self.constant();
            return (weights(BinaryProjection::Forward(self)), constant);
        };

        // The original weights are g, l and l * (eta * g). Scaling both
        // tables by eta gives G, L and L * G, all scaled by the same eta.
        // Only the high halves change. Undo the scale on the constant here
        // and on the slot contribution at the terminal evaluation.
        let mut gates = self.gate_weights;
        let mut products = self.product_weights;
        for high in gates.hi.iter_mut().chain(&mut products.hi) {
            *high *= self.eta;
        }
        let (slots, constant) = plan.project(|i| gates.at(i), |i| products.at(i));
        let inverse = self.eta.inverse();
        (
            weights(BinaryProjection::Prepared { slots, inverse }),
            constant * inverse,
        )
    }

    fn constant(&self) -> Gf {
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
            .unwrap_or(Gf::ZERO)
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
    fn new(placement: &'a SeparatedBinary, transcript: &mut Blake3Transcript) -> Self {
        // Draw independent coefficients after the witness commitment.
        transcript.absorb_slice(b"Halo2 BitZ binary cell bindings v1");
        let mut seed = [0; 32];
        transcript.fill_sampling_bytes(&mut seed);
        Self { placement, seed }
    }

    /// Add the witness terms of the bitwise equalities and return their public
    /// constant contribution to the target.
    fn apply(&self, mut add_bit: impl FnMut(usize, Gf)) -> Gf {
        let mut constant = Gf::ZERO;
        let mut weights = blake3::Hasher::new_keyed(&self.seed).finalize_xof();
        for binding in &self.placement.bindings {
            for i in 0..binding.width {
                let mut weight = [0; 16];
                weights.fill(&mut weight);
                let weight = Gf::from_bytes(weight);
                add_bit(self.placement.address(binding.start + i), weight);
                match &binding.bits {
                    BoundBits::Cell(slot) if i < slot.width => add_bit(slot.bit + i, weight),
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
pub(in crate::plonk::hinoki) struct StreamedProjection<'a> {
    evaluation: BinaryEvaluation<'a>,
    placement: &'a SeparatedBinary,
    bindings: BindingWeights<'a>,
    scale: Gf,
}

impl StreamedProjection<'_> {
    pub(in crate::plonk::hinoki) fn scale(&mut self, scalar: Gf) {
        self.scale *= scalar;
    }

    /// Visit the scaled weight of every packed address the projection
    /// touches. An address can be visited more than once.
    pub(in crate::plonk::hinoki) fn for_each(&self, mut visit: impl FnMut(usize, Gf)) {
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
        let mut live = crate::plonk::hinoki::lowmem::LiveMap::new(compact.live_peak);
        {
            use crate::plonk::hinoki::lowmem::compact::{DERIVED as TAG, Step};
            debug_assert_eq!(TAG, DERIVED);
            let add =
                |live: &mut crate::plonk::hinoki::lowmem::LiveMap, wires: &[u32], weight: Gf| {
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
            });
        }
        live.drain(|key, weight| {
            debug_assert_eq!(key & DERIVED, 0, "derived wires are defined in the walk");
            emit(key, weight);
        });
        self.bindings
            .apply(|bit, weight| visit(bit, weight * scale));
    }
}

struct Projection {
    rows: Vec<Vec<Gf>>,
    row_log: usize,
    first_bit: usize,
}

impl Projection {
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

fn project<'a>(
    relation: &'a BinaryCircuit,
    start: usize,
    shape: &Shape,
    weights: &GateWeights,
    point: &[Gf],
    eta: Gf,
    mut target: Gf,
    verifier: bool,
    separated: Option<(&'a SeparatedBinary, &mut Blake3Transcript)>,
) -> Option<SumClaimGf<'a>> {
    let rows = shape.rows();
    let placement = separated.as_ref().map(|&(placement, _)| placement);
    let (first, end) = placement.map_or((start, start.checked_add(relation.bits)?), |placement| {
        (placement.projection_start, placement.end)
    });
    if end > (1usize << shape.log_bits()) {
        return None;
    }
    let columns = first / rows..end.div_ceil(rows);
    let mut product_weights = GateWeights::factored(point);
    // Both product projections use eta times the product equality weight.
    for weight in &mut product_weights.hi {
        *weight *= eta;
    }
    let bindings =
        separated.map(|(placement, transcript)| BindingWeights::new(placement, transcript));
    if verifier {
        let evaluation = BinaryEvaluation {
            relation,
            gate_weights: weights.clone(),
            product_weights,
            eta,
        };
        let (binary, constant) = evaluation.deferred(start, bindings);
        target += constant;
        if let Some(bindings) = &binary.layout.bindings {
            target += bindings.apply(|_, _| {});
        }
        return Some(SumClaimGf::deferred(binary, target));
    }

    if crate::plonk::hinoki::lowmem::active() {
        let placement = placement?;
        let bindings = bindings?;
        let evaluation = BinaryEvaluation {
            relation,
            gate_weights: weights.clone(),
            product_weights,
            eta,
        };
        target += evaluation.constant();
        target += bindings.apply(|_, _| {});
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

    // Sum contributions to each circuit slot before projecting the slots
    // to packed addresses. Multiple forms often reference the same slot.
    let mut binary_coefficients = vec![Gf::ZERO; relation.bits];
    let mut derived = vec![Gf::ZERO; relation.derived.len()];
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

    let layout = SlotLayout { start, bindings };
    let mut coefficients = Projection {
        rows: columns.clone().map(|_| vec![Gf::ZERO; rows]).collect(),
        row_log: shape.log_rows(),
        first_bit: columns.start * rows,
    };
    layout.for_each_run(
        binary_coefficients.len(),
        core::iter::once(binary_coefficients.as_slice()),
        |bit, run| coefficients.copy_run(bit, run),
    );
    drop(binary_coefficients);
    if let Some(bindings) = layout.bindings {
        target += bindings.apply(|bit, weight| coefficients.add_bit(bit, weight));
    }

    // Move the row buffers into the factored opening without copying them.
    let mut terms = Vec::with_capacity(coefficients.rows.len());
    for (column, row_weights) in columns.zip(coefficients.rows) {
        let mut column_weights = vec![Gf::ZERO; shape.columns()];
        *column_weights.get_mut(column)? = Gf::ONE;
        terms.push((row_weights, column_weights));
    }
    SumClaimGf::new(*shape, terms, target)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::plonk::hinoki::BinaryCircuitBuilder;

    // Traverse the original circuit directly, independent of the compiled
    // plan's instruction encoding, rescaling and block layout.
    fn transpose(evaluation: &BinaryEvaluation<'_>) -> (Vec<Gf>, Gf) {
        let relation = evaluation.relation;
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
        use crate::plonk::hinoki::{BinaryWire, binary_field::dot};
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
            let circuit = builder.build();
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
            let mut product_weights =
                GateWeights::factored(&coordinates(arity(circuit.products.len())));
            for high in &mut product_weights.hi {
                *high *= eta;
            }
            let evaluation = BinaryEvaluation {
                relation: &circuit,
                gate_weights: GateWeights::factored(&coordinates(arity(circuit.gates.len()))),
                product_weights,
                eta,
            };
            let (expected, constant) = transpose(&evaluation);
            let rows = eq_table(&coordinates(4));
            let cols = eq_table(&coordinates(if count > 96 { 8 } else { 3 }));
            let start = rng.gen_range(0..rows.len());
            let point: Vec<_> = (start..start + circuit.bits)
                .map(|i| rows[i % rows.len()] * cols[i / rows.len()])
                .collect();
            let value = dot(&expected, &point);
            assert_eq!(evaluation.evaluate(&point), value, "seed {seed}");
            let (mut binary, projected) = evaluation.deferred(start, None);
            assert_eq!(constant, projected, "seed {seed}");
            match &binary.projection {
                BinaryProjection::Forward(_) => assert_eq!(eta, Gf::ZERO, "seed {seed}"),
                BinaryProjection::Prepared { slots, inverse } => {
                    assert_ne!(eta, Gf::ZERO, "seed {seed}");
                    let actual: Vec<_> = slots.ordered().flatten().map(|&v| v * *inverse).collect();
                    assert_eq!(actual, expected, "seed {seed}");
                }
            }
            let scale = Gf::from_bits(rng.r#gen());
            binary.scale(scale);
            assert_eq!(binary.evaluate(&rows, &cols), value * scale, "seed {seed}");
        }
    }

    #[test]
    fn forward_evaluation_matches_transposed_projection() {
        use crate::plonk::hinoki::{BinaryWire, binary_field::dot};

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
        let relation = builder.build();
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
        use crate::plonk::hinoki::BinaryWire;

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
        builder.build()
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
        assert!(circuit.projection.is_some());
        let rows = eq_table(&[Gf::from_bits(7); 6]);
        let columns = eq_table(&[Gf::from_bits(11), Gf::from_bits(19)]);
        for eta in [Gf::ZERO, Gf::ONE, Gf::from_bits(31)] {
            let mut product_weights =
                GateWeights::factored(&vec![Gf::from_bits(23); arity(circuit.products.len())]);
            for high in &mut product_weights.hi {
                *high *= eta;
            }
            let evaluation = BinaryEvaluation {
                relation: &circuit,
                gate_weights: GateWeights::factored(&vec![
                    Gf::from_bits(5);
                    arity(circuit.gates.len())
                ]),
                product_weights,
                eta,
            };
            let point: Vec<_> = (3..3 + circuit.bits)
                .map(|i| rows[i % 64] * columns[i / 64])
                .collect();
            let expected = evaluation.evaluate(&point);
            let constant = evaluation.constant();
            let (mut binary, projected) = evaluation.deferred(3, None);
            assert_eq!(
                matches!(binary.projection, BinaryProjection::Prepared { .. }),
                eta != Gf::ZERO
            );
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
                .assign(crate::plonk::hinoki::BinaryWire::constant(false), None)
                .unwrap();
        }
        let circuit = builder.build();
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
            let source = ProductSource {
                operands: &operands[..len],
                gates: &gates[..len],
                weights: &weights,
            };
            let left: Vec<_> = source
                .operands
                .iter()
                .map(|value| if value[0] { Gf::ONE } else { Gf::ZERO })
                .collect();
            let right: Vec<_> = source
                .operands
                .iter()
                .zip(source.gates)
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
        use crate::plonk::{
            Assignment, ConstraintSystem,
            hinoki::circuit::relation::{Packed, Relation},
            keygen::assembly::Assembly,
        };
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
                || crate::circuit::Value::known(Fp::from(5)),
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
        let relation = Relation::compile_binary(&data, None, builder.build(), false, Some(128))
            .expect("separated relation");
        let placement = relation.separated_binary.as_ref().unwrap();
        let BoundBits::Cell(cell) = &placement.bindings[0].bits else {
            panic!("the first binding refers to a committed cell");
        };
        assert_eq!(cell.width, 4);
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
            let mut transcript = Blake3Transcript::with_domain("separated binding test");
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
            cell.bit,
            cell.bit + 3,
        ] {
            packed.words[bit / 64] ^= 1 << (bit % 64);
            assert!(!holds(&packed), "bit {bit}");
            packed.words[bit / 64] ^= 1 << (bit % 64);
        }
        assert!(holds(&packed));
    }
}
