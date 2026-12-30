//! Evaluate independent pieces of the final block on separate workers,
//! without changing the layout absorbed into the key.

use super::super::{
    super::{Affine, BinaryCircuit, Wire},
    Block, Boundary, Compiler,
};
use super::{Layout, Plan, ProjectedSlots, Table, Template, Templates, slots};
use crate::{binary_field::F128 as F, multicore::prelude::*};
use std::ops::Range;

// At 16 bytes per register, 4096 registers give a worker 64 KiB of work.
// Avoid compiling extra instruction pages for smaller pieces.
const MIN_REGISTERS: usize = 4096;

#[derive(Debug)]
pub(super) struct Schedule {
    tail: Vec<Block>,
}

/// The final block compiled again as independent pieces. The builder makes
/// it from the block's tables before it clears them.
#[derive(Debug)]
pub(in crate::circuit::binary_circuit) struct Tail(Vec<Block>);

impl Tail {
    /// Split the block whose tables `c` holds, which starts at `from`.
    /// Returns `None` if the block is small, has temporary products or has
    /// no cut that separates two independent pieces.
    pub(in crate::circuit::binary_circuit) fn compile(
        c: &mut BinaryCircuit,
        from: Boundary,
    ) -> Option<Self> {
        let end = Boundary {
            bits: c.bits,
            gates: from.gates + c.gates.len(),
            derived: from.derived + c.derived.len(),
            products: from.products + c.products.len(),
        };
        let registers = (end.bits - from.bits) + c.derived.len();
        if !c.hidden.is_empty() || registers < 2 * MIN_REGISTERS {
            return None;
        }
        let mut bounds = vec![from];
        bounds.extend(independent_cuts(c, from));
        bounds.push(end);
        if bounds.len() < 3 {
            return None;
        }
        // The steps are in gate order and the pieces are consecutive, so one
        // pass over the steps finds the steps of every piece.
        let mut next = 0;
        let steps: Vec<Range<usize>> = bounds[1..]
            .iter()
            .map(|b| {
                let start = next;
                let gates = b.gates - from.gates;
                while c
                    .derivation_steps
                    .get(next)
                    .is_some_and(|&(gate, _)| (gate as usize) < gates)
                {
                    next += 1;
                }
                start..next
            })
            .collect();
        // The pieces are compiled without the other blocks, so a wire that
        // leaves its piece has no register to import. Check every piece here
        // instead of relying on the walk that found the cuts.
        let tables = &*c;
        let closed = (0..steps.len()).into_par_iter().all(|i| {
            let steps = &tables.derivation_steps[steps[i].clone()];
            is_closed(tables, from, bounds[i], bounds[i + 1], steps)
        });
        if !closed {
            return None;
        }
        let pieces = || bounds.windows(2).zip(&steps);

        // Lend the wire tables to a circuit that holds one piece at a time.
        // The compiler reads a block's tables from index zero.
        let mut piece = BinaryCircuit {
            wire_offsets: std::mem::take(&mut c.wire_offsets),
            wide_wire_offsets: std::mem::take(&mut c.wide_wire_offsets),
            wide_spans: std::mem::take(&mut c.wide_spans),
            ..BinaryCircuit::default()
        };
        let mut compiler = Compiler::default();
        compiler.end = from;
        let compiled = pieces().try_for_each(|(w, steps)| {
            let [gates, derived, products] = local(from, w[0], w[1]);
            piece.gates.clear();
            piece.gates.extend_from_slice(&c.gates[gates.clone()]);
            piece.products.clear();
            piece.products.extend(
                c.products[products.clone()]
                    .iter()
                    .map(|&gate| gate - gates.start as u32),
            );
            piece.product_factors.clear();
            piece
                .product_factors
                .extend_from_slice(&c.product_factors[products]);
            piece.derived.clear();
            piece.derived.extend_from_slice(&c.derived[derived.clone()]);
            piece.derivation_steps.clear();
            piece.derivation_steps.extend(
                c.derivation_steps[steps.clone()]
                    .iter()
                    .map(|&(gate, last)| (gate - gates.start as u32, last - derived.start as u32)),
            );
            piece.bits = w[1].bits;
            compiler.push(&piece, &Default::default(), &Default::default())
        });
        c.wire_offsets = piece.wire_offsets;
        c.wide_wire_offsets = piece.wide_wire_offsets;
        c.wide_spans = piece.wide_spans;
        compiled?;

        let mut plan = compiler.finish();
        // Only the witness evaluation reads a shape.
        plan.discard_shapes();
        (plan.blocks.len() == bounds.len() - 1 && plan.blocks.iter().all(|b| b.imports.is_empty()))
            .then_some(Self(plan.blocks))
    }
}

/// The ranges of the gates, derived forms and products of the piece between
/// `a` and `b`, as indices of the tables of the block that starts at `from`.
fn local(from: Boundary, a: Boundary, b: Boundary) -> [Range<usize>; 3] {
    [
        a.gates - from.gates..b.gates - from.gates,
        a.derived - from.derived..b.derived - from.derived,
        a.products - from.products..b.products - from.products,
    ]
}

/// Whether the piece between `a` and `b` writes and reads only its own slots
/// and derived forms, and schedules only its own derived forms. `steps` holds
/// the derivation steps of the piece's gates.
fn is_closed(
    c: &BinaryCircuit,
    from: Boundary,
    a: Boundary,
    b: Boundary,
    steps: &[(u32, u32)],
) -> bool {
    let [gates, derived, products] = local(from, a, b);
    let inside = |form: &Affine| {
        c.wires(form).all(|wire| match wire {
            Wire::Witness(i) => (a.bits..b.bits).contains(&(i as usize)),
            Wire::Derived(i) => (a.derived..b.derived).contains(&(i as usize)),
        })
    };
    c.gates[gates.clone()]
        .iter()
        .all(|gate| (a.bits..b.bits).contains(&(gate.output as usize)) && inside(&gate.linear))
        && c.products[products.clone()]
            .iter()
            .all(|&gate| gates.contains(&(gate as usize)))
        && c.product_factors[products].iter().flatten().all(inside)
        && c.derived[derived.clone()].iter().all(inside)
        && steps.iter().all(|&(gate, last)| {
            gates.contains(&(gate as usize)) && derived.contains(&(last as usize))
        })
}

// Walk backwards. A cut is legal only if every wire in the suffix belongs
// to the suffix. Builder order already prevents reads in the other direction.
// `is_closed` checks both directions again for each piece.
fn independent_cuts(c: &BinaryCircuit, from: Boundary) -> Vec<Boundary> {
    let mut cuts = Vec::new();
    let mut steps = c.derivation_steps.as_slice();
    // The tables index their own entries. Wires and boundaries count from
    // the start of the circuit.
    let mut through = c.derived.len();
    // A derived form that follows the last scheduled one belongs to no gate.
    if steps.last().map_or(0, |&(_, last)| last as usize + 1) != through {
        return cuts;
    }
    let mut product = c.products.len();
    let mut first_slot = c.bits;
    let mut first_derived = from.derived + through;
    let mut end = c.bits + first_derived;
    for i in (0..c.gates.len()).rev() {
        let gate = &c.gates[i];
        let mut visit = |form| {
            for w in c.wires(form) {
                match w {
                    Wire::Witness(j) => first_slot = first_slot.min(j as usize),
                    Wire::Derived(j) => first_derived = first_derived.min(j as usize),
                }
            }
        };
        visit(&gate.linear);
        if product > 0 && c.products[product - 1] as usize == i {
            product -= 1;
            for form in &c.product_factors[product] {
                visit(form);
            }
        }
        if steps.last().is_some_and(|&(gate, _)| gate as usize == i) {
            steps = &steps[..steps.len() - 1];
            let start = steps.last().map_or(0, |&(_, j)| j as usize + 1);
            for form in &c.derived[start..through] {
                visit(form);
            }
            through = start;
        }
        if i == 0 {
            break;
        }
        let bits = c.gates[i - 1].output as usize + 1;
        let derived = from.derived + through;
        let size = bits + derived;
        if bits <= first_slot
            && derived <= first_derived
            && end - size >= MIN_REGISTERS
            && size - (from.bits + from.derived) >= MIN_REGISTERS
        {
            cuts.push(Boundary {
                bits,
                gates: from.gates + i,
                derived,
                products: from.products + product,
            });
            end = size;
        }
    }
    cuts.reverse();
    cuts
}

impl Plan {
    /// Keep `tail` for the workers if they can finish every block without
    /// waiting for another block's contributions.
    pub(in crate::circuit::binary_circuit) fn schedule_tail(&mut self, tail: Tail) {
        let Some(layout) = &mut self.alignment else {
            return;
        };
        let (Some(last), Some(first), Some(end)) =
            (self.blocks.last(), tail.0.first(), tail.0.last())
        else {
            return;
        };
        // A final slot can receive its updates after all workers finish.
        // A derived form must see its updates before substitution.
        if self.temporaries != 0
            || layout.positions.last().is_none_or(|p| p.width != 1)
            || !last.imports.is_empty()
            || (
                first.slots.start,
                first.derived.start,
                first.gate,
                first.product,
            ) != (
                last.slots.start,
                last.derived.start,
                last.gate,
                last.product,
            )
            || (end.slots.end, end.derived.end) != (last.slots.end, last.derived.end)
            || self.blocks.iter().any(|b| {
                b.imports
                    .iter()
                    .any(|&(owner, r)| r as usize > self.blocks[owner as usize].slots.len())
            })
        {
            return;
        }
        layout.parallel = Some(Schedule { tail: tail.0 });
    }

    /// The number of pieces of the final block, if the plan keeps them.
    #[cfg(test)]
    pub(crate) fn parallel_pieces(&self) -> Option<usize> {
        let schedule = self.alignment.as_ref()?.parallel.as_ref()?;
        Some(schedule.tail.len())
    }

    /// Whether this thread pool evaluates the pieces of the final block.
    #[cfg(test)]
    pub(crate) fn use_parallel_projection(&self) -> bool {
        self.alignment
            .as_ref()
            .is_some_and(|a| a.parallel.is_some())
            && crate::multicore::current_num_threads() > 1
    }
}

impl Schedule {
    pub(super) fn evaluate<'a, const N: usize>(
        &self,
        plan: &'a Plan,
        layout: &Layout,
        [gates, products]: [Table<'_>; 2],
        shared: bool,
        templates: Vec<Template<N>>,
        store: fn(Vec<Template<N>>) -> Templates,
    ) -> (ProjectedSlots<'a>, F) {
        let outputs = |p: &super::Position, b: &Block| {
            if shared && p.width > 1 {
                0
            } else {
                b.slots.len()
            }
        };
        let bits = plan
            .blocks
            .iter()
            .zip(&layout.positions)
            .map(|(b, p)| outputs(p, b))
            .sum();
        let mut buffer = vec![F::ZERO; bits];
        let mut offsets = Vec::with_capacity(plan.blocks.len());
        let mut remaining = buffer.as_mut_slice();
        let mut jobs = Vec::new();
        let mut offset = 0;
        for (i, b) in plan.blocks.iter().enumerate() {
            offsets.push(offset);
            let p = layout.positions[i];
            let pieces = if i + 1 == plan.blocks.len() {
                &self.tail[..]
            } else {
                std::slice::from_ref(b)
            };
            for piece in pieces {
                let n = outputs(&p, piece);
                let (out, rest) = remaining.split_at_mut(n);
                remaining = rest;
                offset += n;
                jobs.push((piece, b, p, out));
            }
        }
        assert!(remaining.is_empty());

        // Workers own disjoint output slices. Only the constant and imports
        // need a reduction after all the local substitutions finish.
        let results: Vec<_> = jobs
            .into_par_iter()
            .map(|(piece, b, p, out)| {
                if p.width > 1 {
                    let template = &templates[p.group];
                    let combine =
                        |j: usize| template.components[j].scaled(&template.scales[p.lane]);
                    for (j, x) in out.iter_mut().enumerate() {
                        *x = combine(1 + j);
                    }
                    let first = 1 + b.slots.len();
                    let imports = (first..first + b.imports.len())
                        .map(combine)
                        .collect::<Vec<_>>();
                    (piece, combine(0), imports)
                } else {
                    let mut work = vec![F::ZERO; piece.work_len()];
                    piece.evaluate_at(
                        &mut work,
                        &gates,
                        &products,
                        p.gate + (piece.gate - b.gate),
                        p.product + (piece.product - b.product),
                    );
                    piece.propagate(&mut work);
                    out.copy_from_slice(&work[1..1 + out.len()]);
                    (piece, work[0], work[piece.imports_start()..].to_vec())
                }
            })
            .collect();

        let mut constant = F::ZERO;
        let mut pending = vec![Vec::new(); plan.blocks.len()];
        for (block, value, imports) in results.into_iter().rev() {
            constant += value;
            for (&(owner, r), weight) in block.imports.iter().zip(imports) {
                let (owner, r) = (owner as usize, r as usize);
                if shared && plan.grouped(owner) {
                    pending[owner].push((r, weight));
                } else {
                    buffer[offsets[owner] + r - 1] += weight;
                }
            }
        }
        let shared = shared.then(|| slots::Shared {
            templates: store(templates),
            updates: pending
                .into_iter()
                .enumerate()
                .rev()
                .filter(|(_, v)| !v.is_empty())
                .collect(),
            #[cfg(test)]
            storage: Default::default(),
        });
        (
            ProjectedSlots {
                plan,
                buffer,
                offsets: Some(std::borrow::Cow::Owned(offsets)),
                shared,
            },
            constant,
        )
    }
}
