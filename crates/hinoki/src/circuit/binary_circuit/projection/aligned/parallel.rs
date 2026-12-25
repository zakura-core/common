//! Schedule aligned blocks without changing the layout absorbed into the key.

use super::super::{
    super::{BinaryCircuit, Wire},
    Block, Boundary,
};
use super::{Layout, Plan, ProjectedSlots, Table, Template, Templates, slots};
use crate::{binary_field::F128 as F, multicore::prelude::*};

// At 16 bytes per register, 4096 registers give a worker 64 KiB of work.
// Avoid compiling extra instruction pages for smaller pieces.
const MIN_REGISTERS: usize = 4096;

#[derive(Debug)]
pub(super) struct Schedule {
    tail: Vec<Block>,
}

impl Plan {
    pub(in crate::circuit::binary_circuit) fn prepare_parallel_projection(
        &mut self,
        c: &BinaryCircuit,
    ) {
        let Some(layout) = &mut self.alignment else {
            return;
        };
        let Some(last) = self.blocks.last() else {
            return;
        };
        // A final slot can receive its updates after all workers finish.
        // A derived form must see its updates before substitution.
        if !c.hidden.is_empty()
            || layout.positions.last().unwrap().width != 1
            || !last.imports.is_empty()
            || last.work_len() < 2 * MIN_REGISTERS
            || self.blocks.iter().any(|b| {
                b.imports
                    .iter()
                    .any(|&(owner, r)| r > self.blocks[owner].slots.len())
            })
        {
            return;
        }
        let from = Boundary {
            bits: last.slots.start,
            derived: last.derived.start,
            gates: last.gate,
            products: last.product,
        };
        let cuts = independent_cuts(c, from);
        if !cuts.is_empty()
            && let Some(tail) = Self::compile_blocks(c, from, cuts)
        {
            layout.parallel = Some(Schedule { tail });
        }
    }

    pub(crate) fn use_parallel_projection(&self) -> bool {
        self.alignment
            .as_ref()
            .is_some_and(|a| a.parallel.is_some())
            && crate::multicore::current_num_threads() > 1
    }
}

// Walk backwards. A cut is legal only if every wire in the suffix belongs
// to the suffix. Builder order already prevents reads in the other direction.
// The compiler checks the same condition again when it assigns local registers.
fn independent_cuts(c: &BinaryCircuit, from: Boundary) -> Vec<Boundary> {
    let mut cuts = Vec::new();
    let mut steps = c.derivation_steps.as_slice();
    let mut through = c.derived.len();
    let mut product = c.products.len();
    let mut first_slot = c.bits;
    let mut first_derived = through;
    let mut end = c.bits + through;
    for i in (from.gates..c.gates.len()).rev() {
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
        if product > from.products && c.products[product - 1] as usize == i {
            product -= 1;
            for form in &c.product_factors[product] {
                visit(form);
            }
        }
        if steps.last().is_some_and(|&(gate, _)| gate as usize == i) {
            steps = &steps[..steps.len() - 1];
            let start = steps
                .last()
                .map_or(0, |&(_, j)| j as usize + 1)
                .max(from.derived);
            for form in &c.derived[start..through] {
                visit(form);
            }
            through = start;
        }
        if i == from.gates {
            break;
        }
        let bits = c.gates[i - 1].output as usize + 1;
        let size = bits + through;
        if bits <= first_slot
            && through <= first_derived
            && end - size >= MIN_REGISTERS
            && size - (from.bits + from.derived) >= MIN_REGISTERS
        {
            cuts.push(Boundary {
                bits,
                gates: i,
                derived: through,
                products: product,
            });
            end = size;
        }
    }
    cuts.reverse();
    cuts
}

impl Schedule {
    pub(super) fn evaluate<'a, const N: usize>(
        &self,
        plan: &'a Plan,
        layout: &Layout,
        [gates, products]: [Table<'_>; 2],
        order: Option<&slots::SlotOrder>,
        templates: Vec<Template<N>>,
        store: fn(Vec<Template<N>>) -> Templates,
    ) -> (ProjectedSlots<'a>, F) {
        let last = plan.blocks.last().unwrap();
        let prefix = order.map_or(0, |o| o.prefix);
        let mut buffer = vec![F::ZERO; last.slots.end - prefix];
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
                let n = if order.is_some() && p.width > 1 {
                    0
                } else {
                    piece.slots.len()
                };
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
                    let combine = |j| template.combine(p.lane, j);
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
                if order.is_some() && plan.grouped(owner) {
                    pending[owner].push((r, weight));
                } else {
                    buffer[offsets[owner] + r - 1] += weight;
                }
            }
        }
        let shared = order.map(|_| slots::Shared {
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
