//! Blocks that are built once and then copied.
//!
//! The gates of a hash compression depend on its inputs only through their
//! forms: which bits are constant, and which wires occur in more than one
//! place. A circuit of many hashes therefore builds few distinct blocks.

use super::{
    AffineBuilder, BinaryCircuitBuilder, BinaryWire, FormBuild, Wire,
    projection::{Boundary, locate},
};
use std::{collections::HashMap, sync::Arc};

/// The gates of a block, given its parameters and inputs. A function pointer
/// cannot capture anything else that the gates would depend on.
pub type BlockBody = fn(
    &mut BinaryCircuitBuilder,
    &[usize],
    &[&[BinaryWire]],
    &mut [BinaryWire],
) -> Result<(), &'static str>;

/// The blocks built so far, by everything that their gates depend on.
pub(super) type Templates = HashMap<Vec<usize>, Arc<Template>, FormBuild>;

/// A wire of a block, relative to where the block starts.
#[derive(Clone, Copy, Debug)]
enum Local {
    Slot(u32),
    Derived(u32),
    /// The index of a wire among the distinct wires of the inputs.
    Input(usize),
}

/// A block that was built, and how to copy it.
#[derive(Debug)]
pub(super) struct Template {
    block: usize,
    /// Where the block starts and ends.
    range: [Boundary; 2],
    /// The input wire that each import of the block reads.
    imports: Vec<usize>,
    /// The constant and wires of each output.
    outputs: Vec<(bool, Vec<Local>)>,
    /// The derived wires that depend on a temporary product.
    nonlinear: Vec<u32>,
    nested: bool,
    open_temporary: bool,
}

/// The distinct wires of a block's inputs, in the order of their first use.
#[derive(Default)]
struct Inputs {
    wires: Vec<Wire>,
    indices: HashMap<Wire, usize, FormBuild>,
}

impl BinaryCircuitBuilder {
    /// Add the block that `body` builds, followed by a
    /// [`Self::projection_boundary`].
    ///
    /// `body` gets `parameters` and `inputs`, and writes the wires that the
    /// block returns to `outputs`. It has to depend on nothing else, and on
    /// the inputs only as expressions, not on the slots that they occupy.
    /// The first call for a block runs it. A later call with the same
    /// parameters, whose inputs differ only in which wires they name, copies
    /// that block instead. The circuit is the same as if `body` ran every
    /// time, and so are its digest and proofs.
    ///
    /// `body` runs every time if there were gates or inputs since the last
    /// boundary, or while the builder has word additions left to spend. It
    /// also does if it adds inputs, bindings or word additions, commits a
    /// word operand, adds no gate, or ends a block itself.
    ///
    /// # Errors
    ///
    /// Returns an error for foreign wires, a full builder or an error of
    /// `body`.
    pub fn repeated_block(
        &mut self,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
        body: BlockBody,
    ) -> Result<(), &'static str> {
        for wire in inputs.iter().copied().flatten() {
            self.validate(wire)?;
        }
        let start = self.blocks.end;
        let open = self.circuit.bits != start.bits
            || !self.circuit.gates.is_empty()
            || !self.circuit.derived.is_empty();
        if open || self.word_addition_budgets != [0; 2] {
            body(self, parameters, inputs, outputs)?;
            self.projection_boundary();
            return Ok(());
        }
        let (key, used) = self.block_key(parameters, inputs, outputs.len(), body);
        if let Some(template) = self.templates.get(&key).cloned() {
            return self.copy_block(&template, &used.wires, outputs);
        }

        let outside = |builder: &Self| {
            let circuit = &builder.circuit;
            [
                circuit.inputs.len(),
                circuit.bindings.len(),
                circuit.additions.len(),
                builder.word_operand_uses,
            ]
        };
        let before = outside(self);
        let block = self.blocks.blocks().len();
        let nested = core::mem::take(&mut self.nested);
        let result = body(self, parameters, inputs, outputs);
        let block_nested = self.nested;
        self.nested |= nested;
        result?;
        self.projection_boundary();
        if outside(self) == before
            && let Some(template) = self.template(block, start, &used, outputs, block_nested)
        {
            self.templates.insert(key, Arc::new(template));
        }
        Ok(())
    }

    /// Everything that the gates of a block depend on, and the wires that
    /// the key refers to by their index.
    fn block_key(
        &self,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: usize,
        body: BlockBody,
    ) -> (Vec<usize>, Inputs) {
        let mut key = vec![
            body as usize,
            outputs,
            usize::from(self.fold_constants),
            parameters.len(),
        ];
        key.extend(parameters);
        let mut used = Inputs::default();
        for &input in inputs {
            key.push(input.len());
            for BinaryWire { value, .. } in input {
                key.push(value.wires.len() << 1 | usize::from(value.constant));
                for &wire in value.wires.iter() {
                    let index = *used.indices.entry(wire).or_insert_with(|| {
                        used.wires.push(wire);
                        used.wires.len() - 1
                    });
                    let (derived, nonlinear) = match wire {
                        Wire::Witness(_) => (false, false),
                        Wire::Derived(index) => (true, self.is_marked(index)),
                    };
                    key.push(index << 2 | usize::from(derived) << 1 | usize::from(nonlinear));
                }
            }
        }
        (key, used)
    }

    /// Describe the `block` that was just built from `start`. `None` if it is
    /// not a single block with a gate, or if it reads a wire that is not one
    /// of its inputs.
    fn template(
        &self,
        block: usize,
        start: Boundary,
        inputs: &Inputs,
        outputs: &[BinaryWire],
        nested: bool,
    ) -> Option<Template> {
        let end = self.blocks.end;
        let blocks = self.blocks.blocks();
        if blocks.len() != block + 1 || blocks[block].slots.is_empty() {
            return None;
        }
        let places: HashMap<_, _, FormBuild> = inputs
            .wires
            .iter()
            .map(|&wire| locate(blocks, wire))
            .zip(0..)
            .collect();
        let local = |wire: &Wire| match *wire {
            Wire::Witness(slot) if slot as usize >= start.bits => {
                Some(Local::Slot(slot - start.bits as u32))
            }
            Wire::Derived(index) if index as usize >= start.derived => {
                Some(Local::Derived(index - start.derived as u32))
            }
            wire => inputs.indices.get(&wire).copied().map(Local::Input),
        };
        Some(Template {
            block,
            range: [start, end],
            imports: blocks[block]
                .imports
                .iter()
                .map(|place| places.get(place).copied())
                .collect::<Option<_>>()?,
            outputs: outputs
                .iter()
                .map(|BinaryWire { value, .. }| {
                    let wires = value.wires.iter().map(local).collect::<Option<_>>()?;
                    Some((value.constant, wires))
                })
                .collect::<Option<_>>()?,
            // The builder checked that each derived index fits.
            nonlinear: (start.derived as u32..end.derived as u32)
                .filter(|&index| self.is_marked(index))
                .map(|index| index - start.derived as u32)
                .collect(),
            nested,
            open_temporary: self.open_temporary,
        })
    }

    /// Add a copy of `template` whose distinct input wires are `inputs`.
    fn copy_block(
        &mut self,
        template: &Template,
        inputs: &[Wire],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        // A copied block adds no gate that a recording could log.
        self.stop_recording();
        let start = self.blocks.end;
        let end = start.after(template.range);
        // The indices of the last slot and derived wire have to fit u32.
        if [end.bits, end.derived]
            .iter()
            .any(|&count| u32::try_from(count.saturating_sub(1)).is_err())
        {
            return Err("too many binary slots or derivations");
        }
        let blocks = self.blocks.blocks();
        let imports = template
            .imports
            .iter()
            .map(|&input| locate(blocks, inputs[input]))
            .collect();
        self.blocks.copy(template.block, end, imports);
        self.circuit.bits = end.bits;
        self.bounded = true;
        self.nested |= template.nested;
        self.open_temporary = template.open_temporary;
        let [slot, derived] = [start.bits as u32, start.derived as u32];
        for (output, (constant, wires)) in outputs.iter_mut().zip(&template.outputs) {
            *output = BinaryWire {
                value: AffineBuilder {
                    constant: *constant,
                    wires: wires
                        .iter()
                        .map(|wire| match *wire {
                            Local::Slot(index) => Wire::Witness(slot + index),
                            Local::Derived(index) => Wire::Derived(derived + index),
                            Local::Input(index) => inputs[index],
                        })
                        .collect(),
                },
                owner: (!wires.is_empty()).then_some(self.owner),
            };
        }
        for index in &template.nonlinear {
            self.mark_nonlinear(derived + index);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::BinaryCircuit;

    const WIDTH: usize = 8;

    /// Add two words, with every other carry temporary if the parameter is
    /// set. The outputs mix derived wires, slots and longer forms.
    fn add(
        circuit: &mut BinaryCircuitBuilder,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let mut carry = BinaryWire::default();
        for (i, output) in outputs.iter_mut().enumerate() {
            let [a, b] = [&inputs[0][i], &inputs[1][i]];
            let sum = circuit.xor(&circuit.xor(a, b)?, &carry)?;
            let factors = [circuit.xor(a, b)?, circuit.xor(a, &carry)?];
            carry = if parameters[0] == 1 && i % 2 == 0 {
                circuit.transient(a.clone(), factors)?
            } else {
                circuit.assign(a.clone(), Some(factors))?
            };
            *output = match i % 3 {
                0 => circuit.derive(sum)?,
                1 => circuit.assign(sum, None)?,
                _ => sum,
            };
        }
        Ok(())
    }

    /// Chain blocks that repeat and blocks that only look alike. Return the
    /// circuit, with the number of templates after each block.
    fn chain(copy: bool) -> (BinaryCircuit, Vec<usize>) {
        let mut g = BinaryCircuitBuilder::new();
        let [x, y, z]: [Vec<_>; 3] =
            core::array::from_fn(|_| (0..WIDTH).map(|_| g.input().unwrap()).collect());
        let five: Vec<_> = (0..WIDTH)
            .map(|i| BinaryWire::constant(5 >> i & 1 != 0))
            .collect();
        let six: Vec<_> = (0..WIDTH)
            .map(|i| BinaryWire::constant(6 >> i & 1 != 0))
            .collect();
        g.projection_boundary();
        let mut templates = Vec::new();
        let mut all = Vec::new();
        let mut block = |g: &mut BinaryCircuitBuilder, temporary: usize, a: &[_], b: &[_]| {
            let mut outputs = vec![BinaryWire::default(); WIDTH];
            if copy {
                g.repeated_block(&[temporary], &[a, b], &mut outputs, add)
                    .unwrap();
            } else {
                add(g, &[temporary], &[a, b], &mut outputs).unwrap();
                g.projection_boundary();
            }
            templates.push(g.templates.len());
            all.extend(outputs.clone());
            outputs
        };
        for temporary in [0, 1] {
            let s = block(&mut g, temporary, &x, &y);
            let t = block(&mut g, temporary, &y, &z);
            // The same wires on both sides cancel.
            block(&mut g, temporary, &x, &x);
            block(&mut g, temporary, &x, &five);
            block(&mut g, temporary, &z, &five);
            block(&mut g, temporary, &z, &six);
            // Forms over derived wires, some of them nonlinear.
            let u = block(&mut g, temporary, &s, &z);
            block(&mut g, temporary, &t, &x);
            block(&mut g, temporary, &u, &y);
            // Not at the start of a block.
            g.and(&x[0], &y[0]).unwrap();
            block(&mut g, temporary, &x, &y);
        }
        for wire in all {
            g.assign(wire, None).unwrap();
        }
        (g.build().unwrap(), templates)
    }

    fn digest(circuit: &BinaryCircuit) -> blake2s_simd::Hash {
        let mut hash = blake2s_simd::State::new();
        circuit.absorb(&mut hash);
        hash.finalize()
    }

    #[test]
    fn copied_blocks_give_the_circuit_that_building_them_gives() {
        let (built, _) = chain(false);
        let (copied, templates) = chain(true);
        assert_eq!(
            templates,
            [
                1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12, 12
            ]
        );
        assert_eq!(digest(&copied), digest(&built));
        for seed in [0u32, 0x00ff_ffff, 0x005a_c3e1, 0x0093_7b2d] {
            let inputs: Vec<_> = (0..3 * WIDTH).map(|i| seed >> i & 1 != 0).collect();
            assert_eq!(
                copied.evaluate_with_operands(&inputs).unwrap(),
                built.evaluate_with_operands(&inputs).unwrap()
            );
        }
    }

    #[test]
    fn a_word_addition_budget_turns_copying_off() {
        let mut g = BinaryCircuitBuilder::new().with_word_additions(0, 1);
        let x: Vec<_> = (0..WIDTH).map(|_| g.input().unwrap()).collect();
        g.projection_boundary();
        for _ in 0..2 {
            let mut outputs = vec![BinaryWire::default(); WIDTH];
            g.repeated_block(&[0], &[&x, &x], &mut outputs, add)
                .unwrap();
        }
        assert!(g.templates.is_empty());
    }

    /// Commit the XOR of two inputs as a word operand, then use it.
    fn operand(
        circuit: &mut BinaryCircuitBuilder,
        _: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let [a, b, c] = [0, 1, 2].map(|i| &inputs[0][i]);
        let sum = circuit.commit_word_operand(circuit.xor(a, b)?)?;
        outputs[0] = circuit.assign(circuit.xor(&sum, c)?, None)?;
        Ok(())
    }

    /// Two blocks, the first without a gate.
    fn split(
        circuit: &mut BinaryCircuitBuilder,
        _: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let [a, b] = [0, 1].map(|i| &inputs[0][i]);
        outputs[0] = circuit.derive(circuit.xor(a, b)?)?;
        circuit.projection_boundary();
        outputs[1] = circuit.and(a, b)?;
        Ok(())
    }

    /// A block without a gate.
    fn derivation(
        circuit: &mut BinaryCircuitBuilder,
        _: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        outputs[0] = circuit.derive(circuit.xor(&inputs[0][0], &inputs[0][1])?)?;
        Ok(())
    }

    #[test]
    fn a_block_that_cannot_be_copied_is_built_every_time() {
        for body in [operand as BlockBody, split] {
            let [built, copied] = [false, true].map(|copy| {
                let mut g = BinaryCircuitBuilder::new();
                let [x, y, z] = core::array::from_fn(|_| g.input().unwrap());
                let sum = g.commit_word_operand(g.xor(&x, &y).unwrap()).unwrap();
                g.projection_boundary();
                let mut all = Vec::new();
                for last in [sum, z] {
                    let inputs = [x.clone(), y.clone(), last];
                    let mut outputs = [BinaryWire::default(), BinaryWire::default()];
                    if copy {
                        g.repeated_block(&[], &[&inputs], &mut outputs, body)
                            .unwrap();
                    } else {
                        body(&mut g, &[], &[&inputs], &mut outputs).unwrap();
                        g.projection_boundary();
                    }
                    all.extend(outputs);
                }
                for wire in all {
                    g.assign(wire, None).unwrap();
                }
                digest(&g.build().unwrap())
            });
            assert_eq!(copied, built);
        }
    }

    #[test]
    fn a_block_without_gates_leaves_a_temporary_product_open() {
        let mut g = BinaryCircuitBuilder::new();
        let x: Vec<_> = (0..2).map(|_| g.input().unwrap()).collect();
        g.projection_boundary();
        let mut outputs = [BinaryWire::default()];
        g.repeated_block(&[], &[&x], &mut outputs, derivation)
            .unwrap();
        g.transient(x[0].clone(), [x[0].clone(), x[1].clone()])
            .unwrap();
        g.projection_boundary();
        g.repeated_block(&[], &[&x], &mut outputs, derivation)
            .unwrap();
        assert!(g.build().is_err());
    }
}
