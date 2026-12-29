//! Runs of blocks that are built once and then copied whole.
//!
//! A circuit of many hashes repeats more than its blocks. A membership path
//! is the same sequence of blocks for every note, each reading the ones
//! before it in the same places. [`BinaryCircuitBuilder::repeated_block`]
//! copies each block of such a sequence, but still finds the key of every
//! one, and still runs whatever is between them. A run is the sequence as a
//! whole: built once, and then copied with one key for all of its blocks.

use super::{
    AffineBuilder, BinaryCircuitBuilder, BinaryWire, FormBuild, Wire, Wires,
    projection::{Boundary, import, locate_near},
    repeated_blocks::{BlockBody, BlockKey},
};
use std::{collections::HashMap, sync::Arc};

/// The runs built so far, by everything that their blocks depend on.
pub(super) type Runs = HashMap<BlockKey, Arc<Run>, FormBuild>;

/// The slots that [`BinaryCircuitBuilder::shared_slot`] has made, by their
/// table and by twice their place plus their value.
pub(super) type SharedSlots = HashMap<(usize, usize), u32, FormBuild>;

/// In the imports of a [`Run`], the source of a wire from before the run.
const OUTSIDE: u32 = u32::MAX;

/// A wire of a run, relative to where the run starts.
#[derive(Clone, Copy, Debug)]
enum Local {
    Slot(u32),
    Derived(u32),
    /// The index of a wire among the distinct wires of the inputs.
    Input(usize),
}

/// What a run that is being built reads of the builder apart from its
/// inputs.
#[derive(Debug, Default)]
pub(super) struct RunLog {
    /// The shared slots that the run found, each with its key.
    found: Vec<((usize, usize), u32)>,
    /// Whether the run made a shared slot. A copy would have to make it
    /// too, and only where it is not made yet.
    made: bool,
}

/// A run that was built, and how to copy it.
#[derive(Debug)]
pub(super) struct Run {
    /// The blocks of the run in the builder's compiler.
    blocks: core::ops::Range<usize>,
    /// Where the run starts and ends.
    range: [Boundary; 2],
    /// What each block imports, one block after another. A wire of the run
    /// is the index of its block in the run and its register there. A wire
    /// from before the run is [`OUTSIDE`] and its index among the distinct
    /// wires of the inputs, which the shared slots follow.
    imports: Vec<(u32, u32)>,
    /// Where `imports` ends the imports of each block.
    import_ends: Vec<u32>,
    /// The shared slots that the run reads, by their keys.
    shared: Vec<(usize, usize)>,
    /// The constant of each output, and where `output_wires` ends its wires.
    outputs: Vec<(bool, u32)>,
    /// The wires of the outputs, one output after another.
    output_wires: Vec<Local>,
    /// The derived wires that depend on a temporary product: a bit for
    /// each derived wire of the run, from its first.
    nonlinear: Vec<u64>,
    nested: bool,
    open_temporary: bool,
    /// The slots of the run that are inputs of the circuit, from the run's
    /// first slot, in the order they were made.
    made_inputs: Vec<u32>,
}

/// What a run may not change, so that a copy need not: the bindings, the
/// word additions and the word operands of the circuit, and the word
/// additions that it has left.
type Kept = [usize; 7];

impl BinaryCircuitBuilder {
    fn kept(&self) -> Kept {
        [
            self.circuit.bindings.len(),
            self.circuit.additions.len(),
            self.word_operands.len(),
            self.word_operand_uses,
            self.copies.len(),
            self.word_addition_budgets[0],
            self.word_addition_budgets[1],
        ]
    }

    /// Whether the builder is at a boundary, with nothing after it.
    fn at_boundary(&self) -> bool {
        let circuit = &self.circuit;
        circuit.bits == self.blocks.end.bits
            && circuit.gates.is_empty()
            && circuit.derived.is_empty()
            && circuit.hidden.is_empty()
    }

    /// Add the blocks that `body` builds: a run of them, from a
    /// [`Self::projection_boundary`] to another.
    ///
    /// `body` gets `parameters` and `inputs`, and writes the wires that the
    /// run returns to `outputs`. As the body of [`Self::repeated_block`] it
    /// has to depend on nothing else, and on the inputs only as expressions.
    /// Unlike that body it ends blocks, and may add blocks with
    /// [`Self::repeated_block`], make inputs of the circuit and read
    /// [`Self::shared_slot`]. The first call for a run builds it. A later
    /// call with the same parameters, whose inputs differ only in which
    /// wires they name, copies its blocks instead, without running `body`.
    /// The circuit is the same as if `body` ran every time, and so are its
    /// digest and proofs.
    ///
    /// `body` runs every time if the builder is not at a boundary when the
    /// run begins or when it ends. It also does if it adds bindings, word
    /// additions or word operands, makes a shared slot, or returns a wire
    /// from before the run that is not a wire of its inputs.
    ///
    /// # Errors
    ///
    /// Returns an error for foreign wires, a full builder or an error of
    /// `body`.
    pub fn repeated_run(
        &mut self,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
        body: BlockBody,
    ) -> Result<(), &'static str> {
        let plain = !self.at_boundary()
            || self.open_temporary
            || self.run_log.is_some()
            || self.operand_log.is_some()
            || self.part_log.is_some();
        if plain {
            return body(self, parameters, inputs, outputs);
        }
        let mut indices = core::mem::take(&mut self.wire_indices);
        let keyed = self.block_key(&mut indices, parameters, inputs, outputs.len(), body, 0);
        self.wire_indices = indices;
        let (mut key, used) = keyed?;
        // A run asks for word additions, and gets one where a budget has
        // some left. A run that is copied got none, so it asked only where
        // a budget had none left, as its copy does where the same budgets
        // have none.
        let budgets = self.word_addition_budgets;
        key.push(usize::from(budgets[0] != 0) | usize::from(budgets[1] != 0) << 1);
        let key = BlockKey::new(key);
        if let Some(run) = self.runs.get(&key).cloned() {
            if self.copy_run(&run, &used.wires, outputs)? {
                return Ok(());
            }
            return body(self, parameters, inputs, outputs);
        }
        let start = self.blocks.end;
        let first = self.blocks.blocks().len();
        let kept = self.kept();
        let made_inputs = self.circuit.inputs.len();
        let nested = core::mem::take(&mut self.nested);
        self.run_log = Some(RunLog::default());
        let result = body(self, parameters, inputs, outputs);
        let log = self.run_log.take();
        let run_nested = self.nested;
        self.nested |= nested;
        result?;
        if kept == self.kept()
            && let Some(log) = log
            && let Some(run) = self.run(
                start,
                first,
                &used.wires,
                outputs,
                run_nested,
                log,
                made_inputs,
            )
        {
            self.runs.insert(key, Arc::new(run));
        }
        Ok(())
    }

    /// Describe the run that was just built from `start`, whose first block
    /// is `first`. `None` if it does not end at a boundary, or reads a wire
    /// from before it that a copy could not name.
    #[allow(clippy::too_many_arguments)]
    #[inline(never)]
    fn run(
        &self,
        start: Boundary,
        first: usize,
        inputs: &[Wire],
        outputs: &[BinaryWire],
        nested: bool,
        log: RunLog,
        made_inputs: usize,
    ) -> Option<Run> {
        let end = self.blocks.end;
        let blocks = self.blocks.blocks();
        if log.made || !self.at_boundary() || blocks.len() <= first {
            return None;
        }
        // Where each wire from before the run is, with its index. A wire is
        // mostly of the block that the one before it is of.
        let mut places: HashMap<(usize, usize), u32, FormBuild> = HashMap::default();
        places.reserve(inputs.len());
        let mut near = usize::MAX;
        for (&wire, index) in inputs.iter().zip(0u32..) {
            let place = locate_near(blocks, wire, near);
            near = place.0;
            places.entry(place).or_insert(index);
        }
        let mut shared = Vec::new();
        for (key, slot) in log.found {
            let index = u32::try_from(inputs.len() + shared.len()).ok()?;
            let place = locate_near(blocks, Wire::Witness(slot), near);
            near = place.0;
            if let std::collections::hash_map::Entry::Vacant(entry) = places.entry(place) {
                entry.insert(index);
                shared.push(key);
            }
        }
        let count = blocks[first..]
            .iter()
            .map(|block| block.imports.len())
            .sum();
        let mut imports = Vec::with_capacity(count);
        let mut import_ends = Vec::with_capacity(blocks.len() - first);
        for block in &blocks[first..] {
            for &(owner, register) in &block.imports {
                imports.push(match (owner as usize).checked_sub(first) {
                    Some(block) => (u32::try_from(block).ok()?, register),
                    None => (OUTSIDE, *places.get(&(owner as usize, register as usize))?),
                });
            }
            import_ends.push(u32::try_from(imports.len()).ok()?);
        }
        // Few runs return a wire of their inputs.
        let mut indices: Option<HashMap<Wire, usize, FormBuild>> = None;
        let mut local = |wire: &Wire| match *wire {
            Wire::Witness(slot) if slot as usize >= start.bits => {
                Some(Local::Slot(slot - start.bits as u32))
            }
            Wire::Derived(index) if index as usize >= start.derived => {
                Some(Local::Derived(index - start.derived as u32))
            }
            wire => indices
                .get_or_insert_with(|| inputs.iter().copied().zip(0..).collect())
                .get(&wire)
                .copied()
                .map(Local::Input),
        };
        let mut output_wires = Vec::new();
        let mut output_ends = Vec::with_capacity(outputs.len());
        for BinaryWire { value, .. } in outputs {
            for wire in value.wires.iter() {
                output_wires.push(local(wire)?);
            }
            output_ends.push((value.constant, u32::try_from(output_wires.len()).ok()?));
        }
        // The body made these after the run began, so each is a slot of it.
        let made_inputs = (self.circuit.inputs[made_inputs..].iter())
            .map(|&slot| (slot as usize).checked_sub(start.bits).map(|at| at as u32))
            .collect::<Option<_>>()?;
        let nonlinear = self.marks(start.derived..end.derived);
        Some(Run {
            blocks: first..blocks.len(),
            range: [start, end],
            imports,
            import_ends,
            shared,
            outputs: output_ends,
            output_wires,
            nonlinear,
            nested,
            open_temporary: self.open_temporary,
            made_inputs,
        })
    }

    /// Add a copy of `run` whose distinct input wires are `inputs`. Returns
    /// `false`, having added nothing, if the copy would not be the run built
    /// again here: a shared slot that the run read is not made yet.
    #[inline(never)]
    fn copy_run(
        &mut self,
        run: &Run,
        inputs: &[Wire],
        outputs: &mut [BinaryWire],
    ) -> Result<bool, &'static str> {
        let start = self.blocks.end;
        let end = start.after(run.range);
        // The indices of the last slot and derived wire have to fit u32.
        if [end.bits, end.derived]
            .iter()
            .any(|&count| u32::try_from(count.saturating_sub(1)).is_err())
        {
            return Err("too many binary slots or derivations");
        }
        let blocks = self.blocks.blocks();
        let mut outside = Vec::with_capacity(inputs.len() + run.shared.len());
        // A wire is mostly of the block that the one before it is of.
        let mut near = usize::MAX;
        for &wire in inputs {
            let place = locate_near(blocks, wire, near);
            near = place.0;
            outside.push(import(place));
        }
        for key in &run.shared {
            let Some(&slot) = self.shared_slots.get(key) else {
                return Ok(false);
            };
            let place = locate_near(blocks, Wire::Witness(slot), near);
            near = place.0;
            outside.push(import(place));
        }
        self.blocks.copy_run(
            run.blocks.clone(),
            end,
            &run.imports,
            &run.import_ends,
            &outside,
        );
        self.circuit.bits = end.bits;
        (self.circuit.inputs).extend(run.made_inputs.iter().map(|at| start.bits as u32 + at));
        self.bounded = true;
        self.nested |= run.nested;
        self.open_temporary = run.open_temporary;
        let [slot, derived] = [start.bits as u32, start.derived as u32];
        let here = |wire: &Local| match *wire {
            Local::Slot(index) => Wire::Witness(slot + index),
            Local::Derived(index) => Wire::Derived(derived + index),
            Local::Input(index) => inputs[index],
        };
        let mut first = 0;
        for (output, &(constant, end)) in outputs.iter_mut().zip(&run.outputs) {
            let wires = &run.output_wires[first..end as usize];
            first = end as usize;
            let (wires, owner) = match wires {
                [] => (Wires::default(), None),
                [wire] => (Wires::one(here(wire)), Some(self.owner)),
                wires => (wires.iter().map(here).collect(), Some(self.owner)),
            };
            *output = BinaryWire {
                value: AffineBuilder { constant, wires },
                owner,
            };
        }
        self.mark_nonlinear_from(derived, &run.nonlinear);
        Ok(true)
    }

    /// A new table of shared slots, for [`Self::shared_slot`]. No other
    /// table of any builder in this process has its name.
    pub fn new_shared_slots() -> usize {
        use core::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        NEXT.fetch_add(1, Ordering::Relaxed)
    }

    /// The slot of `table` that holds the constant `value` at `place`. The
    /// first call for a table, a place and a value commits the slot, with a
    /// gate that fixes it to the value. Later calls return the same slot.
    ///
    /// # Errors
    ///
    /// Returns an error for a full builder.
    pub fn shared_slot(
        &mut self,
        table: usize,
        place: usize,
        value: bool,
    ) -> Result<BinaryWire, &'static str> {
        let key = (table, 2 * place + usize::from(value));
        if let Some(&slot) = self.shared_slots.get(&key) {
            if let Some(log) = &mut self.run_log {
                log.found.push((key, slot));
            }
            return Ok(self.wire(slot));
        }
        let wire = self.assign(BinaryWire::constant(value), None)?;
        let slot = self.wire_index(&wire)? as u32;
        self.shared_slots.insert(key, slot);
        if let Some(log) = &mut self.run_log {
            log.made = true;
        }
        Ok(wire)
    }

    /// The slot that [`Self::shared_slot`] would return for the same
    /// arguments, if it is made already.
    pub fn existing_shared_slot(
        &self,
        table: usize,
        place: usize,
        value: bool,
    ) -> Option<BinaryWire> {
        let key = (table, 2 * place + usize::from(value));
        self.shared_slots.get(&key).map(|&slot| self.wire(slot))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::BinaryCircuit;

    const WIDTH: usize = 8;

    /// Add two words, with every other carry temporary if the parameter is
    /// set. The outputs are derived wires, slots and longer forms.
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

    /// A run of `parameters[1]` rounds over a word. A round makes an input
    /// of the circuit, reads a shared slot of the table `parameters[0]`,
    /// mixes them into the word with gates of a block of their own, and
    /// then adds the other word in a block that repeats, every other one
    /// with temporary products if `parameters[2]` is set. The run returns
    /// the word, a bit of its second input and a constant.
    fn rounds(
        circuit: &mut BinaryCircuitBuilder,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let (&[table, rounds, temporary], &[word, other]) = (parameters, inputs) else {
            return Err("a run of rounds takes two words");
        };
        let mut word = word.to_vec();
        for round in 0..rounds {
            let fresh = circuit.input()?;
            let literal = circuit.shared_slot(table, round, round % 2 == 0)?;
            let mut mixed = Vec::with_capacity(WIDTH);
            for (i, bit) in word.iter().enumerate() {
                let sum = circuit.xor(bit, &fresh)?;
                let factors = [other[i].clone(), literal.clone()];
                mixed.push(if i % 2 == 0 {
                    circuit.assign(sum, Some(factors))?
                } else {
                    circuit.derive(circuit.xor(&sum, &literal)?)?
                });
            }
            circuit.projection_boundary();
            let mut sum = vec![BinaryWire::default(); WIDTH];
            let kind = round % 2 * temporary;
            circuit.repeated_block(&[kind], &[&mixed, other], &mut sum, add)?;
            word = sum;
        }
        let rest = [other[1].clone(), BinaryWire::constant(true)];
        for (output, bit) in outputs.iter_mut().zip(word.into_iter().chain(rest)) {
            *output = bit;
        }
        Ok(())
    }

    fn digest(circuit: &BinaryCircuit) -> blake2s_simd::Hash {
        let mut hash = blake2s_simd::State::new();
        circuit.absorb(&mut hash);
        hash.finalize()
    }

    /// What a circuit of runs is like: the circuit, the forms of the wires
    /// that its runs returned, and the number of runs that it can copy
    /// after each.
    type Built = (BinaryCircuit, Vec<(AffineBuilder, bool)>, Vec<usize>);

    /// A circuit of the runs of [`rounds`] over some of its words, each
    /// built by its body if `plain` and by [`BinaryCircuitBuilder::repeated_run`]
    /// otherwise. With `open` a gate comes before the second run, which is
    /// then not at a boundary. `temporary` is 1 if the runs have temporary
    /// products, and 0 if not.
    fn circuit(plain: bool, budgets: [usize; 2], open: bool, temporary: usize) -> Built {
        let mut g = BinaryCircuitBuilder::new().with_word_additions(budgets[0], budgets[1]);
        let [x, y, z]: [Vec<_>; 3] =
            core::array::from_fn(|_| (0..WIDTH).map(|_| g.input().unwrap()).collect());
        let five: Vec<_> = (0..WIDTH)
            .map(|i| BinaryWire::constant(5 >> i & 1 != 0))
            .collect();
        g.projection_boundary();
        let table = BinaryCircuitBuilder::new_shared_slots();
        let mut forms = Vec::new();
        let mut all = Vec::new();
        let mut runs = Vec::new();
        let mut run = |g: &mut BinaryCircuitBuilder, rounds_: usize, a: &[_], b: &[_]| {
            let mut outputs = vec![BinaryWire::default(); WIDTH + 2];
            let parameters = [table, rounds_, temporary];
            if plain {
                rounds(g, &parameters, &[a, b], &mut outputs).unwrap();
            } else {
                g.repeated_run(&parameters, &[a, b], &mut outputs, rounds)
                    .unwrap();
            }
            for output in &outputs {
                g.validate(output).unwrap();
                forms.push((output.value.clone(), output.owner.is_some()));
            }
            runs.push(g.runs.len());
            all.extend(outputs.iter().cloned());
            outputs
        };
        // The first run makes the shared slots, so it is not one to copy.
        let s = run(&mut g, 3, &x, &y);
        if open {
            g.and(&x[0], &y[0]).unwrap();
        }
        let t = run(&mut g, 3, &y, &z);
        run(&mut g, 3, &z, &x);
        // The wires of an earlier run, some of them derived.
        run(&mut g, 3, &s[..WIDTH], &t[..WIDTH]);
        run(&mut g, 3, &t[..WIDTH], &s[..WIDTH]);
        // The same wires on both sides, and constants, are other runs.
        run(&mut g, 3, &x, &x);
        run(&mut g, 3, &x, &five);
        run(&mut g, 3, &y, &five);
        // More rounds make a slot, and then no more.
        run(&mut g, 4, &x, &y);
        run(&mut g, 4, &y, &z);
        run(&mut g, 4, &z, &y);
        for wire in all {
            g.assign(wire, None).unwrap();
        }
        (g.build().unwrap(), forms, runs)
    }

    /// `planned` says whether the circuits keep their blocks: one with
    /// temporary products is given its tables back.
    fn assert_same(copied: &Built, built: &Built, planned: bool) {
        assert_eq!(copied.1, built.1);
        assert_eq!(digest(&copied.0), digest(&built.0));
        let blocks = |circuit: &BinaryCircuit| {
            (circuit.projection.as_ref()).map(|plan| plan.blocks_as_text())
        };
        assert_eq!(blocks(&built.0).is_some(), planned);
        assert_eq!(blocks(&copied.0), blocks(&built.0));
        assert_eq!(copied.0.input_count(), built.0.input_count());
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        for _ in 0..4 {
            let inputs: Vec<_> = (0..built.0.input_count())
                .map(|_| {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    seed & 1 != 0
                })
                .collect();
            assert_eq!(
                copied.0.evaluate(&inputs).unwrap(),
                built.0.evaluate(&inputs).unwrap()
            );
        }
    }

    #[test]
    fn copied_runs_give_the_circuit_that_building_them_gives() {
        for temporary in [0, 1] {
            let built = circuit(true, [0; 2], false, temporary);
            let copied = circuit(false, [0; 2], false, temporary);
            // A run is one to copy from the second time its key comes, if
            // the first made a shared slot.
            assert_eq!(copied.2, [0, 1, 1, 2, 2, 3, 4, 4, 4, 5, 5]);
            assert_eq!(built.2, [0; 11]);
            assert_same(&copied, &built, temporary == 0);
        }
    }

    /// A run that asks for no word addition is copied where the builder has
    /// some left, and is the run that building it there gives.
    #[test]
    fn runs_are_copied_where_word_additions_are_left() {
        let built = circuit(true, [0, 3], false, 1);
        let copied = circuit(false, [0, 3], false, 1);
        assert_eq!(copied.2, [0, 1, 1, 2, 2, 3, 4, 4, 4, 5, 5]);
        assert_same(&copied, &built, false);
    }

    /// A run that does not begin at a boundary is built, and is no run to
    /// copy.
    #[test]
    fn a_run_that_begins_inside_a_block_is_built() {
        for temporary in [0, 1] {
            let built = circuit(true, [0; 2], true, temporary);
            let copied = circuit(false, [0; 2], true, temporary);
            assert_eq!(copied.2, [0, 0, 1, 2, 2, 3, 4, 4, 4, 5, 5]);
            assert_same(&copied, &built, temporary == 0);
        }
    }

    #[test]
    fn a_shared_slot_is_made_once_for_its_table_place_and_value() {
        let mut g = BinaryCircuitBuilder::new();
        let [first, second] = [0, 1].map(|_| BinaryCircuitBuilder::new_shared_slots());
        assert_ne!(first, second);
        assert!(g.existing_shared_slot(first, 3, true).is_none());
        let slot = g.shared_slot(first, 3, true).unwrap();
        assert_eq!(g.bit_count(), 1);
        let index = g.wire_index(&slot).unwrap();
        let again = g.shared_slot(first, 3, true).unwrap();
        assert_eq!(g.wire_index(&again).unwrap(), index);
        let found = g.existing_shared_slot(first, 3, true).unwrap();
        assert_eq!(g.wire_index(&found).unwrap(), index);
        assert_eq!(g.bit_count(), 1);
        // Another value, place or table is another slot.
        for (table, place, value) in [(first, 3, false), (first, 4, true), (second, 3, true)] {
            assert!(g.existing_shared_slot(table, place, value).is_none());
            let other = g.shared_slot(table, place, value).unwrap();
            assert_ne!(g.wire_index(&other).unwrap(), index);
        }
        assert_eq!(g.bit_count(), 4);
        // The slots hold their values.
        let witness = g.build().unwrap().evaluate(&[]).unwrap();
        assert_eq!(witness, [true, false, true, true]);
    }
}
