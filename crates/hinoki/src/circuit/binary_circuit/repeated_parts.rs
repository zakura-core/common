//! Parts of a block that are built once and then repeated on other wires.
//!
//! A hash compression runs one mixing step some hundred times. The steps
//! differ in the wires they read and, through those, in little else: which
//! of their input bits are constant, and which wires occur in more than one
//! place. So a step is built once for each such pattern. Every later step
//! of the pattern adds the gates and derived wires of the first, with each
//! wire of the first step's inputs replaced by the wire in its place, and
//! each wire that the first step made by the one made in its place.
//!
//! A block's instructions name each wire by where it lies in the block, so
//! the steps of a part are the same words wherever it is repeated, but for
//! where its own wires start and for its inputs. A part that is repeated
//! keeps those words, its [`Template`], and the block is compiled from them.
//! The tables of the block then hold nothing for what the part added,
//! until something reads them, see [`BinaryCircuitBuilder::fill_parts`].
//!
//! A repeated part ends no block and starts none, unlike
//! [`BinaryCircuitBuilder::repeated_block`]. The circuit is the one that
//! running the part's function every time builds.

use alloc::vec::Vec;
use std::collections::HashMap;

use super::{
    Affine, AffineBuilder, BinaryCircuit, BinaryCircuitBuilder, BinaryWire, FormBuild, Gate,
    PackedWireOffset, TemporaryProduct, Wire, Wires,
    projection::{Boundary, step_header, without_factors},
    repeated_blocks::BlockBody,
    span::Span,
};

/// A wire of a part, relative to where the part starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Local {
    Slot(u32),
    Derived(u32),
    /// The index of a wire among the distinct wires of the inputs.
    Input(u32),
}

impl Local {
    /// The wire in a part whose own wires start at `bases` and whose inputs
    /// are `inputs`.
    #[inline(always)]
    fn wire(self, bases: [u32; 2], inputs: &[Wire]) -> Wire {
        match self {
            Self::Slot(slot) => Wire::Witness(bases[0] + slot),
            Self::Derived(index) => Wire::Derived(bases[1] + index),
            Self::Input(index) => inputs[index as usize],
        }
    }
}

/// A form that a part stores.
#[derive(Debug)]
enum Form {
    /// No wire, and the constant.
    Constant(bool),
    /// Only wires that the part made. They keep their distances from each
    /// other, so the form is the stored one at bases that move with the
    /// part. A base is relative to the start of the part, or `u32::MAX` for
    /// a kind of wire that the form lacks.
    Moved { span: Span, bases: [u32; 2] },
    /// A form with a wire of the inputs and at most one wire of each kind.
    /// Each wire is the first of its kind wherever the inputs are, so the
    /// form is the stored one at the wires in `first`.
    Single {
        span: Span,
        first: [Option<Local>; 2],
    },
    /// Any other form with a wire of the inputs: its constant and where
    /// [`Part::wires`] holds its wires, in their order. How far its wires
    /// are from each other depends on the inputs. `like` is the entry of
    /// [`Repeated::alike`] for the forms that were stored as this one was
    /// when the part was built, which are mostly stored alike later too.
    Mixed {
        constant: bool,
        like: u16,
        wires: (u32, u32),
    },
}

impl Form {
    /// For a form that shares no entry of [`Repeated::alike`].
    const ALONE: u16 = u16::MAX;
}

// Which forms were stored alike is a fact of the inputs that a part was built
// on, and no part of what the part adds.
impl PartialEq for Form {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Constant(a), Self::Constant(b)) => a == b,
            (Self::Moved { span: a, bases: at }, Self::Moved { span: b, bases: to }) => {
                a == b && at == to
            }
            (Self::Single { span: a, first: at }, Self::Single { span: b, first: to }) => {
                a == b && at == to
            }
            (
                Self::Mixed {
                    constant: a,
                    wires: at,
                    ..
                },
                Self::Mixed {
                    constant: b,
                    wires: to,
                    ..
                },
            ) => a == b && at == to,
            _ => false,
        }
    }
}

impl Eq for Form {}

/// What a part adds to the circuit, in the order in which it adds it.
#[derive(Debug, PartialEq, Eq)]
enum Step {
    /// A derived wire.
    Derive(Form),
    /// A temporary product: its linear form and its factors.
    Transient(Form, [Form; 2]),
    /// A gate: its linear form and the factors of its product.
    Gate(Form, Option<[Form; 2]>),
}

impl Step {
    fn tag(&self) -> u8 {
        match self {
            Self::Derive(..) => DERIVE,
            Self::Transient(..) => TRANSIENT,
            Self::Gate(..) => GATE,
        }
    }
}

/// A part that was built, and how to repeat it.
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Part {
    steps: Vec<Step>,
    /// The wires of the mixed forms and of the outputs.
    wires: Vec<Local>,
    /// The constant of each output, and where `wires` holds its wires.
    outputs: Vec<(bool, u32, u32)>,
    /// Whether a temporary product of the part depends on another.
    nested: bool,
    /// How many gates, derived wires, temporary products and products the
    /// steps add.
    added: [usize; 4],
    /// One bit for each derived wire of the part that depends on a
    /// temporary product.
    marks: Vec<u64>,
}

/// The steps of a part as the schedule of a block has them.
///
/// A block's schedule names each wire by a register: a slot or a derived
/// wire of the block by where it lies in the block, and any other wire by
/// the order in which the block first reads it. So the steps of a part are
/// the same words wherever the part is repeated, but for where the part's
/// own wires start and for the registers of its inputs.
#[derive(Debug, Default, PartialEq, Eq)]
pub(in crate::circuit::binary_circuit) struct Template {
    /// The words of the steps in the order of the steps. The high half of a
    /// word says what the low half is: the word itself, a slot or a derived
    /// wire of the part counted from the part's first, or an input.
    pub(in crate::circuit::binary_circuit) words: Vec<u64>,
    /// Where the step of each gate starts and ends in `words`.
    pub(in crate::circuit::binary_circuit) gates: Vec<[u32; 2]>,
    /// Where the step of each derived wire starts in `words`, and where its
    /// form ends. The factors of a temporary product follow its form.
    pub(in crate::circuit::binary_circuit) derived: Vec<[u32; 2]>,
    /// The derived wires that are temporary products, counted from the
    /// part's first, and where the factors of each start and end in
    /// `words`.
    pub(in crate::circuit::binary_circuit) temporaries: Vec<[u32; 3]>,
    /// The inputs that the forms of the derived wires read, in the order of
    /// their first use there.
    pub(in crate::circuit::binary_circuit) derived_inputs: Vec<u32>,
    /// The other inputs that the factors of the temporary products read,
    /// in the order of their first use from the last product to the first.
    pub(in crate::circuit::binary_circuit) factor_inputs: Vec<u32>,
    /// The other inputs that the gates read, in the order of their first
    /// use.
    pub(in crate::circuit::binary_circuit) gate_inputs: Vec<u32>,
    /// Whether the last temporary product of the part has a gate after it,
    /// if the part has a gate or a temporary product.
    closed: Option<bool>,
    /// A word with the bits of the length of every form of the derived
    /// wires and of their factors, and one for the forms of the gates.
    pub(in crate::circuit::binary_circuit) lengths: [u32; 2],
    /// The gates that have a product, counted from the part's first.
    pub(in crate::circuit::binary_circuit) products: Vec<u32>,
    /// How many words the steps of the gates have.
    pub(in crate::circuit::binary_circuit) gate_words: usize,
    /// The step of each derived wire as it is without factors, one after
    /// another: the words that `derived` names, under a header that says
    /// the step has no factors.
    pub(in crate::circuit::binary_circuit) derived_words: Vec<u64>,
    /// Where the step of each derived wire starts in `derived_words`.
    pub(in crate::circuit::binary_circuit) derived_starts: Vec<u32>,
}

impl Template {
    /// The kinds of a word, in its high half.
    pub(in crate::circuit::binary_circuit) const SLOT: u64 = 1;
    pub(in crate::circuit::binary_circuit) const DERIVED: u64 = 2;
    pub(in crate::circuit::binary_circuit) const INPUT: u64 = 3;

    fn word(local: Local) -> u64 {
        match local {
            Local::Slot(slot) => Self::SLOT << 32 | u64::from(slot),
            Local::Derived(index) => Self::DERIVED << 32 | u64::from(index),
            Local::Input(index) => Self::INPUT << 32 | u64::from(index),
        }
    }

    /// The steps of `part`, whose stored forms `circuit` holds. `None` for
    /// a part with a form too long for the first word of a step.
    fn of(part: &Part, circuit: &BinaryCircuit) -> Option<Self> {
        let mut words = Vec::new();
        // A form as a schedule writes it: its length, register zero if it
        // has the constant, and its wires in their order. Returns the
        // length.
        let form = |words: &mut Vec<u64>, form: &Form| -> Option<u32> {
            let start = words.len();
            let constant = match *form {
                Form::Constant(constant) => constant,
                Form::Moved { span, .. } | Form::Single { span, .. } => span.constant(),
                Form::Mixed { constant, .. } => constant,
            };
            words.push(0);
            if constant {
                words.push(0);
            }
            match *form {
                Form::Constant(_) => {}
                // The stored form at bases that are counted from the part's
                // first wires names its wires from there too.
                Form::Moved { span, bases } => {
                    words.extend(circuit.wires(&Affine { span, bases }).map(|wire| {
                        Self::word(match wire {
                            Wire::Witness(slot) => Local::Slot(slot),
                            Wire::Derived(index) => Local::Derived(index),
                        })
                    }));
                }
                Form::Single { span, first } => {
                    for wire in circuit.wires(&Affine {
                        span,
                        bases: [0; 2],
                    }) {
                        let kind = usize::from(matches!(wire, Wire::Derived(_)));
                        words.push(Self::word(first[kind]?));
                    }
                }
                Form::Mixed {
                    wires: (first, count),
                    ..
                } => {
                    let locals = &part.wires[first as usize..][..count as usize];
                    words.extend(locals.iter().map(|&local| Self::word(local)));
                }
            }
            let len = u32::try_from(words.len() - start - 1).ok()?;
            words[start] = u64::from(len);
            Some(len)
        };
        let mut steps = Self::default();
        let mut output = 0;
        for step in &part.steps {
            let start = u32::try_from(words.len()).ok()?;
            match step {
                // A header with the length of the form, then the form.
                Step::Derive(linear) => {
                    let len = form(&mut words, linear)?;
                    words[start as usize] = u64::from(step_header(len, true, false)?);
                    steps.lengths[0] |= len;
                    steps
                        .derived
                        .push([start, u32::try_from(words.len()).ok()?]);
                }
                // The step of a derived wire that says it has factors, then
                // the factors each with its length.
                Step::Transient(linear, factors) => {
                    let len = form(&mut words, linear)?;
                    words[start as usize] = u64::from(step_header(len, true, true)?);
                    steps.lengths[0] |= len;
                    let wire = u32::try_from(steps.derived.len()).ok()?;
                    let from = u32::try_from(words.len()).ok()?;
                    steps.derived.push([start, from]);
                    for factor in factors {
                        steps.lengths[0] |= form(&mut words, factor)?;
                    }
                    steps
                        .temporaries
                        .push([wire, from, u32::try_from(words.len()).ok()?]);
                    steps.closed = Some(false);
                }
                // A header with the length of the form, the output, the
                // form without its length, and the factors each with its
                // length. The form puts its length where the output goes.
                Step::Gate(linear, factors) => {
                    words.push(0);
                    let len = form(&mut words, linear)?;
                    let header = step_header(len, false, factors.is_some())?;
                    words[start as usize] = u64::from(header);
                    words[start as usize + 1] = Self::word(Local::Slot(output));
                    steps.lengths[1] |= len;
                    for factor in factors.iter().flatten() {
                        steps.lengths[1] |= form(&mut words, factor)?;
                    }
                    let end = u32::try_from(words.len()).ok()?;
                    steps.gates.push([start, end]);
                    steps.gate_words += (end - start) as usize;
                    if factors.is_some() {
                        steps.products.push(output);
                    }
                    steps.closed = Some(true);
                    output = output.checked_add(1)?;
                }
            }
        }
        // Which inputs the steps read first, as a block gives its imports
        // registers: the forms of the derived wires, then the factors of
        // the temporary products from the last to the first, then the
        // gates.
        let mut read = Vec::new();
        let Self {
            gates,
            derived,
            temporaries,
            derived_inputs,
            factor_inputs,
            gate_inputs,
            ..
        } = &mut steps;
        let factors: Vec<[u32; 2]> = (temporaries.iter().rev())
            .map(|&[_, start, end]| [start, end])
            .collect();
        for (steps, inputs) in [
            (&*derived, derived_inputs),
            (&factors, factor_inputs),
            (&*gates, gate_inputs),
        ] {
            for &[start, end] in steps {
                for &word in &words[start as usize..end as usize] {
                    let index = word as u32;
                    if word >> 32 != Self::INPUT {
                        continue;
                    }
                    if read.len() <= index as usize {
                        read.resize(index as usize + 1, false);
                    }
                    if !read[index as usize] {
                        read[index as usize] = true;
                        inputs.push(index);
                    }
                }
            }
        }
        // A block first writes the steps of its derived wires without their
        // factors, so those are kept one after another as well.
        for &[start, end] in &steps.derived {
            (steps.derived_starts).push(u32::try_from(steps.derived_words.len()).ok()?);
            (steps.derived_words).extend_from_slice(&words[start as usize..end as usize]);
        }
        for &[wire, ..] in &steps.temporaries {
            let header = &mut steps.derived_words[steps.derived_starts[wire as usize] as usize];
            *header = u64::from(without_factors(*header as u32));
        }
        steps.words = words;
        Some(steps)
    }
}

/// A part that was repeated in the block that is being built: which part,
/// the indices in the block of what it added, the first slot and
/// derived wire that it made, and where [`Replays::wires`] holds its inputs.
#[derive(Clone, Copy, Debug)]
pub(in crate::circuit::binary_circuit) struct Instance {
    part: u32,
    pub(in crate::circuit::binary_circuit) gate: u32,
    pub(in crate::circuit::binary_circuit) derived: u32,
    /// Where the table of the factors holds those of the part.
    product: u32,
    /// Where the table of the temporary products holds those of the part.
    hidden: u32,
    pub(in crate::circuit::binary_circuit) bases: [u32; 2],
    pub(in crate::circuit::binary_circuit) wires: (u32, u32),
    /// Whether the tables hold nothing for what the part added, see
    /// [`Replays::holes`]. Then the steps of the part are all that says
    /// what it added, until
    /// [`BinaryCircuitBuilder::fill_parts`] writes the tables.
    pub(in crate::circuit::binary_circuit) unwritten: bool,
}

impl Instance {
    /// Where the table of the factors holds those of the part.
    pub(in crate::circuit::binary_circuit) fn products(&self) -> usize {
        self.product as usize
    }
}

/// The parts that were repeated in the block that is being built, in their
/// order. A block is compiled from the steps of these parts and from the
/// tables for everything else, and is the block that the tables alone give
/// once they are written.
#[derive(Debug, Default)]
pub(in crate::circuit::binary_circuit) struct Replays {
    pub(in crate::circuit::binary_circuit) instances: Vec<Instance>,
    pub(in crate::circuit::binary_circuit) wires: Vec<Wire>,
    /// How many gates, derived wires, products and temporary products the
    /// parts made that left their steps unwritten. The tables hold nothing
    /// for these, so an entry of a table lies as many places before its
    /// index as the unwritten parts before it made. Everything names a
    /// gate, a derived wire or a product by its index.
    pub(in crate::circuit::binary_circuit) holes: [usize; 4],
}

impl Replays {
    pub(in crate::circuit::binary_circuit) fn clear(&mut self) {
        self.instances.clear();
        self.wires.clear();
        self.holes = [0; 4];
    }
}

/// The form that was stored last for one kind of mixed form of a part: its
/// offsets, with zeros after them, and where the builder keeps them.
#[derive(Clone, Copy, Debug)]
struct Alike {
    offsets: [PackedWireOffset; Alike::WIRES],
    wires: u8,
    span: Span,
}

impl Alike {
    // Most forms have this many wires or fewer.
    const WIRES: usize = 4;
}

/// A part that can be repeated, with what repeating it has stored.
#[derive(Debug, Default)]
struct Repeated {
    part: Part,
    alike: Vec<Alike>,
    /// The steps as a schedule has them, once the part has been repeated
    /// twice: nothing inside if the part has a form too long for a step.
    template: Option<Option<Template>>,
    /// Whether the part has been repeated.
    repeated: bool,
}

/// What [`BinaryCircuitBuilder::repeated_part`] does with a part that it
/// has built before.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Mode {
    /// Repeat it in a release build, and check it in a debug build.
    #[default]
    Default,
    /// Add what the first one added, on the wires of this one.
    Repeat,
    /// Run the function, and panic if it adds anything else than repeating
    /// the first one would.
    Check,
    /// Run the function.
    Off,
}

/// The distinct wires of the inputs of one call, each with its index in the
/// order of their first use. An entry of an earlier call has another stamp,
/// so a call clears nothing.
#[derive(Debug, Default)]
struct Seen {
    stamp: u32,
    count: u32,
    // A power of two, at least twice `count`.
    entries: Vec<(u32, u32, Wire)>,
}

impl Seen {
    const START: usize = 1 << 11;

    /// Forget the wires of the last call.
    fn restart(&mut self) {
        self.count = 0;
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 || self.entries.is_empty() {
            let size = self.entries.len().max(Self::START);
            self.entries.clear();
            self.entries.resize(size, (0, 0, Wire::Witness(0)));
            self.stamp = 1;
        }
    }

    #[inline]
    fn place(&self, wire: Wire) -> usize {
        let word = match wire {
            Wire::Witness(index) => u64::from(index),
            Wire::Derived(index) => u64::from(index) | 1 << 32,
        };
        (word.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize & (self.entries.len() - 1)
    }

    /// The index of `wire`, and whether this call had not seen it.
    #[inline]
    fn index(&mut self, wire: Wire) -> (u32, bool) {
        if (self.count as usize + 1) * 2 > self.entries.len() {
            self.grow();
        }
        let mask = self.entries.len() - 1;
        let mut at = self.place(wire);
        loop {
            let entry = &mut self.entries[at];
            if entry.0 != self.stamp {
                *entry = (self.stamp, self.count, wire);
                self.count += 1;
                return (self.count - 1, true);
            }
            if entry.2 == wire {
                return (entry.1, false);
            }
            at = (at + 1) & mask;
        }
    }

    /// The index of `wire` if the last call saw it.
    fn get(&self, wire: Wire) -> Option<u32> {
        if self.entries.is_empty() {
            return None;
        }
        let mask = self.entries.len() - 1;
        let mut at = self.place(wire);
        loop {
            let entry = &self.entries[at];
            if entry.0 != self.stamp {
                return None;
            }
            if entry.2 == wire {
                return Some(entry.1);
            }
            at = (at + 1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let size = (2 * self.entries.len()).max(Self::START);
        let old = core::mem::replace(&mut self.entries, vec![(0, 0, Wire::Witness(0)); size]);
        let (stamp, mask) = (self.stamp.max(1), size - 1);
        self.stamp = stamp;
        for (_, index, wire) in old.into_iter().filter(|entry| entry.0 == stamp) {
            let mut at = self.place(wire);
            while self.entries[at].0 == stamp {
                at = (at + 1) & mask;
            }
            self.entries[at] = (stamp, index, wire);
        }
    }
}

/// The parts that a builder has built, by everything that their gates
/// depend on.
#[derive(Debug, Default)]
pub(super) struct Parts {
    /// Where `built` holds the part, or `None` for a part that cannot be
    /// repeated.
    known: HashMap<Vec<usize>, Option<u32>, FormBuild>,
    built: Vec<Repeated>,
    pub(super) mode: Mode,
    // The key and the distinct input wires of a call. Kept between calls
    // for their allocations.
    key: Vec<usize>,
    wires: Vec<Wire>,
    seen: Seen,
}

impl Parts {
    /// The steps of the part of `instance`.
    pub(in crate::circuit::binary_circuit) fn template(&self, instance: &Instance) -> &Template {
        let repeated = &self.built[instance.part as usize];
        (repeated.template.as_ref().and_then(Option::as_ref))
            .expect("a part with an instance has its steps")
    }

    /// Forget every part. The forms of a part are kept in the tables of the
    /// builder that built it.
    pub(super) fn clear(&mut self) {
        self.known.clear();
        self.built.clear();
    }
}

#[cfg(test)]
std::thread_local! {
    /// Whether a part that is repeated on this thread writes the tables,
    /// as it does where the tables are read.
    pub(super) static WRITTEN_PARTS: core::cell::Cell<bool> =
        const { core::cell::Cell::new(false) };
}

/// Whether every repeated part is to write the tables. Only a test asks
/// for that.
fn written_parts() -> bool {
    #[cfg(test)]
    return WRITTEN_PARTS.get();
    #[cfg(not(test))]
    false
}

/// The tags of [`Step`] in the log of a part that is being built.
pub(super) const DERIVE: u8 = 0;
pub(super) const TRANSIENT: u8 = 1;
pub(super) const GATE: u8 = 2;

/// Where a part starts, and what it must leave as it was.
struct Start {
    bits: usize,
    derived: usize,
    tables: [usize; 4],
    outside: [usize; 7],
    end: Boundary,
}

impl BinaryCircuitBuilder {
    fn part_start(&self) -> Start {
        let circuit = &self.circuit;
        Start {
            bits: circuit.bits,
            derived: self.derived_count(),
            tables: [
                self.gates_len(),
                self.derived_len(),
                self.hidden_len(),
                circuit.products.len() + self.replays.holes[2],
            ],
            outside: [
                circuit.inputs.len(),
                circuit.bindings.len(),
                circuit.additions.len(),
                self.word_operand_uses,
                self.word_operands.len(),
                self.word_addition_budgets[0],
                self.word_addition_budgets[1],
            ],
            end: self.blocks.end,
        }
    }

    /// Add the part that `body` builds.
    ///
    /// `body` gets `parameters` and `inputs`, and writes every wire that the
    /// part returns to `outputs`. It has to depend on nothing else, and on
    /// the inputs only as expressions, not on the slots that they occupy.
    /// The first call for a part runs it. A later call with the same
    /// parameters, whose inputs differ only in which wires they name, adds
    /// what that one added, on the wires of this call. The circuit is the
    /// same as if `body` ran every time, and so are its digest and proofs.
    ///
    /// `body` runs every time if it adds an input, a binding, a word
    /// addition or a word operand, or if it ends a block. A part may ask
    /// for a word addition of a kind that the builder has none left of.
    ///
    /// # Errors
    ///
    /// Returns an error for foreign wires, a full builder or an error of
    /// `body`.
    pub fn repeated_part(
        &mut self,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
        body: BlockBody,
    ) -> Result<(), &'static str> {
        let mode = match self.parts.mode {
            Mode::Default if cfg!(debug_assertions) => Mode::Check,
            Mode::Default => Mode::Repeat,
            mode => mode,
        };
        if mode == Mode::Off {
            return body(self, parameters, inputs, outputs);
        }
        self.part_key(parameters, inputs, outputs.len(), body)?;
        let known = self.parts.known.get(self.parts.key.as_slice()).copied();
        match known {
            Some(Some(index)) if mode == Mode::Repeat => {
                // Repeating a part runs no function, so nothing else reads
                // the part meanwhile.
                let index = index as usize;
                let mut repeated = core::mem::take(&mut self.parts.built[index]);
                let wires = core::mem::take(&mut self.parts.wires);
                let result = self.repeat_part_on(index, &mut repeated, &wires, outputs);
                self.parts.wires = wires;
                self.parts.built[index] = repeated;
                result
            }
            Some(Some(index)) => {
                let wires = self.parts.wires.clone();
                let built = self.build_part(&wires, parameters, inputs, outputs, body)?;
                assert_eq!(
                    built.as_ref().map(|built| &built.part),
                    Some(&self.parts.built[index as usize].part),
                    "a part differs from the one it would repeat"
                );
                Ok(())
            }
            Some(None) => body(self, parameters, inputs, outputs),
            None => {
                let key = self.parts.key.clone();
                let wires = self.parts.wires.clone();
                let built = self.build_part(&wires, parameters, inputs, outputs, body)?;
                let index = match built {
                    Some(built) => u32::try_from(self.parts.built.len()).ok().inspect(|_| {
                        self.parts.built.push(built);
                    }),
                    None => None,
                };
                self.parts.known.insert(key, index);
                Ok(())
            }
        }
    }

    /// Everything that the gates of a part depend on, into the key of
    /// `parts`, and the distinct wires of the inputs in the order of their
    /// first use, which the key refers to by their index. An error for an
    /// input that is no wire of this builder.
    fn part_key(
        &mut self,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: usize,
        body: BlockBody,
    ) -> Result<(), &'static str> {
        let mut key = core::mem::take(&mut self.parts.key);
        let mut wires = core::mem::take(&mut self.parts.wires);
        let mut seen = core::mem::take(&mut self.parts.seen);
        key.clear();
        wires.clear();
        seen.restart();
        // A sum asks for a word addition, and gets one where a budget has
        // some left. With none left it builds gates in their place. A part
        // that gets one is not repeated.
        let budgets = self.word_addition_budgets;
        key.extend([
            body as usize,
            outputs,
            usize::from(self.fold_constants)
                | usize::from(budgets[0] != 0) << 1
                | usize::from(budgets[1] != 0) << 2,
            parameters.len(),
        ]);
        key.extend(parameters);
        let (bits, derived_wires) = (self.circuit.bits, self.derived_count());
        let mut result = Ok(());
        'inputs: for &input in inputs {
            key.push(input.len());
            for BinaryWire { value, owner } in input {
                if owner.is_some_and(|owner| owner != self.owner) {
                    result = Err("binary wire belongs to another builder");
                    break 'inputs;
                }
                key.push(value.wires.len() << 1 | usize::from(value.constant));
                for &wire in value.wires.iter() {
                    let (known, derived, nonlinear) = match wire {
                        Wire::Witness(slot) => ((slot as usize) < bits, false, false),
                        Wire::Derived(index) => (
                            (index as usize) < derived_wires,
                            true,
                            self.is_marked(index),
                        ),
                    };
                    if !known {
                        result = Err("binary wire index out of range");
                        break 'inputs;
                    }
                    let (index, new) = seen.index(wire);
                    if new {
                        wires.push(wire);
                    }
                    key.push(
                        (index as usize) << 2 | usize::from(derived) << 1 | usize::from(nonlinear),
                    );
                }
            }
        }
        self.parts.key = key;
        self.parts.wires = wires;
        self.parts.seen = seen;
        result
    }

    /// Run `body`, and describe what it added. `None` if that cannot be
    /// repeated.
    fn build_part(
        &mut self,
        wires: &[Wire],
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
        body: BlockBody,
    ) -> Result<Option<Repeated>, &'static str> {
        let start = self.part_start();
        let nested = core::mem::take(&mut self.nested);
        let enclosing = self.part_log.replace(Vec::new());
        let result = body(self, parameters, inputs, outputs);
        let log = core::mem::replace(&mut self.part_log, enclosing);
        let log = log.expect("the log of the part that was built");
        // What this part added, the part around it added too.
        if let Some(enclosing) = &mut self.part_log {
            enclosing.extend_from_slice(&log);
        }
        let part_nested = self.nested;
        self.nested |= nested;
        result?;
        Ok(self.describe_part(&start, &log, wires, outputs, part_nested))
    }

    /// Describe the part that was built from `start` and added the steps of
    /// `log`. `None` if it added anything else, or reads a wire that is
    /// neither its own nor one of its inputs.
    fn describe_part(
        &self,
        start: &Start,
        log: &[u8],
        wires: &[Wire],
        outputs: &[BinaryWire],
        nested: bool,
    ) -> Option<Repeated> {
        let circuit = &self.circuit;
        let end = self.part_start();
        if end.outside != start.outside || end.end != start.end {
            return None;
        }
        let count = |tag| log.iter().filter(|&&step| step == tag).count();
        let [gates, derived, hidden, products] = start.tables;
        let added = |table: usize| end.tables[table].checked_sub(start.tables[table]);
        if added(0)? != count(GATE)
            || added(1)? != count(DERIVE) + count(TRANSIENT)
            || added(2)? != count(TRANSIENT)
            || end.bits.checked_sub(start.bits)? != count(GATE)
        {
            return None;
        }
        let bases = [
            u32::try_from(start.bits).ok()?,
            u32::try_from(start.derived).ok()?,
        ];
        let seen = &self.parts.seen;
        let local = |wire: Wire| match wire {
            Wire::Witness(slot) if slot >= bases[0] => Some(Local::Slot(slot - bases[0])),
            Wire::Derived(index) if index >= bases[1] => Some(Local::Derived(index - bases[1])),
            // The indices are those of the last key, which is this part's
            // unless a part inside it made another. So an index is checked
            // against the wires of this one, which are searched without it.
            wire => (seen.get(wire))
                .filter(|&index| wires.get(index as usize) == Some(&wire))
                .or_else(|| {
                    let index = wires.iter().position(|&input| input == wire)?;
                    Some(index as u32)
                })
                .map(Local::Input),
        };
        let mut locals = Vec::new();
        let mut alike = Vec::<Alike>::new();
        let mut groups = HashMap::<(usize, [u32; Alike::WIRES]), u16>::new();
        let mut form = |affine: &Affine| {
            let first_local = locals.len();
            let mut own = true;
            let mut kinds = [0usize; 2];
            let mut first = [None; 2];
            for wire in circuit.wires(affine) {
                let kind = usize::from(matches!(wire, Wire::Derived(_)));
                let wire = local(wire)?;
                own &= !matches!(wire, Local::Input(_));
                if kinds[kind] == 0 {
                    first[kind] = Some(wire);
                }
                kinds[kind] += 1;
                locals.push(wire);
            }
            let wires = locals.len() - first_local;
            if wires == 0 {
                return Some(Form::Constant(affine.constant()));
            }
            if own {
                locals.truncate(first_local);
                let relative = |kind: usize| match affine.bases[kind] {
                    u32::MAX => u32::MAX,
                    base => base - bases[kind],
                };
                return Some(Form::Moved {
                    span: affine.span,
                    bases: [relative(0), relative(1)],
                });
            }
            // A form of few wires is stored as their offsets from the first
            // of each kind, which pack.
            let stored = &circuit.wire_offsets[affine.span.range(&circuit.wide_spans)];
            let packed = stored.len() == wires && !stored.contains(&PackedWireOffset::WIDE);
            if kinds[0] <= 1 && kinds[1] <= 1 && packed {
                locals.truncate(first_local);
                return Some(Form::Single {
                    span: affine.span,
                    first,
                });
            }
            let mut like = Form::ALONE;
            if wires <= Alike::WIRES && packed {
                let mut offsets = [PackedWireOffset(0); Alike::WIRES];
                offsets[..wires].copy_from_slice(stored);
                let key = (wires, offsets.map(|offset| offset.0));
                if let Some(&group) = groups.get(&key) {
                    like = group;
                } else if alike.len() < usize::from(Form::ALONE) {
                    like = alike.len() as u16;
                    groups.insert(key, like);
                    alike.push(Alike {
                        offsets,
                        wires: wires as u8,
                        span: affine.span.with_constant(false),
                    });
                }
            }
            Some(Form::Mixed {
                constant: affine.constant(),
                like,
                wires: (u32::try_from(first_local).ok()?, u32::try_from(wires).ok()?),
            })
        };
        let [mut gate, mut wire, mut temporary, mut product] = [gates, derived, hidden, products];
        // No part leaves its steps unwritten inside one that is being
        // built, so every entry that this part added lies as far before
        // its index.
        let holes = self.replays.holes;
        let mut steps = Vec::with_capacity(log.len());
        let mut marks = vec![0u64; (end.tables[1] - derived).div_ceil(64)];
        for &tag in log {
            if tag != GATE {
                let made = wire - derived;
                let index = u32::try_from(start.derived + made).ok()?;
                if self.is_marked(index) {
                    marks[made / 64] |= 1 << (made % 64);
                }
            }
            steps.push(match tag {
                DERIVE => {
                    wire += 1;
                    Step::Derive(form(&circuit.derived[wire - 1 - holes[1]])?)
                }
                TRANSIENT => {
                    let TemporaryProduct {
                        derived_index,
                        factors: [left, right],
                    } = &circuit.hidden[temporary - holes[3]];
                    if *derived_index as usize != wire {
                        return None;
                    }
                    wire += 1;
                    temporary += 1;
                    let linear = form(&circuit.derived[wire - 1 - holes[1]])?;
                    Step::Transient(linear, [form(left)?, form(right)?])
                }
                _ => {
                    let Gate { output, linear } = &circuit.gates[gate - holes[0]];
                    if *output as usize != start.bits + (gate - gates) {
                        return None;
                    }
                    let linear = form(linear)?;
                    let factors =
                        if circuit.products.get(product - holes[2]) == Some(&(gate as u32)) {
                            product += 1;
                            let [left, right] = &circuit.product_factors[product - 1 - holes[2]];
                            Some([form(left)?, form(right)?])
                        } else {
                            None
                        };
                    gate += 1;
                    Step::Gate(linear, factors)
                }
            });
        }
        if product != end.tables[3] {
            return None;
        }
        let mut returned = Vec::with_capacity(outputs.len());
        for output in outputs {
            let first_local = locals.len();
            for &wire in output.value.wires.iter() {
                locals.push(local(wire)?);
            }
            returned.push((
                output.value.constant,
                u32::try_from(first_local).ok()?,
                u32::try_from(locals.len() - first_local).ok()?,
            ));
        }
        let part = Part {
            steps,
            wires: locals,
            outputs: returned,
            nested,
            added: [
                count(GATE),
                count(DERIVE) + count(TRANSIENT),
                count(TRANSIENT),
                product - products,
            ],
            marks,
        };
        Some(Repeated {
            part,
            alike,
            template: None,
            repeated: false,
        })
    }

    /// Add the part of `repeated` on the wires `inputs`.
    fn repeat_part_on(
        &mut self,
        index: usize,
        repeated: &mut Repeated,
        inputs: &[Wire],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let Repeated {
            part,
            alike,
            template,
            repeated,
        } = repeated;
        // A part that is repeated twice is mostly repeated many times, and
        // one that is repeated once has no use for its steps.
        if *repeated && template.is_none() {
            *template = Some(Template::of(part, &self.circuit));
        }
        *repeated = true;
        let template = template.as_ref().and_then(Option::as_ref);
        let tables = [self.gates_len(), self.derived_len()];
        if outputs.len() != part.outputs.len() {
            return Err("a part returns as many wires as the one it repeats");
        }
        let [gates, derived, hidden, products] = part.added;
        let bases = [
            u32::try_from(self.circuit.bits).map_err(|_| "too many binary slots")?,
            u32::try_from(self.derived_count()).map_err(|_| "too many binary derivations")?,
        ];
        // Every wire that the part makes has an index.
        if gates != 0 {
            u32::try_from(self.circuit.bits + (gates - 1)).map_err(|_| "too many binary slots")?;
        }
        if derived != 0 {
            u32::try_from(self.derived_count() + (derived - 1))
                .map_err(|_| "too many binary derivations")?;
        }
        self.mark_nonlinear_from(bases[1], &part.marks);
        // A part with a template leaves its steps to the template, and the
        // tables hold nothing for them. A part that is being built reads the
        // tables of what it added, so inside one the tables are written.
        // A builder that has ended no block may never end one, and then
        // its circuit is its tables.
        let replays = &mut self.replays;
        let instance = match template {
            Some(_) if self.bounded || self.block_ends => {
                let table = |len: usize| u32::try_from(len).ok();
                (|| {
                    Some(Instance {
                        part: table(index)?,
                        gate: table(tables[0])?,
                        derived: table(tables[1])?,
                        product: table(self.circuit.products.len() + replays.holes[2])?,
                        hidden: table(self.circuit.hidden.len() + replays.holes[3])?,
                        bases,
                        wires: (table(replays.wires.len())?, table(inputs.len())?),
                        unwritten: self.part_log.is_none() && !written_parts(),
                    })
                })()
            }
            _ => None,
        };
        if let (Some(instance), Some(template)) = (instance, template)
            && instance.unwritten
        {
            replays.wires.extend_from_slice(inputs);
            replays.instances.push(instance);
            // The tables hold nothing for the part.
            replays.holes[0] += gates;
            replays.holes[1] += derived;
            replays.holes[2] += template.products.len();
            replays.holes[3] += template.temporaries.len();
            let circuit = &mut self.circuit;
            circuit.bits += gates;
            if let Some(closed) = template.closed {
                self.open_temporary = !closed;
            }
            self.nested |= part.nested;
            self.part_outputs(part, bases, inputs, outputs);
            return Ok(());
        }
        let circuit = &mut self.circuit;
        circuit.gates.reserve(gates);
        circuit.derived.reserve(derived);
        circuit.hidden.reserve(hidden);
        circuit.products.reserve(products);
        circuit.product_factors.reserve(products);
        let locals = part.wires.as_slice();
        let mut output = bases[0];
        for step in &part.steps {
            match step {
                Step::Derive(form) => {
                    let affine = self.repeated_form(form, locals, alike, bases, inputs)?;
                    self.circuit.derived.push(affine);
                }
                Step::Transient(linear, [left, right]) => {
                    self.open_temporary = true;
                    let value = self.repeated_form(linear, locals, alike, bases, inputs)?;
                    let factors = [
                        self.repeated_form(left, locals, alike, bases, inputs)?,
                        self.repeated_form(right, locals, alike, bases, inputs)?,
                    ];
                    self.circuit.hidden.push(TemporaryProduct {
                        derived_index: self.derived_len() as u32,
                        factors,
                    });
                    self.circuit.derived.push(value);
                }
                Step::Gate(linear, product) => {
                    let linear = self.repeated_form(linear, locals, alike, bases, inputs)?;
                    let product = match product {
                        Some([left, right]) => Some([
                            self.repeated_form(left, locals, alike, bases, inputs)?,
                            self.repeated_form(right, locals, alike, bases, inputs)?,
                        ]),
                        None => None,
                    };
                    self.circuit.bits += 1;
                    self.push_gate(Gate { output, linear }, product);
                    output = output.wrapping_add(1);
                }
            }
        }
        if let Some(log) = &mut self.part_log {
            log.extend(part.steps.iter().map(Step::tag));
        }
        self.nested |= part.nested;
        if let Some(instance) = instance {
            self.replays.wires.extend_from_slice(inputs);
            self.replays.instances.push(instance);
        }
        self.part_outputs(part, bases, inputs, outputs);
        Ok(())
    }

    /// Write the wires that `part` returns at `bases` on `inputs`.
    fn part_outputs(
        &self,
        part: &Part,
        bases: [u32; 2],
        inputs: &[Wire],
        outputs: &mut [BinaryWire],
    ) {
        let locals = part.wires.as_slice();
        let owner = self.owner;
        let wire = |local: Local| local.wire(bases, inputs);
        for (output, &(constant, first, count)) in outputs.iter_mut().zip(&part.outputs) {
            let locals = &locals[first as usize..][..count as usize];
            let wires = if locals.len() <= Wires::INLINE {
                let mut wires = [Wire::Witness(0); Wires::INLINE];
                for (to, &local) in wires.iter_mut().zip(locals) {
                    *to = wire(local);
                }
                Wires::Inline {
                    len: locals.len() as u8,
                    wires,
                }
            } else {
                Wires::Heap(locals.iter().map(|&local| wire(local)).collect())
            };
            *output = BinaryWire {
                value: AffineBuilder { constant, wires },
                owner: (!locals.is_empty()).then_some(owner),
            };
        }
    }

    /// Whether a part was repeated in the current block whose steps the
    /// tables do not hold yet.
    pub(super) fn has_unwritten_parts(&self) -> bool {
        (self.replays.instances.iter()).any(|instance| instance.unwritten)
    }

    /// Write to the tables what every part added that left them unwritten,
    /// so that they hold the block as they do without such a part. What
    /// reads the tables of the current block, other than
    /// [`projection::Compiler::push`](super::projection::Compiler::push)
    /// with the parts, calls this first.
    ///
    /// # Errors
    ///
    /// Returns an error if a form does not fit the wire tables.
    pub(super) fn fill_parts(&mut self) -> Result<(), &'static str> {
        if !self.has_unwritten_parts() {
            return Ok(());
        }
        self.make_room();
        let mut replays = core::mem::take(&mut self.replays);
        let result = self.fill_parts_of(&mut replays);
        self.replays = replays;
        result
    }

    /// Give the tables room for what the unwritten parts made, so that
    /// every entry lies at its index.
    fn make_room(&mut self) {
        let holes = core::mem::take(&mut self.replays.holes);
        if holes == [0; 4] {
            return;
        }
        let empty = Affine {
            span: Span::empty(false),
            bases: [0; 2],
        };
        let room = Gate {
            output: 0,
            linear: empty.clone(),
        };
        let circuit = &mut self.circuit;
        let mut gates = Vec::with_capacity(circuit.gates.len() + holes[0]);
        let mut derived = Vec::with_capacity(circuit.derived.len() + holes[1]);
        let mut products = Vec::with_capacity(circuit.products.len() + holes[2]);
        let mut factors = Vec::with_capacity(circuit.product_factors.len() + holes[2]);
        let mut hidden = Vec::with_capacity(circuit.hidden.len() + holes[3]);
        let mut from_gates = core::mem::take(&mut circuit.gates).into_iter();
        let mut from_derived = core::mem::take(&mut circuit.derived).into_iter();
        let mut from_products = core::mem::take(&mut circuit.products).into_iter();
        let mut from_factors = core::mem::take(&mut circuit.product_factors).into_iter();
        let mut from_hidden = core::mem::take(&mut circuit.hidden).into_iter();
        for instance in &self.replays.instances {
            if !instance.unwritten {
                continue;
            }
            let template = self.parts.template(instance);
            let before = instance.gate as usize - gates.len();
            gates.extend(from_gates.by_ref().take(before));
            gates.resize(gates.len() + template.gates.len(), room.clone());
            let before = instance.derived as usize - derived.len();
            derived.extend(from_derived.by_ref().take(before));
            derived.resize(derived.len() + template.derived.len(), empty.clone());
            // A gate of the part has an index, as its slot has.
            let before = instance.product as usize - products.len();
            products.extend(from_products.by_ref().take(before));
            products.extend(template.products.iter().map(|gate| instance.gate + gate));
            factors.extend(from_factors.by_ref().take(before));
            let pair = [empty.clone(), empty.clone()];
            factors.resize(factors.len() + template.products.len(), pair);
            // A temporary product of the part has the index of its wire.
            let before = instance.hidden as usize - hidden.len();
            hidden.extend(from_hidden.by_ref().take(before));
            hidden.extend(
                template
                    .temporaries
                    .iter()
                    .map(|&[wire, ..]| TemporaryProduct {
                        derived_index: instance.derived + wire,
                        factors: [empty.clone(), empty.clone()],
                    }),
            );
        }
        gates.extend(from_gates);
        derived.extend(from_derived);
        products.extend(from_products);
        factors.extend(from_factors);
        hidden.extend(from_hidden);
        circuit.gates = gates;
        circuit.derived = derived;
        circuit.products = products;
        circuit.product_factors = factors;
        circuit.hidden = hidden;
    }

    fn fill_parts_of(&mut self, replays: &mut Replays) -> Result<(), &'static str> {
        // The steps of the derived wires as `push_gate` notes them: for a
        // gate after a new derived wire, the gate and the last such wire.
        // A gate of a part noted none, and a gate after a part noted one
        // that a gate of the part may have noted already.
        let noted = core::mem::take(&mut self.circuit.derivation_steps);
        let mut noted = noted.into_iter().peekable();
        let mut steps = Vec::<(u32, u32)>::new();
        fn note(steps: &mut Vec<(u32, u32)>, gate: u32, last: u32) {
            if steps.last().is_none_or(|&(_, previous)| previous != last) {
                steps.push((gate, last));
            }
        }
        for instance in &mut replays.instances {
            if !instance.unwritten {
                continue;
            }
            while let Some((gate, last)) = noted.next_if(|&(gate, _)| gate < instance.gate) {
                note(&mut steps, gate, last);
            }
            let (first, count) = instance.wires;
            let inputs = &replays.wires[first as usize..][..count as usize];
            let index = instance.part as usize;
            let mut repeated = core::mem::take(&mut self.parts.built[index]);
            let result = self.fill_part(&mut repeated, instance, inputs, &mut steps);
            self.parts.built[index] = repeated;
            result?;
            instance.unwritten = false;
        }
        for (gate, last) in noted {
            note(&mut steps, gate, last);
        }
        self.circuit.derivation_steps = steps;
        Ok(())
    }

    /// Write what the part of `instance` added to the room that the tables
    /// have for it, and note the steps of its derived wires in `steps`.
    fn fill_part(
        &mut self,
        repeated: &mut Repeated,
        instance: &Instance,
        inputs: &[Wire],
        steps: &mut Vec<(u32, u32)>,
    ) -> Result<(), &'static str> {
        let Repeated { part, alike, .. } = repeated;
        let bases = instance.bases;
        let locals = part.wires.as_slice();
        let [mut gate, mut derived, mut product, mut hidden] = [
            instance.gate,
            instance.derived,
            instance.product,
            instance.hidden,
        ]
        .map(|at| at as usize);
        let mut output = bases[0];
        for step in &part.steps {
            match step {
                Step::Derive(form) => {
                    let affine = self.repeated_form(form, locals, alike, bases, inputs)?;
                    self.circuit.derived[derived] = affine;
                    derived += 1;
                }
                Step::Transient(linear, [left, right]) => {
                    let value = self.repeated_form(linear, locals, alike, bases, inputs)?;
                    let factors = [
                        self.repeated_form(left, locals, alike, bases, inputs)?,
                        self.repeated_form(right, locals, alike, bases, inputs)?,
                    ];
                    self.circuit.hidden[hidden] = TemporaryProduct {
                        derived_index: derived as u32,
                        factors,
                    };
                    hidden += 1;
                    self.circuit.derived[derived] = value;
                    derived += 1;
                }
                Step::Gate(linear, factors) => {
                    let linear = self.repeated_form(linear, locals, alike, bases, inputs)?;
                    if let Some([left, right]) = factors {
                        let factors = [
                            self.repeated_form(left, locals, alike, bases, inputs)?,
                            self.repeated_form(right, locals, alike, bases, inputs)?,
                        ];
                        self.circuit.product_factors[product] = factors;
                        product += 1;
                    }
                    if let Some(last) = derived.checked_sub(1) {
                        let (gate, last) = (gate as u32, last as u32);
                        if steps.last().is_none_or(|&(_, previous)| previous != last) {
                            steps.push((gate, last));
                        }
                    }
                    self.circuit.gates[gate] = Gate { output, linear };
                    gate += 1;
                    output = output.wrapping_add(1);
                }
            }
        }
        Ok(())
    }

    /// Note a step in the log of the part that is being built, if one is.
    #[inline]
    pub(super) fn log_step(&mut self, tag: u8) {
        if let Some(log) = &mut self.part_log {
            log.push(tag);
        }
    }

    /// The stored form of `form` in a part whose own wires start at `bases`
    /// and whose inputs are `inputs`. `locals` and `alike` are those of the
    /// part.
    ///
    /// Nearly every form is found without a call, and its three words go
    /// from here to the table that keeps them.
    #[inline(always)]
    fn repeated_form(
        &mut self,
        form: &Form,
        locals: &[Local],
        alike: &mut [Alike],
        bases: [u32; 2],
        inputs: &[Wire],
    ) -> Result<Affine, &'static str> {
        match *form {
            Form::Constant(constant) => Ok(Affine {
                span: Span::empty(constant),
                bases: [0; 2],
            }),
            Form::Moved { span, bases: at } => {
                // A base of the part is below the count of its wires, which
                // all have an index.
                let moved = |kind: usize| match at[kind] {
                    u32::MAX => u32::MAX,
                    base => base + bases[kind],
                };
                Ok(Affine {
                    span,
                    bases: [moved(0), moved(1)],
                })
            }
            Form::Single { span, first } => {
                let index = |local: Option<Local>| match local {
                    Some(local) => match local.wire(bases, inputs) {
                        Wire::Witness(index) | Wire::Derived(index) => index,
                    },
                    None => u32::MAX,
                };
                Ok(Affine {
                    span,
                    bases: [index(first[0]), index(first[1])],
                })
            }
            Form::Mixed {
                constant,
                like,
                wires: (first, count),
            } => {
                let locals = &locals[first as usize..][..count as usize];
                let Some(recent) = alike.get_mut(usize::from(like)) else {
                    return self.store_mixed(constant, locals, bases, inputs);
                };
                // As `store_packed_wires` packs a form, to find the one
                // that it stored last for a form like this one.
                let mut wires = [Wire::Witness(0); Alike::WIRES];
                let mut firsts = [u32::MAX; 2];
                for (to, &local) in wires.iter_mut().zip(locals) {
                    *to = local.wire(bases, inputs);
                    match *to {
                        Wire::Witness(index) => firsts[0] = firsts[0].min(index),
                        Wire::Derived(index) => firsts[1] = firsts[1].min(index),
                    }
                }
                let wires = &wires[..locals.len().min(Alike::WIRES)];
                let mut offsets = [PackedWireOffset(0); Alike::WIRES];
                let mut packs = true;
                for (to, &wire) in offsets.iter_mut().zip(wires) {
                    let (tag, offset) = match wire {
                        Wire::Witness(index) => (0, index - firsts[0]),
                        Wire::Derived(index) => (PackedWireOffset::DERIVED, index - firsts[1]),
                    };
                    packs &= offset < PackedWireOffset::DERIVED
                        && tag | offset != PackedWireOffset::WIDE.0;
                    *to = PackedWireOffset(tag | offset);
                }
                if packs && offsets == recent.offsets && usize::from(recent.wires) == wires.len() {
                    return Ok(Affine {
                        span: recent.span.with_constant(constant),
                        bases: firsts,
                    });
                }
                self.store_unlike(constant, wires, offsets, recent)
            }
        }
    }

    /// Store a mixed form of a part that is not the one stored last for
    /// the forms like it, and note it as that one.
    #[inline(never)]
    fn store_unlike(
        &mut self,
        constant: bool,
        wires: &[Wire],
        offsets: [PackedWireOffset; Alike::WIRES],
        recent: &mut Alike,
    ) -> Result<Affine, &'static str> {
        if let Some(stored) = self.store_packed_wires(constant, wires)? {
            *recent = Alike {
                offsets,
                wires: wires.len() as u8,
                span: stored.span.with_constant(false),
            };
            return Ok(stored);
        }
        self.store_affine(AffineBuilder {
            constant,
            wires: wires.iter().copied().collect(),
        })
    }

    /// Store a mixed form of a part that is like no other.
    #[inline(never)]
    fn store_mixed(
        &mut self,
        constant: bool,
        locals: &[Local],
        bases: [u32; 2],
        inputs: &[Wire],
    ) -> Result<Affine, &'static str> {
        // Most forms have a few wires.
        const SHORT: usize = 8;
        if locals.len() <= SHORT {
            let mut short = [Wire::Witness(0); SHORT];
            for (to, &local) in short.iter_mut().zip(locals) {
                *to = local.wire(bases, inputs);
            }
            if let Some(stored) = self.store_packed_wires(constant, &short[..locals.len()])? {
                return Ok(stored);
            }
        }
        self.store_affine(AffineBuilder {
            constant,
            wires: (locals.iter())
                .map(|&local| local.wire(bases, inputs))
                .collect(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::BinaryCircuit;

    /// A part with gates, products, derived wires and outputs that are
    /// sums: a ripple of `inputs[0]` and `inputs[1]`, turned by
    /// `parameters[0]`.
    fn ripple(
        g: &mut BinaryCircuitBuilder,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let (&[turn], &[a, b]) = (parameters, inputs) else {
            return Err("a ripple has one parameter and two inputs");
        };
        let mut carry = BinaryWire::default();
        for i in 0..a.len() {
            let other = &b[(i + turn) % b.len()];
            let sum = a[i].clone().xor(other)?.xor(&carry)?;
            let factors = [a[i].clone().xor(&carry)?, other.clone().xor(&carry)?];
            carry = g.assign(carry.clone(), Some(factors))?;
            outputs[i] = if i % 3 == 0 { sum } else { g.derive(sum)? };
        }
        Ok(())
    }

    /// A part with temporary products.
    #[cfg(any(test, feature = "unstable-temporary-products"))]
    fn temporary(
        g: &mut BinaryCircuitBuilder,
        _: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let &[a, b] = inputs else {
            return Err("two inputs");
        };
        let mut carry = BinaryWire::default();
        for i in 0..a.len() {
            let parity = g.xor(&a[i], &b[i])?;
            let sum = g.xor(&parity, &carry)?;
            let factors = [parity, g.xor(&a[i], &carry)?];
            carry = if i % 2 == 0 {
                g.transient(a[i].clone(), factors)?
            } else {
                g.assign(a[i].clone(), Some(factors))?
            };
            outputs[i] = g.derive(sum)?;
        }
        Ok(())
    }

    const WIDTH: usize = 12;
    const ROUNDS: usize = 600;

    /// A circuit of many ripples and temporary sums on words of several
    /// kinds: inputs, constants, words with a repeated wire, sums, and the
    /// outputs of earlier parts, with a boundary now and then.
    fn chain(mode: Mode) -> (BinaryCircuit, usize) {
        chain_of(mode, true)
    }

    /// [`chain`], with temporary sums or without. A circuit without a
    /// temporary product keeps its blocks.
    fn chain_of(mode: Mode, temporaries: bool) -> (BinaryCircuit, usize) {
        let mut g = BinaryCircuitBuilder::new().with_constant_folding();
        g.parts.mode = mode;
        let word = |g: &mut BinaryCircuitBuilder| -> Vec<BinaryWire> {
            (0..WIDTH).map(|_| g.input().unwrap()).collect()
        };
        let mut words = vec![word(&mut g), word(&mut g), word(&mut g)];
        words.push(
            (0..WIDTH)
                .map(|i| BinaryWire::constant(i % 5 == 0))
                .collect(),
        );
        words.push(vec![words[0][3].clone(); WIDTH]);
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = |bound: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % bound as u64) as usize
        };
        for round in 0..ROUNDS {
            let (a, b) = (next(words.len()), next(words.len()));
            let mut out = vec![BinaryWire::default(); WIDTH];
            let inputs = [&words[a][..], &words[b][..]];
            let (parameters, body): (&[usize], BlockBody) = match next(4) {
                0 if temporaries => (&[], temporary),
                1 => (&[1], ripple),
                _ => (&[0], ripple),
            };
            g.repeated_part(parameters, &inputs, &mut out, body)
                .unwrap();
            // A temporary product needs a gate after it.
            let last = g.assign(out[WIDTH - 1].clone(), None).unwrap();
            out[WIDTH - 1] = last;
            // Name each bit, as a hash does between its steps, so that the
            // words of the chain are of few kinds.
            for bit in &mut out {
                *bit = if round % 5 == 0 {
                    g.assign(core::mem::take(bit), None).unwrap()
                } else {
                    g.derive(core::mem::take(bit)).unwrap()
                };
            }
            if round % 7 == 3 {
                // A word of sums of two words.
                let sums = (0..WIDTH)
                    .map(|i| out[i].clone().xor(&words[a][i]).unwrap())
                    .collect();
                words.push(sums);
            }
            if round % 11 == 5 {
                g.projection_boundary();
            }
            if words.len() > 12 {
                let at = next(words.len() - 5) + 5;
                words[at] = out;
            } else {
                words.push(out);
            }
        }
        let known = g.parts.known.len();
        (g.build().unwrap(), known)
    }

    fn digest(circuit: &BinaryCircuit) -> blake2s_simd::Hash {
        let mut state = blake2s_simd::State::new();
        circuit.absorb(&mut state);
        state.finalize()
    }

    #[test]
    fn repeated_parts_give_the_circuit_that_building_them_gives() {
        let (built, _) = chain(Mode::Off);
        // This checks each part against the one it would repeat.
        chain(Mode::Check);
        let (repeated, known) = chain(Mode::Repeat);
        // Most of the parts repeat an earlier one.
        assert!(known < ROUNDS / 2, "{known} distinct parts");
        assert_eq!(digest(&repeated), digest(&built));
        assert_eq!(repeated.bit_count(), built.bit_count());
        let inputs: Vec<bool> = (0..built.input_count()).map(|i| i % 3 == 1).collect();
        assert_eq!(
            repeated.evaluate(&inputs).unwrap(),
            built.evaluate(&inputs).unwrap()
        );
    }

    /// A circuit built with the tables of its repeated parts written or
    /// not, and compiled from the steps of the parts or from the tables.
    fn chain_by(temporaries: bool, written: bool, without: bool) -> BinaryCircuit {
        use crate::circuit::binary_circuit::projection::WITHOUT_PARTS;
        WRITTEN_PARTS.set(written);
        WITHOUT_PARTS.set(without);
        let (circuit, _) = chain_of(Mode::Repeat, temporaries);
        WRITTEN_PARTS.set(false);
        WITHOUT_PARTS.set(false);
        circuit
    }

    /// The blocks of a circuit, with their shapes, imports and pages. None
    /// for a circuit that was given its tables back.
    fn blocks(circuit: &BinaryCircuit) -> Option<std::string::String> {
        let plan = circuit.projection.as_ref()?;
        Some(plan.blocks_as_text())
    }

    /// A part that is repeated leaves its steps to its template, and the
    /// block is compiled from those. The tables are written where they are
    /// read. Every way gives the blocks that building each part gives.
    #[test]
    fn a_block_is_the_same_from_the_steps_of_its_parts_and_from_its_tables() {
        for temporaries in [false, true] {
            let (built, _) = chain_of(Mode::Off, temporaries);
            assert_eq!(blocks(&built).is_some(), !temporaries);
            let inputs: Vec<bool> = (0..built.input_count()).map(|i| i % 3 == 1).collect();
            let bits = built.evaluate(&inputs).unwrap();
            for (written, without) in [(false, false), (true, false), (false, true), (true, true)] {
                let repeated = chain_by(temporaries, written, without);
                assert_eq!(digest(&repeated), digest(&built), "{written} {without}");
                assert!(blocks(&repeated) == blocks(&built), "{written} {without}");
                assert_eq!(repeated.evaluate(&inputs).unwrap(), bits);
            }
        }
    }

    /// Ripples on the outputs of the ripples before them, after a block
    /// has ended. `end` is called before the circuit is built.
    fn ripples(end: impl FnOnce(&mut BinaryCircuitBuilder)) -> BinaryCircuitBuilder {
        let mut g = BinaryCircuitBuilder::new().with_constant_folding();
        g.parts.mode = Mode::Repeat;
        let a: Vec<_> = (0..WIDTH).map(|_| g.input().unwrap()).collect();
        let mut b: Vec<_> = (0..WIDTH).map(|_| g.input().unwrap()).collect();
        g.projection_boundary();
        for round in 0..24 {
            let mut out = vec![BinaryWire::default(); WIDTH];
            g.repeated_part(&[round % 2], &[&a, &b], &mut out, ripple)
                .unwrap();
            b = out.into_iter().map(|bit| g.derive(bit).unwrap()).collect();
            if round % 4 == 1 {
                // A gate between two parts, after derived wires.
                b[0] = g.assign(b[0].clone(), None).unwrap();
            }
        }
        end(&mut g);
        g
    }

    /// The tables hold what a part added once they are filled: the forms,
    /// and the steps of the derived wires as each gate notes them.
    #[test]
    fn filled_tables_are_the_tables_that_repeating_a_part_writes() {
        let tables = |g: &BinaryCircuitBuilder| {
            let c = &g.circuit;
            let form = |f: &Affine| (f.constant(), c.wires(f).collect::<Vec<_>>());
            (
                c.gates
                    .iter()
                    .map(|gate| (gate.output, form(&gate.linear)))
                    .collect::<Vec<_>>(),
                c.derived.iter().map(form).collect::<Vec<_>>(),
                c.products.clone(),
                c.product_factors
                    .iter()
                    .map(|[left, right]| [form(left), form(right)])
                    .collect::<Vec<_>>(),
                c.derivation_steps.clone(),
                c.bits,
            )
        };
        WRITTEN_PARTS.set(true);
        let written = ripples(|g| assert!(!g.has_unwritten_parts()));
        WRITTEN_PARTS.set(false);
        let filled = ripples(|g| {
            assert!(g.has_unwritten_parts());
            g.fill_parts().unwrap();
            assert!(!g.has_unwritten_parts());
        });
        assert_eq!(tables(&filled), tables(&written));
        assert!(!written.circuit.derivation_steps.is_empty());
        // Until they are filled they hold nothing for such a part, and the
        // gates and the wires are counted as they are with it.
        let unfilled = ripples(|g| {
            assert!(g.circuit.gates.len() < written.circuit.gates.len());
            assert!(g.circuit.derived.len() < written.circuit.derived.len());
            assert!(g.circuit.products.len() < written.circuit.products.len());
            assert_eq!(g.gates_len(), written.circuit.gates.len());
            assert_eq!(g.derived_len(), written.circuit.derived.len());
        });
        assert_eq!(
            digest(&unfilled.build().unwrap()),
            digest(&written.build().unwrap())
        );
    }

    /// A builder that is appended has its tables read.
    #[test]
    fn an_appended_builder_brings_the_parts_that_it_repeated() {
        let appended = |written: bool| {
            WRITTEN_PARTS.set(written);
            let mut whole = BinaryCircuitBuilder::new().with_constant_folding();
            let first = whole.input().unwrap();
            whole.assign(first, None).unwrap();
            whole.projection_boundary();
            let other = ripples(|g| assert_eq!(g.has_unwritten_parts(), !written));
            WRITTEN_PARTS.set(false);
            whole.append(other).unwrap();
            let circuit = whole.build().unwrap();
            (
                digest(&circuit),
                blocks(&circuit).expect("a circuit of blocks"),
            )
        };
        assert_eq!(appended(false), appended(true));
    }

    /// Wires get the indices of their first use, in a table that grows and
    /// that a new call starts over.
    #[test]
    fn seen_wires_keep_the_index_of_their_first_use() {
        let mut seen = Seen::default();
        for call in 0..3u32 {
            seen.restart();
            let count = 3 * Seen::START as u32 + call;
            let wire = |i: u32| match i % 3 {
                0 => Wire::Derived(i.wrapping_mul(0x9e37_79b9) ^ call),
                _ => Wire::Witness(i.wrapping_mul(0x9e37_79b9) ^ call),
            };
            for i in 0..count {
                assert_eq!(seen.index(wire(i)), (i, true));
                assert_eq!(seen.index(wire(i / 2)), (i / 2, false));
            }
            for i in 0..count {
                assert_eq!(seen.get(wire(i)), Some(i));
            }
            assert_eq!(seen.get(Wire::Witness(1 << 31)), None);
        }
    }

    /// The count of parts that were repeated is what makes the test above
    /// say anything.
    #[test]
    fn most_parts_of_a_chain_are_repeated() {
        let mut g = BinaryCircuitBuilder::new().with_constant_folding();
        g.parts.mode = Mode::Repeat;
        let a: Vec<_> = (0..WIDTH).map(|_| g.input().unwrap()).collect();
        let mut b: Vec<_> = (0..WIDTH).map(|_| g.input().unwrap()).collect();
        for _ in 0..10 {
            let mut out = vec![BinaryWire::default(); WIDTH];
            g.repeated_part(&[0], &[&a, &b], &mut out, ripple).unwrap();
            b = out.into_iter().map(|bit| g.derive(bit).unwrap()).collect();
        }
        // The first reads inputs alone, and the second the outputs of the
        // first. Every later one reads what the second read.
        assert_eq!(g.parts.known.len(), 2);
        assert!(g.parts.known.values().all(Option::is_some));
    }

    fn with_input(
        g: &mut BinaryCircuitBuilder,
        _: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let fresh = g.input()?;
        outputs[0] = g.and(&inputs[0][0], &fresh)?;
        Ok(())
    }

    #[test]
    fn a_part_that_adds_an_input_is_built_every_time() {
        let circuit = |mode| {
            let mut g = BinaryCircuitBuilder::new();
            g.parts.mode = mode;
            let mut wire = vec![g.input().unwrap()];
            for _ in 0..4 {
                let mut out = vec![BinaryWire::default()];
                g.repeated_part(&[], &[&wire], &mut out, with_input)
                    .unwrap();
                wire = out;
            }
            assert!(g.parts.known.values().all(Option::is_none));
            g.build().unwrap()
        };
        assert_eq!(digest(&circuit(Mode::Repeat)), digest(&circuit(Mode::Off)));
    }

    /// A sum of two words of 32 bits, by a word addition if there is one.
    fn word_sum(
        g: &mut BinaryCircuitBuilder,
        _: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let &[a, b] = inputs else {
            return Err("two inputs");
        };
        let (a, b): (&[BinaryWire; 32], &[BinaryWire; 32]) =
            (a.try_into().unwrap(), b.try_into().unwrap());
        if g.use_word_addition(2) {
            outputs.clone_from_slice(&g.add_words(&[a, b])?);
            return Ok(());
        }
        let mut carry = BinaryWire::default();
        for i in 0..32 {
            let sum = a[i].clone().xor(&b[i])?.xor(&carry)?;
            let factors = [a[i].clone().xor(&carry)?, b[i].clone().xor(&carry)?];
            carry = g.assign(carry.clone(), Some(factors))?;
            outputs[i] = g.derive(sum)?;
        }
        Ok(())
    }

    /// A part that takes a word addition is built every time, and one
    /// that is refused it is repeated, apart from the parts that got one.
    #[test]
    fn a_part_that_takes_a_word_addition_is_built_every_time() {
        let circuit = |mode| {
            let mut g = BinaryCircuitBuilder::new().with_word_additions(3, 0);
            g.parts.mode = mode;
            let a: Vec<_> = (0..32).map(|_| g.input().unwrap()).collect();
            let mut b: Vec<_> = (0..32).map(|_| g.input().unwrap()).collect();
            for _ in 0..9 {
                let mut out = vec![BinaryWire::default(); 32];
                g.repeated_part(&[], &[&a, &b], &mut out, word_sum).unwrap();
                b = out;
            }
            let known: Vec<bool> = g.parts.known.values().map(Option::is_some).collect();
            (g.build().unwrap(), known)
        };
        let (built, _) = circuit(Mode::Off);
        let (repeated, mut known) = circuit(Mode::Repeat);
        assert_eq!(digest(&repeated), digest(&built));
        assert_eq!(repeated.bit_count(), built.bit_count());
        // With additions left, the part on slots, which the sums of word
        // additions are too. With none left, the part on slots, and the
        // one on the derived wires that it returns.
        known.sort();
        assert_eq!(known, [false, true, true]);
    }
}
