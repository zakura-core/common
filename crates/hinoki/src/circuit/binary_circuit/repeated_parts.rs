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
//! A repeated part ends no block and starts none, unlike
//! [`BinaryCircuitBuilder::repeated_block`]. The circuit is the one that
//! running the part's function every time builds.

use alloc::{boxed::Box, sync::Arc, vec::Vec};
use std::collections::HashMap;

use super::{
    Affine, AffineBuilder, BinaryCircuitBuilder, BinaryWire, FormBuild, Gate, TemporaryProduct,
    Wire, projection::Boundary, repeated_blocks::BlockBody, span::Span,
};

/// A wire of a part, relative to where the part starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Local {
    Slot(u32),
    Derived(u32),
    /// The index of a wire among the distinct wires of the inputs.
    Input(u32),
}

/// A form that a part stores.
#[derive(Debug, PartialEq, Eq)]
enum Form {
    /// No wire, and the constant.
    Constant(bool),
    /// Only wires that the part made. They keep their distances from each
    /// other, so the form is the stored one at bases that move with the
    /// part. A base is relative to the start of the part, or `u32::MAX` for
    /// a kind of wire that the form lacks.
    Moved { span: Span, bases: [u32; 2] },
    /// A form with a wire of the inputs: its constant and its wires in
    /// their order.
    Mixed { constant: bool, wires: Box<[Local]> },
}

/// What a part adds to the circuit, in the order in which it adds it.
#[derive(Debug, PartialEq, Eq)]
enum Step {
    /// A derived wire, and whether it depends on a temporary product.
    Derive(Form, bool),
    /// A temporary product: its linear form and its factors.
    Transient(Form, [Form; 2]),
    /// A gate: its linear form and the factors of its product.
    Gate(Form, Option<[Form; 2]>),
}

/// A part that was built, and how to repeat it.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Part {
    steps: Vec<Step>,
    /// The constant and wires of each output.
    outputs: Vec<(bool, Box<[Local]>)>,
    /// Whether a temporary product of the part depends on another.
    nested: bool,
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

/// The parts that a builder has built, by everything that their gates
/// depend on.
#[derive(Debug, Default)]
pub(super) struct Parts {
    /// `None` for a part that cannot be repeated.
    known: HashMap<Vec<usize>, Option<Arc<Part>>, FormBuild>,
    pub(super) mode: Mode,
    // The key and the distinct input wires of a call. Kept between calls
    // for their allocations.
    key: Vec<usize>,
    wires: Vec<Wire>,
    indices: HashMap<Wire, u32, FormBuild>,
}

impl Parts {
    /// Forget every part. The forms of a part are kept in the tables of the
    /// builder that built it.
    pub(super) fn clear(&mut self) {
        self.known.clear();
    }
}

/// The tags of [`Step`] in the log of a part that is being built.
pub(super) const DERIVE: u8 = 0;
pub(super) const TRANSIENT: u8 = 1;
pub(super) const GATE: u8 = 2;
pub(super) const BOUNDARY: u8 = 3;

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
                circuit.gates.len(),
                circuit.derived.len(),
                circuit.hidden.len(),
                circuit.products.len(),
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
        for wire in inputs.iter().copied().flatten() {
            self.validate(wire)?;
        }
        self.part_key(parameters, inputs, outputs.len(), body);
        let known = self.parts.known.get(self.parts.key.as_slice()).cloned();
        match known {
            Some(Some(part)) if mode == Mode::Repeat => self.repeat_part(&part, outputs),
            Some(Some(part)) => {
                let wires = self.parts.wires.clone();
                let built = self.build_part(&wires, parameters, inputs, outputs, body)?;
                assert_eq!(
                    built.as_ref(),
                    Some(&*part),
                    "a part differs from the one it would repeat"
                );
                Ok(())
            }
            Some(None) => body(self, parameters, inputs, outputs),
            None => {
                let key = self.parts.key.clone();
                let wires = self.parts.wires.clone();
                let built = self.build_part(&wires, parameters, inputs, outputs, body)?;
                self.parts.known.insert(key, built.map(Arc::new));
                Ok(())
            }
        }
    }

    /// Everything that the gates of a part depend on, into the key of
    /// `parts`, and the distinct wires of the inputs in the order of their
    /// first use, which the key refers to by their index.
    fn part_key(
        &mut self,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: usize,
        body: BlockBody,
    ) {
        let mut key = core::mem::take(&mut self.parts.key);
        let mut wires = core::mem::take(&mut self.parts.wires);
        let mut indices = core::mem::take(&mut self.parts.indices);
        key.clear();
        wires.clear();
        indices.clear();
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
        for &input in inputs {
            key.push(input.len());
            for BinaryWire { value, .. } in input {
                key.push(value.wires.len() << 1 | usize::from(value.constant));
                for &wire in value.wires.iter() {
                    let index = *indices.entry(wire).or_insert_with(|| {
                        wires.push(wire);
                        wires.len() as u32 - 1
                    });
                    let (derived, nonlinear) = match wire {
                        Wire::Witness(_) => (false, false),
                        Wire::Derived(index) => (true, self.is_marked(index)),
                    };
                    key.push(
                        (index as usize) << 2 | usize::from(derived) << 1 | usize::from(nonlinear),
                    );
                }
            }
        }
        self.parts.key = key;
        self.parts.wires = wires;
        self.parts.indices = indices;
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
    ) -> Result<Option<Part>, &'static str> {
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
    ) -> Option<Part> {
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
        let indices = &self.parts.indices;
        let local = |wire: Wire| match wire {
            Wire::Witness(slot) if slot >= bases[0] => Some(Local::Slot(slot - bases[0])),
            Wire::Derived(index) if index >= bases[1] => Some(Local::Derived(index - bases[1])),
            // The indices are those of the last key, which is this part's
            // unless a part inside it made another. So an index is checked
            // against the wires of this one, which are searched without it.
            wire => (indices.get(&wire).copied())
                .filter(|&index| wires.get(index as usize) == Some(&wire))
                .or_else(|| {
                    let index = wires.iter().position(|&input| input == wire)?;
                    Some(index as u32)
                })
                .map(Local::Input),
        };
        let form = |affine: &Affine| {
            let mut own = true;
            let mut locals = Vec::new();
            for wire in circuit.wires(affine) {
                let wire = local(wire)?;
                own &= !matches!(wire, Local::Input(_));
                locals.push(wire);
            }
            Some(if locals.is_empty() {
                Form::Constant(affine.constant())
            } else if own {
                let relative = |kind: usize| match affine.bases[kind] {
                    u32::MAX => u32::MAX,
                    base => base - bases[kind],
                };
                Form::Moved {
                    span: affine.span,
                    bases: [relative(0), relative(1)],
                }
            } else {
                Form::Mixed {
                    constant: affine.constant(),
                    wires: locals.into(),
                }
            })
        };
        let pair = |[left, right]: &[Affine; 2]| Some([form(left)?, form(right)?]);
        let [mut gate, mut wire, mut temporary, mut product] = [gates, derived, hidden, products];
        let mut steps = Vec::with_capacity(log.len());
        for &tag in log {
            steps.push(match tag {
                DERIVE => {
                    let index = start.derived + (wire - derived);
                    let marked = self.is_marked(u32::try_from(index).ok()?);
                    wire += 1;
                    Step::Derive(form(&circuit.derived[wire - 1])?, marked)
                }
                TRANSIENT => {
                    let TemporaryProduct {
                        derived_index,
                        factors,
                    } = &circuit.hidden[temporary];
                    if *derived_index as usize != wire {
                        return None;
                    }
                    wire += 1;
                    temporary += 1;
                    Step::Transient(form(&circuit.derived[wire - 1])?, pair(factors)?)
                }
                GATE => {
                    let Gate { output, linear } = &circuit.gates[gate];
                    if *output as usize != start.bits + (gate - gates) {
                        return None;
                    }
                    let factors = if circuit.products.get(product) == Some(&(gate as u32)) {
                        product += 1;
                        Some(pair(&circuit.product_factors[product - 1])?)
                    } else {
                        None
                    };
                    gate += 1;
                    Step::Gate(form(linear)?, factors)
                }
                BOUNDARY => return None,
                _ => unreachable!("a part log contains only recorded step tags"),
            });
        }
        if product != end.tables[3] {
            return None;
        }
        let outputs = (outputs.iter())
            .map(|output| {
                let wires = output.value.wires.iter().map(|&wire| local(wire));
                Some((output.value.constant, wires.collect::<Option<_>>()?))
            })
            .collect::<Option<_>>()?;
        Some(Part {
            steps,
            outputs,
            nested,
        })
    }

    /// Add `part` on the input wires of the last key.
    fn repeat_part(&mut self, part: &Part, outputs: &mut [BinaryWire]) -> Result<(), &'static str> {
        let wires = core::mem::take(&mut self.parts.wires);
        let result = self.repeat_part_on(part, &wires, outputs);
        self.parts.wires = wires;
        result
    }

    fn repeat_part_on(
        &mut self,
        part: &Part,
        inputs: &[Wire],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let bases = [
            u32::try_from(self.circuit.bits).map_err(|_| "too many binary slots")?,
            u32::try_from(self.derived_count()).map_err(|_| "too many binary derivations")?,
        ];
        let wire = |local: Local| match local {
            Local::Slot(slot) => Wire::Witness(bases[0] + slot),
            Local::Derived(index) => Wire::Derived(bases[1] + index),
            Local::Input(index) => inputs[index as usize],
        };
        for step in &part.steps {
            match step {
                Step::Derive(form, marked) => {
                    let index = (self.derived_count().try_into())
                        .map_err(|_| "too many binary derivations")?;
                    if *marked {
                        self.mark_nonlinear(index);
                    }
                    let affine = self.repeated_form(form, bases, &wire)?;
                    self.circuit.derived.push(affine);
                    self.log_step(DERIVE);
                }
                Step::Transient(linear, [left, right]) => {
                    let index =
                        (self.derived_count().try_into()).map_err(|_| "too many derivations")?;
                    self.mark_nonlinear(index);
                    self.open_temporary = true;
                    let value = self.repeated_form(linear, bases, &wire)?;
                    let factors = [
                        self.repeated_form(left, bases, &wire)?,
                        self.repeated_form(right, bases, &wire)?,
                    ];
                    self.circuit.hidden.push(TemporaryProduct {
                        derived_index: self.circuit.derived.len() as u32,
                        factors,
                    });
                    self.circuit.derived.push(value);
                    self.log_step(TRANSIENT);
                }
                Step::Gate(linear, product) => {
                    let linear = self.repeated_form(linear, bases, &wire)?;
                    let product = match product {
                        Some([left, right]) => Some([
                            self.repeated_form(left, bases, &wire)?,
                            self.repeated_form(right, bases, &wire)?,
                        ]),
                        None => None,
                    };
                    let output = self.slot()?;
                    self.push_gate(Gate { output, linear }, product);
                    self.log_step(GATE);
                }
            }
        }
        self.nested |= part.nested;
        let owner = self.owner;
        if outputs.len() != part.outputs.len() {
            return Err("a part returns as many wires as the one it repeats");
        }
        for (output, (constant, wires)) in outputs.iter_mut().zip(&part.outputs) {
            *output = BinaryWire {
                value: AffineBuilder {
                    constant: *constant,
                    wires: wires.iter().map(|&local| wire(local)).collect(),
                },
                owner: (!wires.is_empty()).then_some(owner),
            };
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

    /// The stored form of `form` in a part whose own wires start at `bases`.
    fn repeated_form(
        &mut self,
        form: &Form,
        bases: [u32; 2],
        wire: &impl Fn(Local) -> Wire,
    ) -> Result<Affine, &'static str> {
        match form {
            Form::Constant(constant) => Ok(Affine {
                span: Span::new(0..0, *constant, &mut self.circuit.wide_spans)?,
                bases: [0; 2],
            }),
            Form::Moved { span, bases: at } => {
                let moved = |kind: usize| match at[kind] {
                    u32::MAX => Ok(u32::MAX),
                    base => base.checked_add(bases[kind]).ok_or("too many binary slots"),
                };
                Ok(Affine {
                    span: *span,
                    bases: [moved(0)?, moved(1)?],
                })
            }
            Form::Mixed { constant, wires } => {
                // Most forms have a few wires.
                const SHORT: usize = 8;
                if wires.len() <= SHORT {
                    let mut short = [Wire::Witness(0); SHORT];
                    for (to, &local) in short.iter_mut().zip(wires.iter()) {
                        *to = wire(local);
                    }
                    if let Some(stored) =
                        self.store_packed_wires(*constant, &short[..wires.len()])?
                    {
                        return Ok(stored);
                    }
                }
                self.store_affine(AffineBuilder {
                    constant: *constant,
                    wires: wires.iter().map(|&local| wire(local)).collect(),
                })
            }
        }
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
                0 => (&[], temporary),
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

    #[test]
    fn a_part_that_ends_a_block_is_built_every_time() {
        let circuit = |mode| {
            let mut g = BinaryCircuitBuilder::new().with_block_digest();
            g.parts.mode = mode;
            let boundary: BlockBody = |g, _, _, _| {
                g.projection_boundary();
                Ok(())
            };

            g.repeated_part(&[], &[], &mut [], boundary).unwrap();
            let input = g.input().unwrap();
            let output = g.assign(input, None).unwrap();
            g.repeated_part(&[], &[], &mut [], boundary).unwrap();
            g.assign(output, None).unwrap();
            g.build().unwrap()
        };
        let expected = digest(&circuit(Mode::Off));
        assert_eq!(digest(&circuit(Mode::Repeat)), expected);
        assert_eq!(digest(&circuit(Mode::Check)), expected);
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
