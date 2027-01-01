//! Hold a circuit's gates as blocks, with one copy of each repeated block.

use super::super::{
    Affine, AffineBuilder, BinaryCircuit, BinaryCircuitBuilder, Gate, Operands, TemporaryProduct,
    Wire, encode_blocks, encode_form, encode_number,
    evaluation::{self, Bits},
    word_additions::Addition,
};
use super::{Block, Plan, transpose, witness_batches::LANES};
use crate::transcript::{BufferedHasher, ChunkedSection};
#[cfg(feature = "multicore")]
use std::sync::OnceLock;
use std::{collections::HashMap, sync::Arc};

/// The gates and definitions of a block over its local registers, in the
/// order that evaluates them. Blocks that differ only in where their
/// registers live share one.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Shape {
    // A hash of the rest, worked out once. A shape is as long as its block,
    // and a table that grows asks every key for its hash again.
    hash: u64,
    pub(super) slots: usize,
    pub(super) derived: usize,
    pub(super) imports: usize,
    code: Code,
}

/// Nearly every block has few enough registers for the short words.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Code {
    Narrow(Box<[u16]>),
    Wide(Box<[u32]>),
}

impl core::hash::Hash for Shape {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash);
    }
}

impl Default for Shape {
    fn default() -> Self {
        Self::of::<u16>([0; 3], Vec::new())
    }
}

impl Default for Code {
    fn default() -> Self {
        Self::Narrow(Box::default())
    }
}

/// A form is a list of registers to XOR. Register zero is the constant one.
pub(super) enum Step<'a, T> {
    /// The next derived wire, with the factors of its product if it has one.
    Derived {
        form: &'a [T],
        factors: Option<[&'a [T]; 2]>,
    },
    Gate {
        output: u32,
        form: &'a [T],
        factors: Option<[&'a [T]; 2]>,
    },
}

/// Set in the first word of a step, above which it holds the form's length.
const PRODUCT: u32 = 1;
const DERIVED: u32 = 2;
const FLAGS: u32 = 2;

#[derive(Clone)]
pub(super) struct Steps<'a, T>(&'a [T]);

impl<'a, T: Copy + Into<u32>> Steps<'a, T> {
    /// Take the next word.
    #[inline(always)]
    fn word(&mut self) -> T {
        let (&word, rest) = self.0.split_first().expect("a complete step");
        self.0 = rest;
        word
    }

    /// Take the next `len` registers.
    #[inline(always)]
    fn form(&mut self, len: u32) -> &'a [T] {
        let (form, rest) = self.0.split_at(len as usize);
        self.0 = rest;
        form
    }
}

impl<'a, T: Copy + Into<u32>> Iterator for Steps<'a, T> {
    type Item = Step<'a, T>;

    // A block without a program is evaluated a step at a time, and a call
    // for each step is a third of that time. Whether the compiler makes one
    // has depended on code elsewhere in the crate.
    #[inline(always)]
    fn next(&mut self) -> Option<Step<'a, T>> {
        if self.0.is_empty() {
            return None;
        }
        let header: u32 = self.word().into();
        let output = (header & DERIVED == 0).then(|| self.word().into());
        let form = self.form(header >> FLAGS);
        let factors = (header & PRODUCT != 0).then(|| {
            [(); 2].map(|()| {
                let len = self.word().into();
                self.form(len)
            })
        });
        Some(match output {
            Some(output) => Step::Gate {
                output,
                form,
                factors,
            },
            None => Step::Derived { form, factors },
        })
    }
}

/// Run `$body` with the steps of a shape, for either width of its words.
macro_rules! with_steps {
    ($shape:expr, |$steps:ident| $body:expr) => {
        match &$shape.code {
            Code::Narrow(code) => {
                let $steps = Steps(&code[..]);
                $body
            }
            Code::Wide(code) => {
                let $steps = Steps(&code[..]);
                $body
            }
        }
    };
}

/// The first word of a step: the length of its form, whether it is the
/// step of a derived wire and not of a gate, and whether it has factors.
/// `None` if the length does not fit beside the flags.
pub(in crate::circuit::binary_circuit) fn step_header(
    len: u32,
    derived: bool,
    product: bool,
) -> Option<u32> {
    let derived = if derived { DERIVED } else { 0 };
    let product = if product { PRODUCT } else { 0 };
    (len < 1 << (u32::BITS - FLAGS)).then_some(len << FLAGS | derived | product)
}

/// The first word of a step as it is for a step without factors.
pub(in crate::circuit::binary_circuit) fn without_factors(header: u32) -> u32 {
    header & !PRODUCT
}

/// The lengths that leave a step's first word within a short word.
pub(super) const SHORT_LENGTHS: u32 = 1 << (u16::BITS - FLAGS);

/// The length of the form of a gate's step and whether it has factors.
pub(super) fn gate_header_parts(header: u32) -> (u32, bool) {
    (header >> FLAGS, header & PRODUCT != 0)
}

/// A word of a shape's code.
///
/// # Safety
///
/// The type has no padding, and each of its bytes is initialized.
#[allow(unsafe_code)]
unsafe trait Word: Copy + Sync {
    /// Append the word, least significant byte first. Used where memory
    /// does not hold a word that way.
    #[cfg_attr(target_endian = "little", allow(dead_code))]
    fn write(self, out: &mut Vec<u8>);
}

// SAFETY: an integer has no padding and no uninitialized byte.
#[allow(unsafe_code)]
unsafe impl Word for u16 {
    fn write(self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_le_bytes());
    }
}

// SAFETY: as for `u16`.
#[allow(unsafe_code)]
unsafe impl Word for u32 {
    fn write(self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_le_bytes());
    }
}

/// The bytes of `words`, each least significant byte first. Where memory
/// holds a word that way they are the words as they are stored, and nothing
/// is copied.
fn stored_bytes<T: Word>(words: &[T]) -> alloc::borrow::Cow<'_, [u8]> {
    #[cfg(target_endian = "little")]
    {
        // SAFETY: a `Word` has no padding and its every byte is
        // initialized, so the bytes of the words can be read as bytes. A
        // byte has alignment one, and the slice of bytes borrows `words`
        // for as long as it lives.
        #[allow(unsafe_code)]
        let stored = unsafe {
            core::slice::from_raw_parts(words.as_ptr().cast::<u8>(), core::mem::size_of_val(words))
        };
        alloc::borrow::Cow::Borrowed(stored)
    }
    #[cfg(not(target_endian = "little"))]
    {
        let mut bytes = Vec::with_capacity(core::mem::size_of_val(words));
        for &word in words {
            word.write(&mut bytes);
        }
        alloc::borrow::Cow::Owned(bytes)
    }
}

/// A word that a shape's steps are stored in.
#[allow(private_bounds)]
pub(super) trait StepWord: Word + Into<u32> {
    /// The bytes of a word.
    const BYTES: usize = size_of::<Self>();

    /// The low bits of `word`, as many as there are.
    fn low(word: u32) -> Self;

    /// Append the low bits of each of `words`.
    fn extend(code: &mut Vec<Self>, words: &[u32]);

    /// The steps of `shape`, which are stored in this word.
    fn steps(shape: &Shape) -> &[Self];

    /// The steps as a shape stores them.
    fn code(code: Vec<Self>) -> Code;
}

impl StepWord for u16 {
    fn low(word: u32) -> Self {
        word as u16
    }

    fn extend(code: &mut Vec<Self>, words: &[u32]) {
        code.extend(words.iter().map(|&word| word as u16));
    }

    fn steps(shape: &Shape) -> &[Self] {
        match &shape.code {
            Code::Narrow(code) => code,
            Code::Wide(_) => unreachable!("the shape was made of short words"),
        }
    }

    fn code(code: Vec<Self>) -> Code {
        Code::Narrow(code.into())
    }
}

impl StepWord for u32 {
    fn low(word: u32) -> Self {
        word
    }

    fn extend(code: &mut Vec<Self>, words: &[u32]) {
        code.extend_from_slice(words);
    }

    fn steps(shape: &Shape) -> &[Self] {
        match &shape.code {
            Code::Wide(code) => code,
            Code::Narrow(_) => unreachable!("the shape was made of long words"),
        }
    }

    fn code(code: Vec<Self>) -> Code {
        debug_assert!(code.iter().any(|&word| word > u32::from(u16::MAX)));
        Code::Wide(code.into())
    }
}

/// A hash of the stored bytes of a shape's words or of a page's, for the
/// tables of the compiler. It is no part of a key or a digest. A shape is
/// as long as its block, so the bytes go to four sums that do not wait for
/// one another, each mixed as `FormHasher` mixes a word.
fn hash_words(bytes: &[u8]) -> u64 {
    const LANES: usize = 4;
    let mix = |sum: u64, word: u64| {
        let mixed = u128::from(sum.wrapping_add(0x9e37_79b9_7f4a_7c15) ^ word)
            * u128::from(0x2545_f491_4f6c_dd1du64);
        (mixed as u64) ^ ((mixed >> 64) as u64)
    };
    let mut sums = [0u64, 1, 2, 3];
    let (rows, rest) = bytes.as_chunks::<{ 8 * LANES }>();
    for row in rows {
        let (words, _) = row.as_chunks::<8>();
        for (sum, &word) in sums.iter_mut().zip(words) {
            *sum = mix(*sum, u64::from_le_bytes(word));
        }
    }
    let mut last = [0; 8 * LANES];
    last[..rest.len()].copy_from_slice(rest);
    let (words, _) = last.as_chunks::<8>();
    let mut hash = rest.len() as u64;
    for (&sum, &word) in sums.iter().zip(words) {
        hash = mix(hash, mix(sum, u64::from_le_bytes(word)));
    }
    hash
}

/// A hash of a page of instructions, for the tables that keep one copy of
/// each page.
pub(super) fn hash_page(words: &[u32]) -> u64 {
    hash_words(&stored_bytes(words))
}

impl Shape {
    /// The shape as the key digest reads it, in pieces: its register counts,
    /// the bytes of one of its words (two or four), the number of words,
    /// and then the words as they are stored, each least significant byte
    /// first. A shape is stored in the short words whenever every word fits,
    /// so equal shapes have equal words and no others do.
    ///
    /// The words are the steps that the compiler writes:
    /// a header with a length and whether there is a product, an output
    /// register for a gate, and the registers of each form. Register zero
    /// is the constant one, then come the slots, the derived wires and the
    /// imports.
    fn bytes(&self) -> [alloc::borrow::Cow<'_, [u8]>; 2] {
        use alloc::borrow::Cow;
        let (width, len, words) = match &self.code {
            Code::Narrow(code) => (2, code.len(), stored_bytes(code)),
            Code::Wide(code) => (4, code.len(), stored_bytes(code)),
        };
        let mut head = Vec::new();
        for number in [self.slots, self.derived, self.imports, width, len] {
            encode_number(&mut head, number as u64);
        }
        [Cow::Owned(head), words]
    }

    /// A shape from its register counts and its steps, in the words that
    /// such steps are stored in: the long ones only if a word of the steps
    /// does not fit a short one.
    pub(super) fn of<W: StepWord>([slots, derived, imports]: [usize; 3], code: Vec<W>) -> Self {
        use core::hash::BuildHasher;
        let words = hash_words(&stored_bytes(&code));
        let key = (slots, derived, imports, W::BYTES, code.len(), words);
        Self {
            hash: super::super::FormBuild::default().hash_one(key),
            slots,
            derived,
            imports,
            code: W::code(code),
        }
    }

    /// Whether the steps are stored in the short words.
    #[cfg(test)]
    pub(super) fn is_short(&self) -> bool {
        matches!(self.code, Code::Narrow(_))
    }

    /// The offset of each product's gate from the block's first gate.
    fn product_gates(&self) -> Vec<u32> {
        with_steps!(self, |steps| steps
            .filter_map(|step| match step {
                Step::Gate { factors, .. } => Some(factors.is_some()),
                Step::Derived { .. } => None,
            })
            .zip(0..)
            .filter_map(|(product, gate)| product.then_some(gate))
            .collect())
    }
}

/// A shape for the evaluator that works on a word at a time. Its bits are
/// the block's slots, then its imports, then the slots outside the block
/// that its word additions read, then its derived wires.
#[derive(Debug)]
pub(super) struct Words {
    program: evaluation::Program,
    /// The word additions inside the block, over the bits. Blocks share a
    /// shape with additions only if they are the same block.
    additions: Vec<Addition>,
    /// The circuit slots outside the block that the additions read.
    pub(super) outside: Box<[u32]>,
    /// Where each import is among the imports. The bits of a word that a
    /// block imports are adjacent there, as they are where they come from,
    /// so that the program reads them as a word.
    imports: Box<[u32]>,
    /// The derived wires after the last gate, which the program leaves out:
    /// whether each has a constant, and the bits it sums.
    tail: Vec<(bool, Box<[u32]>)>,
}

impl Words {
    /// The same program for another block of the shape with the same word
    /// additions, which reads `outside` where this one reads its own.
    fn with_outside(&self, outside: Box<[u32]>) -> Self {
        Self {
            program: self.program.clone(),
            additions: self.additions.clone(),
            outside,
            imports: self.imports.clone(),
            tail: self.tail.clone(),
        }
    }
}

impl Shape {
    /// The shape's own circuit: its slots, its imports and `outside` are the
    /// witness bits, with import `i` at `imports[i]` among the imports.
    /// `additions` read and write those bits. `None` with a temporary
    /// product, which no program groups.
    fn words(
        &self,
        imports: Box<[u32]>,
        additions: Vec<Addition>,
        outside: Box<[u32]>,
    ) -> Option<Words> {
        let settled = self.slots + self.imports + outside.len();
        let places = (&imports[..], settled);
        let made = with_steps!(self, |steps| self.program(steps, places, &additions));
        // The tables say the same, and the tests ask them.
        if cfg!(any(test, debug_assertions)) && !matches!(made, Err(Stop::Long)) {
            let tables = self.words_by_tables(imports.clone(), additions.clone(), outside.clone());
            let tables = tables.map(|words| (words.program, words.tail));
            assert!(tables == made.as_ref().ok().cloned());
        }
        match made {
            Ok((program, tail)) => Some(Words {
                program,
                additions,
                outside,
                imports,
                tail,
            }),
            Err(Stop::Nothing) => None,
            // The tables of a circuit say which long forms are alike.
            Err(Stop::Long) => self.words_by_tables(imports, additions, outside),
        }
    }

    /// [`Self::words`] by way of the tables of the shape's own circuit, which
    /// a program is made from as it is for any circuit. The steps of a shape
    /// say the same with less work, unless a form is long.
    fn words_by_tables(
        &self,
        imports: Box<[u32]>,
        additions: Vec<Addition>,
        outside: Box<[u32]>,
    ) -> Option<Words> {
        let settled = self.slots + self.imports + outside.len();
        let places = (&imports[..], settled);
        let mut builder = BinaryCircuitBuilder::new();
        builder.circuit.bits = settled;
        builder.circuit.additions = additions;
        // Every gate writes a slot of its own, and the circuit is dropped
        // with the builder, so room for the most there can be costs nothing.
        builder.circuit.gates.reserve_exact(self.slots);
        builder.circuit.derived.reserve_exact(self.derived);
        // A program schedules a derived wire before the next gate, so it
        // holds those before the last gate of the shape. The others are
        // kept as they are.
        let mut tail = Vec::new();
        with_steps!(self, |steps| {
            let mut steps = steps;
            let mut scheduled = 0;
            let mut after_last_gate = steps.clone();
            // The gates of a word come one after another, and each reads
            // what the one before read, a bit further on. So a form is
            // tried against the form in the same place of the gate before:
            // the gate's own, either factor, or a derived wire by its order
            // before the gate.
            const DERIVED: usize = 8;
            let mut derived_before = [const { None }; DERIVED];
            let [mut linear_before, mut left_before, mut right_before] = [const { None }; 3];
            let mut nth = 0;
            while let Some(step) = steps.next() {
                match step {
                    Step::Derived {
                        factors: Some(_), ..
                    } => return None,
                    Step::Derived { form, .. } => {
                        let form = match derived_before.get_mut(nth) {
                            Some(before) => self.store_after(&mut builder, places, before, form),
                            None => self.store(&mut builder, places, form),
                        };
                        nth += 1;
                        builder.circuit.derived.push(form);
                    }
                    Step::Gate {
                        output,
                        form,
                        factors,
                    } => {
                        nth = 0;
                        let linear =
                            self.store_after(&mut builder, places, &mut linear_before, form);
                        let factors = factors.map(|[left, right]| {
                            [
                                self.store_after(&mut builder, places, &mut left_before, left),
                                self.store_after(&mut builder, places, &mut right_before, right),
                            ]
                        });
                        let output = output - 1;
                        builder.push_gate(Gate { output, linear }, factors);
                        scheduled = builder.circuit.derived.len();
                        after_last_gate = steps.clone();
                    }
                }
            }
            builder.circuit.derived.truncate(scheduled);
            for step in after_last_gate {
                if let Step::Derived { form, .. } = step {
                    let (constant, registers) = constant_and_registers(form);
                    let bits = registers.map(|register| self.bit(places, register) as u32);
                    tail.push((constant, bits.collect()));
                }
            }
        });
        let program = evaluation::Program::new(&builder.circuit).ok()?;
        Some(Words {
            program,
            additions: builder.circuit.additions,
            outside,
            imports,
            tail,
        })
    }

    /// Where the bits of [`Words`] hold a register other than the constant,
    /// given the place of each import and where the derived wires start.
    fn bit(&self, (imports, settled): (&[u32], usize), register: usize) -> usize {
        let derived = 1 + self.slots;
        let first = derived + self.derived;
        if register < derived {
            register - 1
        } else if register < first {
            settled + register - derived
        } else {
            self.slots + imports[register - first] as usize
        }
    }

    /// [`Self::store`] for a form that may be `before`, moved: the same
    /// wires, with every witness bit as far from where `before` has it, and
    /// every derived wire likewise. Then it is the stored form of `before`
    /// at other bases, and nothing is looked up. `before` becomes the form.
    fn store_after<'a, T: Copy + Into<u32>>(
        &self,
        builder: &mut BinaryCircuitBuilder,
        places: (&[u32], usize),
        before: &mut Option<(&'a [T], Affine)>,
        form: &'a [T],
    ) -> Affine {
        let moved = (before.as_ref())
            .and_then(|(earlier, stored)| self.moved(places, earlier, stored, form));
        let stored = match moved {
            Some(moved) => {
                debug_assert!({
                    let stored = self.store(builder, places, form);
                    let wires = |form| builder.circuit.wires(form).collect::<Vec<_>>();
                    stored.constant() == moved.constant() && wires(&stored) == wires(&moved)
                });
                moved
            }
            None => self.store(builder, places, form),
        };
        *before = Some((form, stored.clone()));
        stored
    }

    /// The stored form of `form`, if it is `before` moved, whose stored
    /// form is `stored`. See [`Self::store_after`].
    fn moved<T: Copy + Into<u32>>(
        &self,
        places: (&[u32], usize),
        before: &[T],
        stored: &Affine,
        form: &[T],
    ) -> Option<Affine> {
        // A longer form may be stored in another order than it is given.
        const SHORT: usize = 32;
        if form.len() != before.len() || form.len() > SHORT {
            return None;
        }
        let derived = 1 + self.slots..1 + self.slots + self.derived;
        // How far the witness bits moved, and the derived wires.
        let mut by = [None; 2];
        for (&now, &then) in form.iter().zip(before) {
            let [now, then] = [now, then].map(|register| register.into() as usize);
            if now == 0 || then == 0 {
                // The constant.
                if now != then {
                    return None;
                }
                continue;
            }
            let (kind, moved) = match (derived.contains(&now), derived.contains(&then)) {
                (true, true) => (1, now as i64 - then as i64),
                (false, false) => {
                    let [now, then] = [now, then].map(|register| self.bit(places, register));
                    (0, now as i64 - then as i64)
                }
                _ => return None,
            };
            if *by[kind].get_or_insert(moved) != moved {
                return None;
            }
        }
        // The base of a kind that the form does not read stays as it is.
        let base = |kind: usize| {
            let moved: i64 = by[kind].unwrap_or(0);
            u32::try_from(i64::from(stored.bases[kind]) + moved).ok()
        };
        Some(Affine {
            span: stored.span,
            bases: [base(0)?, base(1)?],
        })
    }

    /// Store a form in the tables of the shape's own circuit.
    fn store<T: Copy + Into<u32>>(
        &self,
        builder: &mut BinaryCircuitBuilder,
        places: (&[u32], usize),
        form: &[T],
    ) -> Affine {
        let (constant, registers) = constant_and_registers(form);
        let derived = 1 + self.slots..1 + self.slots + self.derived;
        let mut wires = registers.map(|register| {
            if derived.contains(&register) {
                Wire::Derived((register - derived.start) as u32)
            } else {
                Wire::Witness(self.bit(places, register) as u32)
            }
        });
        // Nearly every form is short. Gather its wires here and store them
        // as they are, without making a form of them first.
        const SHORT: usize = 32;
        let mut short = [Wire::Witness(0); SHORT];
        let mut count = 0;
        for wire in wires.by_ref().take(SHORT) {
            short[count] = wire;
            count += 1;
        }
        let rest: Vec<Wire> = wires.collect();
        if rest.is_empty()
            && let Some(form) = (builder.store_packed_wires(constant, &short[..count]))
                .expect("a builder stored this form before")
        {
            return form;
        }
        let wires = short[..count].iter().copied().chain(rest).collect();
        builder
            .store_affine(AffineBuilder { constant, wires })
            .expect("a builder stored this form before")
    }
}

/// Whether a form starts with the constant, and its other registers.
fn constant_and_registers<T: Copy + Into<u32>>(
    form: &[T],
) -> (bool, impl ExactSizeIterator<Item = usize> + '_) {
    let constant = form.first().is_some_and(|&first| first.into() == 0);
    let registers = form[usize::from(constant)..]
        .iter()
        .map(|&register| register.into() as usize);
    (constant, registers)
}

enum WitnessJob<'a> {
    Block(usize),
    Batch(&'a [usize]),
}

/// Why the steps of a shape make no program.
enum Stop {
    /// The shape has none: it has a temporary product, or a form reads a
    /// value before it is evaluated.
    Nothing,
    /// A form is longer than the forms that are compared register by
    /// register, so the tables of a circuit have to say which are alike.
    Long,
}

/// What evaluating one gate reads, as the steps of a shape hold it.
struct Visit<'a, T> {
    /// The bit the gate writes.
    output: u32,
    /// How many derived forms are scheduled before the gate.
    derived: usize,
    product: bool,
    /// The derived forms, the gate's linear form and the factors of its
    /// product, if it has one.
    forms: Vec<&'a [T]>,
}

impl<'a, T: Copy + Into<u32>> Visit<'a, T> {
    fn new() -> Self {
        Self {
            output: 0,
            derived: 0,
            product: false,
            forms: Vec::new(),
        }
    }

    /// Read the steps up to the next gate and the gate itself. `false`
    /// after the last gate, with the forms of the derived wires that follow
    /// it.
    fn read(&mut self, steps: &mut Steps<'a, T>) -> Result<bool, Stop> {
        // The longest form that `Shape::stride` compares.
        const SHORT: usize = 32;
        self.forms.clear();
        let mut long = false;
        for step in steps {
            match step {
                Step::Derived {
                    factors: Some(_), ..
                } => return Err(Stop::Nothing),
                Step::Derived { form, .. } => {
                    long |= form.len() > SHORT;
                    self.forms.push(form);
                }
                Step::Gate {
                    output,
                    form,
                    factors,
                } => {
                    self.output = output - 1;
                    self.derived = self.forms.len();
                    self.product = factors.is_some();
                    long |= form.len() > SHORT;
                    self.forms.push(form);
                    for factor in factors.into_iter().flatten() {
                        long |= factor.len() > SHORT;
                        self.forms.push(factor);
                    }
                    return if long { Err(Stop::Long) } else { Ok(true) };
                }
            }
        }
        self.derived = self.forms.len();
        if long { Err(Stop::Long) } else { Ok(false) }
    }
}

/// Appends the operations of a shape's program, as `evaluation::Program::new`
/// appends them for the shape's own circuit, from the steps of the shape.
struct Operations<'a> {
    shape: &'a Shape,
    /// The place of each import among the imports, and the number of
    /// witness bits.
    places: (&'a [u32], usize),
    additions: &'a [Addition],
    code: Vec<u32>,
    // The next gate, derived form and addition.
    gate: usize,
    derived: usize,
    addition: usize,
}

impl Operations<'_> {
    /// One past the last bit with a value: every form reads below it.
    fn frontier(&self) -> usize {
        self.places.1 + self.derived
    }

    /// The table of a register other than the constant, zero for a witness
    /// bit and one for a derived value, and its bit.
    #[inline]
    fn place(&self, register: usize) -> (usize, usize) {
        let derived = 1 + self.shape.slots;
        if register < derived {
            (0, register - 1)
        } else if register < derived + self.shape.derived {
            (1, self.places.1 + register - derived)
        } else {
            (0, self.shape.bit(self.places, register))
        }
    }

    /// How far each table's bits moved from `before` to `form`, if the two
    /// are the same form at other bits: the same wires in the same order,
    /// with every witness bit as far from where `before` has it, and every
    /// derived value likewise. The tables of a circuit keep one copy of the
    /// wires of such forms. A table that the forms do not read did not move.
    #[inline]
    fn stride<T: Copy + Into<u32>>(&self, before: &[T], form: &[T]) -> Option<[i64; 2]> {
        if form.len() != before.len() {
            return None;
        }
        let mut by = [None; 2];
        for (&now, &then) in form.iter().zip(before) {
            let [now, then] = [now, then].map(|register| register.into() as usize);
            if now == 0 || then == 0 {
                // The constant.
                if now != then {
                    return None;
                }
                continue;
            }
            let [(kind, now), (kind_then, then)] = [now, then].map(|register| self.place(register));
            if kind != kind_then {
                return None;
            }
            let moved = now as i64 - then as i64;
            if *by[kind].get_or_insert(moved) != moved {
                return None;
            }
        }
        Some(by.map(|moved| moved.unwrap_or(0)))
    }

    /// The strides of every form of `next` from the same form of `before`,
    /// if the two gates read the same forms at other bits.
    fn strides<T: Copy + Into<u32>>(
        &self,
        before: &Visit<'_, T>,
        next: &Visit<'_, T>,
        strides: &mut Vec<[i64; 2]>,
    ) -> bool {
        strides.clear();
        before.derived == next.derived
            && before.product == next.product
            && before.forms.iter().zip(&next.forms).all(|(before, next)| {
                let stride = self.stride(before, next);
                strides.extend(stride);
                stride.is_some()
            })
    }

    /// How far each word of the steps of a gate, `next`, is from the same
    /// word of the steps of the gate before it, which reads the same forms
    /// at other bits. A word that is not a register is the same in both.
    ///
    /// The bit of an import is not its register moved, so `imports` gets
    /// each word that is an import's register and moved, with how far its
    /// bit moved.
    fn moved<T: Copy + Into<u32>>(
        &self,
        before: &[T],
        next: &[T],
        moved: &mut Vec<u32>,
        imports: &mut Vec<(u32, i64)>,
    ) {
        let first = 1 + self.shape.slots + self.shape.derived;
        moved.clear();
        imports.clear();
        for (at, (&before, &next)) in before.iter().zip(next).enumerate() {
            let [before, next]: [u32; 2] = [before.into(), next.into()];
            moved.push(next.wrapping_sub(before));
            if before != next && before as usize >= first {
                let [before, next] = [before, next].map(|import| self.place(import as usize).1);
                imports.push((at as u32, next as i64 - before as i64));
            }
        }
    }

    /// Whether the gate whose steps are `next` reads the forms of the gate
    /// before it, whose steps are `last`, each as far from there as that
    /// gate is from the one before it: `moved` and `imports` are
    /// [`Self::moved`] of those two.
    ///
    /// Then every word that is not a register is the same in both, so the
    /// two have the same forms of the same lengths, and every register has
    /// moved as the same register of the gate before did. A register stays
    /// the constant, a slot, a derived wire or an import, and the bit of an
    /// import that moved is looked up. Nothing is read form by form, and
    /// the loop over the words has no branch, so that they are compared
    /// several at a time.
    #[inline]
    fn even<T: Copy + Into<u32>>(
        &self,
        last: &[T],
        next: &[T],
        moved: &[u32],
        imports: &[(u32, i64)],
    ) -> bool {
        let derived = (1 + self.shape.slots) as u32;
        let first = derived + self.shape.derived as u32;
        let mut even = last.len() == next.len() && last.len() == moved.len();
        for ((&last, &next), &moved) in last.iter().zip(next).zip(moved) {
            let [last, next]: [u32; 2] = [last.into(), next.into()];
            even &= (next.wrapping_sub(last) == moved)
                & ((next >= derived) == (last >= derived))
                & ((next >= first) == (last >= first))
                & ((next == 0) == (last == 0));
        }
        even && imports.iter().all(|&(at, moved)| {
            // Both are registers of imports, as the same word of the gate
            // before is.
            let place = |register: T| {
                let import = (register.into() - first) as usize;
                self.places.0.get(import).map(|&place| i64::from(place))
            };
            let [last, next] = [last, next].map(|words| place(words[at as usize]));
            last.zip(next)
                .is_some_and(|(last, next)| next - last == moved)
        })
    }

    /// Append the additions scheduled before the next gate, or all that
    /// remain if `rest`.
    fn additions(&mut self, rest: bool) {
        while let Some(add) = self.additions.get(self.addition)
            && (rest || add.before_gate == self.gate)
        {
            self.code
                .extend([evaluation::ADDITION, self.addition as u32]);
            self.addition += 1;
        }
    }

    /// Append a form that is evaluated alone, with room for lags if `lagged`.
    fn form<T: Copy + Into<u32>>(&mut self, form: &[T], lagged: bool) -> Result<(), Stop> {
        let head = self.code.len();
        self.code.push(0);
        if lagged {
            self.code.extend([0; 2]);
        }
        let (constant, registers) = constant_and_registers(form);
        let mut wires = 0;
        for register in registers {
            let (_, at) = self.place(register);
            if at >= self.frontier() {
                return Err(Stop::Nothing);
            }
            self.code.extend([at as u32, 0]);
            wires += 1;
        }
        self.code[head] = wires | if constant { evaluation::FLAG } else { 0 };
        Ok(())
    }

    /// Append the first form of a group of `count`, each member moved `by`
    /// from the one before, if every member reads settled wires or, in a
    /// run of gates, earlier outputs of the run. Those are at `outputs`: the
    /// first, and how far each is from the one before. Returns the form's
    /// lags, or `None` with the operations in an unspecified state.
    fn moving_form<T: Copy + Into<u32>>(
        &mut self,
        form: &[T],
        by: [i64; 2],
        count: usize,
        outputs: Option<(usize, i64)>,
    ) -> Option<u64> {
        let bits = self.places.1;
        let last = count as i64 - 1;
        let reach = |at: usize, by: i64| {
            let end = at as i64 + by * last;
            (end.min(at as i64), end.max(at as i64))
        };
        let written = outputs.map(|(first, by)| reach(first, by));
        let head = self.code.len();
        self.code.push(0);
        if outputs.is_some() {
            self.code.extend([0; 2]);
        }
        let (constant, registers) = constant_and_registers(form);
        let mut wires = 0;
        let mut lags = 0u64;
        for register in registers {
            let (kind, at) = self.place(register);
            let by = by[kind];
            let (low, high) = reach(at, by);
            // No member of the group changes what a settled wire reads: a
            // derived value from before the group, or a witness bit that
            // is not an output of the group.
            let settled = low >= 0
                && if kind == 0 {
                    high < bits as i64
                        && written.is_none_or(|written| high < written.0 || low > written.1)
                } else {
                    high < self.frontier() as i64
                };
            if settled && let Ok(by) = i32::try_from(by) {
                self.code.extend([at as u32, by as u32]);
                wires += 1;
                continue;
            }
            // Otherwise it has to read the output of the gate a fixed
            // number of gates before, at most a word back.
            let (first, apart) = outputs.filter(|&(_, apart)| kind == 0 && by == apart)?;
            let behind = first as i64 - at as i64;
            let lag = if apart == 0 { 0 } else { behind / apart };
            if !(1..=evaluation::WORD as i64).contains(&lag)
                || at >= bits
                || lag * apart != behind
                || lags >> (lag - 1) & 1 != 0
            {
                return None;
            }
            lags |= 1 << (lag - 1);
        }
        self.code[head] = wires | if constant { evaluation::FLAG } else { 0 };
        if outputs.is_some() {
            self.code[head + 1] = lags as u32;
            self.code[head + 2] = (lags >> u32::BITS) as u32;
        }
        Some(lags)
    }

    /// Append the derived forms scheduled before a gate.
    fn derive<T: Copy + Into<u32>>(&mut self, forms: &[&[T]]) -> Result<(), Stop> {
        let mut at = 0;
        while at < forms.len() {
            let first = forms[at];
            // Consecutive forms over the same wires, each moved by a
            // constant stride from the one before, as the bits of a word
            // are.
            let mut len = 1;
            let mut by = [0; 2];
            if let Some(next) = forms.get(at + 1)
                && let Some(stride) = self.stride(first, next)
            {
                by = stride;
                len = 2;
                while at + len < forms.len()
                    && self.stride(forms[at + len - 1], forms[at + len]) == Some(by)
                {
                    len += 1;
                }
            }
            let start = self.code.len();
            self.code.extend([evaluation::DERIVED, len as u32]);
            if len > 1 && self.moving_form(first, by, len, None).is_some() {
                self.derived += len;
                at += len;
                continue;
            }
            // A form of the group reads another: append them one by one.
            self.code.truncate(start);
            for form in &forms[at..at + len] {
                self.code.extend([evaluation::DERIVED, 1]);
                self.form(form, false)?;
                self.derived += 1;
            }
            at += len;
        }
        Ok(())
    }

    /// Append the next gate, after the additions and the derived forms
    /// scheduled before it.
    fn single<T: Copy + Into<u32>>(&mut self, visit: &Visit<'_, T>) -> Result<(), Stop> {
        self.additions(false);
        let (derived, own) = visit.forms.split_at(visit.derived);
        self.derive(derived)?;
        if visit.output as usize >= self.frontier() {
            return Err(Stop::Nothing);
        }
        let flag = if visit.product { evaluation::FLAG } else { 0 };
        self.code
            .extend([evaluation::GATES, 1, flag, visit.output, 0]);
        for form in own {
            self.form(form, true)?;
        }
        self.gate += 1;
        Ok(())
    }

    /// Append the next `count` gates, which form a run, as one group: the
    /// first is `first`, and each form of a gate is `by` from the same form
    /// of the gate before, as its output is `apart`. Returns `false`, with
    /// nothing appended, if the run needs its gates evaluated one by one.
    fn run<T: Copy + Into<u32>>(
        &mut self,
        first: &Visit<'_, T>,
        by: &[[i64; 2]],
        apart: i64,
        count: usize,
    ) -> bool {
        let bits = self.places.1;
        let first_output = first.output as usize;
        let last_output = first_output as i64 + apart * (count as i64 - 1);
        let (Ok(output_stride), Ok(forms)) = (i32::try_from(apart), u32::try_from(first.derived))
        else {
            return false;
        };
        // Every output is a witness bit: the first and the last bound the rest.
        let within = |at: i64| (0..bits as i64).contains(&at);
        if !within(first_output as i64) || !within(last_output) || forms & evaluation::FLAG != 0 {
            return false;
        }
        let flag = if first.product { evaluation::FLAG } else { 0 };
        let start = self.code.len();
        self.code.extend([
            evaluation::GATES,
            count as u32,
            forms | flag,
            first.output,
            output_stride as u32,
        ]);
        let outputs = Some((first_output, apart));
        let regular = first
            .forms
            .iter()
            .zip(by)
            .enumerate()
            .all(|(i, (form, &by))| {
                let lags = self.moving_form(form, by, count, outputs);
                // The gate's own forms may only read the output of the gate
                // before.
                lags.is_some_and(|lags| i < first.derived || lags <= 1)
            });
        if !regular {
            self.code.truncate(start);
            return false;
        }
        self.derived += count * first.derived;
        self.gate += count;
        true
    }
}

impl Shape {
    /// The program of the shape's own circuit, whose witness bits are as
    /// `places` and `Self::bit` say, and the derived wires after the last
    /// gate, which the program leaves out: whether each has a constant, and
    /// the bits it sums.
    ///
    /// A program groups consecutive gates that read the same forms, each
    /// moved by a constant stride from the gate before, and consecutive
    /// derived forms likewise. The steps of a shape hold each form as its
    /// registers, so two forms are compared as they stand, and nothing is
    /// stored to find the groups.
    #[allow(clippy::type_complexity)]
    fn program<T: Copy + Into<u32>>(
        &self,
        steps: Steps<'_, T>,
        places: (&[u32], usize),
        additions: &[Addition],
    ) -> Result<(evaluation::Program, Vec<(bool, Box<[u32]>)>), Stop> {
        // A program addresses a witness bit or a derived value in a word,
        // and an addition likewise. The tables refuse what does not fit.
        let fits = (places.1.checked_add(self.derived))
            .is_some_and(|capacity| i32::try_from(capacity).is_ok());
        if !fits || u32::try_from(additions.len()).is_err() {
            return Err(Stop::Long);
        }
        let mut operations = Operations {
            shape: self,
            places,
            additions,
            code: Vec::new(),
            gate: 0,
            derived: 0,
            addition: 0,
        };
        let [mut first, mut last, mut next] = [(); 3].map(|()| Visit::new());
        let [mut by, mut by_next] = [(); 2].map(|()| Vec::new());
        let mut moved = Vec::new();
        let mut imports = Vec::new();
        // The steps of a gate: those from `start` up to `end`.
        fn between<'a, T>(start: &Steps<'a, T>, end: &Steps<'a, T>) -> &'a [T] {
            &start.0[..start.0.len() - end.0.len()]
        }
        // The steps from the next gate that is not appended, and the steps
        // after that gate if `next` is that gate, read already.
        let mut rest = steps;
        let mut after_next = None;
        loop {
            let mut ahead = rest.clone();
            if let Some(after) = after_next.take() {
                core::mem::swap(&mut first, &mut next);
                ahead = after;
            } else if !first.read(&mut ahead)? {
                break;
            }
            operations.additions(false);
            // The gates from the next that read the same forms, each moved
            // by a constant stride from the gate before. `last` is the last
            // of them after the first, if it is read, and `words` are its
            // steps.
            let mut count = 1;
            let mut apart = 0;
            let mut end = ahead.clone();
            let mut words = between(&rest, &ahead);
            let mut read = true;
            // Whether the words of the next gate's steps say that it joins
            // the run, as `moved` and `imports` have them move. Its forms
            // say so if the words do not.
            let mut plain = false;
            loop {
                // An addition writes its outputs between two gates.
                let adds = (additions.get(operations.addition))
                    .is_some_and(|add| add.before_gate == operations.gate + count);
                if adds {
                    break;
                }
                if plain {
                    if let Some((after, others)) = ahead.0.split_at_checked(words.len())
                        && operations.even(words, after, &moved, &imports)
                    {
                        words = after;
                        ahead.0 = others;
                        end = ahead.clone();
                        read = false;
                        count += 1;
                        continue;
                    }
                    // Its forms say whether the gate joins the run.
                    plain = false;
                    if !read {
                        last.read(&mut Steps(words))?;
                    }
                }
                let start = ahead.clone();
                if !next.read(&mut ahead)? {
                    break;
                }
                let before = if count == 1 { &first } else { &last };
                let output = evaluation::distance(before.output, next.output);
                let after = between(&start, &ahead);
                let joins = operations.strides(before, &next, &mut by_next)
                    && (count == 1 || (output == apart && by_next == by));
                if !joins {
                    // The gate starts what follows the run.
                    after_next = Some(ahead);
                    break;
                }
                if count == 1 {
                    core::mem::swap(&mut by, &mut by_next);
                    apart = output;
                    operations.moved(words, after, &mut moved, &mut imports);
                    plain = true;
                }
                core::mem::swap(&mut last, &mut next);
                words = after;
                read = true;
                end = ahead.clone();
                count += 1;
            }
            if count == 1 {
                operations.single(&first)?;
            } else if !operations.run(&first, &by, apart, count) {
                let mut again = rest.clone();
                for _ in 0..count {
                    last.read(&mut again)?;
                    operations.single(&last)?;
                }
            }
            rest = end;
        }
        operations.additions(true);
        let tail = (first.forms.iter())
            .map(|form| {
                let (constant, registers) = constant_and_registers(form);
                let bits = registers.map(|register| self.bit(places, register) as u32);
                (constant, bits.collect())
            })
            .collect();
        let mut code = operations.code;
        code.shrink_to_fit();
        Ok((evaluation::Program::of_operations(code), tail))
    }
}

/// A program to make: the block to make it from, the block's word additions
/// over its own bits, the slots outside it that they read, and whether
/// they write only slots of the block.
type Job = (usize, Vec<Addition>, Box<[u32]>, bool);

impl Plan {
    /// Make the programs of the shapes now, so that the first evaluation
    /// does not. They are a function of the circuit alone, whose word
    /// additions are `additions`.
    pub(in crate::circuit::binary_circuit) fn prepare_evaluation(&self, additions: &[Addition]) {
        let words = self.words(additions);
        self.witness_batches(additions);
        // One worker evaluates the blocks in their order.
        #[cfg(feature = "multicore")]
        if crate::multicore::current_num_threads() > 1 {
            self.witness_jobs(additions, words);
        }
        #[cfg(not(feature = "multicore"))]
        let _ = words;
    }

    /// The blocks with a form too long for the steps of its shape to make
    /// the program, which the tables of the shape's circuit make then.
    #[cfg(test)]
    pub(in crate::circuit::binary_circuit) fn blocks_with_a_long_form(&self) -> usize {
        let long = |block: &&Block| {
            with_steps!(block.shape, |steps| {
                let mut steps = steps;
                let mut visit = Visit::new();
                loop {
                    match visit.read(&mut steps) {
                        Ok(true) => {}
                        Ok(false) => break false,
                        Err(stop) => break matches!(stop, Stop::Long),
                    }
                }
            })
        };
        self.blocks.iter().filter(long).count()
    }

    /// The blocks, those with a program, those of them with a word
    /// addition inside, and the derived wires that follow the last gate of
    /// a block with a program.
    #[cfg(test)]
    pub(in crate::circuit::binary_circuit) fn word_blocks(
        &self,
        additions: &[Addition],
    ) -> [usize; 4] {
        let words = self.words(additions).iter().flatten();
        let start = [self.blocks.len(), 0, 0, 0];
        words.fold(start, |[blocks, programs, adding, tail], words| {
            [
                blocks,
                programs + 1,
                adding + usize::from(!words.additions.is_empty()),
                tail + words.tail.len(),
            ]
        })
    }

    /// The word additions that evaluation runs inside block `i`, given
    /// those after the blocks before it: the next ones that are scheduled
    /// from the block's first gate to after its last, and write its slots.
    pub(super) fn additions_inside<'a>(
        &self,
        i: usize,
        additions: &mut core::iter::Peekable<core::slice::Iter<'a, Addition>>,
    ) -> Vec<&'a Addition> {
        let block = &self.blocks[i];
        let end = self.blocks.get(i + 1).map_or(self.gates, |next| next.gate);
        core::iter::from_fn(|| {
            additions.next_if(|addition| {
                (block.gate..=end).contains(&addition.before_gate)
                    && (addition.output as usize) < block.slots.end
            })
        })
        .collect()
    }

    /// Each block's shape for the evaluator that works on a word at a time,
    /// if it can take the shape. Blocks that share a shape share it, unless
    /// they hold word additions.
    fn words(&self, additions: &[Addition]) -> &[Option<Arc<Words>>] {
        if let Some(words) = self.words.get() {
            return words;
        }
        // The programs are made on the pool, and a thread that waits for the
        // pool can be given another job that asks for them. Make them before
        // taking the cell, so that such a job makes its own and none waits
        // for a thread that is waiting for it.
        let words = self.make_words(additions);
        self.words.get_or_init(|| words)
    }

    /// What [`Self::words`] keeps.
    fn make_words(&self, additions: &[Addition]) -> Vec<Option<Arc<Words>>> {
        // The bits of a word are adjacent where they come from. The
        // order of the first block with a shape serves the others: any
        // order is correct.
        let places = |block: &Block| {
            let mut order: Vec<u32> = (0..block.imports.len() as u32).collect();
            order.sort_unstable_by_key(|&import| block.imports[import as usize]);
            let mut places = vec![0; order.len()];
            for (place, &import) in order.iter().enumerate() {
                places[import as usize] = place as u32;
            }
            places.into_boxed_slice()
        };
        // Go through the blocks in order to say which need a program of
        // their own, and with which additions. The programs are then made
        // on all workers: each depends on its own block alone.
        let mut shapes = HashMap::new();
        // The jobs of each shape whose blocks hold additions. A circuit has
        // few of them.
        let mut adding: HashMap<_, Vec<usize>> = HashMap::new();
        let mut jobs: Vec<Job> = Vec::new();
        let mut additions = additions.iter().peekable();
        // The job of each block, and the slots that the block reads outside
        // itself if the job was made for another block.
        let job: Vec<(usize, Option<Box<[u32]>>)> = (self.blocks.iter().enumerate())
            .map(|(i, block)| {
                let inside = self.additions_inside(i, &mut additions);
                if inside.is_empty() {
                    let job = *shapes.entry(Arc::as_ptr(&block.shape)).or_insert_with(|| {
                        jobs.push((i, Vec::new(), Box::default(), true));
                        jobs.len() - 1
                    });
                    return (job, None);
                }
                // An addition writes the block's own slots, and reads
                // those or slots from outside, which are bits of their
                // own after the imports.
                let slots = block.slots.len();
                let first = (slots + block.imports.len()) as u32;
                let mut outside = Vec::new();
                let mut indices = HashMap::new();
                let mut written = true;
                let moved = inside
                    .iter()
                    .map(|addition| {
                        let end = addition.carry() + addition.carry_width;
                        written &=
                            block.slots.start <= addition.output as usize && end <= block.slots.end;
                        addition.moved(addition.before_gate - block.gate, |slot| {
                            match (slot as usize).checked_sub(block.slots.start) {
                                Some(local) if local < slots => local as u32,
                                _ => *indices.entry(slot).or_insert_with(|| {
                                    outside.push(slot);
                                    first + outside.len() as u32 - 1
                                }),
                            }
                        })
                    })
                    .collect();
                let outside = outside.into_boxed_slice();
                // The program is a function of the shape and of the
                // additions as the block has them. Two blocks that agree in
                // both differ only in the slots they read outside, and the
                // program names those by their order.
                let known = adding.entry(Arc::as_ptr(&block.shape)).or_default();
                let same = known.iter().copied().find(|&job| {
                    let (_, additions, others, whole) = &jobs[job];
                    *whole == written && others.len() == outside.len() && *additions == moved
                });
                if let Some(job) = same {
                    return (job, Some(outside));
                }
                jobs.push((i, moved, outside, written));
                known.push(jobs.len() - 1);
                (jobs.len() - 1, None)
            })
            .collect();
        drop(shapes);
        drop(adding);
        let program = |(i, moved, outside, written): Job| {
            let block = &self.blocks[i];
            let words = block.shape.words(places(block), moved, outside);
            words.filter(|_| written).map(Arc::new)
        };
        #[cfg(feature = "multicore")]
        let programs: Vec<Option<Arc<Words>>> = {
            use crate::multicore::prelude::*;
            jobs.into_par_iter().map(program).collect()
        };
        #[cfg(not(feature = "multicore"))]
        let programs: Vec<Option<Arc<Words>>> = jobs.into_iter().map(program).collect();
        job.into_iter()
            .map(|(job, outside)| match (&programs[job], outside) {
                (Some(words), Some(outside)) => Some(Arc::new(words.with_outside(outside))),
                (words, _) => words.clone(),
            })
            .collect()
    }

    /// The circuit wire that a local register other than the constant names.
    fn wire(&self, block: &Block, register: u32) -> Wire {
        let register = register as usize;
        let imports = block.imports_start();
        let (block, register) = if register < imports {
            (block, register)
        } else {
            let (owner, register) = block.imports[register - imports];
            (&self.blocks[owner as usize], register as usize)
        };
        let base = 1 + block.slots.len();
        if register < base {
            Wire::Witness((block.slots.start + register - 1) as u32)
        } else {
            Wire::Derived((block.derived.start + register - base) as u32)
        }
    }

    /// A form's constant and its wires, in the order the builder stored them.
    fn wires<'a, T: Copy + Into<u32>>(
        &'a self,
        block: &'a Block,
        form: &'a [T],
    ) -> (bool, impl ExactSizeIterator<Item = Wire> + 'a) {
        let constant = form.first().is_some_and(|&first| first.into() == 0);
        let wires = form[usize::from(constant)..]
            .iter()
            .map(|&register| self.wire(block, register.into()));
        (constant, wires)
    }

    /// Hash one section of every block, encoding a few blocks at a time.
    fn absorb_blocks(
        &self,
        hash: &mut ChunkedSection<'_, '_>,
        encode: impl Fn(&Block) -> Vec<u8> + Sync + Send,
    ) {
        let window = 4 * crate::multicore::current_num_threads().max(1);
        let encoded = |blocks| encode_blocks(blocks, 1, |block| encode(&block[0]));
        // Hash one window while the next is encoded. The hash reads the
        // windows in order, and its chunks do not depend on the windows.
        let mut windows = self.blocks.chunks(window);
        let mut ready = windows.next().map(encoded);
        while let Some(current) = ready {
            let next = windows.next();
            let hashed = || hash.update(&current);
            ((), ready) = crate::multicore::join(hashed, || next.map(encoded));
        }
    }

    /// Hash the blocks: each distinct shape once, and then where each block
    /// puts its shape and what it imports.
    ///
    /// A shape is every gate, derived wire and temporary product of a block
    /// over the block's own registers. A block's wires follow from its
    /// shape, its first slot and derived wire, and its imports. So this
    /// fixes the same gates as hashing every block's gates in full, in far
    /// fewer bytes when blocks repeat. Shapes are told apart by value, so
    /// the result does not depend on which equal shapes share storage.
    pub(in crate::circuit::binary_circuit) fn absorb_shapes(&self, hash: &mut BufferedHasher<'_>) {
        let mut by_storage = HashMap::<*const Shape, u32>::new();
        let mut by_value = HashMap::<&Shape, u32>::new();
        let mut distinct = Vec::new();
        let shapes: Vec<u32> = (self.blocks.iter())
            .map(|block| {
                *by_storage
                    .entry(Arc::as_ptr(&block.shape))
                    .or_insert_with(|| {
                        *by_value.entry(&*block.shape).or_insert_with(|| {
                            distinct.push(&*block.shape);
                            distinct.len() as u32 - 1
                        })
                    })
            })
            .collect();
        hash.update(&(distinct.len() as u64).to_le_bytes());
        // A shape is hashed as it is stored, so nothing has to be written
        // out but the bytes of its words.
        // All the shapes are given at once, so that every worker has
        // chunks to hash whatever the sizes of the shapes are.
        let pieces: Vec<_> = distinct.iter().flat_map(|shape| shape.bytes()).collect();
        #[cfg(feature = "hinoki-trace")]
        for piece in &pieces {
            crate::trace::record("compile/shapes", piece);
        }
        let mut section = ChunkedSection::new(hash);
        section.update(&pieces);
        section.finish();
        hash.update(&(self.blocks.len() as u64).to_le_bytes());
        // Where each block is, written on all workers, some blocks at a
        // time. The hash reads them in order.
        let placed: Vec<(&Block, u32)> = self.blocks.iter().zip(shapes).collect();
        for placed in placed.chunks(1 << 12) {
            for bytes in encode_blocks(placed, 16, |placed| {
                let mut out = Vec::new();
                for &(block, shape) in placed {
                    for number in [
                        shape as usize,
                        block.slots.start,
                        block.derived.start,
                        block.gate,
                        block.product,
                        block.hidden_start,
                        block.imports.len(),
                    ] {
                        encode_number(&mut out, number as u64);
                    }
                    // An import as the wire it is, not as where this plan
                    // holds it.
                    for import in 0..block.imports.len() {
                        let register = (block.imports_start() + import) as u32;
                        let (tag, index) = match self.wire(block, register) {
                            Wire::Witness(slot) => (0, slot),
                            Wire::Derived(index) => (1, index),
                        };
                        out.push(tag);
                        out.extend_from_slice(&index.to_le_bytes());
                    }
                }
                out
            }) {
                hash.update_owned(bytes);
            }
        }
    }

    /// See [`BinaryCircuit::absorb_temporaries`].
    pub(in crate::circuit::binary_circuit) fn absorb_temporaries(
        &self,
        hash: &mut ChunkedSection<'_, '_>,
    ) {
        self.absorb_blocks(hash, |block| {
            let mut out = Vec::new();
            with_steps!(block.shape, |steps| {
                let mut index = block.derived.start as u32;
                for step in steps {
                    if let Step::Derived { factors, .. } = step {
                        if let Some(factors) = factors {
                            out.extend_from_slice(&index.to_le_bytes());
                            for form in factors {
                                let (constant, wires) = self.wires(block, form);
                                encode_form(&mut out, true, constant, wires);
                            }
                        }
                        index += 1;
                    }
                }
            });
            out
        });
    }

    /// See [`BinaryCircuit::absorb_derived`].
    pub(in crate::circuit::binary_circuit) fn absorb_derived(
        &self,
        hash: &mut ChunkedSection<'_, '_>,
    ) {
        self.absorb_blocks(hash, |block| {
            let mut out = Vec::new();
            with_steps!(block.shape, |steps| for step in steps {
                if let Step::Derived { form, .. } = step {
                    let (constant, wires) = self.wires(block, form);
                    encode_form(&mut out, true, constant, wires);
                }
            });
            out
        });
    }

    /// See [`BinaryCircuit::absorb_gates`].
    pub(in crate::circuit::binary_circuit) fn absorb_gates(
        &self,
        hash: &mut ChunkedSection<'_, '_>,
    ) {
        let has_derived = self.derived != 0;
        self.absorb_blocks(hash, |block| {
            let mut out = Vec::new();
            with_steps!(block.shape, |steps| {
                let mut through = block.derived.start as u64;
                for step in steps {
                    let Step::Gate {
                        output,
                        form,
                        factors,
                    } = step
                    else {
                        through += 1;
                        continue;
                    };
                    let output = block.slots.start as u32 + output - 1;
                    out.extend_from_slice(&output.to_le_bytes());
                    if has_derived {
                        encode_number(&mut out, through);
                    }
                    let (constant, wires) = self.wires(block, form);
                    encode_form(&mut out, has_derived, constant, wires);
                    out.push(u8::from(factors.is_some()));
                    for form in factors.into_iter().flatten() {
                        let (constant, wires) = self.wires(block, form);
                        encode_form(&mut out, has_derived, constant, wires);
                    }
                }
            });
            out
        });
    }

    /// The blocks that place products, in the order of their first one: where
    /// each is, and which of the returned lists has the offset of each of its
    /// products' gates from its first gate. The blocks of a group share the
    /// first one's entry.
    fn product_writers(&self) -> (Vec<(super::aligned::Position, usize)>, Vec<Vec<u32>>) {
        use crate::multicore::prelude::*;

        // The blocks that write positions, each with the number of its shape
        // among the distinct ones.
        let mut numbers = HashMap::new();
        let mut shapes = Vec::new();
        let mut writers = Vec::new();
        for (i, block) in self.blocks.iter().enumerate() {
            let at = self.position(i);
            if at.lane != 0 {
                continue;
            }
            let shape = *numbers.entry(Arc::as_ptr(&block.shape)).or_insert_with(|| {
                shapes.push(&block.shape);
                shapes.len() - 1
            });
            writers.push((at, shape));
        }
        let offsets: Vec<Vec<u32>> = shapes
            .into_par_iter()
            .map(|shape| shape.product_gates())
            .collect();
        // A block without products places none, wherever it is.
        writers.retain(|&(_, shape)| !offsets[shape].is_empty());
        writers.sort_unstable_by_key(|(at, _)| at.product);
        (writers, offsets)
    }

    /// The position in the gate sumcheck of each product's gate, in the order
    /// of the product sumcheck.
    pub(crate) fn product_gates(&self) -> Vec<u32> {
        use crate::multicore::prelude::*;

        let (writers, offsets) = self.product_writers();
        let write = |gates: &mut [u32], at: super::aligned::Position, offsets: &[u32]| {
            for (lanes, &offset) in gates.chunks_mut(at.width).zip(offsets) {
                let first = at.gate + offset as usize * at.width;
                for (gate, position) in lanes.iter_mut().zip(first..) {
                    *gate = position as u32;
                }
            }
        };

        // Blocks write disjoint ranges, so workers can share the table once
        // it is cut at their bounds.
        let mut gates = vec![0; self.products];
        let mut parts = Vec::with_capacity(writers.len());
        let mut rest = gates.as_mut_slice();
        let mut end = 0;
        for &(at, shape) in &writers {
            let len = offsets[shape].len() * at.width;
            if at.product < end || len > rest.len() - (at.product - end) {
                parts.clear();
                break;
            }
            let (part, tail) = std::mem::take(&mut rest)[at.product - end..].split_at_mut(len);
            parts.push((part, at, shape));
            rest = tail;
            end = at.product + len;
        }
        if parts.len() == writers.len() {
            parts
                .into_par_iter()
                .for_each(|(part, at, shape)| write(part, at, &offsets[shape]));
        } else {
            for (at, shape) in writers {
                write(&mut gates[at.product..], at, &offsets[shape]);
            }
        }
        gates
    }

    /// What [`Self::product_gates`] holds, as the runs of products whose
    /// gates are consecutive, or `None` if two blocks place the same product.
    /// A circuit has far fewer runs than products, and they do not depend on
    /// a proof, so they are found once.
    pub(crate) fn product_runs(&self) -> Option<&ProductRuns> {
        self.product_runs
            .get_or_init(|| {
                let (writers, offsets) = self.product_writers();
                let mut runs = ProductRuns::default();
                let mut end = 0;
                for &(at, shape) in &writers {
                    let offsets = &offsets[shape];
                    let len = offsets.len() * at.width;
                    if at.product < end || len > self.products - at.product {
                        return None;
                    }
                    if at.product > end {
                        runs.push(end, ProductRuns::UNPLACED);
                    }
                    for (k, &offset) in offsets.iter().enumerate() {
                        if k == 0 || offset != offsets[k - 1] + 1 {
                            let gate = at.gate + offset as usize * at.width;
                            runs.push(at.product + k * at.width, u32::try_from(gate).ok()?);
                        }
                    }
                    end = at.product + len;
                }
                if end < self.products {
                    runs.push(end, ProductRuns::UNPLACED);
                }
                runs.starts.push(u32::try_from(self.products).ok()?);
                Some(runs)
            })
            .as_ref()
    }

    /// Evaluate the blocks in construction order from `bits`, which holds the
    /// inputs. The operands are in the order of the sumchecks, with those of
    /// the temporary products after the others.
    pub(in crate::circuit::binary_circuit) fn evaluate(
        &self,
        circuit: &BinaryCircuit,
        bits: &mut Bits,
    ) -> Operands {
        #[cfg(feature = "multicore")]
        {
            let input = core::mem::replace(bits, Bits::new(0));
            let (deferred_bits, deferred_operands) = self.evaluate_deferred(circuit, input);
            let (stored, operands) = crate::multicore::join(
                || deferred_bits.into_bits(),
                || deferred_operands.into_operands(),
            );
            *bits = stored;
            operands
        }
        #[cfg(not(feature = "multicore"))]
        {
            // Builds with debug assertions also evaluate every block a step at
            // a time, and check that the words agree.
            #[cfg(debug_assertions)]
            let expected = {
                let mut bits = bits.clone();
                let operands = self.evaluate_blocks(circuit, &mut bits, &[]);
                (bits.unpack(circuit.bits), operands)
            };
            let words = self.words(&circuit.additions);
            let operands = self.evaluate_blocks(circuit, bits, words);
            #[cfg(debug_assertions)]
            assert!(
                bits.unpack(circuit.bits) == expected.0 && operands == expected.1,
                "the evaluation programs disagree with the steps"
            );
            operands
        }
    }

    /// Evaluate the blocks as [`Self::evaluate`] does, returning deferred
    /// slot-store and operand-placement handles when parallel job evaluation
    /// ran so the caller can overlap operand placement with slot store,
    /// witness packing, and commitment.
    #[cfg(feature = "multicore")]
    pub(in crate::circuit::binary_circuit) fn evaluate_deferred(
        &self,
        circuit: &BinaryCircuit,
        bits: Bits,
    ) -> (super::super::DeferredBits, super::super::DeferredOperands) {
        // Builds with debug assertions also evaluate every block a step at
        // a time, and check that the words agree.
        #[cfg(debug_assertions)]
        let expected = {
            let mut bits = bits.clone();
            let operands = self.evaluate_blocks(circuit, &mut bits, &[]);
            (bits.unpack(circuit.bits), operands)
        };
        let words = self.words(&circuit.additions);
        // The jobs are worth the workers' while in a circuit of some size.
        let schedule = (crate::multicore::current_num_threads() > 1 && circuit.bits >= 1 << 16)
            .then(|| self.witness_jobs(&circuit.additions, words))
            .flatten();
        let (deferred_bits, deferred_operands) = match schedule {
            Some(schedule) => {
                let (pending_bits, pending_ops) =
                    self.evaluate_jobs_deferred(bits, words, schedule);
                (
                    super::super::DeferredBits::Pending(pending_bits),
                    super::super::DeferredOperands::Pending(pending_ops),
                )
            }
            None => {
                let mut bits = bits;
                let operands = self.evaluate_blocks(circuit, &mut bits, words);
                (
                    super::super::DeferredBits::Ready(bits),
                    super::super::DeferredOperands::Ready(operands),
                )
            }
        };
        #[cfg(debug_assertions)]
        {
            let bits = deferred_bits.into_bits();
            let operands = deferred_operands.into_operands();
            assert!(
                bits.unpack(circuit.bits) == expected.0 && operands == expected.1,
                "the evaluation programs disagree with the steps"
            );
            (
                super::super::DeferredBits::Ready(bits),
                super::super::DeferredOperands::Ready(operands),
            )
        }
        #[cfg(not(debug_assertions))]
        {
            (deferred_bits, deferred_operands)
        }
    }

    #[inline]
    fn witness_import(&self, owner: usize, register: usize, bits: &Bits, derived: &[bool]) -> bool {
        let block = &self.blocks[owner];
        match register.checked_sub(1 + block.slots.len()) {
            None => bits.get(block.slots.start + register - 1),
            Some(index) => derived[block.derived.start + index],
        }
    }

    /// Evaluate one shape over several independent blocks. Each local
    /// register is a word, with the value of one block in each lane.
    fn evaluate_packed_batch(
        &self,
        batch: &[usize],
        bits: &mut Bits,
        derived: &[bool],
        operands: &mut Operands,
        work: &mut Vec<u64>,
    ) {
        let block = &self.blocks[batch[0]];
        let slots = block.slots.len();
        let base = 1 + slots;
        let side = batch.len().next_power_of_two();
        let mut rows = [0; LANES];
        work.resize(block.work_len(), 0);
        work[0] = u64::MAX;

        // The global witness stores slots by block, so transpose the
        // input and output slots between blocks and register lanes.
        for (i, registers) in work[1..base].chunks_mut(side).enumerate() {
            let start = i * side;
            for (row, &block) in rows.iter_mut().zip(batch) {
                *row = bits.window(self.blocks[block].slots.start + start, registers.len());
            }
            rows[batch.len()..side].fill(0);
            transpose(&mut rows[..side]);
            registers.copy_from_slice(&rows[..registers.len()]);
        }

        let mut products = [(0, 0); LANES];
        let mut temporaries = [(0, 0); LANES];
        for (lane, &i) in batch.iter().enumerate() {
            let position = self.position(i);
            products[lane] = (position.product + position.lane, position.width);
            temporaries[lane] = (
                self.products + position.hidden + position.lane,
                position.width,
            );
        }
        let imports = &mut work[block.imports_start()..];
        imports.fill(0);
        for (lane, &i) in batch.iter().enumerate() {
            for (output, &(owner, register)) in imports.iter_mut().zip(&self.blocks[i].imports) {
                let bit = self.witness_import(owner as usize, register as usize, bits, derived);
                *output |= u64::from(bit) << lane;
            }
        }

        let mut register = base;
        with_steps!(block.shape, |steps| for step in steps {
            let (output, form, factors, addresses) = match step {
                Step::Derived { form, factors } => {
                    let output = register;
                    register += 1;
                    (output, form, factors, &mut temporaries)
                }
                Step::Gate {
                    output,
                    form,
                    factors,
                } => (output as usize, form, factors, &mut products),
            };
            let mut value = xor(form, work);
            if let Some(factors) = factors {
                let [left, right] = factors.map(|form| xor(form, work));
                for (lane, (address, stride)) in addresses[..batch.len()].iter_mut().enumerate() {
                    operands.set(*address, [left >> lane & 1 != 0, right >> lane & 1 != 0]);
                    *address += *stride;
                }
                value ^= left & right;
            }
            work[output] = value;
        });

        let lanes = u64::MAX >> (LANES - side);
        for (i, registers) in work[1..base].chunks(side).enumerate() {
            let start = i * side;
            for (row, &value) in rows.iter_mut().zip(registers) {
                *row = value & lanes;
            }
            rows[registers.len()..side].fill(0);
            transpose(&mut rows[..side]);
            for (&row, &block) in rows.iter().zip(batch) {
                bits.write(self.blocks[block].slots.start + start, registers.len(), row);
            }
        }
    }

    /// Evaluate the blocks, a word at a time where `words` has the block's
    /// shape and a step at a time elsewhere.
    fn evaluate_blocks(
        &self,
        circuit: &BinaryCircuit,
        bits: &mut Bits,
        words: &[Option<Arc<Words>>],
    ) -> Operands {
        let mut derived = vec![false; self.derived];
        let mut operands = Operands::zeros(self.products + self.temporaries);
        let mut additions = circuit.additions.iter().peekable();
        let mut work = Vec::new();
        let mut packed = Bits::new(0);
        let mut lane_work = Vec::new();
        // Debug builds also run with no programs, as a scalar reference.
        let batches = (!words.is_empty())
            .then(|| self.witness_batches(&circuit.additions))
            .flatten();
        let first = batches.map_or(self.blocks.len(), |schedule| schedule.first);
        let suffix = batches.into_iter().flat_map(|schedule| schedule.batches());
        let jobs = (0..first)
            .map(WitnessJob::Block)
            .chain(suffix.map(|batch| match batch {
                &[i] => WitnessJob::Block(i),
                _ => WitnessJob::Batch(batch),
            }));
        for job in jobs {
            let i = match job {
                WitnessJob::Block(i) => i,
                WitnessJob::Batch(batch) => {
                    debug_assert!(additions.peek().is_none());
                    self.evaluate_packed_batch(
                        batch,
                        bits,
                        &derived,
                        &mut operands,
                        &mut lane_work,
                    );
                    continue;
                }
            };
            let block = &self.blocks[i];
            let at = self.position(i);
            if let Some(words) = words.get(i).and_then(Option::as_ref) {
                // The program runs the block's word additions.
                let inside = self.additions_inside(i, &mut additions);
                assert_eq!(inside.len(), words.additions.len());
                let slots = block.slots.len();
                let outside = slots + block.imports.len();
                let settled = outside + words.outside.len();
                packed.reserve(settled + block.derived.len());
                packed.copy(0, bits, block.slots.start, slots);
                for (import, &(owner, register)) in block.imports.iter().enumerate() {
                    let value =
                        self.witness_import(owner as usize, register as usize, bits, &derived);
                    packed.set(slots + words.imports[import] as usize, value);
                }
                for (index, &slot) in words.outside.iter().enumerate() {
                    packed.set(outside + index, bits.get(slot as usize));
                }
                let mut product = at.product + at.lane;
                words
                    .program
                    .run(&words.additions, settled, &mut packed, |pair| {
                        operands.set(product, pair);
                        product += at.width;
                    });
                let first = settled + block.derived.len() - words.tail.len();
                for (index, (constant, form)) in words.tail.iter().enumerate() {
                    let value = form
                        .iter()
                        .fold(*constant, |sum, &bit| sum ^ packed.get(bit as usize));
                    packed.set(first + index, value);
                }
                bits.copy(block.slots.start, &packed, 0, slots);
                packed.store(settled, &mut derived[block.derived.clone()]);
                continue;
            }
            work.clear();
            work.push(true);
            work.resize(block.imports_start(), false);
            bits.store_over_zeros(block.slots.start, &mut work[1..1 + block.slots.len()]);
            work.extend(block.imports.iter().map(|&(owner, register)| {
                self.witness_import(owner as usize, register as usize, bits, &derived)
            }));

            let mut gate = block.gate;
            let mut product = at.product + at.lane;
            let mut temporary = self.products + at.hidden + at.lane;
            let base = 1 + block.slots.len();
            let mut register = base;
            // Word additions read and write the shared bits. The slots before
            // this one are already there.
            let mut stored = block.slots.start;
            let mut add = |gate: usize, work: &mut [bool], stored: &mut usize| {
                while let Some(addition) = additions.next_if(|addition| {
                    addition.before_gate == gate && (addition.output as usize) < block.slots.end
                }) {
                    // Out of the loop over a block's steps, which is hot.
                    *stored = add_between_steps(
                        addition,
                        bits,
                        circuit.bits,
                        &mut work[1..],
                        block.slots.start,
                        *stored,
                    );
                }
            };
            add(gate, &mut work, &mut stored);
            with_steps!(block.shape, |steps| for step in steps {
                match step {
                    Step::Derived { form, factors } => {
                        let mut value = xor(form, &work);
                        if let Some(factors) = factors {
                            let [a, b] = factors.map(|form| xor(form, &work));
                            operands.set(temporary, [a, b]);
                            temporary += at.width;
                            value ^= a & b;
                        }
                        work[register] = value;
                        register += 1;
                    }
                    Step::Gate {
                        output,
                        form,
                        factors,
                    } => {
                        let mut value = xor(form, &work);
                        if let Some(factors) = factors {
                            let [a, b] = factors.map(|form| xor(form, &work));
                            operands.set(product, [a, b]);
                            product += at.width;
                            value ^= a & b;
                        }
                        work[output as usize] = value;
                        gate += 1;
                        add(gate, &mut work, &mut stored);
                    }
                }
            });
            bits.load(stored, &work[1 + stored - block.slots.start..base]);
            derived[block.derived.clone()].copy_from_slice(&work[base..block.imports_start()]);
        }
        operands
    }

    /// [`Self::evaluate_blocks`] on all workers: `schedule` has the blocks as
    /// jobs, each of which starts once the jobs that it reads are done.
    /// Every block has a program in `words` or no word addition.
    ///
    /// A job keeps what it makes: the slots and derived wires of its
    /// blocks, which the jobs that wait for it read there, and the operands
    /// of its products, which nothing reads before the last job. The slots
    /// and the operands are put where they belong at the end.
    #[cfg(all(test, feature = "multicore"))]
    fn evaluate_jobs(
        &self,
        bits: &mut Bits,
        words: &[Option<Arc<Words>>],
        schedule: &super::witness_batches::Jobs,
    ) -> Operands {
        let input = core::mem::replace(bits, Bits::new(0));
        let (pending_bits, pending_ops) = self.evaluate_jobs_deferred(input, words, schedule);
        let (stored, operands) =
            crate::multicore::join(|| pending_bits.into_bits(), || pending_ops.place());
        *bits = stored;
        operands
    }

    #[cfg(feature = "multicore")]
    fn evaluate_jobs_deferred(
        &self,
        bits: Bits,
        words: &[Option<Arc<Words>>],
        schedule: &super::witness_batches::Jobs,
    ) -> (PendingBits, PendingOperands) {
        use core::sync::atomic::AtomicU32;
        let (made, pairs) = {
            let jobs = Evaluation {
                plan: self,
                bits: &bits,
                words,
                schedule,
                waits: schedule
                    .waits()
                    .iter()
                    .map(|&jobs| AtomicU32::new(jobs))
                    .collect(),
                made: (0..self.blocks.len()).map(|_| OnceLock::new()).collect(),
                pairs: (0..schedule.jobs()).map(|_| OnceLock::new()).collect(),
            };
            crate::multicore::scope(|scope| {
                for &job in schedule.first() {
                    jobs.start(scope, job as usize);
                }
            });
            (jobs.made, jobs.pairs)
        };
        let pairs: Vec<_> = (pairs.into_iter())
            .flat_map(|pairs| pairs.into_inner().expect("every job ran"))
            .collect();
        let blocks: Vec<_> = self
            .blocks
            .iter()
            .zip(made)
            .map(|(block, made)| {
                (
                    block.slots.start,
                    block.slots.len(),
                    made.into_inner().expect("every job ran"),
                )
            })
            .collect();
        (
            PendingBits { bits, blocks },
            PendingOperands {
                pairs,
                len: self.products + self.temporaries,
            },
        )
    }

    /// Store a block's form in the tables of `builder`.
    fn store<T: Copy + Into<u32>>(
        &self,
        builder: &mut BinaryCircuitBuilder,
        block: &Block,
        form: &[T],
    ) -> Affine {
        let (constant, wires) = self.wires(block, form);
        let wires = wires.collect();
        builder
            .store_affine(AffineBuilder { constant, wires })
            .expect("a builder stored this form before")
    }

    /// Write the blocks out as the tables of a circuit without a plan.
    pub(in crate::circuit::binary_circuit) fn expand(&self) -> BinaryCircuit {
        let mut builder = BinaryCircuitBuilder::new();
        for block in &self.blocks {
            with_steps!(block.shape, |steps| for step in steps {
                match step {
                    Step::Derived { form, factors } => {
                        let form = self.store(&mut builder, block, form);
                        if let Some(factors) = factors {
                            let factors = factors.map(|form| self.store(&mut builder, block, form));
                            let derived_index = builder.circuit.derived.len() as u32;
                            builder.circuit.hidden.push(TemporaryProduct {
                                derived_index,
                                factors,
                            });
                        }
                        builder.circuit.derived.push(form);
                    }
                    Step::Gate {
                        output,
                        form,
                        factors,
                    } => {
                        let linear = self.store(&mut builder, block, form);
                        let factors = factors
                            .map(|forms| forms.map(|form| self.store(&mut builder, block, form)));
                        let output = block.slots.start as u32 + output - 1;
                        builder.push_gate(Gate { output, linear }, factors);
                    }
                }
            });
        }
        builder.circuit
    }

    /// Free what only evaluation and the digest read.
    pub(in crate::circuit::binary_circuit) fn discard_shapes(&mut self) {
        self.words = Default::default();
        self.witness_batches = Default::default();
        #[cfg(feature = "multicore")]
        {
            self.witness_jobs = Default::default();
        }
        let empty = Arc::<Shape>::default();
        for block in &mut self.blocks {
            block.shape = empty.clone();
        }
    }
}

/// The gates of a circuit's products, as runs of products whose gates are
/// consecutive.
#[derive(Debug, Default)]
pub(crate) struct ProductRuns {
    /// The first product of each run, and then the number of products.
    starts: Vec<u32>,
    /// The gate of each run's first product.
    gates: Vec<u32>,
}

impl ProductRuns {
    /// In place of a gate, for the products that no block places. Their gate
    /// is the first one.
    const UNPLACED: u32 = u32::MAX;

    fn push(&mut self, start: usize, gate: u32) {
        self.starts.push(start as u32);
        self.gates.push(gate);
    }

    /// The gate of product `i`. `cursor` holds the run of the last product
    /// asked for, or is new, and gives the products of that run their gates
    /// without reading the table.
    #[inline(always)]
    pub(crate) fn gate(&self, cursor: &mut RunCursor, i: usize) -> usize {
        if i.wrapping_sub(cursor.start) >= cursor.len {
            self.seek(cursor, i);
        }
        cursor.gate + (i.wrapping_sub(cursor.start) & cursor.consecutive)
    }

    /// The gate of product `i` if those of the `count` products from it are
    /// consecutive.
    #[inline(always)]
    pub(crate) fn consecutive(
        &self,
        cursor: &mut RunCursor,
        i: usize,
        count: usize,
    ) -> Option<usize> {
        if i.wrapping_sub(cursor.start) >= cursor.len {
            self.seek(cursor, i);
        }
        let offset = i - cursor.start;
        (cursor.consecutive != 0 && count <= cursor.len - offset).then_some(cursor.gate + offset)
    }

    #[cold]
    #[inline(never)]
    fn seek(&self, cursor: &mut RunCursor, i: usize) {
        let at = i as u32;
        let next = cursor.run + 1;
        let run = match self.starts.get(next..next + 2) {
            Some(&[start, end]) if cursor.len != 0 && start <= at && at < end => next,
            _ => self.starts.partition_point(|&start| start <= at) - 1,
        };
        let start = self.starts[run] as usize;
        let unplaced = self.gates[run] == Self::UNPLACED;
        *cursor = RunCursor {
            start,
            len: self.starts[run + 1] as usize - start,
            gate: if unplaced {
                0
            } else {
                self.gates[run] as usize
            },
            consecutive: if unplaced { 0 } else { usize::MAX },
            run,
        };
    }
}

/// A run of [`ProductRuns`]: its first product, how many it has, the gate of
/// the first, all bits set if those of the others follow it, and where the
/// run is among the runs.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct RunCursor {
    start: usize,
    len: usize,
    gate: usize,
    consecutive: usize,
    run: usize,
}

/// The operands that the steps of a block record one after another, for
/// products that are `stride` apart from the one at `base + lane`. The
/// blocks of a group share `base` and `stride`, and each has a lane.
#[cfg(feature = "multicore")]
struct Pairs {
    base: usize,
    lane: usize,
    stride: usize,
    len: usize,
    // The left operands and the right ones, a bit for each product: the
    // whole words, and the bits after them.
    sides: [Vec<u64>; 2],
    last: [u64; 2],
}

#[cfg(feature = "multicore")]
impl Pairs {
    /// The products that a word of either side holds.
    const WORD: usize = u64::BITS as usize;

    fn new(base: usize, lane: usize, stride: usize) -> Self {
        Self {
            base,
            lane,
            stride,
            len: 0,
            sides: [Vec::new(), Vec::new()],
            last: [0; 2],
        }
    }

    #[inline]
    fn push(&mut self, pair: [bool; 2]) {
        let at = self.len % Self::WORD;
        for (last, operand) in self.last.iter_mut().zip(pair) {
            *last |= u64::from(operand) << at;
        }
        self.len += 1;
        if at + 1 == Self::WORD {
            let last = core::mem::take(&mut self.last);
            self.push_words(last, 0);
        }
    }

    /// Append `len` more pairs as a word of each side, after whole words.
    fn push_words(&mut self, words: [u64; 2], len: usize) {
        for (side, word) in self.sides.iter_mut().zip(words) {
            side.push(word);
        }
        self.len += len;
    }

    /// The pairs with the last of them among the words.
    fn end(mut self) -> Self {
        if !self.len.is_multiple_of(Self::WORD) {
            let last = core::mem::take(&mut self.last);
            self.push_words(last, 0);
        }
        self
    }

    /// Place both single-block and contiguous packed-batch operands.
    fn place_all(pairs: &[JobPairs], len: usize) -> Operands {
        let singles: Vec<&Self> = pairs
            .iter()
            .filter_map(|item| match item {
                JobPairs::Single(p) if p.len != 0 => Some(p),
                _ => None,
            })
            .collect();
        let mut operands = if singles.is_empty() {
            Operands::zeros(len)
        } else {
            Self::place_refs(&singles, len, 64)
        };
        for item in pairs {
            if let JobPairs::Packed(packed) = item {
                let mask = u64::MAX >> (LANES - packed.lanes);
                for (step, &[left, right]) in packed.steps.iter().enumerate() {
                    let left = left & mask;
                    let right = right & mask;
                    if left | right == 0 {
                        continue;
                    }
                    let pair = packed.base + step * packed.stride + packed.first_lane;
                    let lo = spread(left) | (spread(right) << 1);
                    if lo != 0 {
                        write_operand_word(&mut operands, pair, lo);
                    }
                    if packed.lanes > Operands::PAIRS {
                        let hi = spread(left >> 32) | (spread(right >> 32) << 1);
                        if hi != 0 {
                            write_operand_word(&mut operands, pair + Operands::PAIRS, hi);
                        }
                    }
                }
            }
        }
        operands
    }

    /// [`Self::place_refs`] with pieces of `piece` words of a block's pairs.
    #[cfg(test)]
    fn place_by(pairs: &[Self], len: usize, piece: usize) -> Operands {
        let groups: Vec<&Self> = pairs.iter().filter(|pairs| pairs.len != 0).collect();
        Self::place_refs(&groups, len, piece)
    }

    fn place_refs(pairs: &[&Self], len: usize, piece: usize) -> Operands {
        use crate::multicore::prelude::*;
        let mut groups: Vec<&Self> = pairs.to_vec();
        groups.sort_unstable_by_key(|pairs| (pairs.base, pairs.stride, pairs.lane));
        let pieces: Vec<_> = groups
            .chunk_by(|a, b| (a.base, a.stride) == (b.base, b.stride))
            .flat_map(|group| {
                let words = group.iter().map(|pairs| pairs.sides[0].len()).max();
                (0..words.unwrap_or(0))
                    .step_by(piece)
                    .map(move |start| (group, start..words.unwrap_or(0).min(start + piece)))
            })
            .collect();
        let pieces: Vec<_> = pieces
            .into_par_iter()
            .map(|(group, words)| {
                let first = group[0].base + words.start * Self::WORD * group[0].stride;
                (first, Self::turned(group, words))
            })
            .collect();
        let mut operands = Operands::zeros(len);
        for (first, words) in pieces {
            let (at, shift) = (first / Operands::PAIRS, 2 * (first % Operands::PAIRS));
            for (word, &pairs) in words.iter().enumerate().filter(|&(_, &pairs)| pairs != 0) {
                operands.words[at + word] |= pairs << shift;
                if shift != 0 && pairs >> (u64::BITS as usize - shift) != 0 {
                    operands.words[at + word + 1] |= pairs >> (u64::BITS as usize - shift);
                }
            }
        }
        operands
    }

    /// The pairs of a group's blocks in the words `words` of each, as the
    /// operands hold them from the first of those pairs on.
    fn turned(group: &[&Self], words: core::ops::Range<usize>) -> Vec<u64> {
        let stride = group[0].stride;
        let lanes = group.last().map_or(0, |pairs| pairs.lane);
        // A pair takes two bits, and the last step may write a whole word
        // of lanes that are not there.
        let pairs = words.len() * Self::WORD * stride + lanes;
        let mut turned = vec![0; pairs.div_ceil(Operands::PAIRS) + 3];
        let mut write = |pair: usize, bits: u64| {
            let (word, shift) = (pair / Operands::PAIRS, 2 * (pair % Operands::PAIRS));
            turned[word] |= bits << shift;
            if shift != 0 {
                turned[word + 1] |= bits >> (u64::BITS as usize - shift);
            }
        };
        // The pairs of one block alone follow one another.
        if let (&[pairs], 1) = (group, stride) {
            for (word, at) in words.clone().enumerate() {
                let [left, right] = [0, 1].map(|side| pairs.sides[side][at]);
                let first = pairs.lane + word * Self::WORD;
                write(first, spread(left) | spread(right) << 1);
                write(
                    first + Operands::PAIRS,
                    spread(left >> 32) | spread(right >> 32) << 1,
                );
            }
            return turned;
        }
        // As many lanes at a time as a word has bits.
        for group in group.chunk_by(|a, b| a.lane / Self::WORD == b.lane / Self::WORD) {
            let first = group[0].lane / Self::WORD * Self::WORD;
            for (word, at) in words.clone().enumerate() {
                let mut sides = [[0; Self::WORD]; 2];
                for pairs in group {
                    for (side, words) in sides.iter_mut().zip(&pairs.sides) {
                        side[pairs.lane - first] |= words.get(at).copied().unwrap_or(0);
                    }
                }
                // Now a word for each step, with a bit for each lane.
                sides.iter_mut().for_each(|side| transpose(side));
                let [lefts, rights] = &sides;
                for (step, (&left, &right)) in lefts.iter().zip(rights).enumerate() {
                    if left | right == 0 {
                        continue;
                    }
                    let pair = (word * Self::WORD + step) * stride + first;
                    write(pair, spread(left) | spread(right) << 1);
                    write(
                        pair + Operands::PAIRS,
                        spread(left >> 32) | spread(right >> 32) << 1,
                    );
                }
            }
        }
        turned
    }
}

/// The low half of `bits` with a zero after every bit.
#[cfg(feature = "multicore")]
#[inline]
fn spread(bits: u64) -> u64 {
    let mut bits = bits & 0xffff_ffff;
    bits = (bits | bits << 16) & 0x0000_ffff_0000_ffff;
    bits = (bits | bits << 8) & 0x00ff_00ff_00ff_00ff;
    bits = (bits | bits << 4) & 0x0f0f_0f0f_0f0f_0f0f;
    bits = (bits | bits << 2) & 0x3333_3333_3333_3333;
    (bits | bits << 1) & 0x5555_5555_5555_5555
}

/// What a job made for one of its blocks.
#[cfg(feature = "multicore")]
enum Made {
    /// The bits of a program: the slots from the first, and the derived
    /// wires from `derived`.
    Program { bits: Bits, derived: usize },
    /// The registers of a block evaluated a step at a time: the constant,
    /// the slots, and the derived wires.
    Registers(Vec<bool>),
    /// The slots of a block evaluated with others. It keeps no derived
    /// wire, and they read as unset, as `evaluate_blocks` leaves them.
    Slots(Bits),
}

#[cfg(feature = "multicore")]
impl Made {
    /// The value of a register of the block, which has `slots` slots.
    #[inline]
    fn register(&self, register: usize, slots: usize) -> bool {
        match self {
            Self::Registers(registers) => registers[register],
            Self::Program { bits, derived } => match register.checked_sub(1 + slots) {
                None => bits.get(register - 1),
                Some(index) => bits.get(derived + index),
            },
            Self::Slots(bits) => register <= slots && bits.get(register - 1),
        }
    }

    /// Write the block's `len` slots to `bits` from `at`.
    fn store(&self, bits: &mut Bits, at: usize, len: usize) {
        match self {
            Self::Registers(registers) => bits.load(at, &registers[1..1 + len]),
            Self::Program { bits: made, .. } | Self::Slots(made) => bits.copy(at, made, 0, len),
        }
    }
}

#[cfg(feature = "multicore")]
#[inline]
fn write_operand_word(operands: &mut Operands, pair: usize, bits: u64) {
    let (at, shift) = (pair / Operands::PAIRS, 2 * (pair % Operands::PAIRS));
    operands.words[at] |= bits << shift;
    if shift != 0 && bits >> (u64::BITS as usize - shift) != 0 {
        operands.words[at + 1] |= bits >> (u64::BITS as usize - shift);
    }
}

/// Product operands recorded by a packed batch of contiguous lanes, kept in
/// `(step -> lane)` order so neither evaluation nor placement transposes them.
#[cfg(feature = "multicore")]
struct PackedPairs {
    base: usize,
    first_lane: usize,
    stride: usize,
    lanes: usize,
    steps: Vec<[u64; 2]>,
}

#[cfg(feature = "multicore")]
enum JobPairs {
    Single(Pairs),
    Packed(PackedPairs),
}

/// Block outputs waiting to be copied into the circuit's packed `Bits`,
/// allowing operand placement to start immediately after the job DAG finishes.
#[cfg(feature = "multicore")]
pub(crate) struct PendingBits {
    bits: Bits,
    blocks: Vec<(usize, usize, Made)>,
}

#[cfg(feature = "multicore")]
impl PendingBits {
    pub(in crate::circuit::binary_circuit) fn into_bits(mut self) -> Bits {
        for (start, len, made) in self.blocks {
            made.store(&mut self.bits, start, len);
        }
        self.bits
    }
}

/// Unevaluated product-operand placement returned by parallel binary
/// evaluation so the prover can overlap placement with witness packing and
/// commitment.
#[cfg(feature = "multicore")]
pub(crate) struct PendingOperands {
    pairs: Vec<JobPairs>,
    len: usize,
}

#[cfg(feature = "multicore")]
impl PendingOperands {
    pub(crate) fn place(self) -> Operands {
        Pairs::place_all(&self.pairs, self.len)
    }
}

/// The evaluation of a circuit's blocks as jobs on all workers.
#[cfg(feature = "multicore")]
struct Evaluation<'a> {
    plan: &'a Plan,
    // The witness with only the inputs set.
    bits: &'a Bits,
    words: &'a [Option<Arc<Words>>],
    schedule: &'a super::witness_batches::Jobs,
    // How many jobs each job still waits for.
    waits: Vec<core::sync::atomic::AtomicU32>,
    // What is made of each block, and the operands of each job.
    made: Vec<OnceLock<Made>>,
    pairs: Vec<OnceLock<Vec<JobPairs>>>,
}

#[cfg(feature = "multicore")]
impl<'a> Evaluation<'a> {
    /// Run `job` on a worker, and then start the jobs that waited for it
    /// alone.
    fn start<'scope>(&'scope self, scope: &maybe_rayon::Scope<'scope>, job: usize) {
        use core::sync::atomic::Ordering;
        scope.spawn(move |scope| {
            self.run(job);
            for &next in self.schedule.waiters(job) {
                if self.waits[next as usize].fetch_sub(1, Ordering::AcqRel) == 1 {
                    self.start(scope, next as usize);
                }
            }
        });
    }

    fn run(&self, job: usize) {
        let blocks = self.schedule.blocks(job);
        let pairs = match blocks {
            &[block] => {
                let raw = match &self.words[block] {
                    Some(words) => self.words(block, words),
                    None => self.steps(block),
                };
                raw.into_iter().map(|p| JobPairs::Single(p.end())).collect()
            }
            _ => self.packed(blocks),
        };
        let set = self.pairs[job].set(pairs);
        assert!(set.is_ok(), "a job runs once");
    }

    fn keep(&self, block: usize, made: Made) {
        let set = self.made[block].set(made);
        assert!(set.is_ok(), "a block is in one job");
    }

    #[inline]
    fn import(&self, (owner, register): (u32, u32)) -> bool {
        let (owner, register) = (owner as usize, register as usize);
        let made = self.made[owner].get().expect("the job waited for it");
        made.register(register, self.plan.blocks[owner].slots.len())
    }

    /// A witness slot outside the block `i`, which is before it.
    fn slot(&self, i: usize, slot: usize) -> bool {
        match self.plan.owner(i, slot) {
            Some(owner) => {
                let made = self.made[owner].get().expect("the job waited for it");
                let block = &self.plan.blocks[owner];
                made.register(1 + slot - block.slots.start, block.slots.len())
            }
            None => self.bits.get(slot),
        }
    }

    /// A block with the program of `words`, as `evaluate_blocks` runs it.
    fn words(&self, i: usize, words: &Words) -> Vec<Pairs> {
        let block = &self.plan.blocks[i];
        let at = self.plan.position(i);
        let slots = block.slots.len();
        let outside = slots + block.imports.len();
        let settled = outside + words.outside.len();
        let mut packed = Bits::new(settled + block.derived.len());
        packed.copy(0, self.bits, block.slots.start, slots);
        for (place, &import) in words.imports.iter().zip(&block.imports) {
            packed.set(slots + *place as usize, self.import(import));
        }
        for (index, &slot) in words.outside.iter().enumerate() {
            packed.set(outside + index, self.slot(i, slot as usize));
        }
        let mut products = Pairs::new(at.product, at.lane, at.width);
        words
            .program
            .run(&words.additions, settled, &mut packed, |pair| {
                products.push(pair)
            });
        let first = settled + block.derived.len() - words.tail.len();
        for (index, (constant, form)) in words.tail.iter().enumerate() {
            let value = form
                .iter()
                .fold(*constant, |sum, &bit| sum ^ packed.get(bit as usize));
            packed.set(first + index, value);
        }
        let made = Made::Program {
            bits: packed,
            derived: settled,
        };
        self.keep(i, made);
        vec![products]
    }

    /// A block without a program and without a word addition, a step at a
    /// time.
    fn steps(&self, i: usize) -> Vec<Pairs> {
        let block = &self.plan.blocks[i];
        let at = self.plan.position(i);
        let base = 1 + block.slots.len();
        let mut work = Vec::with_capacity(block.work_len());
        work.resize(block.imports_start(), false);
        work[0] = true;
        self.bits
            .store_over_zeros(block.slots.start, &mut work[1..base]);
        work.extend(block.imports.iter().map(|&import| self.import(import)));
        let mut products = Pairs::new(at.product, at.lane, at.width);
        let mut temporaries = Pairs::new(self.plan.products + at.hidden, at.lane, at.width);
        let mut register = base;
        // Each kind of step keeps its own pairs, so that the words they are
        // gathered in stay in registers.
        with_steps!(block.shape, |steps| for step in steps {
            match step {
                Step::Derived { form, factors } => {
                    let mut value = xor(form, &work);
                    if let Some(factors) = factors {
                        let [a, b] = factors.map(|form| xor(form, &work));
                        temporaries.push([a, b]);
                        value ^= a & b;
                    }
                    work[register] = value;
                    register += 1;
                }
                Step::Gate {
                    output,
                    form,
                    factors,
                } => {
                    let mut value = xor(form, &work);
                    if let Some(factors) = factors {
                        let [a, b] = factors.map(|form| xor(form, &work));
                        products.push([a, b]);
                        value ^= a & b;
                    }
                    work[output as usize] = value;
                }
            }
        });
        work.truncate(block.imports_start());
        self.keep(i, Made::Registers(work));
        vec![products, temporaries]
    }

    /// Independent blocks of one shape, as `evaluate_packed_batch` runs
    /// them.
    fn packed(&self, batch: &[usize]) -> Vec<JobPairs> {
        let plan = self.plan;
        let block = &plan.blocks[batch[0]];
        let slots = block.slots.len();
        let base = 1 + slots;
        let side = batch.len().next_power_of_two();
        let mut rows = [0; LANES];
        let mut work = vec![0; block.work_len()];
        work[0] = u64::MAX;
        for (i, registers) in work[1..base].chunks_mut(side).enumerate() {
            let start = i * side;
            for (row, &block) in rows.iter_mut().zip(batch) {
                *row = (self.bits).window(plan.blocks[block].slots.start + start, registers.len());
            }
            rows[batch.len()..side].fill(0);
            transpose(&mut rows[..side]);
            registers.copy_from_slice(&rows[..registers.len()]);
        }
        let imports = &mut work[block.imports_start()..];
        for (lane, &i) in batch.iter().enumerate() {
            for (output, &import) in imports.iter_mut().zip(&plan.blocks[i].imports) {
                *output |= u64::from(self.import(import)) << lane;
            }
        }
        // The products of the gates, and the temporary ones.
        // The operands of the products of the gates, and of the temporary
        // ones: for each step the left ones, a bit for each block, and the
        // right ones.
        let mut operands = [Vec::new(), Vec::new()];
        let mut register = base;
        with_steps!(block.shape, |steps| for step in steps {
            let (output, form, factors, kind) = match step {
                Step::Derived { form, factors } => {
                    register += 1;
                    (register - 1, form, factors, 1)
                }
                Step::Gate {
                    output,
                    form,
                    factors,
                } => (output as usize, form, factors, 0),
            };
            let mut value = xor(form, &work);
            if let Some(factors) = factors {
                let [left, right] = factors.map(|form| xor(form, &work));
                operands[kind].push([left, right]);
                value ^= left & right;
            }
            work[output] = value;
        });
        let mut made: Vec<_> = batch.iter().map(|_| Bits::new(slots)).collect();
        let lanes = u64::MAX >> (LANES - side);
        for (i, registers) in work[1..base].chunks(side).enumerate() {
            let start = i * side;
            for (row, &value) in rows.iter_mut().zip(registers) {
                *row = value & lanes;
            }
            rows[registers.len()..side].fill(0);
            transpose(&mut rows[..side]);
            for (&row, slots) in rows.iter().zip(&mut made) {
                slots.write(start, registers.len(), row);
            }
        }
        for (&i, slots) in batch.iter().zip(made) {
            self.keep(i, Made::Slots(slots));
        }
        // Contiguous lanes of one group are already in `(step -> lane)` order,
        // so keep them directly and skip transposing into `Pairs` and back.
        let first = plan.position(batch[0]);
        let contiguous = batch.iter().enumerate().all(|(lane, &i)| {
            let at = plan.position(i);
            at.product == first.product
                && at.hidden == first.hidden
                && at.width == first.width
                && at.lane == first.lane + lane
        });
        if contiguous {
            let mut pairs = Vec::with_capacity(2);
            for (kind, steps) in operands.into_iter().enumerate() {
                if !steps.is_empty() {
                    pairs.push(JobPairs::Packed(PackedPairs {
                        base: [first.product, plan.products + first.hidden][kind],
                        first_lane: first.lane,
                        stride: first.width,
                        lanes: batch.len(),
                        steps,
                    }));
                }
            }
            return pairs;
        }
        // Fallback for non-contiguous batches: turn the steps into per-block pairs.
        let mut pairs = Vec::with_capacity(2 * batch.len());
        for (kind, steps) in operands.iter().enumerate() {
            let first = pairs.len();
            pairs.extend(batch.iter().map(|&i| {
                let at = plan.position(i);
                Pairs::new(
                    [at.product, plan.products + at.hidden][kind],
                    at.lane,
                    at.width,
                )
            }));
            for steps in steps.chunks(LANES) {
                let mut sides = [[0; LANES]; 2];
                for (step, pair) in steps.iter().enumerate() {
                    (sides[0][step], sides[1][step]) = (pair[0], pair[1]);
                }
                sides.iter_mut().for_each(|side| transpose(side));
                for (lane, pairs) in pairs[first..].iter_mut().enumerate() {
                    pairs.push_words([sides[0][lane], sides[1][lane]], steps.len());
                }
            }
        }
        pairs
            .into_iter()
            .map(|p| JobPairs::Single(p.end()))
            .collect()
    }
}

/// Run a word addition between two steps of the block whose slots are
/// `work`, the first of them slot `start` of the circuit. Those before
/// `stored` are in `bits` already. Returns the slots that are there now.
#[cold]
#[inline(never)]
fn add_between_steps(
    addition: &Addition,
    bits: &mut Bits,
    slots: usize,
    work: &mut [bool],
    start: usize,
    stored: usize,
) -> usize {
    let output = addition.output as usize;
    let end = addition.carry() + addition.carry_width;
    bits.load(stored, &work[stored - start..output - start]);
    addition.evaluate_packed(bits, slots);
    bits.store(output, &mut work[output - start..end - start]);
    end
}

/// The value of a form over the block's registers.
#[inline]
fn xor<T: Copy + Into<u32>, V: Copy + Default + core::ops::BitXor<Output = V>>(
    form: &[T],
    work: &[V],
) -> V {
    form.iter().fold(V::default(), |sum, &register| {
        sum ^ work[register.into() as usize]
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_batches_preserve_witness_and_product_order() {
        for chains in [17, 35, 67] {
            let mut builder = BinaryCircuitBuilder::new().require_aligned_projection();
            let a: [_; 32] = core::array::from_fn(|_| builder.input().unwrap());
            let b: [_; 32] = core::array::from_fn(|_| builder.input().unwrap());
            let [seed, ..] = builder.add_words(&[&a, &b]).unwrap();
            let mut outputs = Vec::new();
            for _ in 0..chains {
                let mut value = seed.clone();
                // Each chain has two dependent copies of the same block.
                // Batches must bring together nonconsecutive blocks.
                for _ in 0..2 {
                    builder.projection_boundary();
                    for _ in 0..65 {
                        let a = builder.input().unwrap();
                        let b = builder.input().unwrap();
                        let temporary = builder.transient(a.clone(), [value.clone(), b]).unwrap();
                        value = builder.assign(value, Some([a, temporary])).unwrap();
                    }
                }
                outputs.push(value);
            }
            builder.projection_boundary();
            for value in outputs {
                builder.assign(value, None).unwrap();
            }
            let circuit = builder.build().unwrap();
            let plan = circuit.projection.as_ref().unwrap();
            let batches = plan.witness_batches(&circuit.additions).unwrap();
            assert!(batches.first > 0);
            assert!(batches.batches().any(
                |batch| batch.len() >= 8 && batch.windows(2).any(|pair| pair[1] > pair[0] + 1)
            ));

            let mut state = 0x1234_5678_89ab_cdefu64;
            for _ in 0..4 {
                let inputs: Vec<_> = (0..circuit.input_count())
                    .map(|_| {
                        state ^= state << 13;
                        state ^= state >> 7;
                        state ^= state << 17;
                        state & 1 != 0
                    })
                    .collect();
                let mut actual = circuit.input_bits(&inputs).unwrap();
                let mut expected = actual.clone();
                let expected_operands = plan.evaluate_blocks(&circuit, &mut expected, &[]);
                let actual_operands =
                    plan.evaluate_blocks(&circuit, &mut actual, plan.words(&circuit.additions));
                assert_eq!(actual.unpack(circuit.bits), expected.unpack(circuit.bits));
                assert_eq!(actual_operands, expected_operands);
                // The jobs give the same on all workers, with blocks packed in them too.
                #[cfg(feature = "multicore")]
                {
                    let words = plan.words(&circuit.additions);
                    let jobs = plan.witness_jobs(&circuit.additions, words).unwrap();
                    assert!((0..jobs.jobs()).any(|job| jobs.blocks(job).len() >= 8));
                    let mut made = circuit.input_bits(&inputs).unwrap();
                    let made_operands = plan.evaluate_jobs(&mut made, words, jobs);
                    assert_eq!(made.unpack(circuit.bits), expected.unpack(circuit.bits));
                    assert_eq!(made_operands, expected_operands);
                }
            }
        }
    }

    /// Pairs are placed as `Operands::set` places them one by one, whatever
    /// the pieces: for a block alone, and for the blocks of a group, whether
    /// or not every lane has a block.
    #[cfg(feature = "multicore")]
    #[test]
    fn pairs_are_placed_as_they_are_set_one_by_one() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        // The stride of each group, its lanes with a block, and the
        // products of a block.
        let groups: [(usize, &[usize], usize); 7] = [
            (1, &[0], 300),
            (1, &[0], 64),
            (8, &[0, 1, 2, 3, 4, 5, 6, 7], 130),
            (16, &[1, 2, 15], 70),
            (3, &[0, 2], 201),
            (64, &[0, 31, 32, 63], 65),
            (130, &[0, 63, 64, 100, 129], 129),
        ];
        let mut set = Operands::zeros(1 << 17);
        let mut pairs = Vec::new();
        // Start off the boundary of a word.
        let mut base = 5;
        for (stride, lanes, len) in groups {
            for &lane in lanes {
                let mut block = Pairs::new(base, lane, stride);
                for product in 0..len {
                    let pair = [next() & 1 != 0, next() & 1 != 0];
                    block.push(pair);
                    set.set(base + lane + product * stride, pair);
                }
                pairs.push(block.end());
            }
            base += stride * len + 7;
        }
        assert!(base < set.len);
        for piece in [1, 2, 64] {
            let placed = Pairs::place_by(&pairs, set.len, piece);
            assert_eq!(placed, set, "pieces of {piece}");
        }
    }

    /// Independent single-block chains share one wave and contiguous lanes,
    /// exercising `JobPairs::Packed` across `lanes <= 32`, `lanes > 32`, and
    /// multi-batch `first_lane = 64`.
    #[cfg(feature = "multicore")]
    #[test]
    fn contiguous_packed_batches_preserve_witness_and_operands() {
        for chains in [17, 35, 67, 130] {
            let mut builder = BinaryCircuitBuilder::new().require_aligned_projection();
            let seed = builder.input().unwrap();
            let mut outputs = Vec::new();
            for _ in 0..chains {
                let mut value = seed.clone();
                builder.projection_boundary();
                for _ in 0..65 {
                    let a = builder.input().unwrap();
                    let b = builder.input().unwrap();
                    let temporary = builder.transient(a.clone(), [value.clone(), b]).unwrap();
                    value = builder.assign(value, Some([a, temporary])).unwrap();
                }
                outputs.push(value);
            }
            builder.projection_boundary();
            for value in outputs {
                builder.assign(value, None).unwrap();
            }
            let circuit = builder.build().unwrap();
            let plan = circuit.projection.as_ref().unwrap();
            let words = plan.words(&circuit.additions);
            let jobs = plan.witness_jobs(&circuit.additions, words).unwrap();
            let mut state = 0x55aa_1234_9876_fedcu64 ^ chains as u64;
            for _ in 0..3 {
                let inputs: Vec<_> = (0..circuit.input_count())
                    .map(|_| {
                        state ^= state << 13;
                        state ^= state >> 7;
                        state ^= state << 17;
                        state & 1 != 0
                    })
                    .collect();
                let mut expected = circuit.input_bits(&inputs).unwrap();
                let expected_operands = plan.evaluate_blocks(&circuit, &mut expected, &[]);
                let input = circuit.input_bits(&inputs).unwrap();
                let (pending_bits, pending_ops) = plan.evaluate_jobs_deferred(input, words, jobs);
                assert!(
                    pending_ops
                        .pairs
                        .iter()
                        .any(|item| matches!(item, JobPairs::Packed(_))),
                    "chains={chains} must exercise JobPairs::Packed"
                );
                if chains >= 128 {
                    assert!(
                        pending_ops.pairs.iter().any(|item| matches!(
                            item,
                            JobPairs::Packed(p) if p.first_lane == LANES
                        )),
                        "chains={chains} must exercise a second packed batch at first_lane=64"
                    );
                }
                let actual = pending_bits.into_bits();
                let actual_operands = pending_ops.place();
                assert_eq!(actual.unpack(circuit.bits), expected.unpack(circuit.bits));
                assert_eq!(actual_operands, expected_operands);
            }
        }
    }

    /// `Pairs::place_all` matches `Operands::set` when mixing `JobPairs::Single`
    /// and `JobPairs::Packed` at unaligned offsets, `lanes > 32`, and with
    /// nonzero garbage bits in inactive lanes `>= packed.lanes`.
    #[cfg(feature = "multicore")]
    #[test]
    fn place_all_mixes_single_and_packed_with_unaligned_bases_and_lane_masking() {
        let mut state = 0x1357_9bdf_2468_ace0u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut expected = Operands::zeros(1 << 17);
        let mut items = Vec::new();
        let mut base = 5;

        // Single-block group at an unaligned base.
        for lane in [0, 3, 7] {
            let stride = 8;
            let mut block = Pairs::new(base, lane, stride);
            for step in 0..75 {
                let pair = [next() & 1 != 0, next() & 1 != 0];
                block.push(pair);
                expected.set(base + lane + step * stride, pair);
            }
            items.push(JobPairs::Single(block.end()));
        }
        base += 8 * 75 + 11;

        // Packed batches covering lanes <= 32, lanes > 32, full 64 lanes,
        // unaligned `base + first_lane`, and a second batch at `first_lane = 64`.
        for (first_lane, stride, lanes, num_steps, advance) in [
            (0, 19, 19, 40, true),
            (13, 64, 45, 53, true),
            (0, 72, 64, 37, false),
            (64, 72, 8, 37, true),
        ] {
            let mask = u64::MAX >> (LANES - lanes);
            let mut steps = Vec::with_capacity(num_steps);
            for step in 0..num_steps {
                let raw_left = next();
                let raw_right = next();
                // Deliberately populate inactive high lanes with 1s to verify masking.
                let left = raw_left | !mask;
                let right = raw_right | !mask;
                steps.push([left, right]);
                for lane in 0..lanes {
                    expected.set(
                        base + step * stride + first_lane + lane,
                        [(raw_left >> lane) & 1 != 0, (raw_right >> lane) & 1 != 0],
                    );
                }
            }
            items.push(JobPairs::Packed(PackedPairs {
                base,
                first_lane,
                stride,
                lanes,
                steps,
            }));
            if advance {
                base += stride * num_steps + 9;
            }
        }
        assert!(base < expected.len);
        let placed = Pairs::place_all(&items, expected.len);
        assert_eq!(placed, expected);
    }

    /// The digest reads the words of a shape least significant byte first,
    /// whether or not they are read where they are stored.
    #[test]
    fn stored_words_are_read_least_significant_byte_first() {
        let narrow = [0x0102_u16, 0xfffe, 0, 0x8000];
        assert_eq!(
            &*stored_bytes(&narrow),
            &[0x02, 0x01, 0xfe, 0xff, 0, 0, 0, 0x80][..]
        );
        let wide = [0x0102_0304_u32, 0xffff_fffe];
        assert_eq!(
            &*stored_bytes(&wide),
            &[0x04, 0x03, 0x02, 0x01, 0xfe, 0xff, 0xff, 0xff][..]
        );
        assert!(stored_bytes(&[0_u16; 0]).is_empty());
    }

    /// The hash of the tables reads every byte and the number of bytes.
    #[test]
    fn the_hash_of_words_reads_every_byte() {
        let bytes: Vec<u8> = (0..200u32).map(|i| (i * 37 + 11) as u8).collect();
        let mut seen = std::collections::HashSet::new();
        // Every length up to a few rows of the four sums, with its tail.
        for len in 0..=bytes.len() {
            assert!(seen.insert(hash_words(&bytes[..len])), "length {len}");
        }
        for at in 0..bytes.len() {
            let mut changed = bytes.clone();
            changed[at] ^= 1;
            assert!(seen.insert(hash_words(&changed)), "byte {at}");
        }
        assert_eq!(hash_words(&bytes), hash_words(&bytes.clone()));
    }

    /// Equal steps make equal shapes with equal hashes, and the width of
    /// the words is part of a shape.
    #[test]
    fn shapes_of_equal_steps_are_equal() {
        use core::hash::{BuildHasher, BuildHasherDefault};
        let hash = |shape: &Shape| {
            BuildHasherDefault::<std::collections::hash_map::DefaultHasher>::default()
                .hash_one(shape)
        };
        let steps = [6_u16, 1, 2, 3, 9, 0, 4];
        let short = Shape::of([3, 2, 1], steps.to_vec());
        let again = Shape::of([3, 2, 1], steps.to_vec());
        assert_eq!(short, again);
        assert_eq!(hash(&short), hash(&again));
        assert_eq!(u16::steps(&short), &steps);
        let mut long: Vec<u32> = steps.iter().map(|&word| word.into()).collect();
        long[2] = 1 << 16;
        let long = Shape::of([3, 2, 1], long);
        assert_ne!(short, long);
        assert_eq!(u32::steps(&long)[2], 1 << 16);
        assert_ne!(short, Shape::of([3, 2, 2], steps.to_vec()));
    }
}
