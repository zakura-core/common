//! Hold a circuit's gates as blocks, with one copy of each repeated block.

use super::super::{
    Affine, AffineBuilder, BinaryCircuit, BinaryCircuitBuilder, Gate, Operands, TemporaryProduct,
    Wire, encode_blocks, encode_form,
};
use super::{Block, Plan};
use crate::transcript::BufferedHasher;
use std::{collections::HashMap, sync::Arc};

/// The gates and definitions of a block over its local registers, in the
/// order that evaluates them. Blocks that differ only in where their
/// registers live share one.
#[derive(Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct Shape {
    pub(super) slots: usize,
    pub(super) derived: usize,
    pub(super) imports: usize,
    code: Code,
}

/// Nearly every block has few enough registers for the short words.
#[derive(Debug, PartialEq, Eq, Hash)]
enum Code {
    Narrow(Box<[u16]>),
    Wide(Box<[u32]>),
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

pub(super) struct Steps<'a, T>(&'a [T]);

impl<'a, T: Copy + Into<u32>> Steps<'a, T> {
    /// Take the next word.
    fn word(&mut self) -> T {
        let (&word, rest) = self.0.split_first().expect("a complete step");
        self.0 = rest;
        word
    }

    /// Take the next `len` registers.
    fn form(&mut self, len: u32) -> &'a [T] {
        let (form, rest) = self.0.split_at(len as usize);
        self.0 = rest;
        form
    }
}

impl<'a, T: Copy + Into<u32>> Iterator for Steps<'a, T> {
    type Item = Step<'a, T>;

    #[inline]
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

/// Append a step whose form and factors are each a length and its registers.
/// Returns `None` if the length does not fit beside the flags.
pub(super) fn push_step(
    code: &mut Vec<u32>,
    output: Option<u32>,
    form: &[u32],
    factors: &[u32],
) -> Option<()> {
    let len = u32::try_from(form.len()).ok()?;
    if len >= 1 << (u32::BITS - FLAGS) {
        return None;
    }
    let product = if factors.is_empty() { 0 } else { PRODUCT };
    let derived = if output.is_none() { DERIVED } else { 0 };
    code.push(len << FLAGS | derived | product);
    code.extend(output);
    code.extend_from_slice(form);
    code.extend_from_slice(factors);
    Some(())
}

impl Shape {
    /// A shape from its register counts and the steps `push_step` wrote.
    pub(super) fn new([slots, derived, imports]: [usize; 3], code: &[u32]) -> Self {
        let narrow: Result<Box<[u16]>, _> = code.iter().map(|&word| word.try_into()).collect();
        Self {
            slots,
            derived,
            imports,
            code: narrow.map_or_else(|_| Code::Wide(code.into()), Code::Narrow),
        }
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

impl Plan {
    /// The circuit wire that a local register other than the constant names.
    fn wire(&self, block: &Block, register: u32) -> Wire {
        let register = register as usize;
        let imports = block.imports_start();
        let (block, register) = if register < imports {
            (block, register)
        } else {
            let (owner, register) = block.imports[register - imports];
            (&self.blocks[owner], register)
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
        hash: &mut BufferedHasher<'_>,
        encode: impl Fn(&Block) -> Vec<u8> + Sync + Send,
    ) {
        let window = 4 * crate::multicore::current_num_threads().max(1);
        for blocks in self.blocks.chunks(window) {
            for bytes in encode_blocks(blocks, 1, |block| encode(&block[0])) {
                hash.update_block(&bytes);
            }
        }
    }

    /// See [`BinaryCircuit::absorb_temporaries`].
    pub(in crate::circuit::binary_circuit) fn absorb_temporaries(
        &self,
        hash: &mut BufferedHasher<'_>,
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
    pub(in crate::circuit::binary_circuit) fn absorb_derived(&self, hash: &mut BufferedHasher<'_>) {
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
    pub(in crate::circuit::binary_circuit) fn absorb_gates(&self, hash: &mut BufferedHasher<'_>) {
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
                        out.extend_from_slice(&through.to_le_bytes());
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

    /// The position in the gate sumcheck of each product's gate, in the order
    /// of the product sumcheck.
    pub(crate) fn product_gates(&self) -> Vec<u32> {
        let mut offsets = HashMap::<_, Vec<u32>>::new();
        let mut gates = vec![0; self.products];
        for (i, block) in self.blocks.iter().enumerate() {
            let at = self.position(i);
            if at.lane != 0 {
                continue;
            }
            let offsets = offsets
                .entry(Arc::as_ptr(&block.shape))
                .or_insert_with(|| block.shape.product_gates());
            for (lanes, &offset) in gates[at.product..].chunks_mut(at.width).zip(&*offsets) {
                let first = at.gate + offset as usize * at.width;
                for (gate, position) in lanes.iter_mut().zip(first..) {
                    *gate = position as u32;
                }
            }
        }
        gates
    }

    /// Evaluate the blocks in construction order from `bits`, which holds the
    /// inputs. The operands are in the order of the sumchecks, with those of
    /// the temporary products after the others.
    pub(in crate::circuit::binary_circuit) fn evaluate(
        &self,
        circuit: &BinaryCircuit,
        bits: &mut [bool],
    ) -> Operands {
        let mut derived = vec![false; self.derived];
        let mut operands = Operands::zeros(self.products + self.temporaries);
        let mut additions = circuit.additions.iter().peekable();
        let mut work = Vec::new();
        for (i, block) in self.blocks.iter().enumerate() {
            let at = self.position(i);
            work.clear();
            work.push(true);
            work.extend_from_slice(&bits[block.slots.clone()]);
            work.resize(block.imports_start(), false);
            work.extend(block.imports.iter().map(|&(owner, register)| {
                let owner = &self.blocks[owner];
                match register.checked_sub(1 + owner.slots.len()) {
                    None => bits[owner.slots.start + register - 1],
                    Some(index) => derived[owner.derived.start + index],
                }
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
                    let output = addition.output as usize;
                    let end = addition.carry() + addition.carry_width;
                    let local = |slot: usize| 1 + slot - block.slots.start;
                    bits[*stored..output].copy_from_slice(&work[local(*stored)..local(output)]);
                    addition.evaluate(bits);
                    work[local(output)..local(end)].copy_from_slice(&bits[output..end]);
                    *stored = end;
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
            bits[stored..block.slots.end]
                .copy_from_slice(&work[1 + stored - block.slots.start..base]);
            derived[block.derived.clone()].copy_from_slice(&work[base..block.imports_start()]);
        }
        operands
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
        let empty = Arc::<Shape>::default();
        for block in &mut self.blocks {
            block.shape = empty.clone();
        }
    }
}

/// The value of a form over the block's registers.
#[inline]
fn xor<T: Copy + Into<u32>>(form: &[T], work: &[bool]) -> bool {
    form.iter()
        .fold(false, |sum, &register| sum ^ work[register.into() as usize])
}
