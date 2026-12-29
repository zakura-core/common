//! Word additions over a shared bit witness. Each wrapping addition
//! has an integer equation with an explicitly packed overflow.

use super::Wire;
#[cfg(feature = "std")]
use super::{BinaryCircuitBuilder, BinaryWire, Gate, LastForm, repeated_parts};
use alloc::{boxed::Box, vec::Vec};

const WORD32: usize = u32::BITS as usize;
const WORD_WIDTH: usize = u64::BITS as usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Bit {
    Constant(bool),
    Witness { slot: u32, inverted: bool },
}

impl Bit {
    fn encode(self, out: &mut Vec<u8>) {
        match self {
            Self::Constant(value) => out.push(u8::from(value)),
            Self::Witness { slot, inverted } => {
                out.push(2 + u8::from(inverted));
                out.extend_from_slice(&slot.to_le_bytes());
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Addition {
    inputs: Box<[Bit]>,
    pub(crate) width: usize,
    pub(crate) output: u32,
    pub(crate) carry_width: usize,
    pub(crate) before_gate: usize,
}

impl Addition {
    pub(crate) fn inputs(&self) -> impl Iterator<Item = &[Bit]> {
        self.inputs.chunks_exact(self.width)
    }

    pub(crate) fn carry(&self) -> usize {
        self.output as usize + self.width
    }

    /// The same addition before gate `before_gate` of a circuit that holds
    /// slot `i` of this one at `slot(i)`. The output and carry slots stay
    /// adjacent there.
    #[cfg(feature = "std")]
    pub(super) fn moved(&self, before_gate: usize, mut slot: impl FnMut(u32) -> u32) -> Self {
        let inputs = self.inputs.iter().map(|&bit| match bit {
            Bit::Witness { slot: at, inverted } => Bit::Witness {
                slot: slot(at),
                inverted,
            },
            constant => constant,
        });
        Self {
            inputs: inputs.collect(),
            width: self.width,
            output: slot(self.output),
            carry_width: self.carry_width,
            before_gate,
        }
    }

    /// The integer sum of the input words, reading each witness slot with `read`.
    pub(super) fn total(&self, read: impl Fn(usize) -> bool) -> u128 {
        self.inputs().fold(0u128, |total, input| {
            let word = input.iter().enumerate().fold(0u64, |word, (i, bit)| {
                let value = match *bit {
                    Bit::Constant(value) => value,
                    Bit::Witness { slot, inverted } => read(slot as usize) ^ inverted,
                };
                word | (u64::from(value) << i)
            });
            total + u128::from(word)
        })
    }

    /// Write the sum to `bits`, whose first `slots` bits are the witness.
    pub(super) fn evaluate_packed(&self, bits: &mut super::evaluation::Bits, slots: usize) {
        let total = self.total(|slot| {
            assert!(slot < slots);
            bits.get(slot)
        });
        let outputs = self.output as usize..self.carry() + self.carry_width;
        assert!(outputs.end <= slots);
        for (i, at) in outputs.enumerate() {
            bits.set(at, total >> i & 1 != 0);
        }
    }

    pub(super) fn evaluate(&self, witness: &mut [bool]) {
        let total = self.total(|slot| witness[slot]);
        let at = self.output as usize;
        for (i, bit) in witness[at..at + self.width + self.carry_width]
            .iter_mut()
            .enumerate()
        {
            *bit = (total >> i) & 1 != 0;
        }
    }

    /// Append the addition as the key digest reads it.
    pub(super) fn encode(&self, out: &mut Vec<u8>) {
        for x in [
            self.width,
            self.output as usize,
            self.carry_width,
            self.before_gate,
            self.inputs.len(),
        ] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        for &bit in &self.inputs {
            bit.encode(out);
        }
    }
}

/// The sum of a word addition: its value if every operand is constant, or
/// the first slot of the word that holds it.
#[cfg(feature = "std")]
enum WordSum {
    Constant(u64),
    Slots(u32),
}

#[cfg(feature = "std")]
impl BinaryCircuitBuilder {
    /// Select how many two-operand and three-operand additions participating
    /// hash gadgets check as words. The limits control the packed witness
    /// growth from storing word outputs and affine input bits.
    pub fn with_word_additions(mut self, two_operand: usize, three_operand: usize) -> Self {
        self.word_addition_budgets = [two_operand, three_operand];
        self
    }

    /// Spend one word-addition check for this arity if the budget permits.
    pub fn use_word_addition(&mut self, operands: usize) -> bool {
        let remaining = match operands {
            2 => &mut self.word_addition_budgets[0],
            3 => &mut self.word_addition_budgets[1],
            _ => return false,
        };
        if *remaining == 0 {
            return false;
        }
        *remaining -= 1;
        true
    }

    /// Allocate the wrapping sum of two or three 32- or 64-bit words.
    /// The Pallas relation checks the sum and its overflow using the shared
    /// packed witness.
    pub fn add_words<const N: usize>(
        &mut self,
        words: &[&[BinaryWire; N]],
    ) -> Result<[BinaryWire; N], &'static str> {
        Ok(match self.word_sum(words)? {
            WordSum::Constant(sum) => {
                core::array::from_fn(|i| BinaryWire::constant((sum >> i) & 1 != 0))
            }
            WordSum::Slots(output) => core::array::from_fn(|i| self.wire(output + i as u32)),
        })
    }

    /// [`Self::add_words`] of `first` and then of each of `others`, with
    /// the sum written to `first`. A word of some kilobytes is made faster
    /// where it is kept than returned and moved.
    ///
    /// # Errors
    ///
    /// Returns an error, and leaves `first` as it was, where
    /// [`Self::add_words`] returns one.
    pub fn add_words_in_place<const N: usize>(
        &mut self,
        first: &mut [BinaryWire; N],
        others: &[&[BinaryWire; N]],
    ) -> Result<(), &'static str> {
        let sum = match *others {
            [second] => self.word_sum(&[&*first, second]),
            [second, third] => self.word_sum(&[&*first, second, third]),
            _ => Err("unsupported word addition shape"),
        }?;
        match sum {
            WordSum::Constant(sum) => {
                for (i, bit) in first.iter_mut().enumerate() {
                    *bit = BinaryWire::constant((sum >> i) & 1 != 0);
                }
            }
            WordSum::Slots(output) => {
                for (i, bit) in first.iter_mut().enumerate() {
                    bit.set(false, &[Wire::Witness(output + i as u32)], Some(self.owner));
                }
            }
        }
        Ok(())
    }

    /// What [`Self::add_words`] adds for the sum of `words`, and where the
    /// sum is.
    fn word_sum<const N: usize>(
        &mut self,
        words: &[&[BinaryWire; N]],
    ) -> Result<WordSum, &'static str> {
        if !matches!(N, WORD32 | WORD_WIDTH) || !matches!(words.len(), 2 | 3) {
            return Err("unsupported word addition shape");
        }
        for &word in words {
            for bit in word {
                self.validate(bit)?;
            }
        }
        if words
            .iter()
            .all(|word| word.iter().all(|bit| bit.constant_value().is_some()))
        {
            let sum = words.iter().fold(0u64, |sum, word| {
                let value = word.iter().enumerate().fold(0u64, |value, (i, bit)| {
                    value | (u64::from(bit.constant_value().expect("constant operand")) << i)
                });
                sum.wrapping_add(value)
            });
            return Ok(WordSum::Constant(sum));
        }
        let mut inputs = Vec::with_capacity(N * words.len());
        for &word in words {
            // The operands of a word that are committed here are mostly
            // one form at other wires.
            let mut last = LastForm::NONE;
            for wire in word {
                inputs.push(self.word_operand(wire, &mut last)?);
            }
        }
        let carry_width = words.len() - 1;
        let output = self.slot()?;
        for _ in 1..N + carry_width {
            self.slot()?;
        }
        self.circuit.additions.push(Addition {
            inputs: inputs.into_boxed_slice(),
            width: N,
            output,
            carry_width,
            before_gate: self.gate_count(),
        });
        Ok(WordSum::Slots(output))
    }

    /// Commit `wire` as [`Self::add_words`] would commit it as an operand, and
    /// return the committed bit for the caller to keep using.
    ///
    /// A constant or a single slot, possibly inverted, is returned unchanged.
    /// Any other form shares one slot with every operand of the same form,
    /// here and in [`Self::add_words`], so committing it ahead of an addition
    /// adds no bit.
    pub fn commit_word_operand(&mut self, wire: BinaryWire) -> Result<BinaryWire, &'static str> {
        self.validate(&wire)?;
        let mut last = LastForm::NONE;
        Ok(match self.word_operand(&wire, &mut last)? {
            Bit::Witness {
                slot,
                inverted: false,
            } => self.wire(slot),
            _ => wire,
        })
    }

    /// [`Self::commit_word_operand`] for each bit of `word`, the first one
    /// first, in place. The forms of a word are mostly one form at other
    /// wires, and such a form is stored without its fingerprint.
    ///
    /// # Errors
    ///
    /// Returns an error for foreign wires or a full builder.
    pub fn commit_word_operands(&mut self, word: &mut [BinaryWire]) -> Result<(), &'static str> {
        let mut last = LastForm::NONE;
        for bit in word {
            self.validate(bit)?;
            if let Bit::Witness {
                slot,
                inverted: false,
            } = self.word_operand(bit, &mut last)?
            {
                bit.set(false, &[Wire::Witness(slot)], Some(self.owner));
            }
        }
        Ok(())
    }

    /// The bit of a word addition that `wire` is. A form that is not a
    /// constant or a slot is committed to a slot, unless an operand of the
    /// same form was. `last` is the form that was committed before this
    /// one, at other wires.
    fn word_operand(
        &mut self,
        wire: &BinaryWire,
        last: &mut LastForm,
    ) -> Result<Bit, &'static str> {
        let form = &wire.value;
        match form.wires.as_slice() {
            [] => Ok(Bit::Constant(form.constant)),
            &[Wire::Witness(slot)] => Ok(Bit::Witness {
                slot,
                inverted: form.constant,
            }),
            wires => {
                self.word_operand_uses += 1;
                let slot = if let Some(slot) = self.committed_operand(form) {
                    if let Some(log) = &mut self.operand_log {
                        log.found(slot);
                    }
                    slot
                } else {
                    // The gate that `assign` adds for a form with no
                    // product. Its callers have checked the wire.
                    let linear = self.store_wires_like(form.constant, wires, last)?;
                    let slot = self.slot()?;
                    self.push_gate(
                        Gate {
                            output: slot,
                            linear,
                        },
                        None,
                    );
                    self.log_step(repeated_parts::GATE);
                    self.word_operands.insert(form.clone(), slot);
                    if let Some(log) = &mut self.operand_log {
                        log.committed(form.clone(), slot);
                    }
                    slot
                };
                Ok(Bit::Witness {
                    slot,
                    inverted: false,
                })
            }
        }
    }
}
