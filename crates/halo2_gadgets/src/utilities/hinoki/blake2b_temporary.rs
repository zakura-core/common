//! BLAKE2 with alternating temporary carries for the Hinoki binary circuit.
//!
//! The digest is the same as for the ordinary layout. The circuit key changes.
//! Inputs are least-significant bit first within each byte. Use a single builder
//! for the prefix and all suffixes, and discard the builder on error.

use super::{
    BLOCK_WORDS, COUNTER_WORD, CompressionLayout, DIGEST_WORDS, State, Word, compress,
    constant_word, hash_blocks, initial_state, initial_state_s,
};
use hinoki::{BinaryCircuitBuilder, BinaryWire};

/// The bytes of a terminal block where a literal zero bit may stay a
/// constant: a bit for each byte of the block, from the lowest.
type FixedZeroBytes = u64;

/// Whether `bit` of a terminal block is a literal that stays a constant.
fn stays_constant(fixed_zero_bytes: FixedZeroBytes, bit: usize, literal: Option<bool>) -> bool {
    literal == Some(false) && fixed_zero_bytes.checked_shr((bit / 8) as u32).unwrap_or(0) & 1 != 0
}

#[derive(Clone, Copy)]
pub(super) enum Block {
    Full,
    Terminal {
        minimum_words: usize,
        output_bits: usize,
        fixed_zero_bytes: FixedZeroBytes,
        /// The table of the builder's shared slots that holds the literal
        /// bits of the terminal blocks of one prefix: a slot for each place
        /// in the block or the counter and each value.
        ///
        /// A literal is part of the circuit, so which blocks share a slot
        /// depends on the circuit alone. A wire that is not a literal never
        /// goes there, whatever value it takes in a witness.
        literals: usize,
    },
}

impl Block {
    pub(super) fn prepare<const W: usize>(
        self,
        circuit: &mut BinaryCircuitBuilder,
        block: &mut [Word<W>; BLOCK_WORDS],
        state: &mut [Word<W>; BLOCK_WORDS],
        h: &mut State<W>,
        input_bits: usize,
    ) -> Result<usize, &'static str> {
        circuit.projection_boundary();
        // Use the same width for repeated inputs. Only whole words beyond
        // the actual message can be omitted from the mixing step.
        let minimum = match self {
            Self::Terminal { minimum_words, .. } => minimum_words,
            Self::Full if W == 32 => BLOCK_WORDS - 1,
            Self::Full => BLOCK_WORDS,
        };
        let words = input_bits.div_ceil(W).max(minimum);
        // The terminal blocks of a prefix share the slot of a literal bit. The
        // places of the counter bits follow those of the block.
        let literals = match self {
            Self::Terminal { literals, .. } => Some(literals),
            Self::Full => None,
        };
        let counter_places = BLOCK_WORDS * W;
        for (i, bit) in block[..words].iter_mut().flatten().enumerate() {
            let literal = bit.constant_value();
            if let Self::Terminal {
                fixed_zero_bytes, ..
            } = self
                && stays_constant(fixed_zero_bytes, i, literal)
            {
                continue;
            }
            if let (Some(literals), Some(value)) = (literals, literal) {
                *bit = circuit.shared_slot(literals, i, value)?;
            } else if circuit.wire_index(bit).is_err() {
                *bit = circuit.assign(core::mem::take(bit), None)?;
            }
        }
        // Expose only the low 16 counter bits to the repeated layout.
        // The higher bits and the terminal flag stay literal constants.
        for (i, word) in [(COUNTER_WORD, 16), (6, W)] {
            if i == 6 && matches!(self, Self::Terminal { .. }) {
                continue;
            }
            for (place, bit) in state[DIGEST_WORDS + i][..word].iter_mut().enumerate() {
                *bit = match (literals, bit.constant_value()) {
                    (Some(literals), Some(value)) if i == COUNTER_WORD => {
                        circuit.shared_slot(literals, counter_places + place, value)?
                    }
                    _ => circuit.assign(core::mem::take(bit), None)?,
                };
            }
        }
        for (word, input) in h.iter_mut().zip(state) {
            for bit in &mut *word {
                if circuit.wire_index(bit).is_err() {
                    *bit = circuit.assign(core::mem::take(bit), None)?;
                }
            }
            *input = word.clone();
        }
        circuit.projection_boundary();
        Ok(words)
    }

    /// How many of the `all` digest bits to commit.
    pub(super) fn committed_bits(self, all: usize) -> usize {
        match self {
            Self::Full => all,
            Self::Terminal { output_bits, .. } => output_bits,
        }
    }
}

const FULL: CompressionLayout<'static> = CompressionLayout::Temporary(Block::Full);

/// The wires of a chaining value, a word after another.
fn state_of<const W: usize>(wires: &[BinaryWire]) -> Option<State<W>> {
    let (words, []) = wires.as_chunks::<W>() else {
        return None;
    };
    let words: &State<W> = words.try_into().ok()?;
    Some(words.clone())
}

/// Hash a byte-aligned message with personalized BLAKE2b-512.
/// Returns an error for partial bytes, foreign wires or a full builder.
pub fn hash(
    circuit: &mut BinaryCircuitBuilder,
    personalization: &[u8; 16],
    message: &[BinaryWire],
) -> Result<Vec<BinaryWire>, &'static str> {
    let h =
        initial_state(personalization, super::super::FULL_DIGEST_BYTES).map(constant_word::<64>);
    Ok(hash_blocks(circuit, h, 0, message, FULL)?
        .into_iter()
        .flatten()
        .collect())
}

/// Hash a byte-aligned message with personalized BLAKE2s-256.
/// Returns an error for partial bytes, foreign wires or a full builder.
pub fn hash_256s(
    circuit: &mut BinaryCircuitBuilder,
    personalization: &[u8; 8],
    message: &[BinaryWire],
) -> Result<Vec<BinaryWire>, &'static str> {
    Ok(
        hash_blocks(circuit, initial_state_s(personalization), 0, message, FULL)?
            .into_iter()
            .flatten()
            .collect(),
    )
}

/// Chaining state after one non-final, zero-padded block of ordinary message data.
#[derive(Debug)]
pub struct Prefix<const W: usize>(State<W>, usize);

impl<const W: usize> Prefix<W> {
    fn new(
        circuit: &mut BinaryCircuitBuilder,
        mut h: State<W>,
        data: &[BinaryWire],
    ) -> Result<Self, &'static str> {
        if data.len() > BLOCK_WORDS * W || !data.len().is_multiple_of(8) {
            return Err("expected at most one block of whole prefix bytes");
        }
        for wire in data {
            circuit.validate(wire)?;
        }
        // Count the zero padding as part of the message.
        compress(circuit, &mut h, data, BLOCK_WORDS * W / 8, false, FULL)?;
        Ok(Self(h, BinaryCircuitBuilder::new_shared_slots()))
    }
}

impl Prefix<64> {
    /// Start unpersonalized BLAKE2b-512 with a prefix padded to 128 bytes.
    /// Rejects oversized or partial bytes, foreign wires and builder errors.
    pub fn blake2b(
        circuit: &mut BinaryCircuitBuilder,
        data: &[BinaryWire],
    ) -> Result<Self, &'static str> {
        Self::new(
            circuit,
            initial_state(&[0; 16], super::super::FULL_DIGEST_BYTES).map(constant_word),
            data,
        )
    }

    /// Finish BLAKE2b-512. Rejects empty or partial-byte suffixes, foreign wires and builder errors.
    pub fn finish(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        suffix: &[BinaryWire],
    ) -> Result<Vec<BinaryWire>, &'static str> {
        if suffix.is_empty() {
            return Err("BLAKE2b requires data after a non-final prefix");
        }
        let block_bits = BLOCK_WORDS * 64;
        if suffix.len() <= 2 * block_bits || !suffix.len().is_multiple_of(8) {
            let h = hash_blocks(circuit, self.0.clone(), super::BLOCK_BYTES, suffix, FULL)?;
            return Ok(h.as_flattened().to_vec());
        }
        // Hashes of as many bytes that differ in their first bytes, as the
        // nodes of a tree do in their addresses, have the same blocks after
        // the first. Those are a run, which the first such hash builds and
        // the others copy.
        if circuit.folds_constants() {
            for wire in suffix {
                circuit.validate(wire)?;
            }
        }
        let (first, rest) = suffix.split_at(block_bits);
        let mut h = self.0.clone();
        let hashed = 2 * super::BLOCK_BYTES;
        compress(circuit, &mut h, first, hashed, false, FULL)?;
        let mut digest = vec![BinaryWire::default(); DIGEST_WORDS * 64];
        let inputs = [h.as_flattened(), rest];
        circuit.repeated_run(&[hashed], &inputs, &mut digest, finish_blocks)?;
        Ok(digest)
    }
}

/// The blocks of a BLAKE2b-512 hash after its first ones, as a run for
/// [`BinaryCircuitBuilder::repeated_run`]: the digest, from the chaining
/// value and the rest of the message. `parameters` holds the bytes hashed
/// before.
fn finish_blocks(
    circuit: &mut BinaryCircuitBuilder,
    parameters: &[usize],
    inputs: &[&[BinaryWire]],
    outputs: &mut [BinaryWire],
) -> Result<(), &'static str> {
    let (&[hashed], &[h, rest]) = (parameters, inputs) else {
        return Err("the rest of a hash takes its chaining value and message");
    };
    let h = state_of::<64>(h).ok_or("a chaining value has eight words")?;
    let h = hash_blocks(circuit, h, hashed, rest, FULL)?;
    for (output, bit) in outputs.iter_mut().zip(h.into_iter().flatten()) {
        *output = bit;
    }
    Ok(())
}

/// A terminal BLAKE2s block of a prefix, as a run for
/// [`BinaryCircuitBuilder::repeated_run`]: the committed bits of the
/// digest, from the chaining value of the prefix and the suffix.
/// `parameters` holds the table of the prefix's literals, the bits to
/// commit, the least words to mix and the bytes where a zero stays a
/// constant.
fn finish_terminal(
    circuit: &mut BinaryCircuitBuilder,
    parameters: &[usize],
    inputs: &[&[BinaryWire]],
    outputs: &mut [BinaryWire],
) -> Result<(), &'static str> {
    let (&[literals, output_bits, minimum_words, low, high], &[h, suffix]) = (parameters, inputs)
    else {
        return Err("a terminal block takes its chaining value and suffix");
    };
    let h = state_of::<32>(h).ok_or("a chaining value has eight words")?;
    let layout = CompressionLayout::Temporary(Block::Terminal {
        minimum_words,
        output_bits,
        fixed_zero_bytes: low as u64 | (high as u64) << 32,
        literals,
    });
    let h = hash_blocks(circuit, h, BLOCK_WORDS * 4, suffix, layout)?;
    for (output, bit) in outputs.iter_mut().zip(h.into_iter().flatten()) {
        *output = bit;
    }
    Ok(())
}

impl Prefix<32> {
    /// Start unpersonalized BLAKE2s-256 with a prefix padded to 64 bytes.
    /// Rejects oversized or partial bytes, foreign wires and builder errors.
    pub fn blake2s(
        circuit: &mut BinaryCircuitBuilder,
        data: &[BinaryWire],
    ) -> Result<Self, &'static str> {
        Self::new(circuit, initial_state_s(&[0; 8]), data)
    }

    /// Finish with one nonempty block. Commit only the first `output_bytes` of
    /// BLAKE2s-256. This does not change the digest length in the parameter block.
    /// `minimum_words` controls padding gates, never the bytes hashed. The
    /// predicate marks byte positions where literal zero bits may stay constants.
    /// Choose both from the public circuit shape, independently of the witness.
    ///
    /// The blocks that finish one prefix share a committed slot for every other
    /// literal bit that they have in the same place with the same value, and for
    /// the low bits of the byte count. A block commits a slot of its own for each
    /// bit that is not a literal.
    ///
    /// Rejects invalid lengths, foreign wires and builder errors.
    pub fn finish(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        suffix: &[BinaryWire],
        output_bytes: usize,
        minimum_words: usize,
        fixed_zero_byte: fn(usize) -> bool,
    ) -> Result<Vec<BinaryWire>, &'static str> {
        if suffix.is_empty()
            || suffix.len() > BLOCK_WORDS * 32
            || minimum_words > BLOCK_WORDS
            || !(1..=32).contains(&output_bytes)
        {
            return Err("invalid terminal BLAKE2s block or digest prefix length");
        }
        let fixed_zero_bytes = fixed_zero_bytes(fixed_zero_byte);
        self.finish_block(
            circuit,
            suffix,
            output_bytes * 8,
            minimum_words,
            fixed_zero_bytes,
        )
    }

    /// [`Self::finish`] for arguments that it has checked.
    fn finish_block(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        suffix: &[BinaryWire],
        output_bits: usize,
        minimum_words: usize,
        fixed_zero_bytes: FixedZeroBytes,
    ) -> Result<Vec<BinaryWire>, &'static str> {
        // The terminal blocks of a prefix differ in their literal bits, as
        // the nodes of a tree do in their addresses. Each literal has a
        // slot, which the block reads as it reads any other wire. So with
        // the slots in place of the literals the blocks that have their
        // other wires in the same places are one run, which the first of
        // them builds and the others copy. A literal that has no slot yet
        // gets it in the block, which is then built.
        let slots = self.slots(circuit, suffix, fixed_zero_bytes);
        let parameters = [
            self.1,
            output_bits,
            minimum_words,
            fixed_zero_bytes as u32 as usize,
            (fixed_zero_bytes >> 32) as usize,
        ];
        let inputs = [self.0.as_flattened(), slots.as_deref().unwrap_or(suffix)];
        let mut digest = vec![BinaryWire::default(); output_bits];
        circuit.repeated_run(&parameters, &inputs, &mut digest, finish_terminal)?;
        Ok(digest)
    }

    /// `suffix` with the slot of each literal bit in its place, if every
    /// one of them has its slot already.
    fn slots(
        &self,
        circuit: &BinaryCircuitBuilder,
        suffix: &[BinaryWire],
        fixed_zero_bytes: FixedZeroBytes,
    ) -> Option<Vec<BinaryWire>> {
        (suffix.iter().enumerate())
            .map(|(i, bit)| match bit.constant_value() {
                Some(value) if !stays_constant(fixed_zero_bytes, i, Some(value)) => {
                    circuit.existing_shared_slot(self.1, i, value)
                }
                _ => Some(bit.clone()),
            })
            .collect()
    }

    /// Route an authentication path one level toward the root, and hash
    /// the level: the digest of [`Self::finish`] for the suffix that is
    /// `address`, then the left child, then the right child.
    ///
    /// The children are `node` and `sibling` in that order, or exchanged if
    /// `direction` is set. They have as many bits as each other. The other
    /// arguments are those of [`Self::finish`], and the gates are the gates
    /// of [`order_children`] in a block of their own and then those of
    /// [`Self::finish`].
    ///
    /// The levels of the paths under one prefix differ in their wires and
    /// in the literal bits of their addresses, which each have a slot that
    /// the blocks of the prefix share. So a level is built once and then
    /// copied whole, whatever its literals are. A level with a literal that
    /// has no slot yet is built, and makes the slot.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid lengths, foreign wires and builder
    /// errors.
    #[allow(clippy::too_many_arguments)]
    pub fn finish_path_level(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        mut address: Vec<BinaryWire>,
        node: &[BinaryWire],
        sibling: &[BinaryWire],
        direction: &BinaryWire,
        output_bytes: usize,
        minimum_words: usize,
        fixed_zero_byte: fn(usize) -> bool,
    ) -> Result<Vec<BinaryWire>, &'static str> {
        if node.is_empty()
            || node.len() != sibling.len()
            || address.len() + 2 * node.len() > BLOCK_WORDS * 32
            || minimum_words > BLOCK_WORDS
            || !(1..=32).contains(&output_bytes)
        {
            return Err("invalid terminal BLAKE2s block or digest prefix length");
        }
        let output_bits = output_bytes * 8;
        let fixed_zero_bytes = fixed_zero_bytes(fixed_zero_byte);
        // With the slot of each literal in its place the level has only
        // wires, and the levels are one run. A literal with no slot yet
        // stays, which makes the level another run, and that one is built.
        for (i, bit) in address.iter_mut().enumerate() {
            if let Some(value) = bit.constant_value()
                && !stays_constant(fixed_zero_bytes, i, Some(value))
                && let Some(slot) = circuit.existing_shared_slot(self.1, i, value)
            {
                *bit = slot;
            }
        }
        let parameters = [
            self.1,
            output_bits,
            minimum_words,
            fixed_zero_bytes as u32 as usize,
            (fixed_zero_bytes >> 32) as usize,
        ];
        let inputs = [
            node,
            sibling,
            core::slice::from_ref(direction),
            &address,
            self.0.as_flattened(),
        ];
        let mut digest = vec![BinaryWire::default(); output_bits];
        circuit.repeated_run(&parameters, &inputs, &mut digest, path_level)?;
        Ok(digest)
    }
}

/// A level of [`Prefix::finish_path_level`], as a run for
/// [`BinaryCircuitBuilder::repeated_run`]: the digest, from a node, its
/// sibling, the direction bit, the address and the chaining value of the
/// prefix. `parameters` are those of [`finish_terminal`].
fn path_level(
    circuit: &mut BinaryCircuitBuilder,
    parameters: &[usize],
    inputs: &[&[BinaryWire]],
    outputs: &mut [BinaryWire],
) -> Result<(), &'static str> {
    let (
        &[literals, output_bits, minimum_words, low, high],
        &[node, sibling, direction, address, h],
    ) = (parameters, inputs)
    else {
        return Err("a level takes a node, its sibling, a direction, an address and a prefix");
    };
    let mut suffix = Vec::with_capacity(address.len() + 2 * node.len());
    suffix.extend_from_slice(address);
    suffix.resize(address.len() + 2 * node.len(), BinaryWire::default());
    let children = &mut suffix[address.len()..];
    circuit.repeated_block(&[], &[node, sibling, direction], children, order_children)?;
    let prefix = Prefix(
        state_of::<32>(h).ok_or("a chaining value has eight words")?,
        literals,
    );
    let fixed_zero_bytes = low as u64 | (high as u64) << 32;
    let digest = prefix.finish_block(
        circuit,
        &suffix,
        output_bits,
        minimum_words,
        fixed_zero_bytes,
    )?;
    for (output, bit) in outputs.iter_mut().zip(digest) {
        *output = bit;
    }
    Ok(())
}

/// The gates that order two children by a direction bit, as a block for
/// [`BinaryCircuitBuilder::repeated_block`]: from a node, its sibling of as
/// many bits and the bit, the left child and then the right. They are the
/// node and the sibling in that order, or exchanged if the bit is set.
///
/// [`Prefix::finish_path_level`] adds this block. It is public for a
/// circuit that builds its blocks ahead, which names each by its function.
///
/// # Errors
///
/// Returns an error for inputs or outputs of other lengths, foreign wires
/// and builder errors.
pub fn order_children(
    circuit: &mut BinaryCircuitBuilder,
    _: &[usize],
    inputs: &[&[BinaryWire]],
    outputs: &mut [BinaryWire],
) -> Result<(), &'static str> {
    let &[node, sibling, [direction]] = inputs else {
        return Err("ordering takes a node, its sibling and a direction");
    };
    if node.len() != sibling.len() || outputs.len() != 2 * node.len() {
        return Err("ordering takes two nodes of one length and gives both");
    }
    let (lefts, rights) = outputs.split_at_mut(node.len());
    for (((node, sibling), left), right) in node.iter().zip(sibling).zip(lefts).zip(rights) {
        let delta = circuit.xor(node, sibling)?;
        // The product toggles the left bit only when the children differ and
        // direction selects the sibling. XOR with their difference gives the other bit.
        *left = circuit.assign(node.clone(), Some([direction.clone(), delta.clone()]))?;
        *right = circuit.assign(circuit.xor(left, &delta)?, None)?;
    }
    Ok(())
}

/// The bytes of a terminal BLAKE2s block that `fixed_zero_byte` marks.
fn fixed_zero_bytes(fixed_zero_byte: fn(usize) -> bool) -> FixedZeroBytes {
    (0..BLOCK_WORDS * 4)
        .filter(|&byte| fixed_zero_byte(byte))
        .fold(0u64, |bytes, byte| bytes | 1 << byte)
}

#[cfg(test)]
mod tests {
    use super::super::message_bits;
    use super::*;

    #[test]
    fn personalized_hashes_match_across_block_boundaries() {
        let data: Vec<u8> = (0..=128).collect();
        for len in [0, 63, 64, 65, 127, 128, 129] {
            let mut circuit = BinaryCircuitBuilder::new().with_constant_folding();
            let inputs: Vec<_> = message_bits(&data[..len]).collect();
            let msg: Vec<_> = inputs.iter().map(|_| circuit.input().unwrap()).collect();
            let s = b"Hinoki\0\0";
            let b = b"Hinoki\0\0\0\0\0\0\0\0\0\0";
            let actual = hash_256s(&mut circuit, s, &msg)
                .unwrap()
                .into_iter()
                .chain(hash(&mut circuit, b, &msg).unwrap());
            let expected = super::super::hash_256s(&mut circuit, s, &msg)
                .unwrap()
                .into_iter()
                .flatten()
                .chain(
                    super::super::hash(&mut circuit, b, &msg)
                        .unwrap()
                        .into_iter()
                        .flatten(),
                );
            let indices: Vec<_> = actual
                .zip(expected)
                .map(|(a, b)| {
                    (
                        circuit.wire_index(&a).unwrap(),
                        circuit.wire_index(&b).unwrap(),
                    )
                })
                .collect();
            assert_eq!(indices.len(), 256 + 512);
            let witness = circuit.build().unwrap().evaluate(&inputs).unwrap();
            assert!(
                indices.iter().all(|&(a, b)| witness[a] == witness[b]),
                "length {len}"
            );
        }
    }

    #[test]
    fn prefixes_count_padding_and_keep_the_full_digest_parameter() {
        let mut circuit = BinaryCircuitBuilder::new().with_constant_folding();
        let inputs: Vec<_> = (0..18).chain(0..40).collect();
        let wires: Vec<_> = message_bits(&inputs)
            .map(|_| circuit.input().unwrap())
            .collect();
        let (seed, suffix) = wires.split_at(18 * 8);
        let short = Prefix::blake2s(&mut circuit, seed).unwrap();
        let long = Prefix::blake2b(&mut circuit, seed).unwrap();
        // Marking bytes as fixed may only skip literal zeros, never inputs.
        let digest = short
            .finish(&mut circuit, suffix, 18, 10, |_| true)
            .unwrap();
        let wide = long.finish(&mut circuit, suffix).unwrap();
        let slots: Vec<_> = digest
            .iter()
            .chain(&wide)
            .map(|w| circuit.wire_index(w).unwrap())
            .collect();
        let bits = circuit
            .build()
            .unwrap()
            .evaluate(&message_bits(&inputs).collect::<Vec<_>>())
            .unwrap();
        // hashlib.blake2s(bytes(range(18)) + bytes(46) + bytes(range(40))).digest()[:18]
        let expected = [
            0x00, 0x73, 0x67, 0x7f, 0x74, 0xe6, 0x96, 0xe4, 0x15, 0x97, 0x24, 0x53, 0x99, 0x7f,
            0xe2, 0x7f, 0xa3, 0xe7,
        ];
        let mut msg = inputs[..18].to_vec();
        msg.resize(128, 0);
        msg.extend_from_slice(&inputs[18..]);
        let native = blake2b_simd::blake2b(&msg);
        assert!(
            slots
                .iter()
                .map(|&i| bits[i])
                .eq(message_bits(&expected).chain(message_bits(native.as_bytes())))
        );
    }

    /// A byte of a suffix: a literal of the circuit, an input, or the sum of two
    /// inputs, which is a wire without a slot.
    #[derive(Clone, Copy)]
    enum Byte {
        Literal(u8),
        Input(u8),
        Sum(u8),
    }
    use Byte::{Input, Literal, Sum};

    /// The first bytes and the padding of these suffixes may stay literal zeros.
    fn fixed_zero(byte: usize) -> bool {
        matches!(byte, 0..=6) || byte >= 58
    }

    /// A 22-byte address, as the one that starts a Bonsai Lite node.
    fn address(layer: Byte, kind: Byte, level: u8) -> Vec<Byte> {
        let mut bytes = vec![layer];
        bytes.extend([Literal(0); 6]);
        bytes.extend((0..7).map(|byte| Input(0x30 + byte)));
        bytes.push(kind);
        // An input can hold a zero where other bytes are literal zeros.
        bytes.extend([Literal(0), Literal(0), Input(0)]);
        bytes.extend([Literal(0), Literal(0), Literal(0), Literal(level)]);
        bytes
    }

    #[test]
    fn terminal_blocks_share_literal_slots_and_match_blake2s() {
        use std::collections::{HashMap, HashSet};

        const SEED_BYTES: usize = 18;
        const BLOCK: usize = BLOCK_WORDS * 4;
        // The prefix, the address, the bytes of nodes that follow it, and the
        // words of the block to mix.
        let calls = [
            (0, address(Literal(0), Literal(2), 1), 18, 10),
            // The same literals again, then other values in the same places.
            (0, address(Literal(0), Literal(2), 1), 18, 10),
            (0, address(Literal(0), Literal(3), 2), 18, 10),
            // A sum that is zero where the calls before had a literal.
            (0, address(Literal(0), Sum(0), 1), 18, 10),
            (0, address(Literal(0), Sum(2), 1), 18, 10),
            // A literal that is not zero in a byte that may stay a constant.
            (0, address(Literal(1), Literal(2), 1), 18, 10),
            (0, address(Literal(1), Literal(2), 3), 18, 10),
            // Another length, which has another byte count.
            (0, address(Literal(0), Literal(2), 1), 36, 15),
            (0, address(Literal(0), Literal(4), 2), 36, 15),
            // One node in the layout of two, with literal padding after it.
            (0, address(Literal(0), Literal(2), 1), 18, 15),
            (0, address(Literal(0), Literal(3), 1), 18, 15),
            // Another prefix shares nothing with the first.
            (1, address(Literal(0), Literal(2), 1), 18, 10),
            (1, address(Literal(0), Literal(2), 1), 36, 15),
            (0, address(Literal(0), Literal(2), 1), 18, 10),
        ];

        let mut circuit = BinaryCircuitBuilder::new().with_constant_folding();
        let mut inputs = Vec::new();
        let mut input = |circuit: &mut BinaryCircuitBuilder, byte: u8| -> Vec<BinaryWire> {
            inputs.extend(message_bits(&[byte]));
            (0..8).map(|_| circuit.input().unwrap()).collect()
        };
        let seeds = [[0x11; SEED_BYTES], [0x22; SEED_BYTES]];
        let prefixes = seeds.map(|seed| {
            let wires: Vec<_> = seed
                .iter()
                .flat_map(|&byte| input(&mut circuit, byte))
                .collect();
            Prefix::blake2s(&mut circuit, &wires).unwrap()
        });

        // Which slots a call should add: one for each literal that its prefix
        // has not had in that place with that value, and one for each sum.
        let mut seen = HashSet::new();
        // The slots of the rest of a call, by the shape of its block.
        let mut rest = HashMap::new();
        let mut added = Vec::new();
        let mut digests = Vec::new();
        for (call, (prefix, address, nodes, words)) in calls.iter().enumerate() {
            let mut suffix = Vec::new();
            let mut wires = Vec::new();
            // Each bit of the block: a literal value, or whether it has a slot.
            let mut bits = Vec::new();
            let payload = (0..*nodes).map(|byte| Input((call * 37 + byte) as u8));
            for byte in address.iter().copied().chain(payload) {
                match byte {
                    Literal(value) => {
                        suffix.push(value);
                        bits.extend(message_bits(&[value]).map(Ok));
                        wires.extend(message_bits(&[value]).map(BinaryWire::constant));
                    }
                    Input(value) => {
                        suffix.push(value);
                        bits.extend([Err(true); 8]);
                        wires.extend(input(&mut circuit, value));
                    }
                    Sum(value) => {
                        suffix.push(value);
                        bits.extend([Err(false); 8]);
                        let left = input(&mut circuit, 0x5a);
                        let right = input(&mut circuit, 0x5a ^ value);
                        wires.extend(
                            left.into_iter()
                                .zip(&right)
                                .map(|(left, right)| left.xor(right).unwrap()),
                        );
                    }
                }
            }
            bits.resize(words * 32, Ok(false));
            let mut new = 0;
            let mut shape = vec![*words];
            for (place, bit) in bits.iter().enumerate() {
                match *bit {
                    Ok(false) if fixed_zero(place / 8) => shape.push(place),
                    Ok(value) => new += usize::from(seen.insert((*prefix, place, value))),
                    Err(slot) => new += usize::from(!slot),
                }
            }
            let count = (BLOCK + suffix.len()) as u16;
            for (place, value) in message_bits(&count.to_le_bytes()).enumerate() {
                new += usize::from(seen.insert((*prefix, BLOCK * 8 + place, value)));
            }

            let before = circuit.bit_count();
            let digest = prefixes[*prefix]
                .finish(&mut circuit, &wires, SEED_BYTES, *words, fixed_zero)
                .unwrap();
            let slots = circuit.bit_count() - before;
            assert_eq!(
                *rest.entry(shape).or_insert(slots - new),
                slots - new,
                "call {call}"
            );
            added.push(new);

            let mut message = seeds[*prefix].to_vec();
            message.resize(BLOCK, 0);
            message.extend(suffix);
            let native = blake2s_simd::blake2s(&message);
            let slots: Vec<_> = digest
                .iter()
                .map(|wire| circuit.wire_index(wire).unwrap())
                .collect();
            digests.push((slots, native.as_bytes()[..SEED_BYTES].to_vec()));
        }
        // The second call adds no slot for a literal. The first call of the
        // other prefix adds as many as the first call of all.
        assert!(added[0] > 16);
        assert_eq!(added[1], 0);
        assert_eq!(added[2], 3);
        assert_eq!(added[3], 8);
        assert_eq!(added[11], added[0]);
        assert_eq!(added[13], 0);

        let witness = circuit.build().unwrap().evaluate(&inputs).unwrap();
        for (call, (slots, native)) in digests.iter().enumerate() {
            assert!(
                slots
                    .iter()
                    .map(|&slot| witness[slot])
                    .eq(message_bits(native)),
                "call {call}"
            );
        }
    }

    /// A level that is routed and hashed at once is the level whose
    /// children are ordered in a block and then hashed with their address:
    /// the same slots, with the same values, whether it is built or copied.
    #[test]
    fn a_path_level_is_its_children_ordered_and_then_hashed() {
        const NODE: usize = 18 * 8;
        let build = |at_once: bool| {
            let mut circuit = BinaryCircuitBuilder::new().with_constant_folding();
            let seed: Vec<_> = (0..NODE).map(|_| circuit.input().unwrap()).collect();
            let prefix = Prefix::blake2s(&mut circuit, &seed).unwrap();
            let mut node: Vec<_> = (0..NODE).map(|_| circuit.input().unwrap()).collect();
            let mut digests = Vec::new();
            // The first two addresses each have a literal that no address
            // before them has, and the others have none.
            for level in [1u8, 2, 1, 3, 2, 3] {
                let direction = circuit.input().unwrap();
                let sibling: Vec<_> = (0..NODE).map(|_| circuit.input().unwrap()).collect();
                let mut address = Vec::new();
                for byte in self::address(Literal(0), Literal(3), level) {
                    match byte {
                        Literal(value) => {
                            address.extend(message_bits(&[value]).map(BinaryWire::constant));
                        }
                        _ => address.extend((0..8).map(|_| circuit.input().unwrap())),
                    }
                }
                node = if at_once {
                    prefix
                        .finish_path_level(
                            &mut circuit,
                            address,
                            &node,
                            &sibling,
                            &direction,
                            18,
                            15,
                            fixed_zero,
                        )
                        .unwrap()
                } else {
                    let mut children = vec![BinaryWire::default(); 2 * NODE];
                    let inputs = [&node[..], &sibling, core::slice::from_ref(&direction)];
                    circuit
                        .repeated_block(&[], &inputs, &mut children, order_children)
                        .unwrap();
                    address.extend(children);
                    prefix
                        .finish(&mut circuit, &address, 18, 15, fixed_zero)
                        .unwrap()
                };
                digests.extend(node.iter().map(|wire| circuit.wire_index(wire).unwrap()));
            }
            let circuit = circuit.build().unwrap();
            let inputs: Vec<_> = (0..circuit.input_count()).map(|i| i % 3 == 0).collect();
            let witness = circuit.evaluate(&inputs).unwrap();
            (digests, circuit.bit_count(), witness)
        };
        assert_eq!(build(false), build(true));
    }

    /// The ordered children are the node and its sibling, or the sibling
    /// and the node if the direction is set.
    #[test]
    fn ordering_keeps_both_children_in_either_direction() {
        let mut circuit = BinaryCircuitBuilder::new().with_constant_folding();
        let [direction, node, sibling] = core::array::from_fn(|_| circuit.input().unwrap());
        let mut children = vec![BinaryWire::default(); 2];
        let inputs = [
            core::slice::from_ref(&node),
            core::slice::from_ref(&sibling),
            core::slice::from_ref(&direction),
        ];
        order_children(&mut circuit, &[], &inputs, &mut children).unwrap();
        assert!(order_children(&mut circuit, &[], &inputs, &mut children[..1]).is_err());
        let slots: Vec<_> = (children.iter())
            .map(|bit| circuit.wire_index(bit).unwrap())
            .collect();
        let circuit = circuit.build().unwrap();
        for i in 0..8 {
            let [swap, a, b] = [1, 2, 4].map(|mask| i & mask != 0);
            let witness = circuit.evaluate(&[swap, a, b]).unwrap();
            let ordered = [witness[slots[0]], witness[slots[1]]];
            assert_eq!(ordered, if swap { [b, a] } else { [a, b] });
        }
    }

    #[test]
    fn reject_invalid_prefixes_and_suffixes() {
        let mut circuit = BinaryCircuitBuilder::new().with_constant_folding();
        let foreign = BinaryCircuitBuilder::new().input().unwrap();
        let byte = vec![foreign; 8];
        assert!(Prefix::blake2b(&mut circuit, &byte).is_err());
        assert!(Prefix::blake2s(&mut circuit, &vec![BinaryWire::default(); 65 * 8]).is_err());
        let prefix = Prefix::blake2s(&mut circuit, &[]).unwrap();
        for (suffix, bytes, words) in [
            (&byte[..0], 18, 10),
            (&byte[..1], 18, 10),
            (&byte[..], 33, 10),
            (&byte[..], 18, 17),
            (&byte[..], 18, 10),
        ] {
            assert!(
                prefix
                    .finish(&mut circuit, suffix, bytes, words, |_| false)
                    .is_err()
            );
        }
    }
}
