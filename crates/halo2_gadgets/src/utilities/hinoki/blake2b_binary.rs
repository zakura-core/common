//! Personalized BLAKE2b and BLAKE2s over binary wires, and the binding to BLAKE2b-512 hashes that a
//! lane in capture mode delegates.

use core::array;
use std::collections::BTreeMap;

use halo2_proofs::plonk::Circuit;
use hinoki::{BinaryCircuitBuilder, BinaryWire, CellAddress, CircuitLayout, advice_column_index};
use pasta_curves::pallas;

use crate::utilities::hinoki::binary_arx::{Word, commit_word, constant_word, mix, try_word};

use super::{
    BLAKE2B_ROTATIONS, BLOCK_BYTES, BLOCK_WORDS, BinaryCapture, COUNTER_WORD, DIGEST_WORDS,
    MIX_COLUMNS, NIBBLE_BITS, NIBBLES_PER_BYTE, PERSONALIZATION_BYTES, ROUNDS, SIGMA,
    compression_iv, initial_state,
};

const WORD_BITS: usize = u64::BITS as usize;
const BLOCK_BITS: usize = BLOCK_BYTES * u8::BITS as usize;

/// Hash a byte-aligned message with unkeyed, personalized BLAKE2b-512.
///
/// Input bits are least significant first within each byte. The eight digest
/// words are returned in digest order, with contiguous committed bits in
/// least-significant-first order within each word.
///
/// # Errors
///
/// Returns an error for an incomplete input byte, wires from a different
/// builder, or if the builder reaches its capacity.
pub fn hash(
    circuit: &mut BinaryCircuitBuilder,
    personalization: &[u8; PERSONALIZATION_BYTES],
    message: &[BinaryWire],
) -> Result<[[BinaryWire; WORD_BITS]; DIGEST_WORDS], &'static str> {
    let initial =
        initial_state(personalization, super::FULL_DIGEST_BYTES).map(constant_word::<WORD_BITS>);
    let mut h = hash_blocks(circuit, initial, 0, message, CompressionLayout::Standard)?;
    for word in &mut h {
        *word = commit_word(circuit, word.clone())?;
    }
    Ok(h)
}

/// The byte length selected in the BLAKE2b-288 parameter block.
pub const DIGEST_288_BYTES: usize = 36;

/// Hash a byte-aligned message with personalized BLAKE2b-288.
///
/// Input bits are least significant first within each byte. The nine
/// committed 32-bit words are in digest order, least significant bit first.
/// The output length is part of the initial state, so this differs from
/// taking the first 36 bytes of BLAKE2b-512.
///
/// # Errors
///
/// Returns an error for incomplete bytes, foreign wires or a full builder.
pub fn hash_288(
    circuit: &mut BinaryCircuitBuilder,
    personalization: &[u8; PERSONALIZATION_BYTES],
    message: &[BinaryWire],
) -> Result<[[BinaryWire; 32]; DIGEST_288_BYTES / size_of::<u32>()], &'static str> {
    let initial =
        initial_state(personalization, DIGEST_288_BYTES as u8).map(constant_word::<WORD_BITS>);
    let h = hash_blocks(circuit, initial, 0, message, CompressionLayout::Standard)?;
    let mut digest = array::from_fn(|_| constant_word(0));
    for (i, output) in digest.iter_mut().enumerate() {
        let half = array::from_fn(|bit| h[i / 2][(i % 2) * 32 + bit].clone());
        *output = commit_word(circuit, half)?;
    }
    Ok(digest)
}

/// Hash a byte-aligned message with unkeyed, personalized BLAKE2s-256.
///
/// BLAKE2s uses eight 32-bit digest words and an eight-byte personalization.
/// The output words are in digest order, least-significant bit first.
pub fn hash_256s(
    circuit: &mut BinaryCircuitBuilder,
    personalization: &[u8; 8],
    message: &[BinaryWire],
) -> Result<[[BinaryWire; 32]; 8], &'static str> {
    hash_256s_with_shared_rounds(circuit, personalization, message, 0..0)
}

/// Constrain selected BLAKE2s personalization bits before the compression rounds.
/// This lets the verifier reuse one program across levels of a Recovery path.
/// Bit indices are little-endian within each byte. An empty range keeps the
/// ordinary layout without extra projection boundaries.
///
/// # Errors
///
/// Rejects invalid personalization ranges, incomplete bytes, foreign wires or
/// a full builder.
pub fn hash_256s_with_shared_rounds(
    circuit: &mut BinaryCircuitBuilder,
    personalization: &[u8; 8],
    message: &[BinaryWire],
    varying: core::ops::Range<usize>,
) -> Result<[[BinaryWire; 32]; 8], &'static str> {
    if varying.start > varying.end || varying.end > personalization.len() * u8::BITS as usize {
        return Err("invalid BLAKE2s personalization bit range");
    }
    finish_256s(
        circuit,
        initial_256s(personalization),
        CompressionLayout::Standard,
        message,
        varying,
    )
}

/// The state after a full, non-final block of unkeyed BLAKE2s-256.
/// The prefix is ordinary message data. For a seed, supply its zero padding
/// explicitly. Use the same builder for all suffixes and discard it on error.
#[derive(Debug)]
pub struct Blake2sBlockPrefix([Word<32>; DIGEST_WORDS]);

impl Blake2sBlockPrefix {
    /// Number of bytes in one BLAKE2s block.
    pub const BLOCK_BYTES: usize = BLOCK_WORDS * size_of::<u32>();

    /// Compress one block in the bit order of [`hash_256s`].
    ///
    /// # Errors
    ///
    /// Rejects a prefix other than 64 bytes, foreign wires and builder errors.
    pub fn new(
        circuit: &mut BinaryCircuitBuilder,
        personalization: &[u8; 8],
        block: &[BinaryWire],
    ) -> Result<Self, &'static str> {
        if block.len() != Self::BLOCK_BYTES * u8::BITS as usize {
            return Err("BLAKE2s prefix must be one full block");
        }
        for wire in block {
            circuit.validate(wire)?;
        }
        let mut h = initial_256s(personalization);
        compress_256s(circuit, &mut h, block, Self::BLOCK_BYTES, false, false)?;
        for word in &mut h {
            *word = commit_word(circuit, word.clone())?;
        }
        Ok(Self(h))
    }

    /// Hash the prefix followed by a nonempty suffix. For the prefix alone
    /// use [`hash_256s`] so the first block carries the final flag.
    ///
    /// # Errors
    ///
    /// Rejects empty or partial-byte suffixes, foreign wires and builder errors.
    pub fn hash(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        suffix: &[BinaryWire],
    ) -> Result<[[BinaryWire; 32]; 8], &'static str> {
        self.finish(circuit, suffix, CompressionLayout::Chained)
    }

    /// As [`Self::hash`], arranging even short final blocks for
    /// [`BinaryCircuitBuilder::with_aligned_projection`]. Equal-length
    /// suffixes can share a verification program even for derived inputs.
    /// Disable word additions for interleaved packing. Use a fresh key and proof.
    ///
    /// # Errors
    ///
    /// Returns the same errors as [`Self::hash`].
    pub fn hash_aligned(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        suffix: &[BinaryWire],
    ) -> Result<[[BinaryWire; 32]; 8], &'static str> {
        self.finish(circuit, suffix, CompressionLayout::Aligned)
    }

    fn finish(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        suffix: &[BinaryWire],
        layout: CompressionLayout,
    ) -> Result<[[BinaryWire; 32]; 8], &'static str> {
        if suffix.is_empty() {
            return Err("BLAKE2s requires data after a non-final prefix");
        }
        finish_256s(circuit, self.0.clone(), layout, suffix, 0..0)
    }
}

const BLAKE2S_IV: [u32; DIGEST_WORDS] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

fn initial_256s(personalization: &[u8; 8]) -> [Word<32>; DIGEST_WORDS] {
    const PARAMETER_WORD: u32 = 0x0101_0000 | 32;
    let mut h = BLAKE2S_IV;
    h[0] ^= PARAMETER_WORD;
    h[6] ^= u32::from_le_bytes(personalization[..4].try_into().unwrap());
    h[7] ^= u32::from_le_bytes(personalization[4..].try_into().unwrap());
    h.map(|value| constant_word(u64::from(value)))
}

fn finish_256s(
    circuit: &mut BinaryCircuitBuilder,
    mut h: [Word<32>; DIGEST_WORDS],
    layout: CompressionLayout,
    message: &[BinaryWire],
    varying: core::ops::Range<usize>,
) -> Result<[Word<32>; DIGEST_WORDS], &'static str> {
    const BLOCK_BITS_S: usize = Blake2sBlockPrefix::BLOCK_BYTES * u8::BITS as usize;
    if !message.len().is_multiple_of(u8::BITS as usize) {
        return Err("BLAKE2s input must contain whole bytes");
    }
    if circuit.folds_constants() || layout != CompressionLayout::Standard {
        for wire in message {
            circuit.validate(wire)?;
        }
    }
    let shared_rounds = !varying.is_empty();
    if shared_rounds {
        // The last two 32-bit words already include the tag XORed with the IV.
        let personal = &mut h[6..];
        for i in varying {
            let bit = &mut personal[i / u32::BITS as usize][i % u32::BITS as usize];
            *bit = circuit.assign(core::mem::take(bit), None)?;
        }
        circuit.projection_boundary();
    }
    let start = if layout != CompressionLayout::Standard {
        Blake2sBlockPrefix::BLOCK_BYTES
    } else {
        0
    };
    let aligned = layout == CompressionLayout::Aligned;
    let blocks = message.len().div_ceil(BLOCK_BITS_S).max(1);
    for index in 0..blocks {
        let end = ((index + 1) * BLOCK_BITS_S).min(message.len());
        let bits = &message[index * BLOCK_BITS_S..end];
        let last = index + 1 == blocks;
        let count = start + end / u8::BITS as usize;
        compress_256s(circuit, &mut h, bits, count, last, aligned)?;
        for word in &mut h {
            if last || aligned {
                *word = commit_word(circuit, word.clone())?;
            } else if layout != CompressionLayout::Standard {
                *word = try_word(|i| circuit.derive(word[i].clone()))?;
            }
        }
        if layout != CompressionLayout::Standard {
            circuit.projection_boundary();
        }
    }
    if shared_rounds {
        circuit.projection_boundary();
    }
    Ok(h)
}

fn compress_256s(
    circuit: &mut BinaryCircuitBuilder,
    h: &mut [Word<32>; DIGEST_WORDS],
    bits: &[BinaryWire],
    count: usize,
    last: bool,
    aligned: bool,
) -> Result<(), &'static str> {
    const ROTATIONS: [usize; 4] = [16, 12, 8, 7];
    let mut block: [Word<32>; BLOCK_WORDS] = array::from_fn(|word| {
        array::from_fn(|bit| bits.get(word * 32 + bit).cloned().unwrap_or_default())
    });
    let mut iv = BLAKE2S_IV;
    iv[4] ^= count as u32;
    iv[5] ^= ((count as u64) >> 32) as u32;
    if last {
        iv[6] = !iv[6];
    }
    let mut state: [Word<32>; BLOCK_WORDS] = array::from_fn(|i| {
        if i < DIGEST_WORDS {
            h[i].clone()
        } else {
            constant_word(u64::from(iv[i - DIGEST_WORDS]))
        }
    });
    if aligned {
        // Constrain incoming expressions before the repeatable rounds. Leave
        // padding constant so short Bonsai nodes can still fold zero words.
        for bit in block.iter_mut().flatten().take(bits.len()) {
            *bit = circuit.assign(core::mem::take(bit), None)?;
        }
        for word in &mut state[12..14] {
            *word = commit_word(circuit, word.clone())?;
        }
        circuit.projection_boundary();
    }
    for order in SIGMA {
        for (positions, words) in MIX_COLUMNS.into_iter().zip(order.as_chunks::<2>().0) {
            mix(
                circuit,
                &mut state,
                positions,
                &block[words[0]],
                &block[words[1]],
                ROTATIONS,
            )?;
        }
    }
    for (i, word) in h.iter_mut().enumerate() {
        *word = try_word(|bit| {
            word[bit]
                .clone()
                .xor(&state[i][bit])?
                .xor(&state[i + DIGEST_WORDS][bit])
        })?;
    }
    Ok(())
}

type State = [Word<WORD_BITS>; DIGEST_WORDS];

/// The constrained chaining value after one non-final BLAKE2b-512 block.
///
/// Build this once per shared prefix. Each suffix is hashed independently,
/// starting with a byte count of 128. The prefix is ordinary message data,
/// not a BLAKE2 key. A Bonsai seed occupies the first 20 bytes of a block
/// whose remaining bytes are zero.
///
/// Finish each suffix with the same builder that created the prefix.
/// Construction and hashing can add gates before returning an error.
/// Discard the builder on error if you need a clean circuit.
#[derive(Debug)]
pub struct BlockPrefix(State);

impl BlockPrefix {
    /// Compress exactly one block in the same bit order as [`hash`].
    ///
    /// # Errors
    ///
    /// Rejects a prefix other than 128 bytes, foreign wires or builder errors.
    pub fn new(
        circuit: &mut BinaryCircuitBuilder,
        personalization: &[u8; PERSONALIZATION_BYTES],
        block: &[BinaryWire],
    ) -> Result<Self, &'static str> {
        if block.len() != BLOCK_BITS {
            return Err("BLAKE2b prefix must be one full block");
        }
        for bit in block {
            circuit.validate(bit)?;
        }
        let mut h = initial_state(personalization, super::FULL_DIGEST_BYTES)
            .map(constant_word::<WORD_BITS>);
        compress(
            circuit,
            &mut h,
            block,
            BLOCK_BYTES,
            false,
            CompressionLayout::Standard,
        )?;
        for word in &mut h {
            *word = commit_word(circuit, word.clone())?;
        }
        Ok(Self(h))
    }

    /// Finish the hash with a non-empty suffix. For a message consisting
    /// only of the prefix, use [`hash`] so that block carries the final flag.
    ///
    /// # Errors
    ///
    /// Rejects empty or partial-byte suffixes, foreign wires or builder errors.
    pub fn hash(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        suffix: &[BinaryWire],
    ) -> Result<State, &'static str> {
        self.finish(circuit, suffix, CompressionLayout::Chained)
    }

    /// Like [`Self::hash`], with full blocks arranged for
    /// [`BinaryCircuitBuilder::with_aligned_projection`]. Message bits can
    /// be derived expressions. Disable word additions for interleaved packing.
    /// This layout needs a separate key and fresh proofs.
    ///
    /// # Errors
    ///
    /// Returns the same errors as [`Self::hash`].
    pub fn hash_aligned(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        suffix: &[BinaryWire],
    ) -> Result<State, &'static str> {
        self.finish(circuit, suffix, CompressionLayout::Aligned)
    }

    fn finish(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        suffix: &[BinaryWire],
        layout: CompressionLayout,
    ) -> Result<State, &'static str> {
        if suffix.is_empty() {
            return Err("BLAKE2b requires data after a non-final prefix");
        }
        hash_blocks(circuit, self.0.clone(), BLOCK_BYTES, suffix, layout)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CompressionLayout {
    Standard,
    Chained,
    Aligned,
}

fn hash_blocks(
    circuit: &mut BinaryCircuitBuilder,
    mut h: State,
    prefix_bytes: usize,
    message: &[BinaryWire],
    layout: CompressionLayout,
) -> Result<State, &'static str> {
    if !message.len().is_multiple_of(u8::BITS as usize) {
        return Err("BLAKE2b input must contain whole bytes");
    }

    if circuit.folds_constants() {
        for wire in message {
            circuit.validate(wire)?;
        }
    }
    // BLAKE2b compresses one final block even when the message is empty.
    let blocks = message.len().div_ceil(BLOCK_BITS).max(1);
    for index in 0..blocks {
        let end = ((index + 1) * BLOCK_BITS).min(message.len());
        let bits = &message[index * BLOCK_BITS..end];
        let count = prefix_bytes + end / u8::BITS as usize;
        compress(circuit, &mut h, bits, count, index + 1 == blocks, layout)?;
    }
    Ok(h)
}

fn compress(
    circuit: &mut BinaryCircuitBuilder,
    h: &mut State,
    bits: &[BinaryWire],
    count: usize,
    last: bool,
    layout: CompressionLayout,
) -> Result<(), &'static str> {
    let mut block: [Word<WORD_BITS>; BLOCK_WORDS] = array::from_fn(|word| {
        array::from_fn(|bit| {
            bits.get(word * WORD_BITS + bit)
                .cloned()
                .unwrap_or_default()
        })
    });
    let iv = compression_iv(count, last);
    let mut state: [Word<WORD_BITS>; BLOCK_WORDS] = array::from_fn(|i| {
        if i < DIGEST_WORDS {
            h[i].clone()
        } else {
            constant_word(iv[i - DIGEST_WORDS])
        }
    });
    if layout == CompressionLayout::Aligned && bits.len() == BLOCK_BITS {
        // Tree nodes may contain expressions from previous gadgets. Copy
        // every bit through an equality gate before the repeated rounds.
        for bit in block.iter_mut().flatten() {
            *bit = circuit.assign(core::mem::take(bit), None)?;
        }
        let counter = &mut state[DIGEST_WORDS + COUNTER_WORD];
        *counter = commit_word(circuit, counter.clone())?;
        circuit.projection_boundary();
    }
    for round in 0..ROUNDS {
        let order = SIGMA[round % SIGMA.len()];
        for (positions, [x, y]) in MIX_COLUMNS.into_iter().zip(order.as_chunks::<2>().0) {
            mix(
                circuit,
                &mut state,
                positions,
                &block[*x],
                &block[*y],
                BLAKE2B_ROTATIONS,
            )?;
        }
    }
    for (i, word) in h.iter_mut().enumerate() {
        let next = try_word(|bit| {
            word[bit]
                .clone()
                .xor(&state[i][bit])?
                .xor(&state[i + DIGEST_WORDS][bit])
        })?;
        *word = match layout {
            CompressionLayout::Standard => next,
            // Keep each intermediate bit a single expression when chaining
            // many blocks, without adding a committed slot for it.
            CompressionLayout::Chained if !last => {
                try_word(|bit| circuit.derive(next[bit].clone()))?
            }
            _ => commit_word(circuit, next)?,
        };
    }
    if layout != CompressionLayout::Standard {
        circuit.projection_boundary();
    }
    Ok(())
}

/// The bits of a message, least significant first within each byte. This is the
/// order of the inputs that [`CapturedHash::bind`] allocates.
pub fn message_bits(message: &[u8]) -> impl Iterator<Item = bool> + '_ {
    message
        .iter()
        .flat_map(|byte| (0..u8::BITS).map(move |bit| byte >> bit & 1 != 0))
}

/// A hash that a lane in capture mode delegated: the cells that hold the nibbles of
/// its preimage and the words of its digest.
///
/// Only [`CapturedHashes`] constructs this type, from the cells that the lane
/// assigned, so that a circuit cannot bind a hash to any other cells.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CapturedHash {
    preimage: Vec<CellAddress>,
    digest: [CellAddress; DIGEST_WORDS],
    personalization: [u8; PERSONALIZATION_BYTES],
}

impl CapturedHash {
    /// The length of the preimage in bytes.
    pub fn message_bytes(&self) -> usize {
        self.preimage.len() / NIBBLES_PER_BYTE
    }

    /// The personalization of the hash.
    pub fn personalization(&self) -> &[u8; PERSONALIZATION_BYTES] {
        &self.personalization
    }

    /// Add this hash to `circuit`, bound to the captured cells.
    ///
    /// The message becomes the next inputs of the circuit, in the order of
    /// [`message_bits`]. Each preimage nibble is bound to its four input bits, and
    /// each digest word to the 64 bits that the circuit computes for it. The circuit
    /// gains no other input, so the captured preimage determines the digest.
    ///
    /// # Errors
    ///
    /// Returns an error if the builder reaches its capacity or rejects a binding.
    pub fn bind(&self, circuit: &mut BinaryCircuitBuilder) -> Result<(), &'static str> {
        self.bind_and_return_input(circuit).map(drop)
    }

    /// Bind the hash as in [`Self::bind`] and return the exact input wires used to hash
    /// the message. Another check in the same builder can reuse these wires.
    ///
    /// The wires follow [`message_bits`] order, least significant bit first within
    /// each byte. They belong to `circuit` and cannot be used with another builder.
    ///
    /// # Errors
    ///
    /// Returns an error if the builder reaches its capacity or rejects a binding.
    /// An error can leave the builder partially updated.
    pub fn bind_and_return_input(
        &self,
        circuit: &mut BinaryCircuitBuilder,
    ) -> Result<Vec<BinaryWire>, &'static str> {
        let message = (0..self.preimage.len() * NIBBLE_BITS)
            .map(|_| circuit.input())
            .collect::<Result<Vec<_>, _>>()?;
        for (&cell, bits) in self.preimage.iter().zip(message.chunks_exact(NIBBLE_BITS)) {
            circuit.bind_with_context(cell, bits, &self.personalization)?;
        }
        let digest = hash(circuit, &self.personalization, &message)?;
        for (&cell, word) in self.digest.iter().zip(&digest) {
            circuit.bind_with_context(cell, word, &self.personalization)?;
        }
        Ok(message)
    }
}

/// Finds the hashes that the capture lanes of a circuit delegated, from the addresses
/// of the circuit's advice cells.
///
/// The lanes made from one configuration share their capture columns, so one
/// collector finds the hashes of all of them.
#[derive(Clone, Debug)]
pub struct CapturedHashes {
    capture: BinaryCapture,
    // The rows that each region assigns in the input and in the output column.
    regions: BTreeMap<usize, [Vec<usize>; 2]>,
}

impl CapturedHashes {
    /// Start collecting the hashes of the lanes that share `capture`.
    pub fn new(capture: BinaryCapture) -> Self {
        Self {
            capture,
            regions: BTreeMap::new(),
        }
    }

    /// Record one advice cell of the region with index `region`, as
    /// [`CircuitLayout::from_circuit`] visits it. Cells outside the capture columns
    /// are ignored.
    pub fn visit(&mut self, region: usize, (column, row): CellAddress) {
        let columns = [self.capture.inputs, self.capture.outputs].map(advice_column_index);
        if let Some(side) = columns.iter().position(|&captured| captured == column) {
            self.regions.entry(region).or_default()[side].push(row);
        }
    }

    /// The captured hashes, by region and then by row. With a floor planner that
    /// lays regions out in the order in which the circuit assigns them, such as
    /// `SimpleFloorPlanner`, this is the order in which the circuit hashes.
    ///
    /// # Errors
    ///
    /// Returns an error if the recorded cells are not whole calls: a cell that is
    /// assigned twice, a preimage with an incomplete byte, or a preimage and a digest
    /// that do not start at the same row.
    pub fn finish(self) -> Result<Vec<CapturedHash>, &'static str> {
        let [inputs, outputs] =
            [self.capture.inputs, self.capture.outputs].map(advice_column_index);
        let mut hashes = Vec::new();
        for [mut preimages, mut digests] in self.regions.into_values() {
            preimages.sort_unstable();
            digests.sort_unstable();
            if [&preimages, &digests]
                .iter()
                .any(|rows| rows.windows(2).any(|pair| pair[0] == pair[1]))
            {
                return Err("a captured BLAKE2b cell is assigned twice");
            }
            let mut digests = digests.into_iter();
            // A call skips a row after its cells, so each run of rows is one preimage.
            for rows in preimages.chunk_by(|a, b| a + 1 == *b) {
                if !rows.len().is_multiple_of(NIBBLES_PER_BYTE) {
                    return Err("a captured BLAKE2b preimage has an incomplete byte");
                }
                let start = rows[0];
                let digest = array::from_fn(|word| (outputs, start + word));
                if digest.iter().any(|&(_, row)| digests.next() != Some(row)) {
                    return Err("a captured BLAKE2b preimage has no digest beside it");
                }
                hashes.push(CapturedHash {
                    preimage: rows.iter().map(|&row| (inputs, row)).collect(),
                    digest,
                    personalization: self.capture.personalization,
                });
            }
            if digests.next().is_some() {
                return Err("a captured BLAKE2b digest has no preimage beside it");
            }
        }
        Ok(hashes)
    }

    /// Find the hashes that `circuit` captures, by one static synthesis.
    ///
    /// # Errors
    ///
    /// Returns an error if synthesis fails, the circuit configured different
    /// capture columns or personalization, or [`Self::finish`] fails.
    pub fn from_circuit<C: Circuit<pallas::Base>>(
        k: u32,
        circuit: &C,
        capture: BinaryCapture,
    ) -> Result<Vec<CapturedHash>, String> {
        let mut hashes = Self::new(capture);
        let layout =
            CircuitLayout::from_circuit(k, circuit, |region, _, cell| hashes.visit(region, cell))
                .map_err(|error| format!("captured BLAKE2b layout: {error:?}"))?;
        for column in [capture.inputs, capture.outputs] {
            if layout.binary_binding_context(column) != Some(capture.personalization()) {
                return Err("BLAKE2b capture does not match the circuit configuration".into());
            }
        }
        hashes.finish().map_err(String::from)
    }
}

/// A lane in capture mode, and the binary circuit that its hashes are bound to.
#[cfg(test)]
mod capture_tests {
    use ff::Field;
    use halo2_proofs::{
        circuit::{Layouter, SimpleFloorPlanner, Value},
        dev::MockProver,
        plonk::{Column, ConstraintSystem, Error, Instance, keygen_vk},
        poly::commitment::Params,
    };
    use hinoki::{BinaryCircuit, HinokiKey, InstanceShape, InstanceValue, OpeningProfile};
    use pasta_curves::vesta;

    use super::*;
    use crate::utilities::hinoki::blake2b::{Blake2bConfig, Blake2bHasher};

    const PERSONALIZATION: &[u8; PERSONALIZATION_BYTES] = b"halo2:BLAKE2b-ok";
    const DOMAIN: &[u8] = b"halo2_gadgets captured BLAKE2b test";
    const ROW_LOG: u32 = 9;
    const PROFILE: OpeningProfile<'static> = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
    };
    const LANES: usize = 2;
    /// Three bytes whose six nibbles all differ.
    const MESSAGE: [u8; 3] = [0x21, 0x43, 0x65];

    fn digest_words(message: &[u8]) -> [u64; DIGEST_WORDS] {
        let hash = blake2b_simd::Params::new()
            .personal(PERSONALIZATION)
            .hash(message);
        array::from_fn(|word| {
            u64::from_le_bytes(hash.as_bytes()[word * 8..][..8].try_into().unwrap())
        })
    }

    /// The binary inputs of a prover who gives the binary circuit these preimages, one
    /// per call.
    fn binary_inputs<'a>(preimages: impl IntoIterator<Item = &'a Vec<u8>>) -> Vec<bool> {
        preimages
            .into_iter()
            .flat_map(|preimage| message_bits(preimage))
            .collect()
    }

    /// A test circuit, which claims digests as its public inputs.
    trait Claims: Circuit<pallas::Base> {
        fn instance(&self) -> Vec<pallas::Base>;
    }

    /// Hashes the messages of each region in capture mode, in one of two lanes, and
    /// exposes every digest.
    #[derive(Clone)]
    struct Captured {
        /// The lane of each region and the messages that it hashes.
        regions: Vec<(usize, Vec<Vec<u8>>)>,
        /// A call, counted across the regions, and the digest that it claims in
        /// place of the hash of its preimage.
        forged: Option<(usize, [u64; DIGEST_WORDS])>,
    }

    impl Captured {
        fn one(message: &[u8]) -> Self {
            Self {
                regions: vec![(0, vec![message.to_vec()])],
                forged: None,
            }
        }

        fn messages(&self) -> impl Iterator<Item = &Vec<u8>> {
            self.regions.iter().flat_map(|(_, messages)| messages)
        }

        /// The binary inputs of a prover who hashes the captured preimages.
        fn inputs(&self) -> Vec<bool> {
            binary_inputs(self.messages())
        }
    }

    impl Claims for Captured {
        /// The digests that the circuit claims, as its public inputs.
        fn instance(&self) -> Vec<pallas::Base> {
            self.messages()
                .enumerate()
                .flat_map(|(call, message)| match self.forged {
                    Some((forged, digest)) if forged == call => digest,
                    _ => digest_words(message),
                })
                .map(pallas::Base::from)
                .collect()
        }
    }

    impl Circuit<pallas::Base> for Captured {
        type Config = ([Blake2bConfig; LANES], Column<Instance>);
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            self.clone()
        }

        fn configure(meta: &mut ConstraintSystem<pallas::Base>) -> Self::Config {
            let constants = meta.fixed_column();
            meta.enable_constant(constants);
            let digests = meta.instance_column();
            meta.enable_equality(digests);
            let first = Blake2bConfig::configure(meta).with_binary_capture(meta, PERSONALIZATION);
            let second = first.second_lane(meta);
            ([first, second], digests)
        }

        fn synthesize(
            &self,
            (lanes, digests): Self::Config,
            mut layouter: impl Layouter<pallas::Base>,
        ) -> Result<(), Error> {
            lanes[0].load_table(&mut layouter)?;
            let capture = lanes[0].binary_capture().unwrap();
            let mut calls = 0;
            for (lane, messages) in &self.regions {
                let words =
                    layouter.assign_region(
                        || "captured hashes",
                        |mut region| {
                            let mut hasher = Blake2bHasher::new(&lanes[*lane], &mut region)?;
                            // Assign every preimage first, so that the calls follow one
                            // another with nothing but their own rows between them.
                            let preimages = messages
                                .iter()
                                .map(|message| {
                                    let bytes: Vec<_> =
                                        message.iter().copied().map(Value::known).collect();
                                    hasher.assign_preimage(&bytes)
                                })
                                .collect::<Result<Vec<_>, _>>()?;
                            let mut words = Vec::new();
                            for (call, preimage) in (calls..).zip(&preimages) {
                                words.extend(match self.forged {
                                    Some((forged, digest)) if forged == call => hasher
                                        .assign_capture(capture, preimage, Value::known(digest))?,
                                    _ => hasher.hash(PERSONALIZATION, preimage)?,
                                });
                            }
                            Ok(words)
                        },
                    )?;
                for (word, row) in words.iter().zip(calls * DIGEST_WORDS..) {
                    layouter.constrain_instance(word.cell(), digests, row)?;
                }
                calls += messages.len();
            }
            Ok(())
        }
    }

    /// Derives keys from one secret in several calls, as Orchard derives `ask`, `nk`
    /// and `rivk` from `sk`: each call hashes the same nibble cells of the secret,
    /// followed by a constant suffix of its own.
    #[derive(Clone)]
    struct Derived {
        secret: Vec<u8>,
        domains: Vec<Vec<u8>>,
        /// A call and the digest that it claims in place of the hash of its preimage.
        forged: Option<(usize, [u64; DIGEST_WORDS])>,
    }

    impl Derived {
        fn preimages(&self) -> Vec<Vec<u8>> {
            self.domains
                .iter()
                .map(|domain| [self.secret.as_slice(), domain].concat())
                .collect()
        }
    }

    impl Claims for Derived {
        fn instance(&self) -> Vec<pallas::Base> {
            self.preimages()
                .iter()
                .enumerate()
                .flat_map(|(call, preimage)| match self.forged {
                    Some((forged, digest)) if forged == call => digest,
                    _ => digest_words(preimage),
                })
                .map(pallas::Base::from)
                .collect()
        }
    }

    impl Circuit<pallas::Base> for Derived {
        type Config = <Captured as Circuit<pallas::Base>>::Config;
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            self.clone()
        }

        fn configure(meta: &mut ConstraintSystem<pallas::Base>) -> Self::Config {
            Captured::configure(meta)
        }

        fn synthesize(
            &self,
            (lanes, digests): Self::Config,
            mut layouter: impl Layouter<pallas::Base>,
        ) -> Result<(), Error> {
            lanes[0].load_table(&mut layouter)?;
            let capture = lanes[0].binary_capture().unwrap();
            let words = layouter.assign_region(
                || "derived hashes",
                |mut region| {
                    let mut hasher = Blake2bHasher::new(&lanes[0], &mut region)?;
                    let secret: Vec<_> = self.secret.iter().copied().map(Value::known).collect();
                    let secret = hasher.assign_preimage(&secret)?;
                    let mut words = Vec::new();
                    for (call, domain) in self.domains.iter().enumerate() {
                        let mut preimage = secret.clone();
                        for &byte in domain {
                            preimage.extend(hasher.constant_byte(byte));
                        }
                        words.extend(match self.forged {
                            Some((forged, digest)) if forged == call => {
                                hasher.assign_capture(capture, &preimage, Value::known(digest))?
                            }
                            _ => hasher.hash(PERSONALIZATION, &preimage)?,
                        });
                    }
                    Ok(words)
                },
            )?;
            for (row, word) in words.iter().enumerate() {
                layouter.constrain_instance(word.cell(), digests, row)?;
            }
            Ok(())
        }
    }

    /// The hashes that a circuit captures. Every test circuit configures its columns
    /// as [`Captured`] does.
    fn captured(circuit: &impl Circuit<pallas::Base>) -> Vec<CapturedHash> {
        let (lanes, _) = Captured::configure(&mut ConstraintSystem::default());
        let capture = lanes[0].binary_capture().unwrap();
        CapturedHashes::from_circuit(ROW_LOG, circuit, capture).unwrap()
    }

    fn bind(hashes: &[CapturedHash]) -> BinaryCircuit {
        let mut builder = BinaryCircuitBuilder::new()
            .with_constant_folding()
            .with_word_additions(usize::MAX, usize::MAX);
        for hash in hashes {
            hash.bind(&mut builder).unwrap();
        }
        builder.build().unwrap()
    }

    fn key(circuit: &impl Claims, hashes: &[CapturedHash]) -> Result<HinokiKey, String> {
        HinokiKey::from_circuit_with_separated_binary(
            ROW_LOG,
            circuit,
            DOMAIN,
            InstanceShape::new([vec![InstanceValue::Field; circuit.instance().len()]]),
            bind(hashes),
            PROFILE,
        )
    }

    /// Whether a prover with these binary inputs convinces the verifier of the
    /// digests that the circuit claims.
    fn accepts(key: &HinokiKey, circuit: &impl Claims, inputs: &[bool]) -> bool {
        let instance = circuit.instance();
        key.prove_circuit_with_binary(circuit, &[&instance], inputs)
            .is_ok_and(|proof| key.verify(&[&instance], &proof))
    }

    #[test]
    fn finds_and_binds_every_captured_hash() {
        // Preimages shorter than a digest, as long, and longer, in both lanes and
        // in several regions.
        let circuit = Captured {
            regions: vec![
                (0, vec![vec![1], vec![2, 3, 4, 5], vec![6, 7, 8, 9, 10]]),
                (1, vec![vec![11, 12, 13]]),
                (0, vec![vec![14, 15]]),
            ],
            forged: None,
        };
        let hashes = captured(&circuit);
        let lengths: Vec<_> = hashes.iter().map(CapturedHash::message_bytes).collect();
        assert_eq!(lengths, [1, 4, 5, 3, 2]);
        assert!(
            hashes
                .iter()
                .all(|hash| hash.personalization() == PERSONALIZATION)
        );

        let inputs = circuit.inputs();
        let instance = circuit.instance();
        // Every input of the binary circuit is a bit of a captured preimage.
        assert_eq!(bind(&hashes).input_count(), inputs.len());
        let key = key(&circuit, &hashes).unwrap();
        let proof = key
            .prove_circuit_with_binary(&circuit, &[&instance], &inputs)
            .unwrap();
        assert!(key.verify(&[&instance], &proof));
        // The proof is of these digests, and of no other for any call.
        for call in 0..hashes.len() {
            let mut other = instance.clone();
            other[call * DIGEST_WORDS + call] += pallas::Base::ONE;
            assert!(!key.verify(&[&other], &proof), "call {call}");
        }
    }

    #[test]
    fn binding_can_return_the_message_inputs_in_bit_order() {
        let circuit = Captured {
            regions: vec![(0, vec![b"abc".to_vec(), b"de".to_vec()])],
            forged: None,
        };
        let hashes = captured(&circuit);
        let mut builder = BinaryCircuitBuilder::new()
            .with_constant_folding()
            .with_word_additions(usize::MAX, usize::MAX);
        let mut slots = Vec::new();
        for hash in &hashes {
            let first_input = builder.bit_count();
            let message = hash.bind_and_return_input(&mut builder).unwrap();
            assert_eq!(message.len(), hash.message_bytes() * u8::BITS as usize);
            for (offset, wire) in message.iter().enumerate() {
                let slot = builder.wire_index(wire).unwrap();
                assert_eq!(slot, first_input + offset);
                slots.push(slot);
            }
        }
        let returned = builder.build().unwrap();

        // Both entry points allocate the same number of inputs and witness bits.
        let bound = bind(&hashes);
        assert_eq!(returned.input_count(), bound.input_count());
        assert_eq!(returned.bit_count(), bound.bit_count());
        let inputs = circuit.inputs();
        let bits = returned.evaluate(&inputs).unwrap();
        assert_eq!(bits, bound.evaluate(&inputs).unwrap());
        // The returned wires are the message inputs, in the order of `message_bits`.
        assert_eq!(slots.len(), inputs.len());
        assert!(
            slots
                .iter()
                .map(|&slot| bits[slot])
                .eq(inputs.iter().copied())
        );
    }

    #[test]
    fn keys_require_every_captured_hash_bound() {
        let circuit = Captured {
            regions: vec![(0, vec![b"abc".to_vec(), b"de".to_vec()])],
            forged: None,
        };

        // Without the binary circuit, nothing would check the digests.
        let params = Params::<vesta::Affine>::new(ROW_LOG);
        assert!(matches!(
            keygen_vk(&params, &circuit),
            Err(Error::BinaryBindingRequired)
        ));
        assert!(key(&circuit, &[]).is_err());

        let hashes = captured(&circuit);
        for omitted in 0..hashes.len() {
            let mut bound = hashes.clone();
            bound.remove(omitted);
            assert!(key(&circuit, &bound).is_err(), "without {omitted}");
        }
        assert!(key(&circuit, &hashes).is_ok());
    }

    #[test]
    fn rejects_a_capture_with_a_different_preimage_length() {
        // Constants occupy no extra witness rows. The longer call therefore
        // covers every cell of the shorter call, including all digest words.
        let circuit = |suffix| Derived {
            secret: vec![],
            domains: vec![suffix],
            forged: None,
        };
        let short = circuit(vec![0x42]);
        let long = circuit(vec![0x42, 0]);
        let a = captured(&short);
        let b = captured(&long);
        assert_eq!(a[0].digest, b[0].digest);
        assert!(b[0].preimage.starts_with(&a[0].preimage));
        assert_ne!(short.instance(), long.instance());
        assert!(key(&short, &a).is_ok());
        assert!(key(&long, &b).is_ok());
        assert!(key(&long, &a).is_err());
        assert!(key(&short, &b).is_err());
    }

    #[test]
    fn rejects_capture_from_a_different_personalization() {
        let circuit = Captured::one(&MESSAGE);
        let (lanes, _) = Captured::configure(&mut ConstraintSystem::default());
        let mut foreign = lanes[0].binary_capture().unwrap();
        // Identical columns and message length, but a different initial state.
        foreign.personalization[0] ^= 1;
        assert!(CapturedHashes::from_circuit(ROW_LOG, &circuit, foreign).is_err());

        // A caller can also collect hashes while visiting the layout itself.
        // Key generation must check the binding in that case too.
        let mut hashes = CapturedHashes::new(foreign);
        CircuitLayout::from_circuit(ROW_LOG, &circuit, |region, _, cell| {
            hashes.visit(region, cell);
        })
        .unwrap();
        let hashes = hashes.finish().unwrap();
        assert_eq!(hashes.len(), 1);
        assert!(key(&circuit, &hashes).is_err());
    }

    #[test]
    fn rejects_a_digest_that_is_not_the_hash_of_the_captured_preimage() {
        let honest = Captured::one(&MESSAGE);
        // This relation alone accepts any digest, so only the binding can reject one.
        let forge = |digest| {
            let forged = Captured {
                forged: Some((0, digest)),
                ..honest.clone()
            };
            MockProver::run(ROW_LOG, &forged, vec![forged.instance()])
                .unwrap()
                .assert_satisfied();
            forged
        };
        // Digests that differ from the hash in one word.
        let words: Vec<_> = (0..DIGEST_WORDS)
            .map(|word| {
                let mut digest = digest_words(&MESSAGE);
                digest[word] ^= 1;
                forge(digest)
            })
            .collect();
        // The hashes of preimages that differ from the captured one in one nibble,
        // with circuits that do hash those preimages.
        let nibbles: Vec<_> = (0..MESSAGE.len() * NIBBLES_PER_BYTE)
            .map(|nibble| {
                let mut other = MESSAGE;
                other[nibble / NIBBLES_PER_BYTE] ^=
                    1 << (NIBBLE_BITS * (nibble % NIBBLES_PER_BYTE));
                (forge(digest_words(&other)), Captured::one(&other))
            })
            .collect();

        let key = key(&honest, &captured(&honest)).unwrap();
        assert!(accepts(&key, &honest, &honest.inputs()));
        for (word, forged) in words.iter().enumerate() {
            assert!(!accepts(&key, forged, &honest.inputs()), "word {word}");
        }
        for (nibble, (forged, other)) in nibbles.iter().enumerate() {
            // The prover may give the binary circuit either preimage.
            for inputs in [honest.inputs(), other.inputs()] {
                assert!(!accepts(&key, forged, &inputs), "nibble {nibble}");
            }
            // The key does accept that digest for the preimage that it hashes.
            assert!(accepts(&key, other, &other.inputs()), "nibble {nibble}");
        }
    }

    #[test]
    fn a_hash_bound_to_other_cells_rejects_the_honest_witness() {
        let circuit = Captured::one(&MESSAGE);
        let hashes = captured(&circuit);
        let misbind: [fn(&mut CapturedHash); 2] = [
            |hash| hash.digest.swap(0, 1),
            |hash| hash.preimage.swap(0, 1),
        ];
        for misbind in misbind {
            let mut misbound = hashes.clone();
            misbind(&mut misbound[0]);
            let key = key(&circuit, &misbound).unwrap();
            assert!(!accepts(&key, &circuit, &circuit.inputs()));
        }
    }

    #[test]
    fn binds_shared_preimage_cells_and_constant_bytes() {
        const DOMAINS: [u8; 3] = [0x06, 0x07, 0x08];
        let honest = Derived {
            secret: MESSAGE.to_vec(),
            domains: DOMAINS.into_iter().map(|byte| vec![byte]).collect(),
            forged: None,
        };
        let preimages = honest.preimages();
        // A prover who gives one call another preimage and claims its hash, which
        // this relation alone accepts.
        let forge = |call: usize, other: Vec<u8>| {
            let forged = Derived {
                forged: Some((call, digest_words(&other))),
                ..honest.clone()
            };
            MockProver::run(ROW_LOG, &forged, vec![forged.instance()])
                .unwrap()
                .assert_satisfied();
            let mut given = preimages.clone();
            given[call] = other;
            (forged, binary_inputs(&given))
        };
        let mut forgeries = Vec::new();
        for (call, preimage) in preimages.iter().enumerate() {
            // A nibble of the secret, whose cells every call shares.
            for nibble in [0, 3, 5] {
                let mut other = preimage.clone();
                other[nibble / NIBBLES_PER_BYTE] ^=
                    1 << (NIBBLE_BITS * (nibble % NIBBLES_PER_BYTE));
                forgeries.push((format!("call {call}, nibble {nibble}"), forge(call, other)));
            }
            // The constant byte: the next call's, or one that no call uses.
            for domain in [DOMAINS[(call + 1) % DOMAINS.len()], 0x86] {
                let mut other = preimage.clone();
                *other.last_mut().unwrap() = domain;
                forgeries.push((
                    format!("call {call}, domain {domain:#04x}"),
                    forge(call, other),
                ));
            }
        }

        let key = key(&honest, &captured(&honest)).unwrap();
        assert!(accepts(&key, &honest, &binary_inputs(&preimages)));
        for (name, (forged, inputs)) in &forgeries {
            assert!(!accepts(&key, forged, inputs), "accepts {name}");
        }
    }

    #[test]
    fn finds_whole_calls_only() {
        let mut meta = ConstraintSystem::default();
        let capture = Blake2bConfig::configure(&mut meta)
            .with_binary_capture(&mut meta, PERSONALIZATION)
            .binary_capture()
            .unwrap();
        let [inputs, outputs] = [capture.inputs, capture.outputs].map(advice_column_index);
        let find = |cells: &[(usize, CellAddress)]| {
            let mut hashes = CapturedHashes::new(capture);
            for &(region, cell) in cells {
                hashes.visit(region, cell);
            }
            hashes.finish().map(|hashes| {
                hashes
                    .iter()
                    .map(CapturedHash::message_bytes)
                    .collect::<Vec<_>>()
            })
        };
        // The cells of a call with `nibbles` preimage nibbles from row `start`.
        let call = |region: usize, start: usize, nibbles: usize| {
            let preimage = (start..start + nibbles).map(move |row| (region, (inputs, row)));
            let digest = (start..start + DIGEST_WORDS).map(move |row| (region, (outputs, row)));
            preimage.chain(digest).collect::<Vec<_>>()
        };

        // Regions come in their order, whose rows may touch, and other columns
        // do not matter.
        let mut cells = call(7, 20, 2);
        cells.extend(call(3, 10, 10));
        cells.push((3, (outputs + 1, 10)));
        assert_eq!(find(&cells), Ok(vec![5, 1]));
        // Two calls in a region, the first shorter than its digest.
        assert_eq!(
            find(&[call(0, 16, 2), call(0, 25, 12)].concat()),
            Ok(vec![1, 6])
        );
        assert_eq!(find(&[]), Ok(vec![]));

        let mut incomplete_byte = call(0, 16, 4);
        incomplete_byte.push((0, (inputs, 20)));
        let mut missing_word = call(0, 16, 4);
        missing_word.pop();
        let mut extra_word = call(0, 16, 4);
        extra_word.push((0, (outputs, 24)));
        let mut twice = call(0, 16, 4);
        twice.push((0, (inputs, 16)));
        let digest_only = call(0, 16, 0);
        let mut late_digest = call(0, 16, 4);
        late_digest.retain(|&(_, (column, _))| column == inputs);
        late_digest.extend(call(0, 17, 0));
        // Calls that do not skip a row read as one preimage with two digests.
        let touching = [call(0, 16, 8), call(0, 24, 8)].concat();
        for cells in [
            incomplete_byte,
            missing_word,
            extra_word,
            twice,
            digest_only,
            late_digest,
            touching,
        ] {
            assert!(find(&cells).is_err(), "{cells:?}");
        }
    }
}

#[cfg(test)]
#[path = "blake2b_digests.rs"]
mod digests;

#[cfg(test)]
mod tests {
    use super::digests::Digests;
    use hinoki::{HinokiKey, OpeningProfile};
    use proptest::prelude::*;

    use super::*;

    const MAX_MESSAGE_BYTES: usize = 2 * BLOCK_BYTES + 1;
    // Each case tests several message lengths and two personalizations.
    const HASH_CASES: u32 = 2;

    #[test]
    fn shared_rounds_reject_invalid_personalization_bits() {
        let tag = [0; 8];
        let end = tag.len() * u8::BITS as usize;
        for range in [end..end + 1, end..0] {
            let mut builder = BinaryCircuitBuilder::new();
            assert!(hash_256s_with_shared_rounds(&mut builder, &tag, &[], range).is_err());
        }
    }

    #[test]
    fn shorter_digest_uses_its_own_parameter_block() {
        let personal = *b"halo2:BLAKE2b-ok";
        let bytes = [0xa5; BLOCK_BYTES + 1];
        for len in [0, 64, 72, BLOCK_BYTES, BLOCK_BYTES + 1] {
            let mut builder = BinaryCircuitBuilder::new().with_constant_folding();
            let inputs: Vec<_> = message_bits(&bytes[..len]).collect();
            let message: Vec<_> = inputs.iter().map(|_| builder.input().unwrap()).collect();
            let digest = hash_288(&mut builder, &personal, &message).unwrap();
            let slots = digest
                .iter()
                .flatten()
                .map(|bit| builder.wire_index(bit).unwrap())
                .collect::<Vec<_>>();
            let bits = builder.build().unwrap().evaluate(&inputs).unwrap();
            let expected = blake2b_simd::Params::new()
                .hash_length(36)
                .personal(&personal)
                .hash(&bytes[..len]);
            assert!(
                slots
                    .into_iter()
                    .map(|slot| bits[slot])
                    .eq(message_bits(expected.as_bytes()))
            );
        }
        let mut builder = BinaryCircuitBuilder::new();
        let bit = builder.input().unwrap();
        assert!(hash_288(&mut builder, &personal, &[bit]).is_err());
    }

    fn byte_bits(byte: u8) -> impl Iterator<Item = bool> {
        (0..u8::BITS).map(move |bit| byte >> bit & 1 != 0)
    }

    #[test]
    fn blake2s_prefix_matches_native_across_block_boundaries() {
        let block = [0x5a; Blake2sBlockPrefix::BLOCK_BYTES];
        let tail: Vec<u8> = (0..=128).collect();
        for personal in [*b"TestHash", [0; 8]] {
            let mut g = BinaryCircuitBuilder::new().with_constant_folding();
            let input: Vec<_> = (0..(block.len() + tail.len()) * 8)
                .map(|_| g.input().unwrap())
                .collect();
            let (seed, data) = input.split_at(block.len() * 8);
            let prefix = Blake2sBlockPrefix::new(&mut g, &personal, seed).unwrap();
            let mut expected = Vec::new();
            // The whole-message path also covers empty input and a final seed block.
            for len in [0, 64] {
                let digest = hash_256s(&mut g, &personal, &seed[..8 * len]).unwrap();
                expected.push((
                    digest,
                    blake2s_simd::Params::new()
                        .personal(&personal)
                        .hash(&block[..len]),
                ));
            }
            for len in [1, 40, 58, 63, 64, 65, 128, 129] {
                let suffix = &data[..8 * len];
                let native = blake2s_simd::Params::new()
                    .personal(&personal)
                    .to_state()
                    .update(&block)
                    .update(&tail[..len])
                    .finalize();
                for digest in [
                    prefix.hash(&mut g, suffix).unwrap(),
                    prefix.hash_aligned(&mut g, suffix).unwrap(),
                    hash_256s(&mut g, &personal, &input[..8 * (block.len() + len)]).unwrap(),
                ] {
                    expected.push((digest, native));
                }
            }
            let slots: Vec<_> = expected
                .iter()
                .flat_map(|(words, _)| words.as_flattened())
                .map(|wire| g.wire_index(wire).unwrap())
                .collect();
            let inputs = message_bits(&block)
                .chain(message_bits(&tail))
                .collect::<Vec<_>>();
            let witness = g.build().unwrap().evaluate(&inputs).unwrap();
            assert!(
                slots.into_iter().map(|i| witness[i]).eq(expected
                    .iter()
                    .flat_map(|(_, digest)| message_bits(digest.as_bytes())))
            );
        }
    }

    #[test]
    fn blake2s_prefix_rejects_bad_lengths_and_foreign_wires() {
        let mut g = BinaryCircuitBuilder::new().with_constant_folding();
        let mut other = BinaryCircuitBuilder::new();
        let mut block = vec![BinaryWire::constant(false); Blake2sBlockPrefix::BLOCK_BYTES * 8];
        for len in [0, block.len() - 8, block.len() - 1] {
            assert!(Blake2sBlockPrefix::new(&mut g, &[0; 8], &block[..len]).is_err());
        }
        let prefix = Blake2sBlockPrefix::new(&mut g, &[0; 8], &block).unwrap();
        assert!(prefix.hash(&mut other, &block).is_err());
        block[0] = other.input().unwrap();
        assert!(Blake2sBlockPrefix::new(&mut g, &[0; 8], &block).is_err());
        for suffix in [&block[..0], &block[1..8], &block[..8]] {
            assert!(prefix.hash(&mut g, suffix).is_err());
            assert!(prefix.hash_aligned(&mut g, suffix).is_err());
        }
    }

    #[test]
    fn blake2s_prefix_groups_short_derived_messages_and_binds_digests() {
        let mut g = BinaryCircuitBuilder::new()
            .with_constant_folding()
            .require_aligned_projection();
        let block = [0; Blake2sBlockPrefix::BLOCK_BYTES];
        let wires = message_bits(&block)
            .map(BinaryWire::constant)
            .collect::<Vec<_>>();
        let prefix = Blake2sBlockPrefix::new(&mut g, &[0; 8], &wires).unwrap();
        let left = g.input().unwrap();
        let right = g.input().unwrap();
        let derived = g.derive(left.xor(&right).unwrap()).unwrap();
        let mut claims = Digests(Vec::new());
        for byte in 0..8u8 {
            let mut data = [0xff; 40];
            data[0] = byte;
            let mut suffix = vec![derived.clone(); data.len() * 8];
            for (wire, bit) in suffix.iter_mut().zip(message_bits(&[byte])) {
                *wire = BinaryWire::constant(bit);
            }
            let digest = prefix.hash_aligned(&mut g, &suffix).unwrap();
            let native = blake2s_simd::Params::new()
                .to_state()
                .update(&block)
                .update(&data)
                .finalize();
            for (word, bytes) in digest.iter().zip(native.as_bytes().chunks_exact(4)) {
                g.bind((0, claims.0.len()), word).unwrap();
                claims.0.push(pallas::Base::from(
                    u32::from_le_bytes(bytes.try_into().unwrap()) as u64,
                ));
            }
        }
        let circuit = g.build().unwrap();
        assert_eq!(circuit.aligned_projection().unwrap().grouped_blocks, 8);
        let key = HinokiKey::from_circuit_with_separated_binary(
            7,
            &claims,
            b"derived BLAKE2s suffix",
            hinoki::InstanceShape::new([vec![hinoki::InstanceValue::Unsigned(32); claims.0.len()]]),
            circuit,
            OpeningProfile {
                ladder: "beep-mask-pallas-compact:6-8",
                row_log: Some(16),
                recursive_k: 3,
                query_grinding: 0,
                final_log: 0,
            },
        )
        .unwrap();
        let proof = key
            .prove_circuit_with_binary(&claims, &[&claims.0], &[true, false])
            .unwrap();
        assert!(key.verify(&[&claims.0], &proof));
        let mut changed = claims.0;
        changed[0] += pallas::Base::from(1);
        assert!(!key.verify(&[&changed], &proof));
    }

    #[test]
    fn prefix_rejects_bad_lengths_and_foreign_wires() {
        let mut builder = BinaryCircuitBuilder::new().with_constant_folding();
        let mut other = BinaryCircuitBuilder::new();
        let mut block = vec![BinaryWire::constant(false); BLOCK_BITS];
        let personal = &[0; PERSONALIZATION_BYTES];
        assert!(BlockPrefix::new(&mut builder, personal, &block[..BLOCK_BITS - 8]).is_err());
        block[0] = other.input().unwrap();
        assert!(BlockPrefix::new(&mut builder, personal, &block).is_err());
        block[0] = builder.input().unwrap();
        let prefix = BlockPrefix::new(&mut builder, personal, &block).unwrap();
        assert!(prefix.hash(&mut builder, &[]).is_err());
        assert!(prefix.hash_aligned(&mut builder, &block[..7]).is_err());
        assert!(prefix.hash(&mut other, &block[8..16]).is_err());
    }

    #[test]
    fn repeated_blocks_with_derived_inputs_share_one_projection() {
        let mut builder = BinaryCircuitBuilder::new()
            .with_constant_folding()
            .require_aligned_projection();
        let prefix = BlockPrefix::new(
            &mut builder,
            &[0; PERSONALIZATION_BYTES],
            &vec![BinaryWire::constant(false); BLOCK_BITS],
        )
        .unwrap();
        let left = builder.input().unwrap();
        let right = builder.input().unwrap();
        let derived = builder.derive(left.xor(&right).unwrap()).unwrap();
        // Eight repeated non-final blocks followed by a partial final block.
        let suffix = vec![derived; 8 * BLOCK_BITS + 8];
        let digest = prefix.hash_aligned(&mut builder, &suffix).unwrap();
        for (row, word) in digest.iter().enumerate() {
            builder.bind((0, row), word).unwrap();
        }
        let slots = digest
            .iter()
            .flatten()
            .map(|bit| builder.wire_index(bit).unwrap())
            .collect::<Vec<_>>();
        let circuit = builder.build().unwrap();
        let projection = circuit.aligned_projection().unwrap();
        assert_eq!((projection.groups, projection.grouped_blocks), (1, 8));
        assert_eq!(circuit.input_count(), 2);
        for inputs in [[true, false], [true, true]] {
            let witness = circuit.evaluate(&inputs).unwrap();
            let mut message = vec![0; BLOCK_BYTES];
            message.extend(vec![
                if inputs[0] ^ inputs[1] { 255 } else { 0 };
                suffix.len() / 8
            ]);
            let expected = blake2b_simd::blake2b(&message);
            assert!(
                slots
                    .iter()
                    .map(|&slot| witness[slot])
                    .eq(message_bits(expected.as_bytes()))
            );
        }

        // Prove the XOR=true case against the native digest, then change a public word.
        let mut message = vec![0; BLOCK_BYTES];
        message.extend(vec![255; suffix.len() / 8]);
        let expected = blake2b_simd::blake2b(&message);
        let claims = Digests(
            expected
                .as_bytes()
                .chunks_exact(8)
                .map(|word| pallas::Base::from(u64::from_le_bytes(word.try_into().unwrap())))
                .collect(),
        );
        let key = HinokiKey::from_circuit_with_separated_binary(
            7,
            &claims,
            b"derived BLAKE2b suffix",
            hinoki::InstanceShape::new([vec![
                hinoki::InstanceValue::Unsigned(u64::BITS as u8);
                claims.0.len()
            ]]),
            circuit,
            OpeningProfile {
                ladder: "beep-mask-pallas-compact:6-8",
                row_log: Some(16),
                recursive_k: 3,
                query_grinding: 0,
                final_log: 0,
            },
        )
        .unwrap();
        let proof = key
            .prove_circuit_with_binary(&claims, &[&claims.0], &[true, false])
            .unwrap();
        assert!(key.verify(&[&claims.0], &proof));
        let mut changed = claims.0;
        changed[0] += pallas::Base::from(1);
        assert!(!key.verify(&[&changed], &proof));
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(HASH_CASES))]

        #[test]
        fn shared_prefix_matches_independent_native_hashes(
            block in prop::collection::vec(any::<u8>(), BLOCK_BYTES),
            data in prop::collection::vec(any::<u8>(), MAX_MESSAGE_BYTES),
            personal in any::<[u8; PERSONALIZATION_BYTES]>(),
        ) {
            let mut builder = BinaryCircuitBuilder::new().with_constant_folding();
            let inputs: Vec<_> = message_bits(&block).chain(message_bits(&data)).collect();
            let wires: Vec<_> = inputs.iter().map(|_| builder.input().unwrap()).collect();
            let prefix = BlockPrefix::new(&mut builder, &personal, &wires[..BLOCK_BITS]).unwrap();
            let mut checks = vec![];
            for len in [1, BLOCK_BYTES - 1, BLOCK_BYTES, BLOCK_BYTES + 1, MAX_MESSAGE_BYTES] {
                let suffix = &wires[BLOCK_BITS..BLOCK_BITS + len * 8];
                let expected = blake2b_simd::Params::new().personal(&personal).to_state()
                    .update(&block).update(&data[..len]).finalize();
                for output in [prefix.hash(&mut builder, suffix).unwrap(), prefix.hash_aligned(&mut builder, suffix).unwrap()] {
                    let slots = output.iter().flatten().map(|b| builder.wire_index(b).unwrap()).collect::<Vec<_>>();
                    checks.push((slots, expected));
                }
            }
            let circuit = builder.build().unwrap();
            prop_assert_eq!(circuit.input_count(), inputs.len());
            let witness = circuit.evaluate(&inputs).unwrap();
            for (slots, expected) in checks {
                prop_assert!(slots.iter().map(|&i| witness[i]).eq(message_bits(expected.as_bytes())));
            }
        }

        #[test]
        fn personalized_hash_matches_native_for_block_boundaries(
            bytes in prop::collection::vec(any::<u8>(), MAX_MESSAGE_BYTES),
            alternate_personalization in any::<[u8; PERSONALIZATION_BYTES]>(),
        ) {
            let lengths = [0, 33, 65, 97, BLOCK_BYTES - 1, BLOCK_BYTES, BLOCK_BYTES + 1, MAX_MESSAGE_BYTES];
            for length in lengths {
                for personalization in [*b"halo2:BLAKE2b-ok", alternate_personalization] {
                    let inputs: Vec<_> = bytes[..length].iter().copied().flat_map(byte_bits).collect();
                    for mut builder in [
                        BinaryCircuitBuilder::new(),
                        BinaryCircuitBuilder::new().with_constant_folding(),
                        BinaryCircuitBuilder::new().with_constant_folding()
                            .with_word_additions(usize::MAX, usize::MAX),
                    ] {
                        let message: Vec<_> = inputs.iter().map(|_| builder.input().unwrap()).collect();
                        let digest = hash(&mut builder, &personalization, &message).unwrap();
                        let digest_slots: Vec<_> = digest.iter().flatten().map(|bit| builder.wire_index(bit).unwrap()).collect();
                        let circuit = builder.build().unwrap();
                        let bits = circuit.evaluate(&inputs).unwrap();
                        let actual: Vec<_> = digest_slots.into_iter().map(|slot| bits[slot]).collect();
                        let expected = blake2b_simd::Params::new().personal(&personalization).hash(&bytes[..length]);
                        let expected: Vec<_> = expected.as_bytes().iter().copied().flat_map(byte_bits).collect();
                        prop_assert_eq!(actual, expected);
                        prop_assert_eq!(circuit.input_count(), inputs.len());
                    }
                }
            }
        }
    }
}
