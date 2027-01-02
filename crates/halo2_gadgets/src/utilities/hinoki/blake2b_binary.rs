//! Personalized BLAKE2b and BLAKE2s over binary wires, and the binding to BLAKE2b-512 hashes that a
//! lane in capture mode delegates.

use core::array;
use std::collections::BTreeMap;

use halo2_proofs::plonk::Circuit;
use hinoki::{BinaryCircuitBuilder, BinaryWire, CellAddress, CircuitLayout, advice_column_index};
use pasta_curves::pallas;

use crate::utilities::hinoki::binary_arx::{
    Mixing, Word, commit_word, constant_word, derive_word, try_word,
};

pub use super::message_bits;
use super::{
    BLAKE2B_ROTATIONS, BLOCK_BYTES, BLOCK_WORDS, BinaryCapture, COUNTER_WORD, DIGEST_WORDS,
    FinalBlockSuffix, MIX_COLUMNS, NIBBLE_BITS, NIBBLES_PER_BYTE, PERSONALIZATION_BYTES, ROUNDS,
    SIGMA, compression_iv, initial_state,
};

const WORD_BITS: usize = u64::BITS as usize;
const BLOCK_BITS: usize = BLOCK_BYTES * u8::BITS as usize;

#[path = "blake2b_temporary.rs"]
pub mod temporary;

const BLAKE2S_ROTATIONS: [usize; 4] = [16, 12, 8, 7];
// RFC 7693 §2.6: the BLAKE2s IV is the high half of each BLAKE2b word.
const IV_S: [u32; DIGEST_WORDS] = {
    let mut iv = [0; DIGEST_WORDS];
    let mut i = 0;
    while i < DIGEST_WORDS {
        iv[i] = (super::IV[i] >> 32) as u32;
        i += 1;
    }
    iv
};

fn initial_state_s(personalization: &[u8; 8]) -> State<32> {
    let mut h = IV_S;
    h[0] ^= super::PARAMETER_WORD as u32 | 32;
    for (word, bytes) in h[6..].iter_mut().zip(personalization.as_chunks::<4>().0) {
        *word ^= u32::from_le_bytes(*bytes);
    }
    h.map(|word| constant_word(u64::from(word)))
}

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
    hash_in(
        circuit,
        personalization,
        message,
        CompressionLayout::Standard,
        None,
    )
}

/// [`hash`], with its compressions in `layout`.
fn hash_in(
    circuit: &mut BinaryCircuitBuilder,
    personalization: &[u8; PERSONALIZATION_BYTES],
    message: &[BinaryWire],
    layout: CompressionLayout<'_>,
    suffix: Option<FinalBlockSuffix>,
) -> Result<[[BinaryWire; WORD_BITS]; DIGEST_WORDS], &'static str> {
    let initial =
        initial_state(personalization, super::FULL_DIGEST_BYTES).map(constant_word::<WORD_BITS>);
    let mut h = if let Some(suffix) = suffix {
        let count = message.len() / u8::BITS as usize;
        suffix.validate(count)?;
        let mut h = initial;
        let (block, state, words) =
            prepare(circuit, &mut h, message, count, true, layout, Some(suffix))?;
        compress_prepared(circuit, &mut h, &block, &state, words, true, layout)?;
        h
    } else {
        hash_blocks(circuit, initial, 0, message, layout)?
    };
    // The last compression of a committed layout committed the digest already, and
    // in its own block. Committing it again would put a copy in the block after.
    // One with temporary carries committed it too.
    if !layout.commits_digest() {
        for word in &mut h {
            *word = commit_word(circuit, word.clone())?;
        }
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

/// Hash as [`hash`] does, with a digest of `WORDS` 64-bit words, for a digest that goes on
/// to other gates. BLAKE2b hashes the digest length too, so this is not a truncation.
///
/// The digest wires need not be allocated slots. [`BinaryCircuitBuilder::assign`] allocates
/// one before it is bound to a cell.
///
/// # Errors
///
/// As for [`hash`].
pub fn hash_unassigned<const WORDS: usize>(
    circuit: &mut BinaryCircuitBuilder,
    personalization: &[u8; PERSONALIZATION_BYTES],
    message: &[BinaryWire],
) -> Result<[[BinaryWire; WORD_BITS]; WORDS], &'static str> {
    const { assert!(1 <= WORDS && WORDS <= DIGEST_WORDS) };
    let digest_bytes = (WORDS * super::WORD_BYTES) as u8;
    let initial = initial_state(personalization, digest_bytes).map(constant_word::<WORD_BITS>);
    let state = hash_blocks(circuit, initial, 0, message, CompressionLayout::Standard)?;
    let mut digest = array::from_fn(|_| constant_word(0));
    for (output, word) in digest.iter_mut().zip(state) {
        *output = derive_word(circuit, word)?;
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
    let h = initial_state_s(personalization);
    finish_256s(circuit, h, message)
}

fn finish_256s(
    circuit: &mut BinaryCircuitBuilder,
    h: State<32>,
    message: &[BinaryWire],
) -> Result<State<32>, &'static str> {
    let mut h = hash_blocks(circuit, h, 0, message, CompressionLayout::Standard)?;
    for word in &mut h {
        *word = commit_word(circuit, word.clone())?;
    }
    Ok(h)
}

/// Like [`hash_256s`], with a fixed four-byte prefix and a circuit-supplied
/// second personalization word. The salt stays zero. For recovery tree
/// addresses use [`hash_256s_leaf_at`] or [`hash_256s_node_at`].
///
/// # Errors
///
/// Rejects incomplete bytes, foreign wires or a full builder.
pub fn hash_256s_at(
    circuit: &mut BinaryCircuitBuilder,
    domain: [u8; 4],
    position: &[BinaryWire; 32],
    message: &[BinaryWire],
) -> Result<[[BinaryWire; 32]; 8], &'static str> {
    let mut personalization = [0; 8];
    personalization[..domain.len()].copy_from_slice(&domain);
    let mut h = initial_state_s(&personalization);
    h[7] = try_word(|bit| circuit.xor(&h[7][bit], &position[bit]))?;
    finish_256s(circuit, h, message)
}

/// Fixed parameters for a layer of a position-bound BLAKE2s tree.
#[derive(Clone, Copy, Debug)]
pub struct TreeDomain {
    /// The eight-byte personalization identifying the tree.
    pub personalization: [u8; 8],
    /// The first little-endian salt word. The upper three bytes are zero.
    pub layer: u8,
}

impl TreeDomain {
    /// BLAKE2s places salt in words 4 and 5, before personalization in 6 and 7.
    fn initial_state(
        self,
        circuit: &BinaryCircuitBuilder,
        position: &Word<32>,
    ) -> Result<State<32>, &'static str> {
        let mut h = initial_state_s(&self.personalization);
        h[4] = constant_word(u64::from(IV_S[4] ^ u32::from(self.layer)));
        h[5] = try_word(|bit| circuit.xor(&h[5][bit], &position[bit]))?;
        Ok(h)
    }
}

/// Hash a byte-aligned leaf with the tree's personalization and the little-endian
/// salt words `layer` and `position`. The message may span multiple blocks.
///
/// # Errors
///
/// Rejects incomplete bytes, foreign wires or a full builder.
pub fn hash_256s_leaf_at(
    circuit: &mut BinaryCircuitBuilder,
    domain: TreeDomain,
    position: &[BinaryWire; 32],
    message: &[BinaryWire],
) -> Result<[[BinaryWire; 32]; 8], &'static str> {
    let h = domain.initial_state(circuit, position)?;
    finish_256s(circuit, h, message)
}

/// Hash two 32-byte children at a tree position using the selected domain.
/// If `has_right` is zero, the message is `left` alone, and `right` has no effect.
///
/// # Errors
///
/// Rejects children of another length, foreign wires or a full builder.
pub fn hash_256s_node_at(
    circuit: &mut BinaryCircuitBuilder,
    domain: TreeDomain,
    position: &[BinaryWire; 32],
    children: [&[BinaryWire]; 2],
    has_right: &BinaryWire,
) -> Result<[[BinaryWire; 32]; 8], &'static str> {
    node_256s(circuit, domain, position, children, has_right, false)
}

/// [`hash_256s_node_at`], with temporary carries in the additions of the
/// compression if `temporary` is set. The inputs of the compression and its
/// committed digest are the same either way.
fn node_256s(
    circuit: &mut BinaryCircuitBuilder,
    domain: TreeDomain,
    position: &[BinaryWire; 32],
    children: [&[BinaryWire]; 2],
    has_right: &BinaryWire,
    temporary: bool,
) -> Result<[[BinaryWire; 32]; 8], &'static str> {
    PreparedNode::new(circuit, domain, position, children, has_right)?.compress(circuit, temporary)
}

/// Route a BLAKE2s authentication path one level toward the root.
///
/// Pass the position with this and all lower direction bits cleared.
/// Allocates the sibling's presence flag and then its digest, in
/// least-significant-bit-first order within each byte. If the incoming
/// digest is the right child, both children are hashed regardless of the
/// presence flag. Otherwise a missing sibling leaves only the left child.
///
/// Preparation can be copied at the same domain and layer. Compression
/// can be reused across layers.
///
/// The prepared state is internal to the gadget.
///
/// ```compile_fail
/// use halo2_gadgets::utilities::hinoki::blake2b::binary::PreparedNode;
/// ```
///
/// # Errors
/// Returns an error for foreign wires or a full builder.
pub fn hash_256s_path_level(
    circuit: &mut BinaryCircuitBuilder,
    domain: TreeDomain,
    position: &[BinaryWire; 32],
    direction: &BinaryWire,
    digest: &[[BinaryWire; 32]; DIGEST_WORDS],
) -> Result<[[BinaryWire; 32]; DIGEST_WORDS], &'static str> {
    path_level_256s(circuit, domain, position, direction, digest, false)
}

/// [`hash_256s_path_level`], with temporary carries in the additions of the
/// compression if `temporary` is set. The preparation, which allocates the
/// sibling and routes the children, is the same block either way.
fn path_level_256s(
    circuit: &mut BinaryCircuitBuilder,
    domain: TreeDomain,
    position: &[BinaryWire; 32],
    direction: &BinaryWire,
    digest: &[[BinaryWire; 32]; DIGEST_WORDS],
    temporary: bool,
) -> Result<[[BinaryWire; 32]; DIGEST_WORDS], &'static str> {
    let (words, _) = domain.personalization.as_chunks::<{ size_of::<u32>() }>();
    let [low, high] = words else {
        unreachable!("BLAKE2s personalization occupies two words");
    };
    let parameters = [
        usize::from(domain.layer),
        u32::from_le_bytes(*low) as usize,
        u32::from_le_bytes(*high) as usize,
    ];
    let inputs = [
        digest.as_flattened(),
        &position[..],
        core::slice::from_ref(direction),
    ];
    let mut wires = alloc::vec![BinaryWire::default(); PreparedNode::WIRES];
    circuit.repeated_block_with_inputs(&parameters, &inputs, &mut wires, prepare_path_level)?;
    PreparedNode::from_wires(wires).compress(circuit, temporary)
}

const BLAKE2S_CHILD_BITS: usize = DIGEST_WORDS * u32::BITS as usize;

/// Prepare the node from the level's inputs and allocate its sibling.
fn prepare_path_level(
    circuit: &mut BinaryCircuitBuilder,
    parameters: &[usize],
    inputs: &[&[BinaryWire]],
    outputs: &mut [BinaryWire],
) -> Result<(), &'static str> {
    #[cfg(test)]
    PATH_LEVEL_PREPARATIONS.with(|count| count.set(count.get() + 1));
    let (&[layer, low, high], &[digest, position, [direction]]) = (parameters, inputs) else {
        unreachable!("a path level has its domain, digest, position and direction");
    };
    let mut personalization = [0; 8];
    let (words, _) = personalization.as_chunks_mut::<{ size_of::<u32>() }>();
    words[0] = (low as u32).to_le_bytes();
    words[1] = (high as u32).to_le_bytes();
    let domain = TreeDomain {
        personalization,
        layer: layer as u8,
    };
    let position = position.try_into().expect("a position is one word");
    let present = circuit.input()?;
    // A right child always uses the full block: direction OR present.
    let full = circuit.assign(
        direction.clone().xor(&present)?,
        Some([direction.clone(), present]),
    )?;
    let mut children = Vec::with_capacity(2 * BLAKE2S_CHILD_BITS);
    for _ in 0..BLAKE2S_CHILD_BITS {
        children.push(circuit.input()?);
    }
    for (i, digest) in digest.iter().enumerate() {
        let sibling = &children[i];
        let difference = digest.clone().xor(sibling)?;
        let swap = circuit.assign(BinaryWire::default(), Some([difference, direction.clone()]))?;
        let left = digest.clone().xor(&swap)?;
        let right = sibling.clone().xor(&swap)?;
        children[i] = left;
        children.push(right);
    }
    let (left, right) = children.split_at(BLAKE2S_CHILD_BITS);
    let node = PreparedNode::new(circuit, domain, position, [left, right], &full)?;
    for (output, wire) in outputs
        .iter_mut()
        .zip(node.block.into_iter().chain(node.state))
    {
        *output = wire;
    }
    Ok(())
}

#[cfg(test)]
std::thread_local! {
    static PATH_LEVEL_PREPARATIONS: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

/// The wires read by the compression at the end of a tree node.
struct PreparedNode {
    block: Vec<BinaryWire>,
    state: Vec<BinaryWire>,
}

impl PreparedNode {
    const WIRES: usize = 2 * BLOCK_WORDS * u32::BITS as usize;

    fn new(
        circuit: &mut BinaryCircuitBuilder,
        domain: TreeDomain,
        position: &[BinaryWire; 32],
        [left, right]: [&[BinaryWire]; 2],
        has_right: &BinaryWire,
    ) -> Result<Self, &'static str> {
        if left.len() != BLAKE2S_CHILD_BITS || right.len() != BLAKE2S_CHILD_BITS {
            return Err("a BLAKE2s tree node has 32-byte children");
        }
        for wire in left.iter().chain(right).chain([has_right]) {
            circuit.validate(wire)?;
        }
        let mut h = domain.initial_state(circuit, position)?;
        // Give the layer byte and position fixed slots so all levels share rounds.
        for bit in &mut h[4][..u8::BITS as usize] {
            *bit = circuit.assign(core::mem::take(bit), None)?;
        }
        h[5] = commit_word(circuit, h[5].clone())?;
        let (block, state, words) = prepare(
            circuit,
            &mut h,
            &[left, right].concat(),
            BLAKE2S_CHILD_BITS / u8::BITS as usize,
            true,
            CompressionLayout::Recovery(has_right),
            None,
        )?;
        debug_assert_eq!(words, BLOCK_WORDS);
        Ok(Self { block, state })
    }

    /// Reassemble the wires returned by the gadget's preparation block.
    fn from_wires(mut block: Vec<BinaryWire>) -> Self {
        debug_assert_eq!(block.len(), Self::WIRES);
        let state = block.split_off(Self::WIRES / 2);
        Self { block, state }
    }

    /// Compress the node, and return its digest as [`hash_256s_node_at`]
    /// does. With `temporary`, every second carry of an addition is a
    /// temporary product. That is a parameter of the compression's block,
    /// so a node with temporary carries is never a copy of one without.
    ///
    /// # Errors
    ///
    /// Rejects foreign wires or a full builder.
    fn compress(
        self,
        circuit: &mut BinaryCircuitBuilder,
        temporary: bool,
    ) -> Result<[[BinaryWire; 32]; 8], &'static str> {
        let Self { block, state } = self;
        let mut h: State<32> =
            core::array::from_fn(|word| core::array::from_fn(|bit| state[word * 32 + bit].clone()));
        let layout = if temporary {
            temporary::FULL
        } else {
            CompressionLayout::Committed
        };
        // The gates before the compression are not part of the block that
        // repeats.
        circuit.projection_boundary();
        compress_prepared(circuit, &mut h, &block, &state, BLOCK_WORDS, true, layout)?;
        Ok(h)
    }
}

type State<const W: usize = WORD_BITS> = [Word<W>; DIGEST_WORDS];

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
        layout: CompressionLayout<'_>,
    ) -> Result<State, &'static str> {
        if suffix.is_empty() {
            return Err("BLAKE2b requires data after a non-final prefix");
        }
        hash_blocks(circuit, self.0.clone(), BLOCK_BYTES, suffix, layout)
    }
}

#[derive(Clone, Copy)]
enum CompressionLayout<'a> {
    Recovery(&'a BinaryWire),
    Standard,
    Chained,
    Aligned,
    /// Commit every chaining value, the digest among them, and end a block
    /// after each compression but not before the first. A later block then
    /// reads these compressions only through committed slots.
    Committed,
    Temporary(temporary::Block<'a>),
}

impl CompressionLayout<'_> {
    /// Whether the last compression of a hash in this layout commits every bit
    /// of the digest.
    fn commits_digest(self) -> bool {
        matches!(
            self,
            Self::Committed | Self::Temporary(temporary::Block::Full)
        )
    }
}

fn hash_blocks<const W: usize>(
    circuit: &mut BinaryCircuitBuilder,
    mut h: State<W>,
    prefix_bytes: usize,
    message: &[BinaryWire],
    layout: CompressionLayout<'_>,
) -> Result<State<W>, &'static str> {
    if !message.len().is_multiple_of(u8::BITS as usize) {
        return Err(if W == 32 {
            "BLAKE2s input must contain whole bytes"
        } else {
            "BLAKE2b input must contain whole bytes"
        });
    }
    if circuit.folds_constants() {
        for wire in message {
            circuit.validate(wire)?;
        }
    }
    // Both variants compress one final block even for an empty message.
    let block_bits = BLOCK_WORDS * W;
    let blocks = message.len().div_ceil(block_bits).max(1);
    for index in 0..blocks {
        let end = ((index + 1) * block_bits).min(message.len());
        let bits = &message[index * block_bits..end];
        let count = prefix_bytes + end / u8::BITS as usize;
        compress(circuit, &mut h, bits, count, index + 1 == blocks, layout)?;
    }
    Ok(h)
}

fn compress<const W: usize>(
    circuit: &mut BinaryCircuitBuilder,
    h: &mut State<W>,
    bits: &[BinaryWire],
    count: usize,
    last: bool,
    layout: CompressionLayout<'_>,
) -> Result<(), &'static str> {
    let (block, state, words) = prepare(circuit, h, bits, count, last, layout, None)?;
    if matches!(layout, CompressionLayout::Recovery(_)) {
        circuit.projection_boundary();
    }
    compress_prepared(circuit, h, &block, &state, words, last, layout)
}

/// The message block and the state that the compression of `bits` reads,
/// and how many words of the block it mixes, with the gates that `layout`
/// puts before the compression. The block of
/// [`CompressionLayout::Recovery`] is left open.
#[allow(clippy::type_complexity)]
fn prepare<const W: usize>(
    circuit: &mut BinaryCircuitBuilder,
    h: &mut State<W>,
    bits: &[BinaryWire],
    count: usize,
    last: bool,
    layout: CompressionLayout<'_>,
    suffix: Option<FinalBlockSuffix>,
) -> Result<(Vec<BinaryWire>, Vec<BinaryWire>, usize), &'static str> {
    // The message and the state are each written once, where they stay: a
    // wire is too large to build somewhere else and then move a word, and
    // again a block, at a time.
    let mut block_wires = Vec::with_capacity(BLOCK_WORDS * W);
    block_wires.extend_from_slice(bits.get(..BLOCK_WORDS * W).unwrap_or(bits));
    block_wires.resize(BLOCK_WORDS * W, BinaryWire::default());
    let block: &mut [Word<W>; BLOCK_WORDS] = (block_wires.as_chunks_mut::<W>().0)
        .try_into()
        .expect("the block has sixteen words");
    let iv = if W == 32 {
        let mut iv = IV_S;
        iv[COUNTER_WORD] ^= count as u32;
        iv[COUNTER_WORD + 1] ^= ((count as u64) >> 32) as u32;
        if last {
            iv[6] = !iv[6];
        }
        iv.map(u64::from)
    } else {
        compression_iv(count, last)
    };
    let mut state_wires = Vec::with_capacity(BLOCK_WORDS * W);
    state_wires.extend_from_slice(h.as_flattened());
    for word in iv {
        state_wires.extend((0..W).map(|bit| BinaryWire::constant(word >> bit & 1 != 0)));
    }
    let state: &mut [Word<W>; BLOCK_WORDS] = (state_wires.as_chunks_mut::<W>().0)
        .try_into()
        .expect("the state has sixteen words");
    if let Some(suffix) = suffix {
        let include = &bits[suffix.selector_bit];
        let start = suffix.prefix_bytes * u8::BITS as usize;
        for bit in &mut block.as_flattened_mut()[start..bits.len()] {
            *bit = circuit.and(bit, include)?;
        }
        // The counter starts at the longer message length. Select the
        // shorter count in the same branch that clears the suffix.
        let omit = include.clone().xor(&BinaryWire::constant(true))?;
        let different = count ^ suffix.prefix_bytes;
        for (i, bit) in state[DIGEST_WORDS + COUNTER_WORD].iter_mut().enumerate() {
            if (different as u64) >> i & 1 != 0 {
                *bit = circuit.assign(bit.clone().xor(&omit)?, None)?;
            }
        }
    }
    let words = match layout {
        CompressionLayout::Recovery(full) => {
            // Ironwood leaves always include rho. Reuse its wires directly when
            // the second half is unconditionally present.
            if full.constant_value() != Some(true) {
                for bit in block[BLOCK_WORDS / 2..].iter_mut().flatten() {
                    *bit = circuit.and(bit, full)?;
                }
            }
            // Starting at 32 bytes, toggle bits 5 and 6 together to select 64.
            let counter = &mut state[DIGEST_WORDS + COUNTER_WORD];
            for bit in &mut counter[5..=6] {
                *bit = circuit.assign(bit.clone().xor(full)?, None)?;
            }
            BLOCK_WORDS
        }
        CompressionLayout::Aligned if bits.len() == BLOCK_WORDS * W => {
            // Keep each aligned tree input in a committed slot.
            for bit in block.iter_mut().flatten() {
                *bit = circuit.assign(core::mem::take(bit), None)?;
            }
            let counter = &mut state[DIGEST_WORDS + COUNTER_WORD];
            *counter = commit_word(circuit, counter.clone())?;
            circuit.projection_boundary();
            BLOCK_WORDS
        }
        CompressionLayout::Temporary(plan) => plan.prepare(circuit, block, state, h, bits.len())?,
        _ => BLOCK_WORDS,
    };
    Ok((block_wires, state_wires, words))
}

/// Compress the message `block`, of which `words` words are mixed, from
/// the chaining value `h` and `state`, as [`prepare`] left them, and put
/// the next chaining value in `h`.
fn compress_prepared<const W: usize>(
    circuit: &mut BinaryCircuitBuilder,
    h: &mut State<W>,
    block: &[BinaryWire],
    state: &[BinaryWire],
    words: usize,
    last: bool,
    layout: CompressionLayout<'_>,
) -> Result<(), &'static str> {
    let all = DIGEST_WORDS * W;
    let [derived, committed, temporary] = match layout {
        CompressionLayout::Standard => [0; 3],
        // Keep intermediate bits as one expression when chaining blocks.
        CompressionLayout::Chained if !last => [1, 0, 0],
        CompressionLayout::Temporary(plan) => [0, plan.committed_bits(all), 1],
        _ => [0, all, 0],
    };
    // Retain the same message preparation and commitments at block
    // boundaries while selecting the ordinary mixer for this benchmark.
    #[cfg(feature = "benchmark-committed-carries")]
    let temporary = if circuit.benchmark_committed_carries() {
        0
    } else {
        temporary
    };
    let parameters = [derived, committed, temporary];
    let inputs = [&block[..words * W], h.as_flattened(), state];
    let mut next = vec![BinaryWire::constant(false); DIGEST_WORDS * W];
    let outputs = &mut next[..];
    let standard = matches!(layout, CompressionLayout::Standard);
    if standard && !circuit.compression_blocks() {
        mix_and_feed_forward::<W>(circuit, &parameters, &inputs, outputs)?;
    } else {
        if standard {
            // What came before, such as the inputs of the hash, is not part
            // of the block that repeats.
            circuit.projection_boundary();
        }
        circuit.repeated_block(&parameters, &inputs, outputs, compression_body(W))?;
    }
    // The next chaining value takes the place of this one, a bit at a time.
    h.as_flattened_mut().swap_with_slice(&mut next);
    Ok(())
}

/// The function that builds a compression of `bits`-bit words as a block
/// of its own.
///
/// A builder tells blocks apart by the address of their function. The
/// compiler may give a function with a parameter one copy in each crate
/// that uses it, each with an address of its own. This one has no
/// parameter and is not inlined, so every caller gets the same two
/// addresses.
#[inline(never)]
fn compression_body(bits: usize) -> hinoki::BlockBody {
    if bits == 32 {
        mix_and_feed_forward::<32>
    } else {
        mix_and_feed_forward::<64>
    }
}

/// The functions that build a compression as a block of its own, of
/// BLAKE2b and of BLAKE2s: what the hashes here pass to
/// [`BinaryCircuitBuilder::repeated_block`]. A caller that builds blocks
/// ahead of a circuit names the function of each by its place here.
pub fn compression_bodies() -> [hinoki::BlockBody; 2] {
    [compression_body(64), compression_body(32)]
}

/// The kinds of mix, as [`mix`] takes them.
const STANDARD_MIX: usize = 0;
const TEMPORARY_MIX: usize = 1;
const LAST_TEMPORARY_MIX: usize = 2;

/// One mix of a compression, as a part that a circuit repeats. `inputs`
/// holds the four words of the state that it mixes and then its two message
/// words, either of which may be absent. `parameters` holds the kind of mix.
/// `outputs` gets the four words.
fn mix<const W: usize>(
    circuit: &mut BinaryCircuitBuilder,
    parameters: &[usize],
    inputs: &[&[BinaryWire]],
    outputs: &mut [BinaryWire],
) -> Result<(), &'static str> {
    let (&[kind], &[a, b, c, d, first, second]) = (parameters, inputs) else {
        return Err("a mix has one parameter and six inputs");
    };
    fn word<const W: usize>(bits: &[BinaryWire]) -> Option<&Word<W>> {
        bits.try_into().ok()
    }
    let (Some(a), Some(b), Some(c), Some(d)) =
        (word::<W>(a), word::<W>(b), word::<W>(c), word::<W>(d))
    else {
        return Err("a mix takes four words of the state");
    };
    let mixing = match kind {
        TEMPORARY_MIX | LAST_TEMPORARY_MIX => Mixing::Temporary {
            final_use: kind == LAST_TEMPORARY_MIX,
        },
        _ => Mixing::Standard,
    };
    let rotations = if W == 32 {
        BLAKE2S_ROTATIONS
    } else {
        BLAKE2B_ROTATIONS
    };
    let mut state = [a.clone(), b.clone(), c.clone(), d.clone()];
    let message = [word::<W>(first), word::<W>(second)];
    mixing.mix(circuit, &mut state, [0, 1, 2, 3], message, rotations)?;
    // Each word is exchanged with what its output held, a word at a time.
    for (output, word) in outputs.as_chunks_mut::<W>().0.iter_mut().zip(&mut state) {
        core::mem::swap(output, word);
    }
    Ok(())
}

/// The rounds of a compression and its next chaining value. `inputs` holds
/// the message, the chaining value and the initial state. `parameters` says
/// whether to derive the output bits, how many of them to commit, and whether
/// to use temporary products.
fn mix_and_feed_forward<const W: usize>(
    circuit: &mut BinaryCircuitBuilder,
    parameters: &[usize],
    inputs: &[&[BinaryWire]],
    outputs: &mut [BinaryWire],
) -> Result<(), &'static str> {
    let (&[derived, committed, temporary], &[block, h, state]) = (parameters, inputs) else {
        return Err("a compression has three parameters and three inputs");
    };
    let block = block.as_chunks::<W>().0;
    let mut state = state.as_chunks::<W>().0.to_vec();
    let rounds = if W == 32 { SIGMA.len() } else { ROUNDS };
    // A standard mix differs from the one before it in its wires and in
    // little else, so each kind of mix is built once and then repeated.
    // A mix that may get a word addition is not, since a part that gets
    // one is built every time. With temporary products a mix is repeated
    // too: the word it keeps XORing is named, so its inputs have the forms
    // that an earlier mix of its place had.
    let mut mixed = vec![BinaryWire::default(); MIX_COLUMNS[0].len() * W];
    for round in 0..rounds {
        let order = SIGMA[round % SIGMA.len()];
        for (lane, positions) in MIX_COLUMNS.into_iter().enumerate() {
            let pair = order.as_chunks::<2>().0[lane];
            // The last four mixes are the diagonal step of the final round.
            let last = round + 1 == rounds && lane >= MIX_COLUMNS.len() / 2;
            let mixing = match temporary {
                1 if last => LAST_TEMPORARY_MIX,
                1 => TEMPORARY_MIX,
                _ => STANDARD_MIX,
            };
            let message = pair.map(|i| block.get(i).map_or(&[][..], |word| &word[..]));
            let [a, b, c, d] = positions.map(|word| &state[word][..]);
            let inputs = [a, b, c, d, message[0], message[1]];
            if mixing != STANDARD_MIX || circuit.word_additions_left() == [0; 2] {
                circuit.repeated_part(&[mixing], &inputs, &mut mixed, mix::<W>)?;
            } else {
                mix::<W>(circuit, &[mixing], &inputs, &mut mixed)?;
            }
            // A word is exchanged with the one it replaces, which the next
            // mix overwrites: that moves it whole and drops nothing.
            for (word, bits) in positions.into_iter().zip(mixed.as_chunks_mut::<W>().0) {
                core::mem::swap(&mut state[word], bits);
            }
        }
    }
    let (low, high) = state.as_flattened().split_at(h.len());
    for (i, output) in outputs.iter_mut().enumerate() {
        let next = h[i].clone().xor(&low[i])?.xor(&high[i])?;
        *output = if derived != 0 {
            circuit.derive(next)?
        } else if i < committed {
            circuit.assign(next, None)?
        } else {
            next
        };
    }
    Ok(())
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
    suffix: Option<FinalBlockSuffix>,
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

    /// Use the same suffix specification as
    /// [`super::Blake2bHasher::hash_with_suffix`] did at synthesis.
    /// Binding the call then uses the selected final-block length.
    pub fn set_suffix(&mut self, suffix: FinalBlockSuffix) -> Result<(), &'static str> {
        suffix.validate(self.message_bytes())?;
        self.suffix = Some(suffix);
        Ok(())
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

    /// Bind the hash as in [`Self::bind`], laid out so that equal hashes can share one
    /// projection under [`BinaryCircuitBuilder::with_aligned_projection`].
    ///
    /// The hash checks the same relation over the same inputs and cells. It commits
    /// the chaining value of every compression, where [`Self::bind`] commits only the
    /// digest, and ends a block after each compression. The message inputs are in
    /// the block of the first compression. No later block then reads a derived wire
    /// of these blocks, which a group needs, and hashes with the same length,
    /// personalization and suffix specification have the same blocks.
    ///
    /// Call this at a [`BinaryCircuitBuilder::projection_boundary`], and with no
    /// word additions left to spend, since a group holds none. The key digest and
    /// the proofs differ from those of [`Self::bind`].
    ///
    /// # Errors
    ///
    /// Returns the errors of [`Self::bind`].
    pub fn bind_grouped(&self, circuit: &mut BinaryCircuitBuilder) -> Result<(), &'static str> {
        self.bind_in(circuit, CompressionLayout::Committed)
            .map(drop)
    }

    /// Bind the hash as in [`Self::bind`], with temporary carries in its additions,
    /// as [`temporary::hash`] has them.
    ///
    /// The hash checks the same relation over the same inputs and cells. Every
    /// second carry of an addition is a temporary product, which takes no committed
    /// bit, and each compression is a block that reads committed slots only. It
    /// takes no word addition. The key digest and the proofs differ from those of
    /// [`Self::bind`].
    ///
    /// # Errors
    ///
    /// Returns the errors of [`Self::bind`].
    pub fn bind_temporary(&self, circuit: &mut BinaryCircuitBuilder) -> Result<(), &'static str> {
        self.bind_in(circuit, temporary::FULL).map(drop)
    }

    /// The cells that [`Self::bind`] binds, each with the number of bits
    /// bound to it: four for a preimage nibble and 64 for a digest word.
    pub fn bindings(&self) -> impl Iterator<Item = (CellAddress, usize)> + '_ {
        let preimage = self.preimage.iter().map(|&cell| (cell, NIBBLE_BITS));
        preimage.chain(self.digest.iter().map(|&cell| (cell, WORD_BITS)))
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
        self.bind_in(circuit, CompressionLayout::Standard)
    }

    /// Bind the hash with its compressions in `layout`, and return its input wires.
    fn bind_in(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        layout: CompressionLayout<'_>,
    ) -> Result<Vec<BinaryWire>, &'static str> {
        let message = (0..self.preimage.len() * NIBBLE_BITS)
            .map(|_| circuit.input())
            .collect::<Result<Vec<_>, _>>()?;
        for (&cell, bits) in self.preimage.iter().zip(message.chunks_exact(NIBBLE_BITS)) {
            circuit.bind_with_context(cell, bits, &self.personalization)?;
        }
        let digest = hash_in(
            circuit,
            &self.personalization,
            &message,
            layout,
            self.suffix,
        )?;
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
                    suffix: None,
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
    use crate::utilities::hinoki::blake2b::{Blake2bConfig, Blake2bHasher, CheckedNibble};

    const PERSONALIZATION: &[u8; PERSONALIZATION_BYTES] = b"halo2:BLAKE2b-ok";
    const DOMAIN: &[u8] = b"halo2_gadgets captured BLAKE2b test";
    const ROW_LOG: u32 = 9;
    const PROFILE: OpeningProfile<'static> = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    const LANES: usize = 2;
    /// Three bytes whose six nibbles all differ.
    const MESSAGE: [u8; 3] = [0x21, 0x43, 0x65];
    /// Ironwood's external rivk prefix contains the key and domain byte.
    const KEY_BYTES: usize = 32;
    const RIVK_PREFIX_BYTES: usize = KEY_BYTES + 1;
    const RIVK_MESSAGE_BYTES: usize = RIVK_PREFIX_BYTES + 2 * KEY_BYTES;
    const LEGACY_DOMAIN: u8 = 0x08;
    const BONSAI_DOMAIN: u8 = 0x0e;
    const RIVK_DOMAIN_OFFSET: usize = KEY_BYTES * u8::BITS as usize;
    const RIVK_SUFFIX: FinalBlockSuffix = FinalBlockSuffix::new(
        RIVK_PREFIX_BYTES,
        RIVK_DOMAIN_OFFSET + (BONSAI_DOMAIN & !LEGACY_DOMAIN).trailing_zeros() as usize,
    );

    #[test]
    fn one_final_block_hashes_the_selected_message_length() {
        const MESSAGE_BITS: usize = RIVK_MESSAGE_BYTES * u8::BITS as usize;
        for layout in [CompressionLayout::Standard, temporary::FULL] {
            let mut builder = BinaryCircuitBuilder::new()
                .with_constant_folding()
                .with_compression_blocks()
                .require_aligned_projection();
            let wires: Vec<_> = (0..MESSAGE_BITS)
                .map(|_| builder.input().unwrap())
                .collect();
            let digest = hash_in(
                &mut builder,
                PERSONALIZATION,
                &wires,
                layout,
                Some(RIVK_SUFFIX),
            )
            .unwrap();
            let digest_slots: Vec<_> = digest
                .iter()
                .flatten()
                .map(|wire| builder.wire_index(wire).unwrap())
                .collect();
            let compiled = builder.build().unwrap();
            assert_eq!(compiled.input_count(), MESSAGE_BITS);
            // Use identical nonzero suffix bytes for both children to
            // check that the short one masks them and sets its own count.
            for (domain, len) in [
                (LEGACY_DOMAIN, RIVK_PREFIX_BYTES),
                (BONSAI_DOMAIN, RIVK_MESSAGE_BYTES),
            ] {
                let mut bytes = [0xa5; RIVK_MESSAGE_BYTES];
                bytes[KEY_BYTES] = domain;
                let witness = compiled
                    .evaluate(&message_bits(&bytes).collect::<Vec<_>>())
                    .unwrap();
                let digest = blake2b_simd::Params::new()
                    .personal(PERSONALIZATION)
                    .hash(&bytes[..len]);
                assert!(
                    digest_slots
                        .iter()
                        .map(|&i| witness[i])
                        .eq(message_bits(digest.as_bytes()))
                );
            }
        }
    }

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
                let words = layouter.assign_region(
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
                                Some((forged, digest)) if forged == call => hasher.assign_capture(
                                    capture,
                                    preimage.iter().map(CheckedNibble::cell),
                                    Value::known(digest),
                                )?,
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
                            Some((forged, digest)) if forged == call => hasher.assign_capture(
                                capture,
                                preimage.iter().map(CheckedNibble::cell),
                                Value::known(digest),
                            )?,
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

    /// Captures a spending-key hash over the short prefix of a full message.
    struct CapturedShortHash([u8; RIVK_MESSAGE_BYTES]);

    impl Claims for CapturedShortHash {
        fn instance(&self) -> Vec<pallas::Base> {
            digest_words(&self.0[..RIVK_PREFIX_BYTES])
                .into_iter()
                .map(pallas::Base::from)
                .collect()
        }
    }

    impl Circuit<pallas::Base> for CapturedShortHash {
        type Config = <Captured as Circuit<pallas::Base>>::Config;
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self([0; RIVK_MESSAGE_BYTES])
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
            let bytes = self.0.map(Value::known);
            let words = layouter.assign_region(
                || "captured short hash",
                |mut region| {
                    let mut hasher = Blake2bHasher::new(&lanes[0], &mut region)?;
                    let preimage = hasher.assign_preimage(&bytes)?;
                    let cells: Vec<_> = preimage
                        .iter()
                        .map(|nibble| nibble.cell().clone())
                        .collect();
                    hasher.hash_with_suffix(PERSONALIZATION, &cells, RIVK_SUFFIX)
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
        key_with_binary(circuit, bind(hashes))
    }

    fn key_with_binary(circuit: &impl Claims, binary: BinaryCircuit) -> Result<HinokiKey, String> {
        HinokiKey::from_circuit_with_separated_binary(
            ROW_LOG,
            circuit,
            DOMAIN,
            InstanceShape::new([vec![InstanceValue::Field; circuit.instance().len()]]),
            binary,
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
    fn captured_short_final_block_requires_matching_suffix() {
        // Keep the suffix nonzero so the binding must omit it.
        let mut message = [0xa5; RIVK_MESSAGE_BYTES];
        message[KEY_BYTES] = LEGACY_DOMAIN;
        let circuit = CapturedShortHash(message);
        let [hash]: [CapturedHash; 1] = captured(&circuit).try_into().unwrap();
        assert_eq!(hash.message_bytes(), RIVK_MESSAGE_BYTES);
        let inputs: Vec<_> = message_bits(&message).collect();

        let accepts_with_suffix = |suffix| {
            let mut hash = hash.clone();
            if let Some(suffix) = suffix {
                hash.set_suffix(suffix).unwrap();
            }
            let mut builder = BinaryCircuitBuilder::new().with_constant_folding();
            hash.bind_temporary(&mut builder).unwrap();
            let key = key_with_binary(&circuit, builder.build().unwrap()).unwrap();
            accepts(&key, &circuit, &inputs)
        };
        assert!(accepts_with_suffix(Some(RIVK_SUFFIX)));
        assert!(!accepts_with_suffix(None), "accepted without set_suffix");

        // Select a bit that is set in the spending-key domain, so this binding
        // computes the digest over all 97 bytes.
        let full_length_suffix = FinalBlockSuffix::new(
            RIVK_PREFIX_BYTES,
            RIVK_DOMAIN_OFFSET + LEGACY_DOMAIN.trailing_zeros() as usize,
        );
        assert!(
            !accepts_with_suffix(Some(full_length_suffix)),
            "accepted a binding configured to hash the full message"
        );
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
    fn grouped_hashes_share_a_projection_and_bind_the_same_cells() {
        // Eight calls of one length, one of another, and one bound as usual.
        let mut messages: Vec<Vec<u8>> = (0..8).map(|call| vec![call, 1, 2, 3, 4]).collect();
        messages.push(vec![5, 6]);
        messages.push(MESSAGE.to_vec());
        let circuit = Captured {
            regions: vec![(0, messages.clone())],
            forged: None,
        };
        let hashes = captured(&circuit);
        let (grouped, plain) = hashes.split_at(hashes.len() - 1);
        let mut builder = BinaryCircuitBuilder::new()
            .with_constant_folding()
            .require_aligned_projection();
        for hash in grouped {
            hash.bind_grouped(&mut builder).unwrap();
        }
        builder = builder.with_word_additions(usize::MAX, usize::MAX);
        plain[0].bind(&mut builder).unwrap();
        let binary = builder.build().unwrap();
        // The eight equal calls are one group. The call of another length has
        // another length counter, and so another block.
        let projection = binary.aligned_projection().unwrap();
        assert_eq!((projection.groups, projection.grouped_blocks), (1, 8));
        // The inputs are the bits of the preimages, as they are for `bind`.
        let inputs = circuit.inputs();
        assert_eq!(binary.input_count(), inputs.len());
        assert_eq!(binary.input_count(), bind(&hashes).input_count());

        let instance = circuit.instance();
        let key = HinokiKey::from_circuit_with_separated_binary(
            ROW_LOG,
            &circuit,
            DOMAIN,
            InstanceShape::new([vec![InstanceValue::Field; instance.len()]]),
            binary,
            PROFILE,
        )
        .unwrap();
        let proof = key
            .prove_circuit_with_binary(&circuit, &[&instance], &inputs)
            .unwrap();
        assert!(key.verify(&[&instance], &proof));
        let mut start = 0;
        for (call, message) in messages.iter().enumerate() {
            // The proof is of no other digest for this call.
            let mut other = instance.clone();
            other[call * DIGEST_WORDS + call % DIGEST_WORDS] += pallas::Base::ONE;
            assert!(!key.verify(&[&other], &proof), "call {call}");
            // Nor does the call hash other bits than its captured preimage.
            let bits = message.len() * u8::BITS as usize;
            for bit in [0, bits / 2, bits - 1] {
                let mut changed = inputs.clone();
                changed[start + bit] ^= true;
                assert!(!accepts(&key, &circuit, &changed), "call {call} bit {bit}");
            }
            start += bits;
        }
        // Two calls of the group have the same gates. Each still hashes its own cells.
        let bits = messages[0].len() * u8::BITS as usize;
        let mut exchanged = inputs.clone();
        let (first, rest) = exchanged.split_at_mut(bits);
        first.swap_with_slice(&mut rest[..bits]);
        assert!(!accepts(&key, &circuit, &exchanged));
    }

    #[test]
    fn grouped_hashes_reject_a_digest_that_is_not_the_hash_of_the_captured_preimage() {
        // Messages of two blocks take more rows than the other tests have.
        const ROW_LOG: u32 = 13;
        const CALLS: u8 = 8;
        // Eight messages of two blocks, so that each call has a chaining value
        // between its compressions, which the grouped layout commits.
        let message = |call: u8| -> Vec<u8> {
            (0..BLOCK_BYTES as u8 + 2)
                .map(|byte| byte.wrapping_mul(call + 3))
                .collect()
        };
        let honest = Captured {
            regions: vec![(0, (0..CALLS).map(message).collect())],
            forged: None,
        };
        let (lanes, _) = Captured::configure(&mut ConstraintSystem::default());
        let capture = lanes[0].binary_capture().unwrap();
        let hashes = CapturedHashes::from_circuit(ROW_LOG, &honest, capture).unwrap();
        let mut builder = BinaryCircuitBuilder::new()
            .with_constant_folding()
            .require_aligned_projection();
        for hash in &hashes {
            hash.bind_grouped(&mut builder).unwrap();
        }
        let binary = builder.build().unwrap();
        // The first compressions are one group and the last compressions another.
        let projection = binary.aligned_projection().unwrap();
        assert_eq!((projection.groups, projection.grouped_blocks), (2, 16));
        let key = HinokiKey::from_circuit_with_separated_binary(
            ROW_LOG,
            &honest,
            DOMAIN,
            InstanceShape::new([vec![InstanceValue::Field; honest.instance().len()]]),
            binary,
            PROFILE,
        )
        .unwrap();
        assert!(accepts(&key, &honest, &honest.inputs()));

        // This relation alone accepts any digest, so only the binding can reject one.
        let forge = |call: u8, digest| {
            let forged = Captured {
                forged: Some((usize::from(call), digest)),
                ..honest.clone()
            };
            MockProver::run(ROW_LOG, &forged, vec![forged.instance()])
                .unwrap()
                .assert_satisfied();
            forged
        };
        for call in 0..CALLS {
            // A digest that differs from the hash in one word.
            let mut digest = digest_words(&message(call));
            digest[usize::from(call) % DIGEST_WORDS] ^= 1;
            let forged = forge(call, digest);
            assert!(!accepts(&key, &forged, &honest.inputs()), "call {call}");
        }
        // The hash of a preimage that differs from the captured one in a byte of
        // the first block or of the last.
        for call in [0, 3, CALLS - 1] {
            for byte in [usize::from(call), BLOCK_BYTES + 1] {
                let mut other = message(call);
                other[byte] ^= 0x10;
                let forged = forge(call, digest_words(&other));
                let mut given: Vec<_> = honest.messages().cloned().collect();
                given[usize::from(call)] = other;
                // The prover may give the binary circuit either preimage.
                for inputs in [honest.inputs(), binary_inputs(&given)] {
                    assert!(!accepts(&key, &forged, &inputs), "call {call} byte {byte}");
                }
            }
        }
    }

    /// The hashes with temporary carries are the hashes of [`CapturedHash::bind`]:
    /// of the captured preimages, under their personalization, to the captured
    /// digests. The lengths are those of the PRFexpand calls of a payment, and
    /// those on both sides of the end of a block.
    #[test]
    fn hashes_with_temporary_carries_bind_the_captured_preimages_and_digests() {
        // Messages of two blocks take more rows than the other tests have.
        const ROW_LOG: u32 = 13;
        const LENGTHS: [usize; 8] = [
            33,
            65,
            65,
            97,
            BLOCK_BYTES - 1,
            BLOCK_BYTES,
            BLOCK_BYTES + 1,
            169,
        ];
        let message = |call: usize| -> Vec<u8> {
            (0..LENGTHS[call])
                .map(|byte| (byte as u8).wrapping_mul(call as u8 + 3) ^ 0x5a)
                .collect()
        };
        let honest = Captured {
            regions: vec![(0, (0..LENGTHS.len()).map(message).collect())],
            forged: None,
        };
        let (lanes, _) = Captured::configure(&mut ConstraintSystem::default());
        let capture = lanes[0].binary_capture().unwrap();
        let hashes = CapturedHashes::from_circuit(ROW_LOG, &honest, capture).unwrap();
        let lengths: Vec<_> = hashes.iter().map(CapturedHash::message_bytes).collect();
        assert_eq!(lengths, LENGTHS);
        let temporary = |hashes: &[CapturedHash]| {
            let mut builder = BinaryCircuitBuilder::new()
                .with_constant_folding()
                .require_aligned_projection();
            for hash in hashes {
                hash.bind_temporary(&mut builder).unwrap();
            }
            builder.build().unwrap()
        };
        let key_of = |hashes: &[CapturedHash]| {
            HinokiKey::from_circuit_with_separated_binary(
                ROW_LOG,
                &honest,
                DOMAIN,
                InstanceShape::new([vec![InstanceValue::Field; honest.instance().len()]]),
                temporary(hashes),
                PROFILE,
            )
        };
        let binary = temporary(&hashes);
        // The inputs are the bits of the preimages and the cells are the captured
        // ones, as they are for `bind`, in fewer bits.
        let plain = bind(&hashes);
        assert_eq!(binary.input_count(), honest.inputs().len());
        assert_eq!(binary.input_count(), plain.input_count());
        let cells = |circuit: &BinaryCircuit| {
            let mut cells: Vec<_> = circuit.bindings().collect();
            cells.sort_unstable();
            cells
        };
        assert_eq!(cells(&binary), cells(&plain));
        let key = key_of(&hashes).unwrap();
        // The claimed digests are those of the native hash.
        assert!(accepts(&key, &honest, &honest.inputs()));

        // This relation alone accepts any digest, so only the binding can reject one.
        let forge = |call: usize, digest| {
            let forged = Captured {
                forged: Some((call, digest)),
                ..honest.clone()
            };
            MockProver::run(ROW_LOG, &forged, vec![forged.instance()])
                .unwrap()
                .assert_satisfied();
            forged
        };
        for call in 0..LENGTHS.len() {
            // A digest that differs from the hash in one bit of one word.
            let mut digest = digest_words(&message(call));
            digest[call % DIGEST_WORDS] ^= 1 << (9 * call);
            let forged = forge(call, digest);
            assert!(!accepts(&key, &forged, &honest.inputs()), "call {call}");
            // The hash of a preimage that differs from the captured one in its
            // first byte, in its last, or on either side of the end of a block.
            let last = LENGTHS[call] - 1;
            for byte in [0, BLOCK_BYTES - 1, BLOCK_BYTES, last] {
                if byte > last {
                    continue;
                }
                let mut other = message(call);
                other[byte] ^= 0x10;
                let forged = forge(call, digest_words(&other));
                let mut given: Vec<_> = honest.messages().cloned().collect();
                given[call] = other;
                // The prover may give the binary circuit either preimage.
                for inputs in [honest.inputs(), binary_inputs(&given)] {
                    assert!(!accepts(&key, &forged, &inputs), "call {call} byte {byte}");
                }
            }
        }
        // Two calls of one length have the same gates. Each still hashes its own cells.
        assert_eq!(LENGTHS[1], LENGTHS[2]);
        let mut exchanged: Vec<_> = honest.messages().cloned().collect();
        exchanged.swap(1, 2);
        assert!(!accepts(&key, &honest, &binary_inputs(&exchanged)));
        // A hash bound to other cells is not the hash that the field circuit claims.
        let misbind: [fn(&mut CapturedHash); 2] = [
            |hash| hash.digest.swap(0, 1),
            |hash| hash.preimage.swap(0, 1),
        ];
        for (case, misbind) in misbind.into_iter().enumerate() {
            for call in [0, LENGTHS.len() - 1] {
                let mut misbound = hashes.clone();
                misbind(&mut misbound[call]);
                let key = key_of(&misbound).unwrap();
                assert!(
                    !accepts(&key, &honest, &honest.inputs()),
                    "case {case} call {call}"
                );
            }
        }
        // The cells carry the personalization that the field circuit hashed under.
        // A hash under another has no key.
        for call in [0, LENGTHS.len() - 1] {
            let mut other = hashes.clone();
            other[call].personalization[PERSONALIZATION_BYTES - 1] ^= 1;
            assert_eq!(
                key_of(&other).err().unwrap(),
                "binary binding context differs from the configured advice column"
            );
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
    fn tree_nodes_require_two_digest_sized_inputs() {
        let mut builder = BinaryCircuitBuilder::new();
        let position = constant_word(0);
        let child_bits = BLAKE2S_CHILD_BITS;
        let child = alloc::vec![BinaryWire::default(); child_bits];
        for len in [0, child_bits - 1, child_bits + 1] {
            let other = alloc::vec![BinaryWire::default(); len];
            for children in [[&child[..], &other[..]], [&other[..], &child[..]]] {
                for present in [false, true] {
                    assert!(
                        hash_256s_node_at(
                            &mut builder,
                            TreeDomain {
                                personalization: [0; 8],
                                layer: 0
                            },
                            &position,
                            children,
                            &BinaryWire::constant(present)
                        )
                        .is_err()
                    );
                }
            }
        }
    }

    /// The digest of `hash` for a message, a position and a flag that are all inputs.
    fn evaluate_256s(
        message: &[u8],
        position: u32,
        flag: bool,
        hash: impl FnOnce(
            &mut BinaryCircuitBuilder,
            &[BinaryWire],
            &Word<32>,
            &BinaryWire,
        ) -> Result<State<32>, &'static str>,
    ) -> Vec<bool> {
        let mut builder = BinaryCircuitBuilder::new().with_constant_folding();
        let mut inputs: Vec<_> = message_bits(message).collect();
        let message: Vec<_> = inputs.iter().map(|_| builder.input().unwrap()).collect();
        let address = array::from_fn(|_| builder.input().unwrap());
        let wire = builder.input().unwrap();
        inputs.extend((0..32).map(|bit| position >> bit & 1 == 1));
        inputs.push(flag);
        let digest = hash(&mut builder, &message, &address, &wire).unwrap();
        let slots = digest.map(|word| word.map(|bit| builder.wire_index(&bit).unwrap()));
        let bits = builder.build().unwrap().evaluate(&inputs).unwrap();
        slots.into_iter().flatten().map(|slot| bits[slot]).collect()
    }

    #[test]
    fn a_full_leaf_reuses_the_second_half_of_the_block() {
        let domain = TreeDomain {
            personalization: *b"ZcashIRW",
            layer: 255,
        };
        let block: [u8; 64] = array::from_fn(|i| i as u8);
        let hash = |fixed: bool| {
            let mut slots = 0;
            let digest = evaluate_256s(&block, 37, true, |circuit, message, position, flag| {
                let (left, right) = message.split_at(message.len() / 2);
                let full = BinaryWire::constant(true);
                let present = if fixed { &full } else { flag };
                let digest = hash_256s_node_at(circuit, domain, position, [left, right], present)?;
                slots = circuit.bit_count();
                Ok(digest)
            });
            (digest, slots)
        };
        let (leaf, fixed) = hash(true);
        let (node, conditional) = hash(false);
        assert_eq!(leaf, node);
        assert_eq!(fixed + 256, conditional);
    }

    #[test]
    fn salted_node_matches_blake2s() {
        // Python hashlib.blake2s with salt = struct.pack("<II", layer, position).
        let domain = TreeDomain {
            personalization: *b"testTree",
            layer: 3,
        };
        let position = 0x8123_4560;
        let block: [u8; 64] = array::from_fn(|i| i as u8);
        let vectors: [(bool, [u8; 32]); 2] = [
            (
                false,
                [
                    234, 123, 62, 166, 120, 219, 92, 76, 63, 182, 163, 213, 168, 27, 120, 133, 56,
                    241, 194, 79, 12, 211, 61, 255, 117, 33, 255, 180, 194, 132, 174, 97,
                ],
            ),
            (
                true,
                [
                    24, 84, 32, 160, 44, 252, 173, 125, 72, 181, 139, 7, 68, 214, 52, 175, 141, 35,
                    102, 75, 254, 174, 127, 68, 104, 32, 139, 182, 166, 152, 234, 25,
                ],
            ),
        ];
        for (present, expected) in vectors {
            let actual = evaluate_256s(
                &block,
                position,
                present,
                |circuit, message, position, has_right| {
                    let (left, right) = message.split_at(message.len() / 2);
                    hash_256s_node_at(circuit, domain, position, [left, right], has_right)
                },
            );
            assert_eq!(actual, message_bits(&expected).collect::<Vec<_>>());
        }
    }

    #[test]
    fn copied_and_fresh_path_levels_match_native_roots() {
        const DIGEST_BYTES: usize = BLAKE2S_CHILD_BITS / u8::BITS as usize;
        const PERSONALIZATION: [u8; 8] = *b"testTree";

        let cases = [
            (PERSONALIZATION, [3, 4], 0x8123_4560u32, [false, true], 2),
            (PERSONALIZATION, [3, 4], 0x1234_5671, [false, false], 0),
            (*b"bestTree", [3, 4], 0x2345_6782, [true, false], 2),
            (*b"testNode", [3, 4], 0x3456_7893, [true, true], 2),
            (PERSONALIZATION, [5, 4], 0x4567_89a0, [true, false], 1),
        ];
        let mut builder = BinaryCircuitBuilder::new().with_constant_folding();
        let mut inputs = Vec::new();
        let mut roots = Vec::new();
        for (case, (personalization, layers, position, flags, builds)) in
            cases.into_iter().enumerate()
        {
            PATH_LEVEL_PREPARATIONS.with(|count| count.set(0));
            let mut expected = array::from_fn::<_, DIGEST_BYTES, _>(|i| (i + case) as u8);
            inputs.extend(message_bits(&expected));
            let mut digest = array::from_fn(|_| array::from_fn(|_| builder.input().unwrap()));
            let mut address: Word<32> = array::from_fn(|_| builder.input().unwrap());
            inputs.extend((0..u32::BITS).map(|bit| position >> bit & 1 == 1));

            let mut node_position = position;
            for (depth, (layer, present)) in layers.into_iter().zip(flags).enumerate() {
                let direction = core::mem::take(&mut address[depth]);
                let domain = TreeDomain {
                    personalization,
                    layer,
                };
                digest = hash_256s_path_level(&mut builder, domain, &address, &direction, &digest)
                    .unwrap();

                let sibling =
                    array::from_fn::<_, DIGEST_BYTES, _>(|i| u8::MAX - (i + case + depth) as u8);
                inputs.push(present);
                inputs.extend(message_bits(&sibling));

                let mask = 1 << depth;
                let right = node_position & mask != 0;
                node_position &= !mask;
                let mut salt = [0; blake2s_simd::SALTBYTES];
                let (height, start) = salt.split_at_mut(size_of::<u32>());
                height.copy_from_slice(&u32::from(layer).to_le_bytes());
                start.copy_from_slice(&node_position.to_le_bytes());
                let mut state = blake2s_simd::Params::new()
                    .personal(&personalization)
                    .salt(&salt)
                    .to_state();
                if right {
                    state.update(&sibling).update(&expected);
                } else {
                    state.update(&expected);
                    if present {
                        state.update(&sibling);
                    }
                }
                expected.copy_from_slice(state.finalize().as_bytes());
            }
            assert_eq!(
                PATH_LEVEL_PREPARATIONS.with(core::cell::Cell::get),
                builds,
                "preparation callbacks for path {case}",
            );
            let slots = digest.map(|word| word.map(|bit| builder.wire_index(&bit).unwrap()));
            roots.push((slots, expected));
        }
        let bits = builder.build().unwrap().evaluate(&inputs).unwrap();
        for (case, (slots, expected)) in roots.into_iter().enumerate() {
            let actual: Vec<_> = slots.into_iter().flatten().map(|slot| bits[slot]).collect();
            assert_eq!(
                actual,
                message_bits(&expected).collect::<Vec<_>>(),
                "path {case}"
            );
        }
    }

    #[test]
    fn varying_personalization_matches_fixed_bytes() {
        const DOMAIN: [u8; 4] = *b"tree";
        let position = 0x8123_4567u32;
        let mut personalization = [0; 8];
        personalization[..4].copy_from_slice(&DOMAIN);
        personalization[4..].copy_from_slice(&position.to_le_bytes());
        let expected = |message: &[u8]| {
            evaluate_256s(message, 0, false, |circuit, message, _, _| {
                hash_256s(circuit, &personalization, message)
            })
        };
        // One block that is not full, and two blocks.
        let bytes: [u8; 116] = array::from_fn(|i| i as u8);
        for len in [0, 33, 116] {
            let actual = evaluate_256s(
                &bytes[..len],
                position,
                false,
                |circuit, message, position, _| hash_256s_at(circuit, DOMAIN, position, message),
            );
            assert_eq!(actual, expected(&bytes[..len]), "{len} bytes");
        }
    }

    #[test]
    fn salted_leaf_spans_two_blocks() {
        let bytes: [u8; 116] = array::from_fn(|i| i as u8);
        let domain = TreeDomain {
            personalization: *b"testTree",
            layer: 255,
        };
        let bits = evaluate_256s(
            &bytes,
            0x8123_4567,
            false,
            |circuit, message, position, _| hash_256s_leaf_at(circuit, domain, position, message),
        );
        // Independent Python hashlib vector with the same two little-endian salt words.
        let expected = [
            210, 14, 46, 180, 223, 209, 135, 63, 198, 1, 239, 200, 69, 192, 55, 157, 111, 5, 94,
            225, 201, 164, 183, 132, 129, 140, 130, 227, 192, 65, 203, 12,
        ];
        assert_eq!(bits, message_bits(&expected).collect::<Vec<_>>());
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
    fn compression_blocks_give_the_circuit_of_one_block() {
        // Three hashes of two compressions each, on inputs of their own.
        const MESSAGE_BITS: usize = (BLOCK_BYTES + 8) * 8;
        let build = |blocks: bool| {
            let mut builder = BinaryCircuitBuilder::new().with_constant_folding();
            if blocks {
                builder = builder.with_compression_blocks();
            }
            for _ in 0..3 {
                let message: Vec<_> = (0..MESSAGE_BITS)
                    .map(|_| builder.input().unwrap())
                    .collect();
                hash(&mut builder, b"compression test", &message).unwrap();
            }
            builder.build().unwrap()
        };
        let [plain, blocks] = [false, true].map(build);
        assert_eq!(plain.bit_count(), blocks.bit_count());
        // Every slot has the same value, so the gates are the same ones in
        // the same order.
        let inputs: Vec<bool> = (0..3 * MESSAGE_BITS)
            .map(|i| i % 3 == 0 || i % 7 == 2)
            .collect();
        assert_eq!(plain.evaluate(&inputs), blocks.evaluate(&inputs));
        assert!(plain.evaluate(&inputs).is_ok());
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
                fold_raise: 0,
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
                        // A 256-bit digest has its own parameter block.
                        let short: [_; 4] = hash_unassigned(&mut builder, &personalization, &message).unwrap();
                        let short_slots: Vec<_> = short.into_iter().flatten().map(|bit| {
                            let bit = builder.assign(bit, None).unwrap();
                            builder.wire_index(&bit).unwrap()
                        }).collect();
                        let circuit = builder.build().unwrap();
                        let bits = circuit.evaluate(&inputs).unwrap();
                        let short = blake2b_simd::Params::new().hash_length(32).personal(&personalization).hash(&bytes[..length]);
                        prop_assert!(short_slots.into_iter().map(|slot| bits[slot]).eq(short.as_bytes().iter().copied().flat_map(byte_bits)));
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
