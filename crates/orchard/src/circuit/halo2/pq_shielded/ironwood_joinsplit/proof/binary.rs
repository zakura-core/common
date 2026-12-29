//! Binary gates for recovery membership and the delegated PRFexpand calls.
//!
//! Construction depends only on the cell addresses of the paths and on the hashes
//! that Halo 2's BLAKE2b gadget captured, which bind themselves. Witness values are
//! supplied separately, in input-allocation order, through `Recipe`.

use alloc::{collections::BTreeSet, vec::Vec};
use core::array;

use crate::backend::ff::PrimeField;
use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::{
    CapturedHash, PreparedNode, TreeDomain, hash_256s_node_at, message_bits,
};
use hinoki::{BinaryCircuit, BinaryCircuitBuilder, BinaryWire, CellAddress};
#[cfg(feature = "multicore")]
use hinoki::{BlockBody, PrebuiltBlock, PrebuiltBlocks};

#[cfg(feature = "multicore")]
use super::super::super::ahead;

use super::super::{
    FIELD_BYTES, Fp,
    tree::{
        DEPTH, DIGEST_BYTES, LEAF_LAYER, PERSONALIZATION, ROOT_LIMB_BYTES, ROOT_LIMBS, RecoveryPath,
    },
};
use super::{super::bonsai_payment, layout::LEAF_FIELDS, signature};

pub(super) mod bonsai_lite;

/// Bit width of a serialized Pasta field element, including its unused high bit.
const FIELD_BITS: usize = FIELD_BYTES * u8::BITS as usize;
/// Canonical Pasta field encodings use 255 bits; the final encoding bit is zero.
const CANONICAL_BITS: usize = Fp::NUM_BITS as usize;
/// Route siblings in 32-bit groups so each digest has eight whole words.
const WORD_BITS: usize = u32::BITS as usize;
/// Include every word of the digest in the next hash.
const CV_WORDS: usize = DIGEST_BYTES / core::mem::size_of::<u32>();
/// Each root limb carries 96 bits, with zero padding in the final limb.
const ROOT_LIMB_BITS: usize = ROOT_LIMB_BYTES * u8::BITS as usize;

/// The input count and hash lengths needed to encode binary witnesses.
#[derive(Debug)]
pub(crate) struct Recipe {
    input_count: usize,
    /// The length of each hash, in the order of the circuit.
    hash_bytes: Vec<usize>,
    /// How many of the last hashes the circuit builds first.
    grouped: usize,
}

/// The hashes of a statement in the order in which the binary circuit builds them:
/// the last `grouped` first, then the others. `calls` has one entry for each hash, in
/// the order of the protocol, and at least `grouped` of them.
///
/// [`compile`] and [`Recipe::witness_inputs`] both take their order from here, so the
/// inputs of each hash are the bits of its own preimage.
fn circuit_order<T>(calls: &[T], grouped: usize) -> impl Iterator<Item = &T> {
    let (others, first) = calls.split_at(calls.len() - grouped);
    first.iter().chain(others)
}

/// Bind every membership path to the field circuit, and add every delegated hash,
/// which the BLAKE2b gadget binds to the cells that it captured. A payment also has the
/// cells of its signature check.
///
/// The field circuit decides from the note value whether to compare each
/// computed root with the public anchor. All limbs of every computed root
/// are bound even when that membership check is disabled.
///
/// The last `grouped` hashes come first, with gates for every addition and their
/// chaining values committed, so that equal ones among them share a projection
/// ([`CapturedHash::bind_grouped`]). The others follow and spend `prf_budget`. Each
/// hash binds the cells that it captured wherever it is built, so the order changes
/// the key and not what the circuit checks.
pub(crate) fn compile<const N: usize>(
    circuit: BinaryCircuitBuilder,
    leaves: [[CellAddress; LEAF_FIELDS]; N],
    roots: [[CellAddress; ROOT_LIMBS]; N],
    hashes: &[CapturedHash],
    grouped: usize,
    prf_budget: usize,
    signature_cells: Option<&[CellAddress; bonsai_payment::CELLS]>,
) -> Result<(BinaryCircuit, Recipe), &'static str> {
    distinct_cells(&leaves, &roots)?;
    let paths = paths::<N>(circuit)?;
    compile_after(
        paths,
        || None,
        leaves,
        roots,
        hashes,
        grouped,
        prf_budget,
        signature_cells,
    )
}

/// The options of the binary circuit, with no word additions to take.
fn configured(circuit: BinaryCircuitBuilder) -> BinaryCircuitBuilder {
    // The paths and hashes repeat their rounds, so the key digest holds
    // each distinct block once.
    // The captured hashes and the signature repeat a few compressions
    // many times. Build each distinct one once.
    circuit
        .with_block_digest()
        .with_compression_blocks()
        .require_aligned_projection()
        .with_word_additions(0, 0)
}

/// The functions of the blocks that the binary circuit builds once and
/// copies. A list of blocks names each by its place here.
#[cfg(feature = "multicore")]
fn block_bodies() -> [BlockBody; 4] {
    let [long, short] =
        crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::compression_bodies();
    let [switches, children] = bonsai_lite::block_bodies();
    [long, short, switches, children]
}

/// Announce the blocks of `list` to `blocks`, for [`paths`], [`signature`]
/// and [`compile_after`] to copy from builders that were given `blocks`:
/// [`ahead::announce`] for the blocks of this circuit.
#[cfg(feature = "multicore")]
pub(crate) fn announce(
    blocks: &PrebuiltBlocks,
    list: &[u8],
    announced: &mut dyn FnMut(PrebuiltBlock),
) {
    let builder = || configured(BinaryCircuitBuilder::new().with_constant_folding());
    ahead::announce(blocks, list, &block_bodies(), builder, announced);
}

/// The list of the blocks that two builders built, from the record of
/// each: those of the membership paths and the hashes, and those of the
/// signature check, which is empty for a circuit without one.
///
/// The signature check is the longest chain of work in a build that has
/// it, so its blocks come first, in the order that it comes to them, and
/// then those of the rest in theirs ([`ahead::block_list`]).
#[cfg(all(test, feature = "multicore"))]
pub(crate) fn block_list([rest, check]: [&PrebuiltBlocks; 2]) -> Vec<u8> {
    ahead::block_list(&[check, rest], &block_bodies())
}

/// The signature check of a payment, the last part of its binary circuit,
/// built on its own with its bindings not yet given their cells.
///
/// It reads no wire of the parts before it, and is most of the circuit. A
/// caller can build it on another thread and pass it to [`compile_after`],
/// which appends it if the parts before it leave it no kind of word
/// addition that it was not offered here.
pub(crate) struct Signature(BinaryCircuitBuilder);

/// Build the [`Signature`] of a statement with `notes` inputs in `circuit`.
///
/// `additions` says whether the circuit it is appended to will have word
/// additions of three operands left when it comes to the check, as it has
/// when it groups hashes. The check takes none either way, but it has to
/// be offered what the circuit would offer it: see [`compile_after`].
pub(crate) fn signature(
    circuit: BinaryCircuitBuilder,
    additions: bool,
    notes: u16,
) -> Result<Signature, &'static str> {
    let mut circuit = configured(circuit).with_word_additions(0, usize::from(additions));
    // Cell `i` of the check, until [`compile_after`] names it.
    let cells: [CellAddress; bonsai_payment::CELLS] = array::from_fn(|i| (usize::MAX - 1, i));
    signature::add(&mut circuit, &cells, notes)?;
    Ok(Signature(circuit))
}

// Each path must bind its own leaf and root cells. Two notes can have equal
// values, so check physical addresses.
fn distinct_cells<const N: usize>(
    leaves: &[[CellAddress; LEAF_FIELDS]; N],
    roots: &[[CellAddress; ROOT_LIMBS]; N],
) -> Result<(), &'static str> {
    let mut cells = BTreeSet::new();
    if leaves
        .iter()
        .flatten()
        .chain(roots.iter().flatten())
        .any(|&cell| !cells.insert(cell))
    {
        return Err("repeated recovery leaf or root cell");
    }
    Ok(())
}

/// The membership paths of `N` notes, the first part of the binary circuit,
/// with their bindings not yet given their cells.
///
/// The gates of the paths do not depend on the cells, which a caller learns
/// from a synthesis of the field circuit. It can build the paths while that
/// synthesis runs and pass them to [`compile_after`].
pub(crate) struct Paths(Builder);

/// Build the [`Paths`] of `N` notes in `circuit`.
pub(crate) fn paths<const N: usize>(circuit: BinaryCircuitBuilder) -> Result<Paths, &'static str> {
    // [`compile_after`] names the cells. Until then each binding has a
    // cell of its own that no circuit has.
    let mut next = 0;
    let mut placeholder = || {
        next += 1;
        (usize::MAX, next)
    };
    let leaves: [[CellAddress; LEAF_FIELDS]; N] =
        array::from_fn(|_| array::from_fn(|_| placeholder()));
    let roots: [[CellAddress; ROOT_LIMBS]; N] =
        array::from_fn(|_| array::from_fn(|_| placeholder()));
    // Shared parent rounds need binary gates for every addition. Restore the
    // word-addition budget only after all membership paths are complete.
    let mut builder = Builder {
        circuit: configured(circuit),
    };
    for (leaf, roots) in leaves.into_iter().zip(roots) {
        let digest = builder.padded_root(leaf)?;
        for (cell, bits) in roots
            .into_iter()
            .zip(digest.as_chunks::<ROOT_LIMB_BITS>().0)
        {
            builder.circuit.bind(cell, bits)?;
        }
    }
    Ok(Paths(builder))
}

/// [`compile`], from the [`Paths`] of the same number of notes, and from
/// the [`Signature`] if `signature` gives one. It is asked when the circuit
/// has come to the signature, so that a caller who builds it on another
/// thread is not waited for before then.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_after<const N: usize>(
    paths: Paths,
    signature: impl FnOnce() -> Option<Signature>,
    leaves: [[CellAddress; LEAF_FIELDS]; N],
    roots: [[CellAddress; ROOT_LIMBS]; N],
    hashes: &[CapturedHash],
    grouped: usize,
    prf_budget: usize,
    signature_cells: Option<&[CellAddress; bonsai_payment::CELLS]>,
) -> Result<(BinaryCircuit, Recipe), &'static str> {
    if grouped > hashes.len() {
        return Err("more grouped hashes than delegated hashes");
    }
    distinct_cells(&leaves, &roots)?;
    let Paths(mut builder) = paths;
    // A path binds its leaf cells and then the limbs of its root.
    let cells: Vec<CellAddress> = (leaves.iter().zip(&roots))
        .flat_map(|(leaf, roots)| leaf.iter().chain(roots).copied())
        .collect();
    builder.circuit.set_bound_cells(&cells)?;
    // The grouped hashes need the same gates for every addition as the paths do.
    // The first of them would otherwise share its block with the last gates of the
    // paths, and differ from the others.
    if grouped != 0 {
        builder.circuit.projection_boundary();
    }
    let mut hash_bytes = Vec::with_capacity(hashes.len());
    for (index, hash) in circuit_order(hashes, grouped).enumerate() {
        if index < grouped {
            hash.bind_grouped(&mut builder.circuit)?;
        } else {
            if index == grouped {
                builder.circuit = builder.circuit.with_word_additions(0, prf_budget);
            }
            hash.bind(&mut builder.circuit)?;
        }
        hash_bytes.push(hash.message_bytes());
    }
    if let Some(cells) = signature_cells {
        // The signature was built apart and holds no word addition, which
        // `append` checks. So each addition it asked for was refused, and
        // it asked only for a kind that it was offered none of. It is the
        // part that would be built here if this circuit has none of that
        // kind left either: if it has none left of each kind that the part
        // was offered none of. Otherwise, or if the builder cannot take
        // it, build it.
        let left = builder.circuit.word_additions_left();
        let same = |Signature(part): &Signature| {
            let offered = part.word_additions_left();
            (0..2).all(|kind| offered[kind] != 0 || left[kind] == 0)
        };
        let appended = match signature().filter(same) {
            Some(Signature(mut part)) => {
                let named: Vec<CellAddress> = part.bound_cells().map(|(_, i)| cells[i]).collect();
                part.set_bound_cells(&named)?;
                // The signature begins by ending the block before it,
                // which a part built on its own has none of.
                builder.circuit.projection_boundary();
                builder.circuit.append(part).is_ok()
            }
            None => false,
        };
        if !appended {
            signature::add(&mut builder.circuit, cells, N as u16)?;
        }
    }
    let circuit = builder.circuit.build()?;
    let recipe = Recipe {
        input_count: circuit.input_count(),
        hash_bytes,
        grouped,
    };
    Ok((circuit, recipe))
}

/// The cells that [`compile`] binds for the same arguments, each with the
/// width of its binding.
pub(crate) fn bindings<const N: usize>(
    leaves: &[[CellAddress; LEAF_FIELDS]; N],
    roots: &[[CellAddress; ROOT_LIMBS]; N],
    hashes: &[CapturedHash],
    signature_cells: Option<&[CellAddress; bonsai_payment::CELLS]>,
) -> Vec<(CellAddress, usize)> {
    let leaves = leaves.iter().flatten().map(|&cell| (cell, CANONICAL_BITS));
    let roots = roots.iter().flatten().map(|&cell| (cell, ROOT_LIMB_BITS));
    leaves
        .chain(roots)
        .chain(hashes.iter().flat_map(CapturedHash::bindings))
        .chain(signature_cells.into_iter().flat_map(signature::bindings))
        .collect()
}

impl Recipe {
    /// Encode inputs without rebuilding, pruning, or otherwise changing gates.
    /// `hash_preimages` are in the order of the protocol, whatever the order of the
    /// circuit is.
    /// `signature` is the witness of a payment's signature check, and empty otherwise.
    pub(crate) fn witness_inputs(
        &self,
        paths: &[RecoveryPath],
        hash_preimages: &[Vec<u8>],
        signature: &[bool],
    ) -> Result<Vec<bool>, &'static str> {
        if hash_preimages.len() != self.hash_bytes.len()
            || circuit_order(hash_preimages, self.grouped)
                .zip(&self.hash_bytes)
                .any(|(message, &bytes)| message.len() != bytes)
        {
            return Err("BLAKE2b preimage length mismatch");
        }
        let mut inputs = Vec::with_capacity(self.input_count);
        for path in paths {
            for coordinate in path.leaf.as_chunks::<FIELD_BYTES>().0 {
                if !bool::from(Fp::from_repr(*coordinate).is_some()) {
                    return Err("noncanonical recovery leaf field");
                }
                // The remaining encoding bit is a constant-zero gate, not an input.
                inputs.extend(
                    coordinate
                        .iter()
                        .copied()
                        .flat_map(byte_bits)
                        .take(CANONICAL_BITS),
                );
            }
            inputs.extend(path.position.to_le_bytes().into_iter().flat_map(byte_bits));
            for (level, sibling) in path.siblings.iter().enumerate() {
                if sibling.is_none() && path.position >> level & 1 != 0 {
                    return Err("a right child requires a left sibling");
                }
                inputs.push(sibling.is_some());
                inputs.extend(sibling.unwrap_or_default().into_iter().flat_map(byte_bits));
            }
        }
        inputs.extend(
            circuit_order(hash_preimages, self.grouped).flat_map(|message| message_bits(message)),
        );
        inputs.extend(signature);
        if inputs.len() != self.input_count {
            return Err("recovery binary input length mismatch");
        }
        Ok(inputs)
    }
}

type Word = [BinaryWire; WORD_BITS];

struct Builder {
    circuit: BinaryCircuitBuilder,
}

// Every nonconstant wire in these routines comes from the same checked builder.
fn xor(left: BinaryWire, right: &BinaryWire) -> BinaryWire {
    left.xor(right).expect("hash wires belong to one builder")
}

impl Builder {
    fn input(&mut self) -> BinaryWire {
        self.circuit
            .input()
            .expect("hash circuit slot count fits u32")
    }

    fn input_word(&mut self) -> Word {
        array::from_fn(|_| self.input())
    }

    fn assign(&mut self, linear: BinaryWire, product: Option<[BinaryWire; 2]>) -> BinaryWire {
        self.circuit
            .assign(linear, product)
            .expect("hash wires and slot count are valid")
    }

    /// Bind the 256-bit digest as three contiguous limbs with zero high bits.
    fn padded_root(
        &mut self,
        leaf: [CellAddress; LEAF_FIELDS],
    ) -> Result<Vec<BinaryWire>, &'static str> {
        let mut bits: Vec<_> = self.path(leaf)?.into_iter().flatten().collect();
        for _ in bits.len()..ROOT_LIMBS * ROOT_LIMB_BITS {
            bits.push(self.circuit.assign(BinaryWire::constant(false), None)?);
        }
        Ok(bits)
    }

    fn path(
        &mut self,
        leaf_cells: [CellAddress; LEAF_FIELDS],
    ) -> Result<[Word; CV_WORDS], &'static str> {
        assert_eq!(FIELD_BITS, CANONICAL_BITS + 1);
        let mut leaf = Vec::with_capacity(LEAF_FIELDS * FIELD_BYTES * u8::BITS as usize);
        for cell in leaf_cells {
            let coordinate: Vec<_> = (0..CANONICAL_BITS).map(|_| self.input()).collect();
            self.circuit.bind(cell, &coordinate)?;
            leaf.extend(coordinate);
            // Hash all 256 encoding bits, but never let the witness choose bit 255.
            leaf.push(self.assign(BinaryWire::constant(false), None));
        }
        // Use the very same position bits for the leaf address, sibling
        // routing, and every parent address. Clear each routed bit in turn.
        let position = self.input_word();
        // A leaf always hashes both 32-byte fields in the same layout as a full node.
        let (cmx, rho) = leaf.split_at(FIELD_BITS);
        let domain = |layer| TreeDomain {
            personalization: PERSONALIZATION,
            layer,
        };
        let mut digest = hash_256s_node_at(
            &mut self.circuit,
            domain(LEAF_LAYER),
            &position,
            [cmx, rho],
            &BinaryWire::constant(true),
        )?;
        // The levels of a path are the same blocks in the path of every
        // note, each reading the ones before it in the same places. So they
        // are a run, which the first path builds and the others copy.
        let mut root = alloc::vec![BinaryWire::default(); CV_WORDS * WORD_BITS];
        let inputs = [digest.as_flattened(), &position[..]];
        (self.circuit).repeated_run(&[], &inputs, &mut root, path_levels)?;
        for (word, bits) in digest.iter_mut().zip(root.as_chunks_mut::<WORD_BITS>().0) {
            word.swap_with_slice(bits);
        }
        Ok(digest)
    }
}

/// The levels of a membership path above its leaf, as a run for
/// [`BinaryCircuitBuilder::repeated_run`]: the root, from the digest of the
/// leaf and the position.
fn path_levels(
    circuit: &mut BinaryCircuitBuilder,
    parameters: &[usize],
    inputs: &[&[BinaryWire]],
    outputs: &mut [BinaryWire],
) -> Result<(), &'static str> {
    let (&[], &[digest, position]) = (parameters, inputs) else {
        return Err("the levels of a path take a digest and a position");
    };
    if digest.len() != CV_WORDS * WORD_BITS || position.len() != WORD_BITS {
        return Err("a digest of a path has eight words, and a position one");
    }
    let mut digest = digest.to_vec();
    let mut position = position.to_vec();
    for level in 0..DEPTH {
        let direction = core::mem::take(&mut position[level]);
        // The gates of a level before its compression are the same in
        // the path of every note, so they are a block that the first
        // path builds and the others copy. The compression that follows
        // is a block of its own, the same at every level.
        let mut node = alloc::vec![BinaryWire::default(); PreparedNode::WIRES];
        let inputs = [
            &digest[..],
            &position[..],
            core::slice::from_ref(&direction),
        ];
        circuit.repeated_block_with_inputs(&[level], &inputs, &mut node, level_node)?;
        let node = PreparedNode::from_wires(&node).expect("the node has its wires");
        let next = node.compress(circuit)?;
        for (bit, next) in digest.iter_mut().zip(next.into_iter().flatten()) {
            *bit = next;
        }
    }
    for (output, bit) in outputs.iter_mut().zip(digest) {
        *output = bit;
    }
    Ok(())
}

/// The left and the right child of a level, for one bit of the digest and
/// the same bit of its sibling: the two in their order, or exchanged if
/// `direction` is set.
fn children(
    circuit: &mut BinaryCircuitBuilder,
    direction: &BinaryWire,
    digest: &BinaryWire,
    sibling: &BinaryWire,
) -> Result<(BinaryWire, BinaryWire), &'static str> {
    let difference = xor(digest.clone(), sibling);
    let swap = circuit.assign(BinaryWire::default(), Some([difference, direction.clone()]))?;
    Ok((xor(digest.clone(), &swap), xor(sibling.clone(), &swap)))
}

/// The gates of the level `parameters[0]` of a membership path before its
/// compression, as a block for
/// [`BinaryCircuitBuilder::repeated_block_with_inputs`]: the node that the
/// level hashes, for [`PreparedNode::from_wires`].
///
/// Its inputs are the digest of the level below, the position with the
/// bits of the levels so far cleared, and the bit of this level, which is
/// the direction. It makes the inputs of the circuit that say whether the
/// level has a sibling, and then the sibling.
fn level_node(
    circuit: &mut BinaryCircuitBuilder,
    parameters: &[usize],
    inputs: &[&[BinaryWire]],
    outputs: &mut [BinaryWire],
) -> Result<(), &'static str> {
    let (&[level], &[digest, position, [direction]]) = (parameters, inputs) else {
        return Err("a level of a path takes its digest, position and direction");
    };
    let layer = u8::try_from(level).map_err(|_| "a path has fewer levels")?;
    let position: &[BinaryWire; WORD_BITS] =
        (position.try_into()).map_err(|_| "a position is one word")?;
    let present = circuit.input()?;
    // A right child always hashes both halves, even if a dishonest
    // witness clears the presence flag. In bits, full = direction OR present.
    let full = circuit.assign(
        xor(direction.clone(), &present),
        Some([direction.clone(), present]),
    )?;
    // Each child is written once, where the hash reads it: a wire
    // is too large to build in one place and move to another.
    let bits = CV_WORDS * WORD_BITS;
    if digest.len() != bits {
        return Err("a digest of a path has eight words");
    }
    let mut both: Vec<BinaryWire> = Vec::with_capacity(2 * bits);
    for _ in 0..bits {
        both.push(circuit.input()?);
    }
    for (i, digest) in digest.iter().enumerate() {
        let (left, right) = children(circuit, direction, digest, &both[i])?;
        both[i] = left;
        both.push(right);
    }
    let (left, right) = both.split_at(bits);
    let domain = TreeDomain {
        personalization: PERSONALIZATION,
        layer,
    };
    let node = PreparedNode::new(circuit, domain, position, [left, right], &full)?;
    for (output, wire) in outputs.iter_mut().zip(node.wires()) {
        output.clone_from(wire);
    }
    Ok(())
}

fn byte_bits(byte: u8) -> impl Iterator<Item = bool> {
    (0..u8::BITS).map(move |bit| byte >> bit & 1 != 0)
}

#[cfg(test)]
mod tests {
    use crate::backend::ff::FromUniformBytes;
    use alloc::vec;
    use proptest::prelude::*;

    use super::super::super::testing::NOTES;
    use super::*;

    /// A complete depth-32 binary path is expensive; sample two distinct witnesses.
    const PATH_CASES: u32 = 2;
    /// Domain-separated dummy cell columns used only for builder-level tests.
    const LEAF_COLUMN: usize = 0;
    /// The second test column represents the computed root limbs.
    const ROOT_COLUMN: usize = 1;
    /// Wide reduction samples a field element from twice its encoding width.
    const UNIFORM_FIELD_BYTES: usize = 2 * FIELD_BYTES;

    #[test]
    fn the_circuit_order_takes_each_call_once() {
        for calls in 0..=24 {
            let protocol: Vec<_> = (0..calls).collect();
            for grouped in 0..=calls {
                let order: Vec<_> = circuit_order(&protocol, grouped).copied().collect();
                // The grouped calls come first, and both parts keep their order.
                assert!(order[..grouped].iter().copied().eq(calls - grouped..calls));
                assert!(order[grouped..].iter().copied().eq(0..calls - grouped));
            }
        }
    }

    #[test]
    fn the_inputs_of_the_hashes_follow_the_circuit_order() {
        // The circuit builds the last hash, of two bytes, before the first, of one.
        let recipe = Recipe {
            input_count: 3 * u8::BITS as usize,
            hash_bytes: vec![2, 1],
            grouped: 1,
        };
        let protocol = [vec![0x0f], vec![0x55, 0x33]];
        let inputs = recipe.witness_inputs(&[], &protocol, &[]).unwrap();
        let expected: Vec<_> = [0x55, 0x33, 0x0f].into_iter().flat_map(byte_bits).collect();
        assert_eq!(inputs, expected);
        // The preimages come in the order of the protocol, and not of the circuit.
        let circuit = [protocol[1].clone(), protocol[0].clone()];
        assert!(recipe.witness_inputs(&[], &circuit, &[]).is_err());
        assert!(recipe.witness_inputs(&[], &protocol[..1], &[]).is_err());
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(PATH_CASES))]

        #[test]
        fn membership_matches_native_and_rejects_noncanonical_leaves(
            fields in any::<[[[u8; UNIFORM_FIELD_BYTES]; LEAF_FIELDS]; NOTES]>(),
            siblings in any::<[[[u8; DIGEST_BYTES]; DEPTH]; NOTES]>(),
            positions in any::<[u32; NOTES]>(),
        ) {
            // Always exercise a right child and a left child without a sibling.
            let positions = [positions[0] | 1, positions[1] & !1];
            let paths: [_; NOTES] = array::from_fn(|note| RecoveryPath {
                leaf: {
                    let mut encoded = [0; LEAF_FIELDS * FIELD_BYTES];
                    let (coordinates, _) = encoded.as_chunks_mut::<FIELD_BYTES>();
                    for (output, random) in coordinates.iter_mut().zip(&fields[note]) {
                        *output = Fp::from_uniform_bytes(random).to_repr();
                    }
                    encoded
                },
                siblings: array::from_fn(|level| {
                    let right = positions[note] >> level & 1 != 0;
                    (right || note == 0).then_some(siblings[note][level])
                }),
                position: positions[note],
            });
            let mut builder = Builder {
                circuit: BinaryCircuitBuilder::new().with_constant_folding().require_aligned_projection(),
            };
            let mut root_slots = Vec::new();
            for note in 0..NOTES {
                let cells = array::from_fn(|coordinate| (LEAF_COLUMN, note * LEAF_FIELDS + coordinate));
                let root = builder.padded_root(cells).unwrap();
                for (limb, bits) in root.as_chunks::<ROOT_LIMB_BITS>().0.iter().enumerate() {
                    builder.circuit.bind((ROOT_COLUMN, note * ROOT_LIMBS + limb), bits).unwrap();
                }
                root_slots.push(root.iter().map(|wire| builder.circuit.wire_index(wire).unwrap()).collect::<Vec<_>>());
            }
            let circuit = builder.circuit.build().unwrap();
            let layout = circuit.aligned_projection().unwrap();
            prop_assert!(layout.grouped_blocks >= NOTES * DEPTH);
            let recipe = Recipe { input_count: circuit.input_count(), hash_bytes: Vec::new(), grouped: 0 };
            let first_flag = LEAF_FIELDS * CANONICAL_BITS + u32::BITS as usize;
            let path_bits = first_flag + DEPTH * (1 + DIGEST_BYTES * u8::BITS as usize);
            let expected_inputs = NOTES * path_bits;
            prop_assert_eq!(circuit.input_count(), expected_inputs);
            let inputs = recipe.witness_inputs(&paths, &[], &[]).unwrap();
            let bits = circuit.evaluate(&inputs).unwrap();
            // Bypass the encoder. A right child cannot drop its left sibling,
            // and a missing right child's padding cannot influence the root.
            let mut altered = inputs.clone();
            altered[first_flag] = false;
            let padding = path_bits + first_flag + 1;
            for bit in &mut altered[padding..padding + DIGEST_BYTES * u8::BITS as usize] {
                *bit = !*bit;
            }
            let altered_bits = circuit.evaluate(&altered).unwrap();
            // Check every direction bit at both endpoints of the address space.
            let mut endpoints = paths.clone();
            endpoints[0].position = u32::MAX;
            endpoints[1].position = 0;
            endpoints[1].siblings = [None; DEPTH];
            let endpoint_bits = circuit.evaluate(&recipe.witness_inputs(&endpoints, &[], &[]).unwrap()).unwrap();
            for (path, slots) in endpoints.iter().zip(&root_slots) {
                let actual: Vec<_> = slots.iter().take(DIGEST_BYTES * u8::BITS as usize).map(|&slot| endpoint_bits[slot]).collect();
                let expected: Vec<_> = path.native_root().unwrap().into_iter().flat_map(byte_bits).collect();
                prop_assert_eq!(actual, expected);
            }
            for (path, slots) in paths.iter().zip(root_slots) {
                prop_assert!(slots.iter().all(|&slot| bits[slot] == altered_bits[slot]));
                let actual: Vec<_> = slots.iter().map(|&slot| bits[slot]).collect();
                let mut expected: Vec<_> = path.native_root().unwrap().into_iter().flat_map(byte_bits).collect();
                expected.resize(ROOT_LIMBS * ROOT_LIMB_BITS, false);
                prop_assert_eq!(actual, expected);
            }
            prop_assert!(circuit.evaluate(&inputs[..inputs.len() - 1]).is_err());
            let mut invalid = paths.clone();
            invalid[0].siblings[0] = None;
            prop_assert!(invalid[0].native_root().is_none());
            prop_assert!(recipe.witness_inputs(&invalid, &[], &[]).is_err());

            for coordinate in 0..LEAF_FIELDS {
                let mut invalid = paths.clone();
                let high_byte = (coordinate + 1) * FIELD_BYTES - 1;
                invalid[0].leaf[high_byte] |= 1 << (u8::BITS - 1);
                prop_assert!(recipe.witness_inputs(&invalid, &[], &[]).is_err());

                let mut invalid = paths.clone();
                let mut modulus = (-Fp::from(1)).to_repr();
                // p - 1 is even, so adding one changes only its low bit.
                modulus[0] += 1;
                invalid[0].leaf[coordinate * FIELD_BYTES..(coordinate + 1) * FIELD_BYTES].copy_from_slice(&modulus);
                prop_assert!(recipe.witness_inputs(&invalid, &[], &[]).is_err());
            }
            prop_assert!(recipe.witness_inputs(&paths, &[vec![]], &[]).is_err());
            let expects_message = Recipe { input_count: recipe.input_count, hash_bytes: vec![1], grouped: 0 };
            prop_assert!(expects_message.witness_inputs(&paths, &[vec![]], &[]).is_err());
            prop_assert!(expects_message.witness_inputs(&paths, &[vec![0; 2]], &[]).is_err());
        }
    }
}
