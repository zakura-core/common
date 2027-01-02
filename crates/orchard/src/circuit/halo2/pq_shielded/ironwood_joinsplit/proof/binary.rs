//! Binary gates for recovery membership and the delegated PRFexpand calls.
//!
//! Construction depends only on the cell addresses of the paths and on the hashes
//! that Halo 2's BLAKE2b gadget captured, which bind themselves. Witness values are
//! supplied separately, in input-allocation order, through `Recipe`.

use alloc::{collections::BTreeSet, vec::Vec};
use core::array;

use crate::backend::ff::PrimeField;
use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::{
    CapturedHash, TreeDomain, hash_256s_node_at, hash_256s_path_level, message_bits, temporary,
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
    /// The length of each hash, in the order of the protocol.
    hash_bytes: Vec<usize>,
}

/// How the binary circuit checks the additions of the delegated hashes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Additions {
    /// Up to this many additions of three operands as word additions, and the
    /// rest with a gate for each carry ([`CapturedHash::bind`]).
    Words(usize),
    /// Every second carry as a temporary product, which takes no committed bit
    /// ([`CapturedHash::bind_temporary`]). Only a payment takes these: a prover
    /// of another statement may have no temporary products.
    TemporaryCarries,
}

/// Bind every membership path to the field circuit, and add every delegated hash,
/// which the BLAKE2b gadget binds to the cells that it captured. A payment also has the
/// cells of its signature check.
///
/// The field circuit decides from the note value whether to compare each
/// computed root with the public anchor. All limbs of every computed root
/// are bound even when that membership check is disabled.
///
/// The hashes are built in the order of the protocol, with their additions checked
/// as `additions` says. Each hash binds the cells that it captured, so `additions`
/// changes the key and not what the circuit checks.
pub(crate) fn compile<const N: usize>(
    circuit: BinaryCircuitBuilder,
    leaves: [[CellAddress; LEAF_FIELDS]; N],
    roots: [[CellAddress; ROOT_LIMBS]; N],
    hashes: &[CapturedHash],
    additions: Additions,
    signature_cells: Option<&[CellAddress; bonsai_payment::CELLS]>,
) -> Result<(BinaryCircuit, Recipe), &'static str> {
    distinct_cells(&leaves, &roots)?;
    // A payment is the statement with a signature check.
    let paths = paths::<N>(circuit, signature_cells.is_some())?;
    compile_after(
        paths,
        || None,
        leaves,
        roots,
        hashes,
        additions,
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
/// It is offered no word addition, as it is in a circuit whose hashes have
/// temporary carries: see [`compile_after`].
pub(crate) fn signature(
    circuit: BinaryCircuitBuilder,
    notes: u16,
) -> Result<Signature, &'static str> {
    let mut circuit = configured(circuit);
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
///
/// `payment` says whether these are the paths of a payment, whose node
/// hashes use temporary carries. It is a fact of the statement, and
/// [`compile_after`] must be told of a signature check exactly when it is set.
pub(crate) fn paths<const N: usize>(
    circuit: BinaryCircuitBuilder,
    payment: bool,
) -> Result<Paths, &'static str> {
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
        temporary_carries: payment,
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
pub(crate) fn compile_after<const N: usize>(
    paths: Paths,
    signature: impl FnOnce() -> Option<Signature>,
    leaves: [[CellAddress; LEAF_FIELDS]; N],
    roots: [[CellAddress; ROOT_LIMBS]; N],
    hashes: &[CapturedHash],
    additions: Additions,
    signature_cells: Option<&[CellAddress; bonsai_payment::CELLS]>,
) -> Result<(BinaryCircuit, Recipe), &'static str> {
    if additions == Additions::TemporaryCarries && signature_cells.is_none() {
        return Err("only the hashes of a payment take temporary carries");
    }
    distinct_cells(&leaves, &roots)?;
    let Paths(mut builder) = paths;
    if builder.temporary_carries != signature_cells.is_some() {
        return Err("only the paths of a payment use temporary carries");
    }
    // A path binds its leaf cells and then the limbs of its root.
    let cells: Vec<CellAddress> = (leaves.iter().zip(&roots))
        .flat_map(|(leaf, roots)| leaf.iter().chain(roots).copied())
        .collect();
    builder.circuit.set_bound_cells(&cells)?;
    let mut hash_bytes = Vec::with_capacity(hashes.len());
    for (index, hash) in hashes.iter().enumerate() {
        match additions {
            Additions::Words(budget) => {
                // The paths took none. The hashes take theirs from here.
                if index == 0 {
                    builder.circuit = builder.circuit.with_word_additions(0, budget);
                }
                hash.bind(&mut builder.circuit)?;
            }
            Additions::TemporaryCarries => hash.bind_temporary(&mut builder.circuit)?,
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
    /// `hash_preimages` are in the order of the protocol.
    /// `signature` is the witness of a payment's signature check, and empty otherwise.
    pub(crate) fn witness_inputs(
        &self,
        paths: &[RecoveryPath],
        hash_preimages: &[Vec<u8>],
        signature: &[bool],
    ) -> Result<Vec<bool>, &'static str> {
        if hash_preimages.len() != self.hash_bytes.len()
            || (hash_preimages.iter())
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
            hash_preimages
                .iter()
                .flat_map(|message| message_bits(message)),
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
    /// Whether the node hashes of a path use temporary carries. Only the
    /// bits inside a compression differ. See [`temporary::hash_256s_node_at`].
    temporary_carries: bool,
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
        let mut position = self.input_word();
        // A leaf always hashes both 32-byte fields in the same layout as a full node.
        let (cmx, rho) = leaf.split_at(FIELD_BITS);
        let domain = |layer| TreeDomain {
            personalization: PERSONALIZATION,
            layer,
        };
        let temporary_carries = self.temporary_carries;
        let node = if temporary_carries {
            temporary::hash_256s_node_at
        } else {
            hash_256s_node_at
        };
        let mut digest = node(
            &mut self.circuit,
            domain(LEAF_LAYER),
            &position,
            [cmx, rho],
            &BinaryWire::constant(true),
        )?;
        for level in 0..DEPTH {
            let direction = core::mem::take(&mut position[level]);
            let path_level = if temporary_carries {
                temporary::hash_256s_path_level
            } else {
                hash_256s_path_level
            };
            digest = path_level(
                &mut self.circuit,
                domain(level as u8),
                &position,
                &direction,
                &digest,
            )?;
        }
        Ok(digest)
    }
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
    fn the_inputs_of_the_hashes_follow_the_protocol_order() {
        let recipe = Recipe {
            input_count: 3 * u8::BITS as usize,
            hash_bytes: vec![1, 2],
        };
        let protocol = [vec![0x0f], vec![0x55, 0x33]];
        let inputs = recipe.witness_inputs(&[], &protocol, &[]).unwrap();
        let expected: Vec<_> = [0x0f, 0x55, 0x33].into_iter().flat_map(byte_bits).collect();
        assert_eq!(inputs, expected);
        let exchanged = [protocol[1].clone(), protocol[0].clone()];
        assert!(recipe.witness_inputs(&[], &exchanged, &[]).is_err());
        assert!(recipe.witness_inputs(&[], &protocol[..1], &[]).is_err());
    }

    /// A statement without a signature check is one whose prover may have no
    /// temporary products, such as a key switch's. Its hashes keep their layout.
    #[test]
    fn only_a_payment_takes_hashes_with_temporary_carries() {
        let compile = |additions| {
            compile::<NOTES>(
                BinaryCircuitBuilder::new().with_constant_folding(),
                array::from_fn(|note| array::from_fn(|i| (LEAF_COLUMN, note * LEAF_FIELDS + i))),
                array::from_fn(|note| array::from_fn(|i| (ROOT_COLUMN, note * ROOT_LIMBS + i))),
                &[],
                additions,
                None,
            )
        };
        assert_eq!(
            compile(Additions::TemporaryCarries).unwrap_err(),
            "only the hashes of a payment take temporary carries"
        );
        assert!(compile(Additions::Words(0)).is_ok());
    }

    /// Temporary carries are for the paths of a payment, which is the
    /// statement with a signature check. A circuit that has one without the
    /// other is refused, so no other key can come to use them.
    #[test]
    fn only_a_payment_takes_paths_with_temporary_carries() {
        let leaves: [[CellAddress; LEAF_FIELDS]; NOTES] =
            array::from_fn(|note| array::from_fn(|i| (LEAF_COLUMN, 8 * note + i)));
        let roots: [[CellAddress; ROOT_LIMBS]; NOTES] =
            array::from_fn(|note| array::from_fn(|i| (ROOT_COLUMN, 8 * note + i)));
        let signature: [CellAddress; bonsai_payment::CELLS] = array::from_fn(|i| (2, i));
        let build = |payment| {
            paths::<NOTES>(BinaryCircuitBuilder::new().with_constant_folding(), payment).unwrap()
        };
        let finish = |paths, signature| {
            compile_after(
                paths,
                || None,
                leaves,
                roots,
                &[],
                Additions::Words(0),
                signature,
            )
        };
        let refused = "only the paths of a payment use temporary carries";
        assert_eq!(finish(build(false), Some(&signature)).unwrap_err(), refused);
        assert_eq!(finish(build(true), None).unwrap_err(), refused);
        let ordinary = finish(build(false), None).unwrap().0;
        // The carries that are temporary are the bits that the paths no longer commit.
        assert!(build(true).0.circuit.bit_count() < ordinary.bit_count());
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
            // The carries are the only difference, so each layout meets every check.
            let mut sizes = Vec::new();
            for temporary_carries in [false, true] {
                let mut builder = Builder {
                    circuit: BinaryCircuitBuilder::new().with_constant_folding().require_aligned_projection(),
                    temporary_carries,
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
                sizes.push(circuit.bit_count());
                let layout = circuit.aligned_projection().unwrap();
                prop_assert!(layout.grouped_blocks >= NOTES * DEPTH);
                let recipe = Recipe { input_count: circuit.input_count(), hash_bytes: Vec::new() };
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
                let expects_message = Recipe { input_count: recipe.input_count, hash_bytes: vec![1] };
                prop_assert!(expects_message.witness_inputs(&paths, &[vec![]], &[]).is_err());
                prop_assert!(expects_message.witness_inputs(&paths, &[vec![0; 2]], &[]).is_err());
            }
            // Temporary carries commit fewer bits for the same paths.
            prop_assert!(sizes[1] < sizes[0]);
        }
    }
}
