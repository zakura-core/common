//! Binary gates for recovery membership and the delegated PRFexpand calls.
//!
//! Construction depends only on the cell addresses of the paths and on the hashes
//! that Halo 2's BLAKE2b gadget captured, which bind themselves. Witness values are
//! supplied separately, in input-allocation order, through `Recipe`.

use alloc::{collections::BTreeSet, vec::Vec};
use core::array;

use crate::backend::ff::PrimeField;
use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::{
    CapturedHash, hash_256s, hash_256s_with_shared_rounds, message_bits,
};
use hinoki::{BinaryCircuit, BinaryCircuitBuilder, BinaryWire, CellAddress};

use super::super::{
    FIELD_BYTES, Fp,
    tree::{
        DEPTH, DIGEST_BYTES, Digest, LEAF_TAG, LEVEL_BYTE, Personalization, ROOT_LIMB_BYTES,
        ROOT_LIMBS, RecoveryPath, node_tag,
    },
};
use super::{super::authorization, hardware, layout::LEAF_FIELDS};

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

/// The payment size whose PRF hashes use temporary carries, which fit it in the next
/// smaller commitment. The other size doesn't fit there, and would only need more memory.
const TEMPORARY_PRF_CARRY_NOTES: usize = 2;

/// The input count and hash lengths needed to encode binary witnesses.
#[derive(Debug)]
pub(super) struct Recipe {
    input_count: usize,
    hash_bytes: Vec<usize>,
}

/// Bind every membership path to the field circuit, and add every delegated hash,
/// which the BLAKE2b gadget binds to the cells that it captured.
///
/// The field circuit decides from the note value whether to compare each
/// computed root with the public anchor. All limbs of every computed root
/// are bound even when that membership check is disabled.
pub(super) fn compile<const N: usize>(
    circuit: BinaryCircuitBuilder,
    leaves: [[CellAddress; LEAF_FIELDS]; N],
    roots: [[CellAddress; ROOT_LIMBS]; N],
    hashes: &[CapturedHash],
    prf_budget: usize,
    hardware: Option<&[CellAddress; authorization::CELLS]>,
) -> Result<(BinaryCircuit, Recipe), &'static str> {
    // Each path must bind its own leaf and root cells. Two notes can
    // have equal values, so check physical addresses before allocating wires.
    let mut cells = BTreeSet::new();
    if leaves
        .iter()
        .flatten()
        .chain(roots.iter().flatten())
        .any(|&cell| !cells.insert(cell))
    {
        return Err("repeated recovery leaf or root cell");
    }
    let prf_carries = circuit.temporary_carries() && N == TEMPORARY_PRF_CARRY_NOTES;
    // Shared parent rounds need binary gates for every addition. Restore the
    // word-addition budget only after both membership paths are complete.
    let mut builder = Builder {
        circuit: circuit
            .require_aligned_projection()
            .with_word_additions(0, 0),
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
    builder.circuit = builder
        .circuit
        .with_temporary_carries(prf_carries)
        .with_word_additions(0, prf_budget);
    let mut hash_bytes = Vec::with_capacity(hashes.len());
    for hash in hashes {
        hash.bind(&mut builder.circuit)?;
        hash_bytes.push(hash.message_bytes());
    }
    if let Some(cells) = hardware {
        // The key switch path must add like the note paths to share their rounds.
        builder.circuit = builder
            .circuit
            .with_temporary_carries(true)
            .with_word_additions(0, 0);
        hardware::add(&mut builder.circuit, cells)?;
    }
    let circuit = builder.circuit.build()?;
    let recipe = Recipe {
        input_count: circuit.input_count(),
        hash_bytes,
    };
    Ok((circuit, recipe))
}

impl Recipe {
    /// Encode inputs without rebuilding, pruning, or otherwise changing gates.
    pub(super) fn witness_inputs(
        &self,
        paths: &[RecoveryPath],
        hash_preimages: &[Vec<u8>],
        hardware: &[bool],
    ) -> Result<Vec<bool>, &'static str> {
        if hash_preimages.len() != self.hash_bytes.len()
            || hash_preimages
                .iter()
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
            inputs.extend(path_inputs(path.position, &path.siblings));
        }
        inputs.extend(
            hash_preimages
                .iter()
                .flat_map(|message| message_bits(message)),
        );
        inputs.extend(hardware);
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

impl Builder {
    fn input(&mut self) -> BinaryWire {
        self.circuit
            .input()
            .expect("hash circuit slot count fits u32")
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
        let digest = self.path(leaf)?;
        pad_root(&mut self.circuit, digest)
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
        let digest = hash_256s(&mut self.circuit, &LEAF_TAG, &leaf)?;
        path_root(&mut self.circuit, digest, node_tag)
    }
}

/// The root that a path gives for the leaf digest `digest`, with `tag` for the nodes
/// of each level. [`path_inputs`] encodes the inputs that this allocates.
pub(super) fn path_root(
    circuit: &mut BinaryCircuitBuilder,
    mut digest: [Word; CV_WORDS],
    tag: fn(usize) -> Personalization,
) -> Result<[Word; CV_WORDS], &'static str> {
    for level in 0..DEPTH {
        let block = children(circuit, &digest)?;
        // Only the low bits of the level byte vary across parent tags.
        const LEVEL_START: usize = LEVEL_BYTE * u8::BITS as usize;
        const LEVEL_BITS: usize = DEPTH.ilog2() as usize;
        const _: () = assert!(DEPTH.is_power_of_two());
        digest = hash_256s_with_shared_rounds(
            circuit,
            &tag(level),
            block.as_flattened(),
            LEVEL_START..LEVEL_START + LEVEL_BITS,
        )?;
    }
    Ok(digest)
}

/// Flatten a root into [`ROOT_LIMBS`] limbs of [`ROOT_LIMB_BITS`] bits, with zero bits
/// padding the last limb.
pub(super) fn pad_root(
    circuit: &mut BinaryCircuitBuilder,
    digest: [Word; CV_WORDS],
) -> Result<Vec<BinaryWire>, &'static str> {
    let mut bits: Vec<_> = digest.into_iter().flatten().collect();
    for _ in bits.len()..ROOT_LIMBS * ROOT_LIMB_BITS {
        bits.push(circuit.assign(BinaryWire::constant(false), None)?);
    }
    Ok(bits)
}

/// Encode a path, from the leaf level up, as a direction and a sibling at each level.
pub(super) fn path_inputs(
    position: u32,
    siblings: &[Digest; DEPTH],
) -> impl Iterator<Item = bool> + '_ {
    siblings
        .iter()
        .enumerate()
        .flat_map(move |(level, sibling)| {
            core::iter::once(position >> level & 1 != 0)
                .chain(sibling.iter().copied().flat_map(byte_bits))
        })
}

/// Allocate a direction and a sibling digest as inputs, and return `digest` and that
/// sibling in position order.
fn children(
    circuit: &mut BinaryCircuitBuilder,
    digest: &[Word; CV_WORDS],
) -> Result<[Word; 2 * CV_WORDS], &'static str> {
    let direction = circuit.input()?;
    let mut sibling: [Word; CV_WORDS] =
        array::from_fn(|_| array::from_fn(|_| BinaryWire::default()));
    for bit in sibling.iter_mut().flatten() {
        *bit = circuit.input()?;
    }
    let mut block = array::from_fn(|_| array::from_fn(|_| BinaryWire::default()));
    for word in 0..CV_WORDS {
        for bit in 0..WORD_BITS {
            let (node, sibling) = (&digest[word][bit], &sibling[word][bit]);
            let swap = circuit.and(&circuit.xor(node, sibling)?, &direction)?;
            block[word][bit] = circuit.xor(node, &swap)?;
            block[word + CV_WORDS][bit] = circuit.xor(sibling, &swap)?;
        }
    }
    Ok(block)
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

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(PATH_CASES))]

        #[test]
        fn membership_matches_native_and_rejects_noncanonical_leaves(
            fields in any::<[[[u8; UNIFORM_FIELD_BYTES]; LEAF_FIELDS]; NOTES]>(),
            siblings in any::<[[[u8; DIGEST_BYTES]; DEPTH]; NOTES]>(),
            positions in any::<[u32; NOTES]>(),
        ) {
            let paths: [_; NOTES] = array::from_fn(|note| RecoveryPath {
                leaf: {
                    let mut encoded = [0; LEAF_FIELDS * FIELD_BYTES];
                    let (coordinates, _) = encoded.as_chunks_mut::<FIELD_BYTES>();
                    for (output, random) in coordinates.iter_mut().zip(&fields[note]) {
                        *output = Fp::from_uniform_bytes(random).to_repr();
                    }
                    encoded
                },
                siblings: siblings[note],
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
            let recipe = Recipe { input_count: circuit.input_count(), hash_bytes: Vec::new() };
            let expected_inputs = NOTES * (LEAF_FIELDS * CANONICAL_BITS + DEPTH * (1 + DIGEST_BYTES * u8::BITS as usize));
            prop_assert_eq!(circuit.input_count(), expected_inputs);
            let inputs = recipe.witness_inputs(&paths, &[], &[]).unwrap();
            let bits = circuit.evaluate(&inputs).unwrap();
            for (path, slots) in paths.iter().zip(root_slots) {
                let actual: Vec<_> = slots.iter().map(|&slot| bits[slot]).collect();
                let mut expected: Vec<_> = path.native_root().into_iter().flat_map(byte_bits).collect();
                expected.resize(ROOT_LIMBS * ROOT_LIMB_BITS, false);
                prop_assert_eq!(actual, expected);
            }
            prop_assert!(circuit.evaluate(&inputs[..inputs.len() - 1]).is_err());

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
    }
}
