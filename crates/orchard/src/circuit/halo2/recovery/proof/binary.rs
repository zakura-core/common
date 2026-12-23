//! Binary gates for recovery membership and the delegated PRFexpand calls.
//!
//! Construction depends only on the cell addresses of the paths and on the hashes
//! that Halo 2's BLAKE2b gadget captured, which bind themselves. Witness values are
//! supplied separately, in input-allocation order, through `Recipe`.

use alloc::{collections::BTreeSet, vec::Vec};
use core::array;

use crate::backend::ff::PrimeField;
use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::{
    CapturedHash, hash_256s, hash_256s_with_shared_rounds, hash_256s_with_shared_temporary_carries,
    hash_256s_with_temporary_carries, message_bits,
};
use hinoki::{BinaryCircuit, BinaryCircuitBuilder, BinaryWire, CellAddress};

use super::super::{
    FIELD_BYTES, Fp, NOTES,
    tree::{
        DEPTH, DIGEST_BYTES, LEAF_TAG, LEVEL_BYTE, ROOT_LIMB_BYTES, ROOT_LIMBS, RecoveryPath,
        node_tag,
    },
};
use super::{MembershipLayout, RECOVERY_HASH_WORD_BUDGETS, layout::LEAF_FIELDS};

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
pub(super) struct Recipe {
    input_count: usize,
    hash_bytes: Vec<usize>,
}

/// Bind both membership paths to the field circuit, and add every delegated hash,
/// which the BLAKE2b gadget binds to the cells that it captured.
///
/// The field circuit decides from the note value whether to compare each
/// computed root with the public anchor. All limbs of every computed root
/// are bound even when that membership check is disabled.
pub(super) fn compile(
    circuit: BinaryCircuitBuilder,
    leaves: [[CellAddress; LEAF_FIELDS]; NOTES],
    roots: [[CellAddress; ROOT_LIMBS]; NOTES],
    hashes: &[CapturedHash],
    membership: MembershipLayout,
) -> Result<(BinaryCircuit, Recipe), &'static str> {
    // Each path must bind its own leaf and root cells. The two notes can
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
    let [membership_budget, prf_budget] = match membership {
        MembershipLayout::Benchmark { budgets, .. } => budgets,
        MembershipLayout::SharedTemporary { prf_budget } => [0, prf_budget],
        _ => RECOVERY_HASH_WORD_BUDGETS,
    };
    // Shared blocks require binary gate outputs. Keep the delegated
    // PRF budget unchanged after both membership paths.
    let circuit = match membership {
        MembershipLayout::SharedTemporary { .. } => circuit
            .with_private_advice_inlining()
            .require_aligned_projection()
            .with_word_additions(0, 0),
        MembershipLayout::Benchmark { .. } => circuit
            .with_private_advice_inlining()
            .with_word_additions(0, membership_budget),
        MembershipLayout::Standard => circuit.with_word_additions(0, membership_budget),
        MembershipLayout::SharedParents => circuit
            .require_aligned_projection()
            .with_word_additions(0, 0),
    };
    let mut builder = Builder { circuit };
    for (leaf, roots) in leaves.into_iter().zip(roots) {
        let digest = builder.padded_root(leaf, membership)?;
        for (cell, bits) in roots
            .into_iter()
            .zip(digest.as_chunks::<ROOT_LIMB_BITS>().0)
        {
            builder.circuit.bind(cell, bits)?;
        }
    }
    builder.circuit = builder.circuit.with_word_additions(0, prf_budget);
    let mut hash_bytes = Vec::with_capacity(hashes.len());
    for hash in hashes {
        hash.bind(&mut builder.circuit)?;
        hash_bytes.push(hash.message_bytes());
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
        paths: &[RecoveryPath; NOTES],
        hash_preimages: &[Vec<u8>],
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
            for (level, sibling) in path.siblings.iter().enumerate() {
                inputs.push(path.position >> level & 1 != 0);
                inputs.extend(sibling.iter().copied().flat_map(byte_bits));
            }
        }
        inputs.extend(
            hash_preimages
                .iter()
                .flat_map(|message| message_bits(message)),
        );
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

    fn children(&mut self, direction: &BinaryWire, digest: &Word, sibling: &Word) -> (Word, Word) {
        let swaps: Word = array::from_fn(|i| {
            let difference = xor(digest[i].clone(), &sibling[i]);
            self.assign(BinaryWire::default(), Some([difference, direction.clone()]))
        });
        (
            array::from_fn(|i| xor(digest[i].clone(), &swaps[i])),
            array::from_fn(|i| xor(sibling[i].clone(), &swaps[i])),
        )
    }

    /// Bind the 256-bit digest as three contiguous limbs with zero high bits.
    fn padded_root(
        &mut self,
        leaf: [CellAddress; LEAF_FIELDS],
        parents: MembershipLayout,
    ) -> Result<Vec<BinaryWire>, &'static str> {
        let mut bits: Vec<_> = self.path(leaf, parents)?.into_iter().flatten().collect();
        for _ in bits.len()..ROOT_LIMBS * ROOT_LIMB_BITS {
            bits.push(self.circuit.assign(BinaryWire::constant(false), None)?);
        }
        Ok(bits)
    }

    fn path(
        &mut self,
        leaf_cells: [CellAddress; LEAF_FIELDS],
        parents: MembershipLayout,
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
        let hash = match parents {
            MembershipLayout::Benchmark {
                temporary: true, ..
            }
            | MembershipLayout::SharedTemporary { .. } => hash_256s_with_temporary_carries,
            _ => hash_256s,
        };
        let mut digest = hash(&mut self.circuit, &LEAF_TAG, &leaf)?;
        for level in 0..DEPTH {
            let direction = self.input();
            let sibling: [Word; CV_WORDS] = array::from_fn(|_| self.input_word());
            let pairs: [(Word, Word); CV_WORDS] =
                array::from_fn(|i| self.children(&direction, &digest[i], &sibling[i]));
            let (left, right): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
            let block: Vec<_> = left.into_iter().chain(right).flatten().collect();
            let tag = node_tag(level);
            digest = match parents {
                MembershipLayout::Standard | MembershipLayout::Benchmark { .. } => {
                    hash(&mut self.circuit, &tag, &block)?
                }
                MembershipLayout::SharedParents | MembershipLayout::SharedTemporary { .. } => {
                    const START: usize = LEVEL_BYTE * u8::BITS as usize;
                    const WIDTH: usize = DEPTH.ilog2() as usize;
                    const _: () = assert!(DEPTH.is_power_of_two());
                    let shared = if matches!(parents, MembershipLayout::SharedTemporary { .. }) {
                        hash_256s_with_shared_temporary_carries
                    } else {
                        hash_256s_with_shared_rounds
                    };
                    shared(&mut self.circuit, &tag, &block, START..START + WIDTH)?
                }
            };
        }
        Ok(digest)
    }
}

fn byte_bits(byte: u8) -> impl Iterator<Item = bool> {
    (0..u8::BITS).map(move |bit| byte >> bit & 1 != 0)
}

#[cfg(test)]
mod w375;

#[cfg(test)]
mod tests {
    use crate::backend::ff::FromUniformBytes;
    use alloc::vec;
    use proptest::prelude::*;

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
            let paths = array::from_fn(|note| RecoveryPath {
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
            let expected_inputs = NOTES * (LEAF_FIELDS * CANONICAL_BITS + DEPTH * (1 + DIGEST_BYTES * u8::BITS as usize));
            let recipe = Recipe { input_count: expected_inputs, hash_bytes: Vec::new() };
            for parents in [MembershipLayout::Standard, MembershipLayout::SharedParents, MembershipLayout::Benchmark { budgets: [0, 378], temporary: true }, MembershipLayout::SharedTemporary { prf_budget: 378 }] {
                let circuit = BinaryCircuitBuilder::new().with_constant_folding();
                let mut builder = Builder { circuit: match parents {
                    MembershipLayout::Standard | MembershipLayout::Benchmark { .. } => circuit,
                    MembershipLayout::SharedParents | MembershipLayout::SharedTemporary { .. } => circuit.require_aligned_projection(),
                } };
                let mut root_slots = Vec::new();
                for note in 0..NOTES {
                    let cells = array::from_fn(|coordinate| (LEAF_COLUMN, note * LEAF_FIELDS + coordinate));
                    let root = builder.padded_root(cells, parents).unwrap();
                    for (limb, bits) in root.as_chunks::<ROOT_LIMB_BITS>().0.iter().enumerate() {
                        builder.circuit.bind((ROOT_COLUMN, note * ROOT_LIMBS + limb), bits).unwrap();
                    }
                    root_slots.push(root.iter().map(|wire| builder.circuit.wire_index(wire).unwrap()).collect::<Vec<_>>());
                }
                let circuit = builder.circuit.build().unwrap();
                if matches!(parents, MembershipLayout::SharedParents | MembershipLayout::SharedTemporary { .. }) {
                    let layout = circuit.aligned_projection().unwrap();
                    prop_assert!(layout.grouped_blocks >= NOTES * DEPTH);
                }
                prop_assert_eq!(circuit.input_count(), expected_inputs);
                let inputs = recipe.witness_inputs(&paths, &[]).unwrap();
                let bits = circuit.evaluate(&inputs).unwrap();
                for (path, slots) in paths.iter().zip(root_slots) {
                    let actual: Vec<_> = slots.iter().map(|&slot| bits[slot]).collect();
                    let mut expected: Vec<_> = path.native_root().into_iter().flat_map(byte_bits).collect();
                    expected.resize(ROOT_LIMBS * ROOT_LIMB_BITS, false);
                    prop_assert_eq!(actual, expected);
                }
                prop_assert!(circuit.evaluate(&inputs[..inputs.len() - 1]).is_err());
            }

            for coordinate in 0..LEAF_FIELDS {
                let mut invalid = paths.clone();
                let high_byte = (coordinate + 1) * FIELD_BYTES - 1;
                invalid[0].leaf[high_byte] |= 1 << (u8::BITS - 1);
                prop_assert!(recipe.witness_inputs(&invalid, &[]).is_err());

                let mut invalid = paths.clone();
                let mut modulus = (-Fp::from(1)).to_repr();
                // p - 1 is even, so adding one changes only its low bit.
                modulus[0] += 1;
                invalid[0].leaf[coordinate * FIELD_BYTES..(coordinate + 1) * FIELD_BYTES].copy_from_slice(&modulus);
                prop_assert!(recipe.witness_inputs(&invalid, &[]).is_err());
            }
            prop_assert!(recipe.witness_inputs(&paths, &[vec![]]).is_err());
            let expects_message = Recipe { input_count: recipe.input_count, hash_bytes: vec![1] };
            prop_assert!(expects_message.witness_inputs(&paths, &[vec![]]).is_err());
            prop_assert!(expects_message.witness_inputs(&paths, &[vec![0; 2]]).is_err());
        }
    }
}
