//! The BLAKE2b-288 tree that the recovery proof opens. A leaf hashes the canonical
//! encoding of a note’s extracted commitment and rho. Each internal level
//! uses its own personalization.

use alloc::vec::Vec;

use crate::{
    Note,
    constants::MERKLE_DEPTH_ORCHARD,
    note::{ExtractedNoteCommitment, Rho},
};

use super::{FIELD_BYTES, Fp};
use crate::backend::ff::PrimeField;
use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::{
    PERSONALIZATION_BYTES, binary::DIGEST_288_BYTES,
};

/// The rehashed tree has the depth of the Orchard note commitment tree.
pub(super) const DEPTH: usize = MERKLE_DEPTH_ORCHARD;
const CAPACITY: u64 = 1 << DEPTH;
/// Three little-endian 96-bit limbs encode all 288 bits, with no field reduction.
pub(super) const ROOT_LIMB_BYTES: usize = 12;
pub(super) const DIGEST_BYTES: usize = DIGEST_288_BYTES;
pub(super) const ROOT_LIMBS: usize = DIGEST_BYTES / ROOT_LIMB_BYTES;
const _: () = assert!(ROOT_LIMBS * ROOT_LIMB_BYTES == DIGEST_BYTES);
pub(super) type Digest = [u8; DIGEST_BYTES];

/// A path in the Orchard-owned rehashed commitment tree.
#[derive(Clone)]
pub(super) struct RecoveryPath {
    /// The canonical encoding of the extracted commitment followed by rho.
    pub(super) leaf: [u8; 2 * FIELD_BYTES],
    /// Siblings from the leaf level up to the root.
    pub(super) siblings: [Digest; DEPTH],
    /// The original commitment position, including dummy outputs.
    pub(super) position: u32,
}

impl core::fmt::Debug for RecoveryPath {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter
            .debug_struct("RecoveryPath")
            .finish_non_exhaustive()
    }
}

impl RecoveryPath {
    /// The path of a zero-value input, whose root the statement does not compare with
    /// the anchor. `leaf` is the leaf of the input's own note.
    pub(super) fn dummy(leaf: LegacyLeaf) -> Self {
        Self {
            leaf: leaf.encoded(),
            siblings: [[0; DIGEST_BYTES]; DEPTH],
            position: 0,
        }
    }

    /// Recompute the full BLAKE2b-288 root without reducing it to a field element.
    pub(super) fn native_root(&self) -> Digest {
        let mut digest = leaf_digest(&self.leaf);
        for (level, sibling) in self.siblings.iter().enumerate() {
            let (left, right) = if self.position & (1 << level) == 0 {
                (digest, *sibling)
            } else {
                (*sibling, digest)
            };
            digest = parent(level, left, right);
        }
        digest
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct LegacyLeaf {
    cmx: ExtractedNoteCommitment,
    rho: Rho,
}

impl From<&Note> for LegacyLeaf {
    fn from(note: &Note) -> Self {
        Self {
            cmx: note.commitment().into(),
            rho: note.rho(),
        }
    }
}

impl LegacyLeaf {
    pub(super) fn encoded(self) -> [u8; 2 * FIELD_BYTES] {
        let mut encoded = [0; 2 * FIELD_BYTES];
        encoded[..FIELD_BYTES].copy_from_slice(&self.cmx.to_bytes());
        encoded[FIELD_BYTES..].copy_from_slice(&self.rho.to_bytes());
        encoded
    }
}

// Tags occupy the first eight personalization bytes. Interior nodes put
// the zero-based level in the last tag byte. All other bytes are zero.
type Personalization = [u8; PERSONALIZATION_BYTES];
const fn personalize(tag: [u8; 8]) -> Personalization {
    let mut result = [0; PERSONALIZATION_BYTES];
    result.split_at_mut(tag.len()).0.copy_from_slice(&tag);
    result
}

pub(super) const LEAF_TAG: Personalization = personalize(*b"IRW1Leaf");
const EMPTY_TAG: Personalization = personalize(*b"IRW1Empt");

pub(super) fn node_tag(level: usize) -> Personalization {
    const _: () = assert!(DEPTH <= 256);
    assert!(level < DEPTH);
    let mut tag = *b"IRW1Nod\0";
    tag[7] = level as u8;
    personalize(tag)
}

fn tree_hash(personal: Personalization, input: &[u8]) -> Digest {
    blake2b_simd::Params::new()
        .hash_length(DIGEST_BYTES)
        .personal(&personal)
        .hash(input)
        .as_bytes()
        .try_into()
        .unwrap()
}

fn empty_digest() -> Digest {
    tree_hash(EMPTY_TAG, &[])
}

/// Hash the canonical commitment and rho bytes of a recovery leaf.
pub(super) fn leaf_digest(leaf: &[u8; 2 * FIELD_BYTES]) -> Digest {
    tree_hash(LEAF_TAG, leaf)
}

/// Hash two child digests in their left-to-right commitment position order.
pub(super) fn parent(level: usize, left: Digest, right: Digest) -> Digest {
    let mut input = [0; 2 * DIGEST_BYTES];
    input[..left.len()].copy_from_slice(&left);
    input[left.len()..].copy_from_slice(&right);
    tree_hash(node_tag(level), &input)
}

/// The root of the rehashed tree, which the join-split takes as its anchor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct RecoveryAnchor {
    pub(super) root: Digest,
}

impl RecoveryAnchor {
    /// Encode the three limbs independently, so no root bits are lost.
    pub(super) fn limbs(self) -> [Fp; ROOT_LIMBS] {
        let (limbs, _) = self.root.as_chunks::<ROOT_LIMB_BYTES>();
        core::array::from_fn(|limb| {
            let mut bytes = [0; size_of::<u128>()];
            bytes[..ROOT_LIMB_BYTES].copy_from_slice(&limbs[limb]);
            Fp::from_u128(u128::from_le_bytes(bytes))
        })
    }
}

/// Retain populated nodes so fixtures can construct Merkle paths.
pub(super) struct RecoveryTree {
    levels: Vec<Vec<Digest>>,
    empty: [Digest; DEPTH + 1],
}

impl RecoveryTree {
    /// Use the original commitment position order, including dummy outputs.
    pub(super) fn build(leaves: impl IntoIterator<Item = LegacyLeaf>) -> Option<Self> {
        let mut first = Vec::new();
        for leaf in leaves {
            if first.len() as u64 == CAPACITY {
                return None;
            }
            first.push(leaf_digest(&leaf.encoded()));
        }

        let mut empty = [[0; DIGEST_BYTES]; DEPTH + 1];
        empty[0] = empty_digest();
        let mut levels = Vec::with_capacity(DEPTH + 1);
        levels.push(first);
        for level in 0..DEPTH {
            empty[level + 1] = parent(level, empty[level], empty[level]);
            let nodes = levels[level]
                .chunks(2)
                .map(|pair| parent(level, pair[0], pair.get(1).copied().unwrap_or(empty[level])))
                .collect();
            levels.push(nodes);
        }
        Some(Self { levels, empty })
    }

    pub(super) fn anchor(&self) -> RecoveryAnchor {
        RecoveryAnchor {
            root: self.levels[DEPTH]
                .first()
                .copied()
                .unwrap_or(self.empty[DEPTH]),
        }
    }

    /// Return a path only if the supplied commitment and rho match the stored leaf.
    pub(super) fn path(&self, position: u32, leaf: LegacyLeaf) -> Option<RecoveryPath> {
        let index = position as usize;
        let stored = self.levels[0].get(index)?;
        let leaf = leaf.encoded();
        if leaf_digest(&leaf) != *stored {
            return None;
        }
        let siblings = core::array::from_fn(|level| {
            let sibling = (index >> level) ^ 1;
            self.levels[level]
                .get(sibling)
                .copied()
                .unwrap_or(self.empty[level])
        });
        Some(RecoveryPath {
            leaf,
            position,
            siblings,
        })
    }
}

/// Independent hashlib vectors for the recovery tags and a full leftmost path.
#[test]
fn blake2b_tree_vectors() {
    let leaf = core::array::from_fn(|i| i as u8);
    let mut root = leaf_digest(&leaf);
    let mut empty = empty_digest();
    assert_eq!(
        root,
        [
            120, 72, 68, 246, 90, 145, 117, 225, 170, 67, 29, 95, 184, 70, 17, 191, 108, 88, 1, 59,
            59, 178, 81, 68, 5, 53, 27, 90, 157, 106, 215, 145, 144, 6, 84, 14
        ]
    );
    assert_eq!(
        empty,
        [
            193, 128, 120, 43, 97, 66, 54, 75, 176, 107, 141, 67, 159, 218, 48, 183, 207, 227, 48,
            47, 240, 154, 218, 181, 65, 51, 117, 76, 36, 205, 122, 97, 201, 72, 195, 62
        ]
    );
    for level in 0..DEPTH {
        root = parent(level, root, empty);
        empty = parent(level, empty, empty);
    }
    assert_eq!(
        root,
        [
            62, 79, 134, 28, 49, 56, 198, 26, 222, 127, 77, 140, 41, 212, 107, 171, 36, 192, 130,
            134, 84, 123, 16, 173, 176, 253, 8, 199, 44, 254, 170, 162, 21, 52, 179, 235
        ]
    );
}
