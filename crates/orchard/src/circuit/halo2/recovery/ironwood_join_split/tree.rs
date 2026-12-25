//! The BLAKE2s-256 tree that the recovery proof opens. A leaf hashes the canonical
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

/// The rehashed tree has the depth of the Orchard note commitment tree.
pub(super) const DEPTH: usize = MERKLE_DEPTH_ORCHARD;
const CAPACITY: u64 = 1 << DEPTH;
/// Three little-endian limbs encode all 256 bits, with the last limb padded to 96 bits.
pub(crate) const ROOT_LIMB_BYTES: usize = 12;
pub(crate) const DIGEST_BYTES: usize = blake2s_simd::OUTBYTES;
const _: () = assert!(2 * DIGEST_BYTES == blake2s_simd::BLOCKBYTES);
pub(crate) const ROOT_LIMBS: usize = DIGEST_BYTES.div_ceil(ROOT_LIMB_BYTES);
pub(crate) type Digest = [u8; DIGEST_BYTES];

/// A path in the Orchard-owned rehashed commitment tree.
#[derive(Clone)]
pub struct RecoveryPath {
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
    pub fn dummy(leaf: LegacyLeaf) -> Self {
        Self {
            leaf: leaf.encoded(),
            siblings: [[0; DIGEST_BYTES]; DEPTH],
            position: 0,
        }
    }

    /// Recompute the full BLAKE2s-256 root without reducing it to a field element.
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

/// A leaf of the rehashed tree: a note's extracted commitment and its `rho`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LegacyLeaf {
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
    /// Constructs the leaf of a note from its extracted commitment and `rho`, which
    /// are public on the chain.
    pub fn from_parts(cmx: ExtractedNoteCommitment, rho: Rho) -> Self {
        Self { cmx, rho }
    }

    pub(super) fn encoded(self) -> [u8; 2 * FIELD_BYTES] {
        let mut encoded = [0; 2 * FIELD_BYTES];
        encoded[..FIELD_BYTES].copy_from_slice(&self.cmx.to_bytes());
        encoded[FIELD_BYTES..].copy_from_slice(&self.rho.to_bytes());
        encoded
    }
}

// The final byte of each parent tag is its zero-based height above the leaves.
pub(crate) type Personalization = [u8; blake2s_simd::PERSONALBYTES];
pub(super) const LEAF_TAG: Personalization = *b"IRW1Leaf";
const EMPTY_TAG: Personalization = *b"IRW1Empt";

/// Byte carrying the depth in an interior node's personalization.
pub(super) const LEVEL_BYTE: usize = blake2s_simd::PERSONALBYTES - 1;

pub(super) fn node_tag(level: usize) -> Personalization {
    const _: () = assert!(DEPTH <= 256);
    assert!(level < DEPTH);
    let mut tag = *b"IRW1Nod\0";
    tag[LEVEL_BYTE] = level as u8;
    tag
}

/// BLAKE2s-256 of `input` under `personal`, which every recovery tree hashes with.
pub(crate) fn tree_hash(personal: Personalization, input: &[u8]) -> Digest {
    blake2s_simd::Params::new()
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
pub struct RecoveryAnchor {
    pub(crate) root: Digest,
}

impl RecoveryAnchor {
    /// Constructs an anchor from the bytes of a tree root.
    pub fn from_bytes(root: [u8; 32]) -> Self {
        Self { root }
    }

    /// Returns the bytes of the root.
    pub fn to_bytes(&self) -> [u8; 32] {
        self.root
    }

    /// Encode the three limbs independently, so no root bits are lost.
    pub(super) fn limbs(self) -> [Fp; ROOT_LIMBS] {
        core::array::from_fn(|limb| {
            let mut bytes = [0; size_of::<u128>()];
            let start = limb * ROOT_LIMB_BYTES;
            let end = (start + ROOT_LIMB_BYTES).min(self.root.len());
            bytes[..end - start].copy_from_slice(&self.root[start..end]);
            Fp::from_u128(u128::from_le_bytes(bytes))
        })
    }
}

/// The rehashed tree, with its populated nodes retained to construct Merkle paths.
pub struct RecoveryTree {
    levels: Vec<Vec<Digest>>,
    empty: [Digest; DEPTH + 1],
}

impl core::fmt::Debug for RecoveryTree {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter
            .debug_struct("RecoveryTree")
            .field("leaves", &self.levels[0].len())
            .finish_non_exhaustive()
    }
}

impl RecoveryTree {
    /// Hash the tree over `leaves`. Use the original commitment position order,
    /// including dummy outputs. Returns `None` if there are more leaves than fit.
    pub fn build(leaves: impl IntoIterator<Item = LegacyLeaf>) -> Option<Self> {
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

    /// The root over every leaf, with empty leaves after them.
    pub fn anchor(&self) -> RecoveryAnchor {
        RecoveryAnchor {
            root: self.levels[DEPTH]
                .first()
                .copied()
                .unwrap_or(self.empty[DEPTH]),
        }
    }

    /// Return a path only if the supplied commitment and rho match the stored leaf.
    pub fn path(&self, position: u32, leaf: LegacyLeaf) -> Option<RecoveryPath> {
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
fn blake2s_tree_vectors() {
    let leaf = core::array::from_fn(|i| i as u8);
    let mut root = leaf_digest(&leaf);
    let mut empty = empty_digest();
    assert_eq!(
        root,
        [
            143, 88, 118, 105, 198, 114, 122, 193, 228, 23, 47, 251, 146, 243, 61, 147, 159, 41,
            181, 139, 91, 110, 239, 137, 77, 201, 219, 206, 176, 53, 170, 81,
        ]
    );
    assert_eq!(
        empty,
        [
            133, 234, 45, 209, 187, 217, 23, 121, 27, 123, 67, 29, 195, 76, 200, 119, 85, 236, 35,
            254, 176, 242, 163, 64, 161, 195, 45, 48, 161, 232, 247, 155,
        ]
    );
    for level in 0..DEPTH {
        root = parent(level, root, empty);
        empty = parent(level, empty, empty);
    }
    assert_eq!(
        root,
        [
            203, 86, 134, 198, 10, 130, 142, 214, 71, 182, 179, 208, 8, 33, 191, 182, 172, 252,
            184, 30, 89, 200, 97, 241, 207, 6, 41, 104, 56, 179, 11, 145,
        ]
    );
}
