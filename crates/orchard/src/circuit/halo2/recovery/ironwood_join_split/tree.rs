//! The BLAKE2s-256 tree that the recovery proof opens. A leaf hashes the canonical
//! encoding of a note’s extracted commitment and rho. Each hash binds its layer
//! and the position of its leftmost leaf in the personalization field.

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
pub(super) const ROOT_LIMB_BYTES: usize = 12;
pub(super) const DIGEST_BYTES: usize = blake2s_simd::OUTBYTES;
const _: () = assert!(2 * DIGEST_BYTES == blake2s_simd::BLOCKBYTES);
pub(super) const ROOT_LIMBS: usize = DIGEST_BYTES.div_ceil(ROOT_LIMB_BYTES);
pub(super) type Digest = [u8; DIGEST_BYTES];

/// A path in the Orchard-owned rehashed commitment tree.
#[derive(Clone)]
pub(super) struct RecoveryPath {
    /// The canonical encoding of the extracted commitment followed by rho.
    pub(super) leaf: [u8; 2 * FIELD_BYTES],
    /// Only a left child may lack a sibling.
    pub(super) siblings: [Option<Digest>; DEPTH],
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
            siblings: [None; DEPTH],
            position: 0,
        }
    }

    /// Recompute the full BLAKE2s-256 root without reducing it to a field element.
    pub(super) fn native_root(&self) -> Option<Digest> {
        let mut digest = leaf_digest(self.position, &self.leaf);
        for (level, sibling) in self.siblings.iter().enumerate() {
            let (left, right) = if self.position & (1 << level) == 0 {
                (digest, *sibling)
            } else {
                ((*sibling)?, Some(digest))
            };
            digest = parent(level, self.position, left, right);
        }
        Some(digest)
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

// The first word selects the pool and layer. The second is the little-endian
// position of the leftmost leaf below this node, including dummy outputs.
type Personalization = [u8; blake2s_simd::PERSONALBYTES];
pub(super) const LEAF_LAYER: u8 = 0xff;
const _: () = assert!(DEPTH == u32::BITS as usize);

pub(super) fn domain(layer: u8) -> [u8; 4] {
    [b'I', b'R', b'W', layer]
}

fn address(layer: u8, position: u32) -> Personalization {
    let mut tag = [0; blake2s_simd::PERSONALBYTES];
    tag[..4].copy_from_slice(&domain(layer));
    tag[4..].copy_from_slice(&position.to_le_bytes());
    tag
}

fn tree_hash(personal: Personalization, input: &[u8]) -> Digest {
    blake2s_simd::Params::new()
        .hash_length(DIGEST_BYTES)
        .personal(&personal)
        .hash(input)
        .as_bytes()
        .try_into()
        .unwrap()
}

fn leaf_digest(position: u32, leaf: &[u8; 2 * FIELD_BYTES]) -> Digest {
    tree_hash(address(LEAF_LAYER, position), leaf)
}

/// A missing right child makes the message 32 bytes long, even when a present
/// right child would have been all zero. Both lengths fit one BLAKE2s block.
fn parent(level: usize, position: u32, left: Digest, right: Option<Digest>) -> Digest {
    let leftmost = position & (u32::MAX << level << 1);
    let tag = address(level as u8, leftmost);
    let Some(right) = right else {
        return tree_hash(tag, &left);
    };
    let mut input = [0; 2 * DIGEST_BYTES];
    input[..DIGEST_BYTES].copy_from_slice(&left);
    input[DIGEST_BYTES..].copy_from_slice(&right);
    tree_hash(tag, &input)
}

/// The root of the rehashed commitment tree, which the join-split takes as its anchor.
///
/// The rehashed tree holds the notes of the pool's note commitment tree, dummy outputs
/// included, at the same positions. Every node is an unkeyed BLAKE2s-256 hash with a
/// 32-byte output, whose personalization is the ASCII bytes `IRW`, a layer byte, and a
/// position as four little-endian bytes:
///
/// - A leaf has layer `0xff` and the position of its note. It hashes the encoding of the
///   note's extracted commitment followed by that of its rho, 64 bytes in total.
/// - A parent has layer 0 just above the leaves, up to 31 at the root, and the position
///   of the leftmost leaf below it. It hashes its left child followed by its right child,
///   or its left child alone, 32 bytes, if no note is below its right child.
///
/// There is no hash for an empty part of the tree. The tree always has all 32 levels above
/// the leaves, even when it holds one note. A tree without notes has no root, so there is
/// no anchor to accept until the pool has a note.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecoveryAnchor {
    pub(super) root: Digest,
}

impl RecoveryAnchor {
    /// Reads the root of the rehashed tree.
    ///
    /// This accepts every 32-byte string, so a validator must check that the root is one
    /// that the tree had.
    pub fn from_bytes(root: [u8; DIGEST_BYTES]) -> Self {
        Self { root }
    }

    /// Returns the encoding of the root.
    pub fn to_bytes(self) -> [u8; DIGEST_BYTES] {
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

/// Retain populated nodes so fixtures can construct Merkle paths.
pub(super) struct RecoveryTree {
    levels: Vec<Vec<Digest>>,
}

impl RecoveryTree {
    /// Use the original commitment position order, including dummy outputs.
    pub(super) fn build(leaves: impl IntoIterator<Item = LegacyLeaf>) -> Option<Self> {
        let mut first = Vec::new();
        for leaf in leaves {
            if first.len() as u64 == CAPACITY {
                return None;
            }
            first.push(leaf_digest(first.len() as u32, &leaf.encoded()));
        }

        // A completely empty tree has no anchor.
        if first.is_empty() {
            return None;
        }
        let mut levels = Vec::with_capacity(DEPTH + 1);
        levels.push(first);
        for level in 0..DEPTH {
            let nodes = levels[level]
                .chunks(2)
                .enumerate()
                .map(|(index, pair)| {
                    let position = ((index * 2) as u32) << level;
                    parent(level, position, pair[0], pair.get(1).copied())
                })
                .collect();
            levels.push(nodes);
        }
        Some(Self { levels })
    }

    pub(super) fn anchor(&self) -> RecoveryAnchor {
        RecoveryAnchor {
            root: self.levels[DEPTH][0],
        }
    }

    /// Return a path only if the supplied commitment and rho match the stored leaf.
    pub(super) fn path(&self, position: u32, leaf: LegacyLeaf) -> Option<RecoveryPath> {
        let index = position as usize;
        let stored = self.levels[0].get(index)?;
        let leaf = leaf.encoded();
        if leaf_digest(position, &leaf) != *stored {
            return None;
        }
        let siblings = core::array::from_fn(|level| {
            let sibling = (index >> level) ^ 1;
            self.levels[level].get(sibling).copied()
        });
        Some(RecoveryPath {
            leaf,
            position,
            siblings,
        })
    }
}

/// Frozen Python hashlib vectors for a right child and a unary path.
#[test]
fn blake2s_tree_vectors() {
    let leaf = core::array::from_fn(|i| i as u8);
    let position = 0x8123_4567;
    let digest = leaf_digest(position, &leaf);
    assert_eq!(
        digest,
        [
            141, 13, 73, 121, 149, 101, 77, 116, 188, 131, 45, 98, 195, 140, 97, 1, 175, 58, 167,
            245, 220, 145, 143, 68, 104, 197, 146, 220, 100, 55, 150, 53
        ]
    );
    let pair = parent(0, position, digest, Some([0; DIGEST_BYTES]));
    assert_eq!(
        pair,
        [
            250, 34, 253, 125, 92, 100, 136, 177, 60, 19, 58, 26, 252, 252, 59, 188, 185, 42, 167,
            89, 121, 92, 215, 254, 32, 216, 221, 248, 40, 224, 156, 153
        ]
    );
    assert_ne!(pair, parent(0, position, digest, None));
    let mut root = leaf_digest(0, &leaf);
    for level in 0..DEPTH {
        root = parent(level, 0, root, None);
    }
    assert_eq!(
        root,
        [
            245, 128, 22, 216, 80, 16, 14, 102, 21, 9, 50, 24, 160, 70, 101, 176, 58, 212, 77, 131,
            93, 225, 209, 196, 139, 245, 45, 171, 34, 37, 75, 226
        ]
    );
    assert!(RecoveryTree::build([]).is_none());

    // An anchor is encoded as the hash output, in the same byte order.
    let anchor = RecoveryAnchor::from_bytes(root);
    assert_eq!(anchor.root, root);
    assert_eq!(anchor.to_bytes(), root);
}
