//! The BLAKE2s-256 tree that the JoinSplit proof opens. A leaf hashes the canonical
//! encoding of a note’s extracted commitment and rho. Each hash binds its layer
//! and the position of its leftmost leaf in the BLAKE2s salt.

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

/// A [`RecoveryPath`] has no sibling at a level where its position is on the right, so the
/// position or the siblings are wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MissingLeftSibling;

impl core::fmt::Display for MissingLeftSibling {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter.write_str("the path lacks a sibling on the left, which its position requires")
    }
}

impl core::error::Error for MissingLeftSibling {}

impl RecoveryPath {
    /// The path of the note with leaf `leaf` at `position` in the pool's note commitment
    /// tree. `siblings` are the 32 nodes beside it in the rehashed tree, from the leaf up.
    ///
    /// Pass `None` for a sibling on the right that has no notes below it, never zeros or
    /// the hash of an empty tree. The sibling at index `level` is on the right if bit
    /// `level` of the position is 0, and on the left if it is 1. The tree fills from the
    /// left, so a sibling on the left always exists, and leaving one out is an error.
    ///
    /// Any other mistake in the leaf, the position or the siblings leads to another root.
    /// Compare [`Self::root`] with the anchor to find it.
    pub fn new(
        position: u32,
        leaf: LegacyLeaf,
        siblings: [Option<[u8; DIGEST_BYTES]>; DEPTH],
    ) -> Result<Self, MissingLeftSibling> {
        let is_missing = |(level, sibling): (usize, &Option<Digest>)| {
            sibling.is_none() && position >> level & 1 == 1
        };
        if siblings.iter().enumerate().any(is_missing) {
            return Err(MissingLeftSibling);
        }
        Ok(Self {
            leaf: leaf.encoded(),
            siblings,
            position,
        })
    }

    /// The root that this path leads to.
    pub fn root(&self) -> RecoveryAnchor {
        let root = self
            .native_root()
            .expect("every constructor makes sure that no sibling on the left is missing");
        RecoveryAnchor { root }
    }

    /// The path of a zero-value input, whose root the statement does not compare with
    /// the anchor. `leaf` is the leaf of the input's own note.
    pub fn dummy(leaf: LegacyLeaf) -> Self {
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

pub(crate) type Personalization = [u8; blake2s_simd::PERSONALBYTES];
/// Identify the Ironwood recovery tree independently of each node's address.
pub(super) const PERSONALIZATION: Personalization = *b"ZcashIRW";
/// Reserve layer 255 for leaves, above the range of parent layers.
pub(crate) const LEAF_LAYER: u8 = 0xff;
const _: () = assert!(DEPTH == u32::BITS as usize);

/// Every recovery tree uses the same little-endian salt layout. Positions count
/// dummy outputs and identify the leftmost leaf below the node.
pub(crate) fn tree_hash(
    personal: Personalization,
    layer: u8,
    position: u32,
    input: &[u8],
) -> Digest {
    let mut salt = [0; blake2s_simd::SALTBYTES];
    let (height, start) = salt.split_at_mut(size_of::<u32>());
    height.copy_from_slice(&u32::from(layer).to_le_bytes());
    start.copy_from_slice(&position.to_le_bytes());
    blake2s_simd::Params::new()
        .hash_length(DIGEST_BYTES)
        .personal(&personal)
        .salt(&salt)
        .hash(input)
        .as_bytes()
        .try_into()
        .unwrap()
}

fn leaf_digest(position: u32, leaf: &[u8; 2 * FIELD_BYTES]) -> Digest {
    tree_hash(PERSONALIZATION, LEAF_LAYER, position, leaf)
}

/// A missing right child makes the message 32 bytes long, even when a present
/// right child would have been all zero. Both lengths fit one BLAKE2s block.
fn parent(level: usize, position: u32, left: Digest, right: Option<Digest>) -> Digest {
    let leftmost = position & (u32::MAX << level << 1);
    let Some(right) = right else {
        return tree_hash(PERSONALIZATION, level as u8, leftmost, &left);
    };
    let mut input = [0; 2 * DIGEST_BYTES];
    input[..DIGEST_BYTES].copy_from_slice(&left);
    input[DIGEST_BYTES..].copy_from_slice(&right);
    tree_hash(PERSONALIZATION, level as u8, leftmost, &input)
}

/// The root of the rehashed commitment tree, which the join-split takes as its anchor.
///
/// The rehashed tree holds the notes of the pool's note commitment tree, dummy outputs
/// included, at the same positions. Every node is an unkeyed BLAKE2s-256 hash with a
/// 32-byte output. Its personalization is the ASCII bytes `ZcashIRW`. Its salt is a layer
/// followed by a position, each as four little-endian bytes:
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
    pub(crate) root: Digest,
}

impl RecoveryAnchor {
    /// Constructs an anchor from the bytes of a tree root.
    ///
    /// This accepts every 32-byte string, so a validator must check that the root is one
    /// that the tree had.
    pub fn from_bytes(root: [u8; 32]) -> Self {
        Self { root }
    }

    /// Returns the bytes of the root.
    pub fn to_bytes(&self) -> [u8; 32] {
        self.root
    }

    /// Encode the three limbs independently, so no root bits are lost.
    pub(crate) fn limbs(self) -> [Fp; ROOT_LIMBS] {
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
    /// including dummy outputs. Returns `None` for no leaves, or more than fit.
    pub fn build(leaves: impl IntoIterator<Item = LegacyLeaf>) -> Option<Self> {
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

    /// The root over every leaf.
    pub fn anchor(&self) -> RecoveryAnchor {
        RecoveryAnchor {
            root: self.levels[DEPTH][0],
        }
    }

    /// Return a path only if the supplied commitment and rho match the stored leaf.
    pub fn path(&self, position: u32, leaf: LegacyLeaf) -> Option<RecoveryPath> {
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
            214, 236, 129, 155, 226, 142, 23, 36, 71, 85, 127, 163, 101, 13, 236, 157, 162, 40, 87,
            20, 127, 230, 188, 142, 200, 19, 77, 101, 177, 13, 44, 45
        ]
    );
    // An odd leaf is the right child of its pair.
    let pair = parent(0, position, [0; DIGEST_BYTES], Some(digest));
    assert_eq!(
        pair,
        [
            149, 113, 26, 216, 21, 149, 101, 215, 150, 99, 165, 173, 117, 172, 167, 71, 138, 90,
            63, 244, 49, 153, 230, 253, 35, 235, 81, 104, 160, 65, 215, 236
        ]
    );
    let mut root = leaf_digest(0, &leaf);
    // A missing right child and a present all-zero child have different lengths.
    assert_ne!(
        parent(0, 0, root, Some([0; DIGEST_BYTES])),
        parent(0, 0, root, None)
    );
    for level in 0..DEPTH {
        root = parent(level, 0, root, None);
    }
    assert_eq!(
        root,
        [
            116, 225, 203, 246, 220, 219, 65, 250, 232, 4, 59, 41, 247, 224, 163, 42, 111, 180,
            144, 27, 254, 17, 78, 44, 232, 204, 232, 16, 187, 116, 157, 50
        ]
    );
    assert!(RecoveryTree::build([]).is_none());

    // An anchor is encoded as the hash output, in the same byte order.
    let anchor = RecoveryAnchor::from_bytes(root);
    assert_eq!(anchor.root, root);
    assert_eq!(anchor.to_bytes(), root);
}

/// Frozen Python hashlib vectors for trees of several notes. Each half of the leaf at a
/// position holds that position as four little-endian bytes, eight times over.
#[test]
fn trees_of_several_notes_match_frozen_vectors() {
    let leaf = |position: u32| {
        let bytes: [u8; FIELD_BYTES] = core::array::from_fn(|i| position.to_le_bytes()[i % 4]);
        LegacyLeaf {
            cmx: ExtractedNoteCommitment::from_bytes(&bytes).unwrap(),
            rho: Rho::from_bytes(&bytes).unwrap(),
        }
    };
    let tree = |notes: u32| RecoveryTree::build((0..notes).map(leaf)).unwrap();
    for (notes, root) in [
        (
            1,
            "8045ab19549263ba9a2222be924de4271d57e00eedec4069572437acbe621bcb",
        ),
        (
            2,
            "318ca55889b163aafb6d8cc1824fa08cc2096e388d9b96d06c615d47443b34b0",
        ),
        (
            3,
            "ebe002825faa7a6a3855474722fa169c245490175cab1380e4bb5503edd66607",
        ),
        (
            5,
            "3c3cc9c908e1d9609c6342ef2b62c803c8b788dd38dba506634147291b743e98",
        ),
        (
            8,
            "bf662f940a9b67649eefb3c94d880f82b871c73abeb0c41992701ad71b0d261b",
        ),
        (
            13,
            "83f856791d4ea6a8bc4a71c39a7b57feb8f4bdfc928eccda7150e6752c197653",
        ),
    ] {
        assert_eq!(
            hex::encode(tree(notes).anchor().root),
            root,
            "{notes} notes"
        );
    }

    // The path of the note at position 9 in the tree of 13 notes.
    let tree = tree(13);
    let path = tree.path(9, leaf(9)).unwrap();
    let siblings = path.siblings.iter().flatten().map(hex::encode);
    assert!(siblings.eq([
        "6cd45457e7ed7aed0e6fd3ccc48e2f7a3af6c72447e5f80e5c5697581d8b7004",
        "ac662ee46b9441b8ed1ef7186e360e44cbdaa2956747c72d24d90456716c019b",
        "022d1ca27bee349552686f783375fd0dbf9a178d3b66902434d4ce72cd891aa6",
        "fd35ba3f8d7be38ba71d130afaa5d8a42cc14953551f0902b9567299ecd54c8d",
    ]));
    assert!(path.siblings[4..].iter().all(Option::is_none));
    assert_eq!(path.native_root().unwrap(), tree.anchor().root);
}
