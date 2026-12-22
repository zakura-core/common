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

    /// Recompute the full BLAKE2b-288 root without reducing it to a field element.
    pub(super) fn native_root(&self) -> Digest {
        path_root(
            leaf_digest(&self.leaf),
            self.position,
            &self.siblings,
            parent,
        )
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

// Tags occupy the first eight personalization bytes. Interior nodes put
// the zero-based level in the last tag byte. All other bytes are zero.
pub(super) type Personalization = [u8; PERSONALIZATION_BYTES];
pub(super) const fn personalize(tag: [u8; 8]) -> Personalization {
    let mut result = [0; PERSONALIZATION_BYTES];
    result.split_at_mut(tag.len()).0.copy_from_slice(&tag);
    result
}

pub(super) const LEAF_TAG: Personalization = personalize(*b"IRW1Leaf");
const EMPTY_TAG: Personalization = personalize(*b"IRW1Empt");

pub(super) fn node_tag(level: usize) -> Personalization {
    level_tag(*b"IRW1Nod\0", level)
}

/// Put the level of an internal node in the last byte of its tree's `tag`.
pub(super) fn level_tag(mut tag: [u8; 8], level: usize) -> Personalization {
    const _: () = assert!(DEPTH <= 256);
    assert!(level < DEPTH);
    tag[7] = level as u8;
    personalize(tag)
}

/// Hash `input` to a node of the tree that `personal` names.
pub(super) fn tree_hash(personal: Personalization, input: &[u8]) -> Digest {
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
pub struct RecoveryAnchor {
    pub(super) root: Digest,
}

impl RecoveryAnchor {
    /// Constructs an anchor from the bytes of a tree root.
    pub fn from_bytes(root: [u8; 36]) -> Self {
        Self { root }
    }

    /// Returns the bytes of the root.
    pub fn to_bytes(&self) -> [u8; 36] {
        self.root
    }

    /// The public limbs of the root.
    pub(super) fn limbs(self) -> [Fp; ROOT_LIMBS] {
        root_limbs(&self.root)
    }
}

/// Encode the three limbs of a root independently, so no bits are lost.
pub(super) fn root_limbs(root: &Digest) -> [Fp; ROOT_LIMBS] {
    let (limbs, _) = root.as_chunks::<ROOT_LIMB_BYTES>();
    core::array::from_fn(|limb| {
        let mut bytes = [0; size_of::<u128>()];
        bytes[..ROOT_LIMB_BYTES].copy_from_slice(&limbs[limb]);
        Fp::from_u128(u128::from_le_bytes(bytes))
    })
}

/// The root that a path gives for the leaf digest `digest`. `parent` hashes the two
/// children of a node at each level.
pub(super) fn path_root(
    mut digest: Digest,
    position: u32,
    siblings: &[Digest; DEPTH],
    parent: impl Fn(usize, Digest, Digest) -> Digest,
) -> Digest {
    for (level, sibling) in siblings.iter().enumerate() {
        let (left, right) = if position & (1 << level) == 0 {
            (digest, *sibling)
        } else {
            (*sibling, digest)
        };
        digest = parent(level, left, right);
    }
    digest
}

/// The populated nodes of a tree of [`DEPTH`] levels, retained to construct Merkle
/// paths. The caller hashes the leaves and gives the hash of two children at each
/// level, so that each tree can hash under its own contexts.
pub(super) struct Nodes {
    levels: Vec<Vec<Digest>>,
    empty: [Digest; DEPTH + 1],
}

impl Nodes {
    /// Hash the tree over leaf digests in position order, with `empty_leaf` after
    /// them. Returns `None` if there are more leaves than fit.
    pub(super) fn build(
        leaves: impl IntoIterator<Item = Digest>,
        empty_leaf: Digest,
        parent: impl Fn(usize, Digest, Digest) -> Digest,
    ) -> Option<Self> {
        let mut first = Vec::new();
        for leaf in leaves {
            if first.len() as u64 == CAPACITY {
                return None;
            }
            first.push(leaf);
        }

        let mut empty = [empty_leaf; DEPTH + 1];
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

    /// The number of leaves.
    pub(super) fn leaves(&self) -> usize {
        self.levels[0].len()
    }

    /// The root over every leaf, with empty leaves after them.
    pub(super) fn root(&self) -> Digest {
        self.levels[DEPTH]
            .first()
            .copied()
            .unwrap_or(self.empty[DEPTH])
    }

    /// The siblings of the leaf at `position`, from the leaf level up, or `None` if
    /// `leaf` is not the digest there.
    pub(super) fn siblings(&self, position: u32, leaf: Digest) -> Option<[Digest; DEPTH]> {
        let index = position as usize;
        if *self.levels[0].get(index)? != leaf {
            return None;
        }
        Some(core::array::from_fn(|level| {
            let sibling = (index >> level) ^ 1;
            self.levels[level]
                .get(sibling)
                .copied()
                .unwrap_or(self.empty[level])
        }))
    }
}

/// The rehashed tree, with its populated nodes retained to construct Merkle paths.
pub struct RecoveryTree(Nodes);

impl core::fmt::Debug for RecoveryTree {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter
            .debug_struct("RecoveryTree")
            .field("leaves", &self.0.leaves())
            .finish_non_exhaustive()
    }
}

impl RecoveryTree {
    /// Hash the tree over `leaves`. Use the original commitment position order,
    /// including dummy outputs. Returns `None` if there are more leaves than fit.
    pub fn build(leaves: impl IntoIterator<Item = LegacyLeaf>) -> Option<Self> {
        let digests = leaves.into_iter().map(|leaf| leaf_digest(&leaf.encoded()));
        Nodes::build(digests, empty_digest(), parent).map(Self)
    }

    /// The root over every leaf, with empty leaves after them.
    pub fn anchor(&self) -> RecoveryAnchor {
        RecoveryAnchor {
            root: self.0.root(),
        }
    }

    /// Return a path only if the supplied commitment and rho match the stored leaf.
    pub fn path(&self, position: u32, leaf: LegacyLeaf) -> Option<RecoveryPath> {
        let leaf = leaf.encoded();
        Some(RecoveryPath {
            siblings: self.0.siblings(position, leaf_digest(&leaf))?,
            leaf,
            position,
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
