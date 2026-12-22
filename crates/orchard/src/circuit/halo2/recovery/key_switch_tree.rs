//! The BLAKE2b-288 tree of key switches. It has the recovery tree's depth, digests and
//! personalization layout, with tags of its own, which are placeholders until a ZIP
//! assigns them.

use super::{
    Fp,
    key_switch_authorization::KeyCommitment,
    tree::{
        DEPTH, DIGEST_BYTES, Digest, Nodes, Personalization, ROOT_LIMBS, level_tag, path_root,
        personalize, root_limbs, tree_hash,
    },
};

/// The tag of a key commitment's leaf.
pub(super) const LEAF_TAG: Personalization = personalize(*b"IKS1Leaf");
const EMPTY_TAG: Personalization = personalize(*b"IKS1Empt");

/// Hash the 64 bytes of a key commitment to its leaf.
fn leaf_digest(commitment: &KeyCommitment) -> Digest {
    tree_hash(LEAF_TAG, &commitment.to_bytes())
}

/// The tag separates internal nodes at every tree level.
pub(super) fn node_tag(level: usize) -> Personalization {
    level_tag(*b"IKS1Nod\0", level)
}

/// Hash two child digests in position order, under the tag of their level.
fn parent(level: usize, left: Digest, right: Digest) -> Digest {
    tree_hash(node_tag(level), [left, right].as_flattened())
}

/// The root of a [`KeySwitchTree`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeySwitchRoot(Digest);

impl KeySwitchRoot {
    /// Constructs a root from its bytes.
    pub fn from_bytes(root: [u8; 36]) -> Self {
        Self(root)
    }

    /// Returns the bytes of the root.
    pub fn to_bytes(&self) -> [u8; 36] {
        self.0
    }

    /// The public limbs of the root, encoded as the anchor's are.
    pub(super) fn limbs(self) -> [Fp; ROOT_LIMBS] {
        root_limbs(&self.0)
    }
}

/// The path of a key commitment in a [`KeySwitchTree`]. It shows which key switch is
/// the wallet's, so keep it private.
#[derive(Clone)]
pub struct KeySwitchPath {
    /// Siblings from the leaf level up to the root.
    pub(super) siblings: [Digest; DEPTH],
    /// The position of the leaf.
    pub(super) position: u32,
}

impl core::fmt::Debug for KeySwitchPath {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter
            .debug_struct("KeySwitchPath")
            .finish_non_exhaustive()
    }
}

impl KeySwitchPath {
    /// A path that opens nothing, for a payment that doesn't use the tree.
    pub(super) fn unused() -> Self {
        Self {
            siblings: [[0; DIGEST_BYTES]; DEPTH],
            position: 0,
        }
    }

    /// The root that this path gives for `commitment`.
    pub fn root(&self, commitment: &KeyCommitment) -> KeySwitchRoot {
        let leaf = leaf_digest(commitment);
        KeySwitchRoot(path_root(leaf, self.position, &self.siblings, parent))
    }
}

/// The key commitment of every key switch, in a tree apart from the note commitment
/// tree. A hardware wallet's payment proves privately that its key commitment is here.
/// Every payment carries the root, so none shows which kind of wallet made it.
///
/// A node must:
///
/// - Append the commitment of every key switch transaction it accepts, in block and
///   transaction order, even if the tree already has it. Accepting one takes both of
///   its proofs, and every check that they leave to their caller.
/// - Check a payment against the root after the block of its anchor, on the active
///   chain. If the wallet could pick the root, an old one over fewer wallets would
///   narrow down who pays.
///
/// On one chain, each anchor has one root: every key switch also adds notes, so this
/// root never changes without the anchor changing. Another chain can pair the same
/// anchor with another root, so a reorganization must roll back both trees and the
/// pairs together.
///
/// The tree has the note tree's depth. A key switch adds at least two notes, so the
/// note tree always fills first.
pub struct KeySwitchTree(Nodes);

impl core::fmt::Debug for KeySwitchTree {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter
            .debug_struct("KeySwitchTree")
            .field("leaves", &self.0.leaves())
            .finish_non_exhaustive()
    }
}

impl KeySwitchTree {
    /// Hash the tree over the key commitments of every key switch, in chain order.
    /// Returns `None` if there are more than fit.
    pub fn build(commitments: impl IntoIterator<Item = KeyCommitment>) -> Option<Self> {
        let digests = commitments
            .into_iter()
            .map(|commitment| leaf_digest(&commitment));
        Nodes::build(digests, tree_hash(EMPTY_TAG, &[]), parent).map(Self)
    }

    /// The root over every key switch, with empty leaves after them.
    pub fn root(&self) -> KeySwitchRoot {
        KeySwitchRoot(self.0.root())
    }

    /// The path of `commitment`, or `None` if it is not the one at `position`.
    pub fn path(&self, position: u32, commitment: &KeyCommitment) -> Option<KeySwitchPath> {
        Some(KeySwitchPath {
            siblings: self.0.siblings(position, leaf_digest(commitment))?,
            position,
        })
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::*;

    /// The bytes of six commitments, which fill a right sibling at each of the lowest
    /// three levels. No byte repeats within one, and the last commitment repeats the
    /// first.
    fn commitments() -> [[u8; 64]; 6] {
        [0, 1, 2, 3, 4, 0].map(|index| core::array::from_fn(|byte| (40 * index + byte) as u8))
    }

    #[test]
    fn paths_open_only_their_own_commitment() {
        let commitments = commitments().map(KeyCommitment::from_bytes);
        let tree = KeySwitchTree::build(commitments).unwrap();
        for (position, commitment) in (0..).zip(&commitments) {
            let path = tree.path(position, commitment).unwrap();
            for other in &commitments {
                let same = other.to_bytes() == commitment.to_bytes();
                assert_eq!(path.root(other) == tree.root(), same);
                assert_eq!(tree.path(position, other).is_some(), same);
            }
        }
        assert!(tree.path(6, &commitments[0]).is_none());
    }

    /// Recomputes the root with the tags written out here, so that a changed tag fails.
    #[test]
    fn root_follows_the_hash_conventions() {
        let hash = |tag: &[u8], input: &[u8]| -> Digest {
            let hash = blake2b_simd::Params::new()
                .hash_length(36)
                .personal(tag)
                .hash(input);
            hash.as_bytes().try_into().unwrap()
        };
        let commitments = commitments();
        let mut nodes: Vec<Digest> = commitments
            .iter()
            .map(|bytes| hash(b"IKS1Leaf\0\0\0\0\0\0\0\0", bytes))
            .collect();
        let mut empty = hash(b"IKS1Empt\0\0\0\0\0\0\0\0", &[]);
        for level in 0..DEPTH {
            let mut tag = *b"IKS1Nod\0\0\0\0\0\0\0\0\0";
            tag[7] = level as u8;
            if nodes.len() % 2 == 1 {
                nodes.push(empty);
            }
            nodes = nodes
                .chunks(2)
                .map(|pair| hash(&tag, &pair.concat()))
                .collect();
            empty = hash(&tag, &[empty, empty].concat());
        }
        let root = |commitments: &[[u8; 64]]| {
            let commitments = commitments.iter().copied().map(KeyCommitment::from_bytes);
            KeySwitchTree::build(commitments).unwrap().root().to_bytes()
        };
        assert_eq!(nodes, [root(&commitments)]);
        assert_eq!(root(&[]), empty);
    }
}
