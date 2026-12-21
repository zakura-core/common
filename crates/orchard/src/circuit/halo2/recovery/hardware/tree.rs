//! The note commitment tree of the demo, which holds note leaves and registration
//! leaves side by side. Both kinds of leaf hash 64 bytes with BLAKE3, under different
//! derive-key contexts, and share the interior nodes of the rehashed tree.

use alloc::vec::Vec;

use crate::{Note, hardware_wallet::TreePath};

use super::super::{
    key_switch_authorization::KeyCommitment,
    tree::{Digest, LegacyLeaf, RecoveryTree, leaf_digest, parent},
};

/// BLAKE3 derive-key context of a registration leaf `H_reg(C)`. It differs from the
/// note, empty leaf and interior node contexts.
pub(super) const REGISTRATION_CONTEXT: &str = "Zcash Ironwood recovery registration leaf v1";

/// The leaf digest of a note: BLAKE3 of its extracted commitment and `rho`, under
/// the note leaf context.
pub fn note_leaf(note: &Note) -> [u8; 32] {
    leaf_digest(&LegacyLeaf::from(note).encoded())
}

/// The registration leaf `H_reg(C)` of a key commitment: BLAKE3 of its 64 bytes,
/// under the registration context.
pub fn registration_leaf(commitment: &KeyCommitment) -> [u8; 32] {
    blake3::derive_key(REGISTRATION_CONTEXT, &commitment.to_bytes())
}

/// The note leaf digest of 64 arbitrary bytes, for showing that the same bytes
/// hash to a different leaf under each context.
pub fn note_leaf_of_bytes(bytes: &[u8; 64]) -> [u8; 32] {
    leaf_digest(bytes)
}

impl TreePath {
    /// The root that this path gives for the leaf digest `leaf`.
    pub fn root(&self, leaf: [u8; 32]) -> [u8; 32] {
        let mut digest = leaf;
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

/// An append-only tree of leaf digests, in position order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HardwareTree {
    leaves: Vec<Digest>,
}

impl HardwareTree {
    /// Rebuild a tree from its leaf digests, as [`Self::leaves`] returns them.
    pub fn from_leaves(leaves: Vec<[u8; 32]>) -> Self {
        Self { leaves }
    }

    /// The leaf digests, in position order.
    pub fn leaves(&self) -> &[[u8; 32]] {
        &self.leaves
    }

    /// Append a leaf digest and return its position.
    pub fn append(&mut self, leaf: [u8; 32]) -> u32 {
        self.leaves.push(leaf);
        (self.leaves.len() - 1) as u32
    }

    /// The root over every leaf so far, with empty leaves after them.
    pub fn root(&self) -> [u8; 32] {
        self.tree().anchor().root
    }

    /// The path of the leaf at `position`, if there is one.
    pub fn path(&self, position: u32) -> Option<TreePath> {
        Some(TreePath {
            position,
            siblings: self.tree().siblings(position)?,
        })
    }

    /// Hash every level. The demo tree is small, so this does not cache levels.
    fn tree(&self) -> RecoveryTree {
        RecoveryTree::from_digests(self.leaves.clone()).expect("demo tree below capacity")
    }
}
