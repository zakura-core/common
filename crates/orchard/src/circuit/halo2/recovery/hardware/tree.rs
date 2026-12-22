//! The two trees of the demo. The rehashed note commitment tree holds note leaves
//! only. The key switch tree holds the leaf `H_reg(C)` of every key switch, so
//! wallets that never switch keys can ignore it. Both have the same depth, and each
//! hashes its leaves, empty leaves and nodes under its own derive-key contexts.

use alloc::{format, string::String, vec::Vec};

use crate::{Note, hardware_wallet::TreePath};

use super::super::{
    key_switch_authorization::KeyCommitment,
    tree::{Digest, EMPTY_CONTEXT, LegacyLeaf, RecoveryTree, leaf_digest, node_context},
};

/// BLAKE3 derive-key context of a key switch leaf `H_reg(C)`.
pub(super) const REGISTRATION_CONTEXT: &str = "Zcash Ironwood key switch leaf v1";
/// BLAKE3 derive-key context of an empty leaf of the key switch tree.
const KEY_SWITCH_EMPTY_CONTEXT: &str = "Zcash Ironwood key switch empty leaf v1";
/// Prefix of the derive-key context of each level of the key switch tree.
const KEY_SWITCH_NODE_CONTEXT: &str = "Zcash Ironwood key switch interior node v1";

/// The derive-key context of the key switch tree's nodes at `level`.
pub(super) fn key_switch_node_context(level: usize) -> String {
    format!("{KEY_SWITCH_NODE_CONTEXT}, level {level}")
}

/// The leaf digest of a note: BLAKE3 of its extracted commitment and `rho`, under
/// the note leaf context.
pub fn note_leaf(note: &Note) -> [u8; 32] {
    leaf_digest(&LegacyLeaf::from(note).encoded())
}

/// The key switch leaf `H_reg(C)` of a key commitment: BLAKE3 of its 64 bytes,
/// under the key switch leaf context.
pub fn registration_leaf(commitment: &KeyCommitment) -> [u8; 32] {
    blake3::derive_key(REGISTRATION_CONTEXT, &commitment.to_bytes())
}

/// The note leaf digest of 64 arbitrary bytes, for showing that the same bytes
/// hash to a different leaf under each context.
pub fn note_leaf_of_bytes(bytes: &[u8; 64]) -> [u8; 32] {
    leaf_digest(bytes)
}

/// Which tree a [`HardwareTree`] is, which sets the contexts it hashes under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TreeKind {
    /// The rehashed note commitment tree.
    Notes,
    /// The tree of key switches.
    KeySwitches,
}

/// An append-only tree of leaf digests, in position order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HardwareTree {
    kind: TreeKind,
    leaves: Vec<Digest>,
}

impl HardwareTree {
    /// The tree of `kind` over leaf digests in position order.
    pub fn new(kind: TreeKind, leaves: Vec<[u8; 32]>) -> Self {
        Self { kind, leaves }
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

    /// Hash every level. The demo trees are small, so this does not cache levels.
    fn tree(&self) -> RecoveryTree {
        let leaves = self.leaves.clone();
        match self.kind {
            TreeKind::Notes => RecoveryTree::from_digests(leaves, EMPTY_CONTEXT, node_context),
            TreeKind::KeySwitches => RecoveryTree::from_digests(
                leaves,
                KEY_SWITCH_EMPTY_CONTEXT,
                key_switch_node_context,
            ),
        }
        .expect("demo tree below capacity")
    }
}
