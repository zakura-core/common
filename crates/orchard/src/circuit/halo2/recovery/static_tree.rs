//! The rehashed note commitment tree of a closed pool.
//!
//! A leaf holds a note commitment, its ephemeral key and the part of its ciphertext that
//! holds the note, with no digest of the rest of the ciphertext.
//!
//! The hash is BLAKE2s-256, as in the Ironwood tree of [`super::tree`]. The leaves, the
//! empty leaf and each level of nodes have a personalization of their own, which also names
//! the pool. A tree fills from the left, and the hash of an empty subtree stands for the
//! part that no leaf has reached.
//!
//! The specification has keyed BLAKE3 instead, with the position of each node in its key,
//! and a node with no right child hashes its left child alone.

use alloc::vec::Vec;

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::hash_256s;
use hinoki::{BinaryCircuitBuilder, BinaryWire};

use super::{
    FIELD_BYTES,
    tree::{
        DIGEST_BYTES, Digest, LEVEL_BYTE, Personalization, ROOT_LIMB_BYTES, ROOT_LIMBS, tree_hash,
    },
    wires::{BYTE_BITS, inputs},
};

/// The height of the tree. The specification has not fixed it. It must cover every position
/// that the pool used before it closed, and this is the height that its cost model takes.
pub(super) const DEPTH: usize = 27;

/// A closed pool, by its byte in the personalizations of its tree. The compiler refuses two
/// pools with the same byte.
#[derive(Clone, Copy)]
#[repr(u8)]
pub(super) enum Pool {
    Orchard = b'O',
    Sapling = b'S',
}

impl Pool {
    /// The identifier of the pool in the specification.
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Orchard => "Orchard",
            Self::Sapling => "Sapling",
        }
    }
}

/// What a personalization hashes, as in the tags of [`super::tree`]. The byte of the pool
/// replaces the one at [`POOL_BYTE`], so the leaves of Orchard hash under `STO1Leaf`.
const LEAF_TAG: Personalization = *b"ST_1Leaf";
const EMPTY_TAG: Personalization = *b"ST_1Empt";
/// The last byte holds the level of the node.
const NODE_TAG: Personalization = *b"ST_1Nod\0";
const POOL_BYTE: usize = 2;
const _: () = assert!(DEPTH <= 1 << u8::BITS);

/// The part of a note ciphertext that holds the note itself, without its memo.
pub(super) const CIPHERTEXT_BYTES: usize = 52;
pub(super) const LEAF_BYTES: usize = 2 * FIELD_BYTES + CIPHERTEXT_BYTES;

/// The personalization of the hash that `tag` names, in the tree of `pool`.
fn personalization(mut tag: Personalization, pool: Pool) -> Personalization {
    tag[POOL_BYTE] = pool as u8;
    tag
}

/// The personalization of the hash of a leaf's contents.
fn leaf_tag(pool: Pool) -> Personalization {
    personalization(LEAF_TAG, pool)
}

/// The personalization of the hash of a node at `level`, from its two children.
fn node_tag(pool: Pool, level: usize) -> Personalization {
    let mut tag = NODE_TAG;
    tag[LEVEL_BYTE] = level as u8;
    personalization(tag, pool)
}

/// Hash a node at `level` from its children.
fn node(pool: Pool, level: usize, left: &Digest, right: &Digest) -> Digest {
    tree_hash(node_tag(pool, level), &[&left[..], right].concat())
}

/// The hash of an empty subtree at each level, from the empty leaf up to an empty tree.
fn empty(pool: Pool) -> [Digest; DEPTH + 1] {
    let mut empty = [tree_hash(personalization(EMPTY_TAG, pool), &[]); DEPTH + 1];
    for level in 0..DEPTH {
        empty[level + 1] = node(pool, level, &empty[level], &empty[level]);
    }
    empty
}

/// What the tree keeps of a note: its commitment, and what its owner needs to decrypt it.
#[derive(Clone, Copy)]
pub(super) struct StaticLeaf {
    /// The encoding of the extracted commitment.
    pub(super) cmx: [u8; FIELD_BYTES],
    /// The encoding of the ephemeral key.
    pub(super) epk: [u8; FIELD_BYTES],
    pub(super) ciphertext: [u8; CIPHERTEXT_BYTES],
}

impl StaticLeaf {
    fn encoded(&self) -> [u8; LEAF_BYTES] {
        let mut encoded = [0; LEAF_BYTES];
        encoded[..FIELD_BYTES].copy_from_slice(&self.cmx);
        encoded[FIELD_BYTES..2 * FIELD_BYTES].copy_from_slice(&self.epk);
        encoded[2 * FIELD_BYTES..].copy_from_slice(&self.ciphertext);
        encoded
    }

    /// The hash of the leaf in the tree of `pool`.
    fn digest(&self, pool: Pool) -> Digest {
        tree_hash(leaf_tag(pool), &self.encoded())
    }
}

/// A path from a leaf of the tree to its root.
#[derive(Clone)]
pub(super) struct StaticPath {
    pub(super) leaf: StaticLeaf,
    pub(super) position: u32,
    /// The sibling of the node at each level, from the leaf up.
    pub(super) siblings: [Digest; DEPTH],
}

impl StaticPath {
    /// The root that the path computes in the tree of `pool`.
    pub(super) fn root(&self, pool: Pool) -> Digest {
        let mut digest = self.leaf.digest(pool);
        for (level, sibling) in self.siblings.iter().enumerate() {
            digest = if self.position >> level & 1 == 0 {
                node(pool, level, &digest, sibling)
            } else {
                node(pool, level, sibling, &digest)
            };
        }
        digest
    }
}

/// Every node of a pool's tree, by level.
pub(super) struct StaticTree {
    leaves: Vec<StaticLeaf>,
    levels: Vec<Vec<Digest>>,
    empty: [Digest; DEPTH + 1],
}

impl StaticTree {
    /// Build the tree of `pool` from its leaves in commitment order. There is no tree
    /// without a leaf, or with more leaves than its height allows.
    pub(super) fn build(pool: Pool, leaves: Vec<StaticLeaf>) -> Option<Self> {
        if leaves.is_empty() || leaves.len() as u64 > 1 << DEPTH {
            return None;
        }
        let empty = empty(pool);
        let mut levels = Vec::with_capacity(DEPTH + 1);
        levels.push(
            leaves
                .iter()
                .map(|leaf| leaf.digest(pool))
                .collect::<Vec<_>>(),
        );
        for level in 0..DEPTH {
            let parents = levels[level]
                .chunks(2)
                .map(|pair| node(pool, level, &pair[0], pair.get(1).unwrap_or(&empty[level])))
                .collect();
            levels.push(parents);
        }
        Some(Self {
            leaves,
            levels,
            empty,
        })
    }

    pub(super) fn root(&self) -> Digest {
        self.levels[DEPTH][0]
    }

    /// The path from the leaf at `position`.
    pub(super) fn path(&self, position: u32) -> Option<StaticPath> {
        let index = position as usize;
        Some(StaticPath {
            leaf: *self.leaves.get(index)?,
            position,
            siblings: core::array::from_fn(|level| {
                let sibling = self.levels[level].get((index >> level) ^ 1);
                *sibling.unwrap_or(&self.empty[level])
            }),
        })
    }
}

/// The root of the tree of `pool` over binary wires, along a path from the leaf that holds
/// `leaf`, after the bits of the position of that leaf. They say on which side of its
/// sibling each node of the path is. The position and the path are the next inputs of the
/// circuit. The root fills the limbs of an anchor, so zeros follow its digest, as in the
/// Ironwood tree.
pub(super) fn root(
    circuit: &mut BinaryCircuitBuilder,
    pool: Pool,
    leaf: &[BinaryWire],
) -> Result<(Vec<BinaryWire>, Vec<BinaryWire>), &'static str> {
    let position = inputs(circuit, DEPTH)?;
    let mut node = hash_256s(circuit, &leaf_tag(pool), leaf)?.concat();
    for (level, is_right) in position.iter().enumerate() {
        let mut sibling = inputs(circuit, DIGEST_BYTES * BYTE_BITS)?;
        for (node, sibling) in node.iter_mut().zip(&mut sibling) {
            let difference = circuit.derive(node.clone().xor(sibling)?)?;
            let swap = circuit.and(&difference, is_right)?;
            *node = circuit.derive(node.clone().xor(&swap)?)?;
            *sibling = circuit.derive(sibling.clone().xor(&swap)?)?;
        }
        let children = [node, sibling].concat();
        node = hash_256s(circuit, &node_tag(pool, level), &children)?.concat();
    }
    for _ in node.len()..ROOT_LIMBS * ROOT_LIMB_BYTES * BYTE_BITS {
        node.push(circuit.assign(BinaryWire::constant(false), None)?);
    }
    Ok((position, node))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_path_computes_the_root() {
        const LEAVES: u8 = 5;
        let leaves: Vec<_> = (1..=LEAVES)
            .map(|byte| StaticLeaf {
                cmx: [byte; FIELD_BYTES],
                epk: [byte; FIELD_BYTES],
                ciphertext: [byte; CIPHERTEXT_BYTES],
            })
            .collect();
        let last = blake2s_simd::Params::new()
            .personal(b"STO1Leaf")
            .hash(&leaves[4].encoded());
        let tree = StaticTree::build(Pool::Orchard, leaves).unwrap();
        assert_eq!(tree.levels[0][4][..], *last.as_bytes());
        // An independent hashlib vector, which also covers the nodes and the empty subtrees.
        assert_eq!(
            tree.root(),
            [
                37, 69, 33, 177, 115, 222, 107, 253, 150, 117, 202, 3, 65, 47, 154, 34, 245, 163,
                236, 222, 28, 39, 227, 217, 87, 84, 101, 110, 149, 108, 239, 84,
            ]
        );
        for position in 0..u32::from(LEAVES) {
            assert_eq!(
                tree.path(position).unwrap().root(Pool::Orchard),
                tree.root()
            );
        }
        assert!(tree.path(LEAVES.into()).is_none());
        assert!(StaticTree::build(Pool::Orchard, Vec::new()).is_none());
    }
}
