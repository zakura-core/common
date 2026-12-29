//! The rehashed note trees, written from their description.
//!
//! Every node is a BLAKE2s-256 hash with the pool's personalization, whose salt is the node's
//! layer and the position of its leftmost leaf. A node with nothing below its right child
//! hashes its left child alone.

use super::ledger::Pool;

/// The layer of a leaf. Parents count up from 0.
const LEAF: u32 = 0xff;

type Hash = [u8; 32];

fn depth(pool: Pool) -> usize {
    match pool {
        Pool::Sapling | Pool::Orchard => 27,
        Pool::Ironwood => 32,
    }
}

fn hash(pool: Pool, layer: u32, position: u32, message: &[u8]) -> Hash {
    let personal = match pool {
        Pool::Sapling => b"ZcashSAP",
        Pool::Orchard => b"ZcashORC",
        Pool::Ironwood => b"ZcashIRW",
    };
    let salt = [layer.to_le_bytes(), position.to_le_bytes()].concat();
    let hash = (blake2s_simd::Params::new().hash_length(32))
        .personal(personal)
        .salt(&salt)
        .hash(message);
    *hash.as_array()
}

fn parent(pool: Pool, layer: usize, position: u32, left: &Hash, right: Option<&Hash>) -> Hash {
    let mut message = left.to_vec();
    message.extend(right.into_iter().flatten());
    hash(pool, layer as u32, position, &message)
}

/// The levels of a tree, from its leaves to its root.
pub struct Tree {
    pool: Pool,
    levels: Vec<Vec<Hash>>,
}

impl Tree {
    /// The tree of these leaves, or `None` without any.
    pub fn new<'a>(pool: Pool, leaves: impl IntoIterator<Item = &'a [u8]>) -> Option<Self> {
        let leaves: Vec<_> = (leaves.into_iter().enumerate())
            .map(|(position, leaf)| hash(pool, LEAF, position as u32, leaf))
            .collect();
        if leaves.is_empty() {
            return None;
        }
        let mut levels = vec![leaves];
        for layer in 0..depth(pool) {
            let above = (levels[layer].chunks(2).enumerate())
                .map(|(index, pair)| {
                    let position = (index << (layer + 1)) as u32;
                    parent(pool, layer, position, &pair[0], pair.get(1))
                })
                .collect();
            levels.push(above);
        }
        Some(Self { pool, levels })
    }

    pub fn root(&self) -> Hash {
        self.levels[depth(self.pool)][0]
    }

    /// The nodes beside the path from the leaf at `position`, from the leaf up.
    pub fn siblings(&self, position: u32) -> Siblings {
        (0..depth(self.pool))
            .map(|layer| {
                let index = (position as usize >> layer) ^ 1;
                self.levels[layer].get(index).copied()
            })
            .collect()
    }
}

/// The nodes beside a path. One on the right is `None` if it has no leaves.
pub type Siblings = Vec<Option<Hash>>;

/// The root above `leaf`, or `None` if these cannot be the siblings of a path.
pub fn root_above(pool: Pool, leaf: &[u8], position: u32, siblings: &Siblings) -> Option<Hash> {
    if siblings.len() != depth(pool) || u64::from(position) >> depth(pool) != 0 {
        return None;
    }
    let mut node = hash(pool, LEAF, position, leaf);
    for (layer, sibling) in siblings.iter().enumerate() {
        let leftmost = (u64::from(position) >> (layer + 1) << (layer + 1)) as u32;
        node = match position >> layer & 1 {
            0 => parent(pool, layer, leftmost, &node, sibling.as_ref()),
            _ => parent(pool, layer, leftmost, sibling.as_ref()?, Some(&node)),
        };
    }
    Some(node)
}
