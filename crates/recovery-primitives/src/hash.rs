//! The pools, their leaves, and the position-based tree hash.

use blake2s_simd::Params;
use thiserror::Error;

/// The hash of a leaf or of an inner node of a note tree.
pub type NodeHash = [u8; 32];

/// A block hash in internal byte order (the reverse of the displayed order).
pub type BlockHash = [u8; 32];

/// The hash layer of leaves. Inner nodes use their level, which is at most 31.
const LEAF_LAYER: u8 = 0xff;

/// The longest leaf contents of any pool.
const MAX_LEAF_BYTES: usize = 148;

/// A shielded pool with a rehashed note tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Pool {
    /// The Sapling pool.
    Sapling,
    /// The Orchard pool.
    Orchard,
    /// The Ironwood pool.
    Ironwood,
}

impl Pool {
    /// The number of levels between a leaf and the root, and so the length of a path.
    pub const fn depth(self) -> u8 {
        match self {
            Pool::Sapling | Pool::Orchard => 27,
            Pool::Ironwood => 32,
        }
    }

    /// The number of bytes in the contents of a leaf.
    pub const fn leaf_len(self) -> usize {
        match self {
            Pool::Sapling => 116,
            Pool::Orchard => MAX_LEAF_BYTES,
            Pool::Ironwood => 64,
        }
    }

    /// The number of notes the tree can hold.
    pub const fn capacity(self) -> u64 {
        1 << self.depth()
    }

    /// The BLAKE2s personalization of every hash in the pool's tree.
    const fn personalization(self) -> [u8; 8] {
        match self {
            Pool::Sapling => *b"ZcashSAP",
            Pool::Orchard => *b"ZcashORC",
            Pool::Ironwood => *b"ZcashIRW",
        }
    }
}

/// Leaves, sections or paths of two different pools were used together.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("expected the {expected:?} pool, found {found:?}")]
pub struct PoolMismatch {
    /// The pool of the tree in use.
    pub expected: Pool,
    /// The pool of the value given to it.
    pub found: Pool,
}

impl PoolMismatch {
    /// Reject a value from a different pool.
    pub fn check(expected: Pool, found: Pool) -> Result<(), Self> {
        if expected == found {
            Ok(())
        } else {
            Err(Self { expected, found })
        }
    }
}

/// Stored leaf contents have the wrong length for their pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("a {pool:?} leaf has {} bytes, found {found}", pool.leaf_len())]
pub struct LeafLengthError {
    /// The pool the leaf was read for.
    pub pool: Pool,
    /// The number of bytes given.
    pub found: usize,
}

/// The public contents of one note that its leaf commits to.
///
/// The trees hold a leaf for every shielded output or Action of a block, including dummies, in
/// block order.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Leaf {
    pool: Pool,
    /// The contents, followed by zeros up to the length of the longest leaf.
    bytes: [u8; MAX_LEAF_BYTES],
}

impl Leaf {
    /// The leaf of a Sapling output: its note commitment, its ephemeral key and the first 52
    /// bytes of its note ciphertext.
    pub fn sapling(cmu: &[u8; 32], ephemeral_key: &[u8; 32], ciphertext: &[u8; 52]) -> Self {
        Self::from_parts(Pool::Sapling, &[cmu, ephemeral_key, ciphertext])
    }

    /// The leaf of an Orchard Action: its note commitment, the note's `rho`, its ephemeral key
    /// and the first 52 bytes of its note ciphertext.
    ///
    /// The `rho` of the note is the nullifier the same Action reveals.
    pub fn orchard(
        cmx: &[u8; 32],
        rho: &[u8; 32],
        ephemeral_key: &[u8; 32],
        ciphertext: &[u8; 52],
    ) -> Self {
        Self::from_parts(Pool::Orchard, &[cmx, rho, ephemeral_key, ciphertext])
    }

    /// The leaf of an Ironwood Action: its note commitment and the nullifier the same Action
    /// reveals.
    pub fn ironwood(cmx: &[u8; 32], nullifier: &[u8; 32]) -> Self {
        Self::from_parts(Pool::Ironwood, &[cmx, nullifier])
    }

    /// Restores a leaf from the bytes [`Leaf::as_bytes`] returned.
    pub fn from_bytes(pool: Pool, bytes: &[u8]) -> Result<Self, LeafLengthError> {
        if bytes.len() == pool.leaf_len() {
            Ok(Self::from_parts(pool, &[bytes]))
        } else {
            Err(LeafLengthError {
                pool,
                found: bytes.len(),
            })
        }
    }

    /// Joins parts whose total length is the pool's leaf length.
    fn from_parts(pool: Pool, parts: &[&[u8]]) -> Self {
        let mut bytes = [0; MAX_LEAF_BYTES];
        for (to, from) in bytes.iter_mut().zip(parts.iter().copied().flatten()) {
            *to = *from;
        }
        Self { pool, bytes }
    }

    /// The pool this leaf belongs to.
    pub fn pool(&self) -> Pool {
        self.pool
    }

    /// The leaf contents, [`Pool::leaf_len`] bytes long.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.pool.leaf_len()]
    }

    /// The leaf's hash at the given position of the pool's tree.
    pub fn hash(&self, position: u32) -> NodeHash {
        node_hash(self.pool, LEAF_LAYER, position, &[self.as_bytes()])
    }
}

impl std::fmt::Debug for Leaf {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Leaf")
            .field("pool", &self.pool)
            .field("bytes", &self.as_bytes())
            .finish()
    }
}

/// Hashes a message with the node's place in the tree as the salt: its layer, then the position of
/// the leftmost leaf below it.
fn node_hash(pool: Pool, layer: u8, position: u32, message: &[&[u8]]) -> NodeHash {
    let mut salt = [0; 8];
    salt[..4].copy_from_slice(&u32::from(layer).to_le_bytes());
    salt[4..].copy_from_slice(&position.to_le_bytes());
    let mut state = Params::new()
        .hash_length(32)
        .personal(&pool.personalization())
        .salt(&salt)
        .to_state();
    for part in message {
        state.update(part);
    }
    *state.finalize().as_array()
}

/// The hash of a parent at level `level`, where 0 means the parents of leaves.
///
/// `position` is the position of any leaf below the node. A node without a right child hashes
/// its left child alone.
pub fn parent_hash(
    pool: Pool,
    level: u8,
    position: u32,
    left: &NodeHash,
    right: Option<&NodeHash>,
) -> NodeHash {
    // The low `level + 1` bits select a leaf below the node. The shift is done in 64 bits
    // because it reaches 32 at the root of the Ironwood tree. The result is at most `position`,
    // so it fits.
    let leftmost = (u64::from(position) >> (level + 1) << (level + 1)) as u32;
    match right {
        Some(right) => node_hash(pool, level, leftmost, &[left, right]),
        None => node_hash(pool, level, leftmost, &[left]),
    }
}

/// A subtree, or the top of a tree, with every node kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rows {
    /// The nodes of each level, from the lowest to the single node at the top. Every row is
    /// empty if the lowest one is.
    rows: Vec<Vec<NodeHash>>,
}

impl Rows {
    /// Hashes `nodes` up from level `bottom` to level `top`.
    ///
    /// `start` is the position of the first leaf below the first node. It must be the first
    /// leaf of a node at level `top`, and that node must have room for all of `nodes`.
    pub fn build(pool: Pool, nodes: Vec<NodeHash>, start: u64, bottom: u8, top: u8) -> Self {
        let mut rows = vec![nodes];
        for level in bottom..top {
            let below = &rows[rows.len() - 1];
            let row = below
                .chunks(2)
                .enumerate()
                .map(|(index, children)| {
                    // Every node lies in the tree, so the position of its first leaf is below
                    // 2^32 and the cast keeps it.
                    let position = (start + ((index as u64) << (level + 1))) as u32;
                    parent_hash(pool, level, position, &children[0], children.get(1))
                })
                .collect();
            rows.push(row);
        }
        Self { rows }
    }

    /// The node at the top, or `None` if there are no nodes.
    pub fn root(&self) -> Option<NodeHash> {
        self.rows.last().and_then(|row| row.first()).copied()
    }

    /// The nodes at the lowest level.
    pub fn bottom(&self) -> &[NodeHash] {
        &self.rows[0]
    }

    /// The siblings on the way up from the lowest node with this index, lowest first.
    pub fn siblings(&self, index: usize) -> Vec<Option<NodeHash>> {
        self.rows[..self.rows.len() - 1]
            .iter()
            .enumerate()
            .map(|(height, row)| row.get((index >> height) ^ 1).copied())
            .collect()
    }
}
