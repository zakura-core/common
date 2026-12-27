//! Incremental recovery trees for compact block indexers.

use crate::{Leaf, NodeHash, Pool, SectionLevel, hash::parent_hash};

/// The last leaf and completed subtrees to its left, largest first.
/// The set bits of the last position specify which subtree levels are present.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecoveryFrontier {
    pool: Pool,
    notes: u64,
    last: Option<NodeHash>,
    left: Vec<NodeHash>,
}

impl RecoveryFrontier {
    /// Starts an empty tree.
    pub fn new(pool: Pool) -> Self {
        Self {
            pool,
            notes: 0,
            last: None,
            left: vec![],
        }
    }

    /// The number of leaves appended so far.
    pub fn notes(&self) -> u64 {
        self.notes
    }

    /// Adds one leaf and returns its position. A wrong pool or full tree leaves it unchanged.
    pub fn append(&mut self, leaf: &Leaf) -> Option<u32> {
        if leaf.pool() != self.pool || self.notes >= self.pool.capacity() {
            return None;
        }
        let position = u32::try_from(self.notes).ok()?;
        if let Some(mut node) = self.last {
            // Carry across completed left subtrees until the next free level.
            for level in 0..position.trailing_zeros() as u8 {
                let left = self.left.pop().expect("one subtree per set bit");
                node = parent_hash(self.pool, level, position - 1, &left, Some(&node));
            }
            self.left.push(node);
        }
        self.last = Some(leaf.hash(position));
        self.notes += 1;
        Some(position)
    }

    /// The root of the current tree, if nonempty.
    pub fn root(&self) -> Option<NodeHash> {
        self.subtree(self.pool.depth())
    }

    /// The root of the last section, including a partially filled section.
    pub fn section_root(&self, level: SectionLevel) -> Option<NodeHash> {
        self.subtree(level.get())
    }

    /// Root of the subtree of height `depth` containing the last leaf.
    /// Returns None for an empty tree or a height above the pool's root.
    pub fn subtree(&self, depth: u8) -> Option<NodeHash> {
        if depth > self.pool.depth() {
            return None;
        }
        let mut node = self.last?;
        let pos = u32::try_from(self.notes - 1).ok()?;
        let mut left = self.left.iter().rev();
        for level in 0..depth {
            node = if pos & (1 << level) == 0 {
                parent_hash(self.pool, level, pos, &node, None)
            } else {
                parent_hash(self.pool, level, pos, left.next()?, Some(&node))
            };
        }
        Some(node)
    }

    /// Last leaf followed by completed left subtrees, smallest first.
    pub fn hashes(&self) -> impl Iterator<Item = NodeHash> + '_ {
        self.last.iter().chain(self.left.iter().rev()).copied()
    }

    /// The node RPC encoding, starting with the little-endian count.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = self.notes.to_le_bytes().to_vec();
        for hash in self.hashes() {
            bytes.extend(hash);
        }
        bytes
    }

    /// Checks the shape only. Compare the root with a trusted value before using external data.
    pub fn from_bytes(pool: Pool, bytes: &[u8]) -> Option<Self> {
        let (count, hashes) = bytes.split_at_checked(8)?;
        let notes = u64::from_le_bytes(count.try_into().ok()?);
        let (hashes, remainder) = hashes.as_chunks::<32>();
        if !remainder.is_empty() {
            return None;
        }
        Self::from_hashes(pool, notes, hashes)
    }

    /// Restore the shape from a count and the hashes returned by [Self::hashes].
    /// The caller must authenticate the resulting root.
    pub fn from_hashes(pool: Pool, notes: u64, hashes: &[NodeHash]) -> Option<Self> {
        let len = notes
            .checked_sub(1)
            .map_or(0, |pos| 1 + pos.count_ones() as usize);
        if notes > pool.capacity() || hashes.len() != len {
            return None;
        }
        let mut chunks = hashes.iter().copied();
        let last = chunks.next();
        Some(Self {
            pool,
            notes,
            last,
            left: chunks.rev().collect(),
        })
    }
}
