//! The rehashed note commitment tree of a closed pool.
//!
//! A leaf holds a note commitment, its ephemeral key and the part of its ciphertext that
//! holds the note, with no digest of the rest of the ciphertext.
//!
//! Every hash has an address of its own: its pool, its layer, and the position of the
//! leftmost leaf below it. So a second preimage is no easier to find for there being many
//! hashes in the trees. A tree fills from the left, and a node with no right child hashes
//! its left child alone. There is no hash of an empty subtree.
//!
//! That is the tree of the specification, except for its hash. The specification has the
//! address in the key of BLAKE3. This has BLAKE2s-256, as the Ironwood tree of
//! the JoinSplit does. The pool tag personalizes the hash. Its salt holds the layer and
//! the leftmost leaf position as little-endian words.

use alloc::vec::Vec;

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::{
    TreeDomain, hash_256s_leaf_at, hash_256s_node_at,
};
use hinoki::{BinaryCircuitBuilder, BinaryWire};

use super::{
    super::ironwood_join_split::{
        FIELD_BYTES,
        tree::{
            DIGEST_BYTES, Digest, LEAF_LAYER, Personalization, ROOT_LIMB_BYTES, ROOT_LIMBS,
            tree_hash,
        },
    },
    wires::{BYTE_BITS, Word, inputs},
};

/// The height of the tree. The specification has not fixed it. It must cover every position
/// that the pool used before it closed, and this is the height that its cost model takes.
pub(crate) const DEPTH: usize = 27;

/// A closed pool whose notes can be recovered.
#[derive(Clone, Copy)]
#[repr(u8)]
pub(crate) enum Pool {
    Orchard = b'O',
    Sapling = b'S',
}

impl Pool {
    fn personalization(self) -> Personalization {
        match self {
            Self::Orchard => *b"ZcashORC",
            Self::Sapling => *b"ZcashSAP",
        }
    }

    /// The identifier of the pool in the specification.
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Orchard => "Orchard",
            Self::Sapling => "Sapling",
        }
    }
}

const _: () = assert!(DEPTH <= u32::BITS as usize);

/// The part of a note ciphertext that holds the note itself, without its memo.
pub(crate) const CIPHERTEXT_BYTES: usize = 52;
pub(crate) const LEAF_BYTES: usize = 2 * FIELD_BYTES + CIPHERTEXT_BYTES;

/// Hash the node at `level` above the leaf at `position`, from its left child and its right
/// child, if it has one.
fn node(pool: Pool, level: usize, position: u32, left: &Digest, right: Option<&Digest>) -> Digest {
    let leftmost = position & (u32::MAX << level << 1);
    let children = [&left[..], right.map_or(&[], |right| &right[..])].concat();
    tree_hash(pool.personalization(), level as u8, leftmost, &children)
}

/// What the tree keeps of a note: its commitment, and what its owner needs to decrypt it.
#[derive(Clone, Copy)]
pub(crate) struct StaticLeaf {
    /// The encoding of the extracted commitment.
    pub(crate) cmx: [u8; FIELD_BYTES],
    /// The encoding of the ephemeral key.
    pub(crate) epk: [u8; FIELD_BYTES],
    pub(crate) ciphertext: [u8; CIPHERTEXT_BYTES],
}

impl StaticLeaf {
    fn encoded(&self) -> [u8; LEAF_BYTES] {
        let mut encoded = [0; LEAF_BYTES];
        encoded[..FIELD_BYTES].copy_from_slice(&self.cmx);
        encoded[FIELD_BYTES..2 * FIELD_BYTES].copy_from_slice(&self.epk);
        encoded[2 * FIELD_BYTES..].copy_from_slice(&self.ciphertext);
        encoded
    }

    /// The hash of the leaf at `position` in the tree of `pool`.
    fn digest(&self, pool: Pool, position: u32) -> Digest {
        tree_hash(
            pool.personalization(),
            LEAF_LAYER,
            position,
            &self.encoded(),
        )
    }
}

/// A path from a leaf of the tree to its root.
#[derive(Clone)]
pub(crate) struct StaticPath {
    pub(crate) leaf: StaticLeaf,
    pub(crate) position: u32,
    /// The sibling of the node at each level, from the leaf up. A right child always has one.
    pub(crate) siblings: [Option<Digest>; DEPTH],
}

impl StaticPath {
    /// The root that the path computes in the tree of `pool`. There is none if a right child
    /// has no sibling, or if the position is past the leaves that the tree can hold. The
    /// circuit reads [`DEPTH`] bits of a position.
    pub(crate) fn root(&self, pool: Pool) -> Option<Digest> {
        if u64::from(self.position) >> DEPTH != 0 {
            return None;
        }
        let mut digest = self.leaf.digest(pool, self.position);
        for (level, sibling) in self.siblings.iter().enumerate() {
            let (left, right) = if self.position >> level & 1 == 0 {
                (&digest, sibling.as_ref())
            } else {
                (sibling.as_ref()?, Some(&digest))
            };
            digest = node(pool, level, self.position, left, right);
        }
        Some(digest)
    }
}

/// Every node of a pool's tree, by level.
pub(crate) struct StaticTree {
    leaves: Vec<StaticLeaf>,
    levels: Vec<Vec<Digest>>,
}

impl StaticTree {
    /// Build the tree of `pool` from its leaves in commitment order. There is no tree
    /// without a leaf, or with more leaves than its height allows.
    pub(crate) fn build(pool: Pool, leaves: Vec<StaticLeaf>) -> Option<Self> {
        if leaves.is_empty() || leaves.len() as u64 > 1 << DEPTH {
            return None;
        }
        let mut levels = Vec::with_capacity(DEPTH + 1);
        levels.push(
            leaves
                .iter()
                .zip(0..)
                .map(|(leaf, position)| leaf.digest(pool, position))
                .collect::<Vec<_>>(),
        );
        for level in 0..DEPTH {
            let parents = levels[level]
                .chunks(2)
                .zip((0..).step_by(2 << level))
                .map(|(pair, position)| node(pool, level, position, &pair[0], pair.get(1)))
                .collect();
            levels.push(parents);
        }
        Some(Self { leaves, levels })
    }

    pub(crate) fn root(&self) -> Digest {
        self.levels[DEPTH][0]
    }

    /// The path from the leaf at `position`.
    pub(crate) fn path(&self, position: u32) -> Option<StaticPath> {
        let index = position as usize;
        Some(StaticPath {
            leaf: *self.leaves.get(index)?,
            position,
            siblings: core::array::from_fn(|level| {
                self.levels[level].get((index >> level) ^ 1).copied()
            }),
        })
    }
}

/// The root of the tree of `pool` over binary wires, along a path from the leaf that holds
/// `leaf`, after the bits of the position of that leaf. They say on which side of its
/// sibling each node of the path is, and give the address of every hash. The position and
/// the path are the next inputs of the circuit. The root fills the limbs of an anchor, so
/// zeros follow its digest, as in the Ironwood tree.
pub(crate) fn root(
    circuit: &mut BinaryCircuitBuilder,
    pool: Pool,
    leaf: &[BinaryWire],
) -> Result<(Vec<BinaryWire>, Vec<BinaryWire>), &'static str> {
    let position = inputs(circuit, DEPTH)?;
    let mut leftmost = Word::default();
    leftmost[..DEPTH].clone_from_slice(&position);
    let domain = |layer| TreeDomain {
        personalization: pool.personalization(),
        layer,
    };
    let mut node = hash_256s_leaf_at(circuit, domain(LEAF_LAYER), &leftmost, leaf)?.concat();
    for (level, is_right) in position.iter().enumerate() {
        // Clearing the bit leaves the position of the leftmost leaf below the parent.
        leftmost[level] = BinaryWire::default();
        let has_sibling = circuit.input()?;
        // Either bit makes two children. If a right child could deny its sibling, the parent
        // would hash the sibling alone, and any leaf would have a path to the root.
        let either = [is_right.clone(), has_sibling.clone()];
        let has_right = circuit.assign(is_right.clone().xor(&has_sibling)?, Some(either))?;
        let mut sibling = inputs(circuit, DIGEST_BYTES * BYTE_BITS)?;
        for (node, sibling) in node.iter_mut().zip(&mut sibling) {
            let difference = circuit.derive(node.clone().xor(sibling)?)?;
            let swap = circuit.and(&difference, is_right)?;
            *node = circuit.derive(node.clone().xor(&swap)?)?;
            *sibling = circuit.derive(sibling.clone().xor(&swap)?)?;
        }
        let children = [&node[..], &sibling];
        node = hash_256s_node_at(
            circuit,
            domain(level as u8),
            &leftmost,
            children,
            &has_right,
        )?
        .concat();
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
        // Independent hashlib vectors for the same five leaves, including unary nodes.
        let vectors = [
            (
                Pool::Orchard,
                [
                    41, 146, 217, 152, 107, 222, 147, 155, 91, 37, 94, 224, 4, 77, 198, 128, 89,
                    14, 253, 168, 178, 138, 234, 163, 186, 124, 185, 47, 41, 192, 205, 253,
                ],
            ),
            (
                Pool::Sapling,
                [
                    62, 218, 29, 148, 159, 57, 3, 144, 124, 223, 152, 152, 130, 168, 104, 3, 124,
                    28, 183, 111, 69, 130, 43, 41, 160, 251, 35, 113, 42, 146, 230, 166,
                ],
            ),
        ];
        for (pool, expected) in vectors {
            let last = blake2s_simd::Params::new()
                .personal(&pool.personalization())
                .salt(&[LEAF_LAYER, 0, 0, 0, LEAVES - 1, 0, 0, 0])
                .hash(&leaves.last().unwrap().encoded());
            let tree = StaticTree::build(pool, leaves.clone()).unwrap();
            assert_eq!(tree.levels[0].last().unwrap().as_slice(), last.as_bytes());
            assert_eq!(tree.root(), expected);
            for position in 0..u32::from(LEAVES) {
                let mut path = tree.path(position).unwrap();
                assert_eq!(path.root(pool), Some(tree.root()));
                // Only a left child can lack a sibling.
                path.siblings[0] = None;
                assert_eq!(path.root(pool).is_none(), position & 1 == 1);
            }
            assert!(tree.path(LEAVES.into()).is_none());
            let mut path = tree.path(0).unwrap();
            path.position = 1 << DEPTH;
            assert!(path.root(pool).is_none());
            assert!(StaticTree::build(pool, Vec::new()).is_none());
        }
    }
}
