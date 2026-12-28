//! Recovery tree primitives for Sapling, Orchard and Ironwood.
//!
//! An indexer appends leaves in chain order to a [RecoveryFrontier]. A reader checks
//! a [SectionRootsFile] against an independently trusted [TreeState] before using its roots.
//! Neither checking a frontier nor checking a file authenticates the block or the network.
#![forbid(unsafe_code)]

pub mod encoding;
mod file;
mod frontier;
mod hash;
mod sections;

pub use encoding::EncodingError;
pub use file::{
    CheckError, FileError, PoolSectionRoots, SectionRootsFile, TreeState, encode_section_roots,
};
pub use frontier::RecoveryFrontier;
pub use hash::{BlockHash, Leaf, LeafLengthError, NodeHash, Pool, PoolMismatch, Rows, parent_hash};
pub use sections::{
    SectionLevel, SectionLevelError, SectionListError, SectionRoot, validate_sections,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frontier_rejects_trailing_bytes_after_complete_hashes() {
        let mut tree = RecoveryFrontier::new(Pool::Ironwood);
        tree.append(&Leaf::ironwood(&[1; 32], &[2; 32])).unwrap();
        let mut bytes = tree.to_bytes();
        bytes.push(0);
        assert!(RecoveryFrontier::from_bytes(Pool::Ironwood, &bytes).is_none());
    }

    #[test]
    fn resumed_tree_and_partial_section_match_independent_roots() {
        // Five-note cases from wallet-libraries' independent Python vectors.
        let level = SectionLevel::new(2).unwrap();
        for (pool, expected) in [
            (
                Pool::Sapling,
                [
                    0xb9, 0x6c, 0xb6, 0x38, 0x92, 0x13, 0x99, 0x1b, 0x79, 0x6e, 0xc9, 0xda, 0x97,
                    0xf8, 0x7f, 0x96, 0x1c, 0x7b, 0xc8, 0x49, 0xe8, 0x68, 0xc0, 0xdc, 0x96, 0x57,
                    0x60, 0x5a, 0xa7, 0x1f, 0xaf, 0x6d,
                ],
            ),
            (
                Pool::Orchard,
                [
                    0x2d, 0xa5, 0xee, 0x69, 0x0f, 0x53, 0xca, 0x5d, 0xc1, 0x99, 0x5c, 0x7d, 0x28,
                    0xab, 0xd0, 0xa4, 0x9c, 0x79, 0x2a, 0xcd, 0xd5, 0xc5, 0x32, 0xec, 0x82, 0x1d,
                    0x50, 0x08, 0x81, 0xd3, 0xbd, 0xa5,
                ],
            ),
            (
                Pool::Ironwood,
                [
                    0x3c, 0x3c, 0xc9, 0xc9, 0x08, 0xe1, 0xd9, 0x60, 0x9c, 0x63, 0x42, 0xef, 0x2b,
                    0x62, 0xc8, 0x03, 0xc8, 0xb7, 0x88, 0xdd, 0x38, 0xdb, 0xa5, 0x06, 0x63, 0x41,
                    0x47, 0x29, 0x1b, 0x74, 0x3e, 0x98,
                ],
            ),
        ] {
            let mut tree = RecoveryFrontier::new(pool);
            let mut sections = Vec::new();
            for position in 0u32..5 {
                let bytes = position.to_le_bytes().repeat(pool.leaf_len() / 4);
                let leaf = Leaf::from_bytes(pool, &bytes).unwrap();
                assert_eq!(tree.append(&leaf), Some(position));
                tree = RecoveryFrontier::from_bytes(pool, &tree.to_bytes()).unwrap();
                assert_eq!(tree.subtree(0), Some(leaf.hash(position)));
                assert_eq!(tree.subtree(pool.depth() + 1), None);
                let hashes = tree.hashes().collect::<Vec<_>>();
                assert_eq!(
                    RecoveryFrontier::from_hashes(pool, tree.notes(), &hashes).as_ref(),
                    Some(&tree)
                );
                if position >= 3 {
                    sections.push(SectionRoot {
                        root: tree.section_root(level).unwrap(),
                        end_height: position + 1,
                    });
                }
            }
            assert_eq!(tree.root(), Some(expected));
            let state = TreeState {
                height: 5,
                block_hash: [3; 32],
                notes: 5,
                root: expected,
            };
            let entry = PoolSectionRoots {
                pool,
                tree: state,
                sections,
            };
            let mut bytes =
                encode_section_roots("Regtest", level, std::slice::from_ref(&entry)).unwrap();
            let file = SectionRootsFile::parse(&bytes, "Regtest", level).unwrap();
            assert_eq!(file.check(pool, &state).unwrap(), entry.sections);
            let last_root = bytes.len() - 36;
            bytes[last_root] ^= 1;
            let changed = SectionRootsFile::parse(&bytes, "Regtest", level).unwrap();
            assert_eq!(
                changed.check(pool, &state),
                Err(CheckError::SectionsDoNotMatchRoot)
            );
        }
    }

    /// Tree sizes up to one leaf past a full subtree of 64 leaves, so that the right edge of
    /// the tree is partly filled at each of its lowest six levels.
    const SIZES: core::ops::RangeInclusive<u32> = 1..=65;

    /// A leaf whose contents differ with `index`.
    fn leaf(pool: Pool, index: u32) -> Leaf {
        Leaf::from_bytes(pool, &index.to_le_bytes().repeat(pool.leaf_len() / 4)).unwrap()
    }

    /// The root a path leads to when its leaf is claimed to lie at `position`, or `None` when
    /// the path cannot start there: a right child always has a left sibling.
    fn path_root(leaf: &Leaf, position: u32, siblings: &[Option<NodeHash>]) -> Option<NodeHash> {
        let pool = leaf.pool();
        let mut node = leaf.hash(position);
        for (level, sibling) in (0u8..).zip(siblings) {
            node = if (position >> level) & 1 == 0 {
                parent_hash(pool, level, position, &node, sibling.as_ref())
            } else {
                parent_hash(pool, level, position, sibling.as_ref()?, Some(&node))
            };
        }
        Some(node)
    }

    /// The indexer keeps one hash per level, a wallet builds whole sections, and a reader joins
    /// section roots. All three have to reach the root the withdrawal proofs are checked
    /// against, at every tree size and section size.
    #[test]
    fn frontier_full_tree_and_section_roots_agree_at_every_size() {
        for pool in [Pool::Sapling, Pool::Orchard, Pool::Ironwood] {
            let mut frontier = RecoveryFrontier::new(pool);
            let mut hashes = Vec::new();
            for notes in SIZES {
                let position = notes - 1;
                assert_eq!(frontier.append(&leaf(pool, position)), Some(position));
                hashes.push(leaf(pool, position).hash(position));
                let root = Rows::build(pool, hashes.clone(), 0, 0, pool.depth()).root();
                assert_eq!(frontier.root(), root, "{pool:?} with {notes} notes");
                for level in 1..=5 {
                    let section = SectionLevel::new(level).unwrap();
                    let roots = (0..)
                        .zip(hashes.chunks(1 << level))
                        .map(|(index, leaves)| {
                            Rows::build(pool, leaves.to_vec(), section.start(index), 0, level)
                                .root()
                                .unwrap()
                        })
                        .collect::<Vec<_>>();
                    assert_eq!(frontier.section_root(section), roots.last().copied());
                    assert_eq!(
                        Rows::build(pool, roots, 0, level, pool.depth()).root(),
                        root,
                        "{pool:?} with {notes} notes in sections of level {level}"
                    );
                }
            }
        }
    }

    /// A Sapling note's nullifier depends on its position, so a leaf that also verified at a
    /// second position could be withdrawn a second time.
    #[test]
    fn a_path_proves_its_leaf_only_at_its_own_position() {
        for pool in [Pool::Sapling, Pool::Orchard, Pool::Ironwood] {
            for notes in SIZES {
                let hashes = (0..notes).map(|at| leaf(pool, at).hash(at)).collect();
                let tree = Rows::build(pool, hashes, 0, 0, pool.depth());
                for (index, position) in (0..notes).enumerate() {
                    let siblings = tree.siblings(index);
                    // Its own position, its neighbour's, and one past the end of the tree.
                    for claimed in [position, position ^ 1, position + notes] {
                        assert_eq!(
                            path_root(&leaf(pool, position), claimed, &siblings) == tree.root(),
                            claimed == position,
                            "{pool:?} leaf {position} of {notes} claimed at {claimed}"
                        );
                    }
                }
            }
        }
    }
}
