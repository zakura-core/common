//! What the recovery statements and the key switch authorization share.

pub(super) mod keys;
pub(super) mod prf_expand;
#[cfg(feature = "pq-shielded-proofs")]
pub(super) mod static_tree;
#[cfg(feature = "pq-shielded-proofs")]
pub(super) mod wires;

/// The number of inputs of a statement that recovers another pool's notes. An
/// IronwoodJoinSplit has a size of its own.
pub(super) const NOTES: usize = 2;
