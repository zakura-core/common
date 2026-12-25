//! What the recovery statements and the key switch authorization share.

pub(super) mod keys;
#[cfg(feature = "recovery-circuit")]
pub(super) mod output_rho;
pub(super) mod prf_expand;
#[cfg(feature = "recovery-circuit")]
pub(super) mod static_tree;
#[cfg(feature = "recovery-circuit")]
pub(super) mod wires;

/// The number of inputs, and of outputs, of a statement that recovers another pool's
/// notes. An IronwoodJoinSplit has a size of its own.
pub(super) const NOTES: usize = 2;
