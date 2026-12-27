//! Inputs shared by the two frozen pools.
#[cfg(feature = "closed-pool-recovery")]
use super::gadget::static_tree::{CIPHERTEXT_BYTES, DEPTH, Pool, StaticLeaf, StaticPath};
use crate::ClosedPoolStatement;

#[cfg(feature = "closed-pool-recovery")]
/// Compact output data and its authentication path at the pool's final block.
#[derive(Clone, Copy, Debug)]
pub struct ClosedPoolPath {
    /// Position in the recovery tree.
    pub position: u32,
    /// Encoded ephemeral public key.
    pub epk: [u8; 32],
    /// Encrypted note plaintext through the note seed.
    pub ciphertext: [u8; CIPHERTEXT_BYTES],
    /// Siblings from the leaf upwards. Absent right subtrees have no hash.
    pub siblings: [Option<[u8; 32]>; DEPTH],
}

#[cfg(feature = "closed-pool-recovery")]
impl ClosedPoolPath {
    pub(super) fn checked(
        self,
        root: [u8; 32],
        cmx: [u8; 32],
        rho: Option<[u8; 32]>,
    ) -> Option<StaticPath> {
        let pool = if rho.is_some() {
            Pool::Orchard
        } else {
            Pool::Sapling
        };
        let path = StaticPath {
            position: self.position,
            siblings: self.siblings,
            leaf: StaticLeaf {
                cmx,
                rho,
                epk: self.epk,
                ciphertext: self.ciphertext,
            },
        };
        (path.root(pool) == Some(root)).then_some(path)
    }
}

impl ClosedPoolStatement {
    pub(super) fn valid(&self) -> bool {
        self.balance > 0 && self.nullifiers[0] != self.nullifiers[1]
    }
    /// The effects of a statement whose funded inputs have the given values. An input
    /// that is not listed is a filler without value. `None` if a funded input has no
    /// value, if the total does not fit a balance, or if the nullifiers are equal.
    #[cfg(feature = "closed-pool-recovery")]
    pub(super) fn new(root: [u8; 32], nullifiers: [[u8; 32]; 2], funded: &[u64]) -> Option<Self> {
        let total = funded
            .iter()
            .try_fold(0u64, |total, value| total.checked_add(*value))?;
        let statement = Self {
            root,
            nullifiers,
            balance: total.try_into().ok()?,
        };
        (funded.iter().all(|value| *value != 0) && statement.valid()).then_some(statement)
    }
}
