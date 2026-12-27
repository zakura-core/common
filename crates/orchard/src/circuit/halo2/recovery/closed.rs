//! Inputs shared by the two frozen pools.
use super::gadget::static_tree::{CIPHERTEXT_BYTES, DEPTH, Pool, StaticLeaf, StaticPath};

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

/// Effects that the caller binds to a transaction before requesting a proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosedPoolStatement {
    /// Frozen pool root.
    pub root: [u8; 32],
    /// Nullifiers in transaction order.
    pub nullifiers: [[u8; 32]; 2],
    /// Amount leaving the pool, in zatoshis.
    pub balance: i64,
}
impl ClosedPoolStatement {
    pub(super) fn valid(&self) -> bool {
        self.balance > 0 && self.nullifiers[0] != self.nullifiers[1]
    }
    pub(super) fn new(root: [u8; 32], nullifiers: [[u8; 32]; 2], values: [u64; 2]) -> Option<Self> {
        let [a, b] = values;
        let statement = Self {
            root,
            nullifiers,
            balance: a.checked_add(b)?.try_into().ok()?,
        };
        (a != 0 && b != 0 && statement.valid()).then_some(statement)
    }
}
