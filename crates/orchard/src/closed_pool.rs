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

/// The most that consensus lets a Sapling withdrawal take out of the pool with a spending key
/// that its proof does not derive, such as one exported without the wallet's seed. At zero,
/// every withdrawal has to derive its key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PreQuantumSpendLimit(u64);

impl PreQuantumSpendLimit {
    /// A limit of `zatoshis`, or `None` from 2^63 on, which the statement does not allow.
    pub const fn from_zatoshis(zatoshis: u64) -> Option<Self> {
        if zatoshis <= i64::MAX as u64 {
            Some(Self(zatoshis))
        } else {
            None
        }
    }

    /// The limit in zatoshis.
    pub const fn zatoshis(self) -> u64 {
        self.0
    }
}
