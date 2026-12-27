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
