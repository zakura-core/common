//! The transaction's replay domain is distinct from its supported rules.
use zcash_protocol::consensus::BranchId;

/// A transaction's exact wire ID and the rules used to interpret its fields.
///
/// Consensus callers use a known [`BranchId`]. Wallets can explicitly opt into
/// an unfamiliar ID when the network still accepts NU8 transactions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TransactionBranch {
    rules: BranchId,
    raw: u32,
}

impl From<BranchId> for TransactionBranch {
    fn from(rules: BranchId) -> Self {
        Self {
            rules,
            raw: rules.into(),
        }
    }
}

impl TransactionBranch {
    /// Use NU8 transaction rules with an unfamiliar branch ID. The caller
    /// chooses a trusted source for the ID and checks that NU8 is active.
    /// Reading a transaction alone never establishes which branch to sign for.
    pub fn compatible_nu8(raw: u32) -> Option<Self> {
        BranchId::try_from(raw).is_err().then_some(Self {
            rules: BranchId::Nu8,
            raw,
        })
    }

    /// The installed rules for versions, bundles and signature algorithms.
    pub fn rules(self) -> BranchId {
        self.rules
    }

    /// The exact ID used by serialization, transaction IDs and signatures.
    pub fn raw(self) -> u32 {
        self.raw
    }

    /// An explicit wallet read requires an exact match. Ordinary parsing
    /// accepts only known, self-describing transaction headers.
    pub(super) fn decode(raw: u32, expected: Option<Self>) -> Result<Self, &'static str> {
        match expected {
            Some(branch) if branch.raw == raw => Ok(branch),
            Some(_) => Err("transaction branch differs from the selected branch"),
            None => BranchId::try_from(raw).map(Self::from),
        }
    }
}
