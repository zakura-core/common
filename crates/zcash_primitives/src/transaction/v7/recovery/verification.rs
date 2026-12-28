use super::Recovery;
use crate::transaction::{Transaction, v7::sapling_recovery::sighash};
use orchard::circuit::{
    KeySwitchAuthKey, KeySwitchOrchardKey, KeySwitchValidityKey, SaplingRecoveryKey,
    ironwood_joinsplit::BonsaiJoinSplitVerifier,
};

/// Keys for the complete set of proofs carried by a recovery transaction.
#[non_exhaustive]
pub enum RecoveryVerifier<'a> {
    /// One Sapling proof paying a PQ transparent output.
    SaplingWithdrawal {
        /// Checks ownership and the amount withdrawn from Sapling.
        sapling: &'a SaplingRecoveryKey,
        /// The final root of the network's Sapling recovery tree. The Sapling proof holds
        /// for whatever tree its maker built, so a withdrawal that names another root fails.
        frozen_root: [u8; 32],
    },
    /// A payment that a Bonsai key signed. It needs the key of each size that its JoinSplits
    /// have, and fails without it.
    BonsaiPayment {
        /// For JoinSplits with two inputs.
        two: Option<&'a BonsaiJoinSplitVerifier<2>>,
        /// For JoinSplits with five inputs.
        five: Option<&'a BonsaiJoinSplitVerifier<5>>,
    },
    /// A key switch, whose proofs hold only together.
    KeySwitch {
        /// For the proof that whoever holds the spending key approved the transaction.
        authorization: &'a KeySwitchAuthKey,
        /// For the proof of each JoinSplit.
        validity: &'a KeySwitchValidityKey,
        /// For the proof of each Orchard spend.
        orchard: &'a KeySwitchOrchardKey,
    },
}

impl Transaction {
    /// Verify all proofs against the same transaction. A Sapling withdrawal must also
    /// name the frozen root that `keys` carries.
    ///
    /// The caller checks the rest against chain state: activation, expiry, fee policy,
    /// that any Ironwood anchor is a root of the Ironwood recovery tree, that a key
    /// switch's Orchard anchor is the final root of the Orchard recovery tree, and that
    /// no nullifier is spent. Both Sapling nullifiers of a withdrawal, a filler's
    /// included, belong in the Sapling nullifier set. Read them from
    /// `sapling_withdrawal`, since `sapling_bundle` returns nothing for a withdrawal.
    pub fn verify_recovery(&self, keys: RecoveryVerifier<'_>) -> bool {
        match (self.recovery(), keys) {
            (
                Some(Recovery::SaplingWithdrawal { withdrawal, .. }),
                RecoveryVerifier::SaplingWithdrawal {
                    sapling,
                    frozen_root,
                },
            ) => {
                let statement = withdrawal.statement();
                statement.root == frozen_root
                    && sapling.verify(statement, sighash(self.txid()), withdrawal.proof())
            }
            (
                Some(Recovery::KeySwitch { ironwood, orchard }),
                keys @ RecoveryVerifier::KeySwitch { .. },
            ) => ironwood.verify(orchard, self.txid(), keys),
            (
                Some(Recovery::BonsaiPayment { ironwood }),
                keys @ RecoveryVerifier::BonsaiPayment { .. },
            ) => ironwood.verify(None, self.txid(), keys),
            _ => false,
        }
    }
}
