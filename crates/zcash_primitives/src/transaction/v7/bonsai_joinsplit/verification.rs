use crate::transaction::{Transaction, sighash_v7::joinsplit_digest, v7::BundleId};
use orchard::circuit::{
    KeySwitchAuthKey, KeySwitchOrchardKey, KeySwitchValidityKey, SaplingRecoveryKey,
    ironwood_joinsplit::BonsaiJoinSplitVerifier,
};

/// Keys for the complete set of proofs carried by a recovery transaction.
#[non_exhaustive]
pub enum RecoveryVerifier<'a> {
    /// One Sapling proof paired with exactly one two-input Bonsai payment.
    SaplingWithdrawal {
        /// Checks ownership and the amount withdrawn from Sapling.
        sapling: &'a SaplingRecoveryKey,
        /// Checks the deposit and any funded Ironwood inputs.
        two: &'a BonsaiJoinSplitVerifier<2>,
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
    /// Verify all proofs against the same transaction. The caller checks activation,
    /// expiry, fee policy, anchor eligibility and spent nullifiers against chain state.
    pub fn verify_recovery(&self, keys: RecoveryVerifier<'_>) -> bool {
        let Some(bundle) = self.bonsai_joinsplits() else {
            return false;
        };
        let id = self.txid();
        let payment = match (self.sapling_withdrawal(), keys) {
            (Some(withdrawal), RecoveryVerifier::SaplingWithdrawal { sapling, two }) => {
                let digest = joinsplit_digest(BundleId::BONSAI_JOINSPLIT, id);
                if !sapling.verify(withdrawal.statement(), digest, withdrawal.proof()) {
                    return false;
                }
                RecoveryVerifier::BonsaiPayment {
                    two: Some(two),
                    five: None,
                }
            }
            (Some(_), _) | (None, RecoveryVerifier::SaplingWithdrawal { .. }) => return false,
            (None, keys) => keys,
        };
        bundle.verify(self.orchard_key_switch(), id, payment)
    }
}
