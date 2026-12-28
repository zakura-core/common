use crate::transaction::Transaction;
use orchard::circuit::{
    KeySwitchAuthKey, KeySwitchOrchardKey, KeySwitchValidityKey,
    ironwood_joinsplit::BonsaiJoinSplitVerifier,
};

/// Keys for the complete set of proofs carried by a recovery transaction.
#[non_exhaustive]
pub enum RecoveryVerifier<'a> {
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
    /// Verify all proofs against the same transaction.
    ///
    /// The caller checks the rest against chain state: activation, expiry, fee policy,
    /// that the Ironwood anchor is a root of the Ironwood recovery tree, that a key
    /// switch's Orchard anchor is the final root of the Orchard recovery tree, and that
    /// no nullifier is spent.
    pub fn verify_recovery(&self, keys: RecoveryVerifier<'_>) -> bool {
        let Some(bundle) = self.bonsai_joinsplits() else {
            return false;
        };
        bundle.verify(self.orchard_key_switch(), self.txid(), keys)
    }
}
