use super::Recovery;
use crate::transaction::{
    Transaction,
    sighash_v7::{SpentOutputs, recovery_digest},
    v7::{BundleId, PqTxOut, sapling_recovery::sighash},
};
use orchard::circuit::{
    KeySwitchAuthKey, KeySwitchOrchardKey, KeySwitchValidityKey, SaplingRecoveryKey,
    ironwood_joinsplit::BonsaiJoinSplitVerifier,
};
use transparent::bundle::TxOut;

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
    ///
    /// Returns false for a payment with transparent inputs. Use
    /// [`Self::verify_recovery_with_coins`] for it.
    pub fn verify_recovery(&self, keys: RecoveryVerifier<'_>) -> bool {
        self.verify_recovery_with_coins(keys, &[], &[])
    }

    /// Verify the proofs as [`Self::verify_recovery`] does, for a transaction that can have
    /// transparent inputs. The caller looks up the coins that they spend, and supplies those
    /// of the legacy inputs and those of the post-quantum inputs in input order. Returns
    /// false if either list does not have one coin for each input.
    ///
    /// This does not verify the inputs' scripts, or that the transparent value pool delta is
    /// the value of these coins less that of the outputs. The caller checks both, as in any
    /// other v7 transaction.
    pub fn verify_recovery_with_coins(
        &self,
        keys: RecoveryVerifier<'_>,
        transparent_coins: &[TxOut],
        pq_coins: &[PqTxOut],
    ) -> bool {
        let inputs = self.transparent_bundle().map_or(0, |b| b.vin.len());
        let pq_inputs = self.pq_parts().map_or(0, |pq| pq.inputs().len());
        let Ok(spent) = SpentOutputs::from_previous(inputs, transparent_coins, pq_inputs, pq_coins)
        else {
            return false;
        };
        let joinsplit_sighash = recovery_digest(BundleId::IRONWOOD_JOINSPLIT, self.txid(), &spent);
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
            ) => ironwood.verify(orchard, joinsplit_sighash, keys),
            (
                Some(Recovery::BonsaiPayment { ironwood }),
                keys @ RecoveryVerifier::BonsaiPayment { .. },
            ) => ironwood.verify(None, joinsplit_sighash, keys),
            _ => false,
        }
    }
}
