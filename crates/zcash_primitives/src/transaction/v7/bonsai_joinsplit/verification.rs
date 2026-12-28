use crate::transaction::{
    Transaction,
    sighash_v7::{SpentOutputs, joinsplit_digest},
    v7::{BundleId, PqTxOut},
};
use orchard::circuit::{
    KeySwitchAuthKey, KeySwitchOrchardKey, KeySwitchValidityKey,
    ironwood_joinsplit::BonsaiJoinSplitVerifier,
};
use transparent::bundle::TxOut;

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
        let Some(bundle) = self.bonsai_joinsplits() else {
            return false;
        };
        let inputs = self.transparent_bundle().map_or(0, |b| b.vin.len());
        let pq_inputs = self.pq_parts().map_or(0, |pq| pq.inputs().len());
        let Ok(spent) = SpentOutputs::from_previous(inputs, transparent_coins, pq_inputs, pq_coins)
        else {
            return false;
        };
        let sighash = joinsplit_digest(BundleId::BONSAI_JOINSPLIT, self.txid(), &spent);
        bundle.verify(self.orchard_key_switch(), sighash, keys)
    }
}
