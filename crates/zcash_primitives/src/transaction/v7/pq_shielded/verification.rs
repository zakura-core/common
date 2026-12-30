use super::Operation;
use crate::transaction::{
    Transaction,
    sighash_v7::{SpentOutputs, pq_shielded_digest},
    v7::{BundleId, PqTxOut},
};
use orchard::{
    PreQuantumSpendLimit,
    circuit::{
        KeySwitchAuthKey, KeySwitchOrchardKey, KeySwitchValidityKey, SaplingRecoveryKey,
        ironwood_joinsplit::BonsaiJoinSplitVerifier,
    },
};
use transparent::bundle::TxOut;

/// Keys for the complete set of proofs carried by a PQ shielded transaction.
#[non_exhaustive]
pub enum Verifier<'a> {
    /// One Sapling proof paying a PQ transparent output.
    SaplingWithdrawal {
        /// Checks ownership and the amount withdrawn from Sapling.
        sapling: &'a SaplingRecoveryKey,
        /// The final root of the network's Sapling recovery tree. The Sapling proof holds
        /// for whatever tree its maker built, so a withdrawal that names another root fails.
        frozen_root: [u8; 32],
        /// The limit that consensus sets for the withdrawal. The transaction does not carry
        /// it, and its proof holds for the one that its maker used, so a withdrawal made
        /// under another limit fails.
        pre_quantum_spend_limit: PreQuantumSpendLimit,
    },
    /// An Ironwood payment, authorized by a spending key or a Bonsai signature. Verification
    /// requires a key for each JoinSplit size in the payment.
    IronwoodPayment {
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
    /// Node compatibility entry point for [Self::verify_pq_shielded].
    pub fn verify_recovery(&self, keys: Verifier<'_>) -> bool {
        self.verify_pq_shielded(keys)
    }

    /// Verify all proofs against the same transaction. A Sapling withdrawal must also
    /// name the frozen root that `keys` carries, and hold under its spend limit.
    ///
    /// The caller checks the rest against chain state: activation, expiry, fee policy,
    /// that any Ironwood anchor is a root of the Ironwood recovery tree, that a key
    /// switch's Orchard anchor is the final root of the Orchard recovery tree, and that
    /// no nullifier is spent. Both Sapling nullifiers of a withdrawal, a filler's
    /// included, belong in the Sapling nullifier set. Read them from
    /// `sapling_withdrawal`, since `sapling_bundle` returns nothing for a withdrawal.
    ///
    /// Returns false for a payment with transparent inputs. Use
    /// [`Self::verify_pq_shielded_with_coins`] for it.
    pub fn verify_pq_shielded(&self, keys: Verifier<'_>) -> bool {
        self.verify_pq_shielded_with_coins(keys, &[], &[])
    }

    /// Verify the proofs as [`Self::verify_pq_shielded`] does, for a transaction that can have
    /// transparent inputs. The caller looks up the coins that they spend, and supplies those
    /// of the legacy inputs and those of the post-quantum inputs in input order. Returns
    /// false if either list does not have one coin for each input, or if the transparent
    /// value pool delta is not the value of these coins less that of the outputs. The
    /// proofs sign the delta and the coins as separate values, so without this a signer
    /// could state a delta that its coins do not fund, and its notes would hold the rest.
    ///
    /// This does not verify the inputs' scripts. The caller checks them, as in any other
    /// v7 transaction.
    pub fn verify_pq_shielded_with_coins(
        &self,
        keys: Verifier<'_>,
        transparent_coins: &[TxOut],
        pq_coins: &[PqTxOut],
    ) -> bool {
        let Ok(spent) = SpentOutputs::from_previous(self, transparent_coins, pq_coins) else {
            return false;
        };
        if self
            .check_transparent_delta(transparent_coins, pq_coins)
            .is_err()
        {
            return false;
        }
        let joinsplit_sighash =
            pq_shielded_digest(BundleId::IRONWOOD_JOINSPLIT, self.txid(), &spent);
        self.verify_pq_shielded_digest(keys, joinsplit_sighash)
    }

    pub(super) fn verify_pq_shielded_digest(
        &self,
        keys: Verifier<'_>,
        joinsplit_sighash: [u8; 32],
    ) -> bool {
        match (self.pq_shielded(), keys) {
            (
                Some(Operation::SaplingWithdrawal { withdrawal, .. }),
                Verifier::SaplingWithdrawal {
                    sapling,
                    frozen_root,
                    pre_quantum_spend_limit,
                },
            ) => withdrawal.verify(self.txid(), sapling, frozen_root, pre_quantum_spend_limit),
            (
                Some(Operation::KeySwitch { ironwood, orchard }),
                Verifier::KeySwitch {
                    authorization,
                    validity,
                    orchard: orchard_key,
                },
            ) => ironwood.verify_key_switch(
                joinsplit_sighash,
                orchard,
                authorization,
                validity,
                orchard_key,
            ),
            (
                Some(Operation::Payment { ironwood, .. }),
                Verifier::IronwoodPayment { two, five },
            ) => {
                self.orchard_key_switch().is_none()
                    && ironwood.verify_payment(joinsplit_sighash, two, five)
            }
            _ => false,
        }
    }
}
