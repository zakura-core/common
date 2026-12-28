//! Verify the proofs from only the transaction and the verifying keys.
use alloc::vec::Vec;

use orchard::circuit::{
    KeyCommitment, KeySwitchAuthKey, KeySwitchOrchardInstance, KeySwitchOrchardKey,
    KeySwitchValidityKey, RecoveryAnchor,
    ironwood_joinsplit::{BonsaiJoinSplitVerifier, JoinSplitInstance},
};
use zcash_protocol::TxId;

use super::{Effects, IronwoodJoinSplits, JoinSplit, JoinSplitShape, OrchardKeySwitch};
use crate::transaction::{
    sighash_v7::recovery_digest,
    v7::{BundleId, recovery::RecoveryVerifier},
};

/// The digest that every proof and signature of the transaction covers.
fn sighash(txid: TxId) -> [u8; 32] {
    recovery_digest(BundleId::IRONWOOD_JOINSPLIT, txid)
}

impl Effects {
    /// The digest that every proof and signature of the transaction covers.
    pub fn sighash(&self) -> [u8; 32] {
        sighash(self.txid())
    }
}

impl JoinSplit {
    /// The public inputs of its proof, if it has this size.
    fn instance<const N: usize, const M: usize>(
        &self,
        anchor: [u8; 32],
        sighash: [u8; 32],
    ) -> Option<JoinSplitInstance<N, M>> {
        let outputs: &[_; M] = self.outputs[..].try_into().ok()?;
        Some(JoinSplitInstance::from_parts(
            RecoveryAnchor::from_bytes(anchor),
            self.nullifiers[..].try_into().ok()?,
            outputs.each_ref().map(|output| *output.cmx()),
            sighash,
            self.value_balance.into(),
        ))
    }
}

impl IronwoodJoinSplits {
    /// Whether every proof of the transaction holds, with keys for what it does. `orchard` is
    /// its Orchard bundle, which these proofs authorize.
    pub(in crate::transaction::v7) fn verify(
        &self,
        orchard: Option<&OrchardKeySwitch>,
        txid: TxId,
        keys: RecoveryVerifier<'_>,
    ) -> bool {
        // Reading and authorizing a bundle give each statement a proof. Refuse any other
        // bundle here too, since pairing them below would skip a statement without one.
        if self.proofs.len() != self.joinsplits.len()
            || orchard.is_some_and(|bundle| bundle.proofs.len() != bundle.spends.len())
        {
            return false;
        }
        let sighash = sighash(txid);
        match (&self.commitment, &self.authorization, keys) {
            (None, None, RecoveryVerifier::BonsaiPayment { two, five }) => {
                orchard.is_none() && self.verify_payment(sighash, two, five)
            }
            (
                Some(commitment),
                Some(authorization),
                RecoveryVerifier::KeySwitch {
                    authorization: authorization_key,
                    validity,
                    orchard: orchard_key,
                },
            ) => self.verify_key_switch(
                orchard,
                &KeyCommitment::from_bytes(*commitment),
                authorization,
                sighash,
                (authorization_key, validity, orchard_key),
            ),
            _ => false,
        }
    }

    /// Whether the proofs of a payment hold.
    fn verify_payment(
        &self,
        sighash: [u8; 32],
        two: Option<&BonsaiJoinSplitVerifier<2>>,
        five: Option<&BonsaiJoinSplitVerifier<5>>,
    ) -> bool {
        (self.joinsplits.iter())
            .zip(&self.proofs)
            .all(|(joinsplit, proof)| match joinsplit.shape() {
                Some(JoinSplitShape::Payment2x2) => two.is_some_and(|key| {
                    joinsplit
                        .instance(self.anchor, sighash)
                        .is_some_and(|instance| key.verify(&instance, proof))
                }),
                Some(JoinSplitShape::Payment5x5) => five.is_some_and(|key| {
                    joinsplit
                        .instance(self.anchor, sighash)
                        .is_some_and(|instance| key.verify(&instance, proof))
                }),
                Some(JoinSplitShape::KeySwitch10x2) | None => false,
            })
    }

    /// Whether the proofs of a key switch hold, for one commitment to its keys.
    fn verify_key_switch(
        &self,
        orchard: Option<&OrchardKeySwitch>,
        commitment: &KeyCommitment,
        authorization: &[u8],
        sighash: [u8; 32],
        (authorization_key, validity_key, orchard_key): (
            &KeySwitchAuthKey,
            &KeySwitchValidityKey,
            &KeySwitchOrchardKey,
        ),
    ) -> bool {
        let joinsplits: Option<Vec<_>> = (self.joinsplits.iter())
            .map(|joinsplit| joinsplit.instance(self.anchor, sighash))
            .collect();
        let Some(joinsplits) = joinsplits else {
            return false;
        };
        let spends: Vec<_> = (orchard.into_iter())
            .flat_map(|bundle| {
                (bundle.spends.iter()).map(|spend| {
                    KeySwitchOrchardInstance::from_parts(
                        RecoveryAnchor::from_bytes(bundle.anchor),
                        spend.nullifiers,
                        sighash,
                        zcash_protocol::value::ZatBalance::from(spend.value_balance).into(),
                    )
                })
            })
            .collect();
        let spend_proofs = orchard.map_or(&[][..], |bundle| &bundle.proofs);
        validity_key.verify(
            authorization_key,
            orchard_key,
            commitment,
            authorization,
            &joinsplits.iter().zip(&self.proofs).collect::<Vec<_>>(),
            &spends.iter().zip(spend_proofs).collect::<Vec<_>>(),
        )
    }
}
