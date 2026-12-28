//! Verify the proofs from only the transaction and the verifying keys.
use alloc::vec::Vec;

use orchard::circuit::{
    KeyCommitment, KeySwitchAuthKey, KeySwitchOrchardInstance, KeySwitchOrchardKey,
    KeySwitchValidityKey, RecoveryAnchor,
    ironwood_joinsplit::{BonsaiJoinSplitVerifier, JoinSplitInstance},
};
use zcash_protocol::TxId;

use super::{Effects, IronwoodJoinSplits, JoinSplit, JoinSplitShape, OrchardKeySwitch};
use crate::transaction::{sighash_v7::pq_shielded_digest, v7::BundleId};

/// The digest that every proof and signature of the transaction covers.
fn sighash(txid: TxId) -> [u8; 32] {
    pq_shielded_digest(BundleId::IRONWOOD_JOINSPLIT, txid)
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
    // A zip of unequal lists would silently leave a statement or proof unchecked.
    fn has_all_proofs(&self) -> bool {
        !self.joinsplits.is_empty() && self.proofs.len() == self.joinsplits.len()
    }

    /// Check each payment with the key for its JoinSplit size, at the position of its first
    /// input. The signature in the proof authorizes a range of those positions.
    pub(in crate::transaction::v7) fn verify_payment(
        &self,
        txid: TxId,
        two: Option<&BonsaiJoinSplitVerifier<2>>,
        five: Option<&BonsaiJoinSplitVerifier<5>>,
    ) -> bool {
        if !self.has_all_proofs() || self.commitment.is_some() || self.authorization.is_some() {
            return false;
        }
        let sighash = sighash(txid);
        let mut inputs = 0;
        (self.joinsplits.iter())
            .zip(&self.proofs)
            .all(|(joinsplit, proof)| {
                let Ok(first_input) = u16::try_from(inputs) else {
                    return false;
                };
                inputs += joinsplit.nullifiers.len();
                match joinsplit.shape() {
                    Some(JoinSplitShape::Payment2x2) => two.is_some_and(|key| {
                        joinsplit
                            .instance(self.anchor, sighash)
                            .is_some_and(|instance| key.verify(&instance, first_input, proof))
                    }),
                    Some(JoinSplitShape::Payment5x5) => five.is_some_and(|key| {
                        joinsplit
                            .instance(self.anchor, sighash)
                            .is_some_and(|instance| key.verify(&instance, first_input, proof))
                    }),
                    Some(JoinSplitShape::KeySwitch10x2) | None => false,
                }
            })
    }

    /// Whether the proofs of a key switch hold, for one commitment to its keys.
    pub(in crate::transaction::v7) fn verify_key_switch(
        &self,
        txid: TxId,
        orchard: Option<&OrchardKeySwitch>,
        authorization_key: &KeySwitchAuthKey,
        validity_key: &KeySwitchValidityKey,
        orchard_key: &KeySwitchOrchardKey,
    ) -> bool {
        let (Some(commitment), Some(authorization)) = (&self.commitment, &self.authorization)
        else {
            return false;
        };
        if !self.has_all_proofs()
            || orchard.is_some_and(|bundle| bundle.proofs().len() != bundle.spends().len())
        {
            return false;
        }
        let sighash = sighash(txid);
        let joinsplits: Option<Vec<_>> = (self.joinsplits.iter())
            .map(|joinsplit| joinsplit.instance(self.anchor, sighash))
            .collect();
        let Some(joinsplits) = joinsplits else {
            return false;
        };
        let spends: Vec<_> = (orchard.into_iter())
            .flat_map(|bundle| {
                (bundle.spends().iter()).map(|spend| {
                    KeySwitchOrchardInstance::from_parts(
                        RecoveryAnchor::from_bytes(bundle.anchor()),
                        spend.nullifiers,
                        sighash,
                        zcash_protocol::value::ZatBalance::from(spend.value_balance).into(),
                    )
                })
            })
            .collect();
        let spend_proofs = orchard.map_or(&[][..], |bundle| bundle.proofs());
        validity_key.verify(
            authorization_key,
            orchard_key,
            &KeyCommitment::from_bytes(*commitment),
            authorization,
            &joinsplits.iter().zip(&self.proofs).collect::<Vec<_>>(),
            &spends.iter().zip(spend_proofs).collect::<Vec<_>>(),
        )
    }
}
