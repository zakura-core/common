//! Verify the proofs from only the decoded transaction and the verifying keys.
use alloc::vec::Vec;

use orchard::{
    Proof,
    circuit::{
        KeyCommitment, KeySwitchAuthKey, KeySwitchAuthProof, KeySwitchOrchardInstance,
        KeySwitchOrchardKey, KeySwitchValidityKey, RecoveryAnchor,
        ironwood_joinsplit::{BonsaiJoinSplitVerifier, JoinSplitInstance},
    },
};

use super::{BONSAI_JOINSPLIT, Effects, JoinSplit, Kind, Transaction};
use crate::transaction::sighash_v7::joinsplit_digest;

impl Effects {
    /// The digest that every proof and signature of the transaction covers.
    pub fn sighash(&self) -> [u8; 32] {
        joinsplit_digest(BONSAI_JOINSPLIT, self.txid())
    }
}

impl JoinSplit {
    /// The public inputs of its proof, if it has this size.
    fn instance<const N: usize, const M: usize>(
        &self,
        anchor: [u8; 32],
        sighash: [u8; 32],
    ) -> Option<JoinSplitInstance<N, M>> {
        let commitments: Vec<_> = self.outputs.iter().map(|output| *output.cmx()).collect();
        Some(JoinSplitInstance::from_parts(
            RecoveryAnchor::from_bytes(anchor),
            self.nullifiers[..].try_into().ok()?,
            commitments.try_into().ok()?,
            sighash,
            self.value_balance.into(),
        ))
    }
}

impl Transaction {
    /// Whether this is a payment whose proofs all hold. It asks only for the verifying keys
    /// of the sizes that it has.
    ///
    /// The caller must check that the anchor is a root of the Ironwood recovery tree, and
    /// that no nullifier is spent. A proof with only unused inputs does not show that its
    /// anchor belongs to the chain.
    pub fn verify_payment<'a>(
        &self,
        two: impl Fn() -> &'a BonsaiJoinSplitVerifier<2>,
        five: impl Fn() -> &'a BonsaiJoinSplitVerifier<5>,
    ) -> bool {
        let sighash = self.effects.sighash();
        let anchor = self.authorization.anchor;
        matches!(self.effects.kind, Kind::Payment)
            && (self.effects.joinsplits.iter())
                .zip(&self.authorization.proofs)
                .all(|(joinsplit, proof)| {
                    let proof = Proof::new(proof.clone());
                    if let Some(instance) = joinsplit.instance(anchor, sighash) {
                        two().verify(&instance, &proof)
                    } else if let Some(instance) = joinsplit.instance(anchor, sighash) {
                        five().verify(&instance, &proof)
                    } else {
                        false
                    }
                })
    }

    /// Whether this is a key switch whose proofs all hold, for one commitment to its keys.
    ///
    /// The caller must check what [`Self::verify_payment`] asks for, that the Orchard anchor
    /// is the final root of that pool's recovery tree, and that no Orchard nullifier is spent.
    pub fn verify_key_switch(
        &self,
        authorization_key: &KeySwitchAuthKey,
        validity_key: &KeySwitchValidityKey,
        orchard_key: &KeySwitchOrchardKey,
    ) -> bool {
        let Kind::KeySwitch { commitment, .. } = &self.effects.kind else {
            return false;
        };
        let Some(key_switch) = &self.authorization.key_switch else {
            return false;
        };
        let sighash = self.effects.sighash();
        let joinsplits: Option<Vec<_>> = (self.effects.joinsplits.iter())
            .map(|joinsplit| joinsplit.instance(self.authorization.anchor, sighash))
            .collect();
        let Some(joinsplits) = joinsplits else {
            return false;
        };
        let proofs =
            |proofs: &[Vec<u8>]| -> Vec<_> { proofs.iter().cloned().map(Proof::new).collect() };
        let joinsplit_proofs = proofs(&self.authorization.proofs);
        let (orchard, orchard_proofs) = match &key_switch.orchard {
            None => (Vec::new(), Vec::new()),
            Some((anchor, orchard_proofs)) => {
                let instances = self.effects.orchard().iter().map(|spend| {
                    KeySwitchOrchardInstance::from_parts(
                        RecoveryAnchor::from_bytes(*anchor),
                        spend.nullifiers,
                        sighash,
                        zcash_protocol::value::ZatBalance::from(spend.value_balance).into(),
                    )
                });
                (instances.collect(), proofs(orchard_proofs))
            }
        };
        validity_key.verify(
            authorization_key,
            orchard_key,
            &KeyCommitment::from_bytes(*commitment),
            &KeySwitchAuthProof::from_bytes(key_switch.proof.clone()),
            &joinsplits.iter().zip(&joinsplit_proofs).collect::<Vec<_>>(),
            &orchard.iter().zip(&orchard_proofs).collect::<Vec<_>>(),
        )
    }
}
