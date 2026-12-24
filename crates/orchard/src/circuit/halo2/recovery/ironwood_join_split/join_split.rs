//! The interface that a wallet and a transaction validator use to prove and verify an
//! IronwoodJoinSplit.

use alloc::string::{String, ToString};

use super::{
    Instance, IronwoodJoinSplit, JoinSplitWitness, SIGHASH_BYTES,
    authorization::{Authorization, SpendAuthorization},
    key_bytes,
    proof::{RecoveryKey, RecoveryVerifier},
};
use crate::{
    Proof, backend::halo2_proofs::circuit::Value, keys::FullViewingKey,
    recovery::key_switch::tree::KeySwitchRoot,
};

/// The compiled IronwoodJoinSplit statement with `N` inputs and `N` outputs, shared by
/// provers and verifiers. `N` is 2 or 5. Another size fails to compile.
///
/// Experimental: ZIP 2005 leaves the hash of the rehashed tree open, and Hinoki's
/// complete soundness and zero-knowledge analyses are still open.
#[derive(Debug)]
pub struct JoinSplitKey<const N: usize>(RecoveryKey<N>);

impl<const N: usize> JoinSplitKey<N> {
    /// Compiles the statement and checks it against the pinned key digest of its size,
    /// so a prover and a verifier agree on the relation and its opening profile.
    pub fn new() -> Result<Self, String> {
        RecoveryKey::from_circuit(&IronwoodJoinSplit::unknown()).map(Self)
    }

    /// Proves the JoinSplit of `witness` in a transaction with digest `sighash`.
    /// `authorization` must be for the viewing key of `witness`. `key_switch_root` is the
    /// root of the key switch tree after the block of the anchor, which a software wallet
    /// needs too.
    ///
    /// Fails if a hardware wallet's signature isn't over `sighash`.
    pub fn prove(
        &self,
        authorization: SpendAuthorization<'_>,
        witness: &JoinSplitWitness<N>,
        key_switch_root: &KeySwitchRoot,
        sighash: [u8; SIGHASH_BYTES],
    ) -> Result<Proof, String> {
        let fvk = witness.viewing_key();
        let authorized = match authorization {
            SpendAuthorization::SpendingKey(sk) => FullViewingKey::from(sk) == *fvk,
            SpendAuthorization::HardwareWallet(wallet) => wallet.root(fvk) == *key_switch_root,
        };
        if !authorized {
            return Err("the authorization is not for the keys of the inputs".to_string());
        }
        let (inputs, outputs) = witness.notes();
        let circuit = IronwoodJoinSplit::<N, true> {
            keys: Value::known(key_bytes(fvk)),
            authorization: Authorization::new(fvk, authorization),
            inputs,
            outputs,
        };
        self.0
            .prove(&circuit, &witness.instance(sighash), key_switch_root)
            .map(|proof| Proof::new(proof.to_bytes()))
    }

    /// Keeps only what verifying needs, which takes less memory and verifies several
    /// times faster than the full key.
    pub fn into_verifier(self) -> JoinSplitVerifier<N> {
        JoinSplitVerifier(self.0.into_verifier())
    }

    /// Returns whether `proof` proves `instance`, like [`JoinSplitVerifier::verify`] but
    /// slower. A wallet can check its own proof with it.
    pub fn verify(
        &self,
        instance: &Instance<N>,
        key_switch_root: &KeySwitchRoot,
        proof: &Proof,
    ) -> bool {
        let columns = instance.payment_columns(key_switch_root);
        self.0
            .decode_proof(&columns, proof.as_ref())
            .is_some_and(|proof| self.0.verify_instances(&columns, &proof))
    }
}

/// The part of a [`JoinSplitKey`] that verifies proofs, for a transaction validator.
#[derive(Debug)]
pub struct JoinSplitVerifier<const N: usize>(RecoveryVerifier<N>);

impl<const N: usize> JoinSplitVerifier<N> {
    /// Returns whether `proof` proves `instance`. It rejects an instance that repeats a
    /// nullifier.
    ///
    /// The caller must check that the anchor is a root of the tree, that
    /// `key_switch_root` is the root of the
    /// [`KeySwitchTree`](crate::circuit::KeySwitchTree) after
    /// the anchor's block on the active chain, that `sighash` is the digest of the
    /// transaction, that the transaction's value balances add up, and that no nullifier
    /// repeats across the transaction or the chain.
    pub fn verify(
        &self,
        instance: &Instance<N>,
        key_switch_root: &KeySwitchRoot,
        proof: &Proof,
    ) -> bool {
        self.0
            .verify_instances(&instance.payment_columns(key_switch_root), proof.as_ref())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        hardware_wallet::KeyCommitmentExtra,
        keys::SpendingKey,
        note::Nullifier,
        recovery::ironwood_join_split::{
            KeySwitchValidityKey, RecoveryAnchor,
            testing::key_switch_root,
            tests::wallet::{FEE, SIGHASH, Wallet},
        },
    };

    /// Prove a JoinSplit of `N` notes under `authorization` and check that the proof
    /// holds for its public inputs only.
    fn binds_every_public_input<const N: usize>(
        key: &JoinSplitKey<N>,
        verifier: &JoinSplitVerifier<N>,
        wallet: &mut Wallet,
        authorization: SpendAuthorization<'_>,
        root: &KeySwitchRoot,
    ) {
        let witness = wallet.witness::<N>();
        let proof = key.prove(authorization, &witness, root, SIGHASH).unwrap();
        let instance = witness.instance(SIGHASH);
        assert!(verifier.verify(&instance, root, &proof));
        assert!(key.verify(&instance, root, &proof));
        assert!(!key.verify(&witness.instance([0; SIGHASH_BYTES]), root, &proof));

        let parts = |instance: &Instance<N>, balance| {
            Instance::from_parts(
                RecoveryAnchor::from_bytes(instance.anchor.to_bytes()),
                instance.nullifiers,
                instance.commitments,
                instance.sighash,
                balance,
            )
        };
        assert!(verifier.verify(&parts(&instance, FEE as i64), root, &proof));
        assert!(!verifier.verify(&parts(&instance, FEE as i64 + 1), root, &proof));
        assert!(!verifier.verify(&witness.instance([0; SIGHASH_BYTES]), root, &proof));
        let mut changed = instance.clone();
        changed.anchor.root[31] ^= 1;
        assert!(!verifier.verify(&changed, root, &proof));
        for byte in [0, 31] {
            let mut changed = root.to_bytes();
            changed[byte] ^= 1;
            assert!(!verifier.verify(&instance, &KeySwitchRoot::from_bytes(changed), &proof));
        }
        let other = wallet.witness::<N>().instance(SIGHASH);
        for index in 0..N {
            let mut changed = instance.clone();
            changed.commitments[index] = other.commitments[index];
            assert!(
                !verifier.verify(&changed, root, &proof),
                "commitment {index}"
            );
            let mut changed = instance.clone();
            changed.nullifiers[index] = Nullifier::dummy(&mut wallet.rng);
            assert!(
                !verifier.verify(&changed, root, &proof),
                "nullifier {index}"
            );
        }
        let mut bytes = proof.as_ref().to_vec();
        bytes.pop();
        assert!(!verifier.verify(&instance, root, &Proof::new(bytes)));
    }

    /// Both kinds of wallet prove the one statement.
    fn proves_for_either_wallet<const N: usize>() {
        let key = JoinSplitKey::<N>::new().unwrap();
        let verifier = JoinSplitKey::<N>::new().unwrap().into_verifier();
        let mut wallet = Wallet::new();
        let sk = wallet.sk;
        let (hardware, root) = wallet.hardware();
        for authorization in [
            SpendAuthorization::SpendingKey(&sk),
            SpendAuthorization::HardwareWallet(&hardware),
        ] {
            binds_every_public_input(&key, &verifier, &mut wallet, authorization, &root);
        }
    }

    #[test]
    fn proofs_bind_every_public_input_for_either_wallet() {
        proves_for_either_wallet::<2>();
        proves_for_either_wallet::<5>();
    }

    #[test]
    fn rejects_witnesses_that_cannot_be_proved() {
        let mut wallet = Wallet::new();
        // One note in both inputs repeats its nullifier, and neither another key's `sk`
        // nor a key switch that isn't in the tree authorizes the spend.
        let key = JoinSplitKey::new().unwrap();
        let repeated = wallet.spend([wallet.input(0), wallet.input(0)], 1).unwrap();
        let prove = |authorization, witness: &JoinSplitWitness<2>| {
            key.prove(authorization, witness, &key_switch_root(), SIGHASH)
        };
        let sk = wallet.sk;
        assert!(prove(SpendAuthorization::SpendingKey(&sk), &repeated).is_err());
        let witness = wallet.witness::<2>();
        let other = SpendingKey::random(&mut wallet.rng);
        assert!(prove(SpendAuthorization::SpendingKey(&other), &witness).is_err());
        let (hardware, root) = wallet.hardware();
        let hardware = SpendAuthorization::HardwareWallet(&hardware);
        assert!(prove(hardware, &witness).is_err());
        // The signature is over another transaction.
        assert!(
            key.prove(hardware, &witness, &root, [0; SIGHASH_BYTES])
                .is_err()
        );
    }

    #[test]
    fn rejects_the_proof_of_a_key_switch() {
        let mut wallet = Wallet::new();
        let witness = wallet.witness::<2>();
        let (hardware, root) = wallet.hardware();
        let validity = KeySwitchValidityKey::new()
            .unwrap()
            .prove(
                &witness,
                &KeyCommitmentExtra::from_bytes(hardware.public_key),
                &hardware.trapdoor,
                SIGHASH,
            )
            .unwrap();
        let key = JoinSplitKey::new().unwrap();
        assert!(!key.verify(&witness.instance(SIGHASH), &root, &validity));
    }
}
