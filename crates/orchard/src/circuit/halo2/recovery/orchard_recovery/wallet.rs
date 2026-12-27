//! Wallet and verifier entry points for Orchard recovery.
use super::super::ClosedPoolStatement;
use super::Nullifier;
use super::{InputNote, Instance, OrchardRecovery, RecoveryAnchor, Value, ValueSum, proof};
use alloc::string::String;
#[cfg(feature = "closed-pool-recovery")]
use {
    super::super::ClosedPoolPath,
    super::{Note, Scope, SpendingKey, pallas},
    crate::{backend::group::GroupEncoding, keys::FullViewingKey, note::ExtractedNoteCommitment},
    alloc::vec::Vec,
};

#[cfg(feature = "closed-pool-recovery")]
/// Two funded Orchard notes and their private spending authority.
pub struct OrchardRecoveryWitness {
    circuit: OrchardRecovery,
    effects: ClosedPoolStatement,
}
#[cfg(feature = "closed-pool-recovery")]
impl core::fmt::Debug for OrchardRecoveryWitness {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("OrchardRecoveryWitness")
            .finish_non_exhaustive()
    }
}
#[cfg(feature = "closed-pool-recovery")]
impl OrchardRecoveryWitness {
    /// Prepare two positive, distinct notes under the frozen root.
    pub fn new(
        sk: SpendingKey,
        root: [u8; 32],
        inputs: [(Note, Scope, ClosedPoolPath); 2],
    ) -> Option<Self> {
        let fvk = FullViewingKey::from(&sk);
        let effects = ClosedPoolStatement::new(
            root,
            inputs
                .each_ref()
                .map(|(note, _, _)| note.nullifier(&fvk).to_bytes()),
            inputs.each_ref().map(|(note, _, _)| note.value().inner()),
        )?;
        let [a, b] = inputs.map(|(note, scope, path)| {
            if fvk.address(note.recipient().diversifier(), scope) != note.recipient() {
                return None;
            }
            let epk = pallas::Affine::from_bytes(&path.epk).into_option()?;
            let path = path.checked(
                root,
                ExtractedNoteCommitment::from(note.commitment()).to_bytes(),
                Some(note.rho().to_bytes()),
            )?;
            Some(InputNote {
                note: Value::known(note),
                scope: Value::known(scope),
                epk: Value::known(epk),
                path: Some(path),
            })
        });
        let circuit = OrchardRecovery {
            sk: Value::known(sk),
            inputs: [a?, b?],
        };
        Some(Self { circuit, effects })
    }
    /// Return the public effects to include in the transaction digest.
    pub fn effects(&self) -> ClosedPoolStatement {
        self.effects
    }
}
fn instance(e: ClosedPoolStatement, sighash: [u8; 32]) -> Option<Instance> {
    if !e.valid() {
        return None;
    }
    let [a, b] = e
        .nullifiers
        .map(|n| Nullifier::from_bytes(&n).into_option());
    Some(Instance {
        anchor: RecoveryAnchor { root: e.root },
        nullifiers: [a?, b?],
        sighash,
        orchard_balance: ValueSum::from_raw(e.balance),
    })
}
/// Reusable Orchard proving and verifying key.
pub struct OrchardRecoveryKey(proof::OrchardRecoveryKey);
impl core::fmt::Debug for OrchardRecoveryKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("OrchardRecoveryKey").finish_non_exhaustive()
    }
}
impl OrchardRecoveryKey {
    /// Compile the relation without a wallet or note data.
    pub fn compile() -> Result<Self, String> {
        let blank = OrchardRecovery {
            sk: Value::unknown(),
            inputs: core::array::from_fn(|_| InputNote {
                note: Value::unknown(),
                epk: Value::unknown(),
                scope: Value::unknown(),
                path: None,
            }),
        };
        proof::OrchardRecoveryKey::from_circuit(&blank).map(Self)
    }
    #[cfg(feature = "closed-pool-recovery")]
    /// Prove the funded notes against the final transaction digest.
    pub fn prove(
        &self,
        witness: &OrchardRecoveryWitness,
        sighash: [u8; 32],
    ) -> Result<Vec<u8>, String> {
        let public = instance(witness.effects, sighash).ok_or("invalid recovery effects")?;
        self.0
            .prove(&witness.circuit, &public)
            .map(|proof| proof.to_bytes())
    }
    /// Verify using only public transaction data.
    pub fn verify(&self, effects: ClosedPoolStatement, sighash: [u8; 32], bytes: &[u8]) -> bool {
        instance(effects, sighash)
            .is_some_and(|public| self.0.decode_and_verify(&public.to_halo2_instance(), bytes))
    }
}
