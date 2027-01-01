//! Standalone OrchardRecovery proofs, superseded by Orchard key switches.
use super::super::ClosedPoolStatement;
use super::Nullifier;
use super::{InputNote, Instance, OrchardRecovery, RecoveryAnchor, Value, ValueSum, proof};
use alloc::string::String;
#[cfg(feature = "closed-pool-recovery")]
use {
    super::super::ClosedPoolPath,
    super::super::gadget::static_tree::{CIPHERTEXT_BYTES, DEPTH, StaticLeaf, StaticPath},
    super::{Note, Scope, SpendingKey, pallas},
    crate::{
        NoteVersion,
        backend::{ff::PrimeField, group::GroupEncoding},
        constants::fixed_bases::nullifier_k,
        keys::FullViewingKey,
        note::{ExtractedNoteCommitment, Rho},
        note_encryption::{OrchardDomain, OrchardNoteEncryption},
        spec::{extract_p, mod_r_p},
        value::NoteValue,
    },
    alloc::vec::Vec,
    rand::CryptoRng,
    zcash_note_encryption::Domain,
};

#[cfg(feature = "closed-pool-recovery")]
/// Witness for the superseded standalone OrchardRecovery circuit.
/// Use `KeySwitchOrchardWitness` for Orchard spends in NU9 transactions.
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
            &inputs.each_ref().map(|(note, _, _)| note.value().inner()),
        )?;
        let [a, b] = inputs.map(|input| funded(&fvk, root, input));
        let circuit = OrchardRecovery {
            sk: Value::known(sk),
            inputs: [a?, b?],
        };
        Some(Self { circuit, effects })
    }
    /// Prepare one positive note under the frozen root, as [`Self::new`] does two.
    ///
    /// The statement always has two inputs, so the second is a filler without value,
    /// made here from `rng`: a note to the address of the funded one, which is in no
    /// tree. What it reveals in place of a nullifier differs in every witness, so two
    /// transfers never publish the same one.
    pub fn single(
        sk: SpendingKey,
        root: [u8; 32],
        input: (Note, Scope, ClosedPoolPath),
        mut rng: impl CryptoRng,
    ) -> Option<Self> {
        let fvk = FullViewingKey::from(&sk);
        let (note, scope, _) = input;
        let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
        // The statement decrypts every input with the lead byte of this version.
        let filler = Note::new(
            note.recipient(),
            NoteValue::ZERO,
            rho,
            NoteVersion::V2,
            &mut rng,
        );
        let encryption = OrchardNoteEncryption::new(None, filler, [0; 512]);
        let ciphertext = encryption.encrypt_note_plaintext();
        let epk = OrchardDomain::epk_bytes(encryption.epk()).0;
        let path = StaticPath {
            position: 0,
            siblings: [None; DEPTH],
            leaf: StaticLeaf {
                cmx: ExtractedNoteCommitment::from(filler.commitment()).to_bytes(),
                rho: Some(rho.to_bytes()),
                epk,
                ciphertext: ciphertext[..CIPHERTEXT_BYTES]
                    .try_into()
                    .expect("the note comes first in its ciphertext"),
            },
        };
        let effects = ClosedPoolStatement::new(
            root,
            [note.nullifier(&fvk).to_bytes(), filler_reveals(&filler)],
            &[note.value().inner()],
        )?;
        let b = InputNote {
            note: Value::known(filler),
            scope: Value::known(scope),
            epk: Value::known(pallas::Affine::from_bytes(&epk).into_option()?),
            path: Some(path),
        };
        let circuit = OrchardRecovery {
            sk: Value::known(sk),
            inputs: [funded(&fvk, root, input)?, b],
        };
        Some(Self { circuit, effects })
    }
    /// Return the public effects to include in the transaction digest.
    pub fn effects(&self) -> ClosedPoolStatement {
        self.effects
    }
}
/// What an input whose note has no value reveals in place of a nullifier:
/// `Extract_P([psi] K^Orchard)`.
#[cfg(feature = "closed-pool-recovery")]
pub(super) fn filler_reveals(note: &Note) -> [u8; 32] {
    extract_p(&(nullifier_k::generator() * mod_r_p(note.psi()))).to_repr()
}

/// The private inputs for a stored note at its leaf under `root`. `None` if the note is
/// not at an address of `fvk` under `scope`, or if the path does not lead to the root.
#[cfg(feature = "closed-pool-recovery")]
fn funded(
    fvk: &FullViewingKey,
    root: [u8; 32],
    (note, scope, path): (Note, Scope, ClosedPoolPath),
) -> Option<InputNote> {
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
/// Proving and verifying key for the superseded standalone OrchardRecovery circuit.
/// Its proofs no longer authorize NU9 transactions. Use `KeySwitchOrchardKey`
/// with the key switch authorization and validity proofs instead.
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
    #[cfg(feature = "closed-pool-recovery")]
    /// Proves as [`Self::prove`] does, retrying up to `max_attempts` times when
    /// an attempt ends in a retryable [`hinoki::PublicAbort`].
    pub fn prove_with_retries(
        &self,
        witness: &OrchardRecoveryWitness,
        sighash: [u8; 32],
        max_attempts: usize,
    ) -> Result<Vec<u8>, super::super::retry::ProveRetryError> {
        let public = instance(witness.effects, sighash).ok_or_else(|| {
            super::super::retry::ProveRetryError::Failed("invalid recovery effects".into())
        })?;
        super::super::retry::prove_with_retries(max_attempts, || {
            self.0
                .prove_checked(&witness.circuit, &public)
                .map(|proof| proof.to_bytes())
        })
    }
    /// Verify using only public transaction data.
    pub fn verify(&self, effects: ClosedPoolStatement, sighash: [u8; 32], bytes: &[u8]) -> bool {
        instance(effects, sighash)
            .is_some_and(|public| self.0.decode_and_verify(&public.to_halo2_instance(), bytes))
    }
}
