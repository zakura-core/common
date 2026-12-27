//! Wallet and verifier entry points for Sapling recovery.
use super::super::ClosedPoolStatement;
use super::{Instance, RecoveryAnchor, SaplingRecovery, Value, ValueSum, proof};
use alloc::string::String;
#[cfg(feature = "closed-pool-recovery")]
use {
    super::super::ClosedPoolPath,
    super::super::gadget::static_tree::{CIPHERTEXT_BYTES, DEPTH, StaticLeaf, StaticPath},
    super::{
        InputNote, SpendAuthority,
        native::{AFTER_ZIP_212, BEFORE_ZIP_212},
    },
    crate::backend::{ff::PrimeField, group::Curve},
    alloc::vec::Vec,
    jubjub::{ExtendedPoint, Fr},
    rand::CryptoRng,
    sapling::note_encryption::{
        CompactOutputDescription, PreparedIncomingViewingKey, SaplingDomain, Zip212Enforcement,
        sapling_note_encryption, try_sapling_compact_note_decryption,
    },
    sapling::{
        Note, Rseed,
        keys::NullifierDerivingKey,
        value::NoteValue,
        zip32::{DiversifiableFullViewingKey, ExtendedSpendingKey},
    },
    zcash_note_encryption::{Domain, EphemeralKeyBytes},
    zip32::{ChildIndex, Scope},
};

#[cfg(feature = "closed-pool-recovery")]
/// One or two funded Sapling notes and their private spending authority.
pub struct SaplingRecoveryWitness {
    circuit: SaplingRecovery,
    effects: ClosedPoolStatement,
}
#[cfg(feature = "closed-pool-recovery")]
impl core::fmt::Debug for SaplingRecoveryWitness {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SaplingRecoveryWitness")
            .finish_non_exhaustive()
    }
}
#[cfg(feature = "closed-pool-recovery")]
impl SaplingRecoveryWitness {
    /// Prepare two positive, distinct notes under the frozen root. The parent
    /// is the ZIP 32 key immediately above the hardened account index.
    /// Returns `None` if the parent is already at the maximum ZIP 32 depth.
    pub fn new(
        parent: &ExtendedSpendingKey,
        account: u32,
        root: [u8; 32],
        inputs: [(Note, Scope, ClosedPoolPath); 2],
    ) -> Option<Self> {
        let (authority, dfvk) = account_keys(parent, account)?;
        let [a, b] = inputs.map(|input| funded(&dfvk, root, input));
        let [(a, na), (b, nb)] = [a?, b?];
        let effects = ClosedPoolStatement::new(root, [na, nb], &[a.value, b.value])?;
        let circuit = SaplingRecovery::new(authority, [a, b])?;
        Some(Self { circuit, effects })
    }
    /// Prepare one positive note under the frozen root, as [`Self::new`] does two.
    ///
    /// The statement always has two inputs, so the second is a filler without value,
    /// made here from `rng`: a note to the address of the funded one, which is in no
    /// tree. What it reveals in place of a nullifier differs in every witness, so two
    /// transfers never publish the same one.
    pub fn single(
        parent: &ExtendedSpendingKey,
        account: u32,
        root: [u8; 32],
        input: (Note, Scope, ClosedPoolPath),
        mut rng: impl CryptoRng,
    ) -> Option<Self> {
        let (authority, dfvk) = account_keys(parent, account)?;
        let (recipient, scope) = (input.0.recipient(), input.1);
        let (a, na) = funded(&dfvk, root, input)?;
        // The filler is sent to the address that the funded note was just opened under.
        let mut rseed = [0; 32];
        rng.fill_bytes(&mut rseed);
        let note = Note::from_parts(recipient, NoteValue::ZERO, Rseed::AfterZip212(rseed));
        let encryption = sapling_note_encryption(None, note.clone(), [0; 512], &mut rng);
        let ciphertext = encryption.encrypt_note_plaintext();
        let path = StaticPath {
            position: 0,
            siblings: [None; DEPTH],
            leaf: StaticLeaf {
                cmx: note.cmu().to_bytes(),
                rho: None,
                epk: SaplingDomain::epk_bytes(encryption.epk()).0,
                ciphertext: ciphertext[..CIPHERTEXT_BYTES]
                    .try_into()
                    .expect("the note comes first in its ciphertext"),
            },
        };
        let b = input_note(&note, &dfvk.to_nk(scope), path);
        let nb = b.open(&authority.ak())?.nullifier;
        let effects = ClosedPoolStatement::new(root, [na, nb], &[a.value])?;
        let circuit = SaplingRecovery::new(authority, [a, b])?;
        Some(Self { circuit, effects })
    }
    /// Return the public effects to include in the transaction digest.
    pub fn effects(&self) -> ClosedPoolStatement {
        self.effects
    }
}
/// The spend authority of a hardened account under `parent`, with the account's viewing
/// key. `None` if the parent is at the maximum ZIP 32 depth, if the index is not below
/// the hardened range, or if the parent's key holds no scalars.
#[cfg(feature = "closed-pool-recovery")]
fn account_keys(
    parent: &ExtendedSpendingKey,
    account: u32,
) -> Option<(SpendAuthority, DiversifiableFullViewingKey)> {
    let bytes = parent.to_bytes();
    // ZIP 32 encodes the derivation depth in the first byte.
    if bytes[0] == u8::MAX || account >= 1 << 31 {
        return None;
    }
    let child = parent.derive_child(ChildIndex::hardened(account));
    let part = |start: usize| -> [u8; 32] {
        bytes[start..start + 32]
            .try_into()
            .expect("fixed ZIP 32 field")
    };
    let authority = SpendAuthority::Zip32 {
        chain_code: part(9),
        ask: Fr::from_repr(part(41)).into_option()?,
        nsk: Fr::from_repr(part(73)).into_option()?,
        ovk: part(105),
        dk: part(137),
        index: account | (1 << 31),
    };
    Some((authority, child.to_diversifiable_full_viewing_key()))
}

/// The private inputs for a stored note at its leaf under `root`, with its nullifier.
/// `None` if the path does not lead to the root, or if the leaf does not hold the note.
#[cfg(feature = "closed-pool-recovery")]
fn funded(
    dfvk: &DiversifiableFullViewingKey,
    root: [u8; 32],
    (note, scope, path): (Note, Scope, ClosedPoolPath),
) -> Option<(InputNote, [u8; 32])> {
    let output = CompactOutputDescription {
        cmu: note.cmu(),
        ephemeral_key: EphemeralKeyBytes(path.epk),
        enc_ciphertext: path.ciphertext,
    };
    let position = path.position;
    let path = path.checked(root, output.cmu.to_bytes(), None)?;
    // A wallet can store just rcm for spending. The proof also needs the
    // original plaintext version and seed. The frozen tree spans both
    // versions and authenticates the compact bytes used to recover them.
    let ivk = PreparedIncomingViewingKey::new(&dfvk.to_ivk(scope));
    let (opened, _) =
        try_sapling_compact_note_decryption(&ivk, &output, Zip212Enforcement::GracePeriod)?;
    if opened.recipient() != note.recipient()
        || opened.value() != note.value()
        || opened.rcm() != note.rcm()
    {
        return None;
    }
    let nk = dfvk.to_nk(scope);
    let nullifier = opened.nf(&nk, u64::from(position)).0;
    Some((input_note(&opened, &nk, path), nullifier))
}

/// The private inputs for `note` under `nk`, at the leaf of `path`.
#[cfg(feature = "closed-pool-recovery")]
fn input_note(note: &Note, nk: &NullifierDerivingKey, path: StaticPath) -> InputNote {
    let (lead_byte, rseed) = match note.rseed() {
        Rseed::BeforeZip212(rcm) => (BEFORE_ZIP_212, rcm.to_repr()),
        Rseed::AfterZip212(s) => (AFTER_ZIP_212, *s),
    };
    let eighth = Fr::from(8).invert().unwrap();
    InputNote {
        pre_nk: (ExtendedPoint::from(nk.0) * eighth).to_affine(),
        lead_byte,
        diversifier: note.recipient().diversifier().0,
        value: note.value().inner(),
        rseed,
        path,
    }
}

fn instance(e: ClosedPoolStatement, sighash: [u8; 32]) -> Option<Instance> {
    if !e.valid() {
        return None;
    }

    Some(Instance {
        anchor: RecoveryAnchor { root: e.root },
        nullifiers: e.nullifiers,
        pre_quantum: false,
        sighash,
        sapling_balance: ValueSum::from_raw(e.balance),
    })
}
/// Reusable Sapling proving and verifying key.
pub struct SaplingRecoveryKey(proof::SaplingRecoveryKey);
impl core::fmt::Debug for SaplingRecoveryKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SaplingRecoveryKey").finish_non_exhaustive()
    }
}
impl SaplingRecoveryKey {
    /// Compile the relation without a wallet or note data.
    pub fn compile() -> Result<Self, String> {
        let blank = SaplingRecovery {
            pre_quantum: Value::unknown(),
            authority: Value::unknown(),
            inputs: core::array::from_fn(|_| Value::unknown()),
        };
        proof::SaplingRecoveryKey::from_circuit(&blank).map(Self)
    }
    #[cfg(feature = "closed-pool-recovery")]
    /// Prove the funded notes against the final transaction digest.
    pub fn prove(
        &self,
        witness: &SaplingRecoveryWitness,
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
