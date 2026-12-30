//! Wallet and verifier entry points for Sapling recovery.
use super::super::ClosedPoolStatement;
use super::{Instance, RecoveryAnchor, ValueSum, proof};
use crate::PreQuantumSpendLimit;
use alloc::string::String;
#[cfg(feature = "closed-pool-recovery")]
use {
    super::super::ClosedPoolPath,
    super::super::gadget::static_tree::{CIPHERTEXT_BYTES, DEPTH, StaticLeaf, StaticPath},
    super::super::ironwood_joinsplit::proof::preimages::known,
    super::{
        InputNote, SaplingRecovery, SpendAuthority,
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
    ///
    /// The proof derives the account's key from its parent, so it can take any amount
    /// out of the pool. [`Self::new_exported`] needs no parent.
    pub fn new(
        parent: &ExtendedSpendingKey,
        account: u32,
        root: [u8; 32],
        inputs: [(Note, Scope, ClosedPoolPath); 2],
    ) -> Option<Self> {
        Self::pair(account_keys(parent, account)?, root, inputs)
    }
    /// Prepare two notes as [`Self::new`] does, with the extended spending key of their
    /// account and not its parent, such as one exported without its wallet's seed.
    ///
    /// [`SaplingRecoveryKey::prove`] refuses the withdrawal if the two notes total more
    /// than the pre-quantum spend limit. A note is spent whole, so one above the limit
    /// needs the parent.
    pub fn new_exported(
        key: &ExtendedSpendingKey,
        root: RecoveryAnchor,
        inputs: [(Note, Scope, ClosedPoolPath); 2],
    ) -> Option<Self> {
        Self::pair(exported_keys(key)?, root.to_bytes(), inputs)
    }
    /// Prepare the two notes of [`Self::new`] under `authority`, with its viewing key.
    fn pair(
        (authority, dfvk): (SpendAuthority, DiversifiableFullViewingKey),
        root: [u8; 32],
        inputs: [(Note, Scope, ClosedPoolPath); 2],
    ) -> Option<Self> {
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
        rng: impl CryptoRng,
    ) -> Option<Self> {
        Self::padded(account_keys(parent, account)?, root, input, rng)
    }
    /// Prepare one note as [`Self::single`] does, under the limit and with the key that
    /// [`Self::new_exported`] describes.
    pub fn single_exported(
        key: &ExtendedSpendingKey,
        root: RecoveryAnchor,
        input: (Note, Scope, ClosedPoolPath),
        rng: impl CryptoRng,
    ) -> Option<Self> {
        Self::padded(exported_keys(key)?, root.to_bytes(), input, rng)
    }
    /// Prepare the note of [`Self::single`] and its filler under `authority`, with its
    /// viewing key.
    fn padded(
        (authority, dfvk): (SpendAuthority, DiversifiableFullViewingKey),
        root: [u8; 32],
        input: (Note, Scope, ClosedPoolPath),
        mut rng: impl CryptoRng,
    ) -> Option<Self> {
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

/// The spend authority of an extended spending key without its derivation, with the key's
/// viewing key.
#[cfg(feature = "closed-pool-recovery")]
fn exported_keys(
    key: &ExtendedSpendingKey,
) -> Option<(SpendAuthority, DiversifiableFullViewingKey)> {
    let ask = Fr::from_repr(key.expsk.ask.to_bytes()).into_option()?;
    let dfvk = key.to_diversifiable_full_viewing_key();
    Some((SpendAuthority::Underived(ask), dfvk))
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

fn instance(
    e: ClosedPoolStatement,
    pre_quantum_spend_limit: PreQuantumSpendLimit,
    sighash: [u8; 32],
) -> Option<Instance> {
    if !e.valid() {
        return None;
    }

    Some(Instance {
        anchor: RecoveryAnchor { root: e.root },
        nullifiers: e.nullifiers,
        pre_quantum_spend_limit: pre_quantum_spend_limit.zatoshis(),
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
    /// Compile the relation without a wallet or note data, and check it against the
    /// pinned key digest.
    pub fn compile() -> Result<Self, String> {
        proof::SaplingRecoveryKey::new().map(Self)
    }
    #[cfg(feature = "closed-pool-recovery")]
    /// Prove the funded notes against the final transaction digest.
    ///
    /// `pre_quantum_spend_limit` is the limit that consensus sets for the
    /// transaction, and the proof verifies under no other. An exported key without its
    /// parent can take at most that much out of the pool, and gets an error for more.
    pub fn prove(
        &self,
        witness: &SaplingRecoveryWitness,
        pre_quantum_spend_limit: PreQuantumSpendLimit,
        sighash: [u8; 32],
    ) -> Result<Vec<u8>, String> {
        let public = instance(witness.effects, pre_quantum_spend_limit, sighash)
            .ok_or("invalid recovery effects")?;
        let authority = known(witness.circuit.authority.as_ref())?;
        if matches!(authority, SpendAuthority::Underived(_))
            && witness.effects.balance.unsigned_abs() > pre_quantum_spend_limit.zatoshis()
        {
            return Err("a key without its parent is over the pre-quantum spend limit".into());
        }
        self.0
            .prove(&witness.circuit, &public)
            .map(|proof| proof.to_bytes())
    }
    #[cfg(feature = "closed-pool-recovery")]
    /// Proves as [`Self::prove`] does, retrying up to `max_attempts` times when
    /// an attempt ends in a retryable [`hinoki::PublicAbort`].
    pub fn prove_with_retries(
        &self,
        witness: &SaplingRecoveryWitness,
        pre_quantum_spend_limit: PreQuantumSpendLimit,
        sighash: [u8; 32],
        max_attempts: usize,
    ) -> Result<Vec<u8>, super::super::retry::ProveRetryError> {
        let public =
            instance(witness.effects, pre_quantum_spend_limit, sighash).ok_or_else(|| {
                super::super::retry::ProveRetryError::Failed("invalid recovery effects".into())
            })?;
        let authority = known(witness.circuit.authority.as_ref())
            .map_err(|err| super::super::retry::ProveRetryError::Failed(err.into()))?;
        if matches!(authority, SpendAuthority::Underived(_))
            && witness.effects.balance.unsigned_abs() > pre_quantum_spend_limit.zatoshis()
        {
            return Err(super::super::retry::ProveRetryError::Failed(
                "a key without its parent is over the pre-quantum spend limit".into(),
            ));
        }
        super::super::retry::prove_with_retries(max_attempts, || {
            self.0
                .prove_checked(&witness.circuit, &public)
                .map(|proof| proof.to_bytes())
        })
    }
    /// Verify using only public transaction data and the limit that consensus sets.
    ///
    /// Up to a balance of `pre_quantum_spend_limit`, the proof shows a spend authorizing key
    /// but not that it was derived, so whoever can find discrete logarithms and has a full
    /// viewing key can make one.
    pub fn verify(
        &self,
        effects: ClosedPoolStatement,
        pre_quantum_spend_limit: PreQuantumSpendLimit,
        sighash: [u8; 32],
        bytes: &[u8],
    ) -> bool {
        instance(effects, pre_quantum_spend_limit, sighash)
            .is_some_and(|public| self.0.decode_and_verify(&public.to_halo2_instance(), bytes))
    }
}
