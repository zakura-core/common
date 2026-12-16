//! Hybrid note encryption for Ironwood bundles of the v7 delivery variant; see the
//! [parent module](super#hybrid-encryption) for the derivation.

#[allow(unused_imports)]
use crate::backend::prelude::*;
use alloc::vec::Vec;
use core::fmt;

use blake2b_simd::Params;
use rand::Rng;
use zcash_note_encryption::{
    ENC_CIPHERTEXT_SIZE, EphemeralKeyBytes, NOTE_CIPHER_KEY_SIZE, NoteCipherKey,
    OUT_CIPHERTEXT_SIZE, OUT_PLAINTEXT_SIZE, OutPlaintextBytes, OutgoingCipherKey,
    decrypt_outgoing_plaintext_with_key, encrypt_outgoing_plaintext_with_key,
};
use zeroize::{Zeroize, ZeroizeOnDrop};

use super::{
    OrchardNoteEncryption, native_note_key, native_ock, try_note_decryption_with_key,
    try_output_recovery_with_key,
};
use crate::{
    Address, Note,
    action::Action,
    bundle::commitments::hash_ironwood_delivery_entry,
    keys::{DiversifiedTransmissionKey, OutgoingViewingKey, PreparedIncomingViewingKey},
    note::ExtractedNoteCommitment,
    value::ValueCommitment,
};

/// The personalization of the hash of a [`HybridContext`].
const CONTEXT_HASH_PERSONALIZATION: &[u8; 16] = b"ZcashIwDlvHybCtx";
/// The personalization of the hybrid note key `K`.
const NOTE_KEY_PERSONALIZATION: &[u8; 16] = b"ZcashIwDlvHybKDF";
/// The personalization of the hybrid outgoing cipher key `ock'`.
const OCK_PERSONALIZATION: &[u8; 16] = b"ZcashIwDlvHybOck";
/// The size of each hash the derivation uses and makes.
const HASH_SIZE: usize = 32;
/// The size of the encoded transmission key that starts an outgoing plaintext.
const PK_D_SIZE: usize = OUT_PLAINTEXT_SIZE - NOTE_CIPHER_KEY_SIZE;

/// The size of a [`HybridContribution`].
pub const HYBRID_CONTRIBUTION_SIZE: usize = 32;

/// The longest [`HybridContext`], in bytes. A context is a short public label, such as
/// a protocol name and version, not a payload; the bound keeps it one.
pub const MAX_HYBRID_CONTEXT_LEN: usize = 255;

/// A delivery scheme's 32-byte secret, bound into an output's hybrid note key.
///
/// The recipient must learn it (typically from the action's delivery entry) to decrypt
/// the note. Anyone who learns it and the recipient's incoming viewing key can decrypt
/// the note, so it must come from a secret only the sender and recipient share. It is
/// cleared from memory when dropped, and its bytes are never printed.
pub struct HybridContribution([u8; HYBRID_CONTRIBUTION_SIZE]);

impl HybridContribution {
    /// Wraps a scheme's secret.
    pub fn from_bytes(bytes: [u8; HYBRID_CONTRIBUTION_SIZE]) -> Self {
        Self(bytes)
    }
}

impl fmt::Debug for HybridContribution {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("HybridContribution(..)")
    }
}

impl Drop for HybridContribution {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl ZeroizeOnDrop for HybridContribution {}

/// Public bytes a delivery scheme binds into an output's hybrid keys, such as the name
/// and version of the scheme, so that keys derived for one scheme never decrypt under
/// another. At most [`MAX_HYBRID_CONTEXT_LEN`] bytes long; it may be empty.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HybridContext(Vec<u8>);

impl HybridContext {
    /// Returns the context `bytes`, or an error if they are longer than
    /// [`MAX_HYBRID_CONTEXT_LEN`].
    pub fn new(bytes: Vec<u8>) -> Result<Self, HybridContextTooLong> {
        if bytes.len() > MAX_HYBRID_CONTEXT_LEN {
            return Err(HybridContextTooLong { len: bytes.len() });
        }
        Ok(Self(bytes))
    }

    /// Returns the context's bytes.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

/// A [`HybridContext`] longer than [`MAX_HYBRID_CONTEXT_LEN`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HybridContextTooLong {
    /// The length of the refused context.
    pub len: usize,
}

impl fmt::Display for HybridContextTooLong {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "a hybrid context of {} bytes is longer than the {MAX_HYBRID_CONTEXT_LEN} allowed",
            self.len
        )
    }
}

impl core::error::Error for HybridContextTooLong {}

/// The public inputs that bind both hybrid keys of an output to its delivery entry and
/// context.
pub(crate) struct Binding {
    entry_hash: [u8; HASH_SIZE],
    context_hash: [u8; HASH_SIZE],
}

impl Binding {
    pub(crate) fn new(entry: &[u8], context: &HybridContext) -> Self {
        Self {
            entry_hash: hash_ironwood_delivery_entry(entry)
                .as_bytes()
                .try_into()
                .expect("the entry hash is 32 bytes"),
            context_hash: hash(CONTEXT_HASH_PERSONALIZATION, &[context.as_bytes()]),
        }
    }
}

fn hash(personal: &[u8; 16], parts: &[&[u8]]) -> [u8; HASH_SIZE] {
    let mut state = Params::new()
        .hash_length(HASH_SIZE)
        .personal(personal)
        .to_state();
    for part in parts {
        state.update(part);
    }
    state
        .finalize()
        .as_bytes()
        .try_into()
        .expect("the hash length is 32 bytes")
}

/// The hybrid note key `K` of an output.
pub(crate) fn note_key(
    native_key: &NoteCipherKey,
    ephemeral_key: &EphemeralKeyBytes,
    contribution: &HybridContribution,
    cmx: &ExtractedNoteCommitment,
    binding: &Binding,
) -> NoteCipherKey {
    NoteCipherKey(hash(
        NOTE_KEY_PERSONALIZATION,
        &[
            native_key.as_ref(),
            ephemeral_key.as_ref(),
            &contribution.0,
            &cmx.to_bytes(),
            &binding.entry_hash,
            &binding.context_hash,
        ],
    ))
}

/// The hybrid outgoing cipher key `ock'` of an output.
pub(crate) fn ock(ock: &OutgoingCipherKey, binding: &Binding) -> OutgoingCipherKey {
    OutgoingCipherKey(hash(
        OCK_PERSONALIZATION,
        &[ock.as_ref(), &binding.entry_hash, &binding.context_hash],
    ))
}

/// Encrypts `encryptor`'s note for `recipient` under the hybrid keys of an output whose
/// value commitment is `cv_net` and note commitment `cmx`: returns `encCiphertext` and
/// `outCiphertext`. Without an outgoing viewing key, `outCiphertext` is random, as in
/// normal note encryption.
pub(crate) fn encrypt(
    encryptor: &OrchardNoteEncryption,
    recipient: &Address,
    cv_net: &ValueCommitment,
    cmx: &ExtractedNoteCommitment,
    contribution: &HybridContribution,
    binding: &Binding,
    rng: &mut impl Rng,
) -> ([u8; ENC_CIPHERTEXT_SIZE], [u8; OUT_CIPHERTEXT_SIZE]) {
    let native_key = NoteCipherKey(
        encryptor.derive_note_key().as_bytes()[..NOTE_CIPHER_KEY_SIZE]
            .try_into()
            .expect("the Orchard KDF output is a note cipher key"),
    );
    let ephemeral_key = encryptor.epk().to_bytes();
    let key = note_key(&native_key, &ephemeral_key, contribution, cmx, binding);
    let enc_ciphertext = encryptor.encrypt_note_plaintext_with_key(&key);

    let out_ciphertext = match encryptor.derive_ock(cv_net, cmx) {
        Some(mut native_ock) => {
            let mut hybrid_ock = ock(&native_ock, binding);
            let mut plaintext = OutPlaintextBytes([0; OUT_PLAINTEXT_SIZE]);
            plaintext.0[..PK_D_SIZE].copy_from_slice(&recipient.pk_d().to_bytes());
            plaintext.0[PK_D_SIZE..].copy_from_slice(key.as_ref());
            let out_ciphertext = encrypt_outgoing_plaintext_with_key(&hybrid_ock, &plaintext);
            native_ock.0.zeroize();
            hybrid_ock.0.zeroize();
            plaintext.0.zeroize();
            out_ciphertext
        }
        None => encryptor.encrypt_outgoing_plaintext(cv_net, cmx, rng),
    };
    (enc_ciphertext, out_ciphertext)
}

/// Trial-decrypts `action`'s Ironwood note under its hybrid note key, as the holder of
/// `ivk` derives it from the action's delivery `entry` (as
/// [`DeliveryData::entry`](crate::bundle::delivery::DeliveryData::entry) returns it), the
/// sender's `contribution` and the scheme's `context`.
///
/// After decryption the checks of normal trial decryption apply: the note must be
/// addressed to `ivk`, and must re-derive the action's note commitment and ephemeral
/// key. Returns the note, its recipient and its memo, or `None` if any input differs
/// from the sender's or a check fails. A note encrypted without a contribution
/// decrypts with normal trial decryption instead.
pub fn try_hybrid_note_decryption<T>(
    ivk: &PreparedIncomingViewingKey,
    action: &Action<T>,
    entry: &[u8],
    contribution: &HybridContribution,
    context: &HybridContext,
) -> Option<(Note, Address, [u8; 512])> {
    let native_key = native_note_key(ivk, action)?;
    let key = note_key(
        &native_key,
        &EphemeralKeyBytes(action.encrypted_note().epk_bytes),
        contribution,
        action.cmx(),
        &Binding::new(entry, context),
    );
    try_note_decryption_with_key(ivk, action, &key)
}

/// Recovers `action`'s Ironwood note, sent with the outgoing viewing key `ovk`, from its
/// hybrid `outCiphertext`, given the action's delivery `entry` and the scheme's
/// `context`. The sender needs no contribution: the outgoing plaintext holds the hybrid
/// note key.
///
/// After decryption the note must re-derive the action's note commitment and ephemeral
/// key. Returns the note, its recipient and its memo, or `None` if the entry or context
/// differs from the sender's or a check fails.
pub fn try_hybrid_output_recovery<T>(
    ovk: &OutgoingViewingKey,
    action: &Action<T>,
    entry: &[u8],
    context: &HybridContext,
) -> Option<(Note, Address, [u8; 512])> {
    let mut native_ock = native_ock(ovk, action);
    let mut hybrid_ock = ock(&native_ock, &Binding::new(entry, context));
    native_ock.0.zeroize();
    let plaintext =
        decrypt_outgoing_plaintext_with_key(&hybrid_ock, &action.encrypted_note().out_ciphertext);
    hybrid_ock.0.zeroize();
    let mut plaintext = plaintext?;
    let pk_d = DiversifiedTransmissionKey::from_bytes(
        plaintext.0[..PK_D_SIZE]
            .try_into()
            .expect("an outgoing plaintext starts with a transmission key"),
    );
    let key = NoteCipherKey(
        plaintext.0[PK_D_SIZE..]
            .try_into()
            .expect("an outgoing plaintext ends with a note key"),
    );
    plaintext.0.zeroize();
    try_output_recovery_with_key(&Option::from(pk_d)?, action, &key)
}

#[cfg(test)]
mod tests {
    #[allow(unused_imports)]
    use crate::backend::prelude::*;
    use alloc::{vec, vec::Vec};

    use rand::{SeedableRng, rngs::StdRng};
    use zcash_note_encryption::{
        EphemeralKeyBytes, NOTE_CIPHER_KEY_SIZE, NoteCipherKey, OutgoingCipherKey,
        try_note_decryption, try_output_recovery_with_ovk,
    };

    use super::{
        Binding, HYBRID_CONTRIBUTION_SIZE, HybridContext, HybridContextTooLong, HybridContribution,
        MAX_HYBRID_CONTEXT_LEN, encrypt, note_key, ock, try_hybrid_note_decryption,
        try_hybrid_output_recovery,
    };
    use crate::{
        Address, Note,
        action::Action,
        keys::{
            FullViewingKey, OutgoingViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey,
        },
        note::{ExtractedNoteCommitment, NoteVersion, Nullifier, Rho, TransmittedNoteCiphertext},
        note_encryption::{IronwoodDomain, OrchardNoteEncryption},
        primitives::redpallas,
        value::{NoteValue, ValueCommitTrapdoor, ValueCommitment, ValueSum},
    };

    // Known-answer inputs: each a distinct fill byte, so that a swapped input changes the
    // answer.
    /// The native note key of the known answers.
    const KAT_NATIVE_KEY: [u8; NOTE_CIPHER_KEY_SIZE] = [0x01; NOTE_CIPHER_KEY_SIZE];
    /// The ephemeral key of the known answers.
    const KAT_EPHEMERAL_KEY: [u8; 32] = [0x02; 32];
    /// The contribution of the known answers.
    const KAT_CONTRIBUTION: [u8; HYBRID_CONTRIBUTION_SIZE] = [0x03; HYBRID_CONTRIBUTION_SIZE];
    /// The note commitment of the known answers (a canonical Pallas base field element).
    const KAT_CMX: [u8; 32] = [0x04; 32];
    /// The delivery entry of the known answers.
    const KAT_ENTRY: [u8; 3] = [0x05; 3];
    /// The context of the known answers.
    const KAT_CONTEXT: [u8; 2] = [0x06; 2];
    /// The native outgoing cipher key of the known answers.
    const KAT_OCK: [u8; 32] = [0x07; 32];
    /// `H("ZTxIdIrnDlvEHash", KAT_ENTRY)`.
    const KAT_ENTRY_HASH: &str = "5f4685d69e66fb030bf4122e59c01fc3c6717d58353def629206bb6e344d7d48";
    /// `H("ZcashIwDlvHybCtx", KAT_CONTEXT)`.
    const KAT_CONTEXT_HASH: &str =
        "18fc7ebf4068117970f42b8dc62d09697e30b4a1d9f1b591730f66117e760a77";
    /// `H("ZcashIwDlvHybCtx", "")`, the hash of the empty context.
    const EMPTY_CONTEXT_HASH: &str =
        "59f35fdc8c34b508180659ab8df34b9f68b8e0ea63284f0a1b8cc6651f6ccb35";
    /// The hybrid note key `K` of the known-answer inputs.
    const KAT_NOTE_KEY: &str = "845f2a92807ebdb0b4f88067c23d9c0978ab2aebce467b605f401aa68699fd53";
    /// The hybrid outgoing cipher key `ock'` of the known-answer inputs.
    const KAT_HYBRID_OCK: &str = "ecad8a2f801fa49a9d9df102f13e07e9b558dd226fc2b15906daa458ac5460da";

    /// The value of every test note.
    const VALUE: u64 = 5;
    /// The test contribution.
    const CONTRIBUTION: [u8; HYBRID_CONTRIBUTION_SIZE] = [0x33; HYBRID_CONTRIBUTION_SIZE];
    /// The test delivery entry's length.
    const ENTRY_LEN: usize = 48;
    /// The test delivery entry's fill byte.
    const ENTRY_FILL: u8 = 0x44;
    /// The test context.
    const CONTEXT: &[u8] = b"test scheme v1";
    /// The memo of every test note.
    const MEMO: [u8; 512] = [0x55; 512];

    fn kat_binding() -> Binding {
        Binding::new(
            &KAT_ENTRY,
            &HybridContext::new(KAT_CONTEXT.to_vec()).unwrap(),
        )
    }

    /// The derivation matches the known answers, computed independently from the
    /// formulas in the module documentation.
    #[test]
    fn hybrid_keys_match_known_answers() {
        let binding = kat_binding();
        assert_eq!(hex::encode(binding.entry_hash), KAT_ENTRY_HASH);
        assert_eq!(hex::encode(binding.context_hash), KAT_CONTEXT_HASH);
        assert_eq!(
            hex::encode(Binding::new(&KAT_ENTRY, &HybridContext::default()).context_hash),
            EMPTY_CONTEXT_HASH
        );

        let key = note_key(
            &NoteCipherKey(KAT_NATIVE_KEY),
            &EphemeralKeyBytes(KAT_EPHEMERAL_KEY),
            &HybridContribution::from_bytes(KAT_CONTRIBUTION),
            &ExtractedNoteCommitment::from_bytes(&KAT_CMX).unwrap(),
            &binding,
        );
        assert_eq!(hex::encode(key.0), KAT_NOTE_KEY);
        assert_eq!(
            hex::encode(ock(&OutgoingCipherKey(KAT_OCK), &binding).0),
            KAT_HYBRID_OCK
        );
    }

    /// A context of up to the bound is accepted and a longer one refused.
    #[test]
    fn contexts_are_bounded() {
        let at_bound = vec![0; MAX_HYBRID_CONTEXT_LEN];
        assert_eq!(
            HybridContext::new(at_bound.clone()).unwrap().as_bytes(),
            &at_bound[..]
        );
        assert_eq!(
            HybridContext::new(vec![0; MAX_HYBRID_CONTEXT_LEN + 1]),
            Err(HybridContextTooLong {
                len: MAX_HYBRID_CONTEXT_LEN + 1
            })
        );
    }

    /// A contribution is cleared when dropped and never printed.
    #[test]
    fn contributions_stay_secret() {
        fn assert_cleanup<T: zeroize::ZeroizeOnDrop>() {}
        assert_cleanup::<HybridContribution>();
        assert_eq!(
            alloc::format!("{:?}", HybridContribution::from_bytes(CONTRIBUTION)),
            "HybridContribution(..)"
        );
    }

    /// A recipient's and a sender's keys and address.
    struct Party {
        ivk: PreparedIncomingViewingKey,
        ovk: OutgoingViewingKey,
        address: Address,
    }

    fn party(seed: u8) -> Party {
        let fvk = FullViewingKey::from(&SpendingKey::from_bytes([seed; 32]).unwrap());
        Party {
            ivk: PreparedIncomingViewingKey::new(&fvk.to_ivk(Scope::External)),
            ovk: fvk.to_ovk(Scope::External),
            address: fvk.address_at(0u32, Scope::External),
        }
    }

    fn entry(fill: u8) -> Vec<u8> {
        vec![fill; ENTRY_LEN]
    }

    fn context() -> HybridContext {
        HybridContext::new(CONTEXT.to_vec()).unwrap()
    }

    /// An action sending an Ironwood note to `to` with `from`'s outgoing viewing key,
    /// encrypted under the hybrid keys of `entry`, `contribution` and `context`; and the
    /// note.
    fn hybrid_action(
        to: &Party,
        from: &Party,
        seed: u8,
        entry: &[u8],
        contribution: &HybridContribution,
        context: &HybridContext,
    ) -> (Action<()>, Note) {
        let mut rng = StdRng::from_seed([seed; 32]);
        let nf_old = Nullifier::dummy(&mut rng);
        let note = Note::new(
            to.address,
            NoteValue::from_raw(VALUE),
            Rho::from_nf_old(nf_old),
            NoteVersion::V3,
            &mut rng,
        );
        let cv_net = ValueCommitment::derive(
            ValueSum::from_raw(i64::try_from(VALUE).unwrap()),
            ValueCommitTrapdoor::zero(),
        );
        let cmx = ExtractedNoteCommitment::from(note.commitment());
        let encryptor = OrchardNoteEncryption::new(Some(from.ovk.clone()), note, MEMO);
        let (enc_ciphertext, out_ciphertext) = encrypt(
            &encryptor,
            &to.address,
            &cv_net,
            &cmx,
            contribution,
            &Binding::new(entry, context),
            &mut rng,
        );
        let action = Action::from_parts(
            nf_old,
            redpallas::VerificationKey::dummy(),
            cmx,
            TransmittedNoteCiphertext {
                epk_bytes: encryptor.epk().to_bytes().0,
                enc_ciphertext,
                out_ciphertext,
            },
            cv_net,
            (),
        )
        .unwrap();
        (action, note)
    }

    /// The recipient decrypts a hybrid note with the sender's entry, contribution and
    /// context, and the sender recovers it with the entry and context alone; any other
    /// input, or the native decryption and recovery, fails.
    #[test]
    fn hybrid_notes_open_only_with_the_senders_inputs() {
        let (to, from) = (party(1), party(2));
        let contribution = HybridContribution::from_bytes(CONTRIBUTION);
        let entry = entry(ENTRY_FILL);
        let (action, note) = hybrid_action(&to, &from, 1, &entry, &contribution, &context());

        let opens = |entry: &[u8], contribution: &HybridContribution, context: &HybridContext| {
            try_hybrid_note_decryption(&to.ivk, &action, entry, contribution, context).is_some()
        };
        let recovers = |entry: &[u8], context: &HybridContext| {
            try_hybrid_output_recovery(&from.ovk, &action, entry, context).is_some()
        };

        let (decrypted, address, memo) =
            try_hybrid_note_decryption(&to.ivk, &action, &entry, &contribution, &context())
                .unwrap();
        assert_eq!((decrypted, address, memo), (note, to.address, MEMO));
        let (recovered, address, memo) =
            try_hybrid_output_recovery(&from.ovk, &action, &entry, &context()).unwrap();
        assert_eq!((recovered, address, memo), (note, to.address, MEMO));

        // Another contribution.
        let mut other = CONTRIBUTION;
        other[0] ^= 1;
        assert!(!opens(
            &entry,
            &HybridContribution::from_bytes(other),
            &context()
        ));

        // Another context, including the empty one.
        let other_context = HybridContext::new(b"test scheme v2".to_vec()).unwrap();
        assert!(!opens(&entry, &contribution, &other_context));
        assert!(!opens(&entry, &contribution, &HybridContext::default()));
        assert!(!recovers(&entry, &other_context));

        // A modified entry.
        let mut modified = entry.clone();
        modified[ENTRY_LEN - 1] ^= 1;
        assert!(!opens(&modified, &contribution, &context()));
        assert!(!recovers(&modified, &context()));

        // Another action's entry.
        let other_entry = self::entry(ENTRY_FILL ^ 1);
        assert!(!opens(&other_entry, &contribution, &context()));
        assert!(!recovers(&other_entry, &context()));

        // Another recipient, and another sender.
        let other_party = party(3);
        assert!(
            try_hybrid_note_decryption(
                &other_party.ivk,
                &action,
                &entry,
                &contribution,
                &context()
            )
            .is_none()
        );
        assert!(
            try_hybrid_output_recovery(&other_party.ovk, &action, &entry, &context()).is_none()
        );

        // Normal trial decryption and recovery.
        let domain = IronwoodDomain::for_action(&action);
        assert!(try_note_decryption(&domain, &to.ivk, &action).is_none());
        assert!(
            try_output_recovery_with_ovk(
                &domain,
                &from.ovk,
                &action,
                action.cv_net(),
                &action.encrypted_note().out_ciphertext
            )
            .is_none()
        );
    }

    /// A hybrid note encrypted for another action's commitment or ephemeral key does not
    /// open: the native checks apply after decryption.
    #[test]
    fn hybrid_notes_are_bound_to_their_action() {
        let (to, from) = (party(1), party(2));
        let contribution = HybridContribution::from_bytes(CONTRIBUTION);
        let entry = entry(ENTRY_FILL);
        let (action, _) = hybrid_action(&to, &from, 1, &entry, &contribution, &context());
        let (elsewhere, _) = hybrid_action(&to, &from, 2, &entry, &contribution, &context());

        let moved = |cmx: ExtractedNoteCommitment, epk_bytes: [u8; 32]| {
            let note = action.encrypted_note();
            Action::from_parts(
                *action.nullifier(),
                redpallas::VerificationKey::dummy(),
                cmx,
                TransmittedNoteCiphertext {
                    epk_bytes,
                    enc_ciphertext: note.enc_ciphertext,
                    out_ciphertext: note.out_ciphertext,
                },
                action.cv_net().clone(),
                (),
            )
            .unwrap()
        };
        let own_epk = action.encrypted_note().epk_bytes;
        for moved in [
            moved(*elsewhere.cmx(), own_epk),
            moved(*action.cmx(), elsewhere.encrypted_note().epk_bytes),
        ] {
            assert!(
                try_hybrid_note_decryption(&to.ivk, &moved, &entry, &contribution, &context())
                    .is_none()
            );
            assert!(try_hybrid_output_recovery(&from.ovk, &moved, &entry, &context()).is_none());
        }
    }
}
