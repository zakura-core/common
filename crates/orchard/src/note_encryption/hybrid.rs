//! Hybrid note encryption for Ironwood bundles of the v7 opaque payload variant; see the
//! [parent module](super#hybrid-encryption) for the derivation.
//!
//! The encryption is done here, with the public [`Domain`] methods and the AEAD of
//! normal note encryption, so that no public function of this crate or of
//! `zcash_note_encryption` encrypts or decrypts under a key the caller chooses. After
//! decryption, the note is checked with `zcash_note_encryption`'s own
//! [`check_note_validity`], the check normal trial decryption and recovery apply.

#[allow(unused_imports)]
use crate::backend::prelude::*;
use alloc::vec::Vec;
use core::fmt;

use blake2b_simd::Params;
use chacha20poly1305::{ChaCha20Poly1305, KeyInit, aead::AeadInOut};
use zcash_note_encryption::{
    Domain, ENC_CIPHERTEXT_SIZE, EphemeralKeyBytes, NOTE_PLAINTEXT_SIZE, NoteValidity,
    OUT_CIPHERTEXT_SIZE, OUT_PLAINTEXT_SIZE, OutPlaintextBytes, check_note_validity,
};
use zeroize::{Zeroize, ZeroizeOnDrop};

use super::IronwoodDomain;
#[cfg(test)]
use crate::keys::EphemeralSecretKey;
use crate::{
    Address, Note,
    action::Action,
    bundle::commitments::hash_ironwood_opaque_payload,
    keys::{OutgoingViewingKey, PreparedIncomingViewingKey, SharedSecret},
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
/// The size of a symmetric key: a note key, a native or hybrid outgoing cipher key.
const KEY_SIZE: usize = 32;
/// The size of the encoded transmission key that starts an outgoing plaintext.
const PK_D_SIZE: usize = OUT_PLAINTEXT_SIZE - KEY_SIZE;
/// The size of the authentication tag that ends each ciphertext.
const TAG_SIZE: usize = ENC_CIPHERTEXT_SIZE - NOTE_PLAINTEXT_SIZE;
/// The nonce of every note encryption: each key encrypts one plaintext.
const NONCE: [u8; 12] = [0; 12];
const _: () = assert!(OUT_CIPHERTEXT_SIZE - OUT_PLAINTEXT_SIZE == TAG_SIZE);

/// The size of a [`HybridContribution`].
pub const HYBRID_CONTRIBUTION_SIZE: usize = 32;

/// The longest [`HybridContext`], in bytes. A context is a short public label, such as
/// a protocol name and version, not a payload; the bound keeps it one.
pub const MAX_HYBRID_CONTEXT_LEN: usize = 255;

/// A payload scheme's 32-byte secret, bound into an output's hybrid note key.
///
/// The recipient must learn it (typically from the action's opaque payload) to decrypt
/// the note. Anyone who learns it and the recipient's incoming viewing key can decrypt
/// the note, so it must come from a secret only the sender and recipient share. It is
/// cleared from memory when dropped, and its bytes are never printed.
///
/// An all-zero contribution is almost certainly a bug in the scheme (an unset buffer or
/// a failed key agreement): it adds nothing a viewing key holder does not already know.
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

/// Public bytes a payload scheme binds into an output's hybrid keys, such as the name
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

/// A 32-byte symmetric key, cleared from memory when dropped.
pub(crate) struct Key([u8; KEY_SIZE]);

impl Key {
    #[cfg(test)]
    pub(crate) fn as_bytes(&self) -> &[u8; KEY_SIZE] {
        &self.0
    }
}

impl Drop for Key {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl ZeroizeOnDrop for Key {}

/// The public inputs that bind both hybrid keys of an output to its opaque payload and
/// context.
pub(crate) struct Binding {
    payload_hash: [u8; HASH_SIZE],
    context_hash: [u8; HASH_SIZE],
}

impl Binding {
    pub(crate) fn new(payload: &[u8], context: &HybridContext) -> Self {
        Self {
            payload_hash: hash_ironwood_opaque_payload(payload)
                .as_bytes()
                .try_into()
                .expect("the payload hash is 32 bytes"),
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

/// `KDF(sharedSecret, epk)`, the native note key.
fn native_key(shared_secret: SharedSecret, ephemeral_key: &EphemeralKeyBytes) -> Key {
    Key(
        IronwoodDomain::kdf(shared_secret, ephemeral_key).as_bytes()[..KEY_SIZE]
            .try_into()
            .expect("the Orchard KDF output is at least 32 bytes"),
    )
}

/// The native note key of the output that published `ephemeral_key`, as the holder of
/// `ivk` derives it, or `None` if the ephemeral key does not parse.
pub(crate) fn recipient_native_key(
    ivk: &PreparedIncomingViewingKey,
    ephemeral_key: &EphemeralKeyBytes,
) -> Option<Key> {
    let epk = IronwoodDomain::prepare_epk(IronwoodDomain::epk(ephemeral_key)?);
    Some(native_key(
        IronwoodDomain::ka_agree_dec(ivk, &epk),
        ephemeral_key,
    ))
}

/// The native outgoing cipher key `ock` of an output, as the holder of `ovk` derives it.
pub(crate) fn native_ock(
    ovk: &OutgoingViewingKey,
    cv_net: &ValueCommitment,
    cmx: &ExtractedNoteCommitment,
    ephemeral_key: &EphemeralKeyBytes,
) -> Key {
    Key(IronwoodDomain::derive_ock(ovk, cv_net, &cmx.to_bytes(), ephemeral_key).0)
}

/// The hybrid note key `K` of an output.
pub(crate) fn note_key(
    native_key: &Key,
    ephemeral_key: &EphemeralKeyBytes,
    contribution: &HybridContribution,
    cmx: &ExtractedNoteCommitment,
    binding: &Binding,
) -> Key {
    Key(hash(
        NOTE_KEY_PERSONALIZATION,
        &[
            &native_key.0,
            ephemeral_key.as_ref(),
            &contribution.0,
            &cmx.to_bytes(),
            &binding.payload_hash,
            &binding.context_hash,
        ],
    ))
}

/// The hybrid outgoing cipher key `ock'` of an output.
pub(crate) fn ock(ock: &Key, binding: &Binding) -> Key {
    Key(hash(
        OCK_PERSONALIZATION,
        &[&ock.0, &binding.payload_hash, &binding.context_hash],
    ))
}

/// Encrypts `plaintext` under `key` into `ciphertext`, which is `TAG_SIZE` bytes longer,
/// with the AEAD and nonce of normal note encryption.
#[cfg(test)]
fn seal(key: &Key, plaintext: &[u8], ciphertext: &mut [u8]) {
    debug_assert_eq!(ciphertext.len(), plaintext.len() + TAG_SIZE);
    let (body, tag) = ciphertext.split_at_mut(plaintext.len());
    body.copy_from_slice(plaintext);
    tag.copy_from_slice(
        &ChaCha20Poly1305::new_from_slice(&key.0)
            .expect("note encryption keys are 32 bytes")
            .encrypt_inout_detached((&NONCE).into(), &[], body.into())
            .expect("a note ciphertext is far below the AEAD's length limit"),
    );
}

/// Decrypts `ciphertext` under `key` into `plaintext`, which is `TAG_SIZE` bytes
/// shorter, or returns `None` if authentication fails.
fn open(key: &Key, ciphertext: &[u8], plaintext: &mut [u8]) -> Option<()> {
    debug_assert_eq!(ciphertext.len(), plaintext.len() + TAG_SIZE);
    let (body, tag) = ciphertext.split_at(plaintext.len());
    plaintext.copy_from_slice(body);
    ChaCha20Poly1305::new_from_slice(&key.0)
        .expect("note encryption keys are 32 bytes")
        .decrypt_inout_detached(
            (&NONCE).into(),
            &[],
            plaintext.into(),
            tag.try_into().expect("ciphertexts end with a 16-byte tag"),
        )
        .ok()
}

/// Encrypts `note` and `memo`, whose ephemeral secret key is `esk`, for an output that
/// publishes `ephemeral_key` and `cmx`, under its hybrid note key. Returns
/// `encCiphertext` and the key, which [`encrypt_outgoing`] needs.
#[cfg(test)]
pub(crate) fn encrypt_note(
    note: &Note,
    memo: &[u8; 512],
    esk: &EphemeralSecretKey,
    ephemeral_key: &EphemeralKeyBytes,
    cmx: &ExtractedNoteCommitment,
    contribution: &HybridContribution,
    binding: &Binding,
) -> ([u8; ENC_CIPHERTEXT_SIZE], Key) {
    let native = native_key(
        IronwoodDomain::ka_agree_enc(esk, &IronwoodDomain::get_pk_d(note)),
        ephemeral_key,
    );
    let key = note_key(&native, ephemeral_key, contribution, cmx, binding);
    let mut enc_ciphertext = [0; ENC_CIPHERTEXT_SIZE];
    seal(
        &key,
        &IronwoodDomain::note_plaintext_bytes(note, memo).0,
        &mut enc_ciphertext,
    );
    (enc_ciphertext, key)
}

/// Encrypts `pk_d ‖ key` for `recipient` under the hybrid outgoing cipher key of the
/// output that `ovk` sends, with value commitment `cv_net`, note commitment `cmx` and
/// ephemeral key `ephemeral_key`. Returns `outCiphertext`.
#[cfg(test)]
pub(crate) fn encrypt_outgoing(
    ovk: &OutgoingViewingKey,
    cv_net: &ValueCommitment,
    cmx: &ExtractedNoteCommitment,
    ephemeral_key: &EphemeralKeyBytes,
    recipient: &Address,
    key: &Key,
    binding: &Binding,
) -> [u8; OUT_CIPHERTEXT_SIZE] {
    let hybrid_ock = ock(&native_ock(ovk, cv_net, cmx, ephemeral_key), binding);
    let mut plaintext = [0; OUT_PLAINTEXT_SIZE];
    plaintext[..PK_D_SIZE].copy_from_slice(&recipient.pk_d().to_bytes());
    plaintext[PK_D_SIZE..].copy_from_slice(&key.0);
    let mut out_ciphertext = [0; OUT_CIPHERTEXT_SIZE];
    seal(&hybrid_ock, &plaintext, &mut out_ciphertext);
    plaintext.zeroize();
    out_ciphertext
}

/// Decrypts `action`'s `encCiphertext` under `key`.
fn open_note<T>(
    key: &Key,
    action: &Action<T>,
) -> Option<zcash_note_encryption::NotePlaintextBytes> {
    let mut plaintext = zcash_note_encryption::NotePlaintextBytes([0; NOTE_PLAINTEXT_SIZE]);
    open(
        key,
        &action.encrypted_note().enc_ciphertext,
        &mut plaintext.0,
    )?;
    Some(plaintext)
}

/// Checks that `note` matches `action`, as normal trial decryption and recovery do.
fn is_valid<T>(note: &Note, action: &Action<T>) -> bool {
    check_note_validity::<IronwoodDomain>(
        note,
        &EphemeralKeyBytes(action.encrypted_note().epk_bytes),
        &action.cmx().to_bytes(),
    ) == NoteValidity::Valid
}

/// Trial-decrypts `action`'s Ironwood note under its hybrid note key, as the holder of
/// `ivk` derives it from the action's opaque payload `payload` (as
/// [`OpaquePayloads::payload`](crate::bundle::opaque_payloads::OpaquePayloads::payload) returns it), the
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
    payload: &[u8],
    contribution: &HybridContribution,
    context: &HybridContext,
) -> Option<(Note, Address, [u8; 512])> {
    let ephemeral_key = EphemeralKeyBytes(action.encrypted_note().epk_bytes);
    let key = note_key(
        &recipient_native_key(ivk, &ephemeral_key)?,
        &ephemeral_key,
        contribution,
        action.cmx(),
        &Binding::new(payload, context),
    );
    let plaintext = open_note(&key, action)?;

    // As `zcash_note_encryption::try_note_decryption` does after decrypting.
    let domain = IronwoodDomain::for_action(action);
    let (note, to) = domain.parse_note_plaintext_without_memo_ivk(ivk, &plaintext.0)?;
    if !is_valid(&note, action) {
        return None;
    }
    let memo = domain.extract_memo(&plaintext);
    Some((note, to, memo))
}

/// Recovers `action`'s Ironwood note, sent with the outgoing viewing key `ovk`, from its
/// hybrid `outCiphertext`, given the action's opaque payload `payload` and the scheme's
/// `context`. The sender needs no contribution: the outgoing plaintext holds the hybrid
/// note key.
///
/// After decryption the note must re-derive the action's note commitment and ephemeral
/// key. Returns the note, its recipient and its memo, or `None` if the payload or context
/// differs from the sender's or a check fails. Success does not prove that the
/// recipient can open the note (see the [module documentation](super#hybrid-encryption)).
pub fn try_hybrid_output_recovery<T>(
    ovk: &OutgoingViewingKey,
    action: &Action<T>,
    payload: &[u8],
    context: &HybridContext,
) -> Option<(Note, Address, [u8; 512])> {
    let ephemeral_key = EphemeralKeyBytes(action.encrypted_note().epk_bytes);
    let hybrid_ock = ock(
        &native_ock(ovk, action.cv_net(), action.cmx(), &ephemeral_key),
        &Binding::new(payload, context),
    );
    let mut out_plaintext = OutPlaintextBytes([0; OUT_PLAINTEXT_SIZE]);
    let opened = open(
        &hybrid_ock,
        &action.encrypted_note().out_ciphertext,
        &mut out_plaintext.0,
    );
    let pk_d = opened.and_then(|()| IronwoodDomain::extract_pk_d(&out_plaintext));
    let key = Key(out_plaintext.0[PK_D_SIZE..]
        .try_into()
        .expect("an outgoing plaintext ends with a note key"));
    out_plaintext.0.zeroize();
    let pk_d = pk_d?;
    let plaintext = open_note(&key, action)?;

    // As `zcash_note_encryption::try_output_recovery_with_pkd_esk` does after
    // decrypting, without the `esk` comparison: the outgoing plaintext holds no `esk`.
    let domain = IronwoodDomain::for_action(action);
    let (note, to) = domain.parse_note_plaintext_without_memo_ovk(&pk_d, &plaintext)?;
    let memo = domain.extract_memo(&plaintext);
    if !is_valid(&note, action) {
        return None;
    }
    Some((note, to, memo))
}

#[cfg(test)]
mod tests {
    #[allow(unused_imports)]
    use crate::backend::prelude::*;
    use alloc::{vec, vec::Vec};

    use rand::{SeedableRng, rngs::StdRng};
    use zcash_note_encryption::{
        Domain, ENC_CIPHERTEXT_SIZE, EphemeralKeyBytes, OUT_CIPHERTEXT_SIZE, try_note_decryption,
        try_output_recovery_with_ovk,
    };

    use super::{
        Binding, HYBRID_CONTRIBUTION_SIZE, HybridContext, HybridContextTooLong, HybridContribution,
        KEY_SIZE, Key, MAX_HYBRID_CONTEXT_LEN, encrypt_note, encrypt_outgoing, native_key,
        note_key, ock, recipient_native_key, seal, try_hybrid_note_decryption,
        try_hybrid_output_recovery,
    };
    use crate::{
        Address, Note,
        action::Action,
        keys::{
            FullViewingKey, OutgoingViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey,
        },
        note::{ExtractedNoteCommitment, NoteVersion, Nullifier, Rho, TransmittedNoteCiphertext},
        note_encryption::{IronwoodDomain, OrchardDomain},
        primitives::redpallas,
        value::{NoteValue, ValueCommitTrapdoor, ValueCommitment, ValueSum},
    };

    // Known-answer inputs: each a distinct fill byte, so that a swapped input changes the
    // answer.
    /// The native note key of the known answers.
    const KAT_NATIVE_KEY: [u8; KEY_SIZE] = [0x01; KEY_SIZE];
    /// The ephemeral key of the known answers.
    const KAT_EPHEMERAL_KEY: [u8; 32] = [0x02; 32];
    /// The contribution of the known answers.
    const KAT_CONTRIBUTION: [u8; HYBRID_CONTRIBUTION_SIZE] = [0x03; HYBRID_CONTRIBUTION_SIZE];
    /// The note commitment of the known answers (a canonical Pallas base field element).
    const KAT_CMX: [u8; 32] = [0x04; 32];
    /// The opaque payload of the known answers.
    const KAT_ENTRY: [u8; 3] = [0x05; 3];
    /// The context of the known answers.
    const KAT_CONTEXT: [u8; 2] = [0x06; 2];
    /// The native outgoing cipher key of the known answers.
    const KAT_OCK: [u8; KEY_SIZE] = [0x07; KEY_SIZE];
    /// `H("ZTxIdIrnPaylLeaf", KAT_ENTRY)`.
    const KAT_ENTRY_HASH: &str = "8441c36025a51e164bfed372d960a1907fa74df442be528e7389d6ab38a10bb6";
    /// `H("ZcashIwDlvHybCtx", KAT_CONTEXT)`.
    const KAT_CONTEXT_HASH: &str =
        "18fc7ebf4068117970f42b8dc62d09697e30b4a1d9f1b591730f66117e760a77";
    /// `H("ZcashIwDlvHybCtx", "")`, the hash of the empty context.
    const EMPTY_CONTEXT_HASH: &str =
        "59f35fdc8c34b508180659ab8df34b9f68b8e0ea63284f0a1b8cc6651f6ccb35";
    /// The hybrid note key `K` of the known-answer inputs.
    const KAT_NOTE_KEY: &str = "e94803f835003591f5087a2dd61c6e2abae806c6cb7450921ed81e6aa72b6b20";
    /// The hybrid outgoing cipher key `ock'` of the known-answer inputs.
    const KAT_HYBRID_OCK: &str = "96a188b70e4283d82625d961211a85a60233a78a96368cb3fd0688846a5f908e";

    /// The value of every test note.
    const VALUE: u64 = 5;
    /// The test contribution.
    const CONTRIBUTION: [u8; HYBRID_CONTRIBUTION_SIZE] = [0x33; HYBRID_CONTRIBUTION_SIZE];
    /// The test opaque payload's length.
    const PAYLOAD_LEN: usize = 48;
    /// The test opaque payload's fill byte.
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
        assert_eq!(hex::encode(binding.payload_hash), KAT_ENTRY_HASH);
        assert_eq!(hex::encode(binding.context_hash), KAT_CONTEXT_HASH);
        assert_eq!(
            hex::encode(Binding::new(&KAT_ENTRY, &HybridContext::default()).context_hash),
            EMPTY_CONTEXT_HASH
        );

        let key = note_key(
            &Key(KAT_NATIVE_KEY),
            &EphemeralKeyBytes(KAT_EPHEMERAL_KEY),
            &HybridContribution::from_bytes(KAT_CONTRIBUTION),
            &ExtractedNoteCommitment::from_bytes(&KAT_CMX).unwrap(),
            &binding,
        );
        assert_eq!(hex::encode(key.as_bytes()), KAT_NOTE_KEY);
        assert_eq!(
            hex::encode(ock(&Key(KAT_OCK), &binding).as_bytes()),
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

    /// A contribution and a derived key are cleared when dropped, and a contribution is
    /// never printed.
    #[test]
    fn secrets_are_cleared_and_not_printed() {
        fn assert_cleanup<T: zeroize::ZeroizeOnDrop>() {}
        assert_cleanup::<HybridContribution>();
        assert_cleanup::<Key>();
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
            address: fvk.address(
                crate::keys::Diversifier::from_bytes(Default::default()),
                Scope::External,
            ),
        }
    }

    fn payload(fill: u8) -> Vec<u8> {
        vec![fill; PAYLOAD_LEN]
    }

    fn context() -> HybridContext {
        HybridContext::new(CONTEXT.to_vec()).unwrap()
    }

    fn contribution() -> HybridContribution {
        HybridContribution::from_bytes(CONTRIBUTION)
    }

    fn binding() -> Binding {
        Binding::new(&payload(ENTRY_FILL), &context())
    }

    /// A note of `version` to `to`, with what an action publishing it needs.
    struct Sent {
        nf_old: Nullifier,
        note: Note,
        ephemeral_key: EphemeralKeyBytes,
        cmx: ExtractedNoteCommitment,
        cv_net: ValueCommitment,
    }

    fn send(to: &Address, version: NoteVersion, seed: u8) -> Sent {
        let mut rng = StdRng::from_seed([seed; 32]);
        let nf_old = Nullifier::dummy(&mut rng);
        let note = Note::new(
            *to,
            NoteValue::from_raw(VALUE),
            Rho::from_nf_old(nf_old),
            version,
            &mut rng,
        );
        let esk = IronwoodDomain::derive_esk(&note).unwrap();
        Sent {
            nf_old,
            note,
            ephemeral_key: IronwoodDomain::epk_bytes(&IronwoodDomain::ka_derive_public(
                &note, &esk,
            )),
            cmx: ExtractedNoteCommitment::from(note.commitment()),
            cv_net: ValueCommitment::derive(
                ValueSum::from_raw(i64::try_from(VALUE).unwrap()),
                ValueCommitTrapdoor::zero(),
            ),
        }
    }

    /// An action spending `sent.nf_old` that publishes `ephemeral_key`, `cmx` and the
    /// ciphertexts.
    fn action(
        sent: &Sent,
        ephemeral_key: &EphemeralKeyBytes,
        cmx: ExtractedNoteCommitment,
        enc_ciphertext: [u8; ENC_CIPHERTEXT_SIZE],
        out_ciphertext: [u8; OUT_CIPHERTEXT_SIZE],
    ) -> Action<()> {
        Action::from_parts(
            sent.nf_old,
            redpallas::VerificationKey::dummy(),
            cmx,
            TransmittedNoteCiphertext {
                epk_bytes: ephemeral_key.0,
                enc_ciphertext,
                out_ciphertext,
            },
            sent.cv_net.clone(),
            (),
        )
        .unwrap()
    }

    /// An action sending `sent` from `from` under the hybrid keys of `binding`, with
    /// [`contribution`], as the builder makes it; `from` without an outgoing viewing key
    /// gets a random `outCiphertext`.
    fn hybrid_action(sent: &Sent, from: Option<&Party>, binding: &Binding) -> Action<()> {
        let esk = IronwoodDomain::derive_esk(&sent.note).unwrap();
        let (enc_ciphertext, key) = encrypt_note(
            &sent.note,
            &MEMO,
            &esk,
            &sent.ephemeral_key,
            &sent.cmx,
            &contribution(),
            binding,
        );
        let out_ciphertext = match from {
            Some(from) => encrypt_outgoing(
                &from.ovk,
                &sent.cv_net,
                &sent.cmx,
                &sent.ephemeral_key,
                &sent.note.recipient(),
                &key,
                binding,
            ),
            None => [0x99; OUT_CIPHERTEXT_SIZE],
        };
        action(
            sent,
            &sent.ephemeral_key,
            sent.cmx,
            enc_ciphertext,
            out_ciphertext,
        )
    }

    /// The recipient decrypts a hybrid note with the sender's payload, contribution and
    /// context, and the sender recovers it with the payload and context alone; any other
    /// input, or the native decryption and recovery, fails.
    #[test]
    fn hybrid_notes_open_only_with_the_senders_inputs() {
        let (to, from) = (party(1), party(2));
        let sent = send(&to.address, NoteVersion::V3, 1);
        let action = hybrid_action(&sent, Some(&from), &binding());
        let payload = payload(ENTRY_FILL);

        let opens = |payload: &[u8], contribution: &HybridContribution, context: &HybridContext| {
            try_hybrid_note_decryption(&to.ivk, &action, payload, contribution, context).is_some()
        };
        let recovers = |payload: &[u8], context: &HybridContext| {
            try_hybrid_output_recovery(&from.ovk, &action, payload, context).is_some()
        };

        let decrypted =
            try_hybrid_note_decryption(&to.ivk, &action, &payload, &contribution(), &context());
        assert_eq!(decrypted, Some((sent.note, to.address, MEMO)));
        let recovered = try_hybrid_output_recovery(&from.ovk, &action, &payload, &context());
        assert_eq!(recovered, Some((sent.note, to.address, MEMO)));

        // Another contribution.
        let mut other = CONTRIBUTION;
        other[0] ^= 1;
        assert!(!opens(
            &payload,
            &HybridContribution::from_bytes(other),
            &context()
        ));

        // Another context, including the empty one.
        let other_context = HybridContext::new(b"test scheme v2".to_vec()).unwrap();
        assert!(!opens(&payload, &contribution(), &other_context));
        assert!(!opens(&payload, &contribution(), &HybridContext::default()));
        assert!(!recovers(&payload, &other_context));

        // A modified payload.
        let mut modified = payload.clone();
        modified[PAYLOAD_LEN - 1] ^= 1;
        assert!(!opens(&modified, &contribution(), &context()));
        assert!(!recovers(&modified, &context()));

        // Another action's payload.
        let other_entry = self::payload(ENTRY_FILL ^ 1);
        assert!(!opens(&other_entry, &contribution(), &context()));
        assert!(!recovers(&other_entry, &context()));

        // Another recipient, and another sender.
        let other_party = party(3);
        assert!(
            try_hybrid_note_decryption(
                &other_party.ivk,
                &action,
                &payload,
                &contribution(),
                &context()
            )
            .is_none()
        );
        assert!(
            try_hybrid_output_recovery(&other_party.ovk, &action, &payload, &context()).is_none()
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

    /// Changing any byte of either ciphertext defeats decryption and recovery.
    #[test]
    fn tampered_ciphertexts_fail() {
        let (to, from) = (party(1), party(2));
        let sent = send(&to.address, NoteVersion::V3, 1);
        let valid = hybrid_action(&sent, Some(&from), &binding());
        let note = valid.encrypted_note();
        let payload = payload(ENTRY_FILL);

        for position in [0, ENC_CIPHERTEXT_SIZE - 1] {
            let mut enc_ciphertext = note.enc_ciphertext;
            enc_ciphertext[position] ^= 1;
            let tampered = action(
                &sent,
                &sent.ephemeral_key,
                sent.cmx,
                enc_ciphertext,
                note.out_ciphertext,
            );
            assert!(
                try_hybrid_note_decryption(
                    &to.ivk,
                    &tampered,
                    &payload,
                    &contribution(),
                    &context()
                )
                .is_none()
            );
            assert!(
                try_hybrid_output_recovery(&from.ovk, &tampered, &payload, &context()).is_none()
            );
        }
        for position in [0, OUT_CIPHERTEXT_SIZE - 1] {
            let mut out_ciphertext = note.out_ciphertext;
            out_ciphertext[position] ^= 1;
            let tampered = action(
                &sent,
                &sent.ephemeral_key,
                sent.cmx,
                note.enc_ciphertext,
                out_ciphertext,
            );
            assert!(
                try_hybrid_output_recovery(&from.ovk, &tampered, &payload, &context()).is_none()
            );
        }
    }

    /// An output sent without an outgoing viewing key has a random `outCiphertext`, from
    /// which nothing is recovered; its recipient still opens it.
    #[test]
    fn outputs_without_an_outgoing_viewing_key_are_not_recovered() {
        let (to, from) = (party(1), party(2));
        let sent = send(&to.address, NoteVersion::V3, 1);
        let action = hybrid_action(&sent, None, &binding());
        let payload = payload(ENTRY_FILL);
        assert!(try_hybrid_output_recovery(&from.ovk, &action, &payload, &context()).is_none());
        assert!(
            try_hybrid_note_decryption(&to.ivk, &action, &payload, &contribution(), &context())
                .is_some()
        );
    }

    /// An Orchard note (lead byte `0x02`) encrypted under the hybrid keys does not open:
    /// hybrid encryption is for Ironwood notes only.
    #[test]
    fn orchard_notes_do_not_open() {
        let (to, from) = (party(1), party(2));
        let sent = send(&to.address, NoteVersion::V2, 1);
        let hybrid = hybrid_action(&sent, Some(&from), &binding());
        let payload = payload(ENTRY_FILL);
        assert!(
            try_hybrid_note_decryption(&to.ivk, &hybrid, &payload, &contribution(), &context())
                .is_none()
        );
        assert!(try_hybrid_output_recovery(&from.ovk, &hybrid, &payload, &context()).is_none());
        // The same Orchard note encrypted natively opens in the Orchard domain, so only
        // the note's pool refuses it.
        let esk = OrchardDomain::derive_esk(&sent.note).unwrap();
        let native = native_key(
            OrchardDomain::ka_agree_enc(&esk, &OrchardDomain::get_pk_d(&sent.note)),
            &sent.ephemeral_key,
        );
        let mut enc_ciphertext = [0; ENC_CIPHERTEXT_SIZE];
        seal(
            &native,
            &OrchardDomain::note_plaintext_bytes(&sent.note, &MEMO).0,
            &mut enc_ciphertext,
        );
        let native_action = action(
            &sent,
            &sent.ephemeral_key,
            sent.cmx,
            enc_ciphertext,
            [0; OUT_CIPHERTEXT_SIZE],
        );
        assert!(
            try_note_decryption(
                &OrchardDomain::for_action(&native_action),
                &to.ivk,
                &native_action
            )
            .is_some()
        );
    }

    /// The checks after decryption reject exactly what normal trial decryption rejects:
    /// a note whose commitment, ephemeral key or address does not match the action, each
    /// encrypted under the key the recipient derives for that action so that only the
    /// checks can refuse it.
    #[test]
    fn checks_after_decryption_match_normal_trial_decryption() {
        let (to, other) = (party(1), party(2));
        let sent = send(&to.address, NoteVersion::V3, 1);
        let elsewhere = send(&to.address, NoteVersion::V3, 2);
        let misaddressed = send(&other.address, NoteVersion::V3, 3);
        let payload = payload(ENTRY_FILL);

        // The note, and the ephemeral key and commitment the action publishes.
        let cases = [
            (
                "matching",
                &sent,
                sent.ephemeral_key.clone(),
                sent.cmx,
                true,
            ),
            (
                "another commitment",
                &sent,
                sent.ephemeral_key.clone(),
                elsewhere.cmx,
                false,
            ),
            (
                "another ephemeral key",
                &sent,
                elsewhere.ephemeral_key.clone(),
                sent.cmx,
                false,
            ),
            (
                "another address",
                &misaddressed,
                misaddressed.ephemeral_key.clone(),
                misaddressed.cmx,
                false,
            ),
        ];
        for (case, sent, ephemeral_key, cmx, valid) in cases {
            let native = recipient_native_key(&to.ivk, &ephemeral_key).unwrap();
            let plaintext = IronwoodDomain::note_plaintext_bytes(&sent.note, &MEMO);
            let encrypted = |key: &Key| {
                let mut enc_ciphertext = [0; ENC_CIPHERTEXT_SIZE];
                seal(key, &plaintext.0, &mut enc_ciphertext);
                action(
                    sent,
                    &ephemeral_key,
                    cmx,
                    enc_ciphertext,
                    [0; OUT_CIPHERTEXT_SIZE],
                )
            };

            let native_action = encrypted(&native);
            let native_opens = try_note_decryption(
                &IronwoodDomain::for_action(&native_action),
                &to.ivk,
                &native_action,
            )
            .is_some();

            let hybrid_key = note_key(&native, &ephemeral_key, &contribution(), &cmx, &binding());
            let hybrid_opens = try_hybrid_note_decryption(
                &to.ivk,
                &encrypted(&hybrid_key),
                &payload,
                &contribution(),
                &context(),
            )
            .is_some();

            assert_eq!(native_opens, valid, "{case}: normal trial decryption");
            assert_eq!(hybrid_opens, valid, "{case}: hybrid decryption");
        }
    }
}
