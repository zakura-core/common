//! The encryption of an output's note, with an ML-KEM ciphertext and a tag in its payload.
use super::{
    kemeleon,
    tags::{Tag, split},
};
use crate::hybrid::{PQHybridIronwood, blake2b};
use chacha20::{
    ChaCha20,
    cipher::{KeyIvInit, StreamCipher, StreamCipherSeek},
};
use chacha20poly1305::{ChaCha20Poly1305, KeyInit, aead::AeadInOut};
use core::cell::OnceCell;
use libcrux_ml_kem::mlkem1024::{self, MlKem1024KeyPair};
use orchard::{
    bundle::{commitments::hash_ironwood_opaque_payload, opaque_payloads::OpaquePayload},
    note::ExtractedNoteCommitment,
    note_encryption::IronwoodDomain,
};
use orchard::{
    keys::{OutgoingViewingKey, PreparedIncomingViewingKey},
    note::{NoteVersion, Rho},
    note_encryption::JoinSplitOutput,
};
use rand::CryptoRng;
use rand::RngExt;
use zcash_note_encryption::{
    Domain, EphemeralKeyBytes, NotePlaintextBytes, OUT_CIPHERTEXT_SIZE, OutPlaintextBytes,
};

/// What the keys of this format are for.
const CONTEXT: &[u8] = b"ironwood-joinsplit-hybrid-mlkem1024-kemeleon-poc1";
/// Each key encrypts one plaintext, as in note encryption.
const NONCE: [u8; 12] = [0; 12];

pub type Memo = [u8; 512];
pub type NoteKey = [u8; 32];

/// A note with its memo and the key that encrypts both.
pub type Opened = (orchard::Note, Memo, NoteKey);

fn seal<const C: usize>(key: &[u8; 32], plaintext: &[u8]) -> [u8; C] {
    let mut ciphertext = [0; C];
    let (body, tag) = ciphertext.split_at_mut(plaintext.len());
    body.copy_from_slice(plaintext);
    let made = ChaCha20Poly1305::new(key.into())
        .encrypt_inout_detached((&NONCE).into(), &[], body.into())
        .expect("a note is short");
    tag.copy_from_slice(&made);
    ciphertext
}

fn open<const P: usize>(key: &[u8; 32], ciphertext: &[u8]) -> Option<[u8; P]> {
    let (body, tag) = ciphertext.split_first_chunk::<P>()?;
    let mut plaintext = *body;
    let buffer = plaintext.as_mut_slice().into();
    ChaCha20Poly1305::new(key.into())
        .decrypt_inout_detached((&NONCE).into(), &[], buffer, tag.try_into().ok()?)
        .ok()?;
    Some(plaintext)
}

fn context_hash() -> [u8; 32] {
    blake2b(b"ZcashIwDlvHybCtx", &[CONTEXT])
}

/// The public fields that the keys of an output depend on.
struct Fields {
    pub cmx: ExtractedNoteCommitment,
    pub epk: [u8; 32],
    pub payload_hash: [u8; 32],
}

impl Fields {
    fn new(cmx: ExtractedNoteCommitment, epk: &EphemeralKeyBytes, payload: &OpaquePayload) -> Self {
        let payload_hash = hash_ironwood_opaque_payload(payload);
        Self {
            cmx,
            epk: epk.0,
            payload_hash: *payload_hash.as_bytes(),
        }
    }

    /// The key of the note takes both secrets, and all of the payload.
    pub fn note_key(&self, native: &[u8; 32], ss: &[u8; 32]) -> NoteKey {
        let parts: [&[u8]; 6] = [
            native,
            &self.epk,
            ss,
            &self.cmx.to_bytes(),
            &self.payload_hash,
            &context_hash(),
        ];
        blake2b(b"ZcashIwDlvHybKDF", &parts)
    }

    pub fn outgoing_key(&self, ovk: &OutgoingViewingKey, rho: &[u8; 32]) -> [u8; 32] {
        let parts: [&[u8]; 4] = [ovk.as_ref(), rho, &self.cmx.to_bytes(), &self.epk];
        let ock: [u8; 32] = blake2b(b"Zcash_IrnJSplOck", &parts);
        blake2b(
            b"ZcashIwDlvHybOck",
            &[&ock, &self.payload_hash, &context_hash()],
        )
    }

    /// Whether `note` is the one that the output commits to, encrypted with the randomness it
    /// must be encrypted with.
    fn is_of(&self, note: &orchard::Note) -> bool {
        let epk = IronwoodDomain::derive_esk(note)
            .map(|esk| IronwoodDomain::epk_bytes(&IronwoodDomain::ka_derive_public(note, &esk)));
        IronwoodDomain::cmstar(note) == self.cmx && epk.is_some_and(|epk| epk.0 == self.epk)
    }
}

/// The ECDH secret with `epk`, hashed as ordinary note encryption does.
fn native_key(
    secret: <IronwoodDomain as Domain>::SharedSecret,
    epk: &EphemeralKeyBytes,
) -> [u8; 32] {
    let key = IronwoodDomain::kdf(secret, epk);
    key.as_bytes().try_into().expect("a key has 32 bytes")
}

/// Why an output could not be encrypted for hybrid Ironwood delivery.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncryptionError {
    /// Only V3 notes can be opened by the Ironwood domain.
    UnsupportedNoteVersion,
    /// The note and the hybrid receiver have different Ironwood recipients.
    RecipientMismatch,
    /// The note did not yield an ephemeral secret key.
    MissingEphemeralKey,
    /// The encoded ciphertext and tag did not fit the payload.
    InvalidPayload,
    /// No compact encoding succeeded within the retry budget.
    EncodingExhausted,
}

impl core::fmt::Display for EncryptionError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::UnsupportedNoteVersion => "Hybrid Ironwood delivery requires a V3 note",
            Self::RecipientMismatch => "The note recipient differs from the hybrid receiver",
            Self::MissingEphemeralKey => "The note has no ephemeral key",
            Self::EncodingExhausted => "Compact encoding exhausted its retry budget",
            Self::InvalidPayload => "The hybrid payload has the wrong length",
        })
    }
}

impl core::error::Error for EncryptionError {}

/// Encrypts `note` to the holder of both keys of `to`, using `tag` only for PIR opt-in.
/// Rejects any note other than a V3 note for this receiver before encapsulation.
pub fn encrypt(
    note: &orchard::Note,
    memo: &Memo,
    to: &PQHybridIronwood,
    ovk: &OutgoingViewingKey,
    tag: Tag,
    rng: &mut impl CryptoRng,
) -> Result<(JoinSplitOutput, OpaquePayload, NoteKey), EncryptionError> {
    if note.version() != NoteVersion::V3 {
        return Err(EncryptionError::UnsupportedNoteVersion);
    }
    if note.recipient() != *to.ironwood() {
        return Err(EncryptionError::RecipientMismatch);
    }
    let esk = IronwoodDomain::derive_esk(note).ok_or(EncryptionError::MissingEphemeralKey)?;
    let epk = IronwoodDomain::epk_bytes(&IronwoodDomain::ka_derive_public(note, &esk));
    let agreed = IronwoodDomain::ka_agree_enc(&esk, &IronwoodDomain::get_pk_d(note));

    // Discard both results of a rejected encapsulation. A retry needs fresh coins.
    let (mut payload, ss) = (0..64)
        .find_map(|_| {
            let (ct, ss) = mlkem1024::encapsulate(&(*to.encapsulation_key()).into(), rng.random());
            kemeleon::encode_compact(ct.as_slice(), rng).map(|encoded| (encoded.to_vec(), ss))
        })
        .ok_or(EncryptionError::EncodingExhausted)?;
    payload.extend(if to.pir_discovery() {
        tag
    } else {
        rng.random::<Tag>()
    });
    let payload =
        OpaquePayload::from_bytes(payload).map_err(|_| EncryptionError::InvalidPayload)?;

    let fields = Fields::new(note.commitment().into(), &epk, &payload);
    let note_key = fields.note_key(&native_key(agreed, &epk), &ss);
    let mut outgoing = [0; 64];
    outgoing[..32].copy_from_slice(&note.recipient().to_raw_address_bytes()[11..]);
    outgoing[32..].copy_from_slice(&note_key);
    let plaintext = IronwoodDomain::note_plaintext_bytes(note, memo);
    let out_ciphertext: [u8; OUT_CIPHERTEXT_SIZE] =
        seal(&fields.outgoing_key(ovk, &note.rho().to_bytes()), &outgoing);
    let output = JoinSplitOutput::from_parts(
        fields.cmx,
        epk,
        seal(&note_key, &plaintext.0),
        out_ciphertext,
    );
    Ok((output, payload, note_key))
}

/// An Ironwood output prefix, prepared once for all watched addresses.
/// The commitment and ephemeral key bind the note independently of the memo.
pub struct CompactCandidate<'a> {
    rho: Rho,
    payload: &'a OpaquePayload,
    fields: Fields,
    ciphertext: OnceCell<[u8; kemeleon::RAW_LEN]>,
}

impl<'a> CompactCandidate<'a> {
    /// Use the nullifier paired with this output as its rho.
    pub fn new(
        cmx: ExtractedNoteCommitment,
        epk: &EphemeralKeyBytes,
        rho: Rho,
        payload: &'a OpaquePayload,
    ) -> Self {
        Self {
            fields: Fields::new(cmx, epk, payload),
            rho,
            payload,
            ciphertext: OnceCell::new(),
        }
    }

    fn note_key(
        &self,
        ivk: &PreparedIncomingViewingKey,
        kem: &MlKem1024KeyPair,
    ) -> Option<NoteKey> {
        let encoded = split(self.payload).0;
        let ciphertext = *(self.ciphertext).get_or_init(|| kemeleon::decode_compact(encoded));
        let ss = mlkem1024::decapsulate(kem.private_key(), &ciphertext.into());
        let epk = EphemeralKeyBytes(self.fields.epk);
        let point = IronwoodDomain::prepare_epk(IronwoodDomain::epk(&epk)?);
        let native = native_key(IronwoodDomain::ka_agree_dec(ivk, &point), &epk);
        Some(self.fields.note_key(&native, &ss))
    }

    /// Reconstructs the note and checks its recipient, commitment and ephemeral key.
    ///
    /// This checks only the encrypted note prefix. It does not authenticate the
    /// memo or the complete ciphertext. Use [`Candidate::receive`] for those.
    pub fn trial_decrypt(
        &self,
        prefix: &[u8; zcash_note_encryption::COMPACT_NOTE_SIZE],
        ivk: &PreparedIncomingViewingKey,
        kem: &MlKem1024KeyPair,
        to: &orchard::Address,
    ) -> Option<orchard::Note> {
        Some(self.trial_decrypt_with_key(prefix, ivk, kem, to)?.0)
    }

    /// Does the same as [`Self::trial_decrypt`], and also returns the key of the note, from
    /// which the recipient of a first payment derives the secret of its channel.
    ///
    /// The key is as trustworthy as the note. It is derived from the whole payload, the
    /// commitment and the ephemeral key, so after a change to any of them it no longer decrypts
    /// the prefix to a note with this commitment.
    pub fn trial_decrypt_with_key(
        &self,
        prefix: &[u8; zcash_note_encryption::COMPACT_NOTE_SIZE],
        ivk: &PreparedIncomingViewingKey,
        kem: &MlKem1024KeyPair,
        to: &orchard::Address,
    ) -> Option<(orchard::Note, NoteKey)> {
        let key = self.note_key(ivk, kem)?;
        let mut plaintext = *prefix;
        // Note encryption reserves block zero for the Poly1305 key.
        let mut cipher = ChaCha20::new((&key).into(), (&NONCE).into());
        cipher.seek(64);
        cipher.apply_keystream(&mut plaintext);
        let (note, _) = IronwoodDomain::for_rho(self.rho)
            .parse_note_plaintext_without_memo_ivk(ivk, &plaintext)?;
        (note.recipient() == *to && self.fields.is_of(&note)).then_some((note, key))
    }
}

/// An output of a transaction, to try with several keys.
pub struct Candidate<'a> {
    output: &'a JoinSplitOutput,
    compact: CompactCandidate<'a>,
}

impl<'a> Candidate<'a> {
    /// Prepare one output for attempts with multiple viewing keys.
    pub fn new(output: &'a JoinSplitOutput, rho: Rho, payload: &'a OpaquePayload) -> Self {
        Self {
            compact: CompactCandidate::new(*output.cmx(), &output.ephemeral_key(), rho, payload),
            output,
        }
    }

    pub fn cmx(&self) -> [u8; 32] {
        self.compact.fields.cmx.to_bytes()
    }

    pub fn tag(&self) -> Tag {
        split(self.compact.payload).1
    }

    /// Reads the note with the keys of the address `to`, if it was sent there.
    pub fn receive(
        &self,
        ivk: &PreparedIncomingViewingKey,
        kem: &MlKem1024KeyPair,
        to: &orchard::Address,
    ) -> Option<Opened> {
        let key = self.compact.note_key(ivk, kem)?;
        let plaintext = NotePlaintextBytes(open(&key, self.output.enc_ciphertext())?);
        let domain = IronwoodDomain::for_rho(self.compact.rho);
        let (note, _) = domain.parse_note_plaintext_without_memo_ivk(ivk, &plaintext.0)?;
        // Someone who knows two addresses could mix their keys to learn if one wallet has both.
        (note.recipient() == *to && self.compact.fields.is_of(&note))
            .then(|| (note, domain.extract_memo(&plaintext), key))
    }

    /// Reads the note as the holder of `ovk`, who sent it.
    pub fn recover(&self, ovk: &OutgoingViewingKey) -> Option<Opened> {
        let key = (self.compact.fields).outgoing_key(ovk, &self.compact.rho.to_bytes());
        let outgoing = OutPlaintextBytes(open(&key, self.output.out_ciphertext())?);
        let to = IronwoodDomain::extract_pk_d(&outgoing)?;
        let key: NoteKey = outgoing.0[32..].try_into().ok()?;
        let plaintext = NotePlaintextBytes(open(&key, self.output.enc_ciphertext())?);
        let domain = IronwoodDomain::for_rho(self.compact.rho);
        let (note, _) = domain.parse_note_plaintext_without_memo_ovk(&to, &plaintext)?;
        (self.compact.fields.is_of(&note)).then(|| (note, domain.extract_memo(&plaintext), key))
    }
}

/// Reproduce the intermediate key used in interoperability vectors.
#[cfg(any(test, feature = "test-dependencies"))]
pub fn test_outgoing_key(
    output: &JoinSplitOutput,
    payload: &OpaquePayload,
    ovk: &OutgoingViewingKey,
    rho: &[u8; 32],
) -> [u8; 32] {
    Fields::new(*output.cmx(), &output.ephemeral_key(), payload).outgoing_key(ovk, rho)
}
