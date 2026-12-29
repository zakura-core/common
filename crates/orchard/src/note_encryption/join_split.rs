//! The encryption of an IronwoodJoinSplit's outputs.
//!
//! A note is encrypted with ECDH as in an Ironwood Action, so [`IronwoodDomain`] decrypts
//! it. A JoinSplit differs from an Action in two ways.
//!
//! It has no value commitment, so the key that lets the sender recover an output comes
//! from the output's `rho` instead:
//!
//! ```text
//! ock = BLAKE2b-256("Zcash_IrnJSplOck", ovk || rho || cmx || ephemeralKey)
//! ```
//!
//! Every output also has an [`OpaquePayload`], which a later wallet can use to encrypt to
//! a post-quantum key as well. Until then it holds uniformly random bytes, so that outputs
//! made today look like later ones. That only works if later payloads look random in full,
//! their discovery data and padding included. A raw ML-KEM ciphertext does not: compression
//! biases its coefficients, so a wallet must encode it first, for example with Kemeleon.
//! The note itself still relies on ECDH.
//!
//! [`OpaquePayload`]: crate::bundle::opaque_payloads::OpaquePayload

use alloc::vec;
use core::fmt;

use blake2b_simd::Params;
use rand::{CryptoRng, Rng};
use zcash_note_encryption::{
    Domain, ENC_CIPHERTEXT_SIZE, EphemeralKeyBytes, OUT_CIPHERTEXT_SIZE, OutgoingCipherKey,
    ShieldedOutput, try_output_recovery_with_ock,
};

use super::{DomainPolicy, IronwoodDomain, IronwoodNoteEncryption, NoteEncryptionDomain};
use crate::{
    Address, Note, NoteVersion,
    builder::BuildError,
    bundle::opaque_payloads::{OPAQUE_PAYLOAD_LEN, OpaquePayload},
    keys::OutgoingViewingKey,
    note::{ExtractedNoteCommitment, Rho},
};

const PRF_OCK_JOIN_SPLIT_PERSONALIZATION: &[u8; 16] = b"Zcash_IrnJSplOck";

/// The key that encrypts `outCiphertext` for the holder of `ovk`.
fn prf_ock_join_split(
    ovk: &OutgoingViewingKey,
    rho: &Rho,
    cmx: &ExtractedNoteCommitment,
    ephemeral_key: &EphemeralKeyBytes,
) -> OutgoingCipherKey {
    OutgoingCipherKey(
        Params::new()
            .hash_length(32)
            .personal(PRF_OCK_JOIN_SPLIT_PERSONALIZATION)
            .to_state()
            .update(ovk.as_ref())
            .update(&rho.to_bytes())
            .update(&cmx.to_bytes())
            .update(ephemeral_key.as_ref())
            .finalize()
            .as_bytes()
            .try_into()
            .expect("the hash length is 32 bytes"),
    )
}

/// The commitment and ciphertexts of an IronwoodJoinSplit output, all that it publishes
/// except its opaque payload.
#[derive(Clone, PartialEq, Eq)]
pub struct JoinSplitOutput {
    cmx: ExtractedNoteCommitment,
    ephemeral_key: [u8; 32],
    enc_ciphertext: [u8; ENC_CIPHERTEXT_SIZE],
    out_ciphertext: [u8; OUT_CIPHERTEXT_SIZE],
}

impl fmt::Debug for JoinSplitOutput {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("JoinSplitOutput")
            .field("cmx", &self.cmx)
            .finish_non_exhaustive()
    }
}

impl JoinSplitOutput {
    /// Encrypts `note`, an Ironwood note, and makes the opaque payload to publish with it,
    /// which is random bytes. The holder of `ovk` can recover the output, or nobody but its
    /// recipient if that is `None`.
    ///
    /// Use fresh note randomness for each output and a cryptographically secure
    /// random generator for the payload, including change and zero-value outputs.
    /// Never reuse a note to encrypt a different memo. Supply the `rho` for this
    /// output's position when constructing the note (see [`Self::recover`]).
    ///
    /// Returns [`BuildError::InvalidNoteVersion`] unless the note is [`NoteVersion::V3`].
    pub fn encrypt<R: Rng + CryptoRng + ?Sized>(
        ovk: Option<&OutgoingViewingKey>,
        note: Note,
        memo: [u8; 512],
        rng: &mut R,
    ) -> Result<(Self, OpaquePayload), BuildError> {
        let output = Self::build(note, memo, |rho, cmx, ephemeral_key| match ovk {
            Some(ovk) => prf_ock_join_split(ovk, rho, cmx, ephemeral_key),
            None => {
                let mut unrecoverable = OutgoingCipherKey([0; 32]);
                rng.fill_bytes(&mut unrecoverable.0);
                unrecoverable
            }
        })?;
        Ok((output, filler_payload(rng)))
    }

    /// Rebuilds the output that `Self::encrypt` makes with `Some(ovk)`, `note` and
    /// `memo`. Returns [`BuildError::InvalidNoteVersion`] for a non-V3 note.
    ///
    /// A hardware wallet must check the note's `rho` against the corresponding
    /// input and compare the rebuilt fields with the transaction. It can commit
    /// to the host's payload hash, but cannot verify how the host generated the
    /// payload or whether the host reused it.
    pub fn rebuild(
        ovk: &OutgoingViewingKey,
        note: Note,
        memo: [u8; 512],
    ) -> Result<Self, BuildError> {
        Self::build(note, memo, |rho, cmx, ephemeral_key| {
            prf_ock_join_split(ovk, rho, cmx, ephemeral_key)
        })
    }

    fn build(
        note: Note,
        memo: [u8; 512],
        ock: impl FnOnce(&Rho, &ExtractedNoteCommitment, &EphemeralKeyBytes) -> OutgoingCipherKey,
    ) -> Result<Self, BuildError> {
        if note.version() != NoteVersion::V3 {
            return Err(BuildError::InvalidNoteVersion);
        }
        let cmx = note.commitment().into();
        let encryption = IronwoodNoteEncryption::new(None, note, memo);
        let ephemeral_key = IronwoodDomain::epk_bytes(encryption.epk());
        let ock = ock(&note.rho(), &cmx, &ephemeral_key);
        Ok(Self {
            cmx,
            enc_ciphertext: encryption.encrypt_note_plaintext(),
            out_ciphertext: encryption.encrypt_outgoing_plaintext_with_ock(&ock),
            ephemeral_key: ephemeral_key.0,
        })
    }

    /// Collects the fields carried by a transaction. This does not authenticate
    /// them or check the encrypted note version. Use trial decryption or
    /// [`Self::recover`] to validate the note.
    pub fn from_parts(
        cmx: ExtractedNoteCommitment,
        ephemeral_key: EphemeralKeyBytes,
        enc_ciphertext: [u8; ENC_CIPHERTEXT_SIZE],
        out_ciphertext: [u8; OUT_CIPHERTEXT_SIZE],
    ) -> Self {
        Self {
            cmx,
            ephemeral_key: ephemeral_key.0,
            enc_ciphertext,
            out_ciphertext,
        }
    }

    /// The extracted commitment of the note.
    pub fn cmx(&self) -> &ExtractedNoteCommitment {
        &self.cmx
    }

    /// The encoding of the ephemeral public key.
    pub fn ephemeral_key(&self) -> EphemeralKeyBytes {
        EphemeralKeyBytes(self.ephemeral_key)
    }

    /// The note and memo, encrypted to the recipient.
    pub fn enc_ciphertext(&self) -> &[u8; ENC_CIPHERTEXT_SIZE] {
        &self.enc_ciphertext
    }

    /// What the sender needs to recover the note, encrypted to the sender.
    pub fn out_ciphertext(&self) -> &[u8; OUT_CIPHERTEXT_SIZE] {
        &self.out_ciphertext
    }

    /// Recovers the note, its recipient and the memo as the sender, or returns `None` if
    /// the output was not made for `ovk`.
    ///
    /// `rho` is the nullifier that the JoinSplit publishes for this output's position, or
    /// what the statement derives from the old nullifier for a Sprout, Sapling or Orchard
    /// recovery.
    pub fn recover(
        &self,
        ovk: &OutgoingViewingKey,
        rho: Rho,
    ) -> Option<(Note, Address, [u8; 512])> {
        let ock = prf_ock_join_split(ovk, &rho, &self.cmx, &self.ephemeral_key());
        let domain = IronwoodDomain::for_rho(rho);
        try_output_recovery_with_ock(&domain, &ock, self, &self.out_ciphertext)
    }
}

impl<P: DomainPolicy> ShieldedOutput<NoteEncryptionDomain<P>, ENC_CIPHERTEXT_SIZE>
    for JoinSplitOutput
{
    fn ephemeral_key(&self) -> EphemeralKeyBytes {
        self.ephemeral_key()
    }

    fn cmstar_bytes(&self) -> [u8; 32] {
        self.cmx.to_bytes()
    }

    fn enc_ciphertext(&self) -> &[u8; ENC_CIPHERTEXT_SIZE] {
        &self.enc_ciphertext
    }
}

/// Fresh, uniformly random bytes that fill the whole payload.
fn filler_payload<R: Rng + CryptoRng + ?Sized>(rng: &mut R) -> OpaquePayload {
    let mut payload = vec![0; OPAQUE_PAYLOAD_LEN];
    rng.fill_bytes(&mut payload);
    OpaquePayload::from_bytes(payload).expect("allocated at the payload length")
}

#[cfg(test)]
mod tests {
    use rand::{SeedableRng, rngs::StdRng};
    use zcash_note_encryption::{
        COMPACT_NOTE_SIZE, try_compact_note_decryption, try_note_decryption,
    };

    use super::*;
    use crate::{
        keys::{Diversifier, FullViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
        note::Nullifier,
        note_encryption::CompactAction,
        value::NoteValue,
    };

    struct Wallet {
        fvk: FullViewingKey,
        ivks: [PreparedIncomingViewingKey; 2],
    }

    impl Wallet {
        fn new(rng: &mut StdRng) -> Self {
            let fvk = FullViewingKey::from(&SpendingKey::random(rng));
            let ivks = [Scope::External, Scope::Internal]
                .map(|scope| PreparedIncomingViewingKey::new(&fvk.to_ivk(scope)));
            Self { fvk, ivks }
        }

        fn note(&self, scope: Scope, value: u64, rng: &mut StdRng) -> Note {
            Note::new(
                self.fvk.address(Diversifier::from_bytes([1; 11]), scope),
                NoteValue::from_raw(value),
                Rho::from_nf_old(Nullifier::dummy(rng)),
                NoteVersion::V3,
                rng,
            )
        }

        fn ovk(&self) -> OutgoingViewingKey {
            self.fvk.to_ovk(Scope::External)
        }
    }

    /// The outputs of a JoinSplit of `N` outputs: a payment, change, and the others
    /// without value.
    fn notes<const N: usize>(sender: &Wallet, recipient: &Wallet, rng: &mut StdRng) -> [Note; N] {
        core::array::from_fn(|index| match index {
            0 => recipient.note(Scope::External, 7, rng),
            1 => sender.note(Scope::Internal, 3, rng),
            _ => Wallet::new(rng).note(Scope::External, 0, rng),
        })
    }

    fn check_who_reads<const N: usize>() {
        let mut rng = StdRng::seed_from_u64(N as u64);
        let [sender, recipient] = [(); 2].map(|()| Wallet::new(&mut rng));
        let coinbase = OutgoingViewingKey::from([0; 32]);
        for (index, note) in notes::<N>(&sender, &recipient, &mut rng)
            .into_iter()
            .enumerate()
        {
            let memo = [index as u8; 512];
            let output = JoinSplitOutput::rebuild(&sender.ovk(), note, memo).unwrap();
            let read = Some((note, note.recipient(), memo));

            let nullifier = Nullifier::from_bytes(&note.rho().to_bytes()).unwrap();
            let compact = CompactAction::from_parts(
                nullifier,
                *output.cmx(),
                output.ephemeral_key(),
                output.enc_ciphertext()[..COMPACT_NOTE_SIZE]
                    .try_into()
                    .unwrap(),
            );
            let domain = IronwoodDomain::for_rho(note.rho());
            let owners = [&recipient.ivks[0], &sender.ivks[1]];
            for ivk in recipient.ivks.iter().chain(&sender.ivks) {
                let owned = owners
                    .get(index)
                    .is_some_and(|owner| core::ptr::eq(*owner, ivk));
                assert_eq!(
                    try_note_decryption(&domain, ivk, &output),
                    read.filter(|_| owned)
                );
                assert_eq!(
                    try_compact_note_decryption(
                        &IronwoodDomain::for_compact_action(&compact),
                        ivk,
                        &compact
                    ),
                    read.filter(|_| owned).map(|(note, to, _)| (note, to))
                );
            }

            assert_eq!(output.recover(&sender.ovk(), note.rho()), read);
            assert_eq!(output.recover(&recipient.ovk(), note.rho()), None);
            let other = Rho::from_nf_old(Nullifier::dummy(&mut rng));
            assert_eq!(output.recover(&sender.ovk(), other), None);

            // Anybody can read a coinbase output, which nodes check.
            let output = JoinSplitOutput::rebuild(&coinbase, note, memo).unwrap();
            assert_eq!(output.recover(&coinbase, note.rho()), read);
        }
    }

    #[test]
    fn orchard_notes_are_rejected_before_encryption_or_reconstruction() {
        let mut rng = StdRng::seed_from_u64(7);
        let wallet = Wallet::new(&mut rng);
        let note = Note::new(
            wallet
                .fvk
                .address(Diversifier::from_bytes([1; 11]), Scope::External),
            NoteValue::from_raw(7),
            Rho::from_nf_old(Nullifier::dummy(&mut rng)),
            NoteVersion::V2,
            &mut rng,
        );
        let ovk = wallet.ovk();
        assert!(matches!(
            JoinSplitOutput::rebuild(&ovk, note, [0; 512]),
            Err(BuildError::InvalidNoteVersion)
        ));
        for key in [Some(&ovk), None] {
            assert!(matches!(
                JoinSplitOutput::encrypt(key, note, [0; 512], &mut rng),
                Err(BuildError::InvalidNoteVersion)
            ));
        }
    }

    #[test]
    fn only_the_recipient_and_the_sender_read_an_output() {
        check_who_reads::<2>();
        check_who_reads::<5>();
    }

    /// Computed with Python's `hashlib.blake2b`, not with this code.
    #[test]
    fn ock_matches_an_independent_implementation() {
        let rho = Rho::from_bytes(&[2; 32]).unwrap();
        let cmx = ExtractedNoteCommitment::from_bytes(&[3; 32]).unwrap();
        for (ovk, expected) in [
            (
                1,
                "cfbda7b91188e4b93cc9591f2c85115e80fae6ef9a232fe4604bb2b8bcbecdb8",
            ),
            (
                0,
                "73ce2cc3ffc59006436eec17095851cb78fb5d679b775c3f7facb65dc5bbcb43",
            ),
        ] {
            let ovk = OutgoingViewingKey::from([ovk; 32]);
            let ock = prf_ock_join_split(&ovk, &rho, &cmx, &EphemeralKeyBytes([4; 32]));
            assert_eq!(hex::encode(ock.as_ref()), expected);
        }
    }

    mod with_payloads {
        use alloc::{collections::BTreeSet, vec::Vec};

        use chacha20poly1305::{ChaCha20Poly1305, KeyInit, aead::AeadInOut};
        use libcrux_ml_kem::{ENCAPS_SEED_SIZE, KEY_GENERATION_SEED_SIZE, mlkem1024};
        use zcash_note_encryption::{NOTE_PLAINTEXT_SIZE, NotePlaintextBytes, OUT_PLAINTEXT_SIZE};

        use super::*;
        use crate::{bundle::commitments::hash_ironwood_opaque_payload, keys::EphemeralSecretKey};

        /// The bytes of the part of an ML-KEM-1024 ciphertext whose bias shows: 1,024
        /// coefficients of 11 bits each.
        const VECTOR_BYTES: usize = 1408;

        /// How many of the 11-bit coefficients of a payload are values that two residues
        /// modulo 3329 compress to, rather than one. Those are 1,281 of the 2,048 values,
        /// so about 641 of 1,024 for random bytes, and about 788 for a ciphertext.
        fn popular_coefficients(payload: &[u8]) -> usize {
            let mut residues = [0; 2048];
            for residue in 0..3329usize {
                residues[((residue * 2048 + 3329 / 2) / 3329) % 2048] += 1;
            }
            let bit = |index: usize| usize::from(payload[index / 8] >> (index % 8) & 1);
            (0..VECTOR_BYTES * 8 / 11)
                .map(|index| (0..11).map(|i| bit(index * 11 + i) << i).sum::<usize>())
                .filter(|coefficient| residues[*coefficient] == 2)
                .count()
        }

        /// The payloads of `count` outputs of one note, as a wallet publishes them today.
        fn published_payloads(count: usize) -> Vec<Vec<u8>> {
            let mut rng = StdRng::seed_from_u64(1);
            let note = Wallet::new(&mut rng).note(Scope::External, 0, &mut rng);
            (0..count)
                .map(|_| {
                    let (_, payload) =
                        JoinSplitOutput::encrypt(None, note, [0; 512], &mut rng).unwrap();
                    payload.into_bytes()
                })
                .collect()
        }

        /// A raw ML-KEM ciphertext can be told from random bytes. What we publish cannot, by
        /// the same count.
        #[test]
        fn payloads_do_not_have_the_bias_of_a_raw_ciphertext() {
            const PAYLOADS: usize = 64;
            let mean = |payloads: &[Vec<u8>]| {
                let total: usize = payloads.iter().map(|p| popular_coefficients(p)).sum();
                total as f64 / payloads.len() as f64
            };

            let recipient = mlkem1024::generate_key_pair([5; KEY_GENERATION_SEED_SIZE]);
            let mut rng = StdRng::seed_from_u64(2);
            let raw: Vec<_> = (0..PAYLOADS)
                .map(|_| {
                    let mut coins = [0; ENCAPS_SEED_SIZE];
                    rng.fill_bytes(&mut coins);
                    let (ciphertext, _) = mlkem1024::encapsulate(recipient.public_key(), coins);
                    ciphertext.as_slice().to_vec()
                })
                .collect();

            // The standard deviation of each mean is below 2.
            let (ours, raw) = (mean(&published_payloads(PAYLOADS)), mean(&raw));
            assert!((ours - 640.5).abs() < 10.0, "{ours}");
            assert!((raw - 788.0).abs() < 10.0, "{raw}");
        }

        /// No part of the payload is constant, such as a zero tail, a tag or a version.
        #[test]
        fn payloads_are_random_at_every_position() {
            let payloads = published_payloads(64);
            for position in 0..OPAQUE_PAYLOAD_LEN {
                let values: BTreeSet<_> = payloads.iter().map(|p| p[position]).collect();
                // 64 random bytes take about 57 different values.
                assert!(values.len() > 40, "{position}: {}", values.len());
            }
        }

        #[test]
        fn encrypt_makes_what_a_device_rebuilds() {
            let mut rng = StdRng::seed_from_u64(3);
            let sender = Wallet::new(&mut rng);
            let ovk = sender.ovk();
            let note = sender.note(Scope::External, 1, &mut rng);
            let rebuilt = JoinSplitOutput::rebuild(&ovk, note, [6; 512]).unwrap();
            let mut encrypt =
                |ovk| JoinSplitOutput::encrypt(ovk, note, [6; 512], &mut rng).unwrap();

            let ((first, one), (second, two)) = (encrypt(Some(&ovk)), encrypt(Some(&ovk)));
            assert!(first == rebuilt && second == rebuilt);
            assert_ne!(one, two);

            // Without an ovk, only the sender's ciphertext changes, and nobody reads it.
            let ((first, _), (second, _)) = (encrypt(None), encrypt(None));
            assert_ne!(first.out_ciphertext(), second.out_ciphertext());
            for ovk in [ovk, OutgoingViewingKey::from([0; 32])] {
                assert_eq!(first.recover(&ovk, note.rho()), None);
            }
            assert_eq!(first.enc_ciphertext(), rebuilt.enc_ciphertext());
        }

        /// Each test key encrypts one plaintext with the note encryption nonce.
        const NONCE: [u8; 12] = [0; 12];

        /// Encrypts in place under a key, as note encryption does.
        fn seal<const P: usize, const C: usize>(key: &[u8; 32], plaintext: &[u8; P]) -> [u8; C] {
            let mut ciphertext = [0; C];
            let (body, tag) = ciphertext.split_at_mut(P);
            body.copy_from_slice(plaintext);
            tag.copy_from_slice(
                &ChaCha20Poly1305::new_from_slice(key)
                    .unwrap()
                    .encrypt_inout_detached((&NONCE).into(), &[], body.into())
                    .unwrap(),
            );
            ciphertext
        }

        fn hash(personal: &[u8; 16], parts: &[&[u8]]) -> [u8; 32] {
            let mut state = Params::new().hash_length(32).personal(personal).to_state();
            for part in parts {
                state.update(part);
            }
            state.finalize().as_bytes().try_into().unwrap()
        }

        /// Model the recipient derivation from <https://github.com/zakura-core/common/pull/1014>
        /// in the same fields. The sender key here uses the JoinSplit's rho in place
        /// of the Action's value commitment. This fixture exercises note delivery only: its
        /// ciphertext is raw, so its payload does not look random as a real one must.
        #[test]
        fn a_later_hybrid_output_fits_the_same_fields() {
            let mut rng = StdRng::seed_from_u64(4);
            let [sender, recipient] = [(); 2].map(|()| Wallet::new(&mut rng));
            let note = recipient.note(Scope::External, 7, &mut rng);
            let memo = [8; 512];
            let (today, _) =
                JoinSplitOutput::encrypt(Some(&sender.ovk()), note, memo, &mut rng).unwrap();

            let kem = mlkem1024::generate_key_pair([5; KEY_GENERATION_SEED_SIZE]);
            let (ciphertext, secret) =
                mlkem1024::encapsulate(kem.public_key(), [6; ENCAPS_SEED_SIZE]);
            let mut bytes = ciphertext.as_slice().to_vec();
            bytes.resize(OPAQUE_PAYLOAD_LEN, 9);
            let payload = OpaquePayload::from_bytes(bytes).unwrap();

            let ephemeral_key = today.ephemeral_key();
            let context = hash(b"ZcashIwDlvHybCtx", &[b"ironwood-hybrid-mlkem1024-v1"]);
            let note_key = |ecdh_key: &[u8], secret: &[u8], payload: &OpaquePayload| {
                let payload_hash = hash_ironwood_opaque_payload(payload);
                hash(
                    b"ZcashIwDlvHybKDF",
                    &[
                        ecdh_key,
                        ephemeral_key.as_ref(),
                        secret,
                        &today.cmx().to_bytes(),
                        payload_hash.as_bytes(),
                        &context,
                    ],
                )
            };
            let esk: EphemeralSecretKey = note.esk();
            let agreed = IronwoodDomain::ka_agree_enc(&esk, note.recipient().pk_d());
            let ecdh_key = IronwoodDomain::kdf(agreed, &ephemeral_key);
            let key = note_key(ecdh_key.as_bytes(), &secret, &payload);
            let plaintext = IronwoodDomain::note_plaintext_bytes(&note, &memo);
            let mut out_plaintext = [0; OUT_PLAINTEXT_SIZE];
            out_plaintext[..32].copy_from_slice(&note.recipient().pk_d().to_bytes());
            out_plaintext[32..].copy_from_slice(&key);
            let ock = prf_ock_join_split(&sender.ovk(), &note.rho(), today.cmx(), &ephemeral_key);
            let payload_hash = hash_ironwood_opaque_payload(&payload);
            let ock = hash(
                b"ZcashIwDlvHybOck",
                &[ock.as_ref(), payload_hash.as_bytes(), &context],
            );
            let later = JoinSplitOutput::from_parts(
                *today.cmx(),
                today.ephemeral_key(),
                seal(&key, &plaintext.0),
                seal(&ock, &out_plaintext),
            );

            let domain = IronwoodDomain::for_rho(note.rho());
            assert_eq!(
                try_note_decryption(&domain, &recipient.ivks[0], &later),
                None
            );
            assert_eq!(later.recover(&sender.ovk(), note.rho()), None);

            let epk = IronwoodDomain::epk(&later.ephemeral_key()).unwrap();
            let agreed =
                IronwoodDomain::ka_agree_dec(&recipient.ivks[0], &IronwoodDomain::prepare_epk(epk));
            let ecdh_key = IronwoodDomain::kdf(agreed, &later.ephemeral_key());
            let sent = mlkem1024::MlKem1024Ciphertext::try_from(
                &payload.as_bytes()[..ciphertext.as_slice().len()],
            )
            .unwrap();
            let secret = mlkem1024::decapsulate(kem.private_key(), &sent);
            let open = |payload: &OpaquePayload| {
                let key = note_key(ecdh_key.as_bytes(), &secret, payload);
                let (body, tag) = later.enc_ciphertext().split_at(NOTE_PLAINTEXT_SIZE);
                let mut plaintext = NotePlaintextBytes(body.try_into().unwrap());
                ChaCha20Poly1305::new_from_slice(&key)
                    .unwrap()
                    .decrypt_inout_detached(
                        (&NONCE).into(),
                        &[],
                        plaintext.0.as_mut_slice().into(),
                        tag.try_into().unwrap(),
                    )
                    .ok()?;
                let (received, to) = domain
                    .parse_note_plaintext_without_memo_ivk(&recipient.ivks[0], &plaintext.0)?;
                assert_eq!(
                    ExtractedNoteCommitment::from(received.commitment()),
                    *later.cmx()
                );
                assert_eq!(
                    IronwoodDomain::epk_bytes(&IronwoodDomain::ka_derive_public(
                        &received,
                        &received.esk(),
                    ))
                    .as_ref(),
                    later.ephemeral_key().as_ref()
                );
                Some((received, to, domain.extract_memo(&plaintext)))
            };
            assert_eq!(open(&payload), Some((note, note.recipient(), memo)));

            // Changing only the suffix leaves the encapsulated secret unchanged.
            let mut changed = payload.into_bytes();
            changed[OPAQUE_PAYLOAD_LEN - 1] ^= 1;
            assert_eq!(open(&OpaquePayload::from_bytes(changed).unwrap()), None);
        }
    }
}
