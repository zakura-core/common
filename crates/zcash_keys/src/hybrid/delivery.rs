//! Experimental hybrid Ironwood note delivery. The Kemeleon implementation is
//! variable-time and intended for interoperability experiments only.
//!
//! The format is specified in `docs/hybrid-delivery.md` of zakura-core/wallet-libraries.
//! The tests check this module against the vectors of that document.
#[cfg(feature = "hybrid-delivery")]
mod encryption;
#[cfg(feature = "hybrid-delivery")]
pub mod kemeleon;
pub mod tags;
#[cfg(feature = "hybrid-delivery")]
pub use encryption::{
    Candidate, CompactCandidate, EncryptionError, Memo, NoteKey, Opened, encrypt,
};

#[cfg(all(feature = "hybrid-delivery", feature = "test-dependencies"))]
pub use encryption::test_outgoing_key;
#[cfg(all(feature = "hybrid-delivery", feature = "test-dependencies"))]
pub use kemeleon::decode_compact as test_decode;

#[cfg(all(test, feature = "hybrid-delivery"))]
mod tests {
    use super::*;
    use crate::hybrid::{
        HybridViewingKey, PQHybridIronwood,
        tests::{account, address_index, bytes, sha256, vectors},
    };
    use alloc::vec::Vec;
    use libcrux_ml_kem::mlkem1024::{self, MlKem1024KeyPair};
    use orchard::{
        Note,
        bundle::opaque_payloads::OpaquePayload,
        keys::{
            DiversifierIndex, FullViewingKey, OutgoingViewingKey, PreparedIncomingViewingKey,
            Scope, SpendingKey,
        },
        note::{ExtractedNoteCommitment, NoteVersion, RandomSeed, Rho},
        note_encryption::{IronwoodDomain, JoinSplitOutput},
        value::NoteValue,
    };
    use rand::SeedableRng;
    use zcash_address::unified::hybrid;
    use zcash_note_encryption::{Domain, EphemeralKeyBytes};

    /// What a transaction publishes for the output of the vectors.
    #[derive(Clone)]
    struct Published {
        cmx: [u8; 32],
        epk: [u8; 32],
        enc_ciphertext: Vec<u8>,
        out_ciphertext: Vec<u8>,
        payload: Vec<u8>,
        rho: [u8; 32],
    }

    impl Published {
        fn of(output: &serde_json::Value) -> Self {
            let field = |name: &str| hex::decode(output[name].as_str().unwrap()).unwrap();
            Self {
                cmx: bytes(&output["cmx"]),
                epk: bytes(&output["epk"]),
                enc_ciphertext: field("enc_ciphertext"),
                out_ciphertext: field("out_ciphertext"),
                payload: field("payload"),
                rho: bytes(&output["rho"]),
            }
        }

        fn output(&self) -> JoinSplitOutput {
            JoinSplitOutput::from_parts(
                ExtractedNoteCommitment::from_bytes(&self.cmx).unwrap(),
                EphemeralKeyBytes(self.epk),
                self.enc_ciphertext.clone().try_into().unwrap(),
                self.out_ciphertext.clone().try_into().unwrap(),
            )
        }

        fn payload(&self) -> OpaquePayload {
            OpaquePayload::from_bytes(self.payload.clone()).unwrap()
        }

        /// What the recipient with these keys reads, and then what the sender with `ovk`
        /// recovers.
        fn read(
            &self,
            ivk: &PreparedIncomingViewingKey,
            kem: &MlKem1024KeyPair,
            to: &orchard::Address,
            ovk: &OutgoingViewingKey,
        ) -> [Option<Opened>; 2] {
            let (output, payload) = (self.output(), self.payload());
            let rho = Rho::from_bytes(&self.rho).unwrap();
            let candidate = Candidate::new(&output, rho, &payload);
            [candidate.receive(ivk, kem, to), candidate.recover(ovk)]
        }
    }

    /// The output of the vectors, with its recipient, the recipient's keys and the sender's
    /// outgoing viewing key. The second account receives it at its first external address.
    fn vector_output() -> (
        serde_json::Value,
        Published,
        HybridViewingKey,
        OutgoingViewingKey,
    ) {
        let vectors = vectors();
        let published = Published::of(&vectors["output"]);
        let recipient = account(&vectors["accounts"][1]);
        let ovk = OutgoingViewingKey::from(bytes::<32>(&vectors["output"]["sender_ovk"]));
        (vectors, published, recipient, ovk)
    }

    #[test]
    fn discovery_matches_the_specification_vectors() {
        use tags::Sequence;
        let vectors = vectors();
        let genesis = bytes(&vectors["genesis_hash"]);
        for account_vector in vectors["accounts"].as_array().unwrap() {
            let key = account(account_vector);
            for address in account_vector["addresses"].as_array().unwrap() {
                let (scope, index) = address_index(address);
                let receiver = key.receiver_at(index, scope);
                assert_eq!(
                    tags::key_digest(&genesis, receiver.encapsulation_key()),
                    bytes(&address["ek_digest"])
                );
                assert_eq!(
                    tags::first_tag(&genesis, &receiver),
                    bytes(&address["first_tag"])
                );
            }
        }
        for (name, sequence) in [("channel", Sequence::Channel), ("change", Sequence::Change)] {
            let cases = vectors["tags"][name].as_array().unwrap();
            assert_eq!(cases.len(), 2);
            for case in cases {
                let secret = bytes(&case["secret"]);
                let counter = case["counter"].as_u64().unwrap();
                let tag = sequence.tag(&genesis, &secret, counter, &bytes(&case["cmx"]));
                assert_eq!(tag, bytes(&case["tag"]));
                assert_eq!(
                    tags::lookup(&tag),
                    sequence.lookup(&genesis, &secret, counter)
                );
            }
        }
    }

    #[test]
    fn kemeleon_decoding_matches_the_specification_vectors() {
        let vectors = vectors();
        let cases = vectors["kemeleon"].as_array().unwrap();
        assert_eq!(cases.len(), 2);
        for case in cases {
            let scale = usize::try_from(case["scale"].as_u64().unwrap()).unwrap();
            // The input that the specification defines for these vectors.
            let encoded = core::array::from_fn(|i| ((i * i + 7 * i + 3) * (i / 256 + scale)) as u8);
            assert_eq!(
                sha256(&kemeleon::decode_compact(&encoded)),
                bytes(&case["ciphertext_sha256"])
            );
        }
    }

    #[test]
    fn reading_an_output_matches_the_specification_vectors() {
        let (vectors, published, recipient, ovk) = vector_output();
        let expected = &vectors["output"];
        let genesis = bytes(&vectors["genesis_hash"]);
        let at = (Scope::External, DiversifierIndex::from(0u32));
        let (to, kem) = recipient.derive(at);
        let ivk = recipient.prepare(at.0);

        // The keys that the vectors name are the keys of the two accounts.
        assert_eq!(
            to.ironwood().to_raw_address_bytes(),
            bytes(&expected["recipient"])
        );
        assert_eq!(
            recipient.kem_seed(at),
            bytes(&expected["recipient_kem_seed"])
        );
        let scalar = recipient.payment_viewing_key().to_ivk(at.0).to_bytes();
        assert_eq!(scalar[32..], bytes::<32>(&expected["recipient_ivk"]));
        let sender = account(&vectors["accounts"][0]);
        assert_eq!(
            sender
                .payment_viewing_key()
                .to_ovk(Scope::External)
                .as_ref(),
            ovk.as_ref()
        );

        // Each secret on the way to the note key.
        let (output, payload) = (published.output(), published.payload());
        let ciphertext = kemeleon::decode_compact(tags::split(&payload).0);
        let ss = mlkem1024::decapsulate(kem.private_key(), &ciphertext.into());
        assert_eq!(ss, bytes::<32>(&expected["ss"]));
        let epk = output.ephemeral_key();
        let point = IronwoodDomain::prepare_epk(IronwoodDomain::epk(&epk).unwrap());
        let native = IronwoodDomain::kdf(IronwoodDomain::ka_agree_dec(&ivk, &point), &epk);
        assert_eq!(
            native.as_bytes(),
            bytes::<32>(&expected["native_key"]).as_slice()
        );
        assert_eq!(
            encryption::test_outgoing_key(&output, &payload, &ovk, &published.rho),
            bytes(&expected["hybrid_ock"])
        );

        // The recipient and the sender read the same note, memo and note key.
        let [received, recovered] = published.read(&ivk, &kem, to.ironwood(), &ovk);
        let (note, memo, note_key) = received.unwrap();
        assert_eq!(note_key, bytes(&expected["note_key"]));
        assert_eq!(
            IronwoodDomain::note_plaintext_bytes(&note, &memo)
                .0
                .as_slice(),
            hex::decode(expected["note_plaintext"].as_str().unwrap()).unwrap()
        );
        assert_eq!(recovered.unwrap(), (note, memo, note_key));

        // The tag is that of a first payment, and the note key opens the channel.
        assert_eq!(tags::tag(&payload), bytes(&expected["tag"]));
        assert_eq!(tags::first_tag(&genesis, &to), bytes(&expected["tag"]));
        assert_eq!(
            tags::channel_secret(&note_key),
            bytes(&expected["channel_secret"])
        );
    }

    #[test]
    fn a_changed_output_or_another_key_reads_nothing() {
        let (vectors, published, recipient, ovk) = vector_output();
        let at = (Scope::External, DiversifierIndex::from(0u32));
        let (to, kem) = recipient.derive(at);
        let ivk = recipient.prepare(at.0);
        let read = |published: &Published| published.read(&ivk, &kem, to.ironwood(), &ovk);
        let [received, recovered] = read(&published);
        assert!(received.is_some() && recovered.is_some());

        // A change to any published field that the note key or the sender's key covers stops
        // both the recipient and the sender.
        let other_point = &to.ironwood().to_raw_address_bytes()[11..];
        type Change<'a> = &'a dyn Fn(&mut Published);
        let changes: [(&str, Change<'_>); 8] = [
            ("the ML-KEM ciphertext", &|p| p.payload[0] ^= 1),
            ("the end of the ML-KEM ciphertext", &|p| {
                p.payload[kemeleon::COMPACT_LEN - 1] ^= 1
            }),
            ("the tag", &|p| *p.payload.last_mut().unwrap() ^= 1),
            ("the encrypted note", &|p| p.enc_ciphertext[0] ^= 1),
            ("the authentication tag of the note", &|p| {
                *p.enc_ciphertext.last_mut().unwrap() ^= 1
            }),
            ("the note commitment", &|p| p.cmx[0] ^= 1),
            ("the nullifier of the position", &|p| p.rho[0] ^= 1),
            ("the ephemeral key", &|p| p.epk.copy_from_slice(other_point)),
        ];
        for (what, change) in changes {
            let mut changed = published.clone();
            change(&mut changed);
            assert_eq!(read(&changed), [None, None], "{what}");
        }

        // The sender's ciphertext is the sender's alone. The recipient does not depend on it.
        let mut changed = published.clone();
        changed.out_ciphertext[0] ^= 1;
        assert_eq!(read(&changed), [received, None]);

        // No other key reads the output.
        let (other_to, other_kem) = recipient.derive((Scope::External, 1u32.into()));
        let stranger = account(&vectors["accounts"][0]);
        let receive = |ivk: &PreparedIncomingViewingKey, kem: &MlKem1024KeyPair, to| {
            published.read(ivk, kem, to, &ovk)[0]
        };
        assert_eq!(receive(&ivk, &other_kem, to.ironwood()), None);
        assert_eq!(receive(&ivk, &kem, other_to.ironwood()), None);
        assert_eq!(
            receive(&recipient.prepare(Scope::Internal), &kem, to.ironwood()),
            None
        );
        assert_eq!(
            receive(&stranger.prepare(Scope::External), &kem, to.ironwood()),
            None
        );
        let other_ovk = recipient.payment_viewing_key().to_ovk(Scope::External);
        assert_eq!(
            published.read(&ivk, &kem, to.ironwood(), &other_ovk),
            [received, None]
        );
    }

    #[test]
    fn mixed_halves_of_two_addresses_read_nothing() {
        // A sender who knows two addresses pairs the Ironwood address of one with the ML-KEM
        // key of the other, to learn whether one wallet holds both. Neither address opens it.
        let recipient = account(&vectors()["accounts"][1]);
        let ivk = recipient.prepare(Scope::External);
        let (first, first_kem) = recipient.derive((Scope::External, 0u32.into()));
        let (second, second_kem) = recipient.derive((Scope::External, 1u32.into()));
        let mixed = PQHybridIronwood::from_bytes(&hybrid::inline(
            &first.ironwood().to_raw_address_bytes(),
            second.encapsulation_key(),
        ))
        .unwrap();
        let rho = Rho::from_bytes(&[1; 32]).unwrap();
        let seed = RandomSeed::from_bytes([2; 32], &rho).unwrap();
        let value = NoteValue::from_raw(5);
        let note = Note::from_parts(*mixed.ironwood(), value, rho, seed, NoteVersion::V3).unwrap();
        let ovk = OutgoingViewingKey::from([9; 32]);
        let mut rng = rand_chacha::ChaCha12Rng::seed_from_u64(1);
        let (output, payload, _) =
            encrypt(&note, &[0; 512], &mixed, &ovk, [0; 32], &mut rng).unwrap();
        let candidate = Candidate::new(&output, rho, &payload);
        for (address, kem) in [(&first, &first_kem), (&second, &second_kem)] {
            assert_eq!(candidate.receive(&ivk, kem, address.ironwood()), None);
        }
        // The sender still recovers what it sent.
        assert_eq!(candidate.recover(&ovk).unwrap().0, note);
    }

    #[test]
    fn delegated_key_reads_external_delivery() {
        let key = |byte| {
            HybridViewingKey::new(FullViewingKey::from(
                &SpendingKey::from_bytes([byte; 32]).unwrap(),
            ))
        };
        let recipient = key(7);
        let incoming = recipient.to_incoming_viewing_key();
        let sender = key(8);
        let ovk = sender.payment_viewing_key().to_ovk(Scope::External);
        let index = 1u64 << 40;
        let to = recipient
            .receiver_at(index, Scope::External)
            .with_pir_discovery(true);
        let rho = Rho::from_bytes(&[1; 32]).unwrap();
        let seed = RandomSeed::from_bytes([2; 32], &rho).unwrap();
        let note = Note::from_parts(
            *to.ironwood(),
            NoteValue::from_raw(123),
            rho,
            seed,
            NoteVersion::V3,
        )
        .unwrap();
        let memo = [3; 512];
        let tag = tags::first_tag(&[4; 32], &to);
        let mut rng = rand_chacha::ChaCha12Rng::seed_from_u64(0);
        let orchard_note =
            Note::from_parts(note.recipient(), note.value(), rho, seed, NoteVersion::V2).unwrap();
        assert!(matches!(
            encrypt(&orchard_note, &memo, &to, &ovk, tag, &mut rng),
            Err(EncryptionError::UnsupportedNoteVersion)
        ));
        let other = recipient.receiver_at(index + 1, Scope::External);
        assert!(matches!(
            encrypt(&note, &memo, &other, &ovk, tag, &mut rng),
            Err(EncryptionError::RecipientMismatch)
        ));
        let (output, payload, note_key) = encrypt(&note, &memo, &to, &ovk, tag, &mut rng).unwrap();
        let candidate = Candidate::new(&output, rho, &payload);
        let (address, kem) = incoming.derive(index);
        let (received, read_memo, _) = candidate
            .receive(&incoming.prepare(), &kem, address.ironwood())
            .unwrap();
        let compact = CompactCandidate::new(*output.cmx(), &output.ephemeral_key(), rho, &payload);
        let mut prefix: [u8; 52] = output.enc_ciphertext()[..52].try_into().unwrap();
        assert_eq!(
            compact.trial_decrypt(&prefix, &incoming.prepare(), &kem, address.ironwood()),
            Some(note)
        );
        // The prefix gives the same key as the sender's, and only with the whole payload intact.
        let read = |payload: &OpaquePayload| {
            CompactCandidate::new(*output.cmx(), &output.ephemeral_key(), rho, payload)
                .trial_decrypt_with_key(&prefix, &incoming.prepare(), &kem, address.ironwood())
        };
        assert_eq!(read(&payload), Some((note, note_key)));
        for byte in [0, payload.as_bytes().len() - 1] {
            let mut damaged = payload.as_bytes().to_vec();
            damaged[byte] ^= 1;
            assert_eq!(read(&OpaquePayload::from_bytes(damaged).unwrap()), None);
        }
        let (_, wrong_kem) = incoming.derive(index + 1);
        assert!(
            compact
                .trial_decrypt(&prefix, &incoming.prepare(), &wrong_kem, address.ironwood())
                .is_none()
        );
        assert!(
            compact
                .trial_decrypt(&prefix, &incoming.prepare(), &kem, other.ironwood())
                .is_none()
        );
        assert!(
            compact
                .trial_decrypt(
                    &prefix,
                    &sender.prepare(Scope::External),
                    &kem,
                    address.ironwood()
                )
                .is_none()
        );
        // A change note with an unexpected discovery tag still matches. Damage
        // beyond the prefix can only be detected by authenticating the full note.
        let (change, pair) = recipient.derive((Scope::Internal, 0u32.into()));
        let note_change =
            Note::from_parts(*change.ironwood(), note.value(), rho, seed, NoteVersion::V3).unwrap();
        let (out, data, _) =
            encrypt(&note_change, &memo, &change, &ovk, [9; 32], &mut rng).unwrap();
        assert_ne!(tags::tag(&data), [9; 32]);
        let ivk = recipient.prepare(Scope::Internal);
        let mut ciphertext = *out.enc_ciphertext();
        ciphertext[100] ^= 1;
        let bad = JoinSplitOutput::from_parts(
            *out.cmx(),
            out.ephemeral_key(),
            ciphertext,
            *out.out_ciphertext(),
        );
        let trial = CompactCandidate::new(*bad.cmx(), &bad.ephemeral_key(), rho, &data);
        assert_eq!(
            trial.trial_decrypt(
                bad.enc_ciphertext()[..52].try_into().unwrap(),
                &ivk,
                &pair,
                change.ironwood()
            ),
            Some(note_change)
        );
        assert!(
            Candidate::new(&bad, rho, &data)
                .receive(&ivk, &pair, change.ironwood())
                .is_none()
        );
        assert!(
            Candidate::new(&out, rho, &data)
                .receive(&ivk, &pair, change.ironwood())
                .is_some()
        );
        prefix[0] ^= 1;
        assert!(
            compact
                .trial_decrypt(&prefix, &incoming.prepare(), &kem, address.ironwood())
                .is_none()
        );
        assert_eq!(candidate.tag(), tag);
        assert_eq!(received, note);
        assert_eq!(read_memo, memo);
        assert_eq!(candidate.recover(&ovk).unwrap().0, note);
    }
}
