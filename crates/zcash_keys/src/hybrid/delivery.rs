//! Experimental hybrid Ironwood note delivery. The Kemeleon implementation is
//! variable-time and intended for interoperability experiments only.
mod encryption;
mod kemeleon;
pub mod tags;
pub use encryption::{Candidate, EncryptionError, Memo, NoteKey, Opened, encrypt};

#[cfg(feature = "test-dependencies")]
pub use encryption::test_outgoing_key;
#[cfg(feature = "test-dependencies")]
pub use kemeleon::decode as test_decode;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hybrid::HybridViewingKey;
    use orchard::{
        Note,
        keys::{FullViewingKey, Scope, SpendingKey},
        note::{NoteVersion, RandomSeed, Rho},
        value::NoteValue,
    };
    use rand::SeedableRng;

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
        let to = recipient.receiver_at(index, Scope::External);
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
        let (output, payload, _) = encrypt(&note, &memo, &to, &ovk, tag, &mut rng).unwrap();
        let candidate = Candidate::new(&output, rho, &payload);
        let (address, kem) = incoming.derive(index);
        let (received, read_memo, _) = candidate
            .receive(&incoming.prepare(), &kem, address.ironwood())
            .unwrap();
        assert_eq!(candidate.tag(), tag);
        assert_eq!(received, note);
        assert_eq!(read_memo, memo);
        assert_eq!(candidate.recover(&ovk).unwrap().0, note);
    }
}
