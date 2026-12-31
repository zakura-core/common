use super::bonsai::*;

// Public test material only. See test_vectors/README.md for provenance and reproduction.
const SEED: &[u8; SEED_BYTES] = include_bytes!("test_vectors/bonsai_ledger.seed");
const FIXTURE_MESSAGE: &[u8] = include_bytes!("test_vectors/bonsai_ledger_130.msg");
const FIXTURE_SIGNATURE: &[u8; SIGNATURE_BYTES] =
    include_bytes!("test_vectors/bonsai_ledger_130.sig");
const MESSAGE: [u8; 32] = [42; 32];
const CONTEXT: &[u8] = b"common/bonsai/test";

pub(super) fn bonsai_key() -> [u8; PUBLIC_KEY_BYTES] {
    let mut key = [0; PUBLIC_KEY_BYTES];
    hex::decode_to_slice(
        include_str!("test_vectors/bonsai_ledger.pk.hex").trim(),
        &mut key,
    )
    .expect("the published Bonsai public key is 40 bytes encoded as hex");
    key
}

fn key() -> SigningKey {
    SigningKey::from_seed(KeyMode::Regular, SEED)
}

#[test]
fn key_generation_matches_the_published_vector() {
    let public_key = bonsai_key();
    assert_eq!(key().public_key(), public_key);
}

#[test]
fn the_published_signature_verifies_under_the_public_key() {
    let public_key = bonsai_key();
    // The fixture signs its message with no context, so it is checked against the scheme
    // directly. That keeps it an independent check of the dependency this module wraps.
    assert!(zpq_blake2_160::verify(
        &public_key,
        FIXTURE_MESSAGE,
        b"",
        FIXTURE_SIGNATURE
    ));
}

#[test]
fn signatures_use_the_reference_signing_context_api() {
    let public_key = bonsai_key();
    let signature = key().sign(&MESSAGE, CONTEXT).unwrap();
    assert!(zpq_blake2_160::verify(
        &public_key,
        &MESSAGE,
        CONTEXT,
        &signature
    ));
    assert!(verify(&public_key, &MESSAGE, CONTEXT, &signature).is_ok());
}

#[test]
fn the_two_modes_give_different_keys_from_one_seed() {
    let public_key = bonsai_key();
    let custody = SigningKey::from_seed(KeyMode::Custody, SEED).public_key();
    assert_ne!(custody, public_key);
    // Both modes share the public seed and differ in the root.
    assert_eq!(
        custody[..PUBLIC_KEY_BYTES / 2],
        public_key[..PUBLIC_KEY_BYTES / 2]
    );
}

#[test]
fn altered_message_key_context_and_signature_are_rejected() {
    let public_key = bonsai_key();
    let signature = key().sign(&MESSAGE, CONTEXT).unwrap();
    assert!(verify(&public_key, &[43; 32], CONTEXT, &signature).is_err());
    for context in [b"".as_slice(), b"another context".as_slice()] {
        assert!(verify(&public_key, &MESSAGE, context, &signature).is_err());
    }
    let other_key = SigningKey::from_seed(KeyMode::Regular, &[7; SEED_BYTES]).public_key();
    assert!(verify(&other_key, &MESSAGE, CONTEXT, &signature).is_err());
    for position in [0, PUBLIC_KEY_BYTES - 1] {
        let mut key = public_key;
        key[position] ^= 1;
        assert!(verify(&key, &MESSAGE, CONTEXT, &signature).is_err());
    }
    // Alter the randomizer, a FORS secret, and the last hypertree node.
    for position in [0, 20, SIGNATURE_BYTES - 1] {
        let mut altered = signature.clone();
        altered[position] ^= 1;
        assert!(verify(&public_key, &MESSAGE, CONTEXT, &altered).is_err());
    }
}

#[test]
fn truncated_and_extended_encodings_are_rejected() {
    let public_key = bonsai_key();
    let signature = key().sign(&MESSAGE, CONTEXT).unwrap();
    for length in [0, 1, PUBLIC_KEY_BYTES - 1] {
        assert!(verify(&public_key[..length], &MESSAGE, CONTEXT, &signature).is_err());
    }
    let mut key = public_key.to_vec();
    key.push(0);
    assert!(verify(&key, &MESSAGE, CONTEXT, &signature).is_err());

    for length in [0, 1, SIGNATURE_BYTES - 1] {
        assert!(verify(&public_key, &MESSAGE, CONTEXT, &signature[..length]).is_err());
    }
    let mut extended = signature;
    extended.push(0);
    assert!(verify(&public_key, &MESSAGE, CONTEXT, &extended).is_err());
}

#[test]
fn empty_messages_and_context_boundaries_work_with_a_reusable_key() {
    let public_key = bonsai_key();
    let key = key();
    for context in [b"".as_slice(), &[5; 255]] {
        let signature = key.sign(b"", context).unwrap();
        assert!(verify(&public_key, b"", context, &signature).is_ok());
        assert!(verify(&public_key, b"changed", context, &signature).is_err());
    }
    assert!(key.sign(&MESSAGE, &[5; 256]).is_err());
    let signature = key.sign(&MESSAGE, CONTEXT).unwrap();
    assert!(verify(&public_key, &MESSAGE, &[5; 256], &signature).is_err());
}

#[test]
fn signatures_are_canonical_for_both_key_modes() {
    for mode in [KeyMode::Regular, KeyMode::Custody] {
        let signing_key = SigningKey::from_seed(mode, SEED);
        let public_key = signing_key.public_key();
        let signature = signing_key.sign(&MESSAGE, CONTEXT).unwrap();
        assert!(is_canonical(&public_key, &MESSAGE, CONTEXT, &signature));
    }
}

#[test]
fn pre_release_check_rejects_and_wipes_faulted_signatures() {
    let public_key = bonsai_key();
    let original: [u8; SIGNATURE_BYTES] = key()
        .sign(&MESSAGE, CONTEXT)
        .unwrap()
        .try_into()
        .expect("signature has exact length");

    let mut valid = original;
    assert_eq!(
        check_and_release(&public_key, &MESSAGE, CONTEXT, &mut valid).unwrap(),
        original
    );

    // Fault the randomizer, a FORS secret, and the last hypertree node.
    for position in [0, 20, SIGNATURE_BYTES - 1] {
        let mut faulted = original;
        faulted[position] ^= 1;
        assert_eq!(
            check_and_release(&public_key, &MESSAGE, CONTEXT, &mut faulted),
            Err(super::Error)
        );
        assert_eq!(faulted, [0u8; SIGNATURE_BYTES]);
    }

    let mut wrong_message = original;
    assert_eq!(
        check_and_release(&public_key, &[43; 32], CONTEXT, &mut wrong_message),
        Err(super::Error)
    );
    assert_eq!(wrong_message, [0u8; SIGNATURE_BYTES]);

    let mut wrong_context = original;
    assert_eq!(
        check_and_release(
            &public_key,
            &MESSAGE,
            b"another context",
            &mut wrong_context
        ),
        Err(super::Error)
    );
    assert_eq!(wrong_context, [0u8; SIGNATURE_BYTES]);

    let mut wrong_key = public_key;
    wrong_key[0] ^= 1;
    let mut sig_for_wrong_key = original;
    assert_eq!(
        check_and_release(&wrong_key, &MESSAGE, CONTEXT, &mut sig_for_wrong_key),
        Err(super::Error)
    );
    assert_eq!(sig_for_wrong_key, [0u8; SIGNATURE_BYTES]);
}
