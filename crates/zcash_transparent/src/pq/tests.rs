use super::bonsai::*;

// Public test material only. See test_vectors/README.md for provenance and reproduction.
const SEED: &[u8; SEED_BYTES] = include_bytes!("test_vectors/bonsai_ledger.seed");
const PUBLIC_KEY: &[u8; PUBLIC_KEY_BYTES] = include_bytes!("test_vectors/bonsai_ledger.pk");
const FIXTURE_MESSAGE: &[u8] = include_bytes!("test_vectors/bonsai_ledger_130.msg");
const FIXTURE_SIGNATURE: &[u8; SIGNATURE_BYTES] =
    include_bytes!("test_vectors/bonsai_ledger_130.sig");
const MESSAGE: [u8; 32] = [42; 32];
const CONTEXT: &[u8] = b"common/bonsai/test";

fn key() -> SigningKey {
    SigningKey::from_seed(KeyMode::Regular, SEED)
}

#[test]
fn key_generation_matches_the_published_vector() {
    assert_eq!(key().public_key(), *PUBLIC_KEY);
}

#[test]
fn the_published_signature_verifies_under_the_public_key() {
    // The fixture signs its message with no context, so it is checked against the scheme
    // directly. That keeps it an independent check of the dependency this module wraps.
    assert!(zpq_blake2_160::verify(
        PUBLIC_KEY,
        FIXTURE_MESSAGE,
        FIXTURE_SIGNATURE
    ));
}

#[test]
fn a_context_binds_as_a_length_prefix() {
    let signature = key().sign(&MESSAGE, CONTEXT).unwrap();
    let mut framed = vec![u8::try_from(CONTEXT.len()).unwrap()];
    framed.extend_from_slice(CONTEXT);
    framed.extend_from_slice(&MESSAGE);
    assert!(zpq_blake2_160::verify(PUBLIC_KEY, &framed, &signature));
    assert!(verify(PUBLIC_KEY, &MESSAGE, CONTEXT, &signature).is_ok());
}

#[test]
fn modes_map_to_the_recommended_pruning_sizes() {
    assert_eq!(KeyMode::Regular.pruning_size().get(), 9);
    assert_eq!(KeyMode::HighVolume.pruning_size().get(), 16);
}

#[test]
fn the_two_modes_give_different_keys_from_one_seed() {
    let high_volume = SigningKey::from_seed(KeyMode::HighVolume, SEED).public_key();
    assert_ne!(high_volume, *PUBLIC_KEY);
    // Both modes share the public seed and differ in the root.
    assert_eq!(
        high_volume[..PUBLIC_KEY_BYTES / 2],
        PUBLIC_KEY[..PUBLIC_KEY_BYTES / 2]
    );
}

#[test]
fn altered_message_key_context_and_signature_are_rejected() {
    let signature = key().sign(&MESSAGE, CONTEXT).unwrap();
    assert!(verify(PUBLIC_KEY, &[43; 32], CONTEXT, &signature).is_err());
    for context in [b"".as_slice(), b"another context".as_slice()] {
        assert!(verify(PUBLIC_KEY, &MESSAGE, context, &signature).is_err());
    }
    let other_key = SigningKey::from_seed(KeyMode::Regular, &[7; SEED_BYTES]).public_key();
    assert!(verify(&other_key, &MESSAGE, CONTEXT, &signature).is_err());
    for position in [0, PUBLIC_KEY_BYTES - 1] {
        let mut key = *PUBLIC_KEY;
        key[position] ^= 1;
        assert!(verify(&key, &MESSAGE, CONTEXT, &signature).is_err());
    }
    // Alter the randomizer, a FORS secret, and the last hypertree node.
    for position in [0, 20, SIGNATURE_BYTES - 1] {
        let mut altered = signature.clone();
        altered[position] ^= 1;
        assert!(verify(PUBLIC_KEY, &MESSAGE, CONTEXT, &altered).is_err());
    }
}

#[test]
fn truncated_and_extended_encodings_are_rejected() {
    let signature = key().sign(&MESSAGE, CONTEXT).unwrap();
    for length in [0, 1, PUBLIC_KEY_BYTES - 1] {
        assert!(verify(&PUBLIC_KEY[..length], &MESSAGE, CONTEXT, &signature).is_err());
    }
    let mut key = PUBLIC_KEY.to_vec();
    key.push(0);
    assert!(verify(&key, &MESSAGE, CONTEXT, &signature).is_err());

    for length in [0, 1, SIGNATURE_BYTES - 1] {
        assert!(verify(PUBLIC_KEY, &MESSAGE, CONTEXT, &signature[..length]).is_err());
    }
    let mut extended = signature;
    extended.push(0);
    assert!(verify(PUBLIC_KEY, &MESSAGE, CONTEXT, &extended).is_err());
}

#[test]
fn empty_messages_and_context_boundaries_work_with_a_reusable_key() {
    let key = key();
    for context in [b"".as_slice(), &[5; 255]] {
        let signature = key.sign(b"", context).unwrap();
        assert!(verify(PUBLIC_KEY, b"", context, &signature).is_ok());
        assert!(verify(PUBLIC_KEY, b"changed", context, &signature).is_err());
    }
    assert!(key.sign(&MESSAGE, &[5; 256]).is_err());
    let signature = key.sign(&MESSAGE, CONTEXT).unwrap();
    assert!(verify(PUBLIC_KEY, &MESSAGE, &[5; 256], &signature).is_err());
}
