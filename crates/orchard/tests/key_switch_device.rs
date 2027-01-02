//! Runs the key switch authorization prover in the feature set that a hardware wallet
//! builds, through the public interface alone.
//!
//! A device builds `key-switch-device` without the default features. Hinoki then has no
//! `std`: it proves on one thread, and one proof at a time in the whole program. A host
//! can't run the device's target, and the crate's own device tests verify their proofs,
//! which takes `std`. So CI runs this test in the device's feature set on the host.
//!
//! Nothing verifies a proof without `std`, so the test pins one. Under a generator that
//! gives the same bytes each time the prover makes the same proof, and [`PROOF_DIGEST`]
//! is its digest. A build with `recovery-circuit` also verifies that proof as a phone
//! does. Both builds make the pinned proof, so the device's build makes one that a phone
//! accepts.

use std::{
    env, fs,
    sync::atomic::{AtomicUsize, Ordering},
};

#[cfg(feature = "recovery-circuit")]
use orchard::{
    circuit::{KeySwitchAuthKey, KeySwitchAuthProof},
    hardware_wallet::KeyCommitment,
    keys::FullViewingKey,
};
use orchard::{
    hardware_wallet::{
        KeyCommitmentExtra, KeyCommitmentTrapdoor,
        device::{Device, KEY, KeySwitchDeviceKey, ProveError},
    },
    keys::SpendingKey,
};

/// The file of [`PROOF_DIGEST`], from the crate's root.
const PROOF_DIGEST_PATH: &str =
    "src/circuit_data/circuit_device_proof_digest_ironwood_key_switch_authorization";

/// The byte length of [`PROOF_DIGEST`], a BLAKE2b-256 digest.
const PROOF_DIGEST_BYTES: usize = 32;

/// The BLAKE2b-256 digest of the proof that [`prove`] makes with [`FIXED`]. It changes
/// with the statement, with the shipped key and with the bytes that Hinoki's prover
/// writes. Setting `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` writes it again from the
/// key that this build compiled in, so write the key before it.
const PROOF_DIGEST: &[u8; PROOF_DIGEST_BYTES] = include_bytes!(
    "../src/circuit_data/circuit_device_proof_digest_ironwood_key_switch_authorization"
);

/// The byte that fills the spending key of the pinned proof. Any valid key would do, and
/// any `extra`, trapdoor and message, which the bytes below fill.
const SPENDING_KEY_BYTE: u8 = 7;
/// See [`SPENDING_KEY_BYTE`].
const EXTRA_BYTE: u8 = 1;
/// See [`SPENDING_KEY_BYTE`].
const TRAPDOOR_BYTE: u8 = 2;
/// See [`SPENDING_KEY_BYTE`].
const MESSAGE_BYTE: u8 = 3;
/// The byte that fills each seed that [`FIXED`] gives.
const SEED_BYTE: u8 = 0x5a;

/// A device whose generator gives the same bytes each time, so that it makes the same
/// proof each time, and that lends no cache.
const FIXED: Device = Device {
    fill_random: |seed| {
        seed.fill(SEED_BYTE);
        true
    },
    image_cache_buffers: |_| Vec::new(),
};

/// The proofs that [`NESTING`] started while another ran.
static NESTED: AtomicUsize = AtomicUsize::new(0);
/// Those of [`NESTED`] that were not refused.
static NESTED_PROVED: AtomicUsize = AtomicUsize::new(0);

/// [`FIXED`], with a generator that starts another proof before it gives each seed.
const NESTING: Device = Device {
    fill_random: |seed| {
        NESTED.fetch_add(1, Ordering::Relaxed);
        if prove(FIXED).is_ok() {
            NESTED_PROVED.fetch_add(1, Ordering::Relaxed);
        }
        (FIXED.fill_random)(seed)
    },
    ..FIXED
};

/// The spending key of the pinned proof.
fn spending_key() -> SpendingKey {
    SpendingKey::from_bytes([SPENDING_KEY_BYTE; _]).unwrap()
}

/// The `extra` of the pinned proof.
fn extra() -> KeyCommitmentExtra {
    KeyCommitmentExtra::from_bytes([EXTRA_BYTE; _])
}

/// The trapdoor of the pinned proof.
fn trapdoor() -> KeyCommitmentTrapdoor {
    KeyCommitmentTrapdoor::from_bytes([TRAPDOOR_BYTE; _])
}

/// Decodes the shipped key and proves the pinned proof's statement with `device`.
fn prove(device: Device) -> Result<Vec<u8>, ProveError> {
    let key = KeySwitchDeviceKey::decode(KEY).map_err(ProveError::Failed)?;
    key.synthesize(&spending_key(), &extra(), &trapdoor(), &[MESSAGE_BYTE; _])
        .map_err(ProveError::Failed)?
        .prove(&key, device)
}

/// One test makes every proof here. Without `std` only one proof runs in the whole
/// program, so tests that proved on two threads would refuse each other.
#[test]
fn a_device_build_proves_the_pinned_proof() {
    let proof = prove(FIXED).unwrap();
    let digest = blake2b_simd::Params::new()
        .hash_length(PROOF_DIGEST_BYTES)
        .hash(&proof);
    if env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
        fs::write(PROOF_DIGEST_PATH, digest.as_bytes()).expect("write the proof's digest");
        return;
    }
    assert_eq!(
        digest.as_bytes(),
        PROOF_DIGEST,
        "the proof is not the pinned one"
    );

    #[cfg(feature = "recovery-circuit")]
    {
        let fvk = FullViewingKey::from(&spending_key());
        let commitment = KeyCommitment::derive(&fvk, &extra(), &trapdoor());
        let pinned = KeySwitchAuthProof::from_bytes(proof.clone());
        let phone = KeySwitchAuthKey::new().unwrap();
        assert!(phone.verify(&commitment, &[MESSAGE_BYTE; _], &pinned));
    }

    let failing = Device {
        fill_random: |_| false,
        ..FIXED
    };
    assert!(matches!(prove(failing), Err(ProveError::Failed(_))));

    #[cfg(feature = "test-rigidity")]
    {
        use orchard::hardware_wallet::device::PublicAbort;

        // A retryable abort consumes the witness. Synthesize a fresh witness before
        // calling the device prover again.
        let key = KeySwitchDeviceKey::decode(KEY).unwrap();
        let sk = spending_key();
        let extra = extra();
        let trapdoor = trapdoor();
        let first_witness = key
            .synthesize(&sk, &extra, &trapdoor, &[MESSAGE_BYTE; _])
            .unwrap();
        assert!(matches!(
            hinoki::testing::with_zero_opening_coin_once(|| first_witness.prove(&key, FIXED)),
            Err(ProveError::Retryable(PublicAbort::ZeroCoin))
        ));
        let retry_witness = key
            .synthesize(&sk, &extra, &trapdoor, &[MESSAGE_BYTE; _])
            .unwrap();
        assert_eq!(retry_witness.prove(&key, FIXED).unwrap(), proof);
    }

    // A proof that starts while another runs is refused, and leaves that one as it was.
    assert_eq!(prove(NESTING).unwrap(), proof);
    assert_ne!(NESTED.load(Ordering::Relaxed), 0);
    assert_eq!(NESTED_PROVED.load(Ordering::Relaxed), 0);
}
