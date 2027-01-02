//! Checks of the key switch authorization statement against independent vectors, wrong
//! witnesses and public inputs, and a proof from the device prover.

use std::{fs, sync::OnceLock};

use crate::backend::ff::Field;

use super::*;
use crate::{
    hardware_wallet::{KEY_COMMITMENT_BYTES, TrapdoorSecret},
    note::PRF_EXPAND_PERSONALIZATION,
};

pub(crate) mod vectors;
use vectors::{TestVector, test_vectors};

const DESCRIPTION_PATH: &str =
    "src/circuit_data/circuit_description_ironwood_key_switch_authorization";
#[cfg(feature = "test-device-key")]
const DEVICE_PROOF_PATH: &str =
    "src/circuit_data/circuit_proof_test_case_ironwood_key_switch_authorization_device.bin";
/// A proof of vector 0 from the low-memory Hinoki prover, which a Keystone runs.
/// Setting `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` with the `test-device-key` feature
/// proves it again on the host, along with the key digest.
const DEVICE_PROOF: &[u8] = include_bytes!(
    "../../../../../circuit_data/circuit_proof_test_case_ironwood_key_switch_authorization_device.bin"
);

#[cfg(feature = "test-device-key")]
const DEVICE_KEY_PATH: &str =
    "src/circuit_data/circuit_device_key_ironwood_key_switch_authorization.zst";
#[cfg(feature = "test-device-key")]
const DEVICE_KEY_DIGEST_PATH: &str =
    "src/circuit_data/circuit_device_key_digest_ironwood_key_switch_authorization";
#[cfg(feature = "test-device-key")]
const DEVICE_FRAMES_PATH: &str =
    "src/circuit_data/circuit_device_frames_ironwood_key_switch_authorization.bin";
/// The zstd level of the shipped device key: the highest below zstd's ultra levels,
/// which need more memory to decode.
#[cfg(feature = "test-device-key")]
const DEVICE_KEY_ZSTD_LEVEL: i32 = 19;

/// The key, compiled once per test process.
fn key() -> &'static KeySwitchAuthKey {
    static KEY: OnceLock<KeySwitchAuthKey> = OnceLock::new();
    KEY.get_or_init(|| KeySwitchAuthKey::new().unwrap())
}

/// A vector's inputs, as the statement's types.
struct Case {
    sk: SpendingKey,
    extra: KeyCommitmentExtra,
    trapdoor: KeyCommitmentTrapdoor,
    message: [u8; KEY_SWITCH_AUTH_MESSAGE_BYTES],
    commitment: KeyCommitment,
}

impl From<&TestVector> for Case {
    fn from(vector: &TestVector) -> Self {
        Self {
            sk: SpendingKey::from_bytes(vector.sk).unwrap(),
            extra: KeyCommitmentExtra::from_bytes(vector.extra),
            trapdoor: KeyCommitmentTrapdoor::from_bytes(vector.trapdoor),
            message: vector.message,
            commitment: KeyCommitment::from_bytes(vector.commitment),
        }
    }
}

impl Case {
    /// The case of test vector `index`.
    fn vector(index: usize) -> Self {
        Self::from(&test_vectors()[index])
    }

    /// An honest proof for this case.
    fn proof(&self) -> KeySwitchAuthProof {
        key()
            .prove(&self.sk, &self.extra, &self.trapdoor, &self.message)
            .unwrap()
    }

    /// The public columns for this case's commitment and message.
    fn instance(&self) -> Vec<Vec<Fp>> {
        instance(&self.commitment, &self.message)
    }

    /// The witness and hash inputs for this case's values.
    fn witness(&self) -> (KeySwitchAuth, Vec<Vec<u8>>) {
        let fvk = FullViewingKey::from(&self.sk);
        (
            KeySwitchAuth::new(&self.sk, &self.extra, &self.trapdoor),
            preimages(&self.sk, &fvk, &self.extra, &self.trapdoor),
        )
    }
}

/// Whether Hinoki refuses to prove the witness for the public inputs, or proves
/// something that does not verify.
fn rejects(circuit: &KeySwitchAuth, preimages: &[Vec<u8>], instance: &[Vec<Fp>]) -> bool {
    !key()
        .prove_with_preimages(circuit, preimages, instance)
        .is_ok_and(|proof| key().verify_instance(instance, &proof.to_bytes()))
}

// `compile` compiles the field circuit early for the bindings of the hashes.
// If the binary circuit bound others, that work would be done twice.
#[test]
fn the_binary_circuit_binds_the_cells_of_the_hashes() {
    let hashes = captured_hashes().unwrap();
    let mut expected: Vec<_> = hashes.iter().flat_map(CapturedHash::bindings).collect();
    let mut bound: Vec<_> = binary_circuit(&hashes).unwrap().bindings().collect();
    expected.sort_unstable();
    bound.sort_unstable();
    assert!(!bound.is_empty());
    assert_eq!(bound, expected);
}

#[test]
fn key_matches_the_pinned_digest() {
    if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
        let digest = compile(PROFILE).unwrap().key_digest();
        fs::write(DESCRIPTION_PATH, digest).expect("write the key digest");
        return;
    }
    KeySwitchAuthKey::new().unwrap();
    // The digest covers the opening profile too.
    let other = OpeningProfile {
        query_grinding: PROFILE.query_grinding + 1,
        ..PROFILE
    };
    assert_ne!(compile(other).unwrap().key_digest(), KEY_DIGEST);
}

#[test]
fn commitment_matches_independent_vectors() {
    for vector in test_vectors() {
        let case = Case::from(&vector);
        let fvk = FullViewingKey::from(&case.sk);
        let commitment = KeyCommitment::derive(&fvk, &case.extra, &case.trapdoor);
        assert_eq!(commitment.to_bytes(), vector.commitment);
        assert_eq!(case.trapdoor.to_bytes(), vector.trapdoor);
    }
}

#[test]
fn trapdoor_derivation_matches_independent_vectors() {
    for vector in test_vectors() {
        let case = Case::from(&vector);
        let secret = TrapdoorSecret::from_spending_key(&case.sk);
        assert_eq!(secret.to_bytes(), vector.trapdoor_secret);
        assert_eq!(
            secret.trapdoor(&case.extra).to_bytes(),
            vector.derived_trapdoor
        );
    }
}

/// A second key switch to a new Bonsai key gets a new `r` from the same `s`.
#[test]
fn each_extra_gets_its_own_trapdoor() {
    let (first, second) = (Case::vector(0), Case::vector(1));
    let secret = TrapdoorSecret::from_spending_key(&first.sk);
    assert_ne!(
        secret.trapdoor(&first.extra).to_bytes(),
        secret.trapdoor(&second.extra).to_bytes()
    );
}

#[test]
fn proves_each_vector() {
    for vector in test_vectors() {
        let case = Case::from(&vector);
        assert!(key().verify(&case.commitment, &case.message, &case.proof()));
    }
}

#[test]
fn proof_binds_the_commitment_and_the_message() {
    let case = Case::vector(0);
    let proof = case.proof();
    let other = Case::vector(1);
    assert!(!key().verify(&other.commitment, &case.message, &proof));
    assert!(!key().verify(&case.commitment, &other.message, &proof));
    for byte in [0, KEY_COMMITMENT_BYTES - 1] {
        let mut commitment = case.commitment.to_bytes();
        commitment[byte] ^= 1;
        let commitment = KeyCommitment::from_bytes(commitment);
        assert!(!key().verify(&commitment, &case.message, &proof));
    }
    for byte in [0, KEY_SWITCH_AUTH_MESSAGE_BYTES - 1] {
        let mut message = case.message;
        message[byte] ^= 1;
        assert!(!key().verify(&case.commitment, &message, &proof));
    }

    let bytes = proof.as_bytes();
    let truncated = KeySwitchAuthProof::from_bytes(bytes[..bytes.len() - 1].to_vec());
    let extended = KeySwitchAuthProof::from_bytes([bytes, &[0]].concat());
    for malformed in [truncated, extended] {
        assert!(!key().verify(&case.commitment, &case.message, &malformed));
    }
}

#[test]
fn rejects_public_words_out_of_range_or_missing() {
    // Verification checks the public inputs' shape before it reads the proof.
    let accepts = |instance: &[Vec<Fp>]| key().key.accepts_instance(&instance_refs(instance));
    let canonical = Case::vector(0).instance();
    assert!(accepts(&canonical));
    // Each public word has one encoding: adding 2^64 to a commitment word, or 2^128
    // to a message word, leaves its low bits as they were.
    for (column, word_bytes) in [
        (COMMITMENT_COLUMN, COMMITMENT_WORD_BYTES),
        (MESSAGE_COLUMN, MESSAGE_WORD_BYTES),
    ] {
        let overflow = Fp::from(2).pow_vartime([(word_bytes * u8::BITS as usize) as u64]);
        let mut changed = canonical.clone();
        changed[column][0] += overflow;
        assert!(!accepts(&changed));
        let mut short = canonical.clone();
        short[column].pop();
        assert!(!accepts(&short));
        let mut long = canonical.clone();
        long[column].push(Fp::ZERO);
        assert!(!accepts(&long));
    }
}

#[test]
fn rejects_a_witness_that_does_not_open_the_commitment() {
    let case = Case::vector(0);
    let other = Case::vector(1);
    let wrong = [
        Case {
            sk: other.sk,
            ..Case::vector(0)
        },
        Case {
            extra: other.extra,
            ..Case::vector(0)
        },
        Case {
            trapdoor: other.trapdoor,
            ..Case::vector(0)
        },
    ];
    for (index, wrong) in wrong.iter().enumerate() {
        let (circuit, preimages) = wrong.witness();
        assert!(
            rejects(&circuit, &preimages, &case.instance()),
            "case {index}"
        );
    }
}

#[test]
fn rejects_a_hash_input_that_differs_from_its_captured_preimage() {
    let case = Case::vector(0);
    let (circuit, honest) = case.witness();
    assert!(!rejects(&circuit, &honest, &case.instance()));
    for call in 0..honest.len() {
        let mut preimages = honest.clone();
        let middle = preimages[call].len() / 2;
        preimages[call][middle] ^= 1;
        assert!(
            rejects(&circuit, &preimages, &case.instance()),
            "call {call}"
        );
    }
}

/// A prover can't commit to key bytes that its `sk` doesn't derive. The binary trace
/// hashes a commitment preimage other than the field circuit's, and the public
/// commitment is that hash, so the digest matches the public words. Only the binding
/// of the trace's input to the circuit's nibbles is left to reject the proof. The
/// test above doesn't isolate it, since there the digest fails too.
#[test]
fn rejects_a_commitment_to_bytes_the_circuit_did_not_hash() {
    let case = Case::vector(0);
    let (circuit, honest) = case.witness();
    assert!(!rejects(&circuit, &honest, &case.instance()));

    // Another wallet's viewing key in place of the prover's own.
    let victim = FullViewingKey::from(&Case::vector(1).sk);
    let forged = KeyCommitment::derive(&victim, &case.extra, &case.trapdoor);
    assert!(rejects(
        &circuit,
        &preimages(&case.sk, &victim, &case.extra, &case.trapdoor),
        &instance(&forged, &case.message),
    ));

    // One nibble at the start of the trapdoor, the domain, each key and `extra`, and
    // at the end of the preimage.
    let commitment = honest.len() - 1;
    let keys = KEY_BYTES + DOMAIN_BYTES;
    let key_bytes = FVK_BYTES / 3;
    let bytes = [
        0,
        KEY_BYTES,
        keys,
        keys + key_bytes,
        keys + 2 * key_bytes,
        keys + FVK_BYTES,
        honest[commitment].len() - 1,
    ];
    for byte in bytes {
        for nibble in [0x01, 0x10] {
            let mut preimages = honest.clone();
            preimages[commitment][byte] ^= nibble;
            let digest = blake2b_simd::Params::new()
                .personal(PRF_EXPAND_PERSONALIZATION)
                .hash(&preimages[commitment]);
            let forged = KeyCommitment::from_bytes(*digest.as_array());
            assert!(
                rejects(&circuit, &preimages, &instance(&forged, &case.message)),
                "byte {byte}, nibble {nibble:#04x}"
            );
        }
    }
}

#[test]
fn rejects_a_key_that_omits_a_delegated_hash() {
    let hashes = captured_hashes().unwrap();
    // Halo 2 requires a binding for every captured cell, so no key leaves a hash
    // for the prover to choose.
    for omitted in 0..hashes.len() {
        let mut kept = hashes.clone();
        kept.remove(omitted);
        let key = super::super::keygen_options().compile(
            ROW_LOG,
            &KeySwitchAuth::unknown(),
            TRANSCRIPT_DOMAIN,
            instance_shape(),
            binary_circuit(&kept).unwrap(),
            PROFILE,
        );
        assert!(key.is_err(), "without hash {omitted}");
    }
}

#[test]
fn verifies_a_device_proof() {
    let case = Case::vector(0);
    #[cfg(feature = "test-device-key")]
    if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
        // The pinned digest may be the one being replaced, so don't check it here.
        let device = compile(PROFILE).unwrap().into_device();
        let (circuit, preimages) = case.witness();
        let instance = case.instance();
        let instance = instance_refs(&instance);
        let bits = preimage_bits(&preimages);
        let proof = device
            .prove_circuit_with_binary(&circuit, &instance, &bits)
            .unwrap();
        fs::write(DEVICE_PROOF_PATH, proof.to_bytes()).expect("write the device proof");
        return;
    }
    let proof = KeySwitchAuthProof::from_bytes(DEVICE_PROOF.to_vec());
    assert!(key().verify(&case.commitment, &case.message, &proof));
    let other = Case::vector(1);
    assert!(!key().verify(&other.commitment, &case.message, &proof));
}

/// The verifier's run on the stored device proof, as a Lean fixture, and the key file,
/// then two runs that it rejects. `pq_shielded::fingerprints` says where they go. A device
/// made the proof, and the verifier is the one that checks every proof of this statement.
#[cfg(feature = "recovery-fingerprint")]
#[test]
fn recovery_fingerprint_key_switch_authorization() {
    let exports = crate::pq_shielded::fingerprints::Exports {
        name: "KeySwitchAuthorization",
        stem: "key_switch_authorization",
        pinned: KEY_DIGEST,
    };
    let case = Case::vector(0);
    let columns = case.instance();
    let hinoki = &key().key;
    exports.accepted(hinoki, &columns, DEVICE_PROOF);
    exports.key_file(hinoki);

    // The reductions of this key carry the nonces of their proofs of work in eight bytes,
    // where those of the Recovery key carry them in two. Each of these runs sets the top
    // bit of the first nonce of a reduction, which only the eight bytes hold, and stops at
    // that proof of work.
    use hinoki::fingerprint::{Stage, TranscriptEvent};
    assert!(!hinoki.capture_key().compact_work);
    let proof = HinokiProof::from_bytes(hinoki, DEVICE_PROOF).expect("the stored proof decodes");
    let honest = hinoki.capture_verifier(&instance_refs(&columns), &proof);
    let offset = |stage| {
        proof
            .stage_offset(hinoki, stage)
            .expect("the part of a stage")
    };
    let reductions = [
        (
            "RejectedFp64Reduction",
            Stage::Fp64Reduction,
            Stage::RingSwitch,
            "Halo2 BitZ reduction v2",
        ),
        (
            "RejectedRingSwitch",
            Stage::RingSwitch,
            Stage::Opening,
            "Halo2 BitZ ring switch v2",
        ),
    ];
    for (fixture, stage, next, domain) in reductions {
        let transcript = honest.transcripts.iter().find(|t| t.domain == domain);
        let transcript = transcript.expect("the transcript of the stage");
        let first = |event| matches!(event, &TranscriptEvent::Work { .. });
        let at = (transcript.events.iter().position(first)).expect("a proof of work");
        let TranscriptEvent::Work { nonce, .. } = transcript.events[at] else {
            unreachable!()
        };
        // The nonce is in the part of the proof that the stage reads, in eight bytes.
        let part = &DEVICE_PROOF[offset(stage)..offset(next)];
        let place = part
            .windows(size_of::<u64>())
            .position(|bytes| bytes == nonce.to_le_bytes())
            .expect("the nonce in the proof");
        let mut bytes = DEVICE_PROOF.to_vec();
        bytes[offset(stage) + place + size_of::<u64>() - 1] ^= 1 << 7;
        let changed = HinokiProof::from_bytes(hinoki, &bytes).expect("the proof decodes");
        let capture = hinoki.capture_verifier(&instance_refs(&columns), &changed);
        assert_eq!(capture.rejected_in(), Some(stage));
        let events = &capture
            .transcripts
            .last()
            .expect("the stage's transcript")
            .events;
        assert_eq!(events.len(), at + 1);
        assert!(matches!(
            events[at],
            TranscriptEvent::Work { nonce, accepted: false, .. } if nonce > u64::from(u16::MAX)
        ));
        exports.rejected(hinoki, &columns, &bytes, fixture, stage);
    }
}

/// The device's shipped key and schedule frames are this statement's. Setting
/// `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` writes them again.
#[cfg(feature = "test-device-key")]
#[test]
fn device_key_matches_the_statement() {
    use crate::hardware_wallet::device::{FRAMES, KEY, key_bytes_digest};

    let (key, frames) = compile(PROFILE)
        .unwrap()
        .into_device()
        .into_bytes_and_frames();
    if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
        let packed = zstd::bulk::compress(&key, DEVICE_KEY_ZSTD_LEVEL).unwrap();
        fs::write(DEVICE_KEY_DIGEST_PATH, key_bytes_digest(&packed).as_bytes())
            .expect("write the device key's digest");
        fs::write(DEVICE_KEY_PATH, packed).expect("write the device key");
        fs::write(DEVICE_FRAMES_PATH, frames).expect("write the device frames");
        return;
    }
    assert_eq!(zstd::bulk::decompress(KEY, key.len()).unwrap(), key);
    // The device needs only what the frames decode to, and zstd can compress the same
    // chunk to other bytes from one of its versions to the next.
    assert_eq!(decoded_frames(FRAMES), decoded_frames(&frames));
}

/// Each frame of a frames file, decoded. The file holds the frame count, each frame's
/// length and the frames, lengths as little-endian `u32`.
#[cfg(feature = "test-device-key")]
fn decoded_frames(file: &[u8]) -> Vec<Vec<u8>> {
    const LENGTH_BYTES: usize = size_of::<u32>();
    let word =
        |at: usize| u32::from_le_bytes(file[at..at + LENGTH_BYTES].try_into().unwrap()) as usize;
    let count = word(0);
    let mut start = LENGTH_BYTES * (1 + count);
    let mut frames = Vec::with_capacity(count);
    for frame in 0..count {
        let end = start + word(LENGTH_BYTES * (1 + frame));
        frames.push(zstd::stream::decode_all(&file[start..end]).expect("a zstd frame"));
        start = end;
    }
    assert_eq!(start, file.len(), "bytes follow the last frame");
    frames
}

#[cfg(feature = "test-rigidity")]
mod statement_tests;
