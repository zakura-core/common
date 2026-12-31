//! Lean exports of the stored Recovery proof and the verifier's rejection cases.
//!
//! Each driver runs without a prover and optionally writes its output to the path in the
//! corresponding environment variable. The captures use Common's pinned two-note key and
//! its BLAKE2s-based Hinoki verifier. For example, to write the accepting run:
//!
//! ```text
//! ORCHARD_LEAN_RECOVERY_FIXTURE_OUT=Fixture.lean \
//!   cargo test --locked --release -p zakura-orchard --lib --features recovery-fingerprint \
//!   recovery_fingerprint_capture
//! ```
//!
//! A capture is a run of the Hinoki verifier alone. Recovery checks its public inputs before
//! that verifier runs, and its rule that the nullifiers differ is no part of a capture: the
//! stored inputs pass it when they are loaded, and the rejected instance fails Hinoki's own
//! check of a limb's width.

use alloc::{string::String, vec::Vec};
use std::fs;

use hinoki::{
    HinokiKey, HinokiProof,
    fingerprint::{KEY_FILE_MAGIC, Stage, TranscriptEvent, VerifierCapture},
};

use crate::backend::ff::PrimeField;

use super::{
    super::{
        FIELD_BYTES, Fp, PRIMARY_COLUMN, ROOT_ROW, proof::instance_refs,
        testing::join_split_fixture, tree::ROOT_LIMB_BYTES,
    },
    fixtures::stored_proof,
    recovery_key,
};

/// The name used for this circuit in the Lean fixture.
const CIRCUIT_ID: &str = "IronwoodRecovery";
/// The first bit of a selected proof message.
const LOW_BIT: u8 = 1;
/// The bit set when the case needs an out-of-range encoding.
const TOP_BIT: u8 = 1 << (u8::BITS - 1);
/// The wire width of an element of the binary field.
const BINARY_FIELD_BYTES: usize = size_of::<u128>();

struct StoredCase {
    key: &'static HinokiKey,
    instances: Vec<Vec<Fp>>,
    bytes: &'static [u8],
    proof: HinokiProof,
}

impl StoredCase {
    fn load() -> Self {
        let (_, instance) = join_split_fixture();
        let (instances, bytes) = stored_proof(&instance);
        let key = recovery_key();
        let proof = key
            .decode_proof(&instances, bytes)
            .expect("the stored proof decodes");
        Self {
            key: key.hinoki_key(),
            instances,
            bytes,
            proof,
        }
    }

    fn offset(&self, stage: Stage) -> usize {
        self.proof
            .stage_offset(self.key, stage)
            .expect("this stage reads proof bytes")
    }

    fn capture(&self, bytes: &[u8]) -> VerifierCapture {
        let proof = HinokiProof::from_bytes(self.key, bytes).expect("the proof decodes");
        self.key
            .capture_verifier(&instance_refs(&self.instances), &proof)
    }

    fn honest(&self) -> String {
        self.key.dump_hinoki_lean_fixture_honest(
            "PQZcash.Hinoki.Fixtures.Recovery.Honest",
            CIRCUIT_ID,
            &instance_refs(&self.instances),
            self.bytes,
        )
    }

    fn rejected(&self, name: &str, bytes: &[u8]) -> String {
        self.key.dump_hinoki_lean_fixture_rejected(
            &format!("PQZcash.Hinoki.Fixtures.Recovery.{name}"),
            CIRCUIT_ID,
            &instance_refs(&self.instances),
            bytes,
        )
    }
}

fn write_if_requested(variable: &str, bytes: impl AsRef<[u8]>) {
    if let Some(path) = std::env::var_os(variable) {
        fs::write(path, bytes).expect("write the Recovery verifier export");
    }
}

fn failed_work(event: &TranscriptEvent) -> bool {
    matches!(
        event,
        TranscriptEvent::Work {
            accepted: false,
            ..
        } | TranscriptEvent::CircuitWork {
            accepted: false,
            ..
        }
    )
}

fn assert_no_failed_hash_check(capture: &VerifierCapture) {
    assert!(capture.openings.iter().all(|opening| opening.accepted));
    assert!(
        !capture
            .transcripts
            .iter()
            .flat_map(|transcript| &transcript.events)
            .any(failed_work)
    );
}

#[test]
fn recovery_fingerprint_capture() {
    let case = StoredCase::load();
    let capture = case.capture(case.bytes);
    let binary = capture.claims.binary.expect("the Recovery binary claim");
    assert!(binary.terms.is_empty());
    let fixture = case.honest();
    assert!(fixture.contains(&format!(
        "keyDigest := \"{}\"",
        hex::encode(case.key.key_digest())
    )));
    assert!(fixture.contains(&format!(
        "evaluation := \"{}\"",
        hex::encode(binary.evaluation)
    )));
    assert_eq!(fixture, case.honest());
    write_if_requested("ORCHARD_LEAN_RECOVERY_FIXTURE_OUT", fixture);
}

#[test]
fn recovery_fingerprint_capture_rejected_instance() {
    let mut case = StoredCase::load();
    // The first anchor limb must fit in ROOT_LIMB_BYTES bytes.
    case.instances[PRIMARY_COLUMN][ROOT_ROW] =
        Fp::from_u128(1 << (ROOT_LIMB_BYTES * u8::BITS as usize));
    let capture = case.capture(case.bytes);
    assert_eq!(capture.rejected_in(), Some(Stage::Instance));
    assert!(capture.transcripts.is_empty());
    write_if_requested(
        "ORCHARD_LEAN_RECOVERY_REJECTED_INSTANCE_FIXTURE_OUT",
        case.rejected("RejectedInstance", case.bytes),
    );
}

/// Change the first message of a stage whose proof of work covers that message.
fn capture_rejected_work(stage: Stage, name: &str, variable: &str) {
    let case = StoredCase::load();
    let mut bytes = case.bytes.to_vec();
    bytes[case.offset(stage)] ^= LOW_BIT;
    let capture = case.capture(&bytes);
    assert_eq!(capture.rejected_in(), Some(stage));
    assert!(
        capture
            .transcripts
            .last()
            .and_then(|transcript| transcript.events.last())
            .is_some_and(failed_work)
    );
    write_if_requested(variable, case.rejected(name, &bytes));
}

#[test]
fn recovery_fingerprint_capture_rejected_work() {
    capture_rejected_work(
        Stage::CircuitWork,
        "RejectedWork",
        "ORCHARD_LEAN_RECOVERY_REJECTED_WORK_FIXTURE_OUT",
    );
}

#[test]
fn recovery_fingerprint_capture_rejected_pallas_reduction() {
    capture_rejected_work(
        Stage::PallasReduction,
        "RejectedPallasReduction",
        "ORCHARD_LEAN_RECOVERY_REJECTED_PALLAS_REDUCTION_FIXTURE_OUT",
    );
}

#[test]
fn recovery_fingerprint_capture_rejected_bit_sumcheck() {
    capture_rejected_work(
        Stage::BitSumcheck,
        "RejectedBitSumcheck",
        "ORCHARD_LEAN_RECOVERY_REJECTED_BIT_SUMCHECK_FIXTURE_OUT",
    );
}

#[test]
fn recovery_fingerprint_capture_rejected_fp64_reduction() {
    capture_rejected_work(
        Stage::Fp64Reduction,
        "RejectedFp64Reduction",
        "ORCHARD_LEAN_RECOVERY_REJECTED_FP64_REDUCTION_FIXTURE_OUT",
    );
}

#[test]
fn recovery_fingerprint_capture_rejected_ring_switch() {
    capture_rejected_work(
        Stage::RingSwitch,
        "RejectedRingSwitch",
        "ORCHARD_LEAN_RECOVERY_REJECTED_RING_SWITCH_FIXTURE_OUT",
    );
}

/// Create an invalid field encoding or an out-of-range value in a stage message.
fn capture_refused_value(
    stage: Stage,
    offset: impl FnOnce(&StoredCase) -> usize,
    name: &str,
    variable: &str,
) {
    let case = StoredCase::load();
    let mut bytes = case.bytes.to_vec();
    bytes[offset(&case)] ^= TOP_BIT;
    let capture = case.capture(&bytes);
    assert_eq!(capture.rejected_in(), Some(stage));
    assert_no_failed_hash_check(&capture);
    write_if_requested(variable, case.rejected(name, &bytes));
}

#[test]
fn recovery_fingerprint_capture_rejected_encoding() {
    capture_refused_value(
        Stage::PallasReduction,
        |case| case.offset(Stage::PallasReduction) + FIELD_BYTES - 1,
        "RejectedEncoding",
        "ORCHARD_LEAN_RECOVERY_REJECTED_ENCODING_FIXTURE_OUT",
    );
}

#[test]
fn recovery_fingerprint_capture_rejected_range() {
    capture_refused_value(
        Stage::BitSumcheck,
        |case| case.offset(Stage::BitSumcheck) + size_of::<u64>() - 1,
        "RejectedRange",
        "ORCHARD_LEAN_RECOVERY_REJECTED_RANGE_FIXTURE_OUT",
    );
}

#[test]
fn recovery_fingerprint_capture_rejected_trace() {
    capture_refused_value(
        Stage::RingSwitch,
        |case| {
            // The trace packing ends the ring switch. It sends one trace-zero element per bit
            // of a packed word, a challenge nonce, one field element and a second nonce.
            // Setting the top bit of the first element changes its trace to one.
            assert!(case.key.capture_key().compact_work);
            let traces = u128::BITS as usize * BINARY_FIELD_BYTES;
            let packing = traces + size_of::<u16>() + BINARY_FIELD_BYTES + size_of::<u16>();
            case.offset(Stage::Opening) - packing + BINARY_FIELD_BYTES - 1
        },
        "RejectedTrace",
        "ORCHARD_LEAN_RECOVERY_REJECTED_TRACE_FIXTURE_OUT",
    );
}

#[test]
fn recovery_fingerprint_capture_rejected_equation() {
    let case = StoredCase::load();
    let honest = case.capture(case.bytes);
    let last = honest.openings.last().expect("the last Merkle check");
    // The final message precedes the query nonce, the opened rows with one lane omitted,
    // the siblings and the salts.
    let suffix = size_of::<u64>()
        + last.positions.len() * (last.width - 1) * BINARY_FIELD_BYTES
        + size_of_val(last.siblings.as_slice())
        + size_of_val(last.salts.as_slice());
    let mut bytes = case.bytes.to_vec();
    bytes[case.bytes.len() - suffix - BINARY_FIELD_BYTES] ^= LOW_BIT;
    let capture = case.capture(&bytes);
    assert_eq!(capture.rejected_in(), Some(Stage::Opening));
    assert_eq!(capture.openings.len() + 1, honest.openings.len());
    assert_no_failed_hash_check(&capture);
    write_if_requested(
        "ORCHARD_LEAN_RECOVERY_REJECTED_EQUATION_FIXTURE_OUT",
        case.rejected("RejectedEquation", &bytes),
    );
}

#[test]
fn recovery_fingerprint_capture_rejected_opening() {
    let case = StoredCase::load();
    let mut bytes = case.bytes.to_vec();
    // The last opened row's salt ends the proof.
    *bytes.last_mut().unwrap() ^= LOW_BIT;
    let capture = case.capture(&bytes);
    assert_eq!(capture.rejected_in(), Some(Stage::Opening));
    assert!(
        !capture
            .openings
            .last()
            .expect("the last Merkle check ran")
            .accepted
    );
    write_if_requested(
        "ORCHARD_LEAN_RECOVERY_REJECTED_OPENING_FIXTURE_OUT",
        case.rejected("RejectedOpening", &bytes),
    );
}

/// Leave a digest in the proof that no check reads. The opening is the proof's last stream,
/// behind its length, and the decoder allows it the longest Merkle paths, so it has room for
/// one digest more than the paths of this run. Every check then passes and the verifier
/// rejects the proof for the bytes left over: the run is the accepted one but for its verdict.
#[test]
fn recovery_fingerprint_capture_rejected_trailing() {
    let case = StoredCase::load();
    let honest = case.capture(case.bytes);
    assert!(honest.accepted);
    let opening = case.offset(Stage::RingSwitch);
    let prefix = opening - size_of::<u32>();
    let length = u32::from_le_bytes(case.bytes[prefix..opening].try_into().unwrap());
    assert_eq!(opening + length as usize, case.bytes.len());
    let digest = honest.openings[0].root;
    let mut bytes = case.bytes.to_vec();
    bytes[prefix..opening].copy_from_slice(&(length + digest.len() as u32).to_le_bytes());
    bytes.extend_from_slice(&digest);
    let capture = case.capture(&bytes);
    assert_eq!(capture.rejected_in(), Some(Stage::Opening));
    assert_no_failed_hash_check(&capture);
    assert!(
        VerifierCapture {
            accepted: true,
            ..capture
        } == honest
    );
    write_if_requested(
        "ORCHARD_LEAN_RECOVERY_REJECTED_TRAILING_FIXTURE_OUT",
        case.rejected("RejectedTrailing", &bytes),
    );
}

/// Write the public key file with `ORCHARD_HINOKI_RECOVERY_KEY_OUT=recovery.key`.
#[test]
fn recovery_fingerprint_key() {
    let key = recovery_key().hinoki_key();
    let file = key.export_key();
    assert!(file.starts_with(KEY_FILE_MAGIC));
    write_if_requested("ORCHARD_HINOKI_RECOVERY_KEY_OUT", file);
}
