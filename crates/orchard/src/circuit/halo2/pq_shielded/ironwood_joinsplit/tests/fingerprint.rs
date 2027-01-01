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
//! `ORCHARD_LEAN_RECOVERY_FIXTURE_DIR` writes every export into one directory, each under
//! the name of its fixture, and the key as `recovery.key`. CI does that and compares the
//! files with the digests in `.github/fixtures/recovery-verifier.sha256`, so a change to an
//! exported byte shows there. To write the digests again after such a change:
//!
//! ```text
//! ORCHARD_LEAN_RECOVERY_FIXTURE_DIR=$PWD/fixtures \
//!   cargo test --locked --release -p zakura-orchard --lib --features recovery-fingerprint \
//!   recovery_fingerprint
//! (cd fixtures && sha256sum *.lean recovery.key)
//! ```
//!
//! A capture is a run of the Hinoki verifier alone. Recovery checks its public inputs before
//! that verifier runs, and its rule that the nullifiers differ is no part of a capture: the
//! stored inputs pass it when they are loaded, and the rejected instances fail Hinoki's own
//! checks of a limb's width and of the number of columns.
//!
//! A rejected run ends at its first failed check. The rejected fixtures end:
//!
//! * at public inputs that the key does not take: a limb that is too wide
//!   (`RejectedInstance`) and a missing column (`RejectedShape`);
//! * at a proof of work, in every stage that has one: `RejectedWork`,
//!   `RejectedPallasReduction`, `RejectedBitSumcheck`, `RejectedFp64Reduction`,
//!   `RejectedRingSwitch` at the start of the ring switch, `RejectedRingSwitchSumcheck` once
//!   the ring switch has batched its claims, and `RejectedOpeningWork`;
//! * at a value that the verifier refuses as it reads it, with no hash check failed:
//!   `RejectedEncoding`, `RejectedRange` and `RejectedTrace`;
//! * at a proof of work that follows a claim handed on wrong: `RejectedPackedClaim`;
//! * in the opening: at the Merkle check of the first level (`RejectedFirstOpening`) and of
//!   the last (`RejectedOpening`), at BEEP's equation on its final message
//!   (`RejectedEquation`), and at a proof with too few bytes (`RejectedTruncated`) or too
//!   many (`RejectedTrailing`).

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
    IronwoodJoinSplit, NOTES, RecoveryKey,
    fixtures::stored_proof,
    keygen_test_guard, recovery_key,
};

/// The name used for this circuit in the Lean fixture.
const CIRCUIT_ID: &str = "IronwoodRecovery";
/// The first bit of a selected proof message.
const LOW_BIT: u8 = 1;
/// The bit set when the case needs an out-of-range encoding.
const TOP_BIT: u8 = 1 << (u8::BITS - 1);
/// The wire width of an element of the binary field.
const BINARY_FIELD_BYTES: usize = size_of::<u128>();
/// The variable that names a directory for every export, each under its own name.
const DIRECTORY: &str = "ORCHARD_LEAN_RECOVERY_FIXTURE_DIR";
/// The domain of the transcript of BEEP's opening.
const OPENING_TRANSCRIPT: &str = "Halo2 BEEP opening v2";
/// The names that a fixture has for the stages, in the verifier's order.
const STAGE_NAMES: [&str; Stage::ALL.len()] = [
    ".publicInputs",
    ".circuitWork",
    ".pallasReduction",
    ".bitSumcheck",
    ".fp64Reduction",
    ".ringSwitch",
    ".opening",
];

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

    /// Export the run on these bytes as the fixture `name` of a run that stops in `stage`.
    fn export_rejected(&self, name: &str, variable: &str, stage: Stage, bytes: &[u8]) {
        let fixture = self.rejected(name, bytes);
        assert_stages(&fixture, stage);
        assert!(fixture.contains("theorem capture_rejected : capture.accepted = false := rfl\n"));
        write_if_requested(variable, &format!("{name}.lean"), fixture);
    }

    /// The offset of the only place in the opening's part of the proof that holds `bytes`.
    fn offset_in_opening(&self, bytes: &[u8]) -> usize {
        let start = self.offset(Stage::Opening);
        let windows = self.bytes[start..].windows(bytes.len());
        let mut places = (windows.enumerate()).filter(|(_, window)| *window == bytes);
        let (place, _) = places.next().expect("the proof holds the bytes");
        assert!(places.next().is_none(), "the proof holds the bytes once");
        start + place
    }

    /// The length of the trace packing, which ends the ring switch. It sends one trace-zero
    /// element per bit of a packed word, a challenge nonce, one field element and a second
    /// nonce.
    fn trace_packing_len(&self) -> usize {
        assert!(self.key.capture_key().compact_work);
        let traces = u128::BITS as usize * BINARY_FIELD_BYTES;
        traces + size_of::<u16>() + BINARY_FIELD_BYTES + size_of::<u16>()
    }
}

/// Write an export to the path that `variable` names, and as `file` into the directory that
/// [`DIRECTORY`] names, for each of the two that is set.
fn write_if_requested(variable: &str, file: &str, bytes: impl AsRef<[u8]>) {
    if let Some(path) = std::env::var_os(variable) {
        fs::write(path, &bytes).expect("write the Recovery verifier export");
    }
    if let Some(directory) = std::env::var_os(DIRECTORY) {
        let directory = std::path::PathBuf::from(directory);
        fs::create_dir_all(&directory).expect("make the directory of the exports");
        fs::write(directory.join(file), &bytes).expect("write the Recovery verifier export");
    }
}

/// Check the stages that a fixture records: those up to `last`, in which a rejected run
/// stopped.
fn assert_stages(fixture: &str, last: Stage) {
    let entered = 1
        + (Stage::ALL.iter())
            .position(|&stage| stage == last)
            .expect("a stage of the verifier");
    let stages = STAGE_NAMES[..entered].join(", ");
    assert!(
        fixture.contains(&format!("\n  stages := [{stages}]\n")),
        "the run must go through the stages {stages}"
    );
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
    // The Recovery key has compact proofs of work in its reductions.
    assert!(fixture.contains(", compactWork := true }\n"));
    assert!(fixture.contains(&format!(
        "evaluation := \"{}\"",
        hex::encode(binary.evaluation)
    )));
    assert_stages(&fixture, Stage::Opening);
    assert!(fixture.contains("theorem capture_accepted : capture.accepted = true := rfl\n"));
    assert_eq!(fixture, case.honest());
    write_if_requested("ORCHARD_LEAN_RECOVERY_FIXTURE_OUT", "Honest.lean", fixture);
}

/// A verifier holds the key with its witness program released, and the captures are of the
/// full key. The two record the same run, of the stored proof and of one that they reject.
#[test]
fn recovery_fingerprint_capture_of_the_verification_only_key() {
    let case = StoredCase::load();
    let verifier = {
        let _guard = keygen_test_guard();
        RecoveryKey::<NOTES>::from_circuit(&IronwoodJoinSplit::unknown()).unwrap()
    }
    .into_hinoki_verifier();
    assert_eq!(verifier.key_digest(), case.key.key_digest());
    let instances = instance_refs(&case.instances);
    let mut rejected = case.bytes.to_vec();
    *rejected.last_mut().unwrap() ^= LOW_BIT;
    for bytes in [case.bytes, &rejected] {
        let proof = HinokiProof::from_bytes(case.key, bytes).expect("the proof decodes");
        let capture = verifier.capture_verifier(&instances, &proof);
        assert_eq!(capture.accepted, verifier.verify(&instances, &proof));
        assert!(capture == case.key.capture_verifier(&instances, &proof));
    }
}

/// Each exporter refuses a run of the other kind, so a fixture cannot claim the wrong mode.
#[test]
fn recovery_fingerprint_exporters_check_their_mode() {
    let case = StoredCase::load();
    let mut rejected = case.bytes.to_vec();
    rejected[case.offset(Stage::CircuitWork)] ^= LOW_BIT;
    let refused = |export: &dyn Fn() -> String| {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(export)).is_err()
    };
    assert!(refused(&|| {
        case.key.dump_hinoki_lean_fixture_honest(
            "PQZcash.Hinoki.Fixtures.Recovery.Test",
            CIRCUIT_ID,
            &instance_refs(&case.instances),
            &rejected,
        )
    }));
    assert!(refused(&|| case.rejected("Test", case.bytes)));
    // A refused export leaves no capture recording.
    assert!(case.capture(case.bytes).accepted);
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
    case.export_rejected(
        "RejectedInstance",
        "ORCHARD_LEAN_RECOVERY_REJECTED_INSTANCE_FIXTURE_OUT",
        Stage::Instance,
        case.bytes,
    );
}

/// Public inputs of a shape that the key does not take: the key has three columns, and
/// these lack the last. The verifier refuses them before it hashes anything, as it does a
/// limb that is too wide.
#[test]
fn recovery_fingerprint_capture_rejected_shape() {
    let mut case = StoredCase::load();
    assert!(case.instances.pop().is_some());
    let capture = case.capture(case.bytes);
    assert_eq!(capture.rejected_in(), Some(Stage::Instance));
    assert!(capture.transcripts.is_empty());
    case.export_rejected(
        "RejectedShape",
        "ORCHARD_LEAN_RECOVERY_REJECTED_SHAPE_FIXTURE_OUT",
        Stage::Instance,
        case.bytes,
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
    case.export_rejected(name, variable, stage, &bytes);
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

/// Change the first message of the ring switch's own sumcheck. The stage starts with the
/// binary circuit, whose claim it batches with the arithmetic one and for whose bindings it
/// samples a seed. Its own part ends it: two coefficients and a nonce for each round of its
/// sumcheck, then the trace packing. So this run has the binary and the batched claim, and
/// stops at a proof of work before the verifier reads a byte of the binding weights.
#[test]
fn recovery_fingerprint_capture_rejected_ring_switch_sumcheck() {
    let case = StoredCase::load();
    let rounds = case.key.capture_key().log_bits;
    let round = 2 * BINARY_FIELD_BYTES + size_of::<u16>();
    let sumcheck = case.offset(Stage::Opening) - case.trace_packing_len() - rounds * round;
    let mut bytes = case.bytes.to_vec();
    bytes[sumcheck] ^= LOW_BIT;
    let capture = case.capture(&bytes);
    assert_eq!(capture.rejected_in(), Some(Stage::RingSwitch));
    let last = capture.transcripts.last().expect("the ring switch");
    assert!(last.events.last().is_some_and(failed_work));
    let claims = &capture.claims;
    assert!(claims.binary.is_some() && claims.batched.is_some() && claims.packed.is_none());
    let weights = capture.binding_weights.as_ref().expect("the seed");
    assert!(weights.output.is_empty());
    case.export_rejected(
        "RejectedRingSwitchSumcheck",
        "ORCHARD_LEAN_RECOVERY_REJECTED_RING_SWITCH_SUMCHECK_FIXTURE_OUT",
        Stage::RingSwitch,
        &bytes,
    );
}

/// Hand BEEP a packed claim that is not the honest one. The ring switch ends with a field
/// element and a nonce whose proof of work asks for two bits, so one changed bit in four
/// of that element passes it. The ring switch then finishes with another target and
/// another context, and BEEP's first proof of work, which follows both, fails. This takes
/// the first such bit. Every claim before the packed one is the honest run's.
#[test]
fn recovery_fingerprint_capture_rejected_packed_claim() {
    let case = StoredCase::load();
    let honest = case.capture(case.bytes);
    let end = case.offset(Stage::Opening) - size_of::<u16>();
    let element = end - BINARY_FIELD_BYTES;
    let handed_on = |bit: usize| {
        let mut bytes = case.bytes.to_vec();
        bytes[element + bit / 8] ^= 1 << (bit % 8);
        let capture = case.capture(&bytes);
        (capture.rejected_in() == Some(Stage::Opening)).then_some((bytes, capture))
    };
    let (bytes, capture) = (0..u128::BITS as usize)
        .find_map(handed_on)
        .expect("a change that the ring switch's last proof of work lets through");
    let (claims, expected) = (&capture.claims, &honest.claims);
    let packed = claims.packed.as_ref().expect("the packed claim");
    let honest_packed = expected.packed.as_ref().expect("the honest packed claim");
    assert!(packed.target != honest_packed.target && packed.context != honest_packed.context);
    assert!(claims.pallas == expected.pallas && claims.bits == expected.bits);
    assert!(claims.arithmetic == expected.arithmetic && claims.binary == expected.binary);
    assert!(claims.batched == expected.batched && claims.levels.is_empty());
    let opening = capture
        .transcripts
        .iter()
        .find(|t| t.domain == OPENING_TRANSCRIPT);
    let opening = opening.expect("the opening transcript");
    assert!(opening.events.last().is_some_and(failed_work));
    case.export_rejected(
        "RejectedPackedClaim",
        "ORCHARD_LEAN_RECOVERY_REJECTED_PACKED_CLAIM_FIXTURE_OUT",
        Stage::Opening,
        &bytes,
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
    case.export_rejected(name, variable, stage, &bytes);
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
            // Setting the top bit of the first element of the trace packing changes its
            // trace to one.
            case.offset(Stage::Opening) - case.trace_packing_len() + BINARY_FIELD_BYTES - 1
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
    case.export_rejected(
        "RejectedEquation",
        "ORCHARD_LEAN_RECOVERY_REJECTED_EQUATION_FIXTURE_OUT",
        Stage::Opening,
        &bytes,
    );
}

/// Change the nonce of BEEP's first proof of work, with which its part of the proof starts.
/// The run has the packed claim and the transcript of the witness binding, and stops before
/// the first level: it has no claim of a level and no Merkle check.
#[test]
fn recovery_fingerprint_capture_rejected_opening_work() {
    let case = StoredCase::load();
    let honest = case.capture(case.bytes);
    let mut bytes = case.bytes.to_vec();
    bytes[case.offset(Stage::Opening)] ^= LOW_BIT;
    let capture = case.capture(&bytes);
    assert_eq!(capture.rejected_in(), Some(Stage::Opening));
    assert_eq!(capture.transcripts.len(), honest.transcripts.len());
    let opening = capture
        .transcripts
        .iter()
        .find(|t| t.domain == OPENING_TRANSCRIPT);
    let opening = opening.expect("the opening transcript");
    assert!(opening.events.last().is_some_and(failed_work));
    assert!(capture.claims.packed == honest.claims.packed);
    assert!(capture.claims.levels.is_empty() && capture.openings.is_empty());
    case.export_rejected(
        "RejectedOpeningWork",
        "ORCHARD_LEAN_RECOVERY_REJECTED_OPENING_WORK_FIXTURE_OUT",
        Stage::Opening,
        &bytes,
    );
}

/// Change the first row that the first level opens. That level's tree has no salts, and its
/// rows are in the proof as the verifier hashes them. Every proof of work before the check
/// passes, and the run stops at the first of its two Merkle checks.
#[test]
fn recovery_fingerprint_capture_rejected_first_opening() {
    let case = StoredCase::load();
    let honest = case.capture(case.bytes);
    let first = honest.openings.first().expect("the first Merkle check");
    assert!(first.salts.is_empty() && honest.openings.len() > 1);
    let mut bytes = case.bytes.to_vec();
    bytes[case.offset_in_opening(&first.rows[0])] ^= LOW_BIT;
    let capture = case.capture(&bytes);
    assert_eq!(capture.rejected_in(), Some(Stage::Opening));
    let [opening] = &capture.openings[..] else {
        panic!("the run stops at its first Merkle check")
    };
    assert!(!opening.accepted && opening.rows != first.rows);
    assert!(opening.siblings == first.siblings && opening.positions == first.positions);
    assert_eq!(capture.claims.levels, honest.claims.levels[..1]);
    assert!(
        !capture
            .transcripts
            .iter()
            .flat_map(|transcript| &transcript.events)
            .any(failed_work)
    );
    case.export_rejected(
        "RejectedFirstOpening",
        "ORCHARD_LEAN_RECOVERY_REJECTED_FIRST_OPENING_FIXTURE_OUT",
        Stage::Opening,
        &bytes,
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
    case.export_rejected(
        "RejectedOpening",
        "ORCHARD_LEAN_RECOVERY_REJECTED_OPENING_FIXTURE_OUT",
        Stage::Opening,
        &bytes,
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
    case.export_rejected(
        "RejectedTrailing",
        "ORCHARD_LEAN_RECOVERY_REJECTED_TRAILING_FIXTURE_OUT",
        Stage::Opening,
        &bytes,
    );
}

/// Leave the proof a digest short. The decoder allows an opening the shortest Merkle paths
/// too, so the proof without its last salt decodes. The run is the accepted one until the
/// verifier reads the salts of the last level, which the proof no longer holds: it has the
/// claim of that level and not its Merkle check, and no hash check of it failed.
#[test]
fn recovery_fingerprint_capture_rejected_truncated() {
    let case = StoredCase::load();
    let honest = case.capture(case.bytes);
    assert!(honest.accepted);
    let last = honest.openings.last().expect("the last Merkle check");
    let salt = last.salts.last().expect("the last level's tree has salts");
    let opening = case.offset(Stage::RingSwitch);
    let prefix = opening - size_of::<u32>();
    let length = u32::from_le_bytes(case.bytes[prefix..opening].try_into().unwrap());
    let mut bytes = case.bytes.to_vec();
    bytes.truncate(case.bytes.len() - salt.len());
    assert_eq!(case.bytes[bytes.len()..], salt[..]);
    bytes[prefix..opening].copy_from_slice(&(length - salt.len() as u32).to_le_bytes());
    let capture = case.capture(&bytes);
    assert_eq!(capture.rejected_in(), Some(Stage::Opening));
    assert_no_failed_hash_check(&capture);
    assert!(capture.transcripts == honest.transcripts && capture.claims == honest.claims);
    assert_eq!(
        capture.openings,
        honest.openings[..honest.openings.len() - 1]
    );
    case.export_rejected(
        "RejectedTruncated",
        "ORCHARD_LEAN_RECOVERY_REJECTED_TRUNCATED_FIXTURE_OUT",
        Stage::Opening,
        &bytes,
    );
}

/// Write the public key file with `ORCHARD_HINOKI_RECOVERY_KEY_OUT=recovery.key`.
///
/// The file has five sections: what the key digest hashes, what the circuit digest hashes,
/// and the encodings of the Pallas relation, of the binary circuit and of its placement.
/// The first hashes to the digest that the circuit description pins. The circuit digest
/// takes each of the last three as the digests of its chunks of 64 KiB, each behind a 1,
/// then a 0 and the section's length, so the second section holds exactly that of each.
#[test]
fn recovery_fingerprint_key() {
    let key = recovery_key().hinoki_key();
    let file = key.export_key();
    let mut rest = file
        .strip_prefix(KEY_FILE_MAGIC)
        .expect("the magic of a key file");
    let sections: [&[u8]; 5] = core::array::from_fn(|_| {
        let (len, tail) = rest.split_at(size_of::<u64>());
        let (section, tail) = tail.split_at(u64::from_le_bytes(len.try_into().unwrap()) as usize);
        rest = tail;
        section
    });
    assert!(rest.is_empty());
    let [key_input, circuit_input, fields, binary, placement] = sections;
    let digest = |label: &str, input: &[u8]| {
        *blake2s_simd::Params::new()
            .personal(b"HinokiS1")
            .to_state()
            .update(&(label.len() as u64).to_le_bytes())
            .update(label.as_bytes())
            .update(input)
            .finalize()
            .as_array()
    };
    assert_eq!(
        &digest("zcash/halo2-hinoki/key/v3", key_input),
        include_bytes!("../../../../../circuit_data/circuit_description_ironwood_recovery")
    );
    assert_eq!(
        digest("zcash/halo2-bitz/native-pallas-key/v1", circuit_input),
        key.circuit_digest()
    );
    for section in [fields, binary, placement] {
        assert!(!section.is_empty());
        let mut held = Vec::new();
        for chunk in section.chunks(1 << 16) {
            held.push(1);
            let digest = blake2s_simd::Params::new()
                .personal(b"HinokiKC")
                .hash(chunk);
            held.extend_from_slice(digest.as_bytes());
        }
        held.push(0);
        held.extend_from_slice(&(section.len() as u64).to_le_bytes());
        assert!(
            circuit_input.windows(held.len()).any(|bytes| bytes == held),
            "the circuit input holds the digests of a section's chunks"
        );
    }
    write_if_requested("ORCHARD_HINOKI_RECOVERY_KEY_OUT", "recovery.key", file);
}
