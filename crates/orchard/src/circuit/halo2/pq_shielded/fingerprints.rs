//! What the drivers of the verifier fixtures share.
//!
//! Each pinned key has a driver beside its tests, which exports the verifier's run on the
//! key's stored case as a Lean fixture, and the key as a key file. The two-note Recovery
//! key also has the rejected runs, in `ironwood_joinsplit::tests::fingerprint`, whose
//! module says how to write the exports and how CI pins them.
//!
//! An export goes to the path in its own variable, and into the directory that
//! `ORCHARD_LEAN_RECOVERY_FIXTURE_DIR` names, under the name of its key: `Payment5/Honest.lean`
//! and `Payment5/payment_5.key` for the payment of five notes. The variables of a key are
//! `ORCHARD_LEAN_<KEY>_FIXTURE_OUT` for its accepting run, `ORCHARD_LEAN_<KEY>_<RUN>_FIXTURE_OUT`
//! for a rejected one and `ORCHARD_HINOKI_<KEY>_KEY_OUT` for its key file. The key is as the
//! file of its pinned digest has it, `PAYMENT_5`, and the run as its fixture is named, with a
//! line between the words: `REJECTED_PRODUCT_LAYER`.

use alloc::{format, string::String, vec::Vec};
use std::{fs, path::PathBuf};

use hinoki::{
    HinokiKey,
    fingerprint::{KEY_FILE_MAGIC, Stage, TranscriptEvent},
};

use super::ironwood_joinsplit::proof::instance_refs;
use crate::backend::pasta_curves::pallas::Base as Fp;

/// The variable that names a directory for every export.
const DIRECTORY: &str = "ORCHARD_LEAN_RECOVERY_FIXTURE_DIR";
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

/// A pinned key, as its exports name it.
pub(super) struct Exports {
    /// The key in the namespace of a fixture and in the directory: `Payment5`.
    pub(super) name: &'static str,
    /// The key as the file of its pinned digest has it: `payment_5`.
    pub(super) stem: &'static str,
    /// The pinned digest of the key.
    pub(super) pinned: &'static [u8],
}

impl Exports {
    /// The name that the fixtures of this key carry for its circuit.
    pub(super) fn circuit_id(&self) -> String {
        format!("Ironwood{}", self.name)
    }

    /// The namespace of the fixture `fixture` of this key.
    pub(super) fn namespace(&self, fixture: &str) -> String {
        format!("PQZcash.Hinoki.Fixtures.{}.{fixture}", self.name)
    }

    /// Write the fixture `fixture` of this key where its variable and the directory say.
    fn write_fixture(&self, variable: &str, fixture: &str, lean: String) {
        write_if_requested(variable, &format!("{}/{fixture}.lean", self.name), lean);
    }

    /// Export the verifier's run on an accepting case of this key, and return the fixture.
    pub(super) fn accepted(&self, key: &HinokiKey, columns: &[Vec<Fp>], proof: &[u8]) -> String {
        let fixture = key.dump_hinoki_lean_fixture_honest(
            &self.namespace("Honest"),
            &self.circuit_id(),
            &instance_refs(columns),
            proof,
        );
        // The fixture names the key by the digest that the circuit description pins.
        assert!(fixture.contains(&format!("keyDigest := \"{}\"", hex::encode(self.pinned))));
        assert_stages(&fixture, Stage::Opening);
        assert!(fixture.contains("theorem capture_accepted : capture.accepted = true := rfl\n"));
        let variable = format!("ORCHARD_LEAN_{}_FIXTURE_OUT", self.stem.to_uppercase());
        self.write_fixture(&variable, "Honest", fixture.clone());
        fixture
    }

    /// Export the verifier's run on a proof that it rejects in `stage`, as the fixture
    /// `fixture` of this key, and return the fixture.
    pub(super) fn rejected(
        &self,
        key: &HinokiKey,
        columns: &[Vec<Fp>],
        proof: &[u8],
        fixture: &str,
        stage: Stage,
    ) -> String {
        let lean = key.dump_hinoki_lean_fixture_rejected(
            &self.namespace(fixture),
            &self.circuit_id(),
            &instance_refs(columns),
            proof,
        );
        assert_stages(&lean, stage);
        assert!(lean.contains("theorem capture_rejected : capture.accepted = false := rfl\n"));
        // `RejectedWork` has the variable `..._REJECTED_WORK_FIXTURE_OUT`.
        let mut run = String::new();
        for letter in fixture.chars() {
            if letter.is_ascii_uppercase() && !run.is_empty() {
                run.push('_');
            }
            run.push(letter.to_ascii_uppercase());
        }
        let variable = format!(
            "ORCHARD_LEAN_{}_{run}_FIXTURE_OUT",
            self.stem.to_uppercase()
        );
        self.write_fixture(&variable, fixture, lean.clone());
        lean
    }

    /// Export the key file of this key.
    ///
    /// The file has five sections: what the key digest hashes, what the circuit digest
    /// hashes, and the encodings of the Pallas relation, of the binary circuit and of its
    /// placement. The first hashes to the digest that the circuit description pins. The
    /// circuit digest takes each of the last three as the digests of its chunks of 64 KiB,
    /// each behind a 1, then a 0 and the section's length, so the second section holds
    /// exactly that of each. The binary circuit and its placement hash parts of themselves
    /// the same way: the gates and the addresses of the slots. The file ends with those
    /// parts, and each section holds the digests of its own, in their order.
    pub(super) fn key_file(&self, key: &HinokiKey) {
        fn bytes<'a>(rest: &mut &'a [u8], len: usize) -> &'a [u8] {
            let (head, tail) = rest.split_at(len);
            *rest = tail;
            head
        }
        fn number(rest: &mut &[u8]) -> usize {
            u64::from_le_bytes(bytes(rest, size_of::<u64>()).try_into().unwrap()) as usize
        }
        fn counted<'a>(rest: &mut &'a [u8]) -> &'a [u8] {
            let len = number(rest);
            bytes(rest, len)
        }
        // What a digest takes for bytes that it hashes in chunks.
        fn chunk_digests(bytes: &[u8]) -> Vec<u8> {
            let mut held = Vec::new();
            for chunk in bytes.chunks(1 << 16) {
                held.push(1);
                let digest = blake2s_simd::Params::new()
                    .personal(b"HinokiKC")
                    .hash(chunk);
                held.extend_from_slice(digest.as_bytes());
            }
            held.push(0);
            held.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
            held
        }
        // The end of the first place in `bytes`, from `from` on, that holds `held`.
        fn place(bytes: &[u8], held: &[u8], from: usize) -> Option<usize> {
            let at = bytes[from..]
                .windows(held.len())
                .position(|window| window == held)?;
            Some(from + at + held.len())
        }

        let file = key.export_key();
        let mut rest = file
            .strip_prefix(KEY_FILE_MAGIC)
            .expect("the magic of a key file");
        let sections: [&[u8]; 5] = core::array::from_fn(|_| counted(&mut rest));
        let parts: [Vec<&[u8]>; 3] = core::array::from_fn(|_| {
            let count = number(&mut rest);
            (0..count).map(|_| counted(&mut rest)).collect()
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
        assert_eq!(digest("zcash/halo2-hinoki/key/v3", key_input), self.pinned);
        assert_eq!(
            digest("zcash/halo2-bitz/native-pallas-key/v1", circuit_input),
            key.circuit_digest()
        );
        for (section, parts) in [fields, binary, placement].into_iter().zip(&parts) {
            assert!(!section.is_empty());
            assert!(
                place(circuit_input, &chunk_digests(section), 0).is_some(),
                "the circuit input holds the digests of a section's chunks"
            );
            let mut from = 0;
            for part in parts {
                from = place(section, &chunk_digests(part), from)
                    .expect("a section holds the digests of a part's chunks, in order");
            }
        }
        // Every pinned key has a binary circuit and a placement for it, which have the
        // gates and the addresses as parts.
        let [of_fields, of_binary, of_placement] = &parts;
        assert!(of_fields.is_empty() && !of_binary.is_empty() && !of_placement.is_empty());
        let variable = format!("ORCHARD_HINOKI_{}_KEY_OUT", self.stem.to_uppercase());
        write_if_requested(&variable, &format!("{}/{}.key", self.name, self.stem), file);
    }
}

/// Write an export to the path that `variable` names, and as `file` into the directory that
/// [`DIRECTORY`] names, for each of the two that is set.
fn write_if_requested(variable: &str, file: &str, bytes: impl AsRef<[u8]>) {
    if let Some(path) = std::env::var_os(variable) {
        fs::write(path, &bytes).expect("write the verifier export");
    }
    if let Some(directory) = std::env::var_os(DIRECTORY) {
        let path = PathBuf::from(directory).join(file);
        fs::create_dir_all(path.parent().expect("a file in the directory"))
            .expect("make the directory of the exports");
        fs::write(path, &bytes).expect("write the verifier export");
    }
}

/// Whether this is a proof of work that failed, which is the last thing that a run did in
/// its transcript.
pub(super) fn failed_work(event: &TranscriptEvent) -> bool {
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

/// Check the stages that a fixture records: those up to `last`, in which a rejected run
/// stopped.
pub(super) fn assert_stages(fixture: &str, last: Stage) {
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
