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
//! `ORCHARD_LEAN_<KEY>_FIXTURE_OUT` and `ORCHARD_HINOKI_<KEY>_KEY_OUT`, with the key as the
//! file of its pinned digest has it: `PAYMENT_5`.

use alloc::{format, string::String, vec::Vec};
use std::{fs, path::PathBuf};

use hinoki::{
    HinokiKey,
    fingerprint::{KEY_FILE_MAGIC, Stage},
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
    pub(super) fn write_fixture(&self, variable: &str, fixture: &str, lean: String) {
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

    /// Export the key file of this key.
    ///
    /// The file has five sections: what the key digest hashes, what the circuit digest
    /// hashes, and the encodings of the Pallas relation, of the binary circuit and of its
    /// placement. The first hashes to the digest that the circuit description pins. The
    /// circuit digest takes each of the last three as the digests of its chunks of 64 KiB,
    /// each behind a 1, then a 0 and the section's length, so the second section holds
    /// exactly that of each.
    pub(super) fn key_file(&self, key: &HinokiKey) {
        let file = key.export_key();
        let mut rest = file
            .strip_prefix(KEY_FILE_MAGIC)
            .expect("the magic of a key file");
        let sections: [&[u8]; 5] = core::array::from_fn(|_| {
            let (len, tail) = rest.split_at(size_of::<u64>());
            let len = u64::from_le_bytes(len.try_into().unwrap()) as usize;
            let (section, tail) = tail.split_at(len);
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
        assert_eq!(digest("zcash/halo2-hinoki/key/v3", key_input), self.pinned);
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
