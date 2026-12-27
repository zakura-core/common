//! Pinned digests and stored proofs.
//!
//! Software that verifies Hinoki proofs pins these digests, and a proof has to
//! verify in builds other than the one that made it. A failure here means that
//! the key digest, a transcript, or the proof encoding changed. If the change is
//! intended, update the digests and set `HALO2_HINOKI_TEST_GENERATE_NEW_PROOFS`
//! to replace the stored proofs.

use super::{
    binary_circuit::{valid_words, word_circuit},
    indexed_lookup::MixedLookups,
    *,
};
use crate::InstanceValue;

/// The opening schedule of the Recovery circuit.
const PROFILE: OpeningProfile<'static> = OpeningProfile {
    ladder: "beep-mask-pallas-compact:6-8~14-10",
    row_log: Some(16),
    recursive_k: 3,
    query_grinding: 18,
    final_log: 0,
};

fn key(
    k: u32,
    circuit: &impl Circuit<Fp>,
    shape: InstanceShape,
    binary: BinaryCircuit,
) -> HinokiKey {
    HinokiKey::from_circuit_with_separated_binary(
        k,
        circuit,
        b"known answers",
        shape,
        binary,
        PROFILE,
    )
    .unwrap()
}

fn check_digests(key: &HinokiKey, circuit_digest: &str, key_digest: &str) {
    let hex = |digest| blake2s_simd::Hash::from(digest).to_hex();
    assert_eq!(hex(key.circuit_digest()).as_str(), circuit_digest);
    assert_eq!(hex(key.key_digest()).as_str(), key_digest);
}

/// Verify the committed proof in `file`, after replacing it on demand.
pub(super) fn check_stored_proof(
    key: &HinokiKey,
    file: &str,
    instance: &[&[Fp]],
    prove: impl FnOnce() -> Result<HinokiProof, String>,
) -> Vec<u8> {
    let path = format!("{}/src/proof/tests/{file}", env!("CARGO_MANIFEST_DIR"));
    if std::env::var_os("HALO2_HINOKI_TEST_GENERATE_NEW_PROOFS").is_some() {
        std::fs::write(&path, prove().unwrap().to_bytes()).unwrap();
    }
    let bytes = std::fs::read(&path).unwrap();
    let proof = HinokiProof::from_bytes(key, &bytes).expect("the stored proof decodes");
    assert_eq!(proof.to_bytes(), bytes);
    assert!(key.verify(instance, &proof));
    bytes
}

#[test]
fn product_gate_digests_are_pinned() {
    let shape = InstanceShape::unbounded([3]);
    let key = key(4, &StaticCircuit, shape, BinaryCircuit::default());
    check_digests(
        &key,
        "0efacaa46ba5413f38216b247e62091bf04702837441445ca3a3b01120693cec",
        "23fde5fff30ecc10d02aedd0465fe301d7d2c709b88121ae532dff49a9c99c8f",
    );
}

/// Indexed lookups use factored gates and the compact work encoding.
#[test]
fn indexed_lookup_answers_are_pinned() {
    let circuit = MixedLookups::valid();
    let shape = InstanceShape::unbounded([]);
    let key = key(11, &circuit, shape, BinaryCircuit::default());
    check_digests(
        &key,
        "5f95eb18966e10ed445bc40ee372473c7b829686f509008f0f09ffbb211ecef6",
        "459e75783fc90cbf3dc5a4ef354020c9c9a114c1ba07f517052f93afe2287486",
    );
    check_stored_proof(&key, "indexed_lookup_proof.bin", &[], || {
        key.prove_circuit_with_binary(&circuit, &[], &[])
    });
}

/// Binary gates bound to Halo 2 cells, with a bounded public input.
#[test]
fn binary_circuit_answers_are_pinned() {
    let (cells, public, inputs) = valid_words();
    let shape = InstanceShape::new([[InstanceValue::Unsigned(8)]]);
    let key = key(4, &cells, shape, word_circuit());
    check_digests(
        &key,
        "cdf9f86653990536d7064e7aef9d63552c615e45638f0c135a0a3cf2f06e5d9d",
        "fcf9e29c6b95455ef8c2b7edd7313d41929c0d9ae45f99d0c53b576e7d371b6c",
    );
    check_stored_proof(&key, "binary_circuit_proof.bin", &[&public], || {
        key.prove_circuit_with_binary(&cells, &[&public], &inputs)
    });
}
