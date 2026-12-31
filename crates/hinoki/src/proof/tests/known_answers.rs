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
    fold_raise: 0,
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
        "5ae305c5f66c46631c1c9e349a6a8b79886c9c08ed94496a63c3a15796580dc3",
        "5b7e0e5ca50bdbde8125b6816237a8310b3fac952bd309830e82c47a13852552",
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
        "8eef69d152943001823139b11b04f4c469222ef8d972d27426794443737c7527",
        "7c630cdba022ad4eb100c21fa31f4a6c65bbd75e2f7c3c193a5901e2dc729fe1",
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
        "eb97f6af71ed52ad039995612b2f964ad810ae0fca8ebf869fb642436bd91de8",
        "c4da1a05b6e376412276b80e329559796f5a0dcfba03d95d559aeaaf5a0638cd",
    );
    check_stored_proof(&key, "binary_circuit_proof.bin", &[&public], || {
        key.prove_circuit_with_binary(&cells, &[&public], &inputs)
    });
}
