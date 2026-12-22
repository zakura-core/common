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
use crate::plonk::hinoki::InstanceValue;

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
    let hex = |digest| blake3::Hash::from_bytes(digest).to_hex();
    assert_eq!(hex(key.circuit_digest()).as_str(), circuit_digest);
    assert_eq!(hex(key.key_digest()).as_str(), key_digest);
}

/// Verify the committed proof in `file`, after replacing it on demand.
fn check_stored_proof(
    key: &HinokiKey,
    file: &str,
    instance: &[&[Fp]],
    prove: impl FnOnce() -> Result<HinokiProof, String>,
) {
    let path = format!(
        "{}/src/plonk/hinoki/proof/tests/{file}",
        env!("CARGO_MANIFEST_DIR")
    );
    if std::env::var_os("HALO2_HINOKI_TEST_GENERATE_NEW_PROOFS").is_some() {
        std::fs::write(&path, prove().unwrap().to_bytes()).unwrap();
    }
    let bytes = std::fs::read(&path).unwrap();
    let proof = HinokiProof::from_bytes(key, &bytes).expect("the stored proof decodes");
    assert_eq!(proof.to_bytes(), bytes);
    assert!(key.verify(instance, &proof));
}

#[test]
fn product_gate_digests_are_pinned() {
    let shape = InstanceShape::unbounded([3]);
    let key = key(4, &StaticCircuit, shape, BinaryCircuit::default());
    check_digests(
        &key,
        "7e9b9e6122b5f810253645e3d80cefeba2d83ef82f782d5befefd544e0530fc8",
        "a821fe015ab976e2968c036457f22a4c8e4846225ec2561d71eb1007deb3e4bb",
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
        "f6c9316967fd2c6805604b857fb11ad27e686291ad8774aae340e948cef19036",
        "0f19158a53f613e29980554e28343a52a12163f2a402867f2cd4f1241b56d98d",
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
        "cbd590e415933e38a5564d37866cd8c75ae685687c739b96f977404ee0c8e175",
        "c6eb6913dc32168edcd03d0d073765cbb6962cd45d8c07b2616511e93e1167f3",
    );
    check_stored_proof(&key, "binary_circuit_proof.bin", &[&public], || {
        key.prove_circuit_with_binary(&cells, &[&public], &inputs)
    });
}
