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
    assert!(key.verify_bytes(instance, &bytes));

    // Both entry points must reject malformed encodings and altered payloads.
    let reject = |candidate: &[u8]| {
        assert!(!key.verify_bytes(instance, candidate), "{file}");
        assert!(
            !HinokiProof::from_bytes(key, candidate)
                .is_some_and(|proof| key.verify(instance, &proof)),
            "{file}"
        );
    };
    for end in [0, 1, bytes.len() / 2, bytes.len() - 1] {
        reject(&bytes[..end]);
    }
    let mut altered = bytes.clone();
    altered.push(0);
    reject(&altered);
    altered.pop();
    for i in [0, bytes.len() / 2, bytes.len() - 1] {
        altered[i] ^= 1;
        reject(&altered);
        altered[i] ^= 1;
    }
    bytes
}

#[test]
fn product_gate_digests_are_pinned() {
    let shape = InstanceShape::unbounded([3]);
    let key = key(4, &StaticCircuit, shape, BinaryCircuit::default());
    check_digests(
        &key,
        "e2c785652287add84c7822b8df0131d318c05e4442edd1b65b515c480e9db157",
        "b4d7fd9a6daa3383ff0a3a8f9be385f3cddeb7d5506fdd7fcc74fc657dd3c39d",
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
        "af80493b780c65b96cf0214cc13a7810ab673c91315e2beb6ad1f74fce3a301d",
        "4afd4176f8a7a93385542557c4159a6dbf715f39d6bd6fa7120ddd217200ed92",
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
        "329370f4b2f7a5e7959d7a2ce807b64e84eb128e0ee0298cb9b74a4bf43b977a",
        "094a416db98035e29fb6071f9b0dd91442cdb3704f9c93664f2490fb8e0360b1",
    );
    check_stored_proof(&key, "binary_circuit_proof.bin", &[&public], || {
        key.prove_circuit_with_binary(&cells, &[&public], &inputs)
    });
}
