import sys
root=sys.argv[1]+'/crates/hinoki/src/proof/tests/'
a=open(root+'binary_circuit.rs').read()
a+='''
#[test]
fn us_regenerate_words_proof() {
    if std::env::var_os("US_REGEN").is_none() {
        return;
    }
    let key = separated_word_key();
    let (cells, public, inputs) = valid_words();
    assert_eq!(public[0], Fp::from(77));
    let proof = key.prove_circuit_with_binary(&cells, &[&public], &inputs).unwrap();
    let path = format!("{}/src/proof/tests/words.proof", env!("CARGO_MANIFEST_DIR"));
    std::fs::write(path, proof.to_bytes()).unwrap();
}
'''
open(root+'binary_circuit.rs','w').write(a)
b=open(root+'aligned.rs').read()
b+='''
#[test]
fn us_regenerate_aligned_proof() {
    if std::env::var_os("US_REGEN").is_none() {
        return;
    }
    let key = separated_key(aligned(true).circuit);
    let (bytes, public) = prove(&key, &aligned(true), &inputs(0x89ab_cdef, 0x7654_3211, 1));
    assert_eq!(public, Fp::from(0xc6));
    let path = format!("{}/src/proof/tests/aligned.proof", env!("CARGO_MANIFEST_DIR"));
    std::fs::write(path, bytes).unwrap();
}
'''
open(root+'aligned.rs','w').write(b)
