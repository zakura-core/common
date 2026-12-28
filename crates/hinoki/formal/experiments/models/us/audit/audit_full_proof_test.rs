// Appended to crates/hinoki/src/proof/tests/binary_circuit.rs of the patched scratch tree (final audit).
#[test]
fn audit_full_proof_mutants() {
    let key = separated_word_key();
    let bytes = include_bytes!("words.proof").to_vec();
    let public = Fp::from(77);
    let ok = |b: &[u8], p: Fp| {
        HinokiProof::from_bytes(&key, b).is_some_and(|proof| key.verify(&[&[p]], &proof))
    };
    assert!(ok(&bytes, public));
    let n = bytes.len();
    let mut s: u64 = 0x2545_f491_4f6c_dd1d;
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    let (mut tried, mut acc, mut decoded) = (0usize, 0usize, 0usize);
    let mut run = |b: &[u8]| {
        tried += 1;
        if HinokiProof::from_bytes(&key, b).is_some() {
            decoded += 1;
        }
        if ok(b, public) {
            acc += 1;
        }
    };
    // one random bit flip in every byte
    for i in 0..n {
        let mut b = bytes.clone();
        b[i] ^= 1 << (next() % 8);
        run(&b);
    }
    // delete / duplicate / zero 32 bytes at every 16th offset; delete or insert 8 bytes
    let mut off = 0;
    while off + 32 <= n {
        let mut b = bytes.clone();
        b.drain(off..off + 32);
        run(&b);
        let mut b = bytes.clone();
        let d = b[off..off + 32].to_vec();
        b.splice(off..off, d);
        run(&b);
        let mut b = bytes.clone();
        if b[off..off + 32].iter().any(|&x| x != 0) {
            b[off..off + 32].fill(0);
            run(&b);
        }
        let mut b = bytes.clone();
        b.drain(off..off + 8);
        run(&b);
        let mut b = bytes.clone();
        b.splice(off..off, [0u8; 8]);
        run(&b);
        off += 16;
    }
    for k in 1..=64 {
        run(&bytes[..n - k]);
        let mut b = bytes.clone();
        b.extend(core::iter::repeat_n(0xa5u8, k));
        run(&b);
    }
    // wrong public inputs with the honest proof
    let mut wrong = 0;
    for k in 1..=200u64 {
        if ok(&bytes, public + Fp::from(k)) || ok(&bytes, Fp::from(next())) {
            wrong += 1;
        }
    }
    assert!(ok(&bytes, public));
    println!("AUDIT full words.proof: len {n} mutants {tried} decoded {decoded} accepted {acc}; wrong-public accepted {wrong}/400");
    assert_eq!(acc + wrong, 0);
}
