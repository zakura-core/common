
/// US-IMPL: mutants of the stored Recovery proof (the real pinned circuit and
/// profile) against the decoder and verifier of this build.
#[test]
fn us_attack_stored_join_split_proof() {
    use std::sync::atomic::{AtomicU64, Ordering};
    let (circuit, instance) = join_split_fixture();
    let circuit = circuit.with_blake2b::<true>();
    let instances = instance.to_halo2_instance();
    let key = RecoveryKey::from_circuit(&circuit.without_witnesses()).unwrap();
    let case = fs::read(PROOF_PATH).unwrap();
    let public_len = instances.iter().map(Vec::len).sum::<usize>() * FIELD_BYTES;
    let encoded = case[instance.anchor.root.len() + public_len..].to_vec();
    let check = |bytes: &[u8]| match key.decode_proof(&instances, bytes) {
        None => (false, false),
        Some(proof) => (true, key.verify_instances(&instances, &proof)),
    };
    assert_eq!(check(&encoded), (true, true));
    let total: u64 = std::env::var("US_ORCHARD_FUZZ").ok().and_then(|v| v.parse().ok()).unwrap_or(2_000);
    let counts = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
    let threads = 4u64;
    let start = Instant::now();
    std::thread::scope(|scope| {
        for worker in 0..threads {
            let (encoded, check, counts) = (&encoded, &check, &counts);
            scope.spawn(move || {
                let mut state = 0xabc0_0000u64 + worker;
                let mut next = move || {
                    state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
                    let mut z = state;
                    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                    z ^ (z >> 31)
                };
                let n = encoded.len();
                for i in 0..total / threads {
                    let mut m = encoded.clone();
                    let kind = i % 6;
                    match kind {
                        // a bit at an evenly spread position, then random ones
                        0 => m[((i / 6 * threads + worker) as usize * 37) % n] ^= 1 << (next() % 8),
                        1 => m[next() as usize % n] ^= 1 << (next() % 8),
                        // in the last 40% of the proof, where the Merkle openings are
                        2 => m[n - 1 - next() as usize % (2 * n / 5)] ^= 1 << (next() % 8),
                        3 => {
                            let (a, b) = (next() as usize % (n / 32), next() as usize % (n / 32));
                            for k in 0..32 {
                                m.swap(32 * a + k, 32 * b + k);
                            }
                        }
                        4 => {
                            let at = next() as usize % (n - 16);
                            for b in &mut m[at..at + 16] {
                                *b = next() as u8;
                            }
                        }
                        _ => {
                            if next() % 2 == 0 {
                                m.truncate(n - 1 - next() as usize % 64);
                            } else {
                                m.extend((0..1 + next() % 64).map(|_| next() as u8));
                            }
                        }
                    }
                    if m == *encoded {
                        continue;
                    }
                    let (decoded, verified) = check(&m);
                    counts[if verified { 2 } else { usize::from(decoded) }].fetch_add(1, Ordering::Relaxed);
                    if verified {
                        println!("USORCH ACCEPTED join_split mutant kind {kind}");
                    }
                }
            });
        }
    });
    let c: Vec<u64> = counts.iter().map(|c| c.load(Ordering::Relaxed)).collect();
    println!(
        "USORCH join_split: proof_bytes={} packed_words={} mutants={} rejected_by_decoder={} decoded_then_rejected={} accepted={} secs={:.0}",
        encoded.len(),
        key.packed_words(),
        c[0] + c[1] + c[2],
        c[0],
        c[1],
        c[2],
        start.elapsed().as_secs_f64()
    );
    if let Some(dir) = std::env::var_os("US_OTHER_FIXTURES") {
        let other = fs::read(std::path::Path::new(&dir).join("circuit_proof_test_case_ironwood_recovery.bin")).unwrap();
        let other = &other[instance.anchor.root.len() + public_len..];
        println!("USORCH join_split cross-protocol: other build's proof ({} bytes): (decoded, verified)={:?}", other.len(), check(other));
        assert!(!check(other).1);
    }
    assert_eq!(c[2], 0);
}
