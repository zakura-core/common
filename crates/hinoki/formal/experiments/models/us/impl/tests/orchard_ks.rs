
/// US-IMPL: mutants of the stored key-switch authorization device proof (the
/// real pinned circuit and profile) against this build's verifier.
#[test]
fn us_attack_stored_device_proof() {
    use std::sync::atomic::{AtomicU64, Ordering};
    let case = Case::vector(0);
    let honest = fs::read(
        "src/circuit_data/circuit_proof_test_case_ironwood_key_switch_authorization_device.bin",
    )
    .unwrap();
    let check = |bytes: &[u8]| {
        key().verify(&case.commitment, &case.message, &KeySwitchAuthProof::from_bytes(bytes.to_vec()))
    };
    assert!(check(&honest));
    let total: u64 = std::env::var("US_ORCHARD_FUZZ").ok().and_then(|v| v.parse().ok()).unwrap_or(2_000);
    let (run, accepted) = (AtomicU64::new(0), AtomicU64::new(0));
    let threads = 4u64;
    let start = std::time::Instant::now();
    std::thread::scope(|scope| {
        for worker in 0..threads {
            let (honest, check, run, accepted) = (&honest, &check, &run, &accepted);
            scope.spawn(move || {
                let mut state = 0xdef0_0000u64 + worker;
                let mut next = move || {
                    state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
                    let mut z = state;
                    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                    z ^ (z >> 31)
                };
                let n = honest.len();
                for i in 0..total / threads {
                    let mut m = honest.clone();
                    let kind = i % 6;
                    match kind {
                        0 => m[((i / 6 * threads + worker) as usize * 37) % n] ^= 1 << (next() % 8),
                        1 => m[next() as usize % n] ^= 1 << (next() % 8),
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
                    if m == *honest {
                        continue;
                    }
                    run.fetch_add(1, Ordering::Relaxed);
                    if check(&m) {
                        accepted.fetch_add(1, Ordering::Relaxed);
                        std::println!("USORCH ACCEPTED key switch mutant kind {kind}");
                    }
                }
            });
        }
    });
    std::println!(
        "USORCH key_switch_authorization: proof_bytes={} mutants={} accepted={} secs={:.0}",
        honest.len(),
        run.load(Ordering::Relaxed),
        accepted.load(Ordering::Relaxed),
        start.elapsed().as_secs_f64()
    );
    if let Some(dir) = std::env::var_os("US_OTHER_FIXTURES") {
        let other = fs::read(
            std::path::Path::new(&dir).join("circuit_proof_test_case_ironwood_key_switch_authorization_device.bin"),
        )
        .unwrap();
        std::println!("USORCH key_switch cross-protocol: other build's proof ({} bytes): verified={}", other.len(), check(&other));
        assert!(!check(&other));
    }
    assert_eq!(accepted.load(Ordering::Relaxed), 0);
}
