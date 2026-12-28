
// ---------------------------------------------------------------------------
// US-IMPL: negative tests on complete encoded proofs (decoder + verifier).
// Appended to proof/tests/mod.rs of both scratch copies.
pub(super) fn us_full_attack(name: &str, file: &str, key: &HinokiKey, instance: &[&[Fp]]) {
    use std::sync::atomic::{AtomicU64, Ordering};
    let env = |n: &str, d: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let path = format!("{}/src/proof/tests/{file}", env!("CARGO_MANIFEST_DIR"));
    let bytes = std::fs::read(&path).unwrap();
    // (decoded, verified)
    let check = |b: &[u8]| match HinokiProof::from_bytes(key, b) {
        None => (false, false),
        Some(proof) => (true, key.verify(instance, &proof)),
    };
    assert_eq!(check(&bytes), (true, true), "{name}: stored proof verifies");

    // Layout of the encoding.
    let word = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
    let header = 32 + 32 + 32 + 8;
    let pallas_len = word(header);
    let bits_at = header + 4 + pallas_len;
    let bits_len = fp64_bit_sumcheck::Proof::encoded_len(key.shape.log_bits());
    let reduction_at = bits_at + bits_len;
    let reduction_len = word(reduction_at);
    let opening_at = reduction_at + 4 + reduction_len;
    let opening_len = word(opening_at);
    assert_eq!(opening_at + 4 + opening_len, bytes.len());
    let (_, prefix_len) = key.binary_masks.proof_lengths(
        key.opening,
        key.relation.binary.gate_count(),
        key.relation.compact_opening_work(),
    );
    let beep_len = opening_len - prefix_len;
    let hex = |d: [u8; 32]| blake2s_simd::Hash::from(d).to_hex().to_string();
    eprintln!(
        "USFULL {name}: file={file} total={} header={header} pallas={pallas_len} bits={bits_len} reduction={reduction_len} opening={opening_len} (ring switch prefix {prefix_len} + BEEP {beep_len}) packed_words={} frame={:02x?} key_digest={} circuit_digest={}",
        bytes.len(),
        key.packed_words(),
        key.beep.frame(),
        hex(key.key_digest()),
        hex(key.circuit_digest()),
    );

    let threads = 4usize;
    let counts = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
    let tally = |mutant: &[u8], what: &dyn Fn() -> String| {
        if mutant == bytes.as_slice() {
            return;
        }
        let (decoded, verified) = check(mutant);
        counts[if verified { 2 } else { usize::from(decoded) }].fetch_add(1, Ordering::Relaxed);
        if verified {
            eprintln!("USFULL ACCEPTED {name}: {}", what());
        }
    };
    let report = |stage: &str| {
        let c: Vec<u64> = counts.iter().map(|c| c.swap(0, Ordering::Relaxed)).collect();
        eprintln!(
            "USFULL {name}: {stage}: mutants={} rejected_by_decoder={} decoded_then_rejected_by_verifier={} accepted={}",
            c[0] + c[1] + c[2],
            c[0],
            c[1],
            c[2]
        );
        assert_eq!(c[2], 0, "{name}: {stage}");
    };

    // (a) one bit of every byte of the proof
    let stride = env("US_FULL_STRIDE", 1) as usize;
    std::thread::scope(|scope| {
        for worker in 0..threads {
            let (bytes, tally) = (&bytes, &tally);
            scope.spawn(move || {
                for at in (0..bytes.len()).step_by(stride).filter(|at| (at / stride) % threads == worker) {
                    let mut m = bytes.clone();
                    let bit = (at + at / 8) % 8;
                    m[at] ^= 1 << bit;
                    tally(&m, &|| format!("flip byte {at} bit {bit}"));
                }
            });
        }
    });
    report("one bit of every byte");

    // (a) every bit of the header and of the three length prefixes
    for at in (0..header).chain(header..header + 4).chain(reduction_at..reduction_at + 4).chain(opening_at..opening_at + 4) {
        for bit in 0..8 {
            let mut m = bytes.clone();
            m[at] ^= 1 << bit;
            tally(&m, &|| format!("flip byte {at} bit {bit}"));
        }
    }
    report("every bit of root, mixer seed, binding values, nonce and the length prefixes");

    // (b) truncated, extended, trailing bytes
    for cut in 1..=96usize {
        tally(&bytes[..bytes.len() - cut], &|| format!("truncate {cut}"));
    }
    for add in 1..=96usize {
        for fill in [0u8, 0xff] {
            let mut m = bytes.clone();
            m.extend(std::iter::repeat_n(fill, add));
            tally(&m, &|| format!("append {add} x {fill:#x}"));
        }
    }
    tally(&[], &|| "empty".into());
    report("truncations, appended bytes");

    // (b) the opening stream made longer or shorter with a consistent length prefix
    let set_len = |m: &mut Vec<u8>, len: usize| {
        m[opening_at..opening_at + 4].copy_from_slice(&(len as u32).to_le_bytes());
    };
    for delta in [1usize, 8, 16, 31, 32, 33, 64, 96, 32 * 37, 32 * 38, 32 * 58, 32 * 65, 32 * 66] {
        for fill in [0u8, 0xa5] {
            let mut m = bytes.clone();
            m.extend(std::iter::repeat_n(fill, delta));
            set_len(&mut m, opening_len + delta);
            tally(&m, &|| format!("opening + {delta} bytes {fill:#x}, prefix adjusted"));
        }
        if delta < beep_len {
            let mut m = bytes[..bytes.len() - delta].to_vec();
            set_len(&mut m, opening_len - delta);
            tally(&m, &|| format!("opening - {delta} bytes, prefix adjusted"));
        }
        // bytes inserted at the start of the BEEP part, and after the ring switch prefix
        let at = opening_at + 4 + prefix_len;
        let mut m = bytes.clone();
        m.splice(at..at, vec![0u8; delta]);
        set_len(&mut m, opening_len + delta);
        tally(&m, &|| format!("{delta} zero bytes inserted before the BEEP part"));
    }
    // a copy of the last 32-byte item appended (one more sibling or salt)
    let mut m = bytes.clone();
    m.extend_from_slice(&bytes[bytes.len() - 32..]);
    set_len(&mut m, opening_len + 32);
    tally(&m, &|| "last 32 bytes repeated".into());
    // the first root repeated as a sibling (the repository's own test)
    let mut m = bytes.clone();
    m.extend_from_slice(&bytes[..32]);
    set_len(&mut m, opening_len + 32);
    tally(&m, &|| "root appended as a sibling".into());
    report("opening stream resized with a consistent prefix");

    // (g) random mutants of the whole encoding
    let total = env("US_FULL_FUZZ", 4_000);
    std::thread::scope(|scope| {
        for worker in 0..threads {
            let (bytes, tally) = (&bytes, &tally);
            scope.spawn(move || {
                let mut state = 0x5151_0000 + worker as u64 + bytes.len() as u64 * 1000;
                let mut next = move || {
                    state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
                    let mut z = state;
                    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                    z ^ (z >> 31)
                };
                for _ in 0..total / threads as u64 {
                    let mut m = bytes.clone();
                    let n = m.len();
                    let kind = next() % 8;
                    match kind {
                        0 => m[next() as usize % n] ^= 1 << (next() % 8),
                        1 => {
                            for _ in 0..2 + next() % 4 {
                                m[next() as usize % n] ^= 1 << (next() % 8);
                            }
                        }
                        2 => {
                            let at = next() as usize % n;
                            m[at] = m[at].wrapping_add(1 + (next() % 255) as u8);
                        }
                        3 => {
                            // swap two 32-byte chunks of the opening
                            let base = opening_at + 4 + prefix_len;
                            let (a, b) = (next() as usize % (beep_len / 32), next() as usize % (beep_len / 32));
                            for k in 0..32 {
                                m.swap(base + 32 * a + k, base + 32 * b + k);
                            }
                        }
                        4 => {
                            // swap two 16-byte chunks anywhere
                            let (a, b) = (next() as usize % (n / 16), next() as usize % (n / 16));
                            for k in 0..16 {
                                m.swap(16 * a + k, 16 * b + k);
                            }
                        }
                        5 => {
                            let at = next() as usize % (n - 16);
                            for b in &mut m[at..at + 16] {
                                *b = next() as u8;
                            }
                        }
                        6 => {
                            let at = next() as usize % (n - 32);
                            m[at..at + 16 + (next() % 17) as usize].fill(0);
                        }
                        _ => {
                            // resize the opening by a multiple of 16 bytes, prefix adjusted
                            let delta = 16 * (1 + next() as usize % 8);
                            if next() % 2 == 0 {
                                m.extend((0..delta).map(|_| next() as u8));
                                m[opening_at..opening_at + 4].copy_from_slice(&((opening_len + delta) as u32).to_le_bytes());
                            } else {
                                m.truncate(n - delta);
                                m[opening_at..opening_at + 4].copy_from_slice(&((opening_len - delta) as u32).to_le_bytes());
                            }
                        }
                    }
                    tally(&m, &|| format!("fuzz kind {kind}"));
                }
            });
        }
    });
    report("random mutants");

    // (f) the other protocol's stored proof for the same circuit
    if let Some(dir) = std::env::var_os("US_OTHER_FIXTURES") {
        let other = std::fs::read(std::path::Path::new(&dir).join(file)).unwrap();
        let (decoded, verified) = check(&other);
        let other_opening = u32::from_le_bytes(other[other.len() - 4 - {
            // the opening is the last stream: find its prefix by walking the encoding
            let w = |at: usize| u32::from_le_bytes(other[at..at + 4].try_into().unwrap()) as usize;
            let r = header + 4 + w(header) + bits_len;
            let o = r + 4 + w(r);
            other.len() - 4 - o
        }..][..4].try_into().unwrap()) as usize;
        eprintln!(
            "USFULL {name}: cross-protocol: other build's {file} ({} bytes, opening {other_opening}, BEEP {}): decoded={decoded} verified={verified}; BEEP length accepted by this key={}",
            other.len(),
            other_opening - prefix_len,
            key.beep.accepts_proof_len(other_opening - prefix_len),
        );
        assert!(!verified, "{name}: cross-protocol proof accepted");
    }
}
