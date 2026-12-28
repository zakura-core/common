//! REVIEW (scratch copy only): malicious-prover tests of the hybrid verifier.
//! The prover commits a level-0 tree with forged leaf digests or forged rows
//! and then runs the honest prover (all Fiat-Shamir challenges and proof of
//! work recomputed), so the proofs are rejected, if at all, by the checks
//! under test and not by a stale transcript.

use super::*;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn field(&mut self) -> F {
        F::from_bits(u128::from(self.next()) | (u128::from(self.next()) << 64))
    }
}

fn geometries() -> Vec<(&'static str, Policy)> {
    vec![
        (
            "ks13",
            Policy::new(13, [4, 7], 13, 3, 3_692, Some([12, 11])).unwrap(),
        ),
        (
            "rec16",
            Policy::new(16, [6, 8], 18, 3, 34_525, Some([14, 10])).unwrap(),
        ),
        (
            "rec17",
            Policy::new(16, [6, 8], 18, 3, 100_656, Some([14, 10])).unwrap(),
        ),
    ]
}

fn tag(position: u64) -> [u8; 32] {
    let mut t = [0u8; 32];
    t[..8].copy_from_slice(&position.to_le_bytes());
    t
}

/// Leaf digests of `rows` under a chosen rule.
fn leaves(rows: &[F], lanes: usize, rule: &str) -> Vec<Hash> {
    let n = rows.len() / lanes;
    rows.chunks_exact(lanes)
        .enumerate()
        .map(|(i, row)| match rule {
            "honest" => commitment::hash_bound_leaf(row, i),
            "raw-honest" => commitment::rv_raw_leaf(b"HinokiB1", &tag(i as u64), row),
            "neighbour-tag" => commitment::hash_bound_leaf(row, i ^ 1),
            "salted-domain" => commitment::hash_salted_leaf(row, &tag(i as u64)),
            "high-tag" => commitment::rv_raw_leaf(b"HinokiB1", &tag((i + n) as u64), row),
            "zero-tag" => commitment::rv_raw_leaf(b"HinokiB1", &tag(0), row),
            "no-tag" => commitment::rv_raw_leaf(b"HinokiB1", &[], row),
            "be-tag" => {
                let mut t = [0u8; 32];
                t[..8].copy_from_slice(&(i as u64).to_be_bytes());
                commitment::rv_raw_leaf(b"HinokiB1", &t, row)
            }
            "tag-in-high-bytes" => {
                let mut t = [0u8; 32];
                t[24..].copy_from_slice(&(i as u64).to_le_bytes());
                commitment::rv_raw_leaf(b"HinokiB1", &t, row)
            }
            "node-domain" => commitment::rv_raw_leaf(b"HinokiN1", &tag(i as u64), row),
            "test-leaf-domain" => commitment::rv_raw_leaf(b"HinokiL1", &tag(i as u64), row),
            _ => unreachable!(),
        })
        .collect()
}

/// Run one proof whose level-0 commitment stores `rows` under `leaf_hashes`.
fn attempt(policy: &Policy, seed: u64, forge: impl FnOnce(&mut Vec<F>, usize) -> Vec<Hash>) -> bool {
    let mut rng = Rng(seed);
    let n = policy.data_words;
    let data: Vec<F> = (0..n).map(|_| rng.field()).collect();
    let weights: Vec<F> = (0..n).map(|_| rng.field()).collect();
    let (message, mixer_seed) = policy.prepare_message(&data).unwrap();
    let code = policy.initial_params();
    let mut rows = commitment::rv_all_rows(code, &message);
    let leaf_hashes = forge(&mut rows, code.lanes());
    let oracle = Oracle::rv_forged(code, rows, leaf_hashes);
    let root = oracle.root();
    let binding = policy.bind(root, &message, mixer_seed);
    let target = dot(&weights, &data);
    let mut context = [0; 32];
    for b in &mut context {
        *b = rng.next() as u8;
    }
    let claim = |weights: Vec<F>| PackedClaim {
        root,
        binding: &binding,
        context,
        weights,
        target,
    };
    // The prover runs the verifier's checks on its own transcript
    // (`prove_or_verify` is shared), so `None` here is a rejection by the
    // same check on the same transcript state.
    let Some(proof) = prove(policy, claim(weights.clone()), &message, &oracle) else {
        PROVER_REFUSED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        return false;
    };
    verify(policy, claim(weights), &proof)
}
static PROVER_REFUSED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

#[test]
fn rv_parameters() {
    for (name, policy) in geometries() {
        let p0 = policy.initial_params();
        let s0 = policy.security(&p0, 0);
        let p1 = policy.params(1, policy.packed_log - 4);
        let s1 = policy.security(&p1, 1);
        println!(
            "RVPAR {name} packed_log={} frame={:02x?} rows=({},{}) lanes=({},{}) queries=({},{}) list=({},{}) fold_work=({},{}) batch_work=({},{}) query_work={} leaf_bytes=({},{})",
            policy.packed_log,
            policy.frame(),
            s0.positions,
            s1.positions,
            p0.lanes(),
            p1.lanes(),
            s0.queries,
            s1.queries,
            s0.list,
            s1.list,
            s0.fold_work,
            s1.fold_work,
            s0.batch_work,
            s1.batch_work,
            policy.query_work,
            32 + 16 * p0.lanes(),
            32 + 16 * p1.lanes(),
        );
    }
}

#[test]
fn rv_forged_leaf_rules() {
    for (name, policy) in geometries() {
        let reps = if name == "ks13" { 4 } else { 1 };
        for rule in [
            "honest",
            "raw-honest",
            "neighbour-tag",
            "salted-domain",
            "high-tag",
            "zero-tag",
            "no-tag",
            "be-tag",
            "tag-in-high-bytes",
            "node-domain",
            "test-leaf-domain",
        ] {
            let mut accepted = 0;
            for rep in 0..reps {
                accepted += usize::from(attempt(&policy, 1000 + rep, |rows, lanes| {
                    leaves(rows, lanes, rule)
                }));
            }
            println!("RVLEAF {name} rule={rule} accepted={accepted}/{reps}");
            let expect = if rule == "honest" || rule == "raw-honest" { reps as usize } else { 0 };
            assert_eq!(accepted, expect, "{name} {rule}");
        }
    }
}

/// Rows that are not the committed codeword, under correctly formed leaves:
/// the Merkle check passes, so only the fold and query checks can reject.
#[test]
fn rv_forged_rows() {
    let (name, policy) = geometries().remove(0);
    let queries = policy.security(&policy.initial_params(), 0).queries;
    // (label, one row in `period` is replaced)
    for (label, period, reps) in [("every-row", 1usize, 6u64), ("half", 2, 6), ("1-in-64", 64, 120), ("1-in-1024", 1024, 60)] {
        let mut accepted = 0;
        for rep in 0..reps {
            accepted += usize::from(attempt(&policy, 5000 + rep, |rows, lanes| {
                let mut rng = Rng(77 + rep);
                for (i, row) in rows.chunks_exact_mut(lanes).enumerate() {
                    if i % period == 0 {
                        row[rng.next() as usize % lanes] += F::ONE;
                    }
                }
                leaves(rows, lanes, "honest")
            }));
        }
        let expected = (1.0 - 1.0 / period as f64).powi(queries as i32) * reps as f64;
        println!(
            "RVROWS {name} corrupt={label} accepted={accepted}/{reps} expected_if_only_queried_rows_matter={expected:.1}"
        );
        if period <= 2 {
            assert_eq!(accepted, 0);
        }
    }
    // Two rows exchanged, leaves formed correctly for the exchanged content.
    let mut accepted = 0;
    let reps = 40;
    for rep in 0..reps {
        accepted += usize::from(attempt(&policy, 9000 + rep, |rows, lanes| {
            let n = rows.len() / lanes;
            for j in 0..n / 32 {
                let (a, b) = (32 * j, 32 * j + 17);
                for l in 0..lanes {
                    rows.swap(a * lanes + l, b * lanes + l);
                }
            }
            leaves(rows, lanes, "honest")
        }));
    }
    let expected = (1.0 - 1.0 / 16.0f64).powi(queries as i32) * reps as f64;
    println!("RVROWS {name} swapped-1-in-16 accepted={accepted}/{reps} expected={expected:.1}");
}

/// Wire-level: an honest hybrid proof re-encoded in the salted layout.
#[test]
fn rv_wire() {
    let (_, policy) = geometries().remove(0);
    let mut rng = Rng(42);
    let n = policy.data_words;
    let data: Vec<F> = (0..n).map(|_| rng.field()).collect();
    let weights: Vec<F> = (0..n).map(|_| rng.field()).collect();
    let (message, mixer_seed) = policy.prepare_message(&data).unwrap();
    let oracle = commit(policy.initial_params(), &message, false).unwrap();
    let root = oracle.root();
    let binding = policy.bind(root, &message, mixer_seed);
    let target = dot(&weights, &data);
    let claim = |weights: Vec<F>| PackedClaim {
        root,
        binding: &binding,
        context: [9; 32],
        weights,
        target,
    };
    let proof = prove(&policy, claim(weights.clone()), &message, &oracle).unwrap();
    assert!(verify(&policy, claim(weights.clone()), &proof));
    assert!(policy.accepts_proof_len(proof.len()));
    let q0 = policy.security(&policy.initial_params(), 0).queries;
    // Insert 32*q0 bytes at every 32-byte-aligned offset from the end and at a
    // sample of other offsets: never accepted, whatever the bytes.
    let mut tried = 0;
    let mut len_ok = 0;
    for offset in (0..=proof.len()).step_by(8) {
        for fill in [0u8, 0xff] {
            let mut p = proof[..offset].to_vec();
            p.extend(std::iter::repeat_n(fill, 32 * q0));
            p.extend_from_slice(&proof[offset..]);
            len_ok += usize::from(policy.accepts_proof_len(p.len()));
            assert!(!verify(&policy, claim(weights.clone()), &p));
            tried += 1;
        }
    }
    // Other statements: wrong root, wrong target, wrong context, wrong seed.
    let mut other = 0;
    for bit in 0..256 {
        let mut r = root;
        r[bit / 8] ^= 1 << (bit % 8);
        let c = PackedClaim { root: r, binding: &binding, context: [9; 32], weights: weights.clone(), target };
        assert!(!verify(&policy, c, &proof));
        let mut ctx = [9u8; 32];
        ctx[bit / 8] ^= 1 << (bit % 8);
        let c = PackedClaim { root, binding: &binding, context: ctx, weights: weights.clone(), target };
        assert!(!verify(&policy, c, &proof));
        let mut b2 = Binding { mixer_seed, values: binding.values };
        b2.mixer_seed[bit / 8] ^= 1 << (bit % 8);
        let c = PackedClaim { root, binding: &b2, context: [9; 32], weights: weights.clone(), target };
        assert!(!verify(&policy, c, &proof));
        let mut b3 = Binding { mixer_seed, values: binding.values };
        b3.values[bit / 8] ^= 1 << (bit % 8);
        let c = PackedClaim { root, binding: &b3, context: [9; 32], weights: weights.clone(), target };
        assert!(!verify(&policy, c, &proof));
        other += 4;
    }
    for bit in 0..128 {
        let c = PackedClaim { root, binding: &binding, context: [9; 32], weights: weights.clone(), target: target + F::from_bits(1 << bit) };
        assert!(!verify(&policy, c, &proof));
        other += 1;
    }
    println!("RVWIRE inserted={tried} (of which pass the length pre-filter: {len_ok}) statement_flips={other} accepted=0 proof_len={}", proof.len());
}
