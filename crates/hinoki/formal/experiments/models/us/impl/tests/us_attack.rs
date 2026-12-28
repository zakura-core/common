//! US-IMPL: negative tests of the BEEP opening verifier at the pinned
//! geometries. The same file is compiled into the stock copy (both trees
//! salted) and the hybrid copy (first tree unsalted, position-bound leaves).
//! Run with `--nocapture`; every test prints `USATT` lines with its counts.

use super::*;
use std::sync::atomic::{AtomicU64, Ordering};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn field(&mut self) -> F {
        F::from_bits(u128::from(self.next()) | (u128::from(self.next()) << 64))
    }
}

#[derive(Clone)]
struct Case {
    name: &'static str,
    policy: Policy,
    root: Hash,
    mixer_seed: Seed,
    values: [u8; BINDING_BYTES],
    context: [u8; 32],
    weights: Vec<F>,
    target: F,
    proof: Vec<u8>,
}

/// (name, policy). The three pinned geometries and one small one in which
/// queried leaves are often siblings of each other.
fn geometries() -> Vec<(&'static str, Policy)> {
    vec![
        // key-switch authorization: 4-7~12-11, 13 bits of query work, N = 2^13
        (
            "ks13",
            Policy::new(13, [4, 7], 13, 3, 3_692, Some([12, 11])).unwrap(),
        ),
        // Recovery 6-8~14-10, 18 bits, N = 2^16 and 2^17
        (
            "rec16",
            Policy::new(16, [6, 8], 18, 3, 34_525, Some([14, 10])).unwrap(),
        ),
        (
            "rec17",
            Policy::new(16, [6, 8], 18, 3, 100_656, Some([14, 10])).unwrap(),
        ),
        // not pinned anywhere: dense queries, so leaves pair up
        ("small12", Policy::new(12, [4, 5], 0, 3, 1_000, None).unwrap()),
    ]
}

fn geometry(name: &str) -> (&'static str, Policy) {
    geometries().into_iter().find(|g| g.0 == name).unwrap()
}

fn make(name: &'static str, policy: Policy, seed: u64) -> Case {
    let mut rng = Rng(seed);
    let n = policy.data_words;
    let data: Vec<F> = (0..n).map(|_| rng.field()).collect();
    let weights: Vec<F> = (0..n).map(|_| rng.field()).collect();
    let (message, mixer_seed) = policy.prepare_message(&data).unwrap();
    let oracle = us_commit0(policy.initial_params(), &message).unwrap();
    let root = oracle.root();
    let binding = policy.bind(root, &message, mixer_seed);
    let target = dot(&weights, &data);
    let mut context = [0; 32];
    for b in &mut context {
        *b = rng.next() as u8;
    }
    let claim = PackedClaim {
        root,
        binding: &binding,
        context,
        weights: weights.clone(),
        target,
    };
    let proof = prove(&policy, claim, &message, &oracle).unwrap();
    Case {
        name,
        policy,
        root,
        mixer_seed,
        values: binding.values,
        context,
        weights,
        target,
        proof,
    }
}

impl Case {
    fn check(&self, proof: &[u8]) -> bool {
        let binding = Binding {
            mixer_seed: self.mixer_seed,
            values: self.values,
        };
        let claim = PackedClaim {
            root: self.root,
            binding: &binding,
            context: self.context,
            weights: self.weights.clone(),
            target: self.target,
        };
        verify(&self.policy, claim, proof)
    }

    fn traced(&self, proof: &[u8]) -> (bool, trace::Trace) {
        trace::start();
        let ok = self.check(proof);
        (ok, trace::take())
    }

    /// (label, level, offset, len) of every segment of the honest proof.
    fn segments(&self) -> Vec<(&'static str, usize, usize, usize)> {
        let (ok, t) = self.traced(&self.proof);
        assert!(ok, "honest proof verifies");
        let total = self.proof.len();
        let segs: Vec<_> = t
            .segs
            .iter()
            .map(|s| (s.label, s.level, total - s.remaining, s.len))
            .collect();
        // The segments tile the proof.
        let mut at = 0;
        for &(_, _, offset, len) in &segs {
            assert_eq!(offset, at);
            at += len;
        }
        assert_eq!(at, total);
        segs
    }

    fn seg(&self, label: &str, level: usize) -> Option<(usize, usize)> {
        let found: Vec<_> = self
            .segments()
            .into_iter()
            .filter(|s| s.0 == label && s.1 == level)
            .collect();
        assert!(found.len() <= 1);
        found.first().map(|s| (s.2, s.3))
    }
}

fn describe(case: &Case) -> String {
    let p = &case.policy;
    let first = p.security(&p.initial_params(), 0);
    let second_params = p.params(1, p.packed_log - FIRST_FOLD_LOG);
    let second = p.security(&second_params, 1);
    let mut by_label = std::collections::BTreeMap::new();
    for (label, level, _, len) in case.segments() {
        *by_label.entry((level, label)).or_insert(0usize) += len;
    }
    format!(
        "{} hybrid={} frame={:02x?} N=2^{} data={} q0={} q1={} positions={}/{} lanes={}/{} proof={} segs={:?}",
        case.name,
        US_HYBRID,
        p.frame(),
        p.packed_log,
        p.data_words,
        first.queries,
        second.queries,
        first.positions,
        second.positions,
        p.initial_params().lanes(),
        second_params.lanes(),
        case.proof.len(),
        by_label
    )
}

fn env(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

fn selected() -> Vec<(&'static str, Policy)> {
    match std::env::var("US_GEOM") {
        Ok(names) => names.split(',').map(geometry).collect(),
        Err(_) => geometries(),
    }
}

/// Run `job(worker)` on `threads` threads.
fn parallel(threads: usize, job: impl Fn(usize) + Sync) {
    std::thread::scope(|scope| {
        for worker in 0..threads {
            let job = &job;
            scope.spawn(move || job(worker));
        }
    });
}

// ---------------------------------------------------------------------------
// The geometries are the pinned ones, and the format is the expected one.
#[test]
fn us_geometry_and_format() {
    for (name, policy) in geometries() {
        let case = make(name, policy, 1);
        eprintln!("USATT geometry {}", describe(&case));
        let first = policy.security(&policy.initial_params(), 0);
        let second = policy.security(&policy.params(1, policy.packed_log - FIRST_FOLD_LOG), 1);
        match name {
            "ks13" => assert_eq!((policy.packed_log, first.queries, second.queries), (13, 58, 33)),
            "rec16" => assert_eq!((policy.packed_log, first.queries, second.queries), (16, 38, 28)),
            "rec17" => assert_eq!((policy.packed_log, first.queries, second.queries), (17, 38, 28)),
            _ => (),
        }
        // Salts on the wire: both levels in the stock protocol, only the
        // second level in the hybrid.
        assert_eq!(case.seg("salts", 0).is_some(), !US_HYBRID);
        assert_eq!(case.seg("salts", 1).unwrap().1, 32 * second.queries);
        if let Some((_, len)) = case.seg("salts", 0) {
            assert_eq!(len, 32 * first.queries);
        }
        assert_eq!(
            case.seg("rows", 0).unwrap().1,
            first.queries * 16 * policy.initial_params().lanes()
        );
        assert!(policy.accepts_proof_len(case.proof.len()));
        // One Merkle check per level, each over all derived positions.
        let (ok, t) = case.traced(&case.proof);
        assert!(ok);
        assert_eq!(t.positions.len(), 2);
        assert_eq!(t.positions[0].len(), first.queries);
        assert_eq!(t.positions[1].len(), second.queries);
        for p in &t.positions {
            assert!(p.windows(2).all(|w| w[0] < w[1]), "sorted and distinct");
        }
        assert_eq!(
            t.merkle_checks,
            vec![(0, first.positions, true), (1, second.positions, true)]
        );
    }
}

// ---------------------------------------------------------------------------
// (a) Every bit of every proof field, for the cheap geometries; one bit of
// every byte (and every bit of rows, siblings, salts, roots, nonces) for all.
#[test]
fn us_bitflips() {
    let all_bits_cap = env("US_ALLBITS_MAX_LOG", 13) as usize;
    let threads = env("US_THREADS", 4) as usize;
    let stride = env("US_STRIDE", 1) as usize;
    for (name, policy) in selected() {
        let proofs = env("US_PROOFS", 1);
        for trial in 0..proofs {
            let case = make(name, policy, 100 + trial);
            let segs = case.segments();
            let every_bit = policy.packed_log <= all_bits_cap;
            // (byte, bit, segment index)
            let mut jobs = Vec::new();
            for (index, &(label, _, offset, len)) in segs.iter().enumerate() {
                // Every bit for the cheap geometries, and always for roots
                // and nonces. Otherwise one bit of every `stride`-th byte,
                // the bit and the byte within the stride varying.
                let dense = every_bit || label == "root" || label.starts_with("work");
                for byte in offset..offset + len {
                    if dense {
                        for bit in 0..8 {
                            jobs.push((byte, bit, index));
                        }
                    } else if (byte - offset) % stride == ((byte - offset) / stride) % stride {
                        jobs.push((byte, (byte / stride + byte / 8) % 8, index));
                    }
                }
            }
            let accepted = AtomicU64::new(0);
            let run = AtomicU64::new(0);
            let merkle_reject: Vec<AtomicU64> = segs.iter().map(|_| AtomicU64::new(0)).collect();
            let tried: Vec<AtomicU64> = segs.iter().map(|_| AtomicU64::new(0)).collect();
            parallel(threads, |worker| {
                for (k, &(byte, bit, index)) in jobs.iter().enumerate() {
                    if k % threads != worker {
                        continue;
                    }
                    let mut mutant = case.proof.clone();
                    mutant[byte] ^= 1 << bit;
                    let (ok, t) = case.traced(&mutant);
                    run.fetch_add(1, Ordering::Relaxed);
                    tried[index].fetch_add(1, Ordering::Relaxed);
                    if ok {
                        accepted.fetch_add(1, Ordering::Relaxed);
                        eprintln!("USATT ACCEPTED bitflip {name} trial {trial} byte {byte} bit {bit}");
                    }
                    if t.reject == Some("merkle") {
                        merkle_reject[index].fetch_add(1, Ordering::Relaxed);
                    }
                }
            });
            // Per label: flips tried, and how many were rejected by the Merkle check itself.
            let mut summary = std::collections::BTreeMap::new();
            for (index, &(label, level, _, _)) in segs.iter().enumerate() {
                let e = summary.entry((level, label)).or_insert((0u64, 0u64));
                e.0 += tried[index].load(Ordering::Relaxed);
                e.1 += merkle_reject[index].load(Ordering::Relaxed);
            }
            eprintln!(
                "USATT bitflips {name} hybrid={US_HYBRID} trial={trial} proof_bytes={} every_bit={every_bit} stride={stride} flips={} accepted={} (level,label)->(flips,rejected_at_merkle)={:?}",
                case.proof.len(),
                run.load(Ordering::Relaxed),
                accepted.load(Ordering::Relaxed),
                summary
            );
            assert_eq!(accepted.load(Ordering::Relaxed), 0);
            // (e) Every flip in an opened row, a sibling or a salt is rejected
            // by the Merkle check of its level (the first check after them).
            for ((level, label), (flips, at_merkle)) in summary {
                if matches!(label, "rows" | "siblings" | "salts") {
                    assert_eq!(flips, at_merkle, "{name} level {level} {label}");
                }
            }
        }
    }
}

// (a) The statement: every bit of the root, mixer seed, binding values,
// context and target, and a bit of some weights.
#[test]
fn us_statement_flips() {
    for (name, policy) in selected() {
        let case = make(name, policy, 200);
        let mut run = 0u64;
        let mut accepted = 0u64;
        let mut try_case = |mutant: &Case, what: &str| {
            run += 1;
            if mutant.check(&case.proof) {
                accepted += 1;
                eprintln!("USATT ACCEPTED statement flip {name} {what}");
            }
        };
        for bit in 0..256 {
            let mut m = case.clone();
            m.root[bit / 8] ^= 1 << (bit % 8);
            try_case(&m, "root");
            let mut m = case.clone();
            m.mixer_seed[bit / 8] ^= 1 << (bit % 8);
            try_case(&m, "mixer_seed");
            let mut m = case.clone();
            m.values[bit / 8] ^= 1 << (bit % 8);
            try_case(&m, "values");
            let mut m = case.clone();
            m.context[bit / 8] ^= 1 << (bit % 8);
            try_case(&m, "context");
        }
        for bit in 0..128 {
            let mut m = case.clone();
            m.target = F::from_bits(m.target.bits() ^ (1 << bit));
            try_case(&m, "target");
            let mut m = case.clone();
            let i = (bit * 7919) % m.weights.len();
            m.weights[i] = F::from_bits(m.weights[i].bits() ^ (1 << bit));
            try_case(&m, "weight");
        }
        eprintln!("USATT statement {name} hybrid={US_HYBRID} flips={run} accepted={accepted}");
        assert_eq!(accepted, 0);
    }
}

// ---------------------------------------------------------------------------
// (b), (c), (d): structural mutations.
#[test]
fn us_structural() {
    for (name, policy) in selected() {
        let trials = env("US_PROOFS", 2);
        let run = std::cell::Cell::new(0u64);
        let accepted = std::cell::Cell::new(0u64);
        let mut paired_leaves = 0usize;
        let mut log = Vec::new();
        for trial in 0..trials {
            let case = make(name, policy, 300 + trial);
            let (_, honest) = case.traced(&case.proof);
            let mut attempt = |mutant: Vec<u8>, what: String| {
                if mutant == case.proof {
                    return;
                }
                run.set(run.get() + 1);
                let (ok, t) = case.traced(&mutant);
                if ok {
                    accepted.set(accepted.get() + 1);
                    eprintln!("USATT ACCEPTED structural {name} trial {trial}: {what}");
                }
                if trial == 0 {
                    log.push((what, t.reject, t.segs.last().map(|s| (s.label, s.level))));
                }
            };
            let proof = &case.proof;
            for level in 0..2 {
                let params = if level == 0 {
                    policy.initial_params()
                } else {
                    policy.params(1, policy.packed_log - FIRST_FOLD_LOG)
                };
                let queries = honest.positions[level].len();
                paired_leaves += honest.positions[level]
                    .windows(2)
                    .filter(|w| w[0] & 1 == 0 && w[1] == w[0] + 1)
                    .count();
                let (rows_at, rows_len) = case.seg("rows", level).unwrap();
                let row = rows_len / queries;
                assert_eq!(row, 16 * (params.lanes() - level));
                let salts = case.seg("salts", level);
                let (sib_at, sib_len) = case.seg("siblings", level).unwrap();

                // (c) swap two opened rows (with their salts, where there are any);
                // copy one opened row (and salt) over another.
                for (i, j) in [(0, 1), (0, queries - 1), (queries / 2, queries / 2 + 1)] {
                    for with_salt in [false, true] {
                        if with_salt && salts.is_none() {
                            continue;
                        }
                        let mut m = proof.clone();
                        let (a, b) = (rows_at + i * row, rows_at + j * row);
                        for k in 0..row {
                            m.swap(a + k, b + k);
                        }
                        if let (true, Some((at, _))) = (with_salt, salts) {
                            for k in 0..32 {
                                m.swap(at + 32 * i + k, at + 32 * j + k);
                            }
                        }
                        attempt(m, format!("level {level} swap rows {i},{j} salts={with_salt}"));
                        let mut m = proof.clone();
                        m.copy_within(a..a + row, b);
                        if let (true, Some((at, _))) = (with_salt, salts) {
                            m.copy_within(at + 32 * i..at + 32 * i + 32, at + 32 * j);
                        }
                        attempt(m, format!("level {level} reuse row {i} at query {j} salts={with_salt}"));
                    }
                }
                // rotate all rows by one query (every row at a neighbour's position)
                let mut m = proof.clone();
                m[rows_at..rows_at + rows_len].rotate_left(row);
                if let Some((at, len)) = salts {
                    m[at..at + len].rotate_left(32);
                }
                attempt(m, format!("level {level} rotate rows and salts by one query"));
                // siblings: swap first two, rotate, reverse
                if sib_len >= 64 {
                    let mut m = proof.clone();
                    for k in 0..32 {
                        m.swap(sib_at + k, sib_at + 32 + k);
                    }
                    attempt(m, format!("level {level} swap first two siblings"));
                    let mut m = proof.clone();
                    m[sib_at..sib_at + sib_len].rotate_left(32);
                    attempt(m, format!("level {level} rotate siblings"));
                }
                // drop / duplicate a sibling, drop / add a salt: lengths change
                let mut m = proof.clone();
                m.drain(sib_at..sib_at + 32);
                attempt(m, format!("level {level} drop a sibling"));
                let mut m = proof.clone();
                let first: Vec<u8> = m[sib_at..sib_at + 32].to_vec();
                m.splice(sib_at..sib_at, first);
                attempt(m, format!("level {level} duplicate a sibling"));
                if let Some((at, len)) = salts {
                    let mut m = proof.clone();
                    m.drain(at..at + 32);
                    attempt(m, format!("level {level} drop a salt"));
                    // salted-format proof to an unsalted reader: strip all salts
                    let mut m = proof.clone();
                    m.drain(at..at + len);
                    attempt(m, format!("level {level} strip all salts"));
                    let mut m = proof.clone();
                    m[at..at + len].fill(0);
                    attempt(m, format!("level {level} zero all salts"));
                } else {
                    // unsalted-format proof to a salted reader: insert salts
                    // (zeros, and the position tags the leaves hash)
                    let at = sib_at + sib_len;
                    let mut m = proof.clone();
                    m.splice(at..at, vec![0u8; 32 * queries]);
                    attempt(m, format!("level {level} insert zero salts"));
                    let mut tags = Vec::new();
                    for &p in &honest.positions[level] {
                        let mut tag = [0u8; 32];
                        tag[..8].copy_from_slice(&(p as u64).to_le_bytes());
                        tags.extend_from_slice(&tag);
                    }
                    let mut m = proof.clone();
                    m.splice(at..at, tags);
                    attempt(m, format!("level {level} insert position tags as salts"));
                }
                // a row replaced by sibling bytes (node pair / node as leaf content)
                if sib_len >= row {
                    let mut m = proof.clone();
                    let node: Vec<u8> = m[sib_at..sib_at + row].to_vec();
                    m[rows_at..rows_at + row].copy_from_slice(&node);
                    attempt(m, format!("level {level} siblings' bytes as the first row"));
                }
            }
            // (b) cross-level: the first level-1 row's bytes inside a level-0 row and back
            let (r0, _) = case.seg("rows", 0).unwrap();
            let (r1, l1) = case.seg("rows", 1).unwrap();
            let row1 = l1 / honest.positions[1].len();
            let mut m = proof.clone();
            let bytes: Vec<u8> = m[r1..r1 + row1].to_vec();
            m[r0..r0 + row1].copy_from_slice(&bytes);
            attempt(m, "level-1 row bytes inside the first level-0 row".into());
            let mut m = proof.clone();
            let bytes: Vec<u8> = m[r0..r0 + row1].to_vec();
            m[r1..r1 + row1].copy_from_slice(&bytes);
            attempt(m, "level-0 row bytes as the first level-1 row".into());
            // swap the sibling segments of the two trees (as far as they overlap)
            let (s0, n0) = case.seg("siblings", 0).unwrap();
            let (s1, n1) = case.seg("siblings", 1).unwrap();
            let mut m = proof.clone();
            for k in 0..n0.min(n1) {
                m.swap(s0 + k, s1 + k);
            }
            attempt(m, "swap the sibling bytes of the two trees".into());
            // (d) swap the two roots: second root on the wire <-> statement root
            let (root1_at, _) = case.seg("root", 1).unwrap();
            let mut swapped = case.clone();
            swapped.root.copy_from_slice(&proof[root1_at..root1_at + 32]);
            swapped.proof[root1_at..root1_at + 32].copy_from_slice(&case.root);
            run.set(run.get() + 1);
            if swapped.check(&swapped.proof) {
                accepted.set(accepted.get() + 1);
                eprintln!("USATT ACCEPTED root swap {name}");
            }
            // second root replaced by the first, first by the second (one at a time)
            let mut m = proof.clone();
            m[root1_at..root1_at + 32].copy_from_slice(&case.root);
            attempt(m, "second root := first root".into());
            let mut same = case.clone();
            same.root.copy_from_slice(&proof[root1_at..root1_at + 32]);
            run.set(run.get() + 1);
            if same.check(proof) {
                accepted.set(accepted.get() + 1);
                eprintln!("USATT ACCEPTED first root := second root {name}");
            }
            // truncations and extensions
            for cut in [1, 2, 7, 8, 15, 16, 31, 32, 33, 64, 160, 288] {
                attempt(proof[..proof.len() - cut].to_vec(), format!("truncate {cut}"));
                attempt(proof[cut..].to_vec(), format!("drop the first {cut}"));
            }
            for add in [1usize, 8, 16, 32, 64] {
                for fill in [0u8, 0xff] {
                    let mut m = proof.clone();
                    m.extend(std::iter::repeat_n(fill, add));
                    attempt(m, format!("append {add} bytes {fill:#x}"));
                }
            }
            let mut m = proof.clone();
            m.extend_from_slice(&proof[proof.len() - 32..]);
            attempt(m, "append a copy of the last 32 bytes".into());
            attempt(Vec::new(), "empty".into());
            let mut m = proof.clone();
            m.extend_from_slice(proof);
            attempt(m, "proof twice".into());
        }
        eprintln!(
            "USATT structural {name} hybrid={US_HYBRID} proofs={trials} mutants={} accepted={} leaf_pairs_seen={paired_leaves}",
            run.get(),
            accepted.get()
        );
        for (what, reject, last) in log {
            eprintln!("USATT   {name}: {what}: reject={reject:?} last_segment_read={last:?}");
        }
        assert_eq!(accepted.get(), 0);
    }
}

// ---------------------------------------------------------------------------
// (g) random mutants.
fn mutate(rng: &mut Rng, case: &Case, segs: &[(&'static str, usize, usize, usize)]) -> (Vec<u8>, usize) {
    let mut m = case.proof.clone();
    let n = m.len();
    let kind = rng.below(13);
    let pick = |rng: &mut Rng| segs[rng.below(segs.len())];
    match kind {
        0 => {
            let at = rng.below(n);
            m[at] ^= 1 << rng.below(8);
        }
        1 => {
            for _ in 0..2 + rng.below(3) {
                let at = rng.below(n);
                m[at] ^= 1 << rng.below(8);
            }
        }
        2 => {
            let at = rng.below(n);
            m[at] = m[at].wrapping_add(1 + rng.below(255) as u8);
        }
        3 => {
            // a bit in a uniformly chosen segment, so short segments are hit
            let (_, _, offset, len) = pick(rng);
            if len > 0 {
                m[offset + rng.below(len)] ^= 1 << rng.below(8);
            }
        }
        4 => {
            // swap two 16-byte fields inside one segment
            let (_, _, offset, len) = pick(rng);
            if len >= 32 {
                let (a, b) = (rng.below(len / 16), rng.below(len / 16));
                for k in 0..16 {
                    m.swap(offset + 16 * a + k, offset + 16 * b + k);
                }
            }
        }
        5 => {
            // swap two aligned 32-byte chunks anywhere in rows, siblings, salts
            let wide: Vec<_> = segs
                .iter()
                .filter(|s| matches!(s.0, "rows" | "siblings" | "salts" | "root") && s.3 >= 32)
                .collect();
            let a = wide[rng.below(wide.len())];
            let b = wide[rng.below(wide.len())];
            let (x, y) = (a.2 + 32 * rng.below(a.3 / 32), b.2 + 32 * rng.below(b.3 / 32));
            for k in 0..32 {
                m.swap(x + k, y + k);
            }
        }
        6 => {
            // copy a 32-byte chunk over another
            let wide: Vec<_> = segs
                .iter()
                .filter(|s| matches!(s.0, "rows" | "siblings" | "salts" | "root") && s.3 >= 32)
                .collect();
            let a = wide[rng.below(wide.len())];
            let b = wide[rng.below(wide.len())];
            let (x, y) = (a.2 + 32 * rng.below(a.3 / 32), b.2 + 32 * rng.below(b.3 / 32));
            m.copy_within(x..x + 32, y);
        }
        7 => {
            let cut = 1 + rng.below(96);
            m.truncate(n - cut);
        }
        8 => {
            for _ in 0..1 + rng.below(96) {
                m.push(rng.next() as u8);
            }
        }
        9 => {
            // random bytes over a whole short segment or 16 bytes of a long one
            let (_, _, offset, len) = pick(rng);
            let span = len.min(16);
            let at = offset + if len > span { rng.below(len - span) } else { 0 };
            for b in &mut m[at..at + span] {
                *b = rng.next() as u8;
            }
        }
        10 => {
            // zero a field
            let (_, _, offset, len) = pick(rng);
            let span = len.min(16);
            let at = offset + if len > span { rng.below(len - span) } else { 0 };
            m[at..at + span].fill(0);
        }
        11 => {
            // insert or delete 16 or 32 bytes at a segment boundary
            let (_, _, offset, _) = pick(rng);
            let size = if rng.below(2) == 0 { 16 } else { 32 };
            if rng.below(2) == 0 && offset + size <= n {
                m.drain(offset..offset + size);
            } else {
                let bytes: Vec<u8> = (0..size).map(|_| rng.next() as u8).collect();
                m.splice(offset..offset, bytes);
            }
        }
        _ => {
            // swap two whole opened rows of one level
            let rows: Vec<_> = segs.iter().filter(|s| s.0 == "rows").collect();
            let s = rows[rng.below(rows.len())];
            let lanes = if s.1 == 0 { 16 } else { (1 << case.policy.levels[1].lanes_log) - 1 };
            let row = 16 * lanes;
            let q = s.3 / row;
            let (a, b) = (rng.below(q), rng.below(q));
            for k in 0..row {
                m.swap(s.2 + a * row + k, s.2 + b * row + k);
            }
        }
    }
    (m, kind)
}

#[test]
fn us_fuzz() {
    let threads = env("US_THREADS", 4) as usize;
    let total = env("US_FUZZ", 2_000);
    let proofs = env("US_PROOFS", 2);
    let seed = env("US_SEED", 1);
    for (name, policy) in selected() {
        let cases: Vec<Case> = (0..proofs).map(|t| make(name, policy, 400 + t)).collect();
        let segs: Vec<_> = cases.iter().map(Case::segments).collect();
        let run = AtomicU64::new(0);
        let identical = AtomicU64::new(0);
        let accepted = AtomicU64::new(0);
        let kinds: Vec<AtomicU64> = (0..13).map(|_| AtomicU64::new(0)).collect();
        let where_ = std::sync::Mutex::new(std::collections::BTreeMap::<String, u64>::new());
        let start = std::time::Instant::now();
        parallel(threads, |worker| {
            let mut rng = Rng(seed.wrapping_mul(0x1234_5678_9abc_def1) ^ ((worker as u64) << 48) ^ policy.packed_log as u64);
            let share = total / threads as u64 + u64::from((worker as u64) < total % threads as u64);
            let mut done = 0;
            while done < share {
                let which = rng.below(cases.len());
                let case = &cases[which];
                let (mutant, kind) = mutate(&mut rng, case, &segs[which]);
                if mutant == case.proof {
                    identical.fetch_add(1, Ordering::Relaxed);
                    continue;
                }
                done += 1;
                run.fetch_add(1, Ordering::Relaxed);
                kinds[kind].fetch_add(1, Ordering::Relaxed);
                let (ok, t) = case.traced(&mutant);
                if ok {
                    accepted.fetch_add(1, Ordering::Relaxed);
                    eprintln!("USATT ACCEPTED fuzz {name} kind {kind} len {}", mutant.len());
                }
                let key = match (t.reject, t.segs.last()) {
                    (Some("merkle"), Some(s)) => format!("merkle{}", s.level),
                    (_, Some(s)) => format!("{}{}", s.label, s.level),
                    (_, None) => "before-first-read".into(),
                };
                *where_.lock().unwrap().entry(key).or_insert(0u64) += 1;
            }
        });
        // The originals still verify after the run.
        assert!(cases.iter().all(|c| c.check(&c.proof)));
        eprintln!(
            "USATT fuzz {name} hybrid={US_HYBRID} seed={seed} proofs={proofs} mutants={} accepted={} skipped_identical={} per_kind={:?} secs={:.1} rejected_after_reading(or at merkle)={:?}",
            run.load(Ordering::Relaxed),
            accepted.load(Ordering::Relaxed),
            identical.load(Ordering::Relaxed),
            kinds.iter().map(|k| k.load(Ordering::Relaxed)).collect::<Vec<_>>(),
            start.elapsed().as_secs_f64(),
            where_.lock().unwrap()
        );
        assert_eq!(accepted.load(Ordering::Relaxed), 0);
    }
}

// ---------------------------------------------------------------------------
// A prover that sends one wrong value and then keeps proving with its honest
// witness: every later proof-of-work nonce is ground again, so the proof can
// only be rejected by an algebraic or a Merkle check, not by stale work.
fn make_tampered(name: &'static str, policy: Policy, seed: u64, tamper: trace::Tamper) -> Option<(Case, bool)> {
    let mut rng = Rng(seed);
    let n = policy.data_words;
    let data: Vec<F> = (0..n).map(|_| rng.field()).collect();
    let weights: Vec<F> = (0..n).map(|_| rng.field()).collect();
    let (message, mixer_seed) = policy.prepare_message(&data).unwrap();
    let oracle = us_commit0(policy.initial_params(), &message).unwrap();
    let root = oracle.root();
    let binding = policy.bind(root, &message, mixer_seed);
    let target = dot(&weights, &data);
    let context = [seed as u8; 32];
    let claim = PackedClaim {
        root,
        binding: &binding,
        context,
        weights: weights.clone(),
        target,
    };
    trace::set_tamper(Some(tamper));
    let proof = prove(&policy, claim, &message, &oracle);
    let hit = trace::tamper_hit();
    trace::set_tamper(None);
    Some((
        Case {
            name,
            policy,
            root,
            mixer_seed,
            values: binding.values,
            context,
            weights,
            target,
            proof: proof?,
        },
        hit,
    ))
}

#[test]
fn us_regrinding_prover() {
    let per_label = env("US_REGRIND", 3) as usize;
    for (name, policy) in selected() {
        let honest = make(name, policy, 600);
        // (label, level, number of segments with that label)
        let mut labels = std::collections::BTreeMap::new();
        for (label, level, _, len) in honest.segments() {
            if !label.starts_with("work") && !(label == "rows" && level == 1) {
                let e = labels.entry((level, label)).or_insert((0usize, 0usize));
                e.0 += 1;
                e.1 = len;
            }
        }
        let mut rng = Rng(name.len() as u64 * 7717);
        let (mut made, mut accepted, mut no_proof, mut not_hit) = (0u64, 0u64, 0u64, 0u64);
        let mut outcomes = std::collections::BTreeMap::<String, u64>::new();
        for (&(level, label), &(count, len)) in &labels {
            for _ in 0..per_label {
                let tamper = trace::Tamper {
                    label,
                    level,
                    occurrence: rng.below(count),
                    byte: rng.below(len.max(1)),
                    xor: 1 << rng.below(8),
                };
                let Some((case, hit)) = make_tampered(name, policy, 700 + rng.next() % 1000, tamper) else {
                    no_proof += 1;
                    continue;
                };
                if !hit {
                    not_hit += 1;
                    continue;
                }
                made += 1;
                let (ok, t) = case.traced(&case.proof);
                if ok {
                    accepted += 1;
                    eprintln!("USATT ACCEPTED regrinding prover {name} {tamper:?}");
                }
                let last = t.segs.last().map(|s| format!("{}{}", s.label, s.level)).unwrap_or_default();
                let consumed = t.segs.last().map(|s| s.remaining - s.len.min(s.remaining)).unwrap_or(1) == 0;
                let key = format!(
                    "{label}{level} -> {}",
                    match t.reject {
                        Some("merkle") => format!("merkle check after {last}"),
                        _ if ok => "ACCEPTED".into(),
                        _ if consumed => format!("final check (whole proof read, last {last})"),
                        _ => format!("check after {last}"),
                    }
                );
                *outcomes.entry(key).or_insert(0) += 1;
            }
        }
        eprintln!(
            "USATT regrind {name} hybrid={US_HYBRID} tampered_proofs={made} accepted={accepted} prover_gave_no_proof={no_proof} tamper_not_applied={not_hit} outcomes={outcomes:?}"
        );
        assert_eq!(accepted, 0);
    }
}

// Write honest proofs and their statements for the other build to read.
fn exchange_dir() -> Option<std::path::PathBuf> {
    std::env::var_os("US_EXCHANGE").map(std::path::PathBuf::from)
}

fn statement_bytes(case: &Case) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&case.root);
    out.extend_from_slice(&case.mixer_seed);
    out.extend_from_slice(&case.values);
    out.extend_from_slice(&case.context);
    out.extend_from_slice(&case.target.to_bytes());
    for w in &case.weights {
        out.extend_from_slice(&w.to_bytes());
    }
    out
}

fn read_statement(name: &'static str, policy: Policy, bytes: &[u8], proof: Vec<u8>) -> Case {
    let take = |at: usize| -> [u8; 32] { bytes[at..at + 32].try_into().unwrap() };
    let weights = bytes[144..]
        .as_chunks::<16>()
        .0
        .iter()
        .map(|b| F::from_bytes(*b))
        .collect();
    Case {
        name,
        policy,
        root: take(0),
        mixer_seed: take(32),
        values: take(64),
        context: take(96),
        weights,
        target: F::from_bytes(bytes[128..144].try_into().unwrap()),
        proof,
    }
}

/// (f) With `US_EXCHANGE=dir US_WRITE=1` write this build's proofs; without
/// `US_WRITE` read the other build's proofs from `dir` and check that this
/// build's verifier rejects them as they are and after reformatting.
#[test]
fn us_cross_protocol() {
    let Some(dir) = exchange_dir() else {
        eprintln!("USATT cross: US_EXCHANGE not set, skipped");
        return;
    };
    let mine = if US_HYBRID { "hybrid" } else { "stock" };
    let other = if US_HYBRID { "stock" } else { "hybrid" };
    if std::env::var_os("US_WRITE").is_some() {
        for (name, policy) in geometries() {
            for trial in 0..2u64 {
                let case = make(name, policy, 500 + trial);
                assert!(case.check(&case.proof));
                std::fs::write(dir.join(format!("{mine}-{name}-{trial}.stmt")), statement_bytes(&case)).unwrap();
                std::fs::write(dir.join(format!("{mine}-{name}-{trial}.proof")), &case.proof).unwrap();
                let segs: String = case
                    .segments()
                    .iter()
                    .map(|(label, level, at, len)| format!("{label} {level} {at} {len}\n"))
                    .collect();
                std::fs::write(dir.join(format!("{mine}-{name}-{trial}.segs")), segs).unwrap();
                let (_, t) = case.traced(&case.proof);
                let pos: Vec<String> = t.positions[0].iter().map(|p| p.to_string()).collect();
                std::fs::write(dir.join(format!("{mine}-{name}-{trial}.pos")), pos.join(" ")).unwrap();
            }
        }
        eprintln!("USATT cross: wrote {mine} proofs");
        return;
    }
    for (name, policy) in geometries() {
        for trial in 0..2u64 {
            let stmt = std::fs::read(dir.join(format!("{other}-{name}-{trial}.stmt"))).unwrap();
            let proof = std::fs::read(dir.join(format!("{other}-{name}-{trial}.proof"))).unwrap();
            let case = read_statement(name, policy, &stmt, proof.clone());
            let len_ok = policy.accepts_proof_len(proof.len());
            let (as_is, t) = case.traced(&proof);
            // Reformat to this build's layout, using the segment offsets the
            // other build recorded for its own proof.
            let segs = std::fs::read_to_string(dir.join(format!("{other}-{name}-{trial}.segs"))).unwrap();
            let find = |label: &str, level: usize| {
                segs.lines().find_map(|line| {
                    let mut p = line.split(' ');
                    let (l, lv, at, len) = (p.next()?, p.next()?, p.next()?, p.next()?);
                    (l == label && lv.parse::<usize>().ok()? == level)
                        .then(|| (at.parse::<usize>().unwrap(), len.parse::<usize>().unwrap()))
                })
            };
            let first = policy.security(&policy.initial_params(), 0);
            let salts = 32 * first.queries;
            let mut reformatted = 0u64;
            let mut accepted = 0u64;
            let mut exact = (false, None, None);
            if US_HYBRID {
                // strip the level-0 salts exactly, and at nearby offsets
                let (at, len) = find("salts", 0).unwrap();
                assert_eq!(len, salts);
                for shift in [0isize, -32, 32, -16, 16, -(len as isize), len as isize] {
                    let at = (at as isize + shift) as usize;
                    let mut m = proof.clone();
                    m.drain(at..at + salts);
                    reformatted += 1;
                    let (ok, t) = case.traced(&m);
                    accepted += u64::from(ok);
                    if shift == 0 {
                        exact = (ok, t.reject, t.segs.last().map(|s| (s.label, s.level)));
                    }
                }
            } else {
                // insert salts right after the level-0 siblings: zeros, ones,
                // and the position tags of the hybrid leaves
                assert!(find("salts", 0).is_none());
                let (sib, len) = find("siblings", 0).unwrap();
                let at = sib + len;
                let positions = std::fs::read_to_string(dir.join(format!("{other}-{name}-{trial}.pos"))).unwrap();
                let mut tags = Vec::new();
                for p in positions.split_whitespace() {
                    let mut tag = [0u8; 32];
                    tag[..8].copy_from_slice(&p.parse::<u64>().unwrap().to_le_bytes());
                    tags.extend_from_slice(&tag);
                }
                assert_eq!(tags.len(), salts);
                for (k, fill) in [tags, vec![0u8; salts], vec![0xffu8; salts]].into_iter().enumerate() {
                    let mut m = proof.clone();
                    m.splice(at..at, fill);
                    reformatted += 1;
                    let (ok, t) = case.traced(&m);
                    accepted += u64::from(ok);
                    if k == 0 {
                        exact = (ok, t.reject, t.segs.last().map(|s| (s.label, s.level)));
                    }
                }
            }
            eprintln!(
                "USATT cross {name} trial {trial}: {other} proof ({} bytes) under the {mine} verifier: length_accepted_by_decoder={len_ok} accepted={as_is} reject={:?} last_segment={:?}; reformatted variants={reformatted} accepted={accepted}; exact reformat (accepted, reject, last_segment)={exact:?}",
                proof.len(),
                t.reject,
                t.segs.last().map(|s| (s.label, s.level)),
            );
            assert!(!as_is);
            assert_eq!(accepted, 0);
        }
    }
}

/// Proof size: BEEP opening bytes over several honest proofs per geometry.
#[test]
fn us_sizes() {
    let proofs = env("US_PROOFS", 16);
    for (name, policy) in selected() {
        let mut lens = Vec::new();
        let mut siblings = Vec::new();
        let mut salts = (0, 0);
        for t in 0..proofs {
            let case = make(name, policy, 900 + t);
            lens.push(case.proof.len());
            let s0 = case.seg("siblings", 0).unwrap().1;
            let s1 = case.seg("siblings", 1).unwrap().1;
            siblings.push(s0 + s1);
            salts = (case.seg("salts", 0).map_or(0, |s| s.1), case.seg("salts", 1).unwrap().1);
        }
        let mean = |v: &[usize]| v.iter().sum::<usize>() as f64 / v.len() as f64;
        eprintln!(
            "USATT sizes {name} hybrid={US_HYBRID} proofs={proofs} beep_bytes min={} mean={:.1} max={} fixed_part={} salts_bytes(level0,level1)={salts:?} sibling_bytes mean={:.1}",
            lens.iter().min().unwrap(),
            mean(&lens),
            lens.iter().max().unwrap(),
            lens[0] - siblings[0],
            mean(&siblings)
        );
    }
}
