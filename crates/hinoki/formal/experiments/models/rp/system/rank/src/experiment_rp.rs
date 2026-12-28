//! rp-system (scratch only): checks of rule P_80 against the crate's own code.
//! Child of experiment.rs; modes `mode=rp-cap`, `rp-compl`, `rp-stat`, `rp-l1pred`,
//! `rp-prove`, `rp-verify`. Works with any build (stock or rule P); the reserve is read
//! from the mixer's behaviour, not from a constant, so the same file compiles in both.

use super::*;

fn arg(key: &str) -> Option<String> {
    std::env::args().find_map(|a| a.split_once('=').filter(|(k, _)| *k == key).map(|(_, v)| v.to_string()))
}
fn argn(key: &str, default: usize) -> usize {
    arg(key).map_or(default, |v| v.parse().unwrap())
}

const PINNED: [(&str, usize, [usize; 2], [u8; 2], usize, usize); 8] = [
    ("ks-auth", 13, [4, 7], [12, 11], 13, 3_692),
    ("js2", 15, [6, 8], [14, 10], 18, 30_916),
    ("orchard", 16, [6, 8], [14, 10], 18, 34_525),
    ("sapling", 16, [6, 8], [14, 10], 18, 51_931),
    ("pay1", 16, [6, 8], [14, 10], 18, 62_280),
    ("js5", 17, [6, 8], [14, 10], 18, 69_332),
    ("pay2", 17, [6, 8], [14, 10], 18, 100_656),
    ("ks-valid", 17, [6, 8], [14, 10], 18, 114_581),
];

fn pinned(i: usize) -> Option<Policy> {
    let (_, log, rates, slacks, work, data) = PINNED[i];
    Policy::new(log, rates, work, 3, data, Some(slacks))
}

fn digest_hex(policy: &Policy) -> String {
    let mut state = blake2s_simd::Params::new().to_state();
    policy.update_key_digest(&mut state);
    state.finalize().to_hex().to_string()
}

pub(crate) fn main() {
    let mode = arg("mode").unwrap();
    println!("build: PAD_WORDS={}", compact_mask::PAD_WORDS);
    match mode.as_str() {
        "rp-cap" => cap(),
        "rp-compl" => compl(),
        "rp-stat" => stat(),
        "rp-l1pred" => l1pred(),
        "rp-prove" => prove_file(),
        "rp-verify" => verify_file(),
        other => panic!("unknown rp mode {other}"),
    }
}

/// Capacity: for each profile and each message size, the data sizes accepted by `Policy::new`
/// for which the mixer also runs (extend_weights is Some).
fn cap() {
    let profiles: [(&str, [usize; 2], Option<[u8; 2]>, usize, usize); 4] = [
        ("recovery 6-8~14-10 k3 g18", [6, 8], Some([14, 10]), 18, 3),
        ("ks-auth 4-7~12-11 k3 g13", [4, 7], Some([12, 11]), 13, 3),
        ("default 6-8 k3 g18", [6, 8], None, 18, 3),
        ("default 6-7 k4 g18", [6, 7], None, 18, 4),
    ];
    for (name, rates, slacks, work, k) in profiles {
        for log in 10..=18usize {
            let mut lo = None;
            let mut hi = None;
            let mut count = 0usize;
            let mut holes = 0usize;
            let mut views = 0;
            let mut fl = 0;
            for data in 1..=(1usize << log) {
                let Some(p) = Policy::new(log, rates, work, k, data, slacks) else {
                    if lo.is_some() && data < (1 << log) {
                        holes += 1;
                    }
                    continue;
                };
                if p.packed_log != log {
                    continue;
                }
                if lo.is_none() {
                    lo = Some(data);
                }
                hi = Some(data);
                count += 1;
                views = p.view_count();
                fl = p.mask_layout().final_lanes;
            }
            // does the mixer run at the largest accepted size, and one above?
            let runs = |data: usize| -> Option<bool> {
                let p = Policy::new(log, rates, work, k, data, slacks)?;
                if p.packed_log != log {
                    return None;
                }
                Some(p.mask_layout().extend_weights(&vec![F::ONE; data], &[5u8; 32]).is_some())
            };
            match (lo, hi) {
                (Some(lo), Some(hi)) => println!(
                    "CAP profile=\"{name}\" N=2^{log} final_lanes={fl} view_count={views} accepted data: min={lo} max={hi} count={count} (contiguous={}) mixer_runs_at_max={:?} blocks_at_max={}",
                    count == hi - lo + 1,
                    runs(hi),
                    hi.div_ceil(fl)
                ),
                _ => println!("CAP profile=\"{name}\" N=2^{log}: no data size accepted (holes {holes})"),
            }
        }
    }
    for i in 0..8 {
        let (name, _, _, _, _, data) = PINNED[i];
        match pinned(i) {
            Some(p) => {
                let l = p.mask_layout();
                let start = l.words - l.active;
                let fb = start - start % l.final_lanes;
                println!(
                    "PINNED {name} data={data}: accepted, N=2^{} first_block={} kb={} B={} view_count={} frame={:02x?} keydigest_part={}",
                    p.packed_log,
                    fb,
                    fb / l.final_lanes,
                    (l.words - fb) / l.final_lanes,
                    p.view_count(),
                    p.frame(),
                    digest_hex(&p)
                );
            }
            None => println!("PINNED {name} data={data}: REJECTED by Policy::new"),
        }
    }
}

fn layouts() -> Vec<(String, compact_mask::Layout)> {
    let mut v = Vec::new();
    for i in 0..8 {
        if let Some(p) = pinned(i) {
            v.push((PINNED[i].0.to_string(), p.mask_layout()));
        }
    }
    let pad = compact_mask::PAD_WORDS;
    // edge layouts: data fills everything above the pads; first data word last in its block;
    // 256 final lanes; one data word.
    for (name, words, active, fl) in [
        ("edge-full-8192", 8192usize, 8192 - pad, 128usize),
        ("edge-lastword", 8192, 8192 - pad - 127, 128),
        ("edge-256", 16384, 9000, 256),
        ("edge-256-full", 16384, 16384 - pad, 256),
        ("edge-one", 8192, 1, 128),
    ] {
        v.push((name.to_string(), compact_mask::Layout { active, words, final_lanes: fl }));
    }
    v
}

/// Completeness of the mask: for the crate's own `visit`, `mask`, `extend_weights`.
fn compl() {
    let seeds = argn("seeds", 4) as u64;
    let base = argn("seed", 1) as u64;
    let pad = compact_mask::PAD_WORDS;
    let mut all_ok = true;
    for (name, layout) in layouts() {
        let start = layout.words - layout.active;
        let fb = start - start % layout.final_lanes;
        let nb = (layout.words - fb) / layout.final_lanes;
        let mut minpad = usize::MAX;
        let mut ran = 0;
        for t in 0..seeds {
            let seed = seed_for(base, t, "rp-mixer");
            let Some(mixer) = compact_mask::exp_access::mixer(&layout, &seed) else {
                println!("COMPL {name}: mixer returned None (seed {t})");
                continue;
            };
            ran += 1;
            // (i) every position >= first_block exactly once
            let mut seen = vec![false; layout.words];
            let mut lane_seen = vec![vec![false; pad]; layout.final_lanes];
            let mut ok = mixer.len() == nb * layout.final_lanes;
            for &(pos, p, s) in &mixer {
                ok &= pos >= fb && !core::mem::replace(&mut seen[pos], true);
                ok &= p < pad && p % layout.final_lanes != pos % layout.final_lanes;
                ok &= !core::mem::replace(&mut lane_seen[pos % layout.final_lanes][p], true);
                ok &= s != F::ZERO;
                minpad = minpad.min(p);
            }
            // (ii) <ext(w), mask(D)> = <w, D>
            let mut rng = crate::suite::masks(&seed_for(base, t, "rp-values"));
            let data: Vec<F> = (0..layout.active).map(|_| random_field(&mut rng)).collect();
            let w: Vec<F> = (0..layout.active).map(|_| random_field(&mut rng)).collect();
            let message = layout.mask(&data, &seed).unwrap();
            let ext = layout.extend_weights(&w, &seed).unwrap();
            ok &= dot(&ext, &message) == dot(&w, &data);
            // (iii) <ext(w), G e_rho> = 0 for every pad rho, from the mixer list
            let mut col = vec![F::ZERO; pad];
            for (rho, c) in col.iter_mut().enumerate() {
                *c = ext[rho];
            }
            for &(pos, p, s) in &mixer {
                col[p] += s * ext[pos];
            }
            ok &= col.iter().all(|&c| c == F::ZERO);
            // (iv) the message is iota(D) + G r for r = message[..pad]; zero region zero;
            //      ext is w on the data, 0 on [pad, start)
            let mut expect = vec![F::ZERO; layout.words];
            expect[..pad].copy_from_slice(&message[..pad]);
            for &(pos, p, s) in &mixer {
                expect[pos] = s * message[p] + if pos >= start { data[pos - start] } else { F::ZERO };
            }
            ok &= expect == message;
            ok &= ext[pad..start].iter().all(|&c| c == F::ZERO) && ext[start..] == w[..];
            all_ok &= ok;
            if !ok {
                println!("COMPL {name} seed {t}: FAILED");
            }
        }
        println!(
            "COMPL {name}: words={} active={} final_lanes={} first_block={fb} mixed_blocks={nb} seeds_run={ran} min_selected_pad={} all_checks={}",
            layout.words,
            layout.active,
            layout.final_lanes,
            if minpad == usize::MAX { "-".to_string() } else { minpad.to_string() },
            all_ok
        );
    }
    println!("COMPL overall: {}", if all_ok { "PASS" } else { "FAIL" });
}

/// Statistics of the real mixer (the build's own rule).
fn stat() {
    let seeds = argn("seeds", 20) as u64;
    let base = argn("seed", 7) as u64;
    let pad = compact_mask::PAD_WORDS;
    for i in 0..8 {
        let Some(policy) = pinned(i) else {
            println!("STAT {}: policy rejected", PINNED[i].0);
            continue;
        };
        let layout = policy.mask_layout();
        let fl = layout.final_lanes;
        let start = layout.words - layout.active;
        let fb = start - start % fl;
        let nb = (layout.words - fb) / fl;
        let (mut minpad, mut maxuse, mut used_pads) = (usize::MAX, 0usize, 0usize);
        let (mut wcoll, mut bcoll, mut bdist, mut bdist_min) = (0usize, 0usize, 0usize, usize::MAX);
        let (mut ownlane, mut wdist_lt16) = (0usize, 0usize);
        let (mut l0dist, mut l1dist) = (0usize, 0usize);
        for t in 0..seeds {
            let seed = seed_for(base, t, "rp-stat");
            let mixer = compact_mask::exp_access::mixer(&layout, &seed).unwrap();
            let mut padof = vec![usize::MAX; layout.words];
            let mut uses = vec![0usize; pad];
            for &(pos, p, _) in &mixer {
                padof[pos] = p;
                uses[p] += 1;
                minpad = minpad.min(p);
                if p % 16 == pos % 16 {
                    ownlane += 1;
                }
            }
            maxuse = maxuse.max(*uses.iter().max().unwrap());
            used_pads += uses.iter().filter(|&&u| u > 0).count();
            for b in 0..nb {
                let mut ps: Vec<usize> = (0..fl).map(|j| padof[fb + b * fl + j]).collect();
                for w in 0..fl / 16 {
                    let mut q: Vec<usize> = ps[16 * w..16 * w + 16].to_vec();
                    q.sort_unstable();
                    q.dedup();
                    wcoll += 16 - q.len();
                    if q.len() < 16 {
                        wdist_lt16 += 1;
                    }
                }
                ps.sort_unstable();
                ps.dedup();
                bcoll += fl - ps.len();
                bdist += ps.len();
                bdist_min = bdist_min.min(ps.len());
            }
            // distinct selected pads met by the mixed coordinates of one level-0 lane (l = 0) and of
            // one level-1 lane (l' = 0), i.e. the coordinates entering one lane of an opened row
            let mut s0 = vec![false; pad];
            let mut s1 = vec![false; pad];
            for &(pos, p, _) in &mixer {
                if pos % 16 == 0 {
                    s0[p] = true;
                }
                if (pos % fl) / 16 == 0 {
                    s1[p] = true;
                }
            }
            l0dist += s0.iter().filter(|&&b| b).count();
            l1dist += s1.iter().filter(|&&b| b).count();
        }
        let n = seeds as f64;
        let words = (nb * fl / 16) as f64 * n;
        println!(
            "STAT {} B={nb} seeds={seeds}: min_selected_pad={minpad} pads_used_avg={:.1} max_uses_of_a_pad={maxuse} mean_uses_per_used_pad={:.2} | per word: colliding_pairs_excess_avg={:.5} words_with_collision={:.5} | per block: distinct_pads_avg={:.3} min={bdist_min} excess_avg={:.3} | own-level0-lane fraction={:.5} | distinct pads on one level-0 lane's mixed coords avg={:.1}, on one level-1 lane's avg={:.1}",
            PINNED[i].0,
            used_pads as f64 / n,
            (nb * fl) as f64 * n / used_pads as f64,
            wcoll as f64 / words,
            wdist_lt16 as f64 / words,
            bdist as f64 / (nb as f64 * n),
            bcoll as f64 / (nb as f64 * n),
            ownlane as f64 / ((nb * fl) as f64 * n),
            l0dist as f64 / n,
            l1dist as f64 / n,
        );
    }
}

/// Predicted exposure for the malicious-verifier family L1 (all seven fold challenges 1), for the
/// mixer seed that `mode=x6-run seed= trial=` uses. Final word of block b is m[128 b + 127].
fn l1pred() {
    let i = argn("circuit", 1);
    let policy = pinned(i).expect("policy");
    let layout = policy.mask_layout();
    let fl = layout.final_lanes;
    let start = layout.words - layout.active;
    let fb = start - start % fl;
    let seed = seed_for(argn("seed", 1) as u64, argn("trial", 0) as u64, "mixer");
    let mixer = compact_mask::exp_access::mixer(&layout, &seed).unwrap();
    let q0 = argn("q0", 38);
    let q1 = argn("q1", 28);
    // pads readable in the clear with x = (1,..,1):
    //  row0: level-0 row 0 -> pads [0,16)
    //  low0: level-0 rows [0,q0) -> pads below 16 * 2^floor(log2 q0)
    //  low1: level-1 rows [0,q1) -> m[128 k + 16 l' + 15] for k < 2^floor(log2 q1), l' < 8
    //  final words of the pad blocks: pads = 127 mod 128 (never a candidate of lane 127)
    let b0 = 1usize << q0.ilog2();
    let b1 = 1usize << q1.ilog2();
    let low1 = |p: usize| p % 16 == 15 && p / fl < b1;
    let (mut c_row0, mut c_low0, mut c_low1, mut c_any) = (0, 0, 0, 0);
    for &(pos, p, _) in &mixer {
        if pos % fl == fl - 1 && pos >= start {
            let a = p < 16;
            let b = p < 16 * b0;
            let c = low1(p);
            c_row0 += a as usize;
            c_low0 += b as usize;
            c_low1 += c as usize;
            c_any += (b || c) as usize;
        }
    }
    println!(
        "L1PRED {} seed={} trial={}: data words m[128b+127] whose pad is in the clear: row0 only {c_row0}; level-0 rows [0,{q0}) {c_low0}; level-1 rows [0,{q1}) {c_low1}; both {c_any}",
        PINNED[i].0,
        argn("seed", 1),
        argn("trial", 0)
    );
}

struct Inst {
    policy: Policy,
    data: Vec<F>,
    q: Vec<F>,
    target: F,
    mixer_seed: Seed,
    context: [u8; 32],
}

fn inst() -> Inst {
    let i = argn("circuit", 1);
    let policy = pinned(i).expect("policy");
    let base = argn("seed", 1) as u64;
    let mut rng = crate::suite::masks(&seed_for(base, 0, "rp-x-values"));
    let n = PINNED[i].5;
    let data: Vec<F> = (0..n).map(|_| random_field(&mut rng)).collect();
    let q: Vec<F> = (0..n).map(|_| random_field(&mut rng)).collect();
    let target = dot(&q, &data);
    Inst { policy, data, q, target, mixer_seed: seed_for(base, 0, "rp-x-mixer"), context: seed_for(base, 0, "rp-x-context") }
}

fn prove_file() {
    let x = inst();
    let message = x.policy.mask_layout().mask(&x.data, &x.mixer_seed).unwrap();
    let oracle = x.policy.initial_params().commit_salted(&message, seed_for(1, 0, "rp-x-salt"));
    let root = oracle.root();
    let binding = x.policy.bind(root, &message, x.mixer_seed);
    let claim = || PackedClaim { root, binding: &binding, context: x.context, weights: x.q.clone(), target: x.target };
    let proof = prove(&x.policy, claim(), &message, &oracle).expect("prove");
    println!("XVER prove: {} bytes; own verifier accepts: {}; frame={:02x?} keydigest_part={}", proof.len(), verify(&x.policy, claim(), &proof), x.policy.frame(), digest_hex(&x.policy));
    let mut out = Vec::new();
    out.extend_from_slice(&root);
    out.extend_from_slice(&binding.values);
    out.extend_from_slice(&proof);
    std::fs::write(arg("out").unwrap(), out).unwrap();
}

fn verify_file() {
    let x = inst();
    let bytes = std::fs::read(arg("in").unwrap()).unwrap();
    let (root, rest) = bytes.split_at(size_of::<Hash>());
    let (values, proof) = rest.split_at(BINDING_BYTES);
    let binding = Binding { mixer_seed: x.mixer_seed, values: values.try_into().unwrap() };
    let claim = PackedClaim { root: root.try_into().unwrap(), binding: &binding, context: x.context, weights: x.q.clone(), target: x.target };
    println!(
        "XVER verify: {} ; proof length accepted by policy: {} ; frame={:02x?} keydigest_part={}",
        if verify(&x.policy, claim, proof) { "ACCEPT" } else { "REJECT" },
        x.policy.accepts_proof_len(proof.len()),
        x.policy.frame(),
        digest_hex(&x.policy)
    );
}
