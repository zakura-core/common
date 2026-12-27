//! Round 5 (r3k-run; child module of `experiment2.rs`, selected with `mode=x5-*`):
//! `experiment4.rs` with (a) wall-clock timing of the crate's commit / bind /
//! prove / verify, (b) FORCED POSITION SETS through the executing prover:
//! the sampled strings of the honest run are recorded, the strings that the
//! crate's `Transcript::positions` turned into the query positions are
//! replaced, and the crate's commit / bind / prove / verify are run again
//! under the edited strings (build with `HINOKI_X4_REPLAY=1`). The real
//! prover then opens the forced rows and the real verifier accepts under
//! the same strings. All field challenges keep their recorded (uniform)
//! values. (c) one machine-readable `STAT` line per (trial, variant) and a
//! list of every unopened level-0 row with rank below `report_below`.
//!
//! `force=name,name,..` variants (level-0 list / level-1 list):
//!   low      {0..q0-1} / {0..q1-1}
//!   low0     {0..q0-1} / honest
//!   alias0   7 of every octet {8k..8k+7}, k = 0,1,.. / honest
//!   alias1   the same / {0..q1-1}
//!   octet    full octets at random 8-aligned bases, 7 of a last one / honest
//!   block    b + {0..q0-1}, b random and 64-aligned / (b >> 1) + {0..q1-1}
//!   coset    {j << s}: the q0 lowest elements of the top-bit subspace of 64 rows / the same at level 1
//!   fibre    random level-1 rows y_i and level-0 rows 8 y_i + {0..6} (when in range) / those y_i

use super::*;
use crate::transcript::exp_replay as replay;
use std::io::Write;

#[path = "experiment6.rs"]
pub(super) mod v6;

fn put_u(out: &mut Vec<u8>, u: usize) {
    out.extend_from_slice(&(u as u64).to_le_bytes());
}

fn put_f(out: &mut Vec<u8>, f: F) {
    out.extend_from_slice(&f.to_bytes());
}

fn put_fs(out: &mut Vec<u8>, fs: &[F]) {
    for &f in fs {
        put_f(out, f);
    }
}

fn arg(key: &str) -> Option<String> {
    std::env::args().find_map(|a| a.split_once('=').filter(|(k, _)| *k == key).map(|(_, v)| v.to_string()))
}

struct Run<'a> {
    policy: &'a Policy,
    geo: &'a Geo,
    mixer: &'a Mixer,
    mixer_seed: Seed,
    salt0: Seed,
    context: Seed,
    q: &'a [F],
    target: F,
}

impl Run<'_> {
    /// The crate's commit, bind and prove on `message`, then the verifier
    /// replay. `queues`: sampled strings to force (binding transcript of
    /// `bind`, then everything `prove` samples).
    fn prove(
        &self,
        message: &[F],
        queues: Option<&[Vec<Vec<u8>>; 2]>,
        probes: &[usize],
        check_verify: bool,
    ) -> (Plan, Vec<F>, Vec<F>, [Vec<Vec<u8>>; 2], usize, Vec<F>, [f64; 4]) {
        let code0 = self.policy.initial_params();
        let mut times = [0f64; 4];
        let clock = Instant::now();
        let oracle = code0.commit_salted(message, self.salt0);
        let root = oracle.root();
        times[0] = clock.elapsed().as_secs_f64();
        match queues {
            Some(q) => replay::replay(&q[0]),
            None => replay::record(),
        }
        let clock = Instant::now();
        let binding = self.policy.bind(root, message, self.mixer_seed);
        times[1] = clock.elapsed().as_secs_f64();
        let (qa, _) = replay::stop();
        let claim = || PackedClaim {
            root,
            binding: &binding,
            context: self.context,
            weights: self.q.to_vec(),
            target: self.target,
        };
        match queues {
            Some(q) => replay::replay(&q[1]),
            None => replay::record(),
        }
        let clock = Instant::now();
        let proof = prove(self.policy, claim(), message, &oracle).expect("prove");
        times[2] = clock.elapsed().as_secs_f64();
        let (qb, _) = replay::stop();
        if check_verify {
            if let Some(q) = queues {
                replay::replay(&q[1]);
            }
            let clock = Instant::now();
            assert!(verify(self.policy, claim(), &proof), "the real verifier rejects");
            times[3] = clock.elapsed().as_secs_f64();
            replay::stop();
        }
        if let Some(q) = queues {
            // `trace` derives the binding points twice (points, then weights).
            let mut twice = q[1][..BINDING_SAMPLES].to_vec();
            twice.extend_from_slice(&q[1]);
            replay::replay(&twice);
        }
        CHALLENGE_LOG.with(|log| *log.borrow_mut() = Some(Vec::new()));
        let (plan, values) = trace(self.policy, claim(), &proof).expect("trace");
        let log = CHALLENGE_LOG.with(|log| log.borrow_mut().take()).unwrap();
        replay::stop();
        let rows = oracle.rows(probes);
        (plan, values, log, [qa, qb], proof.len(), rows, times)
    }
}

pub(crate) fn main() {
    let cfg = parse4();
    let pads = compact_mask::PAD_WORDS;
    let mode = cfg.mode.clone();
    for &data_words in &cfg.data_words {
        let Some(policy) = Policy::new(cfg.packed_log, cfg.rates, cfg.query_work, cfg.second_fold_log, data_words, cfg.slacks) else {
            println!("policy: packed_log={} rates={:?} slacks={:?} second_fold_log={} data_words={} pads={}: REJECTED by Policy::new", cfg.packed_log, cfg.rates, cfg.slacks, cfg.second_fold_log, data_words, pads);
            continue;
        };
        let layout = policy.mask_layout();
        let words = layout.words;
        let start = words - data_words;
        let geo = Geo { words, pads, start, first_block: start - start % layout.final_lanes, final_lanes: layout.final_lanes };
        let code0 = policy.initial_params();
        let sec0 = policy.security(&code0, 0);
        let code1 = policy.params(1, policy.packed_log - policy.levels[0].lanes_log);
        let sec1 = policy.security(&code1, 1);
        let lanes = [code0.lanes(), code1.lanes()];
        // Sample counts, as `view_count` walks them.
        let mut fold_samples = Vec::new();
        let mut log = policy.packed_log;
        let mut level_pins = 0;
        for (level, geometry) in policy.levels.iter().enumerate() {
            let params = policy.params(level, log);
            let security = policy.security(&params, level);
            for _ in 0..geometry.lanes_log {
                log -= 1;
                fold_samples.push(security.fold_samples(log));
            }
            if level == 0 {
                level_pins = policy.security(&policy.params(1, log), 1).binding_samples(log);
            }
        }
        println!(
            "policy: mode={} packed_log={} words={} data_words={} pads={} final_lanes={} final_words={} start={} first_block={} zero_words={} mixed_blocks={} frame={:02x?}",
            mode, policy.packed_log, words, data_words, pads, geo.final_lanes, 1usize << policy.final_log(), start, geo.first_block,
            geo.first_block as isize - pads as isize, (words - geo.first_block) / geo.final_lanes, policy.frame()
        );
        println!(
            "level0: lanes={} rows={} queries={} list={} | level1: lanes={} rows={} queries={} list={} | header_pins={} fold_samples={:?} level1_pins={} | view_count={} (pad budget {})",
            lanes[0], code0.positions(), sec0.queries, sec0.list, lanes[1], code1.positions(), sec1.queries, sec1.list,
            BINDING_SAMPLES, fold_samples, level_pins, policy.view_count(), pads
        );
        if geo.first_block < pads {
            println!("   Layout::visit refuses this layout (first_block < PAD_WORDS)");
            continue;
        }
        if mode == "x5-policy" {
            continue;
        }
        let dir = cfg.out.clone().unwrap_or_else(|| ".".into());
        if cfg.dump {
            std::fs::create_dir_all(&dir).unwrap();
        }
        let basis = NovelBasis::new(policy.packed_log);
        let samples = if cfg.samples > 0 { cfg.samples } else { lanes[0].max(lanes[1]) + 1 };
        for trial in cfg.first..cfg.first + cfg.trials {
            let clock = Instant::now();
            let mut rng = crate::suite::masks(&seed_for(cfg.seed, trial, "values4"));
            let mixer_seed = seed_for(cfg.seed, trial, "mixer");
            let mixer = compact_mask::exp_access::mixer(&layout, &mixer_seed).expect("mixer");
            let data: Vec<F> = (0..data_words).map(|_| random_field(&mut rng)).collect();
            let r0: Vec<F> = (0..pads).map(|_| random_field(&mut rng)).collect();
            let q: Vec<F> = match cfg.q.as_str() {
                "random" => (0..data_words).map(|_| random_field(&mut rng)).collect(),
                "zero" => vec![F::ZERO; data_words],
                other => panic!("unknown q shape {other}"),
            };
            let message = build(&geo, &mixer, &r0, Some(&data));
            // The crate's own masking with these pads gives the same message.
            let extended = layout.extend_weights(&q, &mixer_seed).expect("extend");
            let target = dot(&q, &data);
            assert!(target == dot(&extended, &message), "the claim is not <q, data>");
            let mut keep_pm: Option<Vec<Vec<Vec<F>>>> = None;
            let run = Run {
                policy: &policy,
                geo: &geo,
                mixer: &mixer,
                mixer_seed,
                salt0: seed_for(cfg.seed, trial, "salt0"),
                context: seed_for(cfg.seed, trial, "context"),
                q: &q,
                target,
            };
            let n_pos = [code0.positions(), code1.positions()];
            let qn = [sec0.queries, sec1.queries];
            let mut variants: Vec<String> = vec!["honest".into()];
            if trial < cfg.first + cfg.force_trials {
                variants.extend(cfg.force.iter().cloned());
            }
            let mut honest: Option<([Vec<Vec<u8>>; 2], [Vec<usize>; 2])> = None;
            let mut keep: Option<(Vec<F>, Vec<F>, [Vec<Vec<u8>>; 2], [Vec<usize>; 2], Vec<Vec<F>>, [Vec<usize>; 2])> = None;
            for variant in &variants {
            let vclock = Instant::now();
            let forced_queues = if variant == "honest" {
                None
            } else {
                assert!(replay::HOOKED, "force= needs a build with HINOKI_X4_REPLAY=1");
                let (hq, hidx) = honest.as_ref().unwrap();
                let lists = forced_lists(variant, qn, n_pos, &mut rng);
                let mut q = hq.clone();
                // splice the later run first
                let mut runs: Vec<(usize, usize, Vec<usize>, usize)> = Vec::new();
                for level in 0..2 {
                    if let Some(list) = &lists[level] {
                        let (i, k) = find_run(&q[1], &hidx[level], n_pos[level]);
                        runs.push((i, k, list.clone(), level));
                    }
                }
                runs.sort_by(|x, y| y.0.cmp(&x.0));
                for (i, k, list, _) in runs {
                    let fresh: Vec<Vec<u8>> = list.iter().map(|&p| F::from_bits(p as u128).to_bytes().to_vec()).collect();
                    q[1].splice(i..k, fresh);
                }
                Some((q, lists))
            };
            let (plan, values, chal, queues, proof_len, _, times) =
                run.prove(&message, forced_queues.as_ref().map(|(q, _)| q), &[], true);
            if mode == "x5-time" {
                // the layout's own masking of the data (draws PAD_WORDS random fields and mixes), then the timings
                let clock = Instant::now();
                let masked = layout.mask(&data, &mixer_seed).expect("mask");
                let t_mask = clock.elapsed().as_secs_f64();
                assert!(masked.len() == message.len());
                println!(
                    "TIME N=2^{} data={} pads={} trial={} proof={} mask={:.4} commit={:.4} bind={:.4} prove={:.4} verify={:.4}",
                    policy.packed_log, data_words, pads, trial, proof_len, t_mask, times[0], times[1], times[2], times[3]
                );
                continue;
            }
            let none: [Vec<usize>; 2] = Default::default();
            let (recomputed, _) = disclose(&plan, &basis, &message, &none);
            assert!(recomputed == values, "linear functionals do not reproduce the proof");
            let idx = [plan.levels[0].indices.clone(), plan.levels[1].indices.clone()];
            if let Some((_, lists)) = &forced_queues {
                for level in 0..2 {
                    if let Some(list) = &lists[level] {
                        let mut want = list.clone();
                        want.sort();
                        assert!(idx[level] == want, "the prover did not open the forced positions");
                    }
                }
            } else {
                honest = Some((queues.clone(), idx.clone()));
            }
            let dprime: Vec<Vec<F>> = (0..DIRECTIONS)
                .map(|_| {
                    let mut d: Vec<F> = (0..data_words).map(|_| random_field(&mut rng)).collect();
                    if let Some(pivot) = q.iter().position(|&w| w != F::ZERO) {
                        d[pivot] = F::ZERO;
                        d[pivot] = dot(&q, &d) * q[pivot].inverse();
                    }
                    d
                })
                .collect();
            let env = Env { geo: &geo, plan: &plan, basis: &basis, codes: [code0, code1], dprime: &dprime };
            let a = analyze(&env, &mixer, samples, &mut rng, Some((&message, &values)));
            // The matrix V G by the functional path.
            let tables = fold_tables(&plan);
            let list = specs(&plan, words);
            let empty: Vec<Vec<F>> = Vec::new();
            let full = cfg.dump && (variant != "honest" || trial - cfg.first < cfg.dump_trials) || cfg.replay;
            let matrix: Vec<Vec<F>> = if !full { Vec::new() } else { list
                .par_iter()
                .map(|spec| restrict(&functional(spec, &tables, &basis, words), &geo, &mixer, &empty))
                .collect() };
            // Probe rows of both trees.
            let mut probes: [Vec<usize>; 2] = Default::default();
            for level in 0..2 {
                if !full {
                    break;
                }
                let positions = [code0.positions(), code1.positions()][level];
                let mut want: Vec<usize> = (0..16.min(positions)).collect();
                for &p in idx[level].iter().take(8) {
                    want.push(p ^ 1);
                    want.push((p + 16) % positions);
                }
                want.extend([positions - 1, positions / 2, 255, 256, 2047, 2048, 4095, 4096].iter().map(|&p| p % positions));
                // every row below the generic rank that the kernel samples saw
                let generic = samples.min(lanes[level] - level);
                want.extend((0..positions).filter(|&p| a.class[level][p] != OPENED && (a.ranks[level][p] as usize) < generic).take(64));
                while want.len() < cfg.probes + 48 {
                    want.push(rand_usize(&mut rng, positions));
                }
                for p in want {
                    if a.class[level][p] != OPENED && !probes[level].contains(&p) {
                        probes[level].push(p);
                    }
                }
            }
            let probe_rows = |level: usize, p: usize| -> Vec<Vec<F>> {
                let code = [code0, code1][level];
                let k = if level == 0 { 0 } else { policy.levels[0].lanes_log };
                (0..code.lanes())
                    .map(|lane| restrict(&functional(&Spec::Row { k, code, p, lane }, &tables, &basis, words), &geo, &mixer, &empty))
                    .collect()
            };
            println!(
                "trial {trial} seed {} variant {variant}: proof={}B siblings={:?} functionals={} pad-rank={} kernel-dim={} leak-dim={} | challenges={} sampled strings={}+{} | commit={:.3}s bind={:.3}s prove={:.3}s verify={:.4}s | t={:.1}s",
                cfg.seed, proof_len, plan.sibling_hashes, a.n, a.pad_rank, pads - a.pad_rank, a.leak, chal.len(), queues[0].len(), queues[1].len(),
                times[0], times[1], times[2], times[3], vclock.elapsed().as_secs_f64()
            );
            let mut statline = format!(
                "STAT N=2^{} data={} pads={} seed={} trial={} variant={} proof={} view_rows={} a={} leak={} commit={:.3} bind={:.3} prove={:.3} verify={:.4}",
                policy.packed_log, data_words, pads, cfg.seed, trial, variant, proof_len, a.n, a.pad_rank, a.leak, times[0], times[1], times[2], times[3]
            );
            for level in 0..2 {
                println!("   {}", describe(level, &a, &idx[level]));
                let generic = samples.min(lanes[level] - level);
                let low: Vec<_> = (0..a.class[level].len())
                    .filter(|&p| a.class[level][p] != OPENED && (a.ranks[level][p] as usize) < generic)
                    .take(48)
                    .map(|p| (p, a.ranks[level][p], a.class[level][p]))
                    .collect();
                println!("      rows below the generic rank (first 48; row, rank, class): {low:?}");
                println!("      positions: {:?}", idx[level]);
                let un: Vec<usize> = (0..a.class[level].len()).filter(|&p| a.class[level][p] != OPENED).collect();
                let h = hist(un.iter().map(|&p| a.ranks[level][p]));
                let min = un.iter().map(|&p| a.ranks[level][p]).min().unwrap();
                let count = |c: u8| a.class[level].iter().filter(|&&x| x == c).count();
                statline += &format!(
                    " | L{level} unopened={} min={} hist={} S={} B={} undet={}",
                    un.len(), min, h.iter().map(|(d, n)| format!("{d}:{n}")).collect::<Vec<_>>().join(","), count(VIEWC), count(BAD), count(UNDET)
                );
                if level == 0 {
                    let below: Vec<_> = un.iter().filter(|&&p| (a.ranks[0][p] as usize) < cfg.report_below).map(|&p| (p, a.ranks[0][p])).collect();
                    statline += &format!(" below{}={}", cfg.report_below, below.len());
                    if !below.is_empty() {
                        println!("      LOW level-0 rows with rank < {} ({} rows; first 64; row, rank): {:?}", cfg.report_below, below.len(), &below[..below.len().min(64)]);
                    }
                }
            }
            println!("{statline}");

            if cfg.dump {
            let mut out = Vec::new();
            out.extend_from_slice(b"HNKX4\0\0\0");
            for u in [
                policy.packed_log,
                policy.levels[0].lanes_log,
                policy.levels[1].lanes_log,
                data_words,
                pads,
                start,
                geo.first_block,
                geo.final_lanes,
                code0.positions(),
                code1.positions(),
                BINDING_SAMPLES,
                level_pins,
                fold_samples.len(),
            ] {
                put_u(&mut out, u);
            }
            for &s in &fold_samples {
                put_u(&mut out, s);
            }
            put_u(&mut out, mixer.len());
            for &(pos, pad, scale) in &mixer {
                put_u(&mut out, pos);
                put_u(&mut out, pad);
                put_f(&mut out, scale);
            }
            put_fs(&mut out, &q);
            put_u(&mut out, chal.len());
            put_fs(&mut out, &chal);
            for level in 0..2 {
                put_u(&mut out, idx[level].len());
                for &p in &idx[level] {
                    put_u(&mut out, p);
                }
            }
            if full {
            put_u(&mut out, matrix.len());
            put_u(&mut out, a.pad_rank);
            for row in &matrix {
                put_fs(&mut out, row);
            }
            for level in 0..2 {
                put_u(&mut out, probes[level].len());
                for &p in &probes[level] {
                    put_u(&mut out, p);
                    put_u(&mut out, a.ranks[level][p] as usize);
                    put_u(&mut out, a.class[level][p] as usize);
                    for row in probe_rows(level, p) {
                        put_fs(&mut out, &row);
                    }
                }
            }
            }
            let path = format!("{dir}/x5_p{}_d{}_pads{}_s{}_t{}_{}.{}", policy.packed_log, data_words, pads, cfg.seed, trial, variant, if full { "bin" } else { "hdr" });
            std::fs::File::create(&path).unwrap().write_all(&out).unwrap();
            println!("   wrote {path} ({} bytes; probes L0={} L1={}) t={:.1}s", out.len(), probes[0].len(), probes[1].len(), clock.elapsed().as_secs_f64());
            }
            if variant == "honest" && cfg.replay {
                let probe_matrices: Vec<Vec<Vec<F>>> = probes[0].iter().map(|&p| probe_rows(0, p)).collect();
                keep = Some((values.clone(), chal.clone(), queues.clone(), idx.clone(), matrix.clone(), probes.clone()));
                keep_pm = Some(probe_matrices);
            }
            }

            if cfg.replay {
                let (values, chal, queues, idx, matrix, probes) = keep.take().unwrap();
                let probe_matrices = keep_pm.take().unwrap();
                assert!(replay::HOOKED, "replay=1 needs a build with HINOKI_X4_REPLAY=1");
                assert!(!queues[1].is_empty());
                // The base point: zero pads, the same data.
                let zero = vec![F::ZERO; pads];
                let m0 = build(&geo, &mixer, &zero, Some(&data));
                let p0 = &probes[0];
                let (plan0, v0, chal0, _, _, rows0, _) = run.prove(&m0, Some(&queues), p0, true);
                assert!(chal0 == chal, "replay does not reproduce the challenges");
                assert!(plan0.levels[0].indices == idx[0] && plan0.levels[1].indices == idx[1]);
                // Sanity: replaying the original message reproduces the original view.
                let (_, v_same, _, _, _, _, _) = run.prove(&message, Some(&queues), &[], true);
                assert!(v_same == values, "replay of the original message changes the view");
                let cols: Vec<usize> = match cfg.replay_cols {
                    0 => (0..pads).collect(),
                    n => (0..n).map(|_| rand_usize(&mut rng, pads)).collect(),
                };
                let mut bad_view = 0usize;
                let mut bad_rows = 0usize;
                let mut checked = 0usize;
                let lanes0 = lanes[0];
                for (count, &j) in cols.iter().enumerate() {
                    let mut r = zero.clone();
                    r[j] = F::ONE;
                    let mj = build(&geo, &mixer, &r, Some(&data));
                    let (_, vj, chalj, _, _, rowsj, _) = run.prove(&mj, Some(&queues), p0, count % 256 == 0);
                    assert!(chalj == chal);
                    for i in 0..values.len() {
                        if vj[i] + v0[i] != matrix[i][j] {
                            bad_view += 1;
                        }
                    }
                    for (pi, m) in probe_matrices.iter().enumerate() {
                        for lane in 0..lanes0 {
                            if rowsj[pi * lanes0 + lane] + rows0[pi * lanes0 + lane] != m[lane][j] {
                                bad_rows += 1;
                            }
                        }
                    }
                    checked += 1;
                    if count % 256 == 255 {
                        println!("   replay: {} columns, view mismatches {bad_view}, probe-row mismatches {bad_rows}, t={:.1}s", count + 1, clock.elapsed().as_secs_f64());
                    }
                }
                // Linearity on random pad vectors.
                let mut bad_lin = 0usize;
                for _ in 0..cfg.replay_random {
                    let r: Vec<F> = (0..pads).map(|_| random_field(&mut rng)).collect();
                    let mr = build(&geo, &mixer, &r, Some(&data));
                    let (_, vr, _, _, _, rowsr, _) = run.prove(&mr, Some(&queues), p0, true);
                    for i in 0..values.len() {
                        if vr[i] + v0[i] != dot(&matrix[i], &r) {
                            bad_lin += 1;
                        }
                    }
                    for (pi, m) in probe_matrices.iter().enumerate() {
                        for lane in 0..lanes0 {
                            if rowsr[pi * lanes0 + lane] + rows0[pi * lanes0 + lane] != dot(&m[lane], &r) {
                                bad_lin += 1;
                            }
                        }
                    }
                }
                // Every committed level-0 row of the real oracle against the harness encoder.
                let all: Vec<usize> = (0..code0.positions()).collect();
                let oracle = code0.commit_salted(&message, run.salt0);
                let real_rows = oracle.rows(&all);
                let encoded = code_access::encode(code0, &message);
                let bad_code = real_rows.iter().zip(&encoded).filter(|(a, b)| a != b).count();
                println!(
                    "   REPLAY trial {trial}: real prover re-run on iota(D) and on G e_j + iota(D) for {checked} pads with the recorded sampled strings: view entries compared {} x {checked}, mismatches {bad_view}; committed probe rows compared {} x {} x {checked}, mismatches {bad_rows}; {} random pad vectors, linearity mismatches {bad_lin}; all {} committed level-0 rows of Oracle::rows against the harness encoder, mismatching symbols {bad_code}; t={:.1}s",
                    values.len(), p0.len(), lanes0, cfg.replay_random, code0.positions(), clock.elapsed().as_secs_f64()
                );
                assert_eq!(bad_view + bad_rows + bad_lin + bad_code, 0);
            }
        }
    }
}

struct Config4 {
    mode: String,
    packed_log: usize,
    rates: [usize; 2],
    slacks: Option<[u8; 2]>,
    second_fold_log: usize,
    data_words: Vec<usize>,
    query_work: usize,
    trials: u64,
    first: u64,
    seed: u64,
    samples: usize,
    q: String,
    out: Option<String>,
    probes: usize,
    replay: bool,
    replay_cols: usize,
    replay_random: usize,
    force: Vec<String>,
    force_trials: u64,
    dump: bool,
    dump_trials: u64,
    report_below: usize,
}

fn parse4() -> Config4 {
    let mut c = Config4 {
        mode: "x5-run".into(),
        packed_log: 15,
        rates: [6, 8],
        slacks: Some([14, 10]),
        second_fold_log: 3,
        data_words: vec![30_100],
        query_work: 18,
        trials: 1,
        first: 0,
        seed: 1,
        samples: 0,
        q: "random".into(),
        out: None,
        probes: 32,
        replay: false,
        replay_cols: 0,
        replay_random: 4,
        force: Vec::new(),
        force_trials: 0,
        dump: true,
        dump_trials: u64::MAX,
        report_below: 14,
    };
    let pair = |v: &str| -> [usize; 2] {
        let mut it = v.split(',').map(|x| x.parse::<usize>().expect("number"));
        [it.next().unwrap(), it.next().unwrap()]
    };
    for a in std::env::args().skip(1) {
        let (k, v) = a.split_once('=').expect("arguments are key=value");
        match k {
            "mode" => c.mode = v.into(),
            "packed_log" => c.packed_log = v.parse().unwrap(),
            "rates" => c.rates = pair(v),
            "slacks" => c.slacks = (v != "none").then(|| pair(v).map(|x| x as u8)),
            "second_fold_log" => c.second_fold_log = v.parse().unwrap(),
            "data_words" => c.data_words = v.split(',').map(|x| x.parse().unwrap()).collect(),
            "query_work" => c.query_work = v.parse().unwrap(),
            "trials" => c.trials = v.parse().unwrap(),
            "first" => c.first = v.parse().unwrap(),
            "seed" => c.seed = v.parse().unwrap(),
            "samples" => c.samples = v.parse().unwrap(),
            "q" => c.q = v.into(),
            "out" => c.out = Some(v.into()),
            "probes" => c.probes = v.parse().unwrap(),
            "replay" => c.replay = v == "1",
            "replay_cols" => c.replay_cols = v.parse().unwrap(),
            "replay_random" => c.replay_random = v.parse().unwrap(),
            "force" => c.force = v.split(',').filter(|x| !x.is_empty()).map(|x| x.to_string()).collect(),
            "force_trials" => c.force_trials = v.parse().unwrap(),
            "dump" => c.dump = v == "1",
            "dump_trials" => c.dump_trials = v.parse().unwrap(),
            "report_below" => c.report_below = v.parse().unwrap(),
            "margin" | "margin_trials" | "margin_cap" | "twow" | "full_rank" | "margin_exact" | "twow_variants" | "full_rank_trials" | "fast" => {}
            _ => panic!("unknown argument {k}"),
        }
    }
    let _ = arg("mode");
    c
}


/// The run of sampled strings that `Transcript::positions` turned into `old`.
fn find_run(q: &[Vec<u8>], old: &[usize], positions: usize) -> (usize, usize) {
    let want: std::collections::BTreeSet<usize> = old.iter().copied().collect();
    let pos = |b: &Vec<u8>| F::from_bytes(b.as_slice().try_into().unwrap()).bits() as usize & (positions - 1);
    let mut found = Vec::new();
    for i in 0..q.len() {
        let mut set = std::collections::BTreeSet::new();
        let mut k = i;
        while set.len() < want.len() && k < q.len() && q[k].len() == 16 {
            let p = pos(&q[k]);
            if !want.contains(&p) {
                break;
            }
            set.insert(p);
            k += 1;
        }
        if set == want {
            found.push((i, k));
        }
    }
    assert!(!found.is_empty(), "position run not found in the sampled strings");
    // an earlier start would need the preceding string to hit the set by chance; the run is the last start with the largest end
    let end = found.iter().map(|x| x.1).max().unwrap();
    let cands: Vec<_> = found.iter().filter(|x| x.1 == end).collect();
    assert!(cands.len() == 1, "ambiguous position run {found:?}");
    *cands[0]
}

/// Forced position lists (level 0, level 1); `None` keeps the honest ones.
fn forced_lists(name: &str, qn: [usize; 2], n: [usize; 2], rng: &mut crate::suite::Reader) -> [Option<Vec<usize>>; 2] {
    let alias = |q: usize| -> Vec<usize> {
        let mut v = Vec::new();
        let mut k = 0;
        while v.len() < q {
            for j in 0..7 {
                if v.len() < q {
                    v.push(8 * k + j);
                }
            }
            k += 1;
        }
        v
    };
    let low = |q: usize| -> Vec<usize> { (0..q).collect() };
    match name {
        "low" => [Some(low(qn[0])), Some(low(qn[1]))],
        "low0" => [Some(low(qn[0])), None],
        "alias0" => [Some(alias(qn[0])), None],
        "alias1" => [Some(alias(qn[0])), Some(low(qn[1]))],
        "octet" => {
            let mut v: Vec<usize> = Vec::new();
            while v.len() < qn[0] {
                let b = 8 * rand_usize(rng, n[0] / 8);
                if v.contains(&b) {
                    continue;
                }
                let take = (qn[0] - v.len()).min(8);
                // a partial last octet takes 7 rows when 8 would fit exactly
                let take = if take == 8 && v.len() + 8 == qn[0] { 8 } else { take };
                for j in 0..take {
                    v.push(b + j);
                }
            }
            [Some(v), None]
        }
        "block" => {
            let b = 64 * (1 + rand_usize(rng, n[0] / 64 - 2));
            [Some((0..qn[0]).map(|j| b + j).collect()), Some((0..qn[1]).map(|j| (b / 2 + j) % n[1]).collect())]
        }
        "coset" => {
            let s0 = n[0].ilog2() as usize - 6;
            let s1 = n[1].ilog2() as usize - 6;
            assert!(qn[0] <= 64 && qn[1] <= 64);
            [Some((0..qn[0]).map(|j| j << s0).collect()), Some((0..qn[1]).map(|j| j << s1).collect())]
        }
        "fibre" => {
            let mut ys: Vec<usize> = Vec::new();
            while ys.len() < qn[1] {
                let y = rand_usize(rng, (n[0] / 8).min(n[1]));
                if !ys.contains(&y) {
                    ys.push(y);
                }
            }
            let mut v = Vec::new();
            let mut k = 0;
            while v.len() < qn[0] {
                for j in 0..7 {
                    if v.len() < qn[0] {
                        v.push(8 * ys[k] + j);
                    }
                }
                k += 1;
            }
            [Some(v), Some(ys)]
        }
        other => {
            // "lo<k>of<n>" / "rnd<k>of<n>": the first k rows of n-aligned blocks, from row 0 on (lo) or at random
            // n-aligned bases (rnd); level 1 honest. "+l1" appended: level-1 rows {0..q1-1} as well.
            let (body, l1) = match other.strip_suffix("+l1") {
                Some(b) => (b, true),
                None => (other, false),
            };
            let (lo, rest) = if let Some(r) = body.strip_prefix("lo") { (true, r) } else if let Some(r) = body.strip_prefix("rnd") { (false, r) } else { panic!("unknown force variant {other}") };
            let (k, nn) = rest.split_once("of").expect("k of n");
            let (k, nn): (usize, usize) = (k.parse().unwrap(), nn.parse().unwrap());
            assert!(k <= nn && nn.is_power_of_two());
            let mut v: Vec<usize> = Vec::new();
            let mut bases: Vec<usize> = Vec::new();
            let mut next = 0;
            while v.len() < qn[0] {
                let b = if lo { next += 1; (next - 1) * nn } else { nn * rand_usize(rng, n[0] / nn) };
                if bases.contains(&b) {
                    continue;
                }
                bases.push(b);
                for j in 0..k {
                    if v.len() < qn[0] {
                        v.push(b + j);
                    }
                }
            }
            [Some(v), if l1 { Some(low(qn[1])) } else { None }]
        }
    }
}
