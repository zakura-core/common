//! Rank experiment for the question "are unopened Merkle leaves still
//! unpredictable without salts?".
//!
//! This file is compiled as a child module of a verbatim copy of
//! `crates/hinoki/src/pcs/beep/mod.rs`, so it uses the crate's own field,
//! code, mixer, Fiat-Shamir transcript, prover and verifier.
//!
//! For one honestly generated BEEP opening it
//!  1. replays the proof as the verifier (`trace`) and records every
//!     challenge together with every message-dependent field element;
//!  2. re-derives each disclosed element as an explicit F-linear functional
//!     of the committed message (`disclose`) and checks it reproduces the
//!     real proof element for element;
//!  3. restricts the functionals to the 2,048 compact pads (columns
//!     `G e_j`) plus one column for a random data direction `d'` with
//!     `<q, d'> = 0`, and row-reduces;
//!  4. draws random elements of the kernel, encodes the corresponding
//!     message differences at both Merkle levels and reads off, for every
//!     leaf, the rank d of (leaf functional restricted to the kernel).

use super::*;
use crate::multicore::prelude::*;
use crate::pcs::commitment::exp_access as code_access;
use std::collections::HashMap;
use std::time::Instant;

thread_local! {
    /// Round 3: when `Some`, `trace` appends every verifier challenge it
    /// draws (binding points, batching scalars, DEEP points, fold points,
    /// level pin points), in order, so a synthetic plan can be replayed
    /// against a real transcript (`experiment3.rs`, `mode=r3-validate`).
    static CHALLENGE_LOG: std::cell::RefCell<Option<Vec<F>>> = const { std::cell::RefCell::new(None) };
}

fn log_challenges(values: &[F]) {
    CHALLENGE_LOG.with(|log| {
        if let Some(log) = log.borrow_mut().as_mut() {
            log.extend_from_slice(values);
        }
    });
}

struct Stage {
    /// Dense DEEP rows over the pairs of the current message.
    deep: Vec<Vec<F>>,
    /// The batched weight vector before this fold.
    weights: Vec<F>,
    x: F,
}

struct LevelPlan {
    code: Code,
    stages: Vec<Stage>,
    /// Binding rows for the next oracle, over the folded message.
    pins: Vec<Vec<F>>,
    indices: Vec<usize>,
    is_final: bool,
}

struct Plan {
    binding: Vec<Vec<F>>,
    levels: Vec<LevelPlan>,
    sibling_hashes: Vec<usize>,
}

/// Verifier replay. Mirrors `prove_or_verify` in verify mode, with the
/// prover's dense weight updates, and records challenges and values.
fn trace(policy: &Policy, statement: PackedClaim<'_>, proof: &[u8]) -> Option<(Plan, Vec<F>)> {
    let mut transcript = Transcript::new(Wire::Verify(proof));
    let PackedClaim {
        mut root,
        binding,
        context,
        mut weights,
        target,
    } = statement;
    weights = policy
        .mask_layout()
        .extend_weights(&weights, &binding.mixer_seed)?;
    let basis = NovelBasis::new(policy.packed_log);
    let mut log = policy.packed_log;
    let mut params = policy.params(0, log);
    let initial = policy.security(&params, 0);
    policy.bind_policy(&mut transcript.challenger, root, &binding.mixer_seed);
    transcript.challenger.absorb_slice(&binding.values);
    transcript.challenger.absorb_slice(&context);
    transcript.challenger.absorb_fields(&weights);
    transcript.challenger.absorb_slice(&target.to_bytes());
    let pins = policy.binding_points(root, &binding.mixer_seed);
    let (encoded_pins, _) = binding.values.as_chunks();
    let pin_claims: Vec<_> = encoded_pins.iter().copied().map(F::from_bytes).collect();
    let mut values = pin_claims.clone();
    let mut plan = Plan {
        binding: policy.binding_weights(root, &basis, &binding.mixer_seed),
        levels: Vec::new(),
        sibling_hashes: Vec::new(),
    };
    transcript.work(initial.batch_work, Work::Batch)?;
    let gamma = transcript.points(pins.len() + 1);
    log_challenges(&pins);
    log_challenges(&gamma);
    let mut claim = gamma[0] * target + dot(&gamma[1..], &pin_claims);
    batch_interleaved(
        &mut weights,
        &gamma,
        &pins,
        &basis,
        log,
        policy.levels[0].lanes_log,
    );

    for (level, geometry) in policy.levels.iter().enumerate() {
        let security = policy.security(&params, level);
        let mut fold_point = Vec::with_capacity(geometry.lanes_log);
        let mut stages = Vec::new();
        for fold in 0..geometry.lanes_log {
            log -= 1;
            let initial_fold = level == 0 && fold == 0;
            let points = transcript.points(security.fold_samples(log));
            log_challenges(&points);
            let deep_weights: Vec<_> = points
                .iter()
                .copied()
                .map(|z| {
                    if initial_fold {
                        interleaved_evaluation_weights(&basis, log, geometry.lanes_log - 1, z)
                    } else {
                        basis.at(log, z)
                    }
                })
                .collect();
            let deep_evaluations = transcript.fields(2 * points.len(), || unreachable!())?;
            let polynomial = transcript.fields(2, || unreachable!())?;
            values.extend_from_slice(&deep_evaluations);
            values.extend_from_slice(&polynomial);
            transcript.work(security.fold_work, Work::Fold)?;
            let x = transcript.challenger.field();
            if initial_fold && x == F::ZERO {
                return None;
            }
            fold_point.push(x);
            log_challenges(&[x]);
            stages.push(Stage {
                deep: deep_weights.clone(),
                weights: weights.clone(),
                x,
            });
            claim = polynomial[0] + x * (claim + (x + F::ONE) * polynomial[1]);
            bind_low(&mut weights, x);
            transcript.work(security.batch_work, Work::Batch)?;
            let gamma = transcript.points(points.len() + 1);
            log_challenges(&gamma);
            claim *= gamma[0];
            for (pair, &coeff) in deep_evaluations.as_chunks::<2>().0.iter().zip(&gamma[1..]) {
                claim += coeff * interpolate(pair[0], pair[1], x);
            }
            batch_weights(&mut weights, &gamma, &deep_weights);
        }

        let is_final = level + 1 == policy.levels.len();
        let mut level_pins = Vec::new();
        let (next, final_message) = if is_final {
            let message = transcript.fields(1 << log, || unreachable!())?;
            if dot(&weights, &message) != claim {
                return None;
            }
            values.extend_from_slice(&message);
            (None, Some(message))
        } else {
            let new_params = policy.params(level + 1, log);
            let new_security = policy.security(&new_params, level + 1);
            let new_root = transcript.framed_bytes(1, || unreachable!())?[0];
            let pin_points = transcript.points(new_security.binding_samples(log));
            log_challenges(&pin_points);
            let pins: Vec<_> = pin_points.into_iter().map(|z| basis.at(log, z)).collect();
            let pin_claims = transcript.fields(pins.len(), || unreachable!())?;
            values.extend_from_slice(&pin_claims);
            level_pins = pins.clone();
            (
                Some((new_params, new_security, new_root, pins, pin_claims)),
                None,
            )
        };

        transcript.work(policy.query_work, Work::Query)?;
        let indices = transcript.positions(security.queries, security.positions);
        let width = params.lanes();
        let fold_basis = equality_table(&fold_point);
        let opened = if let Some(message) = &final_message {
            transcript.final_rows(
                security.queries,
                &fold_basis,
                || unreachable!(),
                |j| dot(message, &basis.at(log, F::from_bits(indices[j] as u128))),
            )?
        } else {
            transcript.fields(security.queries * width, || unreachable!())?
        };
        values.extend_from_slice(&opened);
        let hash_count = commitment::sibling_count(&indices, security.positions);
        let siblings = transcript.framed_bytes(hash_count, || unreachable!())?;
        let salts = transcript.framed_bytes(indices.len(), || unreachable!())?;
        let leaf_hashes: Vec<_> = opened
            .chunks_exact(width)
            .zip(&salts)
            .map(|(row, salt)| commitment::hash_salted_leaf(row, salt))
            .collect();
        if !commitment::verify(root, security.positions, &indices, &leaf_hashes, &siblings) {
            return None;
        }
        plan.sibling_hashes.push(hash_count);
        plan.levels.push(LevelPlan {
            code: params,
            stages,
            pins: level_pins,
            indices: indices.clone(),
            is_final,
        });
        if final_message.is_some() {
            if !matches!(transcript.wire, Wire::Verify([])) {
                return None;
            }
            return Some((plan, values));
        }
        let folded_queries: Vec<_> = opened
            .chunks_exact(width)
            .map(|row| dot(row, &fold_basis))
            .collect();
        let (new_params, new_security, new_root, pins, pin_claims) = next?;
        transcript.work(new_security.batch_work, Work::Batch)?;
        let gamma = transcript.points(1 + pin_claims.len() + indices.len());
        log_challenges(&gamma);
        let (pin_coefficients, query_coefficients) = gamma[1..].split_at(pin_claims.len());
        claim = gamma[0] * claim
            + dot(pin_coefficients, &pin_claims)
            + dot(query_coefficients, &folded_queries);
        batch_weights(&mut weights, &gamma[..1 + pins.len()], &pins);
        for (&coeff, i) in query_coefficients.iter().zip(indices) {
            for (weight, value) in
                weights
                    .iter_mut()
                    .zip(basis.scaled_at(log, F::from_bits(i as u128), coeff))
            {
                *weight += value;
            }
        }
        params = new_params;
        root = new_root;
    }
    None
}

/// Rows of `code` at `positions`, as explicit novel-basis functionals.
fn rows_at(code: Code, basis: &NovelBasis, message: &[F], positions: &[usize], out: &mut Vec<F>) {
    let lanes = code.lanes();
    let log = code.message_log - code.lanes_log;
    for &p in positions {
        let w = basis.at(log, F::from_bits(p as u128));
        let mut sums: Vec<_> = (0..lanes).map(|_| ProductSum::default()).collect();
        for (words, &weight) in message.chunks_exact(lanes).zip(&w) {
            for (sum, &word) in sums.iter_mut().zip(words) {
                sum.add(word, weight);
            }
        }
        out.extend(sums.into_iter().map(ProductSum::sum));
    }
}

/// Every message-dependent field element of the opening, as an F-linear
/// function of the level-0 message for the recorded challenges. The order
/// is the order of `trace`. `extra[level]` are additional hypothetical row
/// openings, appended after the real view (level 0 rows, then level 1 rows).
fn disclose(
    plan: &Plan,
    basis: &NovelBasis,
    message: &[F],
    extra: &[Vec<usize>; 2],
) -> (Vec<F>, Vec<F>) {
    let mut out: Vec<F> = plan.binding.iter().map(|row| dot(message, row)).collect();
    let mut extras = Vec::new();
    let mut current = message.to_vec();
    for (level, lp) in plan.levels.iter().enumerate() {
        let committed = current.clone();
        for stage in &lp.stages {
            let (pairs, _) = current.as_chunks::<2>();
            for row in &stage.deep {
                let mut sums: [ProductSum; 2] = Default::default();
                for (pair, &b) in pairs.iter().zip(row) {
                    sums[0].add(pair[0], b);
                    sums[1].add(pair[1], b);
                }
                out.extend(sums.map(ProductSum::sum));
            }
            let mut coefficients: [ProductSum; 2] = Default::default();
            for (f, w) in pairs.iter().zip(stage.weights.as_chunks::<2>().0) {
                coefficients[0].add(f[0], w[0]);
                coefficients[1].add(f[1] + f[0], w[1] + w[0]);
            }
            out.extend(coefficients.map(ProductSum::sum));
            bind_low(&mut current, stage.x);
        }
        if lp.is_final {
            out.extend_from_slice(&current);
        } else {
            out.extend(lp.pins.iter().map(|row| dot(&current, row)));
        }
        rows_at(lp.code, basis, &committed, &lp.indices, &mut out);
        rows_at(lp.code, basis, &committed, &extra[level], &mut extras);
    }
    (out, extras)
}

struct Rref {
    rows: Vec<Vec<F>>,
    pivots: Vec<usize>,
    cols: usize,
}

fn rref(mut m: Vec<Vec<F>>, cols: usize) -> Rref {
    let mut pivots = Vec::new();
    let mut r = 0;
    for c in 0..cols {
        if r == m.len() {
            break;
        }
        let Some(p) = (r..m.len()).find(|&i| m[i][c] != F::ZERO) else {
            continue;
        };
        m.swap(r, p);
        let inverse = m[r][c].inverse();
        for v in &mut m[r][c..] {
            *v *= inverse;
        }
        let pivot = m[r].clone();
        m.par_iter_mut().enumerate().for_each(|(i, row)| {
            let f = row[c];
            if i != r && f != F::ZERO {
                for (v, &p) in row[c..].iter_mut().zip(&pivot[c..]) {
                    *v += f * p;
                }
            }
        });
        pivots.push(c);
        r += 1;
    }
    m.truncate(r);
    Rref {
        rows: m,
        pivots,
        cols,
    }
}

impl Rref {
    /// The kernel element with the given values on the free columns.
    fn kernel(&self, mut free: impl FnMut(usize) -> F) -> Vec<F> {
        let mut is_pivot = vec![false; self.cols];
        for &c in &self.pivots {
            is_pivot[c] = true;
        }
        let mut x = vec![F::ZERO; self.cols];
        let free_cols: Vec<usize> = (0..self.cols).filter(|&c| !is_pivot[c]).collect();
        for &c in &free_cols {
            x[c] = free(c);
        }
        for (row, &p) in self.rows.iter().zip(&self.pivots) {
            let mut sum = ProductSum::default();
            for &c in &free_cols {
                sum.add(row[c], x[c]);
            }
            x[p] = sum.sum();
        }
        x
    }
}

fn small_rank(mut m: Vec<Vec<F>>) -> usize {
    let cols = m.first().map_or(0, Vec::len);
    let mut r = 0;
    for c in 0..cols {
        if r == m.len() {
            break;
        }
        let Some(p) = (r..m.len()).find(|&i| m[i][c] != F::ZERO) else {
            continue;
        };
        m.swap(r, p);
        let inverse = m[r][c].inverse();
        let pivot = m[r].clone();
        for row in m.iter_mut().skip(r + 1) {
            let f = row[c] * inverse;
            if f != F::ZERO {
                for (v, &p) in row[c..].iter_mut().zip(&pivot[c..]) {
                    *v += f * p;
                }
            }
        }
        r += 1;
    }
    r
}

/// For every row of the interleaved code, the rank of its `lanes` symbols
/// across the sampled codewords.
fn row_ranks(samples: &[Vec<F>], lanes: usize) -> Vec<u8> {
    let positions = samples[0].len() / lanes;
    (0..positions)
        .into_par_iter()
        .map(|p| {
            let m: Vec<Vec<F>> = (0..lanes)
                .map(|l| samples.iter().map(|s| s[p * lanes + l]).collect())
                .collect();
            small_rank(m) as u8
        })
        .collect()
}

fn seed_for(base: u64, trial: u64, label: &str) -> Seed {
    let mut hash = crate::suite::domain("Hinoki rank experiment");
    hash.update(&base.to_le_bytes());
    hash.update(&trial.to_le_bytes());
    hash.update(label.as_bytes());
    *hash.finalize().as_array()
}

struct Config {
    packed_log: usize,
    rates: [usize; 2],
    slacks: Option<[u8; 2]>,
    second_fold_log: usize,
    data_words: usize,
    query_work: usize,
    trials: u64,
    seed: u64,
    extras: Vec<[usize; 2]>,
    m1_rank: bool,
    list: bool,
    /// Shape of the packed claim weights: random, eq (a tensor of
    /// equality tables, as a multilinear evaluation claim), or unit.
    q: String,
}

fn parse() -> Config {
    let mut c = Config {
        packed_log: 15,
        rates: [6, 8],
        slacks: Some([14, 10]),
        second_fold_log: 3,
        data_words: 30_100,
        query_work: 18,
        trials: 1,
        seed: 1,
        extras: vec![[0, 0]],
        m1_rank: false,
        list: false,
        q: "random".into(),
    };
    let pair = |v: &str, sep: char| -> [usize; 2] {
        let mut it = v.split(sep).map(|x| x.parse::<usize>().expect("number"));
        [it.next().unwrap(), it.next().unwrap()]
    };
    for arg in std::env::args().skip(1) {
        let (k, v) = arg.split_once('=').expect("arguments are key=value");
        match k {
            "packed_log" => c.packed_log = v.parse().unwrap(),
            "rates" => c.rates = pair(v, ','),
            "slacks" => {
                c.slacks = (v != "none").then(|| pair(v, ',').map(|x| x as u8));
            }
            "second_fold_log" => c.second_fold_log = v.parse().unwrap(),
            "data_words" => c.data_words = v.parse().unwrap(),
            "query_work" => c.query_work = v.parse().unwrap(),
            "trials" => c.trials = v.parse().unwrap(),
            "seed" => c.seed = v.parse().unwrap(),
            "extras" => c.extras = v.split(',').map(|e| pair(e, ':')).collect(),
            "m1_rank" => c.m1_rank = v == "1",
            "list" => c.list = v == "1",
            "q" => c.q = v.into(),
            _ => panic!("unknown argument {k}"),
        }
    }
    c
}

fn histogram(ranks: &[u8], skip: &[bool]) -> Vec<usize> {
    let mut h = vec![0usize; 1 + *ranks.iter().max().unwrap_or(&0) as usize];
    for (&r, &s) in ranks.iter().zip(skip) {
        if !s {
            h[r as usize] += 1;
        }
    }
    h
}

fn duplicates(codeword: &[F], lanes: usize, skip: &[bool]) -> usize {
    let mut seen: HashMap<Vec<u128>, usize> = HashMap::new();
    for (p, row) in codeword.chunks_exact(lanes).enumerate() {
        if !skip[p] {
            *seen.entry(row.iter().map(|f| f.bits()).collect()).or_default() += 1;
        }
    }
    seen.values().filter(|&&n| n > 1).map(|&n| n).sum()
}

#[path = "experiment2.rs"]
mod v2;

pub(crate) fn main() {
    // Second-round modes (see experiment2.rs) are selected with `mode=`.
    if std::env::args().any(|a| a.starts_with("mode=")) {
        return v2::main();
    }
    let cfg = parse();
    let policy = Policy::new(
        cfg.packed_log,
        cfg.rates,
        cfg.query_work,
        cfg.second_fold_log,
        cfg.data_words,
        cfg.slacks,
    )
    .expect("policy rejected by Policy::new");
    let layout = policy.mask_layout();
    let words = layout.words;
    let pads = compact_mask::PAD_WORDS;
    let start = words - cfg.data_words;
    let first_block = start - start % layout.final_lanes;
    let code0 = policy.initial_params();
    let sec0 = policy.security(&code0, 0);
    let log1 = policy.packed_log - policy.levels[0].lanes_log;
    let code1 = policy.params(1, log1);
    let sec1 = policy.security(&code1, 1);
    println!(
        "policy: packed_log={} words={} data_words={} pads={} final_lanes={} final_words={} frame={:02x?}",
        policy.packed_log,
        words,
        cfg.data_words,
        pads,
        layout.final_lanes,
        1usize << policy.final_log(),
        policy.frame()
    );
    println!(
        "layout: start={} first_block={} zero_words={} filler_words={} occupied_blocks={}",
        start,
        first_block,
        first_block - pads,
        start - first_block,
        (words - first_block) / layout.final_lanes
    );
    println!("claim weights q: {}", cfg.q);
    println!(
        "level0: lanes={} rows={} queries={} | level1: lanes={} rows={} queries={} | view_count={}",
        code0.lanes(),
        code0.positions(),
        sec0.queries,
        code1.lanes(),
        code1.positions(),
        sec1.queries,
        policy.view_count()
    );
    let basis = NovelBasis::new(policy.packed_log);
    let mut summary_min = [usize::MAX; 2];
    let mut total_bad = 0usize;
    let mut total_zero = 0usize;

    for trial in 0..cfg.trials {
        let clock = Instant::now();
        println!("\n=== trial {trial} (seed {}) ===", cfg.seed);
        let mut rng = crate::suite::masks(&seed_for(cfg.seed, trial, "values"));
        let mixer_seed = seed_for(cfg.seed, trial, "mixer");
        let mixer = compact_mask::exp_access::mixer(&layout, &mixer_seed).expect("mixer");
        assert!(mixer.iter().all(|&(pos, _, _)| pos >= first_block));
        assert_eq!(mixer.len(), words - first_block);
        // The message G r + iota(d).
        let build = |r: &[F], d: &[F], s: F| -> Vec<F> {
            let mut m = r.to_vec();
            m.resize(words, F::ZERO);
            for &(pos, pad, scale) in &mixer {
                let word = pos
                    .checked_sub(start)
                    .map_or(F::ZERO, |i| if d.is_empty() { F::ZERO } else { s * d[i] });
                m[pos] = word + scale * m[pad];
            }
            m
        };
        let data: Vec<F> = (0..cfg.data_words).map(|_| random_field(&mut rng)).collect();
        if trial == 0 {
            // The crate's own masking draws its pads from the system. Check
            // that `build` reproduces it from those pads.
            let real = layout.mask(&data, &mixer_seed).expect("mask");
            assert!(real == build(&real[..pads], &data, F::ONE));
            println!("check: build(pads, data) equals Layout::mask");
        }
        let r0: Vec<F> = (0..pads).map(|_| random_field(&mut rng)).collect();
        let q: Vec<F> = match cfg.q.as_str() {
            "random" => (0..cfg.data_words).map(|_| random_field(&mut rng)).collect(),
            "eq" => {
                let point: Vec<F> = (0..policy.packed_log).map(|_| random_field(&mut rng)).collect();
                let mut table = equality_table(&point);
                table.truncate(cfg.data_words);
                table
            }
            "unit" => {
                let mut q = vec![F::ZERO; cfg.data_words];
                q[cfg.data_words / 3] = F::ONE;
                q
            }
            other => panic!("unknown q shape {other}"),
        };
        let target = dot(&q, &data);
        let message = build(&r0, &data, F::ONE);
        let oracle = code0.commit_salted(&message, seed_for(cfg.seed, trial, "salt0"));
        let root = oracle.root();
        let binding = policy.bind(root, &message, mixer_seed);
        let context = seed_for(cfg.seed, trial, "context");
        let claim = || PackedClaim {
            root,
            binding: &binding,
            context,
            weights: q.clone(),
            target,
        };
        let proof = prove(&policy, claim(), &message, &oracle).expect("prove");
        assert!(verify(&policy, claim(), &proof), "the real verifier rejects");
        let (plan, values) = trace(&policy, claim(), &proof).expect("trace");
        let none: [Vec<usize>; 2] = Default::default();
        let (recomputed, _) = disclose(&plan, &basis, &message, &none);
        assert_eq!(recomputed.len(), values.len());
        assert!(
            recomputed == values,
            "linear functionals do not reproduce the proof"
        );
        let full_lanes = sec1.queries; // one reconstructed lane per final row
        assert_eq!(values.len(), policy.view_count() + full_lanes);
        println!(
            "proof: {} bytes, verified; {} disclosed field elements ({} = view_count + {} reconstructed lanes) all reproduced by the linear functionals; siblings {:?}; t={:.1}s",
            proof.len(),
            values.len(),
            values.len(),
            full_lanes,
            plan.sibling_hashes,
            clock.elapsed().as_secs_f64()
        );
        if cfg.list {
            println!("level0 positions: {:?}", plan.levels[0].indices);
            println!("level1 positions: {:?}", plan.levels[1].indices);
        }

        // Hypothetical extra openings, for the margin.
        let max_extra = [0, 1].map(|l| cfg.extras.iter().map(|e| e[l]).max().unwrap());
        let mut extra: [Vec<usize>; 2] = Default::default();
        for level in 0..2 {
            let positions = plan.levels[level].code.positions();
            while extra[level].len() < max_extra[level] {
                let mut bytes = [0; 8];
                rng.fill(&mut bytes);
                let p = u64::from_le_bytes(bytes) as usize % positions;
                if !plan.levels[level].indices.contains(&p) && !extra[level].contains(&p) {
                    extra[level].push(p);
                }
            }
        }

        // A data direction with <q, d'> = 0: a difference of two data
        // vectors with the same public claim.
        let mut dprime: Vec<F> = (0..cfg.data_words).map(|_| random_field(&mut rng)).collect();
        let pivot = q.iter().position(|&w| w != F::ZERO).unwrap();
        dprime[pivot] = F::ZERO;
        dprime[pivot] = dot(&q, &dprime) * q[pivot].inverse();
        assert!(dot(&q, &dprime) == F::ZERO);

        // Columns: pads 0..2048, then the data direction.
        let column_message = |j: usize| -> Vec<F> {
            if j < pads {
                let mut r = vec![F::ZERO; pads];
                r[j] = F::ONE;
                build(&r, &[], F::ZERO)
            } else {
                build(&vec![F::ZERO; pads], &dprime, F::ONE)
            }
        };
        let columns: Vec<(Vec<F>, Vec<F>)> = (0..=pads)
            .into_par_iter()
            .map(|j| disclose(&plan, &basis, &column_message(j), &extra))
            .collect();
        let n = values.len();
        let lanes = [code0.lanes(), code1.lanes()];
        println!("matrix: {} x {} assembled; t={:.1}s", n, pads + 1, clock.elapsed().as_secs_f64());

        if cfg.m1_rank {
            for (label, folds) in [("m1 (level-1 message)", plan.levels[0].stages.len()), ("m2 (final message)", usize::MAX)] {
                let cols: Vec<Vec<F>> = (0..pads)
                    .into_par_iter()
                    .map(|j| {
                        let mut m = column_message(j);
                        for stage in plan.levels.iter().flat_map(|l| &l.stages).take(folds) {
                            bind_low(&mut m, stage.x);
                        }
                        m
                    })
                    .collect();
                let len = cols[0].len();
                let rows: Vec<Vec<F>> = (0..len)
                    .into_par_iter()
                    .map(|i| cols.iter().map(|c| c[i]).collect())
                    .collect();
                let rank = rref(rows, pads).pivots.len();
                println!("diagnostic: rank of pads -> {label} = {rank} of {len} words");
            }
        }

        for e in &cfg.extras {
            let rows_extra0 = e[0] * lanes[0];
            let rows_extra1 = e[1] * lanes[1];
            let offset1 = max_extra[0] * lanes[0];
            let total = n + rows_extra0 + rows_extra1;
            let matrix: Vec<Vec<F>> = (0..total)
                .into_par_iter()
                .map(|i| {
                    columns
                        .iter()
                        .map(|(base, ext)| {
                            if i < n {
                                base[i]
                            } else if i < n + rows_extra0 {
                                ext[i - n]
                            } else {
                                ext[offset1 + i - n - rows_extra0]
                            }
                        })
                        .collect()
                })
                .collect();
            // Rank of the view_count functionals alone (without the lanes
            // the verifier reconstructs), on the pad columns only.
            let reduced = rref(matrix, pads + 1);
            let pad_rank = reduced.pivots.iter().filter(|&&c| c < pads).count();
            let leak = reduced.pivots.contains(&pads);
            println!(
                "\n-- extras level0={} level1={} rows: functionals={} pad-rank={} kernel-dim={} data-column-pivot(clear-view leak)={} t={:.1}s",
                e[0],
                e[1],
                total,
                pad_rank,
                pads - pad_rank,
                leak,
                clock.elapsed().as_secs_f64()
            );
            if e == &[0, 0] {
                println!(
                    "   view_count={} => dependent functionals among the view: {} (pad-rank {} = view_count - {})",
                    policy.view_count(),
                    n - pad_rank - full_lanes,
                    pad_rank,
                    policy.view_count() - pad_rank
                );
            }

            let mut opened = [
                vec![false; code0.positions()],
                vec![false; code1.positions()],
            ];
            for level in 0..2 {
                for &p in plan.levels[level].indices.iter().chain(&extra[level][..e[level]]) {
                    opened[level][p] = true;
                }
            }
            let fold = |m: &[F]| -> Vec<F> {
                let mut m = m.to_vec();
                for stage in &plan.levels[0].stages {
                    bind_low(&mut m, stage.x);
                }
                m
            };
            // Pad-only kernel samples: differences of two pad vectors with
            // the same data and the same view.
            let samples = lanes[0].max(lanes[1]) + 1;
            let mut cw: [Vec<Vec<F>>; 2] = Default::default();
            for s in 0..samples {
                let x = reduced.kernel(|c| {
                    if c < pads {
                        random_field(&mut rng)
                    } else {
                        F::ZERO
                    }
                });
                let delta = build(&x[..pads], &[], F::ZERO);
                if s == 0 {
                    let extra_now = [extra[0][..e[0]].to_vec(), extra[1][..e[1]].to_vec()];
                    let (a, b) = disclose(&plan, &basis, &delta, &extra_now);
                    assert!(
                        a.iter().chain(&b).all(|&v| v == F::ZERO),
                        "kernel sample changes the view"
                    );
                    assert!(pad_rank == pads || delta.iter().any(|&v| v != F::ZERO));
                }
                cw[0].push(code_access::encode(code0, &delta));
                if s <= lanes[1] {
                    cw[1].push(code_access::encode(code1, &fold(&delta)));
                }
            }
            // One kernel sample that moves the data: a difference of two
            // (pads, data) pairs with the same view and the same claim.
            let public = (!leak).then(|| {
                let x = reduced.kernel(|c| {
                    if c < pads {
                        random_field(&mut rng)
                    } else {
                        F::ONE
                    }
                });
                let delta = build(&x[..pads], &dprime, F::ONE);
                let (a, _) = disclose(&plan, &basis, &delta, &none);
                assert!(a.iter().all(|&v| v == F::ZERO), "data sample changes the view");
                [
                    code_access::encode(code0, &delta),
                    code_access::encode(code1, &fold(&delta)),
                ]
            });
            if e == &[0, 0] && trial == 0 {
                // `encode` against the crate's direct row evaluation.
                let probe = [0, 1, 77, code0.positions() - 1];
                let direct = code_access::evaluate_rows(code0, &build(&r0, &data, F::ONE), &probe);
                let full = code_access::encode(code0, &build(&r0, &data, F::ONE));
                for (i, &p) in probe.iter().enumerate() {
                    assert!(direct[i * lanes[0]..][..lanes[0]] == full[p * lanes[0]..][..lanes[0]]);
                }
                println!("   check: full encoding matches Code::evaluate_rows at probe rows");
            }

            for level in 0..2 {
                let ranks = row_ranks(&cw[level], lanes[level]);
                let hist = histogram(&ranks, &opened[level]);
                let opened_ok = ranks
                    .iter()
                    .zip(&opened[level])
                    .all(|(&r, &o)| !o || r == 0);
                let unopened = opened[level].iter().filter(|&&o| !o).count();
                let min = hist.iter().position(|&c| c > 0).unwrap_or(0);
                let mut zero_public = 0;
                let mut zero_bad = 0;
                let mut examples = Vec::new();
                for p in 0..ranks.len() {
                    if opened[level][p] || ranks[p] != 0 {
                        continue;
                    }
                    let is_public = public.as_ref().is_some_and(|c| {
                        c[level][p * lanes[level]..][..lanes[level]]
                            .iter()
                            .all(|&v| v == F::ZERO)
                    });
                    if is_public {
                        zero_public += 1;
                    } else {
                        zero_bad += 1;
                    }
                    if examples.len() < 8 {
                        examples.push((p, is_public));
                    }
                }
                let dup = duplicates(&cw[level][0], lanes[level], &opened[level]);
                println!(
                    "   level {level}: unopened leaves={unopened} min d={min} histogram d->count {:?}",
                    hist.iter().enumerate().filter(|(_, c)| **c > 0).collect::<Vec<_>>()
                );
                println!(
                    "            d=0 leaves: view-computable={zero_public} BAD(witness-dependent)={zero_bad} {:?}; opened rows all determined={opened_ok}; unopened rows equal to another row on a kernel sample={dup}",
                    examples
                );
                if e == &[0, 0] {
                    summary_min[level] = summary_min[level].min(min);
                    total_bad += zero_bad;
                    total_zero += zero_public + zero_bad;
                    if cfg.list {
                        let low: Vec<_> = (0..ranks.len())
                            .filter(|&p| !opened[level][p] && (ranks[p] as usize) < hist.len() - 1)
                            .take(64)
                            .map(|p| (p, ranks[p]))
                            .collect();
                        println!("            leaves below the maximal d (first 64): {low:?}");
                    }
                }
            }
            println!("   t={:.1}s", clock.elapsed().as_secs_f64());
        }
    }
    println!(
        "\nSUMMARY (real view, no extras) over {} trial(s): min d level0={} level1={}; d=0 unopened leaves={}; BAD leaves={}",
        cfg.trials, summary_min[0], summary_min[1], total_zero, total_bad
    );
}
