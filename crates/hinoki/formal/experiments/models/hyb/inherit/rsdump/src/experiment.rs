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

fn seed_for(base: u64, trial: u64, label: &str) -> Seed {
    let mut hash = crate::suite::domain("Hinoki inherit dump");
    hash.update(&base.to_le_bytes());
    hash.update(&trial.to_le_bytes());
    hash.update(label.as_bytes());
    *hash.finalize().as_array()
}

fn put(out: &mut Vec<u8>, v: &[F]) {
    for x in v { out.extend_from_slice(&x.to_bytes()); }
}
fn putu(out: &mut Vec<u8>, v: u64) { out.extend_from_slice(&v.to_le_bytes()); }

pub(crate) fn main() {
    let args: Vec<String> = std::env::args().collect();
    let seed: u64 = args[1].parse().unwrap();
    let path = &args[2];
    let data_words = 30_100usize;
    let policy = Policy::new(15, [6, 8], 18, 3, data_words, Some([14, 10])).expect("policy");
    let layout = policy.mask_layout();
    let words = layout.words;
    let pads = compact_mask::PAD_WORDS;
    let code0 = policy.initial_params();
    let mut rng = crate::suite::masks(&seed_for(seed, 0, "values"));
    let mixer_seed = seed_for(seed, 0, "mixer");
    let mixer = compact_mask::exp_access::mixer(&layout, &mixer_seed).expect("mixer");
    let data: Vec<F> = (0..data_words).map(|_| random_field(&mut rng)).collect();
    // the crate's own masking (system pads)
    let message = layout.mask(&data, &mixer_seed).expect("mask");
    let q: Vec<F> = (0..data_words).map(|_| random_field(&mut rng)).collect();
    let target = dot(&q, &data);
    let oracle = code0.commit_salted(&message, seed_for(seed, 0, "salt0"));
    let root = oracle.root();
    let binding = policy.bind(root, &message, mixer_seed);
    let context = seed_for(seed, 0, "context");
    let claim = || PackedClaim { root, binding: &binding, context, weights: q.clone(), target };
    let proof = prove(&policy, claim(), &message, &oracle).expect("prove");
    assert!(verify(&policy, claim(), &proof), "the real verifier rejects");
    CHALLENGE_LOG.with(|log| *log.borrow_mut() = Some(Vec::new()));
    let (plan, values) = trace(&policy, claim(), &proof).expect("trace");
    let chal = CHALLENGE_LOG.with(|log| log.borrow_mut().take().unwrap());
    let mut out = Vec::new();
    putu(&mut out, words as u64);
    putu(&mut out, data_words as u64);
    putu(&mut out, pads as u64);
    putu(&mut out, mixer.len() as u64);
    for &(pos, pad, scale) in &mixer { putu(&mut out, pos as u64); putu(&mut out, pad as u64); put(&mut out, &[scale]); }
    put(&mut out, &message);
    put(&mut out, &q);
    put(&mut out, &[target]);
    putu(&mut out, chal.len() as u64);
    put(&mut out, &chal);
    for lp in &plan.levels {
        putu(&mut out, lp.indices.len() as u64);
        for &i in &lp.indices { putu(&mut out, i as u64); }
    }
    putu(&mut out, values.len() as u64);
    put(&mut out, &values);
    std::fs::write(path, &out).unwrap();
    println!("seed {seed}: proof {} bytes verified; {} challenges, {} values, view_count {}; wrote {}", proof.len(), chal.len(), values.len(), policy.view_count(), path);
}
