//! Third-round rank lab (child module of `experiment2.rs`). Selected with a
//! `mode=r3-*` argument. See README.md, section "Round 3".
//!
//! Unlike rounds 1 and 2 the transcript is *synthetic*: the plan (all view
//! functionals) is built by `synth`, a transcription of the weight updates
//! of `trace` / `prove_or_verify` in which every verifier challenge, every
//! query position and the pad selection are inputs. This is what makes
//! specialised challenges (boolean fold points), adversarial position sets
//! and adversarial pad selections possible. `mode=r3-validate` replays real
//! proofs through `synth` and asserts that the plan is identical to the one
//! `trace` extracts from the proof.
//!
//! Modes:
//!  * `r3-validate`  real prove/verify/trace, then `synth` replay, equality;
//!  * `r3-inst`      one family of synthetic instances: pad-rank, identity
//!                   count, pinned pads, class of every row of both trees;
//!  * `r3-trans`     scale-free ranks on partial transversals of the pad
//!                   clusters (natural ones and a greedy one), and the
//!                   one-step extension test for sampled unopened rows;
//!  * `r3-eval`      evaluation submatrices of the novel basis.

use super::*;
use std::collections::{BTreeMap, BTreeSet};

type Args = BTreeMap<String, String>;

fn args() -> Args {
    std::env::args()
        .skip(1)
        .map(|a| {
            let (k, v) = a.split_once('=').expect("arguments are key=value");
            (k.to_string(), v.to_string())
        })
        .collect()
}

fn get<T: std::str::FromStr>(a: &Args, k: &str, default: T) -> T {
    a.get(k).map_or(default, |v| v.parse().ok().unwrap_or_else(|| panic!("bad value for {k}")))
}

fn gets(a: &Args, k: &str, default: &str) -> String {
    a.get(k).cloned().unwrap_or_else(|| default.to_string())
}

fn nonzero(rng: &mut crate::suite::Reader) -> F {
    loop {
        let s = random_field(rng);
        if s != F::ZERO {
            return s;
        }
    }
}

struct Setup {
    policy: Policy,
    geo: Geo,
    codes: [Code; 2],
    queries: [usize; 2],
    basis: NovelBasis,
    data_words: usize,
    /// Identities of a generic transcript among the listed functionals:
    /// reconstructed level-1 lanes, the claim relation, zero final words,
    /// DEEP samples of the last fold.
    generic_identities: usize,
}

fn setup(a: &Args) -> Setup {
    let pair = |v: &str| -> [usize; 2] {
        let mut it = v.split(',').map(|x| x.parse::<usize>().expect("number"));
        [it.next().unwrap(), it.next().unwrap()]
    };
    let packed_log = get(a, "packed_log", 15usize);
    let rates = pair(&gets(a, "rates", "6,8"));
    let slacks = match gets(a, "slacks", "14,10").as_str() {
        "none" => None,
        v => Some(pair(v).map(|x| x as u8)),
    };
    let data_words = get(a, "data_words", 30_100usize);
    let policy = Policy::new(
        packed_log,
        rates,
        get(a, "query_work", 18usize),
        get(a, "second_fold_log", 3usize),
        data_words,
        slacks,
    )
    .expect("policy rejected by Policy::new");
    let layout = policy.mask_layout();
    let words = layout.words;
    let start = words - data_words;
    let geo = Geo {
        words,
        pads: compact_mask::PAD_WORDS,
        start,
        first_block: start - start % layout.final_lanes,
        final_lanes: layout.final_lanes,
    };
    let code0 = policy.initial_params();
    let sec0 = policy.security(&code0, 0);
    let log1 = policy.packed_log - policy.levels[0].lanes_log;
    let code1 = policy.params(1, log1);
    let sec1 = policy.security(&code1, 1);
    let last_log = policy.final_log();
    let generic_identities =
        sec1.queries + 1 + (geo.first_block - geo.pads) / geo.final_lanes + sec1.fold_samples(last_log);
    println!(
        "policy: packed_log={} words={} data_words={} pads={} final_lanes={} first_block={} start={} occupied_blocks={} | L0 lanes={} rows={} queries={} | L1 lanes={} rows={} queries={} | view_count={} generic identities={}",
        packed_log,
        words,
        data_words,
        geo.pads,
        geo.final_lanes,
        geo.first_block,
        geo.start,
        (words - geo.first_block) / geo.final_lanes,
        code0.lanes(),
        code0.positions(),
        sec0.queries,
        code1.lanes(),
        code1.positions(),
        sec1.queries,
        policy.view_count(),
        generic_identities
    );
    Setup {
        basis: NovelBasis::new(policy.packed_log),
        policy,
        geo,
        codes: [code0, code1],
        queries: [sec0.queries, sec1.queries],
        data_words,
        generic_identities,
    }
}

// ---------------------------------------------------------------------
// Synthetic plan
// ---------------------------------------------------------------------

/// The view functionals for given challenges and positions: the weight
/// updates of `trace` with the transcript replaced by `src(tag, level,
/// fold, count)`. Tags, in the order of `trace`: `bind` (binding points),
/// `gamma_init`, then per fold `deep`, `x`, `gamma_fold`, then per
/// non-final level `pin`, `gamma_level`.
fn synth(
    s: &Setup,
    mut weights: Vec<F>,
    positions: &[Vec<usize>; 2],
    src: &mut dyn FnMut(&str, usize, usize, usize) -> Vec<F>,
) -> Plan {
    let policy = &s.policy;
    let basis = &s.basis;
    let mut log = policy.packed_log;
    let mut params = policy.params(0, log);
    let lanes0 = policy.levels[0].lanes_log;
    let bind = src("bind", 0, 0, BINDING_SAMPLES);
    let mut plan = Plan {
        binding: bind
            .iter()
            .map(|&z| interleaved_evaluation_weights(basis, policy.packed_log, lanes0, z))
            .collect(),
        levels: Vec::new(),
        sibling_hashes: Vec::new(),
    };
    let gamma = src("gamma_init", 0, 0, bind.len() + 1);
    assert_eq!(weights.len(), 1 << log);
    batch_interleaved(&mut weights, &gamma, &bind, basis, log, lanes0);
    for (level, geometry) in policy.levels.iter().enumerate() {
        let security = policy.security(&params, level);
        let mut stages = Vec::new();
        for fold in 0..geometry.lanes_log {
            log -= 1;
            let initial_fold = level == 0 && fold == 0;
            let points = src("deep", level, fold, security.fold_samples(log));
            let deep_weights: Vec<_> = points
                .iter()
                .copied()
                .map(|z| {
                    if initial_fold {
                        interleaved_evaluation_weights(basis, log, geometry.lanes_log - 1, z)
                    } else {
                        basis.at(log, z)
                    }
                })
                .collect();
            let x = src("x", level, fold, 1)[0];
            stages.push(Stage { deep: deep_weights.clone(), weights: weights.clone(), x });
            bind_low(&mut weights, x);
            let gamma = src("gamma_fold", level, fold, points.len() + 1);
            batch_weights(&mut weights, &gamma, &deep_weights);
        }
        let is_final = level + 1 == policy.levels.len();
        assert_eq!(positions[level].len(), security.queries);
        assert!(positions[level].windows(2).all(|w| w[0] < w[1]));
        assert!(*positions[level].last().unwrap() < security.positions);
        if is_final {
            plan.levels.push(LevelPlan {
                code: params,
                stages,
                pins: Vec::new(),
                indices: positions[level].clone(),
                is_final,
            });
            return plan;
        }
        let new_params = policy.params(level + 1, log);
        let new_security = policy.security(&new_params, level + 1);
        let pin_points = src("pin", level, 0, new_security.binding_samples(log));
        let pins: Vec<_> = pin_points.into_iter().map(|z| basis.at(log, z)).collect();
        let gamma = src("gamma_level", level, 0, 1 + pins.len() + positions[level].len());
        batch_weights(&mut weights, &gamma[..1 + pins.len()], &pins);
        for (&coeff, &i) in gamma[1 + pins.len()..].iter().zip(&positions[level]) {
            for (weight, value) in weights.iter_mut().zip(basis.scaled_at(log, F::from_bits(i as u128), coeff)) {
                *weight += value;
            }
        }
        plan.levels.push(LevelPlan { code: params, stages, pins, indices: positions[level].clone(), is_final });
        params = new_params;
    }
    unreachable!()
}

fn plans_equal(a: &Plan, b: &Plan) -> bool {
    a.binding == b.binding
        && a.levels.len() == b.levels.len()
        && a.levels.iter().zip(&b.levels).all(|(x, y)| {
            x.pins == y.pins
                && x.indices == y.indices
                && x.is_final == y.is_final
                && x.stages.len() == y.stages.len()
                && x.stages.iter().zip(&y.stages).all(|(s, t)| s.deep == t.deep && s.weights == t.weights && s.x == t.x)
        })
}

/// Challenge specialisations.
struct Chal {
    /// Per level: `rand`, or one character per fold: `0`, `1`, `r`
    /// (random field element), `b` (random boolean).
    fold: [String; 2],
    /// `rand`, `zero`, `one`, `dom` (points of the evaluation domain).
    deep: String,
    /// `rand`, `g0one` (leading batching scalar 1), `unit` (leading 1, rest 0).
    gamma: String,
}

impl Chal {
    fn from(a: &Args) -> Self {
        Chal {
            fold: [gets(a, "fold0", "rand"), gets(a, "fold1", "rand")],
            deep: gets(a, "deep", "rand"),
            gamma: gets(a, "gamma", "rand"),
        }
    }

    fn draw(&self, tag: &str, level: usize, fold: usize, count: usize, rng: &mut crate::suite::Reader) -> Vec<F> {
        let mut v: Vec<F> = (0..count).map(|_| random_field(rng)).collect();
        match tag {
            "x" => {
                let spec = &self.fold[level];
                if spec != "rand" {
                    match spec.as_bytes()[fold] {
                        b'0' => v[0] = F::ZERO,
                        b'1' => v[0] = F::ONE,
                        b'r' => {}
                        // A uniformly random boolean value.
                        b'b' => v[0] = if v[0].bits() & 1 == 1 { F::ONE } else { F::ZERO },
                        _ => panic!("fold spec"),
                    }
                }
            }
            "deep" => match self.deep.as_str() {
                "rand" => {}
                "zero" => v.fill(F::ZERO),
                "one" => v.fill(F::ONE),
                "dom" => {
                    for z in &mut v {
                        *z = F::from_bits(z.bits() & 0x1ffff);
                    }
                }
                _ => panic!("deep spec"),
            },
            "gamma_init" | "gamma_fold" | "gamma_level" => match self.gamma.as_str() {
                "rand" => {}
                "g0one" => v[0] = F::ONE,
                "unit" => {
                    v.fill(F::ZERO);
                    v[0] = F::ONE;
                }
                _ => panic!("gamma spec"),
            },
            _ => {}
        }
        v
    }
}

/// `extend_weights` for an arbitrary mixer list.
fn extend_q(g: &Geo, mixer: &Mixer, q: &[F]) -> Vec<F> {
    let mut result = vec![F::ZERO; g.words];
    result[g.start..].copy_from_slice(q);
    for &(pos, pad, scale) in mixer {
        if let Some(i) = pos.checked_sub(g.start) {
            result[pad] += scale * q[i];
        }
    }
    result
}

// ---------------------------------------------------------------------
// Positions and pad selections
// ---------------------------------------------------------------------

/// `spec` is `+`-separated: `rand`, an explicit list `3.7.9`, or `a-b*k`
/// (k distinct random positions in [a, b)). The remaining positions are
/// drawn uniformly from `fill` = `a-b`, optionally with `%m:r` (residue).
fn positions(spec: &str, fill: &str, count: usize, n: usize, rng: &mut crate::suite::Reader) -> Vec<usize> {
    let range = |v: &str| -> (usize, usize) {
        let (a, b) = v.split_once('-').expect("range a-b");
        (a.parse().unwrap(), b.parse().unwrap())
    };
    let mut set = BTreeSet::new();
    for part in spec.split('+') {
        if part == "rand" || part.is_empty() {
            continue;
        }
        if let Some((r, k)) = part.split_once('*') {
            let (lo, hi) = range(r);
            let k: usize = k.parse().unwrap();
            let target = set.len() + k;
            assert!(hi <= n && (lo..hi).filter(|p| !set.contains(p)).count() >= k);
            while set.len() < target {
                set.insert(lo + rand_usize(rng, hi - lo));
            }
        } else {
            for p in part.split('.') {
                let p: usize = p.parse().unwrap();
                assert!(p < n);
                set.insert(p);
            }
        }
    }
    assert!(set.len() <= count, "more positions than queries");
    let (fill, residue) = match fill.split_once('%') {
        Some((f, m)) => {
            let (m, r) = m.split_once(':').unwrap();
            (f, Some((m.parse::<usize>().unwrap(), r.parse::<usize>().unwrap())))
        }
        None => (fill, None),
    };
    let (lo, hi) = if fill == "all" { (0, n) } else { range(fill) };
    assert!(hi <= n);
    while set.len() < count {
        let p = lo + rand_usize(rng, hi - lo);
        if residue.is_none_or(|(m, r)| p % m == r) {
            set.insert(p);
        }
    }
    set.into_iter().collect()
}

/// A pad selection that satisfies both mixer rules (distinct pads within a
/// final lane, `pad % final_lanes != lane`), drawn uniformly among the
/// pads that satisfy `rule`; if none is left the choice falls back to any
/// admissible pad (the number of fallbacks is returned).
fn gen_mixer(g: &Geo, rule: &str, real: &Mixer, rng: &mut crate::suite::Reader) -> (Mixer, usize) {
    let l = g.final_lanes;
    let pad_blocks = g.pads / l;
    let blocks = (g.words - g.first_block) / l;
    let mut parts = rule.split(':');
    let kind = parts.next().unwrap();
    let p1: usize = parts.next().map_or(0, |v| v.parse().unwrap());
    let p2: usize = parts.next().map_or(0, |v| v.parse().unwrap());
    if kind == "real" {
        return (real.clone(), 0);
    }
    // Per-block random data used by some rules.
    let block_sets: Vec<Vec<usize>> = (0..blocks)
        .map(|_| {
            let mut set = BTreeSet::new();
            while set.len() < p1.clamp(1, pad_blocks) {
                set.insert(rand_usize(rng, pad_blocks));
            }
            set.into_iter().collect()
        })
        .collect();
    let mut hub = BTreeSet::new();
    while hub.len() < blocks {
        hub.insert(rand_usize(rng, g.pads));
    }
    let hub: Vec<usize> = hub.into_iter().collect();
    let allowed = |b: usize, lane: usize, pad: usize| -> bool {
        match kind {
            "uniform" => true,
            // All words draw from the first p1 pad blocks.
            "fewpads" => pad / l < p1,
            // Each occupied block draws from its own p1 random pad blocks.
            "blocks" => block_sets[b].contains(&(pad / l)),
            // Maximal collisions: one pad per occupied block.
            "collide" => pad == hub[b],
            // Pad in the same level-0 lane (mod p1 = 16), or level-1 lane.
            "lane" => pad % p1 == lane % p1,
            "notlane" => pad % p1 != lane % p1,
            // Pad in the same level-1 lane: (word >> 4) mod 8.
            "l1lane" => (pad >> 4) % 8 == (lane >> 4) % 8,
            // The first p2 occupied blocks draw from pad block p1.
            "into" => b >= p2 || pad / l == p1,
            // The first p2 occupied blocks draw from the pads below p1.
            "below" => b >= p2 || pad < p1,
            _ => panic!("unknown pad rule {kind}"),
        }
    };
    let mut mixer = Vec::new();
    let mut fallbacks = 0;
    for lane in 0..l {
        let mut used = vec![false; g.pads];
        for b in 0..blocks {
            let admissible: Vec<usize> = (0..g.pads).filter(|&j| j % l != lane && !used[j]).collect();
            let preferred: Vec<usize> = admissible.iter().copied().filter(|&j| allowed(b, lane, j)).collect();
            let pool = if preferred.is_empty() {
                fallbacks += 1;
                &admissible
            } else {
                &preferred
            };
            let pad = pool[rand_usize(rng, pool.len())];
            used[pad] = true;
            mixer.push((g.first_block + b * l + lane, pad, nonzero(rng)));
        }
    }
    (mixer, fallbacks)
}

fn check_mixer(g: &Geo, mixer: &Mixer) {
    let l = g.final_lanes;
    let mut seen = vec![vec![false; g.pads]; l];
    let mut mixed = vec![false; g.words];
    for &(pos, pad, _) in mixer {
        assert!(pos >= g.first_block && pad < g.pads && pad % l != pos % l);
        assert!(!std::mem::replace(&mut seen[pos % l][pad], true), "pad repeated in a final lane");
        assert!(!std::mem::replace(&mut mixed[pos], true));
    }
    assert!(mixed[g.first_block..].iter().all(|&m| m));
}

fn clusters(g: &Geo, mixer: &Mixer) -> Vec<Vec<usize>> {
    let mut c = vec![Vec::new(); g.pads];
    for &(pos, pad, _) in mixer {
        c[pad].push(pos);
    }
    for v in &mut c {
        v.sort_unstable();
    }
    c
}

// ---------------------------------------------------------------------
// Instance analysis (pad space, real or specialised scales)
// ---------------------------------------------------------------------

struct A3 {
    n: usize,
    pad_rank: usize,
    leak: usize,
    ranks: [Vec<u8>; 2],
    class: [Vec<u8>; 2],
    /// Pads on which every kernel vector vanishes (pinned given the data).
    pinned: Vec<usize>,
    /// Those that also vanish on same-view pairs with different data.
    pinned_clear: Vec<usize>,
}

fn analyze3(env: &Env<'_>, mixer: &Mixer, samples: usize, rng: &mut crate::suite::Reader, check: bool) -> A3 {
    let g = env.geo;
    let tables = fold_tables(env.plan);
    let list = specs(env.plan, g.words);
    let n = list.len();
    let matrix: Vec<Vec<F>> = list
        .par_iter()
        .map(|spec| restrict(&functional(spec, &tables, env.basis, g.words), g, mixer, env.dprime))
        .collect();
    let ech = echelon(matrix, g.pads + DIRECTIONS);
    let pad_rank = ech.pivots.iter().filter(|&&c| c < g.pads).count();
    let leak = ech.pivots.iter().filter(|&&c| c >= g.pads).count();
    let none: [Vec<usize>; 2] = Default::default();
    let mut cw: [Vec<Vec<F>>; 2] = Default::default();
    let mut pinned = vec![true; g.pads];
    for s in 0..samples {
        let x = ech.kernel(|c| if c < g.pads { random_field(rng) } else { F::ZERO });
        for (p, &v) in pinned.iter_mut().zip(&x) {
            *p &= v == F::ZERO;
        }
        let delta = build(g, mixer, &x[..g.pads], None);
        if check && s == 0 {
            let (a, _) = disclose(env.plan, env.basis, &delta, &none);
            assert!(a.iter().all(|&v| v == F::ZERO), "kernel sample changes the view");
        }
        cw[0].push(code_access::encode(env.codes[0], &delta));
        cw[1].push(code_access::encode(env.codes[1], &env.fold0(&delta)));
    }
    let mut pinned_clear = pinned.clone();
    let public = (leak < DIRECTIONS).then(|| {
        let mut out: Option<[Vec<F>; 2]> = None;
        for round in 0..2 {
            let x = ech.kernel(|_| random_field(rng));
            assert!(x[g.pads..].iter().any(|&v| v != F::ZERO));
            for (p, &v) in pinned_clear.iter_mut().zip(&x) {
                *p &= v == F::ZERO;
            }
            let delta = build(g, mixer, &x[..g.pads], Some(&combine(env.dprime, &x[g.pads..])));
            if check && round == 0 {
                let (a, _) = disclose(env.plan, env.basis, &delta, &none);
                assert!(a.iter().all(|&v| v == F::ZERO), "data sample changes the view");
            }
            if round == 0 {
                out = Some([
                    code_access::encode(env.codes[0], &delta),
                    code_access::encode(env.codes[1], &env.fold0(&delta)),
                ]);
            }
        }
        out.unwrap()
    });
    let mut ranks: [Vec<u8>; 2] = Default::default();
    let mut class: [Vec<u8>; 2] = Default::default();
    for level in 0..2 {
        let lanes = env.codes[level].lanes();
        ranks[level] = row_ranks(&cw[level], lanes);
        let mut opened = vec![false; env.codes[level].positions()];
        for &p in &env.plan.levels[level].indices {
            opened[p] = true;
        }
        class[level] = (0..opened.len())
            .map(|p| {
                if opened[p] {
                    assert!(ranks[level][p] == 0, "an opened row moves on the kernel");
                    OPENED
                } else if ranks[level][p] > 0 {
                    HIDDEN
                } else {
                    match &public {
                        None => UNDET,
                        Some(c) => {
                            if c[level][p * lanes..][..lanes].iter().all(|&v| v == F::ZERO) {
                                VIEWC
                            } else {
                                BAD
                            }
                        }
                    }
                }
            })
            .collect();
    }
    let idx = |v: &[bool]| (0..v.len()).filter(|&j| v[j]).collect::<Vec<_>>();
    A3 { n, pad_rank, leak, ranks, class, pinned: idx(&pinned), pinned_clear: idx(&pinned_clear) }
}

fn compress(v: &[usize]) -> String {
    // Runs "a-b" of consecutive integers.
    let mut out = Vec::new();
    let mut i = 0;
    while i < v.len() {
        let mut j = i;
        while j + 1 < v.len() && v[j + 1] == v[j] + 1 {
            j += 1;
        }
        out.push(if j > i { format!("{}-{}", v[i], v[j]) } else { format!("{}", v[i]) });
        i = j + 1;
    }
    if out.len() > 24 {
        out.truncate(24);
        out.push("...".into());
    }
    out.join(",")
}

fn report(s: &Setup, a: &A3, positions: &[Vec<usize>; 2], samples: usize) -> (usize, usize, usize) {
    let expected = a.n - s.generic_identities;
    println!(
        "   rows={} pad-rank={} kernel-dim={} leak-dim={} | rows - generic identities = {} => extra deficit {} | pinned pads: given data {} [{}], in the clear {}",
        a.n,
        a.pad_rank,
        s.geo.pads - a.pad_rank,
        a.leak,
        expected,
        expected as isize - a.pad_rank as isize,
        a.pinned.len(),
        compress(&a.pinned),
        a.pinned_clear.len(),
    );
    let (mut d0, mut sc, mut bc) = (0, 0, 0);
    for level in 0..2 {
        let class = &a.class[level];
        let lanes = s.codes[level].lanes();
        let full = (lanes - level).min(samples);
        let count = |c: u8| class.iter().filter(|&&x| x == c).count();
        let h = hist(class.iter().zip(&a.ranks[level]).filter(|(c, _)| **c != OPENED).map(|(_, r)| *r));
        let min_d = h.first().map_or(0, |x| x.0);
        let low: Vec<_> = (0..class.len())
            .filter(|&p| class[p] != OPENED && (a.ranks[level][p] as usize) < full)
            .take(40)
            .map(|p| (p, a.ranks[level][p], ["O", "H", "S", "B", "U"][class[p] as usize]))
            .collect();
        println!(
            "   L{level}: unopened={} d-hist={:?} S={} B={} undet={} | min a' = pad-rank + min d = {} (b_up generic = {}) | rows below full d (first 40): {:?}",
            class.len() - count(OPENED),
            h,
            count(VIEWC),
            count(BAD),
            count(UNDET),
            a.pad_rank + min_d,
            expected + 1,
            low
        );
        println!("       positions L{level}: [{}]", compress(&positions[level]));
        d0 += h.iter().filter(|x| x.0 == 0).map(|x| x.1).sum::<usize>();
        sc += count(VIEWC);
        bc += count(BAD) + count(UNDET);
    }
    (d0, sc, bc)
}

// ---------------------------------------------------------------------
// Partial transversals (scale-free)
// ---------------------------------------------------------------------

/// Incremental row echelon: vectors are added one by one.
#[derive(Default)]
struct Inc {
    rows: Vec<Vec<F>>,
    pivots: Vec<usize>,
}

impl Inc {
    /// Reduce `v` against the basis; returns the first nonzero index.
    fn reduce(&self, v: &mut [F]) -> Option<usize> {
        for (row, &p) in self.rows.iter().zip(&self.pivots) {
            let f = v[p];
            if f != F::ZERO {
                for (a, &b) in v[p..].iter_mut().zip(&row[p..]) {
                    *a += f * b;
                }
            }
        }
        v.iter().position(|&x| x != F::ZERO)
    }

    fn add(&mut self, mut v: Vec<F>) -> bool {
        match self.reduce(&mut v) {
            None => false,
            Some(p) => {
                let inverse = v[p].inverse();
                for x in &mut v[p..] {
                    *x *= inverse;
                }
                self.rows.push(v);
                self.pivots.push(p);
                true
            }
        }
    }
}

/// All functionals as vectors over the message words.
fn full_phi(env: &Env<'_>, list: &[Spec<'_>]) -> Vec<Vec<F>> {
    let tables = fold_tables(env.plan);
    list.par_iter().map(|spec| functional(spec, &tables, env.basis, env.geo.words)).collect()
}

/// A named partial transversal: at most one coordinate per pad cluster.
fn sigma(
    rule: &str,
    g: &Geo,
    cl: &[Vec<usize>],
    phi: &[Vec<F>],
    rng: &mut crate::suite::Reader,
) -> Vec<usize> {
    let mut parts = rule.split(':');
    let kind = parts.next().unwrap();
    let p1: usize = parts.next().map_or(0, |v| v.parse().unwrap());
    let sigma: Vec<usize> = match kind {
        "pads" => (0..g.pads).collect(),
        // One final lane: a transversal by the two mixer rules.
        "lane" => (0..g.words / g.final_lanes)
            .map(|k| k * g.final_lanes + p1)
            .filter(|&u| u < g.pads || u >= g.first_block)
            .collect(),
        "mixfirst" => (0..g.pads).map(|j| cl[j].first().copied().unwrap_or(j)).collect(),
        "mixlast" => (0..g.pads).map(|j| cl[j].last().copied().unwrap_or(j)).collect(),
        "mixrand" => (0..g.pads)
            .map(|j| if cl[j].is_empty() { j } else { cl[j][rand_usize(rng, cl[j].len())] })
            .collect(),
        // Prefer a mixed word of level-0 lane p1 (mod 16), else the pad.
        "l0lane" => (0..g.pads)
            .map(|j| cl[j].iter().copied().find(|u| u % 16 == p1).unwrap_or(j))
            .collect(),
        // Greedy: clusters in pad order; inside a cluster the mixed words
        // (ascending), then the pad; keep the first coordinate that raises
        // the rank of the selected columns.
        "greedy" | "greedypad" => {
            let n = phi.len();
            let mut inc = Inc::default();
            let mut out = Vec::new();
            for j in 0..g.pads {
                let mut cand: Vec<usize> = cl[j].clone();
                if kind == "greedypad" {
                    cand.insert(0, j);
                } else {
                    cand.push(j);
                }
                for u in cand {
                    let col: Vec<F> = (0..n).map(|i| phi[i][u]).collect();
                    if inc.add(col) {
                        out.push(u);
                        break;
                    }
                }
            }
            out
        }
        _ => panic!("unknown transversal rule {kind}"),
    };
    // It must be a partial transversal.
    let mut owner = vec![usize::MAX; g.words];
    for (j, c) in cl.iter().enumerate() {
        owner[j] = j;
        for &u in c {
            owner[u] = j;
        }
    }
    let mut seen = vec![false; g.pads];
    for &u in &sigma {
        assert!(owner[u] != usize::MAX, "coordinate {u} is a zero word");
        assert!(!std::mem::replace(&mut seen[owner[u]], true), "not a partial transversal");
    }
    sigma
}

// ---------------------------------------------------------------------
// Modes
// ---------------------------------------------------------------------

pub(super) fn main() {
    let a = args();
    println!("# args: {}", std::env::args().skip(1).collect::<Vec<_>>().join(" "));
    match gets(&a, "mode", "").as_str() {
        "r3-validate" => validate(&a),
        "r3-inst" => instances(&a),
        "r3-trans" => transversals(&a),
        "r3-eval" => eval_matrices(&a),
        "r3-sfamily" => s_family(&a),
        other => panic!("unknown mode {other}"),
    }
}

/// Real proofs replayed through `synth`.
fn validate(a: &Args) {
    let s = setup(a);
    let seed = get(a, "seed", 1u64);
    for trial in 0..get(a, "trials", 2u64) {
        let mut rng = crate::suite::masks(&seed_for(seed, trial, "values3"));
        let layout = s.policy.mask_layout();
        let mixer_seed = seed_for(seed, trial, "mixer");
        let real = compact_mask::exp_access::mixer(&layout, &mixer_seed).expect("mixer");
        check_mixer(&s.geo, &real);
        let q_shape = gets(a, "q", "random");
        CHALLENGE_LOG.with(|log| *log.borrow_mut() = Some(Vec::new()));
        let pr = prove_once(&s.policy, &s.basis, &s.geo, &real, true, &q_shape, s.data_words, seed, trial, &mut rng);
        let log = CHALLENGE_LOG.with(|log| log.borrow_mut().take()).unwrap();
        // prove_once calls `trace` once; recover q from the first stage.
        let weights0 = &pr.plan.levels[0].stages[0].weights;
        let mut cursor = 0;
        let mut src = |_: &str, _: usize, _: usize, count: usize| {
            let v = log[cursor..cursor + count].to_vec();
            cursor += count;
            v
        };
        // The extended weights before batching are not stored in the plan;
        // rebuild q from the same generator stream as prove_once.
        let mut rng2 = crate::suite::masks(&seed_for(seed, trial, "values3"));
        let _data: Vec<F> = (0..s.data_words).map(|_| random_field(&mut rng2)).collect();
        let _r0: Vec<F> = (0..s.geo.pads).map(|_| random_field(&mut rng2)).collect();
        let q: Vec<F> = match q_shape.as_str() {
            "random" => (0..s.data_words).map(|_| random_field(&mut rng2)).collect(),
            "zero" => vec![F::ZERO; s.data_words],
            other => panic!("validate supports q=random|zero, not {other}"),
        };
        let ext = extend_q(&s.geo, &real, &q);
        assert!(ext == layout.extend_weights(&q, &mixer_seed).unwrap(), "extend_q differs from the crate");
        let positions = [pr.plan.levels[0].indices.clone(), pr.plan.levels[1].indices.clone()];
        let plan = synth(&s, ext, &positions, &mut src);
        assert_eq!(cursor, log.len(), "challenge log not consumed exactly");
        assert!(plan.levels[0].stages[0].weights == *weights0);
        assert!(plans_equal(&plan, &pr.plan), "synthetic plan differs from the traced plan");
        println!(
            "validate trial {trial}: real proof {} bytes verified; {} challenges replayed; synthetic plan == traced plan (binding rows, DEEP rows, weights, fold points, pins, positions): OK",
            pr.proof_len,
            log.len()
        );
    }
}

struct Instance {
    plan: Plan,
    mixer: Mixer,
    dprime: Vec<Vec<F>>,
    positions: [Vec<usize>; 2],
    fallbacks: usize,
}

fn make_instance(s: &Setup, a: &Args, seed: u64, trial: u64, rng: &mut crate::suite::Reader) -> Instance {
    let g = &s.geo;
    let layout = s.policy.mask_layout();
    let real = compact_mask::exp_access::mixer(&layout, &seed_for(seed, trial, "mixer")).expect("mixer");
    let (mut mixer, fallbacks) = gen_mixer(g, &gets(a, "pi", "real"), &real, rng);
    check_mixer(g, &mixer);
    let positions = [
        positions(&gets(a, "pos0", "rand"), &gets(a, "fill0", "all"), s.queries[0], s.codes[0].positions(), rng),
        positions(&gets(a, "pos1", "rand"), &gets(a, "fill1", "all"), s.queries[1], s.codes[1].positions(), rng),
    ];
    // Scale specialisation: zero outside a partial transversal.
    let scales = gets(a, "scales", "rand");
    if scales != "rand" {
        let cl = clusters(g, &mixer);
        let keep: BTreeSet<usize> = sigma(&scales, g, &cl, &[], rng).into_iter().collect();
        for m in &mut mixer {
            if !keep.contains(&m.0) {
                m.2 = F::ZERO;
            }
        }
    }
    let q: Vec<F> = match gets(a, "q", "zero").as_str() {
        "zero" => vec![F::ZERO; s.data_words],
        "random" => (0..s.data_words).map(|_| random_field(rng)).collect(),
        other => panic!("q={other}"),
    };
    let chal = Chal::from(a);
    let mut src = |tag: &str, level: usize, fold: usize, count: usize| chal.draw(tag, level, fold, count, rng);
    let plan = synth(s, extend_q(g, &mixer, &q), &positions, &mut src);
    let dprime: Vec<Vec<F>> = (0..DIRECTIONS)
        .map(|_| {
            let mut d: Vec<F> = (0..s.data_words).map(|_| random_field(rng)).collect();
            if let Some(pivot) = q.iter().position(|&w| w != F::ZERO) {
                d[pivot] = F::ZERO;
                d[pivot] = dot(&q, &d) * q[pivot].inverse();
            }
            d
        })
        .collect();
    Instance { plan, mixer, dprime, positions, fallbacks }
}

fn instances(a: &Args) {
    let s = setup(a);
    let seed = get(a, "seed", 1u64);
    let samples = get(a, "samples", 17usize);
    let (mut tot_d0, mut tot_s, mut tot_b, mut n) = (0, 0, 0, 0);
    let mut ranks: BTreeMap<usize, usize> = BTreeMap::new();
    for trial in get(a, "first", 0u64)..get(a, "first", 0u64) + get(a, "trials", 1u64) {
        let clock = Instant::now();
        let mut rng = crate::suite::masks(&seed_for(seed, trial, "values3"));
        let inst = make_instance(&s, a, seed, trial, &mut rng);
        let env = Env { geo: &s.geo, plan: &inst.plan, basis: &s.basis, codes: s.codes, dprime: &inst.dprime };
        let an = analyze3(&env, &inst.mixer, samples, &mut rng, true);
        let cl = clusters(&s.geo, &inst.mixer);
        println!(
            "inst trial {trial} seed {seed}: pi={} (fallbacks {}; pads in use {}, largest cluster {}) pos0={} pos1={} fold0={} fold1={} deep={} gamma={} scales={} q={}",
            gets(a, "pi", "real"),
            inst.fallbacks,
            cl.iter().filter(|c| !c.is_empty()).count(),
            cl.iter().map(Vec::len).max().unwrap(),
            gets(a, "pos0", "rand"),
            gets(a, "pos1", "rand"),
            gets(a, "fold0", "rand"),
            gets(a, "fold1", "rand"),
            gets(a, "deep", "rand"),
            gets(a, "gamma", "rand"),
            gets(a, "scales", "rand"),
            gets(a, "q", "zero"),
        );
        let (d0, sc, bc) = report(&s, &an, &inst.positions, samples);
        tot_d0 += d0;
        tot_s += sc;
        tot_b += bc;
        n += 1;
        *ranks.entry(an.pad_rank).or_default() += 1;
        println!("   t={:.1}s", clock.elapsed().as_secs_f64());
    }
    println!("TOTAL r3-inst: instances={n} pad-rank->count={ranks:?} d=0 rows={tot_d0} S={tot_s} B-or-undetermined={tot_b}");
}

/// Inverse of a square matrix (Gauss-Jordan); panics if singular.
fn invert(mut m: Vec<Vec<F>>) -> Vec<Vec<F>> {
    let n = m.len();
    for (i, row) in m.iter_mut().enumerate() {
        assert_eq!(row.len(), n);
        row.resize(2 * n, F::ZERO);
        row[n + i] = F::ONE;
    }
    for c in 0..n {
        let p = (c..n).find(|&i| m[i][c] != F::ZERO).expect("singular matrix");
        m.swap(c, p);
        let inverse = m[c][c].inverse();
        for v in &mut m[c][c..] {
            *v *= inverse;
        }
        let pivot = m[c].clone();
        m.par_iter_mut().enumerate().for_each(|(i, row)| {
            let f = row[c];
            if i != c && f != F::ZERO {
                for (v, &p) in row[c..].iter_mut().zip(&pivot[c..]) {
                    *v += f * p;
                }
            }
        });
    }
    m.into_iter().map(|row| row[n..].to_vec()).collect()
}

/// An explicit partial transversal on which the view has the same rank as
/// on the pad space at random scales. Start from a nonsingular square
/// submatrix of `Phi G` (random scales) and replace its columns one by one
/// by a single coordinate of the same cluster; by multilinearity of the
/// determinant in each column some coordinate keeps it nonzero. The
/// inverse is maintained by rank-one updates. `pad_first` sets the order
/// in which the coordinates of a cluster are tried.
fn exchange_transversal(
    g: &Geo,
    mixer: &Mixer,
    cl: &[Vec<usize>],
    phi: &[Vec<F>],
    pad_first: bool,
) -> Vec<usize> {
    let mut inc = Inc::default();
    let mut rows = Vec::new();
    for (i, w) in phi.iter().enumerate() {
        if inc.add(restrict(w, g, mixer, &[])) {
            rows.push(i);
        }
    }
    let n = rows.len();
    let cols = inc.pivots.clone();
    let m: Vec<Vec<F>> = rows
        .par_iter()
        .map(|&i| {
            let r = restrict(&phi[i], g, mixer, &[]);
            cols.iter().map(|&j| r[j]).collect()
        })
        .collect();
    let mut inv = invert(m);
    let mut out = Vec::with_capacity(n);
    for (c, &j) in cols.iter().enumerate() {
        let mut cand: Vec<usize> = cl[j].clone();
        if pad_first {
            cand.insert(0, j);
        } else {
            cand.push(j);
        }
        let mut done = false;
        for u in cand {
            let v: Vec<F> = rows.iter().map(|&i| phi[i][u]).collect();
            let t = dot(&inv[c], &v);
            if t == F::ZERO {
                continue;
            }
            // New column c is v: inv <- (I - (w - e_c) e_c^T / t) inv, w = inv v.
            let w: Vec<F> = inv.par_iter().map(|row| dot(row, &v)).collect();
            let scale = t.inverse();
            for x in &mut inv[c] {
                *x *= scale;
            }
            let pivot = inv[c].clone();
            inv.par_iter_mut().enumerate().for_each(|(i, row)| {
                if i != c && w[i] != F::ZERO {
                    for (x, &p) in row.iter_mut().zip(&pivot) {
                        *x += w[i] * p;
                    }
                }
            });
            out.push(u);
            done = true;
            break;
        }
        assert!(done, "no coordinate of cluster {j} keeps the minor nonzero (contradicts multilinearity)");
    }
    out
}

/// Scale-free ranks of the view on partial transversals, and the one-step
/// extension test for sampled unopened rows.
fn transversals(a: &Args) {
    let s = setup(a);
    let g = &s.geo;
    let seed = get(a, "seed", 1u64);
    let rules = gets(a, "sigma", "pads,lane:0,mixfirst,mixrand,greedy");
    let sample_rows = get(a, "rows", 24usize);
    for trial in get(a, "first", 0u64)..get(a, "first", 0u64) + get(a, "trials", 1u64) {
        let clock = Instant::now();
        let mut rng = crate::suite::masks(&seed_for(seed, trial, "values3"));
        assert!(gets(a, "q", "zero") == "zero", "the transversal theory needs scale-free functionals (q=zero)");
        let inst = make_instance(&s, a, seed, trial, &mut rng);
        let env = Env { geo: g, plan: &inst.plan, basis: &s.basis, codes: s.codes, dprime: &inst.dprime };
        let list = specs(&inst.plan, g.words);
        let phi = full_phi(&env, &list);
        let n = phi.len();
        let cl = clusters(g, &inst.mixer);
        // Reference: pad-rank at the real (random) scales.
        let reference = {
            let m: Vec<Vec<F>> = phi.par_iter().map(|w| restrict(w, g, &inst.mixer, &[])).collect();
            echelon(m, g.pads).pivots.len()
        };
        println!(
            "trans trial {trial} seed {seed}: pi={} pos0={} pos1={} fold0={} fold1={} deep={} gamma={} | rows={} pad-rank at random scales={} (rows - generic identities = {})",
            gets(a, "pi", "real"),
            gets(a, "pos0", "rand"),
            gets(a, "pos1", "rand"),
            gets(a, "fold0", "rand"),
            gets(a, "fold1", "rand"),
            gets(a, "deep", "rand"),
            gets(a, "gamma", "rand"),
            n,
            reference,
            n - s.generic_identities
        );
        // Sampled unopened rows: the lowest ones and random ones.
        let tables = fold_tables(&inst.plan);
        let k1 = s.policy.levels[0].lanes_log;
        let mut sample: Vec<(usize, usize)> = Vec::new();
        for level in 0..2 {
            let opened: BTreeSet<usize> = inst.positions[level].iter().copied().collect();
            let mut rows: Vec<usize> = (0..get(a, "lowrows", 4usize)).filter(|p| !opened.contains(p)).collect();
            let target = rows.len() + sample_rows;
            while rows.len() < target {
                let p = rand_usize(&mut rng, s.codes[level].positions());
                if !opened.contains(&p) && !rows.contains(&p) {
                    rows.push(p);
                }
            }
            sample.extend(rows.into_iter().map(|p| (level, p)));
        }
        for rule in rules.split(',') {
            let t0 = Instant::now();
            let sg = match rule {
                "exchange" => exchange_transversal(g, &inst.mixer, &cl, &phi, false),
                "exchangepad" => exchange_transversal(g, &inst.mixer, &cl, &phi, true),
                _ => sigma(rule, g, &cl, &phi, &mut rng),
            };
            let in_sigma: BTreeSet<usize> = sg.iter().copied().collect();
            let pads_in = sg.iter().filter(|&&u| u < g.pads).count();
            // Coordinates of clusters not met by sigma.
            let mut used = vec![false; g.pads];
            let mut owner = vec![usize::MAX; g.words];
            for (j, c) in cl.iter().enumerate() {
                owner[j] = j;
                for &u in c {
                    owner[u] = j;
                }
            }
            for &u in &sg {
                used[owner[u]] = true;
            }
            // Compressed columns: sigma, then two random combinations of the
            // coordinates in clusters not met by sigma, then two random
            // combinations of the remaining coordinates (zero words carry
            // no functional). A functional that vanishes on a random
            // combination vanishes on all its coordinates, up to 2^-128.
            let mut combos = vec![vec![F::ZERO; g.words]; 4];
            for u in 0..g.words {
                if in_sigma.contains(&u) || owner[u] == usize::MAX {
                    continue;
                }
                let base = if used[owner[u]] { 2 } else { 0 };
                combos[base][u] = random_field(&mut rng);
                combos[base + 1][u] = random_field(&mut rng);
            }
            let k = sg.len();
            let compress_row = |w: &[F]| -> Vec<F> {
                let mut r: Vec<F> = sg.iter().map(|&u| w[u]).collect();
                r.extend(combos.iter().map(|c| dot(w, c)));
                r
            };
            let ech = echelon(phi.par_iter().map(|w| compress_row(w)).collect(), k);
            let rank = ech.pivots.len();
            // Residual of each sampled lane functional modulo the view on sigma.
            let inc = Inc { rows: ech.rows, pivots: ech.pivots };
            let verdicts: Vec<(usize, usize, Vec<u8>)> = sample
                .par_iter()
                .map(|&(level, p)| {
                    let code = s.codes[level];
                    let v: Vec<u8> = (0..code.lanes())
                        .map(|lane| {
                            let w = functional(
                                &Spec::Row { k: level * k1, code, p, lane },
                                &tables,
                                &s.basis,
                                g.words,
                            );
                            let mut r = compress_row(&w);
                            inc.reduce(&mut r);
                            if r[..k].iter().any(|&x| x != F::ZERO) {
                                b'D' // independent of the view already on sigma
                            } else if r[k] != F::ZERO || r[k + 1] != F::ZERO {
                                b'E' // one more coordinate from an unused cluster
                            } else if r[k + 2] == F::ZERO && r[k + 3] == F::ZERO {
                                b'I' // in the span of the view functionals (identity)
                            } else {
                                b'X' // residual lives on used clusters only
                            }
                        })
                        .collect();
                    (level, p, v)
                })
                .collect();
            // Composition of sigma by level-0 lane (word index mod 16).
            let mut by_lane = [[0usize; 2]; 16];
            for &u in &sg {
                by_lane[u % 16][usize::from(u >= g.pads)] += 1;
            }
            println!(
                "      sigma={rule} by level-0 lane (pads+mixed): {}",
                by_lane.iter().map(|c| format!("{}+{}", c[0], c[1])).collect::<Vec<_>>().join(" ")
            );
            let mut summary = [[0usize; 4]; 2];
            let mut bad_rows = Vec::new();
            for (level, p, v) in &verdicts {
                let ok = v.iter().any(|&c| c == b'D' || c == b'E');
                let all_identity = v.iter().all(|&c| c == b'I');
                let slot = if ok { 0 } else if all_identity { 1 } else { 2 };
                summary[*level][slot] += 1;
                summary[*level][3] += v.iter().filter(|&&c| c == b'D' || c == b'E').count();
                if !ok {
                    bad_rows.push((*level, *p, String::from_utf8(v.clone()).unwrap()));
                }
            }
            println!(
                "   sigma={rule}: |sigma|={} (pads {}, mixed {}) rank(view|sigma)={} of {}{} | sampled rows: L0 certified {}/{} (identity {}, stuck {}; lanes independent {}), L1 certified {}/{} (identity {}, stuck {}; lanes independent {}) {:?} | t={:.1}s",
                sg.len(),
                pads_in,
                sg.len() - pads_in,
                rank,
                reference,
                if rank == reference { " FULL (transversal basis of the view; row verdicts are certificates)" } else { " (not full: row verdicts are not certificates)" },
                summary[0][0],
                sample.iter().filter(|x| x.0 == 0).count(),
                summary[0][1],
                summary[0][2],
                summary[0][3],
                summary[1][0],
                sample.iter().filter(|x| x.0 == 1).count(),
                summary[1][1],
                summary[1][2],
                summary[1][3],
                bad_rows.iter().take(8).collect::<Vec<_>>(),
                t0.elapsed().as_secs_f64()
            );
        }
        println!("   t={:.1}s", clock.elapsed().as_secs_f64());
    }
}

// ---------------------------------------------------------------------
// Evaluation submatrices of the novel basis
// ---------------------------------------------------------------------

fn eval_rank(basis: &NovelBasis, log: usize, points: &[usize], idx: &[usize]) -> usize {
    let m: Vec<Vec<F>> = points
        .iter()
        .map(|&p| {
            let w = basis.at(log, F::from_bits(p as u128));
            idx.iter().map(|&j| w[j]).collect()
        })
        .collect();
    small_rank(m)
}

fn distinct(rng: &mut crate::suite::Reader, lo: usize, hi: usize, k: usize) -> Vec<usize> {
    let mut set = BTreeSet::new();
    assert!(hi - lo >= k);
    while set.len() < k {
        set.insert(lo + rand_usize(rng, hi - lo));
    }
    set.into_iter().collect()
}

fn msb(j: usize) -> usize {
    assert!(j > 0);
    j.ilog2() as usize
}

fn eval_matrices(a: &Args) {
    let log = get(a, "log", 11usize); // coefficient indices below 2^log
    let dom = get(a, "dom", 17usize); // points below 2^dom
    let trials = get(a, "trials", 300usize);
    let basis = NovelBasis::new(log);
    let mut rng = crate::suite::masks(&seed_for(get(a, "seed", 1u64), 0, "eval"));
    let n_idx = 1usize << log;
    let n_dom = 1usize << dom;
    println!("eval: coefficient indices < 2^{log}, points F::from_bits(p), p < 2^{dom}, {trials} trials per family");

    // E0: X_j(p) = 0 iff p < 2^msb(j), exhaustively for small ranges.
    let mut bad = 0;
    for p in 0..(1usize << 9.min(dom)) {
        let w = basis.at(log.min(9), F::from_bits(p as u128));
        for (j, &v) in w.iter().enumerate() {
            let zero = j > 0 && p < (1 << msb(j));
            bad += usize::from((v == F::ZERO) != zero);
        }
    }
    println!("E0 vanishing rule X_j(p)=0 <=> p < 2^msb(j): exhaustive p<512, j<512: violations {bad}");
    // E0b: X_j(p) depends on p only through p >> tz(j) (tz = trailing zeros of j).
    let mut bad = 0;
    for _ in 0..trials {
        let j = 1 + rand_usize(&mut rng, n_idx - 1);
        let tz = j.trailing_zeros() as usize;
        let p = rand_usize(&mut rng, n_dom);
        let q = (p >> tz << tz) | rand_usize(&mut rng, 1 << tz);
        bad += usize::from(basis.at(log, F::from_bits(p as u128))[j] != basis.at(log, F::from_bits(q as u128))[j]);
    }
    println!("E0b X_j(p) depends only on p >> tz(j): violations {bad}/{trials}");

    let point_families: Vec<(&str, Box<dyn Fn(&mut crate::suite::Reader, usize) -> Vec<usize>>)> = vec![
        ("random", Box::new(move |r, k| distinct(r, 0, n_dom, k))),
        ("low [0,2k)", Box::new(|r, k| distinct(r, 0, 2 * k, k))),
        ("low [0,k)", Box::new(|_, k| (0..k).collect())),
        ("one coset p>>6 fixed", Box::new(move |r, k| {
            let base = rand_usize(r, n_dom >> 6) << 6;
            distinct(r, 0, 64, k.min(64)).into_iter().map(|x| base + x).collect()
        })),
        ("pairs p, p^1", Box::new(move |r, k| {
            let mut v = BTreeSet::new();
            while v.len() < k {
                let p = rand_usize(r, n_dom) & !1;
                v.insert(p);
                if v.len() < k {
                    v.insert(p | 1);
                }
            }
            v.into_iter().collect()
        })),
    ];

    // E1: prefix [0, n). Prediction: full rank for any distinct points.
    for (name, fam) in &point_families {
        let mut fail = 0;
        for _ in 0..trials {
            let n = 1 + rand_usize(&mut rng, 48);
            let pts = fam(&mut rng, n);
            let idx: Vec<usize> = (0..pts.len()).collect();
            fail += usize::from(eval_rank(&basis, log, &pts, &idx) != pts.len());
        }
        println!("E1 prefix [0,n), n<=48, points {name}: singular {fail}/{trials} (prediction 0)");
    }
    // E2: shifted aligned window k0 + [0, n), k0 a multiple of 2^b >= n.
    // Prediction: rank = #points with p >= 2^msb(k0).
    for (name, fam) in &point_families {
        let (mut mismatch, mut singular) = (0, 0);
        for _ in 0..trials {
            let b = 1 + rand_usize(&mut rng, 5);
            let n = 1 + rand_usize(&mut rng, 1 << b);
            let k0 = (1 + rand_usize(&mut rng, (n_idx >> b) - 1)) << b;
            let pts = fam(&mut rng, n);
            let idx: Vec<usize> = (0..pts.len()).map(|i| k0 + i).collect();
            let predicted = pts.iter().filter(|&&p| p >= 1 << msb(k0)).count();
            let rank = eval_rank(&basis, log, &pts, &idx);
            mismatch += usize::from(rank != predicted);
            singular += usize::from(rank != pts.len());
        }
        println!("E2 shifted window k0+[0,n), points {name}: singular {singular}/{trials}; rank != #{{p >= 2^msb(k0)}}: {mismatch}/{trials} (prediction 0)");
    }
    // E3: stride sets {o + 2^c j : j < n}, o < 2^c.
    // Prediction: rank = min(n, #distinct classes p >> c among points with X_o(p) != 0).
    for (name, fam) in &point_families {
        let (mut mismatch, mut singular) = (0, 0);
        for _ in 0..trials {
            let c = 1 + rand_usize(&mut rng, 4);
            let o = rand_usize(&mut rng, 1 << c);
            let n = 1 + rand_usize(&mut rng, 32.min(n_idx >> c));
            let pts = fam(&mut rng, n);
            let idx: Vec<usize> = (0..pts.len()).map(|j| o + (j << c)).collect();
            let classes: BTreeSet<usize> =
                pts.iter().filter(|&&p| o == 0 || p >= 1 << msb(o)).map(|&p| p >> c).collect();
            let rank = eval_rank(&basis, log, &pts, &idx);
            mismatch += usize::from(rank != classes.len().min(idx.len()));
            singular += usize::from(rank != pts.len());
        }
        println!("E3 stride o+2^c[0,n), points {name}: singular {singular}/{trials}; rank != #classes(p>>c | X_o(p)!=0): {mismatch}/{trials} (prediction 0)");
    }
    // E4: index set = point set (J as integers used as points).
    let mut fail = 0;
    for _ in 0..trials {
        let n = 1 + rand_usize(&mut rng, 40);
        let idx = distinct(&mut rng, 0, n_idx, n);
        fail += usize::from(eval_rank(&basis, log, &idx, &idx) != n);
    }
    println!("E4 points = index set (random J, points p = j for j in J): singular {fail}/{trials}");
    // E5: random index subsets. The zero pattern X_j(p) = 0 for
    // p < 2^msb(j) is a staircase, so its term rank (largest matching of
    // points to indices with a nonzero entry) is computed greedily.
    let term_rank = |pts: &[usize], idx: &[usize]| -> usize {
        let level = |v: usize| if v == 0 { 0 } else { msb(v) + 1 };
        let mut p: Vec<usize> = pts.iter().map(|&v| level(v)).collect();
        let mut j: Vec<usize> = idx.iter().map(|&v| level(v)).collect();
        p.sort_unstable();
        j.sort_unstable();
        // Point of level a may take an index of level <= a.
        let (mut used, mut matched) = (0, 0);
        for a in p {
            if used < j.len() && j[used] <= a {
                used += 1;
                matched += 1;
            }
        }
        matched
    };
    for (name, fam) in &point_families {
        let mut hist = BTreeMap::new();
        let mut beyond = 0;
        for _ in 0..trials {
            let n = 1 + rand_usize(&mut rng, 40);
            let pts = fam(&mut rng, n);
            let idx = distinct(&mut rng, 0, n_idx, pts.len());
            let rank = eval_rank(&basis, log, &pts, &idx);
            *hist.entry(pts.len() - rank).or_insert(0usize) += 1;
            beyond += usize::from(rank != term_rank(&pts, &idx));
        }
        println!("E5 random J (any indices < 2^{log}), points {name}: rank defect -> count {hist:?}; rank != term rank of the zero staircase: {beyond}/{trials}");
    }
    // E5b: random J, random points, but all indices below 2^m and points
    // at or above 2^m (no vanishing entries).
    let mut hist = BTreeMap::new();
    for _ in 0..trials {
        let n = 1 + rand_usize(&mut rng, 40);
        let pts = distinct(&mut rng, n_idx, n_dom, n);
        let idx = distinct(&mut rng, 0, n_idx, n);
        *hist.entry(n - eval_rank(&basis, log, &pts, &idx)).or_insert(0usize) += 1;
    }
    println!("E5b random J, random points p >= 2^{log} (no zero entries): rank defect -> count {hist:?}");
    // E5c: the same with points whose classes p >> c are pairwise distinct
    // for every c < log (i.e. distinct p >> log): removes the stride obstruction.
    let mut hist = BTreeMap::new();
    for _ in 0..trials {
        let n = 1 + rand_usize(&mut rng, 40.min((n_dom >> log) - 1));
        let pts: Vec<usize> = distinct(&mut rng, 1, n_dom >> log, n)
            .into_iter()
            .map(|h| (h << log) | rand_usize(&mut rng, n_idx))
            .collect();
        let idx = distinct(&mut rng, 0, n_idx, n);
        *hist.entry(n - eval_rank(&basis, log, &pts, &idx)).or_insert(0usize) += 1;
    }
    println!("E5c random J, points with pairwise distinct p >> {log}: rank defect -> count {hist:?}");
    // E6: exhaustive small case: all index sets J of size 2 and 3 below 16,
    // all point sets below 32: when is the matrix singular?
    let small = NovelBasis::new(4);
    let rows: Vec<Vec<F>> = (0..32).map(|p| small.at(4, F::from_bits(p as u128))).collect();
    let (mut total, mut singular, mut explained, mut predicted) = (0usize, 0usize, 0usize, 0usize);
    for j1 in 0..16usize {
        for j2 in j1 + 1..16 {
            for p1 in 0..32usize {
                for p2 in p1 + 1..32 {
                    total += 1;
                    let det = rows[p1][j1] * rows[p2][j2] + rows[p1][j2] * rows[p2][j1];
                    {
                        let is_singular = det == F::ZERO;
                        singular += usize::from(is_singular);
                        // Explanations: a zero row/column pattern (low
                        // points), or proportional rows because both
                        // indices have tz >= c and p1 >> c == p2 >> c.
                        let c = (j1 | j2).trailing_zeros().min(8) as usize;
                        let zero = |p: usize, j: usize| j > 0 && p < (1 << msb(j));
                        let low = (zero(p1, j1) && zero(p1, j2))
                            || (zero(p2, j1) && zero(p2, j2))
                            || (zero(p1, j2) && zero(p2, j2))
                            || (zero(p1, j1) && zero(p2, j1));
                        let common = j1 & j2;
                        // X_j = X_common * X_(j - common): rows proportional
                        // if the reduced indices see the same class.
                        let (r1, r2) = (j1 ^ common, j2 ^ common);
                        let cc = if r1 | r2 == 0 { 0 } else { (r1 | r2).trailing_zeros() as usize };
                        let same_class = p1 >> cc == p2 >> cc || p1 >> c == p2 >> c;
                        predicted += usize::from(low || same_class);
                        explained += usize::from(is_singular && (low || same_class));
                    }
                }
            }
        }
    }
    println!("E6 exhaustive 2x2 (indices < 16, points < 32): {singular} singular of {total}; rule (a zero line, or equal classes p>>c with c = tz of the indices after removing common bits) predicts {predicted}; singular and predicted {explained}");
    // E8: the fold of a level-0 row p reads the level-1 message with
    // weights X_(8k+l)(p) = X_(8k)(p) X_l(p); a level-1 row p1 reads it with
    // X_k(p1). For which classes p1 = p >> 3 is X_(8k)(p) = X_k(p1) for all k?
    let mut equal_classes = Vec::new();
    for p1 in 0..64usize {
        let a = basis.at(9, F::from_bits((p1 << 3) as u128));
        let b = basis.at(6, F::from_bits(p1 as u128));
        if (0..64).all(|k| a[8 * k] == b[k]) {
            equal_classes.push(p1);
        }
    }
    println!("E8 classes p1 < 64 with X_(8k)(8 p1) = X_k(p1) for all k < 64: {equal_classes:?} (S_(3+i)(8 p1) = S_i(p1) only there)");
    // E9: J = [0,16) + [20,32) (a level-1 lane below block 32), 28 of the
    // 32 points below 32. Prediction: singular iff a point of [4,16) is missing.
    let (mut sing, mut wrong) = (0, 0);
    for _ in 0..trials {
        let pts = distinct(&mut rng, 0, 32, 28);
        let idx: Vec<usize> = (0..16).chain(20..32).collect();
        let singular = eval_rank(&basis, 8.min(log), &pts, &idx) != 28;
        let predicted = (4..16).any(|p| !pts.contains(&p));
        sing += usize::from(singular);
        wrong += usize::from(singular != predicted);
    }
    println!("E9 J = [0,16) + [20,32), 28 random points below 32: singular {sing}/{trials}; differs from the rule 'singular iff some point of [4,16) is missing': {wrong}/{trials}");
    // E7: index sets that occur in the layout: a prefix of pad blocks plus
    // a window of occupied blocks, [0,16) + [20, 20+n).
    for (name, fam) in &point_families {
        let mut hist = BTreeMap::new();
        for _ in 0..trials {
            let n = 1 + rand_usize(&mut rng, 13);
            let pts = fam(&mut rng, 16 + n);
            let idx: Vec<usize> = (0..16).chain(20..20 + n).collect();
            *hist.entry(pts.len().min(idx.len()) - eval_rank(&basis, log.min(8), &pts, &idx[..pts.len().min(idx.len())])).or_insert(0usize) += 1;
        }
        println!("E7 J = [0,16) + [20,20+n) (pad blocks plus occupied blocks, level-1 lane), points {name}: rank defect -> count {hist:?}");
    }
}

// ---------------------------------------------------------------------
// Exhaustive search for cheap class-S events on low level-1 rows
// ---------------------------------------------------------------------

/// For an unopened level-1 row x < R and a set O of opened level-1 rows
/// below R, a level-0 opened row p gives one relation on the 8 lanes of x
/// (through its fold) iff its block-coefficient vector v(p) = (X_(8k)(p))_k
/// lies in span(u(O), u(x)) but not in span(u(O)), u(p1) = (X_k(p1))_k.
/// Seven such positions plus the final-message relation determine row x.
/// Enumerates all (x, O) with |O| <= max_o and counts the useful positions.
fn s_family(a: &Args) {
    let r_log = get(a, "rlog", 5usize);
    let r = 1usize << r_log;
    let max_o = get(a, "maxo", 3usize);
    let basis = NovelBasis::new(r_log + 3);
    let u: Vec<Vec<F>> = (0..r).map(|p1| basis.at(r_log, F::from_bits(p1 as u128))).collect();
    let v: Vec<Vec<F>> = (0..8 * r)
        .map(|p| {
            let w = basis.at(r_log + 3, F::from_bits(p as u128));
            (0..r).map(|k| w[8 * k]).collect()
        })
        .collect();
    let (n0, q0, n1, q1) = (131072f64, 37usize, 65536f64, 28f64);
    // log2 P[at least 7 of n fixed positions among q0 distinct of n0] (leading term).
    let log_p7 = |n: usize| -> f64 {
        let mut l = 0.0;
        for i in 0..7 {
            l += (((n - i) * (q0 - i)) as f64 / ((i + 1) as f64 * (n0 - i as f64))).log2();
        }
        l
    };
    println!("s-family: level-1 rows below {r}, level-0 positions below {}, opened sets of size <= {max_o}", 8 * r);
    let mut found: Vec<(f64, usize, Vec<usize>, usize, Vec<usize>)> = Vec::new();
    let mut subsets: Vec<Vec<usize>> = vec![vec![]];
    for size in 1..=max_o {
        let prev: Vec<Vec<usize>> = subsets.iter().filter(|o| o.len() == size - 1).cloned().collect();
        for o in prev {
            for next in o.last().map_or(0, |l| l + 1)..r {
                let mut n = o.clone();
                n.push(next);
                subsets.push(n);
            }
        }
    }
    let results: Vec<(f64, usize, Vec<usize>, usize, Vec<usize>)> = subsets
        .par_iter()
        .flat_map_iter(|o| {
            let mut base = Inc::default();
            for &p1 in o {
                assert!(base.add(u[p1].clone()));
            }
            let mut out = Vec::new();
            for x in 0..r {
                if o.contains(&x) {
                    continue;
                }
                let mut ux = u[x].clone();
                let Some(px) = base.reduce(&mut ux) else { continue };
                let mut useful = Vec::new();
                for (p, vp) in v.iter().enumerate() {
                    let mut t = vp.clone();
                    if base.reduce(&mut t).is_none() {
                        continue; // already known from the opened rows: an identity
                    }
                    // Is t a multiple of ux?
                    let c = t[px] * ux[px].inverse();
                    if c != F::ZERO && t.iter().zip(&ux).all(|(&a, &b)| a == c * b) {
                        useful.push(p);
                    }
                }
                if useful.len() >= 7 {
                    let lp = o.len() as f64 * (q1 / n1).log2() + log_p7(useful.len());
                    out.push((lp, x, o.clone(), useful.len(), useful));
                }
            }
            out
        })
        .collect();
    found.extend(results);
    found.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let total: f64 = found.iter().map(|f| 2f64.powf(f.0)).sum();
    println!("events found: {}; sum of their probabilities (union bound) = 2^{:.2}", found.len(), total.log2());
    for (lp, x, o, n, useful) in found.iter().take(get(a, "show", 40usize)) {
        println!(
            "   log2 P = {lp:.2}: unopened level-1 row {x}, opened level-1 rows {o:?}, {n} useful level-0 positions [{}] (any 7 of them)",
            compress(useful)
        );
    }
}
