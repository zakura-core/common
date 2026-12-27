//! Second-round rank experiment (child module of `experiment.rs`, hence of
//! the verbatim copy of `pcs::beep`). Selected with a `mode=` argument.
//!
//! Differences from the first round:
//!  * the matrix `V G` is assembled row by row from explicit functionals
//!    (transposed path); every functional is checked against the value in
//!    the real proof, and the kernel samples are checked against the first
//!    round's independent column path (`disclose`);
//!  * forward elimination only, kernel by back substitution;
//!  * four data directions, so a partial clear-view leak is measured and
//!    the view-computable / BAD test survives it;
//!  * `mode=scan`: many transcripts, one summary line per tree;
//!  * `mode=control`: artificial mixers with a provable class-B row;
//!  * `q=zero`: packed weights zero (a certificate valid for every q);
//!  * `mode=pairs`: sampled pair ranks, in-tree and cross-tree;
//!  * `mode=mixerstats`: pads with a single user per lane residue;
//!  * per-sibling-node classification of the Merkle multiproof.
//!
//! See README.md, section "Round 2".

use super::*;
use std::collections::HashSet;

#[path = "experiment3.rs"]
mod v3;

#[path = "experiment4.rs"]
mod v4;

type Mixer = Vec<(usize, usize, F)>;

struct Geo {
    words: usize,
    pads: usize,
    start: usize,
    first_block: usize,
    final_lanes: usize,
}

/// The message `G r + iota(d)` for the given mixer.
fn build(g: &Geo, mixer: &Mixer, r: &[F], d: Option<&[F]>) -> Vec<F> {
    let mut m = r.to_vec();
    m.resize(g.words, F::ZERO);
    for &(pos, pad, scale) in mixer {
        let word = match (pos.checked_sub(g.start), d) {
            (Some(i), Some(d)) => d[i],
            _ => F::ZERO,
        };
        m[pos] = word + scale * m[pad];
    }
    m
}

/// `E_k[t]`: coefficient of `m[i * 2^k + t]` in word `i` after `k` folds.
fn fold_tables(plan: &Plan) -> Vec<Vec<F>> {
    let mut tables = vec![vec![F::ONE]];
    for stage in plan.levels.iter().flat_map(|l| &l.stages) {
        // Read the two pair coefficients off the crate's own `bind_low`.
        let mut a = vec![F::ONE, F::ZERO];
        let mut b = vec![F::ZERO, F::ONE];
        bind_low(&mut a, stage.x);
        bind_low(&mut b, stage.x);
        let last = tables.last().unwrap();
        let mut next: Vec<F> = last.iter().map(|&e| e * a[0]).collect();
        next.extend(last.iter().map(|&e| e * b[0]));
        tables.push(next);
    }
    tables
}

enum Spec<'a> {
    Dense(&'a [F]),
    Deep { k: usize, row: &'a [F], half: usize },
    Coef { k: usize, weights: &'a [F], which: usize },
    Final { k: usize, word: usize },
    Pin { k: usize, row: &'a [F] },
    Row { k: usize, code: Code, p: usize, lane: usize },
}

/// The disclosed elements in the order of `trace` / `disclose`.
fn specs(plan: &Plan, words: usize) -> Vec<Spec<'_>> {
    let mut out: Vec<Spec> = plan.binding.iter().map(|r| Spec::Dense(r)).collect();
    let mut k = 0;
    for lp in &plan.levels {
        let k_start = k;
        for stage in &lp.stages {
            for row in &stage.deep {
                out.push(Spec::Deep { k, row, half: 0 });
                out.push(Spec::Deep { k, row, half: 1 });
            }
            out.push(Spec::Coef { k, weights: &stage.weights, which: 0 });
            out.push(Spec::Coef { k, weights: &stage.weights, which: 1 });
            k += 1;
        }
        if lp.is_final {
            out.extend((0..words >> k).map(|word| Spec::Final { k, word }));
        } else {
            out.extend(lp.pins.iter().map(|row| Spec::Pin { k, row }));
        }
        for &p in &lp.indices {
            out.extend((0..lp.code.lanes()).map(|lane| Spec::Row { k: k_start, code: lp.code, p, lane }));
        }
    }
    out
}

/// The functional as an explicit vector over the level-0 message words.
fn functional(spec: &Spec<'_>, tables: &[Vec<F>], basis: &NovelBasis, words: usize) -> Vec<F> {
    let (k, u): (usize, Vec<F>) = match *spec {
        Spec::Dense(row) => return row.to_vec(),
        Spec::Deep { k, row, half } => {
            let mut u = vec![F::ZERO; words >> k];
            assert_eq!(row.len() * 2, u.len());
            for (i, &b) in row.iter().enumerate() {
                u[2 * i + half] = b;
            }
            (k, u)
        }
        Spec::Coef { k, weights, which } => {
            let mut u = vec![F::ZERO; words >> k];
            assert_eq!(weights.len(), u.len());
            for (i, w) in weights.as_chunks::<2>().0.iter().enumerate() {
                if which == 0 {
                    u[2 * i] = w[0];
                } else {
                    u[2 * i] = w[0] + w[1];
                    u[2 * i + 1] = w[0] + w[1];
                }
            }
            (k, u)
        }
        Spec::Final { k, word } => {
            let mut u = vec![F::ZERO; words >> k];
            u[word] = F::ONE;
            (k, u)
        }
        Spec::Pin { k, row } => {
            assert_eq!(row.len(), words >> k);
            (k, row.to_vec())
        }
        Spec::Row { k, code, p, lane } => {
            let lanes = code.lanes();
            let log = code.message_log - code.lanes_log;
            assert_eq!(1usize << code.message_log, words >> k);
            let w = basis.at(log, F::from_bits(p as u128));
            let mut u = vec![F::ZERO; words >> k];
            for (i, &v) in w.iter().enumerate() {
                u[i * lanes + lane] = v;
            }
            (k, u)
        }
    };
    let table = &tables[k];
    let mut w = vec![F::ZERO; words];
    for (chunk, &v) in w.chunks_exact_mut(1 << k).zip(&u) {
        if v != F::ZERO {
            for (o, &e) in chunk.iter_mut().zip(table) {
                *o = v * e;
            }
        }
    }
    w
}

/// Number of data directions carried as extra columns.
const DIRECTIONS: usize = 4;

/// Restriction of a functional to (pads, data directions).
fn restrict(w: &[F], g: &Geo, mixer: &Mixer, dprime: &[Vec<F>]) -> Vec<F> {
    let mut out = w[..g.pads].to_vec();
    for &(pos, pad, scale) in mixer {
        if w[pos] != F::ZERO {
            out[pad] += scale * w[pos];
        }
    }
    for d in dprime {
        let mut sum = ProductSum::default();
        for (&a, &b) in w[g.start..].iter().zip(d) {
            sum.add(a, b);
        }
        out.push(sum.sum());
    }
    out
}

struct Echelon {
    rows: Vec<Vec<F>>,
    pivots: Vec<usize>,
    cols: usize,
}

/// Row echelon form (pivots normalised to one, nothing cleared above).
fn echelon(mut m: Vec<Vec<F>>, cols: usize) -> Echelon {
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
        let (head, tail) = m.split_at_mut(r + 1);
        let pivot = &head[r];
        tail.par_iter_mut().for_each(|row| {
            let f = row[c];
            if f != F::ZERO {
                for (v, &p) in row[c..].iter_mut().zip(&pivot[c..]) {
                    *v += f * p;
                }
            }
        });
        pivots.push(c);
        r += 1;
    }
    m.truncate(r);
    Echelon { rows: m, pivots, cols }
}

impl Echelon {
    fn kernel(&self, mut free: impl FnMut(usize) -> F) -> Vec<F> {
        let mut is_pivot = vec![false; self.cols];
        for &c in &self.pivots {
            is_pivot[c] = true;
        }
        let mut x = vec![F::ZERO; self.cols];
        for c in 0..self.cols {
            if !is_pivot[c] {
                x[c] = free(c);
            }
        }
        for (row, &p) in self.rows.iter().zip(&self.pivots).rev() {
            let mut sum = ProductSum::default();
            for c in p + 1..self.cols {
                sum.add(row[c], x[c]);
            }
            x[p] = sum.sum();
        }
        x
    }
}

fn rand_usize(rng: &mut crate::suite::Reader, n: usize) -> usize {
    let mut bytes = [0; 8];
    rng.fill(&mut bytes);
    (u64::from_le_bytes(bytes) % n as u64) as usize
}

const OPENED: u8 = 0;
const HIDDEN: u8 = 1;
const VIEWC: u8 = 2;
const BAD: u8 = 3;
const UNDET: u8 = 4;

struct Analysis {
    n: usize,
    pad_rank: usize,
    /// Number of data-direction columns that are pivots: the dimension of
    /// the clear-view leak seen on the sampled directions (at most 4).
    leak: usize,
    /// Rank of each row over the kernel samples: a certified lower bound on d.
    ranks: [Vec<u8>; 2],
    class: [Vec<u8>; 2],
    /// Kernel-sample codewords per level (kept for the pair statistics).
    cw: [Vec<Vec<F>>; 2],
    /// Rank of the level-1 messages of the kernel samples (a lower bound on
    /// the dimension in which the level-1 message moves given view and data).
    m1_rank: usize,
    /// The (pads, data) pair difference with the same view, both levels.
    public: Option<[Vec<F>; 2]>,
}

struct Env<'a> {
    geo: &'a Geo,
    plan: &'a Plan,
    basis: &'a NovelBasis,
    codes: [Code; 2],
    dprime: &'a [Vec<F>],
}

/// `sum_i x_i d_i` for the data coordinates of a kernel vector.
fn combine(dprime: &[Vec<F>], x: &[F]) -> Vec<F> {
    let mut d = vec![F::ZERO; dprime[0].len()];
    for (dir, &c) in dprime.iter().zip(x) {
        for (a, &b) in d.iter_mut().zip(dir) {
            *a += c * b;
        }
    }
    d
}

impl Env<'_> {
    fn fold0(&self, m: &[F]) -> Vec<F> {
        let mut m = m.to_vec();
        for stage in &self.plan.levels[0].stages {
            bind_low(&mut m, stage.x);
        }
        m
    }
}

/// Assemble `[V G | V iota(d')]`, eliminate, sample the kernel, classify
/// every leaf of both trees. `check` receives each functional vector so the
/// caller can compare it with the real proof.
fn analyze(
    env: &Env<'_>,
    mixer: &Mixer,
    samples: usize,
    rng: &mut crate::suite::Reader,
    check: Option<(&[F], &[F])>,
) -> Analysis {
    let g = env.geo;
    let tables = fold_tables(env.plan);
    let list = specs(env.plan, g.words);
    let n = list.len();
    let matrix: Vec<Vec<F>> = list
        .par_iter()
        .enumerate()
        .map(|(i, spec)| {
            let w = functional(spec, &tables, env.basis, g.words);
            if let Some((message, values)) = check {
                assert!(dot(&w, message) == values[i], "functional {i} does not reproduce the proof");
            }
            restrict(&w, g, mixer, env.dprime)
        })
        .collect();
    let ech = echelon(matrix, g.pads + DIRECTIONS);
    let pad_rank = ech.pivots.iter().filter(|&&c| c < g.pads).count();
    let leak = ech.pivots.iter().filter(|&&c| c >= g.pads).count();
    let none: [Vec<usize>; 2] = Default::default();
    let mut cw: [Vec<Vec<F>>; 2] = Default::default();
    let mut m1 = Vec::new();
    for s in 0..samples {
        let x = ech.kernel(|c| if c < g.pads { random_field(rng) } else { F::ZERO });
        let delta = build(g, mixer, &x[..g.pads], None);
        // Independent check with the first round's column path: every
        // kernel sample leaves all disclosed elements unchanged.
        let (a, _) = disclose(env.plan, env.basis, &delta, &none);
        assert!(a.iter().all(|&v| v == F::ZERO), "kernel sample changes the view");
        cw[0].push(code_access::encode(env.codes[0], &delta));
        let folded = env.fold0(&delta);
        cw[1].push(code_access::encode(env.codes[1], &folded));
        m1.push(folded);
    }
    let m1_rank = small_rank(m1);
    // A difference of two (pads, data) pairs with the same view whose data
    // part is nonzero. It exists on the sampled directions unless all of
    // them are pivots.
    let public = (leak < DIRECTIONS).then(|| {
        let x = ech.kernel(|_| random_field(rng));
        assert!(x[g.pads..].iter().any(|&v| v != F::ZERO));
        let delta = build(g, mixer, &x[..g.pads], Some(&combine(env.dprime, &x[g.pads..])));
        let (a, _) = disclose(env.plan, env.basis, &delta, &none);
        assert!(a.iter().all(|&v| v == F::ZERO), "data sample changes the view");
        [
            code_access::encode(env.codes[0], &delta),
            code_access::encode(env.codes[1], &env.fold0(&delta)),
        ]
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
    Analysis { n, pad_rank, leak, ranks, class, cw, m1_rank, public }
}

#[derive(Default, Clone, Copy)]
struct NodeStats {
    nodes: usize,
    leaf_nodes: usize,
    hid: usize,
    public: usize,
    bad: usize,
    /// Nodes with a hidden leaf that also contain a BAD leaf.
    tolerated: usize,
}

fn node_stats(indices: &[usize], class: &[u8]) -> NodeStats {
    let mut prefix = vec![[0u32; 5]; class.len() + 1];
    for (i, &c) in class.iter().enumerate() {
        prefix[i + 1] = prefix[i];
        prefix[i + 1][c as usize] += 1;
    }
    let mut s = NodeStats::default();
    for (height, index) in code_access::sibling_nodes(indices, class.len()) {
        let (lo, hi) = (index << height, (index + 1) << height);
        let count = |c: u8| prefix[hi][c as usize] - prefix[lo][c as usize];
        assert_eq!(count(OPENED), 0, "a sibling node covers an opened leaf");
        s.nodes += 1;
        s.leaf_nodes += usize::from(height == 0);
        if count(HIDDEN) > 0 {
            s.hid += 1;
            s.tolerated += usize::from(count(BAD) + count(UNDET) > 0);
        } else if count(VIEWC) as usize == hi - lo {
            s.public += 1;
        } else {
            s.bad += 1;
        }
    }
    s
}

fn hist(values: impl Iterator<Item = u8>) -> Vec<(usize, usize)> {
    let mut h = vec![0usize; 256];
    for v in values {
        h[v as usize] += 1;
    }
    h.into_iter().enumerate().filter(|(_, c)| *c > 0).collect()
}

/// Rank over the kernel samples of the difference of two rows (possibly of
/// different trees with the same lane count).
fn pair_rank(a: &Analysis, lanes: usize, x: (usize, usize), y: (usize, usize)) -> u8 {
    let m: Vec<Vec<F>> = (0..lanes)
        .map(|l| {
            a.cw[x.0]
                .iter()
                .zip(&a.cw[y.0])
                .map(|(s, t)| s[x.1 * lanes + l] + t[y.1 * lanes + l])
                .collect()
        })
        .collect();
    small_rank(m) as u8
}

struct Config2 {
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
    pairs: usize,
    verbose: bool,
}

fn parse2() -> Config2 {
    let mut c = Config2 {
        mode: "scan".into(),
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
        pairs: 20_000,
        verbose: false,
    };
    let pair = |v: &str| -> [usize; 2] {
        let mut it = v.split(',').map(|x| x.parse::<usize>().expect("number"));
        [it.next().unwrap(), it.next().unwrap()]
    };
    for arg in std::env::args().skip(1) {
        let (k, v) = arg.split_once('=').expect("arguments are key=value");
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
            "pairs" => c.pairs = v.parse().unwrap(),
            "verbose" => c.verbose = v == "1",
            _ => panic!("unknown argument {k}"),
        }
    }
    c
}

struct Proved {
    plan: Plan,
    message: Vec<F>,
    values: Vec<F>,
    dprime: Vec<Vec<F>>,
    proof_len: usize,
}

/// Real prover, real verifier, verifier replay, and the first round's
/// element-by-element check of the linear functionals.
fn prove_once(
    policy: &Policy,
    basis: &NovelBasis,
    g: &Geo,
    mixer: &Mixer,
    real_mixer: bool,
    q_shape: &str,
    data_words: usize,
    seed: u64,
    trial: u64,
    rng: &mut crate::suite::Reader,
) -> Proved {
    let mixer_seed = seed_for(seed, trial, "mixer");
    let data: Vec<F> = (0..data_words).map(|_| random_field(rng)).collect();
    let r0: Vec<F> = (0..g.pads).map(|_| random_field(rng)).collect();
    let q: Vec<F> = match q_shape {
        "random" => (0..data_words).map(|_| random_field(rng)).collect(),
        "zero" => vec![F::ZERO; data_words],
        "eq" => {
            let point: Vec<F> = (0..policy.packed_log).map(|_| random_field(rng)).collect();
            let mut table = equality_table(&point);
            table.truncate(data_words);
            table
        }
        other => panic!("unknown q shape {other}"),
    };
    let message = build(g, mixer, &r0, Some(&data));
    // The verifier extends q with the crate's mixer. With an artificial
    // mixer the proved statement is <extend(q), message> = target.
    let extended = policy.mask_layout().extend_weights(&q, &mixer_seed).expect("extend");
    let target = dot(&extended, &message);
    if real_mixer {
        assert!(target == dot(&q, &data), "the claim is not <q, data>");
    }
    let code0 = policy.initial_params();
    let oracle = code0.commit_salted(&message, seed_for(seed, trial, "salt0"));
    let root = oracle.root();
    let binding = policy.bind(root, &message, mixer_seed);
    let context = seed_for(seed, trial, "context");
    let claim = || PackedClaim { root, binding: &binding, context, weights: q.clone(), target };
    let proof = prove(policy, claim(), &message, &oracle).expect("prove");
    assert!(verify(policy, claim(), &proof), "the real verifier rejects");
    let (plan, values) = trace(policy, claim(), &proof).expect("trace");
    let none: [Vec<usize>; 2] = Default::default();
    let (recomputed, _) = disclose(&plan, basis, &message, &none);
    assert!(recomputed == values, "linear functionals do not reproduce the proof");
    // Data directions with <q, d'> = 0 (any directions when q = 0).
    let dprime: Vec<Vec<F>> = (0..DIRECTIONS)
        .map(|_| {
            let mut d: Vec<F> = (0..data_words).map(|_| random_field(rng)).collect();
            if let Some(pivot) = q.iter().position(|&w| w != F::ZERO) {
                d[pivot] = F::ZERO;
                d[pivot] = dot(&q, &d) * q[pivot].inverse();
            }
            assert!(dot(&q, &d) == F::ZERO);
            d
        })
        .collect();
    Proved { plan, message, values, dprime, proof_len: proof.len() }
}

/// An artificial mixer under which every lane functional of one row (given
/// by its coefficient vector `c` over the message words) vanishes on the
/// pad image, or, with `c = c_x + c_y`, two rows agree on the pad image.
/// Each occupied word takes a pad of its own lane class, and the last word
/// with a nonzero coefficient on each pad gets the scale that cancels the
/// pad's coefficient.
fn control_mixer(
    g: &Geo,
    c: &[F],
    class: impl Fn(usize) -> usize,
    rng: &mut crate::suite::Reader,
) -> Mixer {
    'retry: loop {
        let mut by_class: Vec<Vec<usize>> = Vec::new();
        for j in 0..g.pads {
            let k = class(j);
            if by_class.len() <= k {
                by_class.resize(k + 1, Vec::new());
            }
            by_class[k].push(j);
        }
        let mut groups: Vec<Vec<(usize, F)>> = vec![Vec::new(); g.pads];
        for pos in g.first_block..g.words {
            let candidates = &by_class[class(pos)];
            let pad = loop {
                let j = candidates[rand_usize(rng, candidates.len())];
                // A word that carries a coefficient goes to a pad that
                // carries one (c vanishes on half the words in control B).
                if j % g.final_lanes != pos % g.final_lanes && (c[pos] == F::ZERO || c[j] != F::ZERO) {
                    break j;
                }
            };
            let scale = loop {
                let s = random_field(rng);
                if s != F::ZERO {
                    break s;
                }
            };
            groups[pad].push((pos, scale));
        }
        let mut mixer = Vec::new();
        for (pad, group) in groups.iter_mut().enumerate() {
            // Solve the scale of the last word with a nonzero coefficient.
            if let Some(solve) = group.iter().rposition(|&(pos, _)| c[pos] != F::ZERO) {
                let mut sum = c[pad];
                for (i, &(pos, scale)) in group.iter().enumerate() {
                    if i != solve {
                        sum += scale * c[pos];
                    }
                }
                if sum == F::ZERO {
                    continue 'retry;
                }
                group[solve].1 = sum * c[group[solve].0].inverse();
            } else if c[pad] != F::ZERO {
                continue 'retry;
            }
            mixer.extend(group.iter().map(|&(pos, scale)| (pos, pad, scale)));
        }
        return mixer;
    }
}

fn row_coefficients(k: usize, code: Code, p: usize, tables: &[Vec<F>], basis: &NovelBasis, words: usize) -> Vec<F> {
    let mut c = vec![F::ZERO; words];
    for lane in 0..code.lanes() {
        let w = functional(&Spec::Row { k, code, p, lane }, tables, basis, words);
        for (a, b) in c.iter_mut().zip(w) {
            *a += b;
        }
    }
    c
}

fn describe(level: usize, a: &Analysis, indices: &[usize]) -> String {
    let class = &a.class[level];
    let count = |c: u8| class.iter().filter(|&&x| x == c).count();
    let ns = node_stats(indices, class);
    format!(
        "L{level}: unopened={} rank-hist={:?} S={} B={} undet={} | nodes={} (leaf-level {}) hid={} pub={} bad={} hid-with-B={}",
        class.len() - count(OPENED),
        hist(class.iter().zip(&a.ranks[level]).filter(|(c, _)| **c != OPENED).map(|(_, r)| *r)),
        count(VIEWC),
        count(BAD),
        count(UNDET),
        ns.nodes,
        ns.leaf_nodes,
        ns.hid,
        ns.public,
        ns.bad,
        ns.tolerated
    )
}

/// Row duplicates on kernel sample 0 among unopened rows (optionally over
/// the union of both trees), and per-lane duplicates.
fn duplicate_report(a: &Analysis, lanes: [usize; 2]) -> String {
    let mut out = String::new();
    let mut union: HashSet<Vec<u128>> = HashSet::new();
    let mut union_dups = 0usize;
    for level in 0..2 {
        let l = lanes[level];
        let cw = &a.cw[level][0];
        let mut seen: HashSet<Vec<u128>> = HashSet::new();
        let mut dups = 0usize;
        let mut lane_sets: Vec<HashSet<u128>> = vec![HashSet::new(); l];
        let mut lane_dups = vec![0usize; l];
        for (p, row) in cw.chunks_exact(l).enumerate() {
            if a.class[level][p] != HIDDEN {
                continue;
            }
            let key: Vec<u128> = row.iter().map(|f| f.bits()).collect();
            for (i, &v) in key.iter().enumerate() {
                lane_dups[i] += usize::from(!lane_sets[i].insert(v));
            }
            if lanes[0] == lanes[1] {
                union_dups += usize::from(!union.insert(key.clone()));
            }
            dups += usize::from(!seen.insert(key));
        }
        out += &format!(
            "   L{level}: hidden rows equal to an earlier hidden row on kernel sample 0: {dups}; per-lane repeated values {:?}\n",
            lane_dups
        );
    }
    if lanes[0] == lanes[1] {
        out += &format!("   cross-tree (equal lanes): hidden rows repeated in the union of both trees on kernel sample 0: {union_dups}\n");
    }
    out
}

pub(crate) fn main() {
    // Third-round modes (see experiment3.rs) are selected with `mode=r3-*`.
    if std::env::args().any(|a| a.starts_with("mode=r3")) {
        return v3::main();
    }
    // Fourth-round modes (see experiment4.rs) are selected with `mode=x4-*`.
    if std::env::args().any(|a| a.starts_with("mode=x4")) {
        return v4::main();
    }
    let cfg = parse2();
    let pads = compact_mask::PAD_WORDS;
    let mut total = Totals::default();
    for &data_words in &cfg.data_words {
        let policy = Policy::new(
            cfg.packed_log,
            cfg.rates,
            cfg.query_work,
            cfg.second_fold_log,
            data_words,
            cfg.slacks,
        )
        .expect("policy rejected by Policy::new");
        let layout = policy.mask_layout();
        let words = layout.words;
        let start = words - data_words;
        let geo = Geo {
            words,
            pads,
            start,
            first_block: start - start % layout.final_lanes,
            final_lanes: layout.final_lanes,
        };
        let code0 = policy.initial_params();
        let sec0 = policy.security(&code0, 0);
        let code1 = policy.params(1, policy.packed_log - policy.levels[0].lanes_log);
        let sec1 = policy.security(&code1, 1);
        let lanes = [code0.lanes(), code1.lanes()];
        let samples = if cfg.samples > 0 { cfg.samples } else { lanes[0].max(lanes[1]) + 1 };
        println!(
            "policy: mode={} packed_log={} words={} data_words={} pads={} final_lanes={} final_words={} zero_words={} occupied_blocks={} q={} samples={}",
            cfg.mode,
            policy.packed_log,
            words,
            data_words,
            pads,
            geo.final_lanes,
            1usize << policy.final_log(),
            geo.first_block - pads,
            (words - geo.first_block) / geo.final_lanes,
            cfg.q,
            samples
        );
        println!(
            "level0: lanes={} rows={} queries={} | level1: lanes={} rows={} queries={} | view_count={}",
            lanes[0],
            code0.positions(),
            sec0.queries,
            lanes[1],
            code1.positions(),
            sec1.queries,
            policy.view_count()
        );
        let basis = NovelBasis::new(policy.packed_log);
        for trial in cfg.first..cfg.first + cfg.trials {
            let clock = Instant::now();
            let mut rng = crate::suite::masks(&seed_for(cfg.seed, trial, "values2"));
            let real = compact_mask::exp_access::mixer(&layout, &seed_for(cfg.seed, trial, "mixer")).expect("mixer");
            if cfg.mode == "mixerstats" {
                mixer_stats(&geo, &real, [code0, code1], policy.levels[0].lanes_log, &basis, trial, &mut rng);
                continue;
            }
            if cfg.mode == "control" {
                control(&cfg, &policy, &basis, &geo, [code0, code1], samples, trial, &mut rng);
                continue;
            }
            let pr = prove_once(&policy, &basis, &geo, &real, true, &cfg.q, data_words, cfg.seed, trial, &mut rng);
            let env = Env { geo: &geo, plan: &pr.plan, basis: &basis, codes: [code0, code1], dprime: &pr.dprime };
            let a = analyze(&env, &real, samples, &mut rng, Some((&pr.message, &pr.values)));
            let idx = [&pr.plan.levels[0].indices, &pr.plan.levels[1].indices];
            let structural = policy.view_count() + sec1.queries - a.n;
            assert_eq!(structural, 0);
            println!(
                "trial {trial} seed {}: proof={}B siblings={:?} functionals={} pad-rank={} kernel-dim={} leak-dim={} | min-pos L0={} L1={} | L0<16:{} | t={:.1}s",
                cfg.seed,
                pr.proof_len,
                pr.plan.sibling_hashes,
                a.n,
                a.pad_rank,
                pads - a.pad_rank,
                a.leak,
                idx[0][0],
                idx[1][0],
                idx[0].iter().filter(|&&p| p < 16).count(),
                clock.elapsed().as_secs_f64()
            );
            if cfg.verbose {
                println!(
                    "   rank of the level-1 message over the {samples} kernel samples: {} (= min(samples, dimension in which the level-1 message is free given view and data))",
                    a.m1_rank
                );
            }
            for level in 0..2 {
                println!("   {}", describe(level, &a, idx[level]));
                let class = &a.class[level];
                let ns = node_stats(idx[level], class);
                let t = &mut total.level[level];
                t.unopened += class.iter().filter(|&&c| c != OPENED).count();
                t.s += class.iter().filter(|&&c| c == VIEWC).count();
                t.b += class.iter().filter(|&&c| c == BAD).count();
                t.undet += class.iter().filter(|&&c| c == UNDET).count();
                t.nodes += ns.nodes;
                t.node_pub += ns.public;
                t.node_bad += ns.bad;
                for (c, r) in class.iter().zip(&a.ranks[level]) {
                    if *c != OPENED {
                        t.rank_hist[*r as usize] += 1;
                    }
                }
                if cfg.verbose {
                    let low: Vec<_> = (0..class.len())
                        .filter(|&p| class[p] != OPENED && (a.ranks[level][p] as usize) < samples.min(lanes[level] - level))
                        .take(48)
                        .map(|p| (p, a.ranks[level][p], class[p]))
                        .collect();
                    println!("      rows below the generic rank (first 48; row, rank, class): {low:?}");
                    println!("      positions: {:?}", idx[level]);
                }
            }
            total.transcripts += 1;
            *total.pad_ranks.entry(a.pad_rank).or_default() += 1;
            total.leaks += usize::from(a.leak > 0);
            total.good += usize::from(
                a.leak == 0 && a.class.iter().flatten().all(|&c| c != BAD && c != UNDET),
            );
            if cfg.mode == "pairs" {
                pairs(&cfg, &a, lanes, &mut rng);
            }
            println!("   t={:.1}s", clock.elapsed().as_secs_f64());
        }
    }
    if cfg.mode != "control" && cfg.mode != "mixerstats" {
        total.print();
    }
}

#[derive(Default)]
struct LevelTotals {
    unopened: usize,
    s: usize,
    b: usize,
    undet: usize,
    nodes: usize,
    node_pub: usize,
    node_bad: usize,
    rank_hist: [usize; 32],
}

#[derive(Default)]
struct Totals {
    transcripts: usize,
    good: usize,
    leaks: usize,
    pad_ranks: std::collections::BTreeMap<usize, usize>,
    level: [LevelTotals; 2],
}

impl Totals {
    fn print(&self) {
        println!(
            "\nTOTAL: transcripts={} without-BAD-or-undetermined-row={} clear-view-leaks={} pad-rank->count={:?}",
            self.transcripts, self.good, self.leaks, self.pad_ranks
        );
        for (level, t) in self.level.iter().enumerate() {
            println!(
                "TOTAL L{level}: unopened leaves={} rank->count={:?} S={} B={} undet={} | sibling nodes={} pub={} bad={}",
                t.unopened,
                t.rank_hist.iter().enumerate().filter(|(_, c)| **c > 0).collect::<Vec<_>>(),
                t.s,
                t.b,
                t.undet,
                t.nodes,
                t.node_pub,
                t.node_bad
            );
        }
        if self.transcripts > 0 && self.good == self.transcripts {
            let n = self.transcripts as f64;
            println!(
                "TOTAL: zero bad transcripts in {}: one-sided 95% upper confidence bound on the bad-transcript probability = 1 - 0.05^(1/n) = {:.4}",
                self.transcripts,
                1.0 - 0.05f64.powf(1.0 / n)
            );
        }
    }
}

/// Sampled pair ranks: `rank((R_x - R_y) G | K)` over the kernel samples.
fn pairs(cfg: &Config2, a: &Analysis, lanes: [usize; 2], rng: &mut crate::suite::Reader) {
    print!("{}", duplicate_report(a, lanes));
    let hidden = |level: usize, p: usize| a.class[level][p] == HIDDEN;
    for level in 0..2 {
        let n = a.class[level].len();
        let l = lanes[level];
        let mut random = Vec::new();
        while random.len() < cfg.pairs {
            let (x, y) = (rand_usize(rng, n), rand_usize(rng, n));
            if x != y && hidden(level, x) && hidden(level, y) {
                random.push(pair_rank(a, l, (level, x), (level, y)));
            }
        }
        println!("   L{level} pair rank, {} random pairs of hidden rows: {:?}", cfg.pairs, hist(random.into_iter()));
        // Structured pairs: positions differing in one bit.
        let mut structured = Vec::new();
        for bit in 0..n.ilog2() as usize {
            let mut done = 0;
            while done < cfg.pairs / 64 + 1 {
                let x = rand_usize(rng, n);
                let y = x ^ (1 << bit);
                if hidden(level, x) && hidden(level, y) {
                    structured.push(pair_rank(a, l, (level, x), (level, y)));
                    done += 1;
                }
            }
        }
        println!(
            "   L{level} pair rank, {} pairs (x, x ^ 2^b), every bit b: {:?}",
            structured.len(),
            hist(structured.into_iter())
        );
        // All pairs inside the systematic prefix (rows that are message chunks).
        let prefix = 96.min(n);
        let mut low = Vec::new();
        for x in 0..prefix {
            for y in 0..x {
                if hidden(level, x) && hidden(level, y) {
                    low.push(pair_rank(a, l, (level, x), (level, y)));
                }
            }
        }
        println!("   L{level} pair rank, all {} pairs of hidden rows below {prefix}: {:?}", low.len(), hist(low.into_iter()));
    }
    if lanes[0] == lanes[1] {
        let (n0, n1) = (a.class[0].len(), a.class[1].len());
        let mut random = Vec::new();
        while random.len() < cfg.pairs {
            let (x, y) = (rand_usize(rng, n0), rand_usize(rng, n1));
            if hidden(0, x) && hidden(1, y) {
                random.push(pair_rank(a, lanes[0], (0, x), (1, y)));
            }
        }
        println!("   cross-tree pair rank, {} random (L0 row, L1 row) pairs: {:?}", cfg.pairs, hist(random.into_iter()));
        for (label, map) in [
            ("same index (x, x mod n1)", (|x: usize, n1: usize| x % n1) as fn(usize, usize) -> usize),
            ("(x, x >> 1)", |x, n1| (x >> 1) % n1),
            ("(x, x >> (log n0 - log n1))", |x, _| x),
        ] {
            let shift = if label.starts_with("(x, x >> (") { n0.ilog2() - n1.ilog2() } else { 0 };
            let mut v = Vec::new();
            while v.len() < cfg.pairs / 4 + 1 {
                let x = rand_usize(rng, n0);
                let y = map(x >> shift, n1);
                if y < n1 && hidden(0, x) && hidden(1, y) {
                    v.push(pair_rank(a, lanes[0], (0, x), (1, y)));
                }
            }
            println!("   cross-tree pair rank, {} pairs {label}: {:?}", v.len(), hist(v.into_iter()));
        }
    } else {
        println!("   cross-tree: lane counts differ ({} vs {}), rows have different lengths", lanes[0], lanes[1]);
    }
}

/// Positive controls for the class-B branch of the classifier.
fn control(
    cfg: &Config2,
    policy: &Policy,
    basis: &NovelBasis,
    g: &Geo,
    codes: [Code; 2],
    samples: usize,
    trial: u64,
    rng: &mut crate::suite::Reader,
) {
    let clock = Instant::now();
    let lanes = [codes[0].lanes(), codes[1].lanes()];
    let unit = vec![vec![F::ONE]];
    let systematic = [
        1usize << (codes[0].message_log - codes[0].lanes_log),
        1usize << (codes[1].message_log - codes[1].lanes_log),
    ];
    let unit_message = |mixer: &Mixer, j: usize| {
        let mut r = vec![F::ZERO; g.pads];
        r[j] = F::ONE;
        build(g, mixer, &r, None)
    };
    let zero_pads = vec![F::ZERO; g.pads];
    let k1 = policy.levels[0].lanes_log;

    // Control A: a level-0 row that is pad-free. The mixer does not depend
    // on the transcript, so this is a real proof for the artificial mask.
    let (x, mixer_a, pr) = loop {
        let x = systematic[0] + rand_usize(rng, codes[0].positions() - systematic[0]);
        let c = row_coefficients(0, codes[0], x, &unit, basis, g.words);
        let lanes0 = lanes[0];
        let mixer = control_mixer(g, &c, |pos| pos % lanes0, rng);
        let pr = prove_once(policy, basis, g, &mixer, false, "zero", cfg.data_words[0], cfg.seed, trial, rng);
        if !pr.plan.levels[0].indices.contains(&x) {
            break (x, mixer, pr);
        }
    };
    println!("=== control trial {trial} (seed {}) ===", cfg.seed);
    println!(
        "control A: artificial mixer (pads restricted to the word's residue mod {}, pads repeat within a final lane), target level-0 row x={x}; real proof of {} bytes verified (q = 0)",
        lanes[0], pr.proof_len
    );
    // Ground truth, with the crate's direct row evaluation only.
    let pad_free = (0..g.pads).into_par_iter().all(|j| {
        code_access::evaluate_rows(codes[0], &unit_message(&mixer_a, j), &[x])
            .iter()
            .all(|&v| v == F::ZERO)
    });
    let data_part = code_access::evaluate_rows(codes[0], &build(g, &mixer_a, &zero_pads, Some(&pr.dprime[0])), &[x]);
    let data_moves = data_part.iter().any(|&v| v != F::ZERO);
    println!(
        "   ground truth (Code::evaluate_rows): row x vanishes on all {} pad columns G e_j: {pad_free}; row x of iota(d') is nonzero: {data_moves}",
        g.pads
    );
    assert!(pad_free && data_moves);
    let env = Env { geo: g, plan: &pr.plan, basis, codes, dprime: &pr.dprime };
    let a = analyze(&env, &mixer_a, samples, rng, Some((&pr.message, &pr.values)));
    println!(
        "   classifier: functionals={} pad-rank={} kernel-dim={} leak-dim={}",
        a.n,
        a.pad_rank,
        g.pads - a.pad_rank,
        a.leak
    );
    for level in 0..2 {
        println!("   {}", describe(level, &a, &pr.plan.levels[level].indices));
    }
    let bad: Vec<usize> = (0..a.class[0].len()).filter(|&p| a.class[0][p] == BAD).collect();
    let witness = a.public.as_ref().is_some_and(|c| c[0][x * lanes[0]..][..lanes[0]].iter().any(|&v| v != F::ZERO));
    println!(
        "   classifier verdict for row x: rank on kernel={} class={} (3 = BAD); all BAD level-0 rows: {:?}; exhibited same-view pair moves row x: {witness}",
        a.ranks[0][x], a.class[0][x], bad
    );
    let pass_a = a.class[0][x] == BAD && bad == [x] && a.class[1].iter().all(|&c| c != BAD);
    println!("   CONTROL A {}", if pass_a { "PASS: exactly the constructed row is reported BAD" } else { "FAIL" });

    // Control B (what-if): same view functionals, mixer replaced so that an
    // unopened level-0 row agrees on the pad image with an opened row.
    // x is the Merkle neighbour of an opened row y, so its digest is itself
    // a sibling digest of the multiproof (a single-leaf sibling node).
    let y = *pr.plan.levels[0]
        .indices
        .iter()
        .find(|&&p| p >= systematic[0] && !pr.plan.levels[0].indices.contains(&(p ^ 1)))
        .expect("an opened row with an unopened neighbour");
    let x2 = y ^ 1;
    let mut c = row_coefficients(0, codes[0], x2, &unit, basis, g.words);
    for (a, b) in c.iter_mut().zip(row_coefficients(0, codes[0], y, &unit, basis, g.words)) {
        *a += b;
    }
    let lanes0 = lanes[0];
    let mixer_b = control_mixer(g, &c, |pos| pos % lanes0, rng);
    let same_pads = (0..g.pads).into_par_iter().all(|j| {
        let rows = code_access::evaluate_rows(codes[0], &unit_message(&mixer_b, j), &[x2, y]);
        rows[..lanes0] == rows[lanes0..]
    });
    let rows = code_access::evaluate_rows(codes[0], &build(g, &mixer_b, &zero_pads, Some(&pr.dprime[0])), &[x2, y]);
    let data_differs = rows[..lanes0] != rows[lanes0..];
    println!(
        "control B (what-if, view functionals of the proof above, mixer replaced): unopened level-0 row x={x2} = y ^ 1, opened row y={y}"
    );
    println!(
        "   ground truth (Code::evaluate_rows): rows x and y agree on all {} pad columns: {same_pads}; they differ on iota(d'): {data_differs}",
        g.pads
    );
    assert!(same_pads && data_differs);
    let b = analyze(&env, &mixer_b, samples, rng, None);
    println!("   classifier: pad-rank={} kernel-dim={} leak-dim={}", b.pad_rank, g.pads - b.pad_rank, b.leak);
    for level in 0..2 {
        println!("   {}", describe(level, &b, &pr.plan.levels[level].indices));
    }
    let bad: Vec<usize> = (0..b.class[0].len()).filter(|&p| b.class[0][p] == BAD).collect();
    println!(
        "   classifier verdict for row x: rank on kernel={} class={}; all BAD level-0 rows: {:?}",
        b.ranks[0][x2], b.class[0][x2], bad
    );
    let bad_nodes = node_stats(&pr.plan.levels[0].indices, &b.class[0]).bad;
    let pass_b = b.class[0][x2] == BAD && bad == [x2] && b.class[1].iter().all(|&c| c != BAD) && bad_nodes == 1;
    println!("   CONTROL B {}", if pass_b { "PASS: exactly the constructed row is reported BAD, and its single-leaf sibling node is the only bad node" } else { "FAIL" });

    // Control C (what-if): a pad-free level-1 row. Its coefficients depend
    // on the level-0 fold challenges, so the mixer is built after the proof.
    let tables = fold_tables(&pr.plan);
    let x1 = loop {
        let p = systematic[1] + rand_usize(rng, codes[1].positions() - systematic[1]);
        if !pr.plan.levels[1].indices.contains(&p) {
            break p;
        }
    };
    let c = row_coefficients(k1, codes[1], x1, &tables, basis, g.words);
    let lanes1 = lanes[1];
    let mixer_c = control_mixer(g, &c, |pos| (pos >> k1) % lanes1, rng);
    let pad_free = (0..g.pads).into_par_iter().all(|j| {
        code_access::evaluate_rows(codes[1], &env.fold0(&unit_message(&mixer_c, j)), &[x1])
            .iter()
            .all(|&v| v == F::ZERO)
    });
    let data_part = code_access::evaluate_rows(
        codes[1],
        &env.fold0(&build(g, &mixer_c, &zero_pads, Some(&pr.dprime[0]))),
        &[x1],
    );
    let data_moves = data_part.iter().any(|&v| v != F::ZERO);
    println!("control C (what-if, view functionals of the proof above, mixer replaced): unopened level-1 row x={x1}");
    println!(
        "   ground truth (bind_low + Code::evaluate_rows): row x vanishes on all {} pad columns: {pad_free}; row x of the folded iota(d') is nonzero: {data_moves}",
        g.pads
    );
    assert!(pad_free && data_moves);
    let cc = analyze(&env, &mixer_c, samples, rng, None);
    println!("   classifier: pad-rank={} kernel-dim={} leak-dim={}", cc.pad_rank, g.pads - cc.pad_rank, cc.leak);
    for level in 0..2 {
        println!("   {}", describe(level, &cc, &pr.plan.levels[level].indices));
    }
    let bad: Vec<usize> = (0..cc.class[1].len()).filter(|&p| cc.class[1][p] == BAD).collect();
    println!(
        "   classifier verdict for row x: rank on kernel={} class={}; all BAD level-1 rows: {:?}",
        cc.ranks[1][x1], cc.class[1][x1], bad
    );
    let pass_c = cc.class[1][x1] == BAD && bad == [x1] && cc.class[0].iter().all(|&c| c != BAD);
    println!("   CONTROL C {}", if pass_c { "PASS: exactly the constructed row is reported BAD" } else { "FAIL" });
    println!("   t={:.1}s", clock.elapsed().as_secs_f64());
}

/// For the crate's mixer: per lane residue, how many pads outside the
/// residue are used by exactly one word of the residue. For such a pad the
/// lane functional of any row with nonzero weights has the nonzero pad
/// coefficient `scale * weight`, so the lane is not pad-free.
fn mixer_stats(
    g: &Geo,
    mixer: &Mixer,
    codes: [Code; 2],
    k1: usize,
    basis: &NovelBasis,
    trial: u64,
    rng: &mut crate::suite::Reader,
) {
    for level in 0..2 {
        let lanes = codes[level].lanes();
        let shift = if level == 0 { 0 } else { k1 };
        let class = |pos: usize| (pos >> shift) % lanes;
        let mut users = vec![vec![0u32; g.pads]; lanes];
        for &(pos, pad, _) in mixer {
            users[class(pos)][pad] += 1;
        }
        let singles: Vec<usize> = (0..lanes)
            .map(|l| (0..g.pads).filter(|&j| class(j) != l && users[l][j] == 1).count())
            .collect();
        let max_users = users.iter().flatten().max().unwrap();
        // Rows at or above the systematic prefix have only nonzero weights.
        let log = codes[level].message_log - codes[level].lanes_log;
        let mut checked = 0;
        for _ in 0..500 {
            let x = (1usize << log) + rand_usize(rng, codes[level].positions() - (1 << log));
            assert!(basis.at(log, F::from_bits(x as u128)).iter().all(|&v| v != F::ZERO));
            checked += 1;
        }
        println!(
            "mixer trial {trial} level {level}: per lane residue, pads outside the residue with exactly one user in it: min {} max {} of {} (max users of one pad in one residue: {}); {checked} random rows >= {} have all basis weights nonzero",
            singles.iter().min().unwrap(),
            singles.iter().max().unwrap(),
            g.pads - g.pads / lanes,
            max_users,
            1usize << log
        );
    }
}
