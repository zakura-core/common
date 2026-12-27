//! Round 6 (cv-geoms; child module of `experiment5.rs`, selected with `mode=x6-run`):
//! the CLEAR-VIEW condition of the salted protocol, tested exactly on transcripts of the
//! executing prover.
//!
//! Notation. m = G r + iota(D) is the committed message (r the pads, D the data words).
//! For fixed challenges and positions every field element of the opening is a linear
//! functional of m; V is the matrix of these functionals (n rows, N = words columns).
//! The view is V G r + V iota(D), uniform on the coset V iota(D) + im(V G). Its law depends
//! on D exactly through K V iota(D), K = left kernel of V G. The public claim is <q, D>.
//!
//!   clear-view condition at these challenges:  rowspace(K V iota) is contained in span(q).
//!
//! Per (trial, variant) this module
//!  1. runs the crate's commit / bind / prove / verify (optionally with forced position
//!     strings or forced field challenges, through the replay hook), replays the proof as the
//!     verifier, and checks every explicit functional against the proof value;
//!  2. computes K exactly (elimination of [V G | I]), then K V as k explicit vectors over
//!     all N message words, checks (K V) G = 0, and computes rank(K V) on F^N,
//!     s = rank(K V iota), and rank of (K V iota with q appended). leak = that rank minus
//!     (1 if q != 0). Also checks K values = lambda target on the real proof values;
//!  3. (`margin=`) adds synthetic opened rows until the condition first fails (sampled data
//!     directions in the loop, exact confirmation at e*-1 and e*);
//!  4. (`twow=`) two-witness experiment on the executing prover.

use super::*;

fn arg6(key: &str) -> Option<String> {
    std::env::args().find_map(|a| a.split_once('=').filter(|(k, _)| *k == key).map(|(_, v)| v.to_string()))
}

struct Proved6 {
    plan: Plan,
    values: Vec<F>,
    chal: Vec<F>,
    queues: [Vec<Vec<u8>>; 2],
    proof: Vec<u8>,
    /// (kind, start, end) byte ranges of the proof.
    segs: Vec<(u8, usize, usize)>,
}

/// The crate's commit, bind, prove (and verify), then the verifier replay.
fn prove6(run: &Run<'_>, message: &[F], queues: Option<&[Vec<Vec<u8>>; 2]>, check_verify: bool) -> Option<Proved6> {
    let code0 = run.policy.initial_params();
    let oracle = code0.commit_salted(message, run.salt0);
    let root = oracle.root();
    match queues {
        Some(q) => replay::replay(&q[0]),
        None => replay::record(),
    }
    let binding = run.policy.bind(root, message, run.mixer_seed);
    let (qa, _) = replay::stop();
    let claim = || PackedClaim {
        root,
        binding: &binding,
        context: run.context,
        weights: run.q.to_vec(),
        target: run.target,
    };
    match queues {
        Some(q) => replay::replay(&q[1]),
        None => replay::record(),
    }
    let proof = prove(run.policy, claim(), message, &oracle);
    let (qb, _) = if proof.is_some() { replay::stop() } else { replay::stop_lenient() };
    let proof = proof?;
    if check_verify {
        if let Some(q) = queues {
            replay::replay(&q[1]);
        }
        let ok = verify(run.policy, claim(), &proof);
        if !ok {
            replay::stop_lenient();
            return None;
        }
        replay::stop();
    }
    if let Some(q) = queues {
        let mut twice = q[1][..BINDING_SAMPLES].to_vec();
        twice.extend_from_slice(&q[1]);
        replay::replay(&twice);
    }
    CHALLENGE_LOG.with(|log| *log.borrow_mut() = Some(Vec::new()));
    SEG_LOG.with(|log| *log.borrow_mut() = Some(Vec::new()));
    let traced = trace(run.policy, claim(), &proof);
    let chal = CHALLENGE_LOG.with(|log| log.borrow_mut().take()).unwrap();
    let marks = SEG_LOG.with(|log| log.borrow_mut().take()).unwrap();
    if traced.is_some() { replay::stop(); } else { replay::stop_lenient(); }
    let (plan, values) = traced?;
    let mut segs = Vec::new();
    let mut at = 0usize;
    for (kind, rest) in marks {
        let end = proof.len() - rest;
        segs.push((kind, at, end));
        at = end;
    }
    assert_eq!(at, proof.len());
    Some(Proved6 { plan, values, chal, queues: [qa, qb], proof, segs })
}

/// Kind of every entry of the challenge log, in the order of `trace`:
/// P header binding points, G batching scalars (g = first of its group), Z DEEP points,
/// X fold challenges, Q level-1 binding points.
fn challenge_kinds(plan: &Plan) -> Vec<u8> {
    let mut k = vec![b'P'; BINDING_SAMPLES];
    k.push(b'g');
    k.extend(std::iter::repeat_n(b'G', BINDING_SAMPLES));
    for lp in &plan.levels {
        for stage in &lp.stages {
            k.extend(std::iter::repeat_n(b'Z', stage.deep.len()));
            k.push(b'X');
            k.push(b'g');
            k.extend(std::iter::repeat_n(b'G', stage.deep.len()));
        }
        if !lp.is_final {
            k.extend(std::iter::repeat_n(b'Q', lp.pins.len()));
            k.push(b'g');
            k.extend(std::iter::repeat_n(b'G', lp.pins.len() + lp.indices.len()));
        }
    }
    k
}

/// Forced field challenges: returns the edited queues, or None for an unknown name.
fn force_challenges(name: &str, honest: &[Vec<Vec<u8>>; 2], chal: &[F], kinds: &[u8], rng: &mut crate::suite::Reader) -> [Vec<Vec<u8>>; 2] {
    assert_eq!(chal.len(), kinds.len(), "challenge log does not have the expected shape");
    let mut q = honest.clone();
    let mut set = |old: F, new: F, both: bool| {
        let (o, n) = (old.to_bytes().to_vec(), new.to_bytes().to_vec());
        let mut hits = 0;
        for (qi, queue) in q.iter_mut().enumerate() {
            if qi == 0 && !both {
                continue;
            }
            for s in queue.iter_mut() {
                if *s == o {
                    *s = n.clone();
                    hits += 1;
                }
            }
        }
        assert!(hits >= 1, "challenge not found among the sampled strings");
    };
    let mut xi = 0usize;
    let mut zi = 1u128;
    let zsame = random_field(rng);
    for (i, (&c, &kind)) in chal.iter().zip(kinds).enumerate() {
        let _ = i;
        for part in name.split('+') {
            match (part, kind) {
                ("x1", b'X') => set(c, F::ONE, false),
                ("x0", b'X') => {
                    set(c, if xi == 0 { F::ONE } else { F::ZERO }, false);
                }
                ("xb", b'X') => {
                    set(c, if xi % 2 == 0 { F::ONE } else { F::ZERO }, false);
                }
                ("zdom", b'Z') => {
                    set(c, F::from_bits(zi), false);
                    zi += 1;
                }
                ("zeq", b'Z') => set(c, zsame, false),
                ("g0", b'G') => set(c, F::ZERO, false),
                ("gall0", b'G') | ("gall0", b'g') => set(c, F::ZERO, false),
                ("g1", b'G') | ("g1", b'g') => set(c, F::ONE, false),
                ("qdom", b'Q') => {
                    set(c, F::from_bits(zi), false);
                    zi += 1;
                }
                ("pdom", b'P') => {
                    set(c, F::from_bits(zi), true);
                    zi += 1;
                }
                _ => {}
            }
        }
        if kind == b'X' {
            xi += 1;
        }
    }
    q
}

struct Ctx<'a> {
    geo: &'a Geo,
    mixer: &'a Mixer,
    basis: &'a NovelBasis,
    codes: [Code; 2],
    lanes_log0: usize,
    q: &'a [F],
    target: F,
}

struct ClearView {
    n: usize,
    a: usize,
    k: usize,
    /// rank of K V over all N message words
    rank_full: usize,
    /// rank of K V iota (data columns)
    s: usize,
    /// rank of K V iota with q appended
    sq: usize,
    leak: usize,
    /// every row of K V iota equals lambda q, checked entry by entry (only meaningful when leak = 0)
    prop_ok: bool,
    /// K values = lambda target on the real proof values
    vals_ok: Option<bool>,
    /// number of kernel basis rows with lambda != 0
    claim_rows: usize,
    a_matrix: Vec<Vec<F>>,
    kernel: Vec<Vec<F>>,
    inc: IncK,
    /// the pad columns the echelon form lives on
    cols: Vec<usize>,
}

fn extra_specs<'a>(ctx: &Ctx<'_>, extra: &[(usize, usize)]) -> Vec<Spec<'a>> {
    let mut out = Vec::new();
    for &(level, p) in extra {
        let code = ctx.codes[level];
        let k = if level == 0 { 0 } else { ctx.lanes_log0 };
        out.extend((0..code.lanes()).map(|lane| Spec::Row { k, code, p, lane }));
    }
    out
}

/// Incremental echelon form with the row operations tracked (left-kernel extraction).
/// Row i carries `aug` of length i + 1 with reduced_row = sum_j aug[j] * original_row[j].
struct IncK {
    cols: usize,
    piv: Vec<u32>,
    /// pivot rows: (values over `cols`, aug, pivot column)
    rows: Vec<(Vec<F>, Vec<F>, usize)>,
    kernel: Vec<Vec<F>>,
    seen: usize,
}

impl IncK {
    fn new(cols: usize) -> Self {
        IncK { cols, piv: vec![u32::MAX; cols], rows: Vec::new(), kernel: Vec::new(), seen: 0 }
    }

    fn reduce(&self, vals: &mut [F], aug: &mut [F]) -> Option<usize> {
        for c in 0..self.cols {
            let f = vals[c];
            if f != F::ZERO {
                let p = self.piv[c];
                if p == u32::MAX {
                    return Some(c);
                }
                let (pv, pa, _) = &self.rows[p as usize];
                for (v, &x) in vals[c..].iter_mut().zip(&pv[c..]) {
                    *v += f * x;
                }
                for (v, &x) in aug.iter_mut().zip(pa) {
                    *v += f * x;
                }
            }
        }
        None
    }

    fn insert(&mut self, batch: Vec<Vec<F>>) {
        let base = self.seen;
        let mut work: Vec<(Vec<F>, Vec<F>)> = batch
            .into_iter()
            .enumerate()
            .map(|(j, vals)| {
                let mut aug = vec![F::ZERO; base + j + 1];
                aug[base + j] = F::ONE;
                (vals, aug)
            })
            .collect();
        let this = &*self;
        work.par_iter_mut().for_each(|(vals, aug)| {
            this.reduce(vals, aug);
        });
        for (mut vals, mut aug) in work {
            match self.reduce(&mut vals, &mut aug) {
                Some(c) => {
                    let inverse = vals[c].inverse();
                    for v in &mut vals[c..] {
                        *v *= inverse;
                    }
                    for v in &mut aug {
                        *v *= inverse;
                    }
                    self.piv[c] = self.rows.len() as u32;
                    self.rows.push((vals, aug, c));
                }
                None => self.kernel.push(aug),
            }
            self.seen += 1;
        }
    }

    /// A solution x (over `cols`) of A_C x = b, given that b is in the column space.
    fn solve(&self, b: &[F]) -> Vec<F> {
        let mut x = vec![F::ZERO; self.cols];
        let mut order: Vec<usize> = (0..self.rows.len()).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(self.rows[i].2));
        for i in order {
            let (vals, aug, c) = &self.rows[i];
            let mut sum = ProductSum::default();
            for (&a, &y) in aug.iter().zip(b) {
                sum.add(a, y);
            }
            for j in c + 1..self.cols {
                sum.add(vals[j], x[j]);
            }
            x[*c] = sum.sum();
        }
        x
    }
}

/// The exact clear-view computation. `extra`: synthetic opened rows (level, position).
///
/// Exactness. The left kernel is computed on a subset C of the pad columns (all of them when
/// `all_cols`). leftker(A) is contained in leftker(A_C); every basis vector of leftker(A_C) is then
/// multiplied with the full matrix A, and if all products vanish the two kernels are equal. If not,
/// the subset is doubled and the computation repeated. Nothing is sampled in the result.
fn clear_view(ctx: &Ctx<'_>, plan: &Plan, check: Option<(&[F], &[F])>, extra: &[(usize, usize)], want_full_rank: bool, all_cols: bool) -> ClearView {
    let g = ctx.geo;
    let tables = fold_tables(plan);
    let mut list = specs(plan, g.words);
    let base_n = list.len();
    list.extend(extra_specs(ctx, extra));
    let n = list.len();
    let empty: Vec<Vec<F>> = Vec::new();
    let a_matrix: Vec<Vec<F>> = list
        .par_iter()
        .enumerate()
        .map(|(i, spec)| {
            let w = functional(spec, &tables, ctx.basis, g.words);
            if let Some((message, values)) = check {
                if i < base_n {
                    assert!(dot(&w, message) == values[i], "functional {i} does not reproduce the proof");
                }
            }
            restrict(&w, g, ctx.mixer, &empty)
        })
        .collect();
    // Column subset: a fixed pseudorandom order of the pad columns (multiplicative stride).
    let order: Vec<usize> = (0..g.pads).map(|j| (j * 1657 + 911) % g.pads).collect();
    {
        let mut seen = vec![false; g.pads];
        for &c in &order {
            assert!(!std::mem::replace(&mut seen[c], true));
        }
    }
    let mut take = if all_cols { g.pads } else { (n + 96).min(g.pads) };
    let (inc, kernel, used) = loop {
        let cols = &order[..take];
        let mut inc = IncK::new(take);
        for part in a_matrix.chunks(64) {
            inc.insert(part.iter().map(|row| cols.iter().map(|&c| row[c]).collect()).collect());
        }
        // verify every kernel vector of the submatrix on the full matrix
        let ok = inc.kernel.par_iter().all(|kv| {
            let mut acc = vec![F::ZERO; g.pads];
            for (j, &c) in kv.iter().enumerate() {
                if c != F::ZERO {
                    for (a, &x) in acc.iter_mut().zip(&a_matrix[j]) {
                        *a += c * x;
                    }
                }
            }
            acc.iter().all(|&x| x == F::ZERO)
        });
        if ok {
            let kernel: Vec<Vec<F>> = inc.kernel.iter().map(|kv| {
                let mut v = kv.clone();
                v.resize(n, F::ZERO);
                v
            }).collect();
            break (inc, kernel, take);
        }
        assert!(take < g.pads, "kernel check failed on all columns");
        println!("   (column subset of {take} pads lost rank; retry with more)");
        take = g.pads;
    };
    let a = inc.rows.len();
    let k = kernel.len();
    assert_eq!(a + k, n);
    // K V over all message words.
    let mut kv: Vec<Vec<F>> = (0..k).map(|_| vec![F::ZERO; g.words]).collect();
    let chunk = 48;
    for (ci, part) in list.chunks(chunk).enumerate() {
        let base = ci * chunk;
        if !kernel.iter().any(|krow| krow[base..base + part.len()].iter().any(|&c| c != F::ZERO)) {
            continue;
        }
        let sparse: Vec<Vec<(u32, F)>> = part
            .par_iter()
            .map(|spec| {
                functional(spec, &tables, ctx.basis, g.words)
                    .into_iter()
                    .enumerate()
                    .filter(|(_, v)| *v != F::ZERO)
                    .map(|(i, v)| (i as u32, v))
                    .collect()
            })
            .collect();
        kv.par_iter_mut().zip(&kernel).for_each(|(acc, krow)| {
            for (j, nz) in sparse.iter().enumerate() {
                let c = krow[base + j];
                if c != F::ZERO {
                    for &(i, v) in nz {
                        acc[i as usize] += c * v;
                    }
                }
            }
        });
    }
    // (K V) G = 0, exactly (a second, independent check of the kernel through the functionals).
    let pad_free = kv.par_iter().all(|row| restrict(row, g, ctx.mixer, &empty).iter().all(|&v| v == F::ZERO));
    assert!(pad_free, "a kernel combination is not pad-free");
    let rank_full = if want_full_rank { echelon(kv.clone(), g.words).pivots.len() } else { usize::MAX };
    let data_cols = g.words - g.start;
    let mut srows: Vec<Vec<F>> = kv.iter().map(|row| row[g.start..].to_vec()).collect();
    let s = echelon(srows.clone(), data_cols).pivots.len();
    let q_nonzero = ctx.q.iter().any(|&v| v != F::ZERO);
    srows.push(ctx.q.to_vec());
    let sq = echelon(srows, data_cols).pivots.len();
    let leak = sq - usize::from(q_nonzero);
    // Direct proportionality and the relation on the real values.
    let pivot = ctx.q.iter().position(|&v| v != F::ZERO);
    let mut prop_ok = true;
    let mut vals_ok = check.map(|_| true);
    let mut claim_rows = 0;
    for (row, krow) in kv.iter().zip(&kernel) {
        let lambda = match pivot {
            Some(p) => row[g.start + p] * ctx.q[p].inverse(),
            None => F::ZERO,
        };
        if lambda != F::ZERO {
            claim_rows += 1;
        }
        if !row[g.start..].iter().zip(ctx.q).all(|(&x, &y)| x == lambda * y) {
            prop_ok = false;
        }
        if let (Some((_, values)), true) = (check, extra.is_empty()) {
            if dot(krow, values) != lambda * ctx.target {
                vals_ok = Some(false);
            }
        }
    }
    ClearView { n, a, k, rank_full, s, sq, leak, prop_ok, vals_ok, claim_rows, a_matrix, kernel, inc, cols: order[..used].to_vec() }
}

/// Incremental echelon form over (pads + directions) columns.
struct Inc {
    cols: usize,
    piv: Vec<u32>,
    rows: Vec<Vec<F>>,
}

impl Inc {
    fn new(cols: usize) -> Self {
        Inc { cols, piv: vec![u32::MAX; cols], rows: Vec::new() }
    }

    /// Reduce against the current rows; the first column that stays nonzero and has no pivot.
    fn reduce(&self, row: &mut [F]) -> Option<usize> {
        for c in 0..self.cols {
            let f = row[c];
            if f != F::ZERO {
                let p = self.piv[c];
                if p == u32::MAX {
                    return Some(c);
                }
                for (v, &x) in row[c..].iter_mut().zip(&self.rows[p as usize][c..]) {
                    *v += f * x;
                }
            }
        }
        None
    }

    /// Insert a batch; returns the new pivot columns.
    fn insert(&mut self, mut batch: Vec<Vec<F>>) -> Vec<usize> {
        let this = &*self;
        batch.par_iter_mut().for_each(|row| {
            this.reduce(row);
        });
        let mut new = Vec::new();
        for mut row in batch {
            if let Some(c) = self.reduce(&mut row) {
                let inverse = row[c].inverse();
                for v in &mut row[c..] {
                    *v *= inverse;
                }
                self.piv[c] = self.rows.len() as u32;
                self.rows.push(row);
                new.push(c);
            }
        }
        new
    }
}

fn data_directions(q: &[F], count: usize, rng: &mut crate::suite::Reader) -> Vec<Vec<F>> {
    (0..count)
        .map(|_| {
            let mut d: Vec<F> = (0..q.len()).map(|_| random_field(rng)).collect();
            if let Some(pivot) = q.iter().position(|&w| w != F::ZERO) {
                d[pivot] = F::ZERO;
                d[pivot] = dot(q, &d) * q[pivot].inverse();
            }
            assert!(dot(q, &d) == F::ZERO);
            d
        })
        .collect()
}

/// Positions of a margin family: (level, position), not among the opened ones.
fn family(name: &str, plan: &Plan, codes: [Code; 2], cap: usize, rng: &mut crate::suite::Reader) -> Vec<(usize, usize)> {
    let n = [codes[0].positions(), codes[1].positions()];
    let opened = |level: usize, p: usize| plan.levels[level].indices.contains(&p);
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut push = |out: &mut Vec<(usize, usize)>, level: usize, p: usize| {
        if !opened(level, p) && !out.contains(&(level, p)) {
            out.push((level, p));
        }
    };
    match name {
        "l0rand" | "l1rand" => {
            let level = usize::from(name == "l1rand");
            while out.len() < cap.min(n[level] - plan.levels[level].indices.len()) {
                let p = rand_usize(rng, n[level]);
                push(&mut out, level, p);
            }
        }
        "l0low" | "l1low" => {
            let level = usize::from(name == "l1low");
            let mut p = 0;
            while out.len() < cap && p < n[level] {
                push(&mut out, level, p);
                p += 1;
            }
        }
        "l0high" => {
            let mut p = n[0];
            while out.len() < cap && p > 0 {
                p -= 1;
                push(&mut out, 0, p);
            }
        }
        "l0block" => {
            let b = 256 * (1 + rand_usize(rng, n[0] / 256 - 2));
            let mut p = b;
            while out.len() < cap && p < n[0] {
                push(&mut out, 0, p);
                p += 1;
            }
        }
        "l0coset" => {
            // multiples of a large power of two: one position per large coset
            let step = (n[0] / 512).max(1);
            let mut j = 0;
            while out.len() < cap && j * step < n[0] {
                push(&mut out, 0, j * step);
                j += 1;
            }
        }
        "mix" => {
            while out.len() < cap {
                let level = out.len() % 2;
                let p = rand_usize(rng, n[level]);
                push(&mut out, level, p);
            }
        }
        other => panic!("unknown margin family {other}"),
    }
    out
}

pub(crate) fn main() {
    let cfg = parse4();
    let pads = compact_mask::PAD_WORDS;
    let margin: Vec<String> = arg6("margin").map(|v| v.split(',').filter(|x| !x.is_empty()).map(|x| x.to_string()).collect()).unwrap_or_default();
    let margin_trials: u64 = arg6("margin_trials").map_or(0, |v| v.parse().unwrap());
    let margin_cap: usize = arg6("margin_cap").map_or(400, |v| v.parse().unwrap());
    let twow: u64 = arg6("twow").map_or(0, |v| v.parse().unwrap());
    let full_rank_trials: u64 = arg6("full_rank_trials").map_or(1, |v| v.parse().unwrap());
    let margin_exact = arg6("margin_exact").is_none_or(|v| v == "1");
    let fast = arg6("fast").is_some_and(|v| v == "1");
    let twow_variants: Vec<String> = arg6("twow_variants").map_or(vec!["honest".to_string()], |v| v.split(',').map(|x| x.to_string()).collect());
    for &data_words in &cfg.data_words {
        let Some(policy) = Policy::new(cfg.packed_log, cfg.rates, cfg.query_work, cfg.second_fold_log, data_words, cfg.slacks) else {
            println!("policy REJECTED by Policy::new");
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
        println!(
            "policy: mode=x6-run packed_log={} words={} data_words={} pads={} final_lanes={} final_words={} start={} first_block={} zero_words={} mixed_blocks={} frame={:02x?}",
            policy.packed_log, words, data_words, pads, geo.final_lanes, 1usize << policy.final_log(), start, geo.first_block,
            geo.first_block as isize - pads as isize, (words - geo.first_block) / geo.final_lanes, policy.frame()
        );
        println!(
            "level0: lanes={} rows={} queries={} | level1: lanes={} rows={} queries={} | view_count={} (Policy::new guard: view_count <= PAD_WORDS = {}; data blocks per lane {} <= hidden pads per lane {})",
            lanes[0], code0.positions(), sec0.queries, lanes[1], code1.positions(), sec1.queries, policy.view_count(), pads,
            data_words.div_ceil(layout.final_lanes), pads - pads.div_ceil(layout.final_lanes)
        );
        let basis = NovelBasis::new(policy.packed_log);
        for trial in cfg.first..cfg.first + cfg.trials {
            let clock = Instant::now();
            let mut rng = crate::suite::masks(&seed_for(cfg.seed, trial, "values6"));
            let mixer_seed = seed_for(cfg.seed, trial, "mixer");
            let mixer = compact_mask::exp_access::mixer(&layout, &mixer_seed).expect("mixer");
            let data: Vec<F> = (0..data_words).map(|_| random_field(&mut rng)).collect();
            let r0: Vec<F> = (0..pads).map(|_| random_field(&mut rng)).collect();
            let q: Vec<F> = match cfg.q.as_str() {
                "random" => (0..data_words).map(|_| random_field(&mut rng)).collect(),
                "zero" => vec![F::ZERO; data_words],
                "eq" => {
                    // a multilinear evaluation claim on the packed words: the data sit at the top
                    let point: Vec<F> = (0..policy.packed_log).map(|_| random_field(&mut rng)).collect();
                    let table = equality_table(&point);
                    table[words - data_words..].to_vec()
                }
                "unit" => {
                    let mut q = vec![F::ZERO; data_words];
                    q[data_words / 3] = F::ONE;
                    q
                }
                other => panic!("unknown q shape {other}"),
            };
            let message = build(&geo, &mixer, &r0, Some(&data));
            if trial == cfg.first {
                // the crate's own masking: same pads => same message
                let real = layout.mask(&data, &mixer_seed).expect("mask");
                assert!(real == build(&geo, &mixer, &real[..pads], Some(&data)), "build differs from Layout::mask");
            }
            let extended = layout.extend_weights(&q, &mixer_seed).expect("extend");
            let target = dot(&q, &data);
            assert!(target == dot(&extended, &message), "the claim is not <q, data>");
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
            let ctx = Ctx { geo: &geo, mixer: &mixer, basis: &basis, codes: [code0, code1], lanes_log0: policy.levels[0].lanes_log, q: &q, target };
            let n_pos = [code0.positions(), code1.positions()];
            let qn = [sec0.queries, sec1.queries];
            let mut variants: Vec<String> = vec!["honest".into()];
            if trial < cfg.first + cfg.force_trials {
                variants.extend(cfg.force.iter().cloned());
            }
            let mut honest: Option<Proved6> = None;
            for variant in &variants {
                let vclock = Instant::now();
                let forced: Option<[Vec<Vec<u8>>; 2]> = if variant == "honest" {
                    None
                } else {
                    assert!(replay::HOOKED, "force= needs a build with HINOKI_X4_REPLAY=1");
                    let h = honest.as_ref().unwrap();
                    let hidx = [h.plan.levels[0].indices.clone(), h.plan.levels[1].indices.clone()];
                    if let Some(name) = variant.strip_prefix("ch:") {
                        Some(force_challenges(name, &h.queues, &h.chal, &challenge_kinds(&h.plan), &mut rng))
                    } else {
                        let lists = forced_lists(variant, qn, n_pos, &mut rng);
                        let mut q = h.queues.clone();
                        let mut runs: Vec<(usize, usize, Vec<usize>)> = Vec::new();
                        for level in 0..2 {
                            if let Some(list) = &lists[level] {
                                let (i, k) = find_run(&q[1], &hidx[level], n_pos[level]);
                                runs.push((i, k, list.clone()));
                            }
                        }
                        runs.sort_by(|x, y| y.0.cmp(&x.0));
                        for (i, k, list) in runs {
                            let fresh: Vec<Vec<u8>> = list.iter().map(|&p| F::from_bits(p as u128).to_bytes().to_vec()).collect();
                            q[1].splice(i..k, fresh);
                        }
                        Some(q)
                    }
                };
                let Some(pv) = prove6(&run, &message, forced.as_ref(), true) else {
                    println!("trial {trial} variant {variant}: the prover or the verifier refused these forced strings (skipped)");
                    continue;
                };
                let idx = [pv.plan.levels[0].indices.clone(), pv.plan.levels[1].indices.clone()];
                if fast {
                    fast_check(&ctx, &pv.plan, &policy, (&message, &pv.values), &mut rng, trial, variant, &cfg.q, cfg.seed, vclock);
                    if variant == "honest" {
                        honest = Some(pv);
                    }
                    continue;
                }
                let cv = clear_view(&ctx, &pv.plan, Some((&message, &pv.values)), &[], trial < cfg.first + full_rank_trials, false);
                structural(&ctx, &pv.plan, &cv.a_matrix, cv.n, cv.k, &policy, &mut rng, trial, variant);
                println!(
                    "STAT N=2^{} data={} pads={} q={} seed={} trial={} variant={} proof={} view_count={} n={} a={} k={} rankKV_full={} s={} sq={} LEAK={} prop={} vals={:?} claim_rows={} t={:.1}s",
                    policy.packed_log, data_words, pads, cfg.q, cfg.seed, trial, variant, pv.proof.len(), policy.view_count(), cv.n, cv.a, cv.k,
                    cv.rank_full as isize, cv.s, cv.sq, cv.leak, cv.prop_ok, cv.vals_ok, cv.claim_rows, vclock.elapsed().as_secs_f64()
                );
                if variant != "honest" {
                    println!("   positions L0 {:?}", &idx[0][..idx[0].len().min(12)]);
                }

                if trial < cfg.first + twow && twow_variants.contains(variant) {
                    two_witness(&run, &ctx, &pv, &cv, &data, &r0, &mut rng, trial, variant, forced.as_ref());
                }
                if variant == "honest" && trial < cfg.first + margin_trials {
                    for fam in &margin {
                        margin_run(&ctx, &pv.plan, fam, margin_cap, &mut rng, trial, margin_exact);
                    }
                }
                if variant == "honest" {
                    honest = Some(pv);
                }
            }
            println!("trial {trial} done t={:.1}s", clock.elapsed().as_secs_f64());
        }
    }
}

fn margin_run(ctx: &Ctx<'_>, plan: &Plan, fam: &str, cap: usize, rng: &mut crate::suite::Reader, trial: u64, exact: bool) {
    let clock = Instant::now();
    let g = ctx.geo;
    let dirs = data_directions(ctx.q, 4, rng);
    let tables = fold_tables(plan);
    let list = specs(plan, g.words);
    let cols = g.pads + dirs.len();
    let mut inc = Inc::new(cols);
    let mut leak_cols = 0usize;
    for part in list.chunks(64) {
        let batch: Vec<Vec<F>> = part.par_iter().map(|spec| restrict(&functional(spec, &tables, ctx.basis, g.words), g, ctx.mixer, &dirs)).collect();
        leak_cols += inc.insert(batch).iter().filter(|&&c| c >= g.pads).count();
    }
    let a0 = inc.rows.len() - leak_cols;
    let positions = family(fam, plan, ctx.codes, cap, rng);
    let mut first: Option<usize> = (leak_cols > 0).then_some(0);
    let mut rank_trace = Vec::new();
    let mut prev_rank = a0;
    for (e, &(level, p)) in positions.iter().enumerate() {
        if first.is_some() {
            break;
        }
        let extra = extra_specs(ctx, &[(level, p)]);
        let batch: Vec<Vec<F>> = extra.par_iter().map(|spec| restrict(&functional(spec, &tables, ctx.basis, g.words), g, ctx.mixer, &dirs)).collect();
        let before = inc.piv[..g.pads].iter().filter(|&&x| x != u32::MAX).count();
        let new = inc.insert(batch);
        if new.iter().any(|&c| c >= g.pads) {
            first = Some(e + 1);
            prev_rank = before;
        }
        if (e + 1) % 16 == 0 || first.is_some() {
            rank_trace.push((e + 1, inc.piv[..g.pads].iter().filter(|&&x| x != u32::MAX).count()));
        }
    }
    let pad_rank = inc.piv[..g.pads].iter().filter(|&&x| x != u32::MAX).count();
    println!(
        "MARGIN trial={trial} family={fam} a0={a0} first_leak_at_extra_rows={:?} (of {} tried) pad_rank_before_that_row={} pad_rank_at_end={} rank_trace(e, pad rank)={:?} t={:.1}s",
        first, positions.len(), prev_rank, pad_rank, rank_trace, clock.elapsed().as_secs_f64()
    );
    if !exact {
        return;
    }
    if let Some(e) = first.filter(|&e| e > 0) {
        for count in [e - 1, e] {
            let cv = clear_view(ctx, plan, None, &positions[..count], false, true);
            println!(
                "   MARGIN-EXACT trial={trial} family={fam} extra_rows={count} (L0 {} / L1 {}): n={} a={} k={} s={} sq={} LEAK={} prop={} t={:.1}s",
                positions[..count].iter().filter(|x| x.0 == 0).count(), positions[..count].iter().filter(|x| x.0 == 1).count(),
                cv.n, cv.a, cv.k, cv.s, cv.sq, cv.leak, cv.prop_ok, clock.elapsed().as_secs_f64()
            );
        }
    } else if first.is_none() {
        let cv = clear_view(ctx, plan, None, &positions, false, true);
        println!(
            "   MARGIN-EXACT trial={trial} family={fam} extra_rows={} (all tried, no leak seen): n={} a={} k={} s={} sq={} LEAK={} prop={} t={:.1}s",
            positions.len(), cv.n, cv.a, cv.k, cv.s, cv.sq, cv.leak, cv.prop_ok, clock.elapsed().as_secs_f64()
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn two_witness(
    run: &Run<'_>,
    ctx: &Ctx<'_>,
    pv: &Proved6,
    cv: &ClearView,
    data: &[F],
    r0: &[F],
    rng: &mut crate::suite::Reader,
    trial: u64,
    variant: &str,
    forced: Option<&[Vec<Vec<u8>>; 2]>,
) {
    assert!(replay::HOOKED, "twow= needs a build with HINOKI_X4_REPLAY=1");
    let clock = Instant::now();
    let g = ctx.geo;
    let queues: [Vec<Vec<u8>>; 2] = match forced {
        Some(q) => q.clone(),
        None => pv.queues.clone(),
    };
    let tables = fold_tables(&pv.plan);
    let list = specs(&pv.plan, g.words);
    let n = list.len();
    // Sanity: the replay of the same message reproduces view and proof field bytes.
    let same = prove6(run, &build(g, ctx.mixer, r0, Some(data)), Some(&queues), true).expect("replay");
    assert!(same.values == pv.values && same.chal == pv.chal, "replay of the original message changes the view");
    let pivot = ctx.q.iter().position(|&w| w != F::ZERO);
    // Data differences: (a) dense with <q, d> = 0, (b) two words only with <q, d> = 0,
    // (c) dense with <q, d> != 0 (the claim changes: positive control).
    let mut cases: Vec<(&str, Vec<F>)> = Vec::new();
    cases.push(("dense,<q,d>=0", data_directions(ctx.q, 1, rng).pop().unwrap()));
    if let Some(p) = pivot {
        let mut d = vec![F::ZERO; data.len()];
        let j = (p + 1 + rand_usize(rng, data.len() - 1)) % data.len();
        // d = q_j e_p + q_p e_j has <q, d> = 2 q_p q_j = 0
        d[p] = ctx.q[j];
        d[j] = ctx.q[p];
        if d.iter().any(|&v| v != F::ZERO) {
            assert!(dot(ctx.q, &d) == F::ZERO);
            cases.push(("two words,<q,d>=0", d));
        }
        let mut d = vec![F::ZERO; data.len()];
        d[p] = F::ONE;
        cases.push(("one word,<q,d>!=0 (control)", d));
    }
    for (label, d) in cases {
        let data2: Vec<F> = data.iter().zip(&d).map(|(&x, &y)| x + y).collect();
        let target2 = dot(ctx.q, &data2);
        let same_claim = target2 == run.target;
        let run2 = Run { policy: run.policy, geo: run.geo, mixer: run.mixer, mixer_seed: run.mixer_seed, salt0: run.salt0, context: run.context, q: run.q, target: target2 };
        // (1) same pads, other data, same sampled strings: the real prover's view difference
        let p1 = prove6(&run2, &build(g, ctx.mixer, r0, Some(&data2)), Some(&queues), true).expect("replay, other data");
        assert!(p1.chal == pv.chal, "challenges differ under replay");
        assert!(p1.plan.levels[0].indices == pv.plan.levels[0].indices && p1.plan.levels[1].indices == pv.plan.levels[1].indices);
        let delta: Vec<F> = p1.values.iter().zip(&pv.values).map(|(&x, &y)| x + y).collect();
        // the model's V iota d, row by row
        let iota_d = build(g, ctx.mixer, &vec![F::ZERO; g.pads], Some(&d));
        let model: Vec<F> = list.par_iter().map(|spec| dot(&functional(spec, &tables, ctx.basis, g.words), &iota_d)).collect();
        let mismatch = delta.iter().zip(&model).filter(|(x, y)| x != y).count();
        let moved = delta.iter().filter(|&&v| v != F::ZERO).count();
        // (2) is the difference in the pad span? delta is in the column space of V G iff every
        // left-kernel vector annihilates it (exact; rank[VG | delta] = rank VG + (0 or 1)).
        let in_span = cv.kernel.iter().all(|krow| dot(krow, &delta) == F::ZERO);
        let rank_aug = cv.a + usize::from(!in_span);
        print!(
            "TWOW trial={trial} variant={variant} case=[{label}] same_claim={same_claim}: view entries moved {moved} of {n}; real prover difference == model V iota d: mismatches {mismatch}; rank[VG|delta]={rank_aug} vs rank VG={} => difference in pad span: {in_span}",
            cv.a
        );
        assert_eq!(mismatch, 0);
        if in_span {
            // (3) pad adjustment and a third run of the real prover
            let xc = cv.inc.solve(&delta);
            let mut x = vec![F::ZERO; g.pads];
            for (&c, &v) in cv.cols.iter().zip(&xc) {
                x[c] = v;
            }
            // exact check of the solution on the full matrix: (V G) x = delta
            assert!(cv.a_matrix.par_iter().zip(&delta).all(|(row, &y)| dot(row, &x) == y), "pad adjustment does not solve the system");
            let r2: Vec<F> = r0.iter().zip(&x).map(|(&a, &b)| a + b).collect();
            let changed = x.iter().filter(|&&v| v != F::ZERO).count();
            let p2 = prove6(&run2, &build(g, ctx.mixer, &r2, Some(&data2)), Some(&queues), true).expect("replay, adjusted pads");
            let same_values = p2.values == pv.values;
            let same_chal = p2.chal == pv.chal;
            let same_pos = p2.plan.levels[0].indices == pv.plan.levels[0].indices && p2.plan.levels[1].indices == pv.plan.levels[1].indices;
            // byte comparison per segment kind
            let mut diff = std::collections::BTreeMap::<u8, (usize, usize)>::new();
            assert_eq!(p2.proof.len(), pv.proof.len());
            assert!(p2.segs == pv.segs);
            for &(kind, s, e) in &pv.segs {
                let entry = diff.entry(kind).or_default();
                entry.0 += e - s;
                entry.1 += (s..e).filter(|&i| p2.proof[i] != pv.proof[i]).count();
            }
            let report: Vec<String> = diff.iter().map(|(k, (len, d))| format!("{}:{}/{}", *k as char, d, len)).collect();
            println!(
                "; pads changed {changed} of {}; REAL PROVER on (r', D'): all {} field values identical: {same_values}; challenges identical: {same_chal}; positions identical: {same_pos}; differing proof bytes per kind (F fields, W nonces, H digests, S salts) {} t={:.1}s",
                g.pads, p2.values.len(), report.join(" "), clock.elapsed().as_secs_f64()
            );
            assert!(same_values && same_chal && same_pos);
        } else {
            println!("; no pad adjustment exists (expected only when the claim differs) t={:.1}s", clock.elapsed().as_secs_f64());
        }
    }
}

/// The structural left-kernel vectors, valid for all challenges:
///  (1) lane reconstruction: for every opened level-1 row p, sum_l eq(x; l) row_p[l] = final(p);
///  (2) last-fold DEEP consistency: (1+x) lo_i + x hi_i = <deep_i, final message>;
///  (3) zero blocks: the final word of a block of all-zero message words is zero on the message space.
/// Checks: each is in the left kernel of V G exactly; (1), (2) vanish on a random vector of F^N and (3) on a
/// random element of the message space (through `disclose`); their rank; and k against rank + 1.
fn structural(ctx: &Ctx<'_>, plan: &Plan, a_matrix: &[Vec<F>], n: usize, kdim: usize, policy: &Policy, rng: &mut crate::suite::Reader, trial: u64, variant: &str) -> (usize, usize) {
    let g = ctx.geo;
    let mut idx = plan.binding.len();
    let mut k = 0usize;
    let mut final_base = 0usize;
    let mut last_deep: Vec<(usize, usize)> = Vec::new();
    let mut row_base: [Vec<usize>; 2] = Default::default();
    for (li, lp) in plan.levels.iter().enumerate() {
        for (si, stage) in lp.stages.iter().enumerate() {
            let mut here = Vec::new();
            for _ in &stage.deep {
                here.push((idx, idx + 1));
                idx += 2;
            }
            idx += 2;
            k += 1;
            if lp.is_final && si + 1 == lp.stages.len() {
                last_deep = here;
            }
        }
        if lp.is_final {
            final_base = idx;
            idx += g.words >> k;
        } else {
            idx += lp.pins.len();
        }
        for _ in &lp.indices {
            row_base[li].push(idx);
            idx += lp.code.lanes();
        }
    }
    assert_eq!(idx, n);
    let final_len = g.words >> k;
    let final_log = policy.final_log();
    assert_eq!(final_len, 1 << final_log);
    let lp = plan.levels.last().unwrap();
    let fold_point: Vec<F> = lp.stages.iter().map(|s| s.x).collect();
    let fold_basis = equality_table(&fold_point);
    assert_eq!(fold_basis.len(), lp.code.lanes());
    let mut vectors: Vec<(u8, Vec<(usize, F)>)> = Vec::new();
    for (t, &p) in lp.indices.iter().enumerate() {
        let mut v: Vec<(usize, F)> = fold_basis.iter().enumerate().map(|(l, &w)| (row_base[1][t] + l, w)).collect();
        v.extend(ctx.basis.at(final_log, F::from_bits(p as u128)).into_iter().enumerate().map(|(j, w)| (final_base + j, w)));
        vectors.push((1, v));
    }
    let last = lp.stages.last().unwrap();
    for (i, &(lo, hi)) in last_deep.iter().enumerate() {
        let mut v = vec![(lo, F::ONE + last.x), (hi, last.x)];
        assert_eq!(last.deep[i].len(), final_len);
        v.extend(last.deep[i].iter().enumerate().map(|(j, &w)| (final_base + j, w)));
        vectors.push((2, v));
    }
    assert_eq!(final_len * g.final_lanes, g.words);
    for block in g.pads.div_ceil(g.final_lanes)..g.first_block / g.final_lanes {
        vectors.push((3, vec![(final_base + block, F::ONE)]));
    }
    let counts = [1u8, 2, 3].map(|t| vectors.iter().filter(|v| v.0 == t).count());
    // exact: in the left kernel of V G
    let not_in_kernel = vectors
        .par_iter()
        .filter(|(_, v)| {
            let mut acc = vec![F::ZERO; g.pads];
            for &(i, c) in v {
                if c != F::ZERO {
                    for (a, &x) in acc.iter_mut().zip(&a_matrix[i]) {
                        *a += c * x;
                    }
                }
            }
            acc.iter().any(|&x| x != F::ZERO)
        })
        .count();
    // (1), (2) on a random vector of F^N; (3) on a random element of the message space
    let none: [Vec<usize>; 2] = Default::default();
    let m_any: Vec<F> = (0..g.words).map(|_| random_field(rng)).collect();
    let (v_any, _) = disclose(plan, ctx.basis, &m_any, &none);
    let r: Vec<F> = (0..g.pads).map(|_| random_field(rng)).collect();
    let d: Vec<F> = (0..g.words - g.start).map(|_| random_field(rng)).collect();
    let (v_msg, _) = disclose(plan, ctx.basis, &build(g, ctx.mixer, &r, Some(&d)), &none);
    let apply = |v: &[(usize, F)], values: &[F]| v.iter().fold(F::ZERO, |s, &(i, c)| s + c * values[i]);
    let bad_any = vectors.iter().filter(|(t, v)| *t != 3 && apply(v, &v_any) != F::ZERO).count();
    let bad_msg = vectors.iter().filter(|(_, v)| apply(v, &v_msg) != F::ZERO).count();
    let zero_on_fn = vectors.iter().filter(|(t, v)| *t == 3 && apply(v, &v_any) == F::ZERO).count();
    let dense: Vec<Vec<F>> = vectors
        .iter()
        .map(|(_, v)| {
            let mut row = vec![F::ZERO; n];
            for &(i, c) in v {
                row[i] += c;
            }
            row
        })
        .collect();
    let rank = if dense.is_empty() { 0 } else { echelon(dense, n).pivots.len() };
    println!(
        "STRUCT trial={trial} variant={variant}: structural identities lane={} deep={} zero_block={} (total {}): not in left kernel of VG {not_in_kernel}; nonzero on a random vector of F^N (types 1,2) {bad_any}; nonzero on a random message of the message space {bad_msg}; type-3 vectors vanishing on a random vector of F^N {zero_on_fn}; rank {rank}; k={} so k - rank - 1 = {} (0 means: left kernel = structural identities + the claim relation)",
        counts[0], counts[1], counts[2], vectors.len(), kdim, kdim as isize - rank as isize - 1
    );
    (rank, not_in_kernel + bad_any + bad_msg + zero_on_fn)
}

/// The cheaper certificate (`fast=1`), for transcripts in general position.
///  (i) the structural identities are in the left kernel of V G (exact, on all pad columns), rank r_s;
///  (ii) echelon form of [ (V G) restricted to a column subset | V iota d_1..d_4 ] with d_i random in q^perp:
///       a_C pivots among the pad columns (so rank(V G) >= a_C, exactly) and `dirs` pivots among the four
///       data columns (a pivot there is an exact leak certificate).
/// If a_C = n - r_s - 1 then the left kernel of V G is the structural identities plus at most one more
/// direction (exact); that direction is the claim relation (completeness of the verifier's final check).
/// `dirs = 0` then says that it annihilates four random claim-preserving data directions.
#[allow(clippy::too_many_arguments)]
fn fast_check(ctx: &Ctx<'_>, plan: &Plan, policy: &Policy, check: (&[F], &[F]), rng: &mut crate::suite::Reader, trial: u64, variant: &str, qname: &str, seed: u64, clock: Instant) {
    let g = ctx.geo;
    let dirs = data_directions(ctx.q, 4, rng);
    let tables = fold_tables(plan);
    let list = specs(plan, g.words);
    let n = list.len();
    let full: Vec<Vec<F>> = list
        .par_iter()
        .enumerate()
        .map(|(i, spec)| {
            let w = functional(spec, &tables, ctx.basis, g.words);
            assert!(dot(&w, check.0) == check.1[i], "functional {i} does not reproduce the proof");
            restrict(&w, g, ctx.mixer, &dirs)
        })
        .collect();
    let a_matrix: Vec<Vec<F>> = full.iter().map(|row| row[..g.pads].to_vec()).collect();
    let (rs, violations) = structural(ctx, plan, &a_matrix, n, 0, policy, rng, trial, variant);
    let order: Vec<usize> = (0..g.pads).map(|j| (j * 1657 + 911) % g.pads).collect();
    let want = n - rs - 1;
    let mut take = (want + 64).min(g.pads);
    let (a_c, leak_dirs, used) = loop {
        let mut inc = Inc::new(take + dirs.len());
        let mut leak_dirs = 0;
        for part in full.chunks(64) {
            let batch: Vec<Vec<F>> = part.iter().map(|row| order[..take].iter().map(|&c| row[c]).chain(row[g.pads..].iter().copied()).collect()).collect();
            leak_dirs += inc.insert(batch).iter().filter(|&&c| c >= take).count();
        }
        let a_c = inc.rows.len() - leak_dirs;
        if a_c >= want || take == g.pads {
            break (a_c, leak_dirs, take);
        }
        take = g.pads;
    };
    println!(
        "FAST N=2^{} data={} pads={} q={} seed={} trial={} variant={} view_count={} n={} structural_rank={} struct_violations={} a_lower={} (on {} pad columns) expected_a={} kernel_beyond_structural<={} dir_pivots={} t={:.1}s",
        policy.packed_log, g.words - g.start, g.pads, qname, seed, trial, variant, policy.view_count(), n, rs, violations, a_c, used, want,
        n as isize - rs as isize - a_c as isize, leak_dirs, clock.elapsed().as_secs_f64()
    );
}
