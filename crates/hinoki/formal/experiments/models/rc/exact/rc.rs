//! rc-exact: the prover-side check of the rank condition (CV), decided from public data.
//!
//! Child of `experiment3.rs`. Own code: the tensor row model (`Model`), the eliminations
//! (`Fwd`: compact forward echelon with multipliers, exact left kernel; `Rref`: streaming
//! reduced echelon, rank form with exact or randomised handling of dependent rows), the
//! data-part computation through the 8 tensor levels, and the structured variant for the
//! private reserve (`reserve_reduce`).  Reference used for cross-checks only: the harness's
//! `specs` / `functional` / `restrict` / `echelon` / `disclose` and the real prover.
#![allow(clippy::needless_range_loop)]

use super::*;
use std::time::Instant;

// ---------------------------------------------------------------------------------------
// The row model: every view row is  w[i * 2^k + t] = u[i] * E_k[t]
// ---------------------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum UK<'a> {
    Dense(&'a [F]),
    Deep { row: &'a [F], half: usize },
    Coef { w: &'a [F], which: usize },
    Unit(usize),
    Lane { at: usize, lanes: usize, lane: usize },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Bind,
    Deep,
    Coef,
    Pin,
    Final,
    Row0,
    Row1,
}

struct Row<'a> {
    k: usize,
    u: UK<'a>,
    kind: Kind,
    /// Final word of a block inside [pads, first_block): zero on the pads and on the data.
    zero: bool,
    /// Level/fold bookkeeping for the known identities.
    tag: (usize, usize),
}

pub(crate) struct Model<'a> {
    g: &'a Geo,
    rows: Vec<Row<'a>>,
    ats: Vec<Vec<F>>,
    /// E_k[t], k = 0..=folds.
    e: Vec<Vec<F>>,
    /// Per mixed position (pos - first_block): pad index and scale.
    pad_of: Vec<u32>,
    scale_of: Vec<F>,
    /// scale * E_k[pos mod 2^k], per k, per mixed position.
    se: Vec<Vec<F>>,
    kmax: usize,
}

impl<'a> Model<'a> {
    pub(crate) fn new(g: &'a Geo, mixer: &Mixer, plan: &'a Plan, basis: &NovelBasis) -> Self {
        // Fold tables from the crate's `interpolate` (coefficients of lo and hi).
        let mut e = vec![vec![F::ONE]];
        for stage in plan.levels.iter().flat_map(|l| &l.stages) {
            let lo = interpolate(F::ONE, F::ZERO, stage.x);
            let hi = interpolate(F::ZERO, F::ONE, stage.x);
            let last = e.last().unwrap();
            let mut next: Vec<F> = last.iter().map(|&v| v * lo).collect();
            next.extend(last.iter().map(|&v| v * hi));
            e.push(next);
        }
        let kmax = e.len() - 1;
        let mixed = g.words - g.first_block;
        let mut pad_of = vec![u32::MAX; mixed];
        let mut scale_of = vec![F::ZERO; mixed];
        for &(pos, pad, scale) in mixer {
            assert!(pos >= g.first_block && pad < g.pads);
            assert!(pad_of[pos - g.first_block] == u32::MAX);
            pad_of[pos - g.first_block] = pad as u32;
            scale_of[pos - g.first_block] = scale;
        }
        assert!(pad_of.iter().all(|&p| p != u32::MAX), "every word at or above first_block is mixed");
        let se = (0..=kmax)
            .map(|k| {
                let mask = (1usize << k) - 1;
                (0..mixed).map(|i| scale_of[i] * e[k][(g.first_block + i) & mask]).collect()
            })
            .collect();
        let mut rows = Vec::new();
        let mut ats: Vec<Vec<F>> = Vec::new();
        for r in &plan.binding {
            rows.push(Row { k: 0, u: UK::Dense(r), kind: Kind::Bind, zero: false, tag: (0, 0) });
        }
        let mut k = 0;
        for (level, lp) in plan.levels.iter().enumerate() {
            let k_start = k;
            for (fold, stage) in lp.stages.iter().enumerate() {
                for row in &stage.deep {
                    for half in 0..2 {
                        rows.push(Row { k, u: UK::Deep { row, half }, kind: Kind::Deep, zero: false, tag: (level, fold) });
                    }
                }
                for which in 0..2 {
                    rows.push(Row { k, u: UK::Coef { w: &stage.weights, which }, kind: Kind::Coef, zero: false, tag: (level, fold) });
                }
                k += 1;
            }
            if lp.is_final {
                assert_eq!(k, kmax);
                assert_eq!(1usize << k, g.final_lanes);
                for word in 0..g.words >> k {
                    let lo = word << k;
                    let zero = lo >= g.pads && lo < g.first_block;
                    rows.push(Row { k, u: UK::Unit(word), kind: Kind::Final, zero, tag: (level, 0) });
                }
            } else {
                for row in &lp.pins {
                    rows.push(Row { k, u: UK::Dense(row), kind: Kind::Pin, zero: false, tag: (level, 0) });
                }
            }
            let lanes = lp.code.lanes();
            let log = lp.code.message_log - lp.code.lanes_log;
            assert_eq!(1usize << lp.code.message_log, g.words >> k_start);
            for &p in &lp.indices {
                let at = ats.len();
                ats.push(basis.at(log, F::from_bits(p as u128)));
                for lane in 0..lanes {
                    let kind = if level == 0 { Kind::Row0 } else { Kind::Row1 };
                    rows.push(Row { k: k_start, u: UK::Lane { at, lanes, lane }, kind, zero: false, tag: (level, p) });
                }
            }
        }
        Model { g, rows, ats, e, pad_of, scale_of, se, kmax }
    }

    /// Nonzero-structure entries (i, u[i]) with lo <= i < hi.
    #[inline]
    fn for_u(&self, row: &Row<'_>, lo: usize, hi: usize, mut f: impl FnMut(usize, F)) {
        match row.u {
            UK::Dense(r) => {
                for i in lo..hi {
                    f(i, r[i]);
                }
            }
            UK::Deep { row, half } => {
                let mut i = lo + ((lo ^ half) & 1);
                while i < hi {
                    f(i, row[i >> 1]);
                    i += 2;
                }
            }
            UK::Coef { w, which } => {
                if which == 0 {
                    let mut i = lo + (lo & 1);
                    while i < hi {
                        f(i, w[i]);
                        i += 2;
                    }
                } else {
                    for i in lo..hi {
                        f(i, w[i & !1] + w[i | 1]);
                    }
                }
            }
            UK::Unit(word) => {
                if lo <= word && word < hi {
                    f(word, F::ONE);
                }
            }
            UK::Lane { at, lanes, lane } => {
                let a = &self.ats[at];
                let mut j = lo.saturating_sub(lane).div_ceil(lanes);
                loop {
                    let i = j * lanes + lane;
                    if i >= hi {
                        break;
                    }
                    f(i, a[j]);
                    j += 1;
                }
            }
        }
    }

    /// The row of V G: restriction of the functional to the pad columns through the mixer.
    fn row_pads(&self, row: &Row<'_>, out: &mut [F]) {
        let g = self.g;
        out.fill(F::ZERO);
        let k = row.k;
        let size = 1usize << k;
        let e = &self.e[k];
        let se = &self.se[k];
        self.for_u(row, 0, g.pads >> k, |i, val| {
            if val != F::ZERO {
                let base = i << k;
                for t in 0..size {
                    out[base + t] += val * e[t];
                }
            }
        });
        self.for_u(row, g.first_block >> k, g.words >> k, |i, val| {
            if val != F::ZERO {
                let base = (i << k) - g.first_block;
                for t in 0..size {
                    out[self.pad_of[base + t] as usize] += val * se[base + t];
                }
            }
        });
    }

    /// The whole functional over the message words (used by validation only).
    fn row_full(&self, row: &Row<'_>) -> Vec<F> {
        let mut w = vec![F::ZERO; self.g.words];
        let k = row.k;
        self.for_u(row, 0, self.g.words >> k, |i, val| {
            for t in 0..1usize << k {
                w[(i << k) + t] = val * self.e[k][t];
            }
        });
        w
    }
}

/// A combination of view rows, kept as its coefficients on the tensor generators:
/// sum_r c_r w_r = sum_k (U_k (x) E_k).  2 N field elements in all.
struct Comb {
    u: Vec<Vec<F>>,
    used: Vec<bool>,
}

impl Comb {
    fn new(m: &Model<'_>) -> Self {
        Comb { u: (0..=m.kmax).map(|k| vec![F::ZERO; m.g.words >> k]).collect(), used: vec![false; m.kmax + 1] }
    }
    fn clear(&mut self) {
        for (u, used) in self.u.iter_mut().zip(&mut self.used) {
            if *used {
                u.fill(F::ZERO);
                *used = false;
            }
        }
    }
    fn add(&mut self, m: &Model<'_>, c: F, row: &Row<'_>) {
        let k = row.k;
        self.used[k] = true;
        let u = &mut self.u[k];
        m.for_u(row, 0, m.g.words >> k, |i, val| u[i] += c * val);
    }
    /// The functional on the words [lo, hi).
    fn expand(&self, m: &Model<'_>, lo: usize, hi: usize) -> Vec<F> {
        let ks: Vec<usize> = (0..=m.kmax).filter(|&k| self.used[k]).collect();
        (lo..hi)
            .into_par_iter()
            .map(|idx| {
                let mut s = ProductSum::default();
                for &k in &ks {
                    s.add(self.u[k][idx >> k], m.e[k][idx & ((1 << k) - 1)]);
                }
                s.sum()
            })
            .collect()
    }
    /// (pad part c V G, data part c V iota).
    fn parts(&self, m: &Model<'_>) -> (Vec<F>, Vec<F>) {
        let g = m.g;
        let mut pads = self.expand(m, 0, g.pads);
        let mixed = self.expand(m, g.first_block, g.words);
        for (i, &w) in mixed.iter().enumerate() {
            if w != F::ZERO {
                pads[m.pad_of[i] as usize] += m.scale_of[i] * w;
            }
        }
        (pads, mixed[g.start - g.first_block..].to_vec())
    }
}

/// Is `d` in F q?  (For q = 0: is d = 0.)
fn in_span(d: &[F], q: &[F]) -> bool {
    match q.iter().position(|&v| v != F::ZERO) {
        None => d.iter().all(|&v| v == F::ZERO),
        Some(p) => {
            let lam = d[p] * q[p].inverse();
            d.iter().zip(q).all(|(&a, &b)| a == lam * b)
        }
    }
}

// ---------------------------------------------------------------------------------------
// Lazy accumulation  v[t] += sum_j x_j R_j[t]
// ---------------------------------------------------------------------------------------

const CHUNK: usize = 256;

/// Own carry-less kernels (x86-64 PCLMULQDQ): the three 128-bit parts of sum_j x_j b_j are
/// accumulated unreduced and reduced once.  `selftest` compares them with the crate's field.
#[allow(unsafe_code)]
mod fast {
    use super::F;
    use core::arch::x86_64::*;

    #[inline(always)]
    fn to(v: F) -> __m128i {
        let b = v.bits();
        // SAFETY: plain SSE2 value construction.
        unsafe { _mm_set_epi64x((b >> 64) as i64, b as i64) }
    }
    #[inline(always)]
    fn from(v: __m128i) -> u128 {
        // SAFETY: __m128i and u128 have the same size; every bit pattern is valid.
        unsafe { core::mem::transmute(v) }
    }
    /// low + mid X^64 + high X^128 modulo X^128 + X^7 + X^2 + X + 1.
    #[inline(always)]
    fn reduce(lo: u128, mid: u128, hi: u128) -> F {
        let low = lo ^ (mid << 64);
        let high = hi ^ (mid >> 64);
        let spill = (high >> 127) ^ (high >> 126) ^ (high >> 121);
        F::from_bits(low ^ high ^ (high << 1) ^ (high << 2) ^ (high << 7) ^ spill ^ (spill << 1) ^ (spill << 2) ^ (spill << 7))
    }
    #[derive(Clone, Copy)]
    pub(super) struct Acc {
        lo: __m128i,
        mid: __m128i,
        hi: __m128i,
    }
    impl Acc {
        #[inline(always)]
        pub(super) fn zero() -> Self {
            // SAFETY: SSE2.
            unsafe { Acc { lo: _mm_setzero_si128(), mid: _mm_setzero_si128(), hi: _mm_setzero_si128() } }
        }
        #[inline(always)]
        pub(super) fn sum(&self) -> F {
            reduce(from(self.lo), from(self.mid), from(self.hi))
        }
    }
    /// acc[t] += x * row[t].
    #[inline]
    pub(super) fn accumulate(acc: &mut [Acc], x: F, row: &[F]) {
        let a = to(x);
        // SAFETY: the build targets a CPU with PCLMULQDQ (target-cpu=native; checked by `selftest`).
        unsafe {
            for (s, &b) in acc.iter_mut().zip(row) {
                let b = to(b);
                s.lo = _mm_xor_si128(s.lo, _mm_clmulepi64_si128::<0x00>(a, b));
                s.hi = _mm_xor_si128(s.hi, _mm_clmulepi64_si128::<0x11>(a, b));
                s.mid = _mm_xor_si128(s.mid, _mm_xor_si128(_mm_clmulepi64_si128::<0x10>(a, b), _mm_clmulepi64_si128::<0x01>(a, b)));
            }
        }
    }
    /// dst[t] += x * row[t], reduced.
    #[inline]
    pub(super) fn axpy(dst: &mut [F], x: F, row: &[F]) {
        let a = to(x);
        // SAFETY: as above.
        unsafe {
            for (d, &b) in dst.iter_mut().zip(row) {
                let b = to(b);
                let lo = _mm_clmulepi64_si128::<0x00>(a, b);
                let hi = _mm_clmulepi64_si128::<0x11>(a, b);
                let mid = _mm_xor_si128(_mm_clmulepi64_si128::<0x10>(a, b), _mm_clmulepi64_si128::<0x01>(a, b));
                *d += reduce(from(lo), from(mid), from(hi));
            }
        }
    }
    /// sum_t a[t] b[t].
    #[inline]
    pub(super) fn dot(a: &[F], b: &[F]) -> F {
        // SAFETY: as above.
        unsafe {
            let (mut lo, mut mid, mut hi) = (_mm_setzero_si128(), _mm_setzero_si128(), _mm_setzero_si128());
            for (&x, &y) in a.iter().zip(b) {
                let (x, y) = (to(x), to(y));
                lo = _mm_xor_si128(lo, _mm_clmulepi64_si128::<0x00>(x, y));
                hi = _mm_xor_si128(hi, _mm_clmulepi64_si128::<0x11>(x, y));
                mid = _mm_xor_si128(mid, _mm_xor_si128(_mm_clmulepi64_si128::<0x10>(x, y), _mm_clmulepi64_si128::<0x01>(x, y)));
            }
            reduce(from(lo), from(mid), from(hi))
        }
    }
    pub(super) fn selftest(mut next: impl FnMut() -> F) {
        assert!(std::is_x86_feature_detected!("pclmulqdq"));
        for round in 0..2000 {
            let n = 1 + round % 7;
            let xs: Vec<F> = (0..n).map(|_| next()).collect();
            let ys: Vec<F> = (0..n).map(|_| next()).collect();
            let want = xs.iter().zip(&ys).fold(F::ZERO, |s, (&x, &y)| s + x * y);
            assert!(dot(&xs, &ys) == want, "fast dot differs from the crate's field");
            let mut d = vec![next()];
            let d0 = d[0];
            axpy(&mut d, xs[0], &ys[..1]);
            assert!(d[0] == d0 + xs[0] * ys[0], "fast axpy differs from the crate's field");
        }
        let top = F::from_bits(u128::MAX);
        assert!(dot(&[top], &[top]) == top * top);
    }
}

fn axpy_lazy(v: &mut [F], x: &[F], rows: &[Vec<F>]) {
    let active: Vec<usize> = (0..x.len()).filter(|&j| x[j] != F::ZERO).collect();
    if active.is_empty() {
        return;
    }
    v.par_chunks_mut(CHUNK).enumerate().for_each(|(ci, chunk)| {
        let c0 = ci * CHUNK;
        let mut acc: [fast::Acc; CHUNK] = core::array::from_fn(|_| fast::Acc::zero());
        for &j in &active {
            fast::accumulate(&mut acc[..chunk.len()], x[j], &rows[j][c0..c0 + chunk.len()]);
        }
        for (o, a) in chunk.iter_mut().zip(&acc) {
            *o += a.sum();
        }
    });
}

/// vs[b][t] += sum_j ms[b][j] rows[j][t], tiled so that a 128-column piece of a stored row is
/// applied to the whole batch while it is in the cache.  Returns the number of products.
fn tile(vs: &mut [Vec<F>], ms: &[Vec<F>], rows: &[Vec<F>]) -> u64 {
    const W: usize = 128;
    let b = vs.len();
    if b == 0 || rows.is_empty() {
        return 0;
    }
    let width = vs[0].len();
    let outs: Vec<(Vec<F>, u64)> = (0..width.div_ceil(W))
        .into_par_iter()
        .map(|ci| {
            let c0 = ci * W;
            let len = W.min(width - c0);
            let mut acc = vec![fast::Acc::zero(); b * len];
            let mut ops = 0u64;
            for (j, row) in rows.iter().enumerate() {
                let r = &row[c0..c0 + len];
                for bi in 0..b {
                    let x = ms[bi][j];
                    if x != F::ZERO {
                        fast::accumulate(&mut acc[bi * len..(bi + 1) * len], x, r);
                        ops += len as u64;
                    }
                }
            }
            (acc.iter().map(fast::Acc::sum).collect(), ops)
        })
        .collect();
    let mut total = 0;
    for (ci, (out, ops)) in outs.iter().enumerate() {
        let c0 = ci * W;
        let len = out.len() / b;
        for bi in 0..b {
            for (o, &a) in vs[bi][c0..c0 + len].iter_mut().zip(&out[bi * len..(bi + 1) * len]) {
                *o += a;
            }
        }
        total += ops;
    }
    total
}

fn compact(row: &mut Vec<F>, keep: &[bool]) {
    let mut i = 0;
    row.retain(|_| {
        i += 1;
        keep[i - 1]
    });
}

const BATCH: usize = 32;

// ---------------------------------------------------------------------------------------
// Fwd: compact forward echelon; exact left kernel
// ---------------------------------------------------------------------------------------

pub(crate) struct Fwd {
    cols: usize,
    /// Current non-pivot columns (original indices), in storage order.
    free: Vec<u32>,
    /// Pivot rows, normalised, on the columns of `free`.
    u: Vec<Vec<F>>,
    piv_col: Vec<usize>,
    piv_row: Vec<usize>,
    inv: Vec<F>,
    /// t[j2][j] = (pivot row j)[piv_col[j2]], j < j2.
    t: Vec<Vec<F>>,
    /// Multipliers of the pivot rows (kept when `track`).
    l: Vec<Vec<F>>,
    track: bool,
    /// Dependent rows: (row id, multipliers).
    dep: Vec<(usize, Vec<F>)>,
    pending: Vec<(usize, Vec<F>)>,
    lazy_ops: u64,
    full_ops: u64,
    peak_elems: usize,
}

impl Fwd {
    pub(crate) fn new(cols: usize, track: bool) -> Self {
        Fwd {
            cols,
            free: (0..cols as u32).collect(),
            u: Vec::new(),
            piv_col: Vec::new(),
            piv_row: Vec::new(),
            inv: Vec::new(),
            t: Vec::new(),
            l: Vec::new(),
            track,
            dep: Vec::new(),
            pending: Vec::new(),
            lazy_ops: 0,
            full_ops: 0,
            peak_elems: 0,
        }
    }

    fn elems(&self) -> usize {
        self.u.len() * self.free.len() + self.t.iter().map(Vec::len).sum::<usize>() + self.l.iter().map(Vec::len).sum::<usize>()
    }

    pub(crate) fn push(&mut self, id: usize, v: &[F]) {
        assert_eq!(v.len(), self.cols);
        self.pending.push((id, v.to_vec()));
        if self.pending.len() == BATCH {
            self.flush();
        }
    }

    pub(crate) fn flush(&mut self) {
        let pending = std::mem::take(&mut self.pending);
        let b = pending.len();
        if b == 0 {
            return;
        }
        let rho = self.u.len();
        self.peak_elems = self.peak_elems.max(self.elems());
        // Multipliers against the stored pivots: m_j = v[c_j] + sum_{j' < j} m_j' U_j'[c_j].
        let mut ms: Vec<Vec<F>> = (0..b).map(|_| Vec::with_capacity(rho + b)).collect();
        for j in 0..rho {
            let tj = &self.t[j];
            let c = self.piv_col[j];
            for (m, (_, v)) in ms.iter_mut().zip(&pending) {
                let s = fast::dot(m, tj);
                m.push(v[c] + s);
            }
        }
        self.lazy_ops += (b * rho * rho / 2) as u64;
        let mut vs: Vec<Vec<F>> = pending.iter().map(|(_, v)| self.free.iter().map(|&c| v[c as usize]).collect()).collect();
        self.lazy_ops += tile(&mut vs, &ms, &self.u);
        // Inside the batch, one row after the other.
        let mut newp: Vec<(usize, usize)> = Vec::new();
        let mut keep = vec![true; self.free.len()];
        for bi in 0..b {
            let (head, tail) = vs.split_at_mut(bi);
            let cur = &mut tail[0];
            for &(pb, f) in &newp {
                let c = cur[f];
                ms[bi].push(c);
                if c != F::ZERO {
                    fast::axpy(cur, c, &head[pb]);
                    self.full_ops += cur.len() as u64;
                }
            }
            let id = pending[bi].0;
            let Some(f) = cur.iter().position(|&x| x != F::ZERO) else {
                self.dep.push((id, std::mem::take(&mut ms[bi])));
                continue;
            };
            let inv = cur[f].inverse();
            for x in cur.iter_mut() {
                *x *= inv;
            }
            let mut trow: Vec<F> = self.u.iter().map(|r| r[f]).collect();
            trow.extend(newp.iter().map(|&(pb, _)| head[pb][f]));
            self.t.push(trow);
            self.piv_col.push(self.free[f] as usize);
            self.piv_row.push(id);
            self.inv.push(inv);
            if self.track {
                self.l.push(std::mem::take(&mut ms[bi]));
            }
            keep[f] = false;
            newp.push((bi, f));
        }
        // Drop the new pivot columns from the storage.
        if !newp.is_empty() {
            self.u.par_iter_mut().for_each(|r| compact(r, &keep));
            for &(bi, _) in &newp {
                let mut r = std::mem::take(&mut vs[bi]);
                compact(&mut r, &keep);
                self.u.push(r);
            }
            let mut i = 0;
            self.free.retain(|_| {
                i += 1;
                keep[i - 1]
            });
        }
        self.peak_elems = self.peak_elems.max(self.elems());
    }

    pub(crate) fn rank(&self) -> usize {
        self.u.len()
    }

    /// A basis of the left kernel, as sparse coefficient lists over row ids.
    pub(crate) fn kernel(&self) -> Vec<Vec<(usize, F)>> {
        assert!(self.track && self.pending.is_empty());
        self.dep
            .iter()
            .map(|(id, m)| {
                // 0 = A_id + sum_j m_j U_j ;  U_j = inv_j (A_{row j} + sum_{j' < j} l_j[j'] U_j').
                let mut gco = m.clone();
                let mut out = vec![(*id, F::ONE)];
                for j in (0..gco.len()).rev() {
                    if gco[j] == F::ZERO {
                        continue;
                    }
                    let y = gco[j] * self.inv[j];
                    out.push((self.piv_row[j], y));
                    fast::axpy(&mut gco[..j], y, &self.l[j]);
                }
                out
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------------------
// Rref: streaming reduced echelon form; pivot rows stored on the non-pivot columns only
// ---------------------------------------------------------------------------------------

pub(crate) struct Rref {
    cols: usize,
    free: Vec<u32>,
    rows: Vec<Vec<F>>,
    piv_col: Vec<usize>,
    ext: Vec<Vec<F>>,
    /// Dependent rows: (row id, residual on the extra columns).
    dep: Vec<(usize, Vec<F>)>,
    pending: Vec<(usize, Vec<F>, Vec<F>)>,
    lazy_ops: u64,
    full_ops: u64,
    peak_elems: usize,
}

impl Rref {
    pub(crate) fn new(cols: usize) -> Self {
        Rref { cols, free: (0..cols as u32).collect(), rows: Vec::new(), piv_col: Vec::new(), ext: Vec::new(), dep: Vec::new(), pending: Vec::new(), lazy_ops: 0, full_ops: 0, peak_elems: 0 }
    }

    pub(crate) fn push(&mut self, id: usize, v: &[F], ext: &[F]) {
        assert_eq!(v.len(), self.cols);
        self.pending.push((id, v.to_vec(), ext.to_vec()));
        if self.pending.len() == BATCH {
            self.flush();
        }
    }

    pub(crate) fn flush(&mut self) {
        let pending = std::mem::take(&mut self.pending);
        let b = pending.len();
        if b == 0 {
            return;
        }
        self.peak_elems = self.peak_elems.max(self.rows.len() * self.free.len());
        let ms: Vec<Vec<F>> = pending.iter().map(|(_, v, _)| self.piv_col.iter().map(|&c| v[c]).collect()).collect();
        let mut vs: Vec<Vec<F>> = pending.iter().map(|(_, v, _)| self.free.iter().map(|&c| v[c as usize]).collect()).collect();
        let mut es: Vec<Vec<F>> = pending
            .iter()
            .zip(&ms)
            .map(|((_, _, e), m)| {
                let mut e = e.clone();
                for (xj, ej) in m.iter().zip(&self.ext) {
                    for (a, &bb) in e.iter_mut().zip(ej) {
                        *a += *xj * bb;
                    }
                }
                e
            })
            .collect();
        self.lazy_ops += tile(&mut vs, &ms, &self.rows);
        // Forward inside the batch.
        let mut newp: Vec<(usize, usize)> = Vec::new();
        for bi in 0..b {
            let (head, tail) = vs.split_at_mut(bi);
            let (ehead, etail) = es.split_at_mut(bi);
            let cur = &mut tail[0];
            let ecur = &mut etail[0];
            for &(pb, f) in &newp {
                let c = cur[f];
                if c != F::ZERO {
                    fast::axpy(cur, c, &head[pb]);
                    for (a, &bb) in ecur.iter_mut().zip(&ehead[pb]) {
                        *a += c * bb;
                    }
                    self.full_ops += cur.len() as u64;
                }
            }
            let Some(f) = cur.iter().position(|&x| x != F::ZERO) else {
                self.dep.push((pending[bi].0, ecur.clone()));
                continue;
            };
            let inv = cur[f].inverse();
            for x in cur.iter_mut() {
                *x *= inv;
            }
            for x in ecur.iter_mut() {
                *x *= inv;
            }
            newp.push((bi, f));
        }
        if newp.is_empty() {
            return;
        }
        // Backward inside the batch: the new rows become reduced among themselves.
        for i in (1..newp.len()).rev() {
            let (bi, f) = newp[i];
            let (head, tail) = vs.split_at_mut(bi);
            let (ehead, etail) = es.split_at_mut(bi);
            for &(pb, _) in &newp[..i] {
                let c = head[pb][f];
                if c != F::ZERO {
                    fast::axpy(&mut head[pb], c, &tail[0]);
                    for (a, &bb) in ehead[pb].iter_mut().zip(&etail[0]) {
                        *a += c * bb;
                    }
                    self.full_ops += tail[0].len() as u64;
                }
            }
        }
        // Clear the new pivot columns in the stored rows, drop those columns everywhere.
        let mut keep = vec![true; self.free.len()];
        for &(_, f) in &newp {
            keep[f] = false;
        }
        let news: Vec<&Vec<F>> = newp.iter().map(|&(bi, _)| &vs[bi]).collect();
        let enews: Vec<&Vec<F>> = newp.iter().map(|&(bi, _)| &es[bi]).collect();
        let width = self.free.len();
        let ops: u64 = self
            .rows
            .par_iter_mut()
            .zip(self.ext.par_iter_mut())
            .map(|(r, re)| {
                let cs: Vec<F> = newp.iter().map(|&(_, f)| r[f]).collect();
                let mut ops = 0;
                for c0 in (0..width).step_by(CHUNK) {
                    let len = CHUNK.min(width - c0);
                    let mut acc: [fast::Acc; CHUNK] = core::array::from_fn(|_| fast::Acc::zero());
                    for (c, n) in cs.iter().zip(&news) {
                        if *c != F::ZERO {
                            fast::accumulate(&mut acc[..len], *c, &n[c0..c0 + len]);
                            ops += len as u64;
                        }
                    }
                    for (o, a) in r[c0..c0 + len].iter_mut().zip(&acc) {
                        *o += a.sum();
                    }
                }
                for (c, n) in cs.iter().zip(&enews) {
                    for (a, &bb) in re.iter_mut().zip(n.iter()) {
                        *a += *c * bb;
                    }
                }
                compact(r, &keep);
                ops
            })
            .sum();
        self.lazy_ops += ops;
        for &(bi, f) in &newp {
            self.piv_col.push(self.free[f] as usize);
            let mut r = std::mem::take(&mut vs[bi]);
            compact(&mut r, &keep);
            self.rows.push(r);
            self.ext.push(std::mem::take(&mut es[bi]));
        }
        let mut i = 0;
        self.free.retain(|_| {
            i += 1;
            keep[i - 1]
        });
        self.peak_elems = self.peak_elems.max(self.rows.len() * self.free.len());
    }

    pub(crate) fn rank(&self) -> usize {
        self.rows.len()
    }
}

// ---------------------------------------------------------------------------------------
// The checks
// ---------------------------------------------------------------------------------------

#[derive(Debug, Clone, Default)]
pub(crate) struct Verdict {
    pub accept: bool,
    pub n: usize,
    pub zero_rows: usize,
    pub rank: usize,
    pub kernel: usize,
    /// Kernel basis vectors whose data part is not in F q.
    pub bad: usize,
    /// dim(span of the data parts + F q) - dim(F q); computed only when bad > 0.
    pub leak_dim: usize,
    pub t_rows: f64,
    pub t_elim: f64,
    pub t_kernel: f64,
    pub lazy_ops: u64,
    pub full_ops: u64,
    pub peak_bytes: usize,
}

fn order(m: &Model<'_>) -> Vec<usize> {
    // Sparse rows first: final words, level-1 rows, level-0 rows, then the dense rows.
    let rank_of = |k: Kind| match k {
        Kind::Final => 0,
        Kind::Row1 => 1,
        Kind::Row0 => 2,
        Kind::Pin => 3,
        Kind::Bind => 4,
        Kind::Deep => 5,
        Kind::Coef => 6,
    };
    let mut idx: Vec<usize> = (0..m.rows.len()).filter(|&i| !m.rows[i].zero).collect();
    idx.sort_by_key(|&i| (rank_of(m.rows[i].kind), i));
    idx
}

/// Rank of a small list of vectors (rows are consumed).
fn rank_of_rows(mut rows: Vec<Vec<F>>) -> usize {
    let mut rank = 0;
    let cols = rows.first().map_or(0, Vec::len);
    let mut c = 0;
    while rank < rows.len() && c < cols {
        if let Some(p) = (rank..rows.len()).find(|&i| rows[i][c] != F::ZERO) {
            rows.swap(rank, p);
            let inv = rows[rank][c].inverse();
            let (head, tail) = rows.split_at_mut(rank + 1);
            let pr = &head[rank];
            tail.par_iter_mut().for_each(|r| {
                let f = r[c] * inv;
                if f != F::ZERO {
                    for (a, &b) in r[c..].iter_mut().zip(&pr[c..]) {
                        *a += f * b;
                    }
                }
            });
            rank += 1;
        }
        c += 1;
    }
    rank
}

/// Algorithm E (exact): left kernel of V G on all non-zero rows, data part of every kernel
/// basis vector, membership in F q.  No inherited statement is used.
pub(crate) fn check_exact(m: &Model<'_>, q: &[F], selfcheck: bool) -> Verdict {
    let g = m.g;
    let idx = order(m);
    let mut v = Verdict { n: m.rows.len(), zero_rows: m.rows.len() - idx.len(), ..Default::default() };
    let mut fwd = Fwd::new(g.pads, true);
    let mut buf = vec![F::ZERO; g.pads];
    let (mut t_rows, mut t_elim) = (0.0, 0.0);
    for &i in &idx {
        let c = Instant::now();
        m.row_pads(&m.rows[i], &mut buf);
        t_rows += c.elapsed().as_secs_f64();
        let c = Instant::now();
        fwd.push(i, &buf);
        t_elim += c.elapsed().as_secs_f64();
    }
    let c = Instant::now();
    fwd.flush();
    t_elim += c.elapsed().as_secs_f64();
    v.t_rows = t_rows;
    v.t_elim = t_elim;
    v.rank = fwd.rank();
    v.full_ops = fwd.full_ops;
    v.lazy_ops = fwd.lazy_ops;
    v.peak_bytes = fwd.peak_elems * 16;
    let clock = Instant::now();
    let kernel = fwd.kernel();
    v.kernel = kernel.len();
    let mut comb = Comb::new(m);
    let mut bad_parts = Vec::new();
    for c in &kernel {
        comb.clear();
        for &(i, a) in c {
            comb.add(m, a, &m.rows[i]);
        }
        let (pads, data) = comb.parts(m);
        if selfcheck {
            assert!(pads.iter().all(|&x| x == F::ZERO), "kernel vector does not cancel the pads");
        }
        if !in_span(&data, q) {
            v.bad += 1;
            bad_parts.push(data);
        }
    }
    if v.bad > 0 {
        let base = usize::from(q.iter().any(|&x| x != F::ZERO));
        bad_parts.push(q.to_vec());
        v.leak_dim = rank_of_rows(bad_parts) - base;
    }
    v.t_kernel = clock.elapsed().as_secs_f64();
    v.accept = v.bad == 0;
    v
}

/// Which rows the rank form removes: one row per known identity (reconstructed lane of each
/// level-1 row; for each DEEP point of the last fold the half with nonzero coefficient; the
/// constant coefficient of the last fold for the claim relation).
fn leading_rows(m: &Model<'_>, plan: &Plan) -> Vec<bool> {
    let mut lead = vec![false; m.rows.len()];
    let last = plan.levels.len() - 1;
    let lp = &plan.levels[last];
    let fold_point: Vec<F> = lp.stages.iter().map(|s| s.x).collect();
    let fold_basis = equality_table(&fold_point);
    let omitted = fold_basis.iter().position(|&w| w != F::ZERO).unwrap();
    let last_fold = lp.stages.len() - 1;
    let x = lp.stages[last_fold].x;
    // interpolate(e0, e1, x) = (1 + x) e0 + x e1: drop e1 unless x = 0.
    let drop_half = usize::from(x != F::ZERO);
    let mut first_coef = true;
    for (i, r) in m.rows.iter().enumerate() {
        match (r.kind, r.u) {
            (Kind::Row1, UK::Lane { lane, .. }) if lane == omitted => lead[i] = true,
            (Kind::Deep, UK::Deep { half, .. }) if r.tag == (last, last_fold) && half == drop_half => lead[i] = true,
            (Kind::Coef, UK::Coef { which: 0, .. }) if r.tag == (last, last_fold) && first_coef => {
                lead[i] = true;
                first_coef = false;
            }
            _ => {}
        }
    }
    lead
}

/// Algorithm R (rank form, streaming): the rows minus the zero rows and minus one leading row
/// per known identity.  Accept iff these rows are independent on the pads (`dir` empty), or
/// iff every dependent row has zero residual on the extra data-direction column(s).
pub(crate) fn check_rank(m: &Model<'_>, plan: &Plan, cols: Option<&[usize]>, dir: Option<&[Vec<F>]>) -> (Verdict, Vec<usize>, usize) {
    let g = m.g;
    let lead = leading_rows(m, plan);
    let idx: Vec<usize> = order(m).into_iter().filter(|&i| !lead[i]).collect();
    let ncols = cols.map_or(g.pads, <[usize]>::len);
    let mut v = Verdict { n: m.rows.len(), zero_rows: m.rows.iter().filter(|r| r.zero).count(), ..Default::default() };
    let mut rr = Rref::new(ncols);
    let mut buf = vec![F::ZERO; g.pads];
    let mut sub = vec![F::ZERO; ncols];
    let (mut t_rows, mut t_elim) = (0.0, 0.0);
    for &i in &idx {
        let c = Instant::now();
        m.row_pads(&m.rows[i], &mut buf);
        let ext: Vec<F> = dir.map_or(Vec::new(), |d| d.iter().map(|col| col[i]).collect());
        let row: &[F] = match cols {
            Some(cs) => {
                for (o, &c) in sub.iter_mut().zip(cs) {
                    *o = buf[c];
                }
                &sub
            }
            None => &buf,
        };
        t_rows += c.elapsed().as_secs_f64();
        let c = Instant::now();
        rr.push(i, row, &ext);
        t_elim += c.elapsed().as_secs_f64();
    }
    let c = Instant::now();
    rr.flush();
    t_elim += c.elapsed().as_secs_f64();
    v.t_rows = t_rows;
    v.t_elim = t_elim;
    v.rank = rr.rank();
    v.kernel = rr.dep.len();
    v.bad = rr.dep.iter().filter(|(_, e)| e.iter().any(|&x| x != F::ZERO)).count();
    v.lazy_ops = rr.lazy_ops;
    v.full_ops = rr.full_ops;
    v.peak_bytes = rr.peak_elems * 16;
    v.accept = if dir.is_some() && cols.is_none() { v.bad == 0 } else { rr.dep.is_empty() };
    let deps = rr.dep.iter().map(|d| d.0).collect();
    (v, deps, idx.len())
}

// ---------------------------------------------------------------------------------------
// Reference (harness functions) and validation
// ---------------------------------------------------------------------------------------

/// The harness's own matrix and elimination: (pad rank, leak on 4 random directions).
fn reference(env: &Env<'_>, mixer: &Mixer) -> (usize, usize) {
    let g = env.geo;
    let tables = fold_tables(env.plan);
    let list = specs(env.plan, g.words);
    let matrix: Vec<Vec<F>> = list.par_iter().map(|spec| restrict(&functional(spec, &tables, env.basis, g.words), g, mixer, env.dprime)).collect();
    let ech = echelon(matrix, g.pads + DIRECTIONS);
    (ech.pivots.iter().filter(|&&c| c < g.pads).count(), ech.pivots.iter().filter(|&&c| c >= g.pads).count())
}

/// Entry-by-entry comparison of the tensor model with the harness functionals.
fn validate(m: &Model<'_>, env: &Env<'_>, mixer: &Mixer, every: usize) -> (usize, usize) {
    let g = env.geo;
    let tables = fold_tables(env.plan);
    let list = specs(env.plan, g.words);
    assert_eq!(list.len(), m.rows.len());
    let none: [Vec<F>; 0] = [];
    let mut entries = 0;
    let mut mismatches = 0;
    let mut buf = vec![F::ZERO; g.pads];
    for (i, spec) in list.iter().enumerate() {
        if i % every != 0 {
            continue;
        }
        let w = functional(spec, &tables, env.basis, g.words);
        let mine = m.row_full(&m.rows[i]);
        mismatches += w.iter().zip(&mine).filter(|(a, b)| a != b).count();
        entries += w.len();
        let r = restrict(&w, g, mixer, &none);
        m.row_pads(&m.rows[i], &mut buf);
        mismatches += r.iter().zip(&buf).filter(|(a, b)| a != b).count();
        entries += r.len();
        if m.rows[i].zero {
            assert!(buf.iter().all(|&x| x == F::ZERO) && w[g.start..].iter().all(|&x| x == F::ZERO));
        }
    }
    (entries, mismatches)
}

/// Process CPU time (user + system), seconds; 10 ms resolution.
fn cpu() -> f64 {
    let s = std::fs::read_to_string("/proc/self/stat").unwrap();
    let rest = &s[s.rfind(')').unwrap() + 2..];
    let f: Vec<&str> = rest.split_whitespace().collect();
    (f[11].parse::<f64>().unwrap() + f[12].parse::<f64>().unwrap()) / 100.0
}

fn rss_kb(key: &str) -> usize {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| s.lines().find(|l| l.starts_with(key)).and_then(|l| l.split_whitespace().nth(1).and_then(|v| v.parse().ok())))
        .unwrap_or(0)
}

fn reset_hwm() {
    let _ = std::fs::write("/proc/self/clear_refs", "5");
}

struct Real {
    cpu_open: f64,
    plan: Plan,
    message: Vec<F>,
    values: Vec<F>,
    q: Vec<F>,
    dprime: Vec<Vec<F>>,
    t_commit: f64,
    t_prove: f64,
    t_verify: f64,
    t_trace: f64,
    proof_len: usize,
    gamma_last0: F,
}

/// The crate's commit, bind, prove, verify on random (pads, data, q); verifier replay.
fn prove_real(s: &Setup, mixer: &Mixer, q_shape: &str, seed: u64, trial: u64, rng: &mut crate::suite::Reader) -> Real {
    let g = &s.geo;
    let policy = &s.policy;
    let mixer_seed = seed_for(seed, trial, "mixer");
    let data: Vec<F> = (0..s.data_words).map(|_| random_field(rng)).collect();
    let r0: Vec<F> = (0..g.pads).map(|_| random_field(rng)).collect();
    let mut q: Vec<F> = match q_shape {
        "random" => (0..s.data_words).map(|_| random_field(rng)).collect(),
        "zero" => vec![F::ZERO; s.data_words],
        "eq" => {
            let point: Vec<F> = (0..policy.packed_log).map(|_| random_field(rng)).collect();
            let mut table = equality_table(&point);
            table.truncate(s.data_words);
            table
        }
        other => panic!("unknown q shape {other}"),
    };
    if q_shape != "zero" {
        *q.last_mut().unwrap() = F::ONE;
    }
    let message = build(g, mixer, &r0, Some(&data));
    let target = dot(&q, &data);
    let code0 = policy.initial_params();
    let c = Instant::now();
    let cpu0 = cpu();
    let oracle = code0.commit_salted(&message, seed_for(seed, trial, "salt0"));
    let t_commit = c.elapsed().as_secs_f64();
    let root = oracle.root();
    let binding = policy.bind(root, &message, mixer_seed);
    let context = seed_for(seed, trial, "context");
    let claim = || PackedClaim { root, binding: &binding, context, weights: q.clone(), target };
    let c = Instant::now();
    let proof = prove(policy, claim(), &message, &oracle).expect("prove");
    let t_prove = c.elapsed().as_secs_f64();
    let cpu_open = cpu() - cpu0;
    let c = Instant::now();
    assert!(verify(policy, claim(), &proof), "the real verifier rejects");
    let t_verify = c.elapsed().as_secs_f64();
    let c = Instant::now();
    CHALLENGE_LOG.with(|log| *log.borrow_mut() = Some(Vec::new()));
    let (plan, values) = trace(policy, claim(), &proof).expect("trace");
    let log = CHALLENGE_LOG.with(|log| log.borrow_mut().take()).unwrap();
    let t_trace = c.elapsed().as_secs_f64();
    let last_points = plan.levels.last().unwrap().stages.last().unwrap().deep.len();
    let gamma_last0 = log[log.len() - (last_points + 1)];
    let none: [Vec<usize>; 2] = Default::default();
    let (recomputed, _) = disclose(&plan, &s.basis, &message, &none);
    assert!(recomputed == values, "linear functionals do not reproduce the proof");
    let dprime: Vec<Vec<F>> = (0..DIRECTIONS)
        .map(|_| {
            let mut d: Vec<F> = (0..s.data_words).map(|_| random_field(rng)).collect();
            if let Some(pivot) = q.iter().position(|&w| w != F::ZERO) {
                d[pivot] = F::ZERO;
                d[pivot] = dot(&q, &d) * q[pivot].inverse();
            }
            assert!(dot(&q, &d) == F::ZERO);
            d
        })
        .collect();
    Real { cpu_open, plan, message, values, q, dprime, t_commit, t_prove, t_verify, t_trace, proof_len: proof.len(), gamma_last0 }
}

/// View of the message iota(d): the extra column of the randomised rank form.
fn direction_column(s: &Setup, plan: &Plan, d: &[F]) -> Vec<F> {
    let g = &s.geo;
    let mut msg = vec![F::ZERO; g.words];
    msg[g.start..].copy_from_slice(d);
    let none: [Vec<usize>; 2] = Default::default();
    disclose(plan, &s.basis, &msg, &none).0
}

struct Opts {
    exact: bool,
    rank: bool,
    dir: bool,
    reference: u64,
    validate: u64,
    subset: usize,
    reserve: bool,
    subsets: Vec<(usize, usize)>,
}

fn opts(a: &Args) -> Opts {
    Opts {
        exact: get(a, "exact", 1u8) == 1,
        rank: get(a, "rank", 1u8) == 1,
        dir: get(a, "dir", 1u8) == 1,
        reference: get(a, "ref", 0u64),
        validate: get(a, "validate", 0u64),
        subset: get(a, "subset", 0usize),
        reserve: get(a, "reserve", 0u8) == 1,
        subsets: gets(a, "subsets", "")
            .split(',')
            .filter(|v| !v.is_empty())
            .map(|v| {
                let (x, y) = v.split_once(':').expect("subsets=stride:per_block,...");
                (x.parse().unwrap(), y.parse().unwrap())
            })
            .collect(),
    }
}

#[derive(Default)]
struct Tot {
    n: usize,
    accept_exact: usize,
    accept_rank: usize,
    accept_dir: usize,
    ranks: BTreeMap<usize, usize>,
    kernels: BTreeMap<usize, usize>,
    leaks: BTreeMap<usize, usize>,
    extra: BTreeMap<usize, usize>,
    ref_checked: usize,
    ref_agree: usize,
    val_entries: usize,
    val_mismatch: usize,
    t: BTreeMap<&'static str, Vec<f64>>,
    mem: BTreeMap<&'static str, usize>,
}

impl Tot {
    fn time(&mut self, k: &'static str, v: f64) {
        self.t.entry(k).or_default().push(v);
    }
    fn mem(&mut self, k: &'static str, v: usize) {
        let e = self.mem.entry(k).or_default();
        *e = (*e).max(v);
    }
}

/// Everything the modes run on one public datum.
#[allow(clippy::too_many_arguments)]
fn run_checks(s: &Setup, o: &Opts, mixer: &Mixer, plan: &Plan, q: &[F], dprime: &[Vec<F>], gamma_last0: Option<F>, trial: u64, tot: &mut Tot, rng: &mut crate::suite::Reader) {
    let g = &s.geo;
    let c = Instant::now();
    let m = Model::new(g, mixer, plan, &s.basis);
    let t_model = c.elapsed().as_secs_f64();
    tot.time("model", t_model);
    tot.n += 1;
    let k_gen = s.generic_identities - (g.first_block - g.pads) / g.final_lanes;
    let mut line = format!("trial {trial}: n={} ", m.rows.len());
    let mut exact_accept = None;
    if o.exact {
        reset_hwm();
        let base = rss_kb("VmRSS:");
        let c = Instant::now();
        let c0 = cpu();
        let v = check_exact(&m, q, true);
        let t = c.elapsed().as_secs_f64();
        tot.time("exact.cpu", cpu() - c0);
        let hwm = rss_kb("VmHWM:");
        tot.time("exact", t);
        tot.time("exact.rows", v.t_rows);
        tot.time("exact.elim", v.t_elim);
        tot.time("exact.kernel", v.t_kernel);
        tot.mem("exact.rss_delta_kb", hwm.saturating_sub(base));
        tot.mem("exact.matrix_bytes", v.peak_bytes);
        *tot.ranks.entry(v.rank).or_default() += 1;
        *tot.kernels.entry(v.kernel).or_default() += 1;
        *tot.leaks.entry(v.leak_dim).or_default() += 1;
        *tot.extra.entry(v.kernel.saturating_sub(k_gen)).or_default() += 1;
        tot.accept_exact += usize::from(v.accept);
        exact_accept = Some(v.accept);
        LAST_RANK.with(|r| r.set(Some(v.rank)));
        line += &format!(
            "| EXACT accept={} zero_rows={} rank={} kernel={} (generic {}) bad={} leak_dim={} t={:.3}s (rows {:.3} elim {:.3} kernel {:.3}) lazy_ops={:.3e} matrix={:.1}MB rss+={:.1}MB ",
            v.accept, v.zero_rows, v.rank, v.kernel, k_gen, v.bad, v.leak_dim, t, v.t_rows, v.t_elim, v.t_kernel, v.lazy_ops as f64,
            v.peak_bytes as f64 / 1e6, hwm.saturating_sub(base) as f64 / 1e3
        );
    }
    if o.rank {
        reset_hwm();
        let base = rss_kb("VmRSS:");
        let c = Instant::now();
        let c0 = cpu();
        let (v, deps, rows) = check_rank(&m, plan, None, None);
        let t = c.elapsed().as_secs_f64();
        tot.time("rank.cpu", cpu() - c0);
        let hwm = rss_kb("VmHWM:");
        let g0 = gamma_last0.is_none_or(|x| x != F::ZERO);
        tot.time("rank", t);
        tot.time("rank.elim", v.t_elim);
        tot.mem("rank.rss_delta_kb", hwm.saturating_sub(base));
        tot.mem("rank.matrix_bytes", v.peak_bytes);
        tot.accept_rank += usize::from(v.accept && g0);
        line += &format!(
            "| RANK accept={} rows={} rank={} dependent={:?} t={:.3}s (elim {:.3}) lazy={:.3e} full={:.3e} matrix={:.1}MB rss+={:.1}MB ",
            v.accept && g0, rows, v.rank, deps, t, v.t_elim, v.lazy_ops as f64, v.full_ops as f64, v.peak_bytes as f64 / 1e6, hwm.saturating_sub(base) as f64 / 1e3
        );
        if let Some(e) = exact_accept {
            // Soundness of the rank form on this datum: it never accepts what the exact check rejects.
            assert!(!(v.accept && g0) || e, "rank form accepted a transcript the exact check rejects");
        }
    }
    if o.dir {
        // One uniformly random direction of ker q.
        let mut d: Vec<F> = (0..s.data_words).map(|_| random_field(rng)).collect();
        if let Some(pivot) = q.iter().position(|&w| w != F::ZERO) {
            d[pivot] = F::ZERO;
            d[pivot] = dot(q, &d) * q[pivot].inverse();
        }
        let c = Instant::now();
        let col = direction_column(s, plan, &d);
        let t_col = c.elapsed().as_secs_f64();
        let c = Instant::now();
        let (v, _, _) = check_rank(&m, plan, None, Some(&[col]));
        let t = c.elapsed().as_secs_f64();
        tot.time("dir", t + t_col);
        tot.accept_dir += usize::from(v.accept);
        line += &format!("| DIR accept={} dependent={} nonzero-residual={} t={:.3}s (+column {:.3}) ", v.accept, v.kernel, v.bad, t, t_col);
        if let Some(e) = exact_accept {
            assert_eq!(v.accept, e, "randomised rank form and exact check disagree");
        }
    }
    if o.subset > 0 {
        // Sufficient form on a column subset: the first `subset` pads in a fixed public order.
        let cols: Vec<usize> = subset_columns(g, o.subset);
        let c = Instant::now();
        let (v, deps, rows) = check_rank(&m, plan, Some(&cols), None);
        let t = c.elapsed().as_secs_f64();
        tot.time("subset", t);
        tot.mem("subset.matrix_bytes", v.peak_bytes);
        line += &format!("| SUBSET({}) accept={} rows={} rank={} dependent={} t={:.3}s lazy={:.3e} full={:.3e} matrix={:.2}MB ", cols.len(), v.accept, rows, v.rank, deps.len(), t, v.lazy_ops as f64, v.full_ops as f64, v.peak_bytes as f64 / 1e6);
        if let Some(e) = exact_accept {
            assert!(!v.accept || e);
        }
    }
    if o.reserve {
        let ex = exact_accept.map(|e| (e, LAST_RANK.with(|r| r.get().unwrap())));
        line += &reserve_check(s, &m, plan, mixer, q, ex, &o.subsets, tot);
    }
    let env = Env { geo: g, plan, basis: &s.basis, codes: s.codes, dprime };
    if trial < o.reference {
        let c = Instant::now();
        let (pad_rank, leak) = reference(&env, mixer);
        let t = c.elapsed().as_secs_f64();
        tot.time("reference", t);
        tot.ref_checked += 1;
        let mut agree = true;
        line += &format!("| REF pad-rank={pad_rank} leak(4 dirs)={leak} t={t:.1}s ");
        if let Some(e) = exact_accept {
            agree &= e == (leak == 0);
        }
        LAST_RANK.with(|r| agree &= r.get().is_none_or(|x| x == pad_rank));
        tot.ref_agree += usize::from(agree);
        line += &format!("agree={agree} ");
    }
    if trial < o.validate {
        let (entries, mismatches) = validate(&m, &env, mixer, 1);
        tot.val_entries += entries;
        tot.val_mismatch += mismatches;
        line += &format!("| VALIDATE entries={entries} mismatches={mismatches} ");
    }
    println!("{line}");
}

thread_local! {
    static LAST_RANK: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// A public, seed-independent choice of pad columns for the sufficient form: spread over the
/// final blocks of the pad region (the same number from each block, lowest lanes first).
fn subset_columns(g: &Geo, count: usize) -> Vec<usize> {
    let blocks = g.pads / g.final_lanes;
    let mut cols = Vec::with_capacity(count);
    let mut lane = 0;
    while cols.len() < count {
        for b in 0..blocks {
            if cols.len() < count {
                cols.push(b * g.final_lanes + lane);
            }
        }
        lane += 1;
    }
    cols
}

fn print_tot(tot: &Tot, label: &str) {
    println!(
        "TOTAL {label}: transcripts={} accept exact={} rank-form={} randomised={} | pad rank->count {:?} | kernel dim->count {:?} | extra kernel dim->count {:?} | leak dim->count {:?} | reference checked={} agree={} | validate entries={} mismatches={}",
        tot.n, tot.accept_exact, tot.accept_rank, tot.accept_dir, tot.ranks, tot.kernels, tot.extra, tot.leaks, tot.ref_checked, tot.ref_agree, tot.val_entries, tot.val_mismatch
    );
    for (k, v) in &tot.t {
        let mut s = v.clone();
        s.sort_by(|a, b| a.partial_cmp(b).unwrap());
        println!("   time {k}: n={} median={:.4}s min={:.4}s max={:.4}s", s.len(), s[s.len() / 2], s[0], s[s.len() - 1]);
    }
    for (k, v) in &tot.mem {
        println!("   peak {k}: {v}");
    }
}

fn bench() {
    let mut rng = crate::suite::masks(&[7; 32]);
    fast::selftest(|| random_field(&mut rng));
    println!("fast kernels agree with the crate's field on 2000 random cases");
    let rows: Vec<Vec<F>> = (0..1000).map(|_| (0..2048).map(|_| random_field(&mut rng)).collect()).collect();
    let x: Vec<F> = (0..1000).map(|_| random_field(&mut rng)).collect();
    let mut v: Vec<F> = (0..2048).map(|_| random_field(&mut rng)).collect();
    let (c0, w0) = (cpu(), Instant::now());
    for _ in 0..100 {
        axpy_lazy(&mut v, &x, &rows);
    }
    let ops = 100.0 * 1000.0 * 2048.0;
    println!("lazy: {:.3e} ops cpu {:.2}s wall {:.2}s -> {:.2} ns/op (cpu) checksum {:?}", ops, cpu() - c0, w0.elapsed().as_secs_f64(), (cpu() - c0) / ops * 1e9, v[0].bits() & 0xff);
    let (c0, w0) = (cpu(), Instant::now());
    for r in 0..50 {
        let c = x[r];
        for row in &rows[..500] {
            fast::axpy(&mut v, c, row);
        }
    }
    let ops = 50.0 * 500.0 * 2048.0;
    println!("full: {:.3e} ops cpu {:.2}s wall {:.2}s -> {:.2} ns/op (cpu) checksum {:?}", ops, cpu() - c0, w0.elapsed().as_secs_f64(), (cpu() - c0) / ops * 1e9, v[0].bits() & 0xff);
}

pub(crate) fn main() {
    let a = args();
    {
        let mut rng = crate::suite::masks(&[9; 32]);
        fast::selftest(|| random_field(&mut rng));
    }
    match gets(&a, "mode", "").as_str() {
        "rc-bench" => bench(),
        "rc-real" => real(&a),
        "rc-synth" => synthetic(&a),
        other => panic!("unknown mode {other}"),
    }
}

fn real(a: &Args) {
    let s = setup(a);
    let o = opts(a);
    let seed = get(a, "seed", 1u64);
    let layout = s.policy.mask_layout();
    let mut tot = Tot::default();
    println!("threads={} pads={} rule_p={}", crate::multicore::current_num_threads(), s.geo.pads, option_env!("HINOKI_RC_RULEP").is_some());
    for trial in get(a, "first", 0u64)..get(a, "first", 0u64) + get(a, "trials", 1u64) {
        let mut rng = crate::suite::masks(&seed_for(seed, trial, "rc-values"));
        let mixer = compact_mask::exp_access::mixer(&layout, &seed_for(seed, trial, "mixer")).expect("mixer");
        let min_pad = mixer.iter().map(|m| m.1).min().unwrap();
        let pr = prove_real(&s, &mixer, &gets(a, "q", "random"), seed, trial, &mut rng);
        tot.time("beep.commit+bind+prove.cpu", pr.cpu_open);
        tot.time("beep.commit", pr.t_commit);
        tot.time("beep.prove", pr.t_prove);
        tot.time("beep.verify", pr.t_verify);
        tot.time("beep.trace", pr.t_trace);
        print!(
            "proof {}B commit={:.3}s prove={:.3}s verify={:.3}s trace={:.3}s min-pad={} pos0[0..3]={:?} pos1[0..3]={:?} ",
            pr.proof_len, pr.t_commit, pr.t_prove, pr.t_verify, pr.t_trace, min_pad, &pr.plan.levels[0].indices[..3], &pr.plan.levels[1].indices[..3]
        );
        LAST_RANK.with(|r| r.set(None));
        let before = tot.ranks.clone();
        run_checks(&s, &o, &mixer, &pr.plan, &pr.q, &pr.dprime, Some(pr.gamma_last0), trial - get(a, "first", 0u64), &mut tot, &mut rng);
        let _ = (before, &pr.message, &pr.values);
    }
    print_tot(&tot, "rc-real");
}

/// Forced configurations in the synthetic row model (harness `make_instance` plus own rules).
fn synthetic(a: &Args) {
    let s = setup(a);
    let o = opts(a);
    let seed = get(a, "seed", 1u64);
    let mut tot = Tot::default();
    for trial in get(a, "first", 0u64)..get(a, "first", 0u64) + get(a, "trials", 1u64) {
        let mut rng = crate::suite::masks(&seed_for(seed, trial, "rc-synth"));
        let mut inst = make_instance(&s, a, seed, trial, &mut rng);
        let q: Vec<F> = match gets(a, "q", "zero").as_str() {
            "zero" => vec![F::ZERO; s.data_words],
            _ => panic!("rc-synth supports q=zero (the plan's weights must match q); use qr=1 for a random q"),
        };
        let mut q = q;
        let force = gets(a, "force", "");
        if !force.is_empty() || get(a, "qr", 0u8) == 1 {
            if !force.is_empty() {
                inst.mixer = forced_mixer(&s.geo, &force, &inst.mixer, &mut rng);
                check_mixer(&s.geo, &inst.mixer);
            }
            if get(a, "qr", 0u8) == 1 {
                q = (0..s.data_words).map(|_| random_field(&mut rng)).collect();
                *q.last_mut().unwrap() = F::ONE;
            }
            let chal = Chal::from(a);
            let mut src = |tag: &str, level: usize, fold: usize, count: usize| chal.draw(tag, level, fold, count, &mut rng);
            inst.plan = synth(&s, extend_q(&s.geo, &inst.mixer, &q), &inst.positions, &mut src);
            inst.dprime = (0..DIRECTIONS)
                .map(|_| {
                    let mut d: Vec<F> = (0..s.data_words).map(|_| random_field(&mut rng)).collect();
                    if let Some(pivot) = q.iter().position(|&w| w != F::ZERO) {
                        d[pivot] = F::ZERO;
                        d[pivot] = dot(&q, &d) * q[pivot].inverse();
                    }
                    d
                })
                .collect();
        }
        print!("synth pi={} force={} pos0={} pos1={} fold0={} fold1={} ", gets(a, "pi", "real"), force, gets(a, "pos0", "rand"), gets(a, "pos1", "rand"), gets(a, "fold0", "rand"), gets(a, "fold1", "rand"));
        run_checks(&s, &o, &inst.mixer, &inst.plan, &q, &inst.dprime, None, trial - get(a, "first", 0u64), &mut tot, &mut rng);
    }
    print_tot(&tot, "rc-synth");
}

/// Own forced pad selections (they satisfy both mixer rules).
/// `blocks:b:c:lo`  the first b mixed blocks take all their pads among the c pads lo..lo+c;
/// `word:k:c`       the 16 words {k*128 + 16 i + l'} (l' = 0) of block k take pads below c.
fn forced_mixer(g: &Geo, rule: &str, base: &Mixer, rng: &mut crate::suite::Reader) -> Mixer {
    let l = g.final_lanes;
    let parts: Vec<&str> = rule.split(':').collect();
    let num = |i: usize| -> usize { parts[i].parse().unwrap() };
    let mut pad_at: BTreeMap<usize, (usize, F)> = base.iter().map(|&(pos, pad, s)| (pos, (pad, s))).collect();
    let mut used: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); l];
    let targets: Vec<(usize, Vec<usize>)> = match parts[0] {
        "blocks" => {
            let (b, c, lo) = (num(1), num(2), num(3));
            (0..b).flat_map(|blk| (0..l).map(move |lane| (g.first_block + blk * l + lane, (lo..lo + c).collect::<Vec<_>>()))).collect()
        }
        "word" => {
            let (k, c) = (num(1), num(2));
            assert!(k * l >= g.first_block);
            let lane0 = parts.get(3).map_or(0, |v| v.parse().unwrap());
            (0..16).map(|t| (k * l + 16 * lane0 + t, (0..c).collect::<Vec<_>>())).collect()
        }
        other => panic!("unknown forced rule {other}"),
    };
    let forced: BTreeSet<usize> = targets.iter().map(|t| t.0).collect();
    for (pos, pool) in &targets {
        let lane = pos % l;
        let ok: Vec<usize> = pool.iter().copied().filter(|&p| p % l != lane && !used[lane].contains(&p)).collect();
        assert!(!ok.is_empty(), "forced rule cannot be satisfied in lane {lane}");
        let pad = ok[rand_usize(rng, ok.len())];
        used[lane].insert(pad);
        pad_at.get_mut(pos).unwrap().0 = pad;
    }
    // Repair collisions of the untouched words with the forced pads.
    for lane in 0..l {
        let mut taken = used[lane].clone();
        let mut pos = g.first_block + lane;
        while pos < g.words {
            if !forced.contains(&pos) {
                let entry = pad_at.get_mut(&pos).unwrap();
                while taken.contains(&entry.0) || entry.0 % l == lane {
                    entry.0 = min_selected(base) + rand_usize(rng, g.pads - min_selected(base));
                }
                taken.insert(entry.0);
            }
            pos += l;
        }
    }
    pad_at.into_iter().map(|(pos, (pad, s))| (pos, pad, s)).collect()
}

fn min_selected(base: &Mixer) -> usize {
    // 1280 under rule P, 0 under the stock rule (the smallest pad the real mixer can select).
    if option_env!("HINOKI_RC_RULEP").is_some() { 1280 } else { let _ = base; 0 }
}

// ---------------------------------------------------------------------------------------
// The private reserve: elimination of the level-0 rows on the head words by interpolation
// ---------------------------------------------------------------------------------------

/// [E_h | I | E_tail] -> [I | E_h^-1 | E_h^-1 E_tail], E_h[p][i] = X_i(omega_p), i < h.
/// Returns (E_h^-1 as rows, R as columns over the needed tail indices).  Panics if E_h is
/// singular (it is a generalised Vandermonde matrix of h distinct points, so it never is).
fn interpolation(m: &Model<'_>, h: usize, need: &[usize]) -> (Vec<Vec<F>>, Vec<Vec<F>>) {
    let mut a: Vec<Vec<F>> = (0..h)
        .map(|p| {
            let at = &m.ats[p];
            let mut row: Vec<F> = at[..h].to_vec();
            row.extend((0..h).map(|i| if i == p { F::ONE } else { F::ZERO }));
            row.extend(need.iter().map(|&i| at[i]));
            row
        })
        .collect();
    for c in 0..h {
        let p = (c..h).find(|&r| a[r][c] != F::ZERO).expect("E_h is invertible");
        a.swap(c, p);
        let inv = a[c][c].inverse();
        for x in &mut a[c] {
            *x *= inv;
        }
        let pivot = a[c].clone();
        a.par_iter_mut().enumerate().for_each(|(r, row)| {
            let f = row[c];
            if r != c && f != F::ZERO {
                fast::axpy(row, f, &pivot);
            }
        });
    }
    let inv: Vec<Vec<F>> = a.iter().map(|r| r[h..2 * h].to_vec()).collect();
    let rcols: Vec<Vec<F>> = (0..need.len()).map(|k| (0..h).map(|i| a[i][2 * h + k]).collect()).collect();
    (inv, rcols)
}

struct Reserve<'a, 'b> {
    m: &'a Model<'b>,
    h: usize,
    lanes: usize,
    /// For tail index i >= h: position in `rcols`, or usize::MAX.
    slot: Vec<usize>,
    rcols: Vec<Vec<F>>,
    inv: Vec<Vec<F>>,
    ops: std::cell::Cell<u64>,
}

impl<'a, 'b> Reserve<'a, 'b> {
    fn new(m: &'a Model<'b>, h: usize, lanes: usize) -> Self {
        let g = m.g;
        let per_lane = g.words / lanes;
        let need: Vec<usize> = (h..per_lane).filter(|&i| i * lanes < g.pads || i * lanes >= g.first_block).collect();
        let mut slot = vec![usize::MAX; per_lane];
        for (k, &i) in need.iter().enumerate() {
            slot[i] = k;
        }
        let (inv, rcols) = interpolation(m, h, &need);
        Reserve { m, h, lanes, slot, rcols, inv, ops: std::cell::Cell::new(0) }
    }

    /// The row of the Schur complement: the functional minus its interpolant on every lane,
    /// through the mixer, on the pad columns [lanes * h, pads).  `need_pad[j]`: column wanted.
    fn row(&self, row: &Row<'_>, need_pad: Option<&[bool]>, out: &mut [F]) {
        let m = self.m;
        let g = m.g;
        let (h, lanes) = (self.h, self.lanes);
        let head_words = h * lanes;
        let k = row.k;
        let size = 1usize << k;
        let e = &m.e[k];
        // The functional on the pad words and on the mixed words.
        let mut wp = vec![F::ZERO; g.pads];
        let mut wm = vec![F::ZERO; g.words - g.first_block];
        m.for_u(row, 0, g.pads >> k, |i, val| {
            if val != F::ZERO {
                for t in 0..size {
                    wp[(i << k) + t] = val * e[t];
                }
            }
        });
        m.for_u(row, g.first_block >> k, g.words >> k, |i, val| {
            if val != F::ZERO {
                let base = (i << k) - g.first_block;
                for t in 0..size {
                    wm[base + t] = val * e[t];
                }
            }
        });
        let mut ops = 0u64;
        for lane in 0..lanes {
            let head: Vec<F> = (0..h).map(|i| wp[i * lanes + lane]).collect();
            let nz: Vec<usize> = (0..h).filter(|&i| head[i] != F::ZERO).collect();
            if nz.is_empty() {
                continue;
            }
            let hs: Vec<F> = nz.iter().map(|&i| head[i]).collect();
            let mut fix = |word: usize, slot: usize, dst: &mut F| {
                let col = &self.rcols[slot];
                let cs: Vec<F> = nz.iter().map(|&i| col[i]).collect();
                *dst += fast::dot(&hs, &cs);
                let _ = word;
            };
            for i in h..g.pads / lanes {
                let word = i * lanes + lane;
                if need_pad.is_none_or(|n| n[word]) {
                    fix(word, self.slot[i], &mut wp[word]);
                    ops += nz.len() as u64;
                }
            }
            for i in g.first_block / lanes..g.words / lanes {
                let word = i * lanes + lane;
                let mi = word - g.first_block;
                if need_pad.is_none_or(|n| n[m.pad_of[mi] as usize]) {
                    fix(word, self.slot[i], &mut wm[mi]);
                    ops += nz.len() as u64;
                }
            }
        }
        self.ops.set(self.ops.get() + ops);
        out.copy_from_slice(&wp[head_words..]);
        for (mi, &w) in wm.iter().enumerate() {
            if w != F::ZERO {
                let pad = m.pad_of[mi] as usize;
                if need_pad.is_none_or(|n| n[pad]) {
                    out[pad - head_words] += m.scale_of[mi] * w;
                }
            }
        }
    }
}

/// Algorithm S (exact, for data whose mixer selects no pad below 16 h): the level-0 rows are
/// eliminated on the head words by interpolation; the exact kernel is computed on the Schur
/// complement and lifted.  Also the rank form of the complement on column subsets.
fn reserve_check(s: &Setup, m: &Model<'_>, plan: &Plan, mixer: &Mixer, q: &[F], exact: Option<(bool, usize)>, subsets: &[(usize, usize)], tot: &mut Tot) -> String {
    let g = &s.geo;
    let lanes = s.codes[0].lanes();
    let h = plan.levels[0].indices.len();
    let head_words = h * lanes;
    let min_pad = mixer.iter().map(|x| x.1).min().unwrap();
    if head_words > g.pads || min_pad < head_words {
        return format!("| RESERVE n/a (min selected pad {min_pad} < {head_words}) ");
    }
    let (c0, w0) = (cpu(), Instant::now());
    let rs = Reserve::new(m, h, lanes);
    let t_interp = w0.elapsed().as_secs_f64();
    let idx: Vec<usize> = order(m).into_iter().filter(|&i| m.rows[i].kind != Kind::Row0).collect();
    let cols = g.pads - head_words;
    let mut fwd = Fwd::new(cols, true);
    let mut buf = vec![F::ZERO; cols];
    for &i in &idx {
        rs.row(&m.rows[i], None, &mut buf);
        fwd.push(i, &buf);
    }
    fwd.flush();
    let kernel = fwd.kernel();
    // Lift: coefficients of the level-0 rows from the head part of the combination.
    let row0: Vec<usize> = (0..m.rows.len()).filter(|&i| m.rows[i].kind == Kind::Row0).collect();
    assert_eq!(row0.len(), h * lanes);
    let mut comb = Comb::new(m);
    let mut bad = 0;
    for c in &kernel {
        comb.clear();
        for &(i, a) in c {
            comb.add(m, a, &m.rows[i]);
        }
        let head = comb.expand(m, 0, head_words);
        for lane in 0..lanes {
            // a_lane = head_lane E_h^-1 (coefficients over the positions).
            for p in 0..h {
                let mut sum = ProductSum::default();
                for i in 0..h {
                    sum.add(head[i * lanes + lane], rs.inv[i][p]);
                }
                let a = sum.sum();
                if a != F::ZERO {
                    comb.add(m, a, &m.rows[row0[p * lanes + lane]]);
                }
            }
        }
        let (pads, data) = comb.parts(m);
        assert!(pads.iter().all(|&x| x == F::ZERO), "lifted kernel vector does not cancel the pads");
        if !in_span(&data, q) {
            bad += 1;
        }
    }
    let (t, cpu_t) = (w0.elapsed().as_secs_f64(), cpu() - c0);
    tot.time("reserve.exact", t);
    tot.time("reserve.exact.cpu", cpu_t);
    tot.mem("reserve.exact.matrix_bytes", fwd.peak_elems * 16);
    let accept = bad == 0;
    let mut line = format!(
        "| RESERVE-EXACT accept={accept} h={h} schur={}x{} rank={} (+{} = {}) kernel={} bad={bad} t={t:.3}s cpu={cpu_t:.2}s (interp {t_interp:.3}) interp_ops={:.3e} lazy={:.3e} matrix={:.2}MB ",
        idx.len(), cols, fwd.rank(), head_words, fwd.rank() + head_words, kernel.len(), rs.ops.get() as f64, fwd.lazy_ops as f64, fwd.peak_elems as f64 * 16.0 / 1e6
    );
    if let Some((e, rank)) = exact {
        assert_eq!(accept, e, "reserve-exact and exact disagree");
        assert_eq!(fwd.rank() + head_words, rank, "reserve-exact rank differs");
    }
    // Rank form on column subsets: private columns [16 h, min_pad) plus `per_block` selectable
    // pads of every selectable pad block (lowest lanes first).
    let lead = leading_rows(m, plan);
    let idx2: Vec<usize> = idx.iter().copied().filter(|&i| !lead[i]).collect();
    for &(stride, per_block) in subsets {
        // Private columns: every `stride`-th word index (all 16 lanes of it) in [h, reserve/16);
        // selectable columns: `per_block` pads of every selectable block, spread over its lanes.
        let mut need = vec![false; g.pads];
        let reserve_end = min_pad - min_pad % g.final_lanes;
        for j in head_words..reserve_end {
            need[j] = (j / lanes - h) % stride == 0;
        }
        for b in reserve_end / g.final_lanes..g.pads / g.final_lanes {
            for t in 0..per_block.min(g.final_lanes) {
                need[b * g.final_lanes + t * g.final_lanes / per_block.min(g.final_lanes)] = true;
            }
        }
        let chosen: Vec<usize> = (head_words..g.pads).filter(|&j| need[j]).collect();
        let (c0, w0) = (cpu(), Instant::now());
        rs.ops.set(0);
        let mut rr = Rref::new(chosen.len());
        let mut sub = vec![F::ZERO; chosen.len()];
        for &i in &idx2 {
            rs.row(&m.rows[i], Some(&need), &mut buf);
            for (o, &j) in sub.iter_mut().zip(&chosen) {
                *o = buf[j - head_words];
            }
            rr.push(i, &sub, &[]);
        }
        rr.flush();
        let ok = rr.dep.is_empty();
        if ok {
            assert!(accept, "subset rank form accepted a datum the exact check rejects");
        }
        let key: &'static str = Box::leak(format!("reserve.subset{stride}:{per_block}.accept").into_boxed_str());
        *tot.mem.entry(key).or_default() += usize::from(ok);
        let key: &'static str = Box::leak(format!("reserve.subset{stride}:{per_block}.matrix_bytes").into_boxed_str());
        tot.mem(key, rr.peak_elems * 16);
        let key: &'static str = Box::leak(format!("reserve.subset{stride}:{per_block}.cpu").into_boxed_str());
        tot.time(key, cpu() - c0);
        line += &format!(
            "| RESERVE-RANK[{stride}:{per_block}: {} cols] accept={ok} rows={} rank={} dependent={} interp_ops={:.3e} lazy={:.3e} full={:.3e} matrix={:.2}MB t={:.3}s ",
            chosen.len(), idx2.len(), rr.rank(), rr.dep.len(), rs.ops.get() as f64, rr.lazy_ops as f64, rr.full_ops as f64, rr.peak_elems as f64 * 16.0 / 1e6, w0.elapsed().as_secs_f64()
        );
    }
    line
}
