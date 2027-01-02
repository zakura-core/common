//! Portable, zero-`unsafe` `zakura-simd` kernels for `GF(2^128)` modulo
//! `X^128 + X^7 + X^2 + X + 1`.
//!
//! Every kernel is expressed once as a [`zakura_simd::Operation`] over
//! [`Simd::U128`] (`U128_LANES` = 1 on Scalar/NEON/Armv9, 2 on AVX2/VPCLMUL256,
//! 4 on AVX-512 VPCLMUL512) and uses:
//! - Karatsuba 3-CLMUL multiplication + 2-CLMUL reduction for variable products
//!   and `ProductSum` accumulators (`[lo, mid, hi]` with `cross = mid ^ lo ^ hi`).
//! - Precomputed shifted-scalar R/F (Tarsha Kurdi & Möller, ePrint 2025/2171)
//!   with 1-CLMUL deferred reduction for fixed-scalar sweeps and multi-term
//!   linear combinations.
//! - 3-CLMUL short-scalar fast paths for degree `< 64` scalars.
//! - Hardware 3-input XOR (`u128_eor3` -> `EOR3` on SHA3-NEON/Armv9,
//!   `VPTERNLOGQ` on AVX-512).

#![cfg_attr(
    not(any(
        test,
        all(target_arch = "x86_64", target_endian = "little", feature = "std"),
        all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little",
            feature = "std",
            not(target_feature = "aes")
        )
    )),
    allow(dead_code)
)]

use zakura_simd::{Operation, Simd};

/// Reduction polynomial `0x87` duplicated into both 64-bit halves of a `u128`
/// lane so both `u128_clmul_lo_lo` and `u128_clmul_hi_hi` multiply by `0x87`
/// without lane swaps or extracts.
const POLY_DUP: u128 = 0x87 | (0x87u128 << 64);

/// Maximum `S::U128_LANES` across all supported backends (4 on AVX-512).
const MAX_LANES: usize = 4;

// ---------------------------------------------------------------------------
// Core GF(2^128) vector primitives
// ---------------------------------------------------------------------------

#[inline(always)]
fn poly_vec<S: Simd>(s: S) -> S::U128 {
    s.u128_splat(POLY_DUP)
}

#[inline(always)]
fn dup_low(low: u64) -> u128 {
    u128::from(low) | (u128::from(low) << 64)
}

#[inline(always)]
fn extract_lane0<S: Simd>(s: S, v: S::U128) -> u128 {
    if S::U128_LANES == 1 {
        return s.u128_xor_fold(v);
    }
    debug_assert!(S::U128_LANES <= MAX_LANES);
    let mut buf = [0u128; MAX_LANES];
    s.u128_store(v, &mut buf[..S::U128_LANES]);
    buf[0]
}

#[inline(always)]
fn load_tail<S: Simd>(s: S, tail: &[u128]) -> S::U128 {
    debug_assert!(S::U128_LANES <= MAX_LANES);
    debug_assert!(tail.len() < S::U128_LANES);
    let mut buf = [0u128; MAX_LANES];
    buf[..tail.len()].copy_from_slice(tail);
    s.u128_load(&buf[..S::U128_LANES])
}

#[inline(always)]
fn store_tail<S: Simd>(s: S, v: S::U128, tail: &mut [u128]) {
    debug_assert!(S::U128_LANES <= MAX_LANES);
    debug_assert!(tail.len() < S::U128_LANES);
    let mut buf = [0u128; MAX_LANES];
    s.u128_store(v, &mut buf[..S::U128_LANES]);
    tail.copy_from_slice(&buf[..tail.len()]);
}

/// 2-CLMUL reduction of `lo + cross * X^64 + hi * X^128` mod `X^128 + 0x87`.
#[inline(always)]
fn reduce_cross<S: Simd>(s: S, lo: S::U128, cross: S::U128, hi: S::U128, poly: S::U128) -> S::U128 {
    let upper = s.u128_clmul_hi_hi(hi, poly);
    let mid = s.u128_xor(cross, upper);
    let spill = s.u128_xor(hi, s.u128_shr64(mid));
    let lower = s.u128_clmul_lo_lo(spill, poly);
    s.u128_eor3(lo, lower, s.u128_shl64(mid))
}

/// Reduce Karatsuba accumulators `[lo, mid, hi]` where `cross = mid ^ lo ^ hi`.
#[inline(always)]
fn reduce_kara<S: Simd>(s: S, lo: S::U128, mid: S::U128, hi: S::U128, poly: S::U128) -> S::U128 {
    let cross = s.u128_eor3(mid, lo, hi);
    reduce_cross(s, lo, cross, hi, poly)
}

/// Variable-variable `GF(2^128)` multiplication (Karatsuba 3 + 2 CLMULs).
#[inline(always)]
fn mul_vec<S: Simd>(s: S, a: S::U128, b: S::U128, poly: S::U128) -> S::U128 {
    let lo = s.u128_clmul_lo_lo(a, b);
    let hi = s.u128_clmul_hi_hi(a, b);
    let ax = s.u128_xor(a, s.u128_shr64(a));
    let bx = s.u128_xor(b, s.u128_shr64(b));
    let mid = s.u128_clmul_lo_lo(ax, bx);
    reduce_kara(s, lo, mid, hi, poly)
}

/// `GF(2^128)` squaring (2 + 2 CLMULs, no cross term).
#[inline(always)]
fn square_vec<S: Simd>(s: S, a: S::U128, poly: S::U128) -> S::U128 {
    let lo = s.u128_clmul_lo_lo(a, a);
    let hi = s.u128_clmul_hi_hi(a, a);
    let upper = s.u128_clmul_hi_hi(hi, poly);
    let spill = s.u128_xor(hi, s.u128_shr64(upper));
    let lower = s.u128_clmul_lo_lo(spill, poly);
    s.u128_eor3(lo, lower, s.u128_shl64(upper))
}

/// Precomputed shifted-scalar R/F pair for fixed scalar `b`:
/// `c = X^64 * b mod (X^128 + 0x87)`, `bc0 = [b.lo, c.lo]`, `bc1 = [b.hi, c.hi]`.
#[derive(Clone, Copy)]
struct RfScalar<V> {
    bc0: V,
    bc1: V,
}

#[inline(always)]
fn precompute_rf<S: Simd>(s: S, b: S::U128, poly: S::U128) -> RfScalar<S::U128> {
    let t = s.u128_clmul_hi_hi(b, poly);
    let c = s.u128_xor(s.u128_shl64(b), t);
    RfScalar {
        bc0: s.u128_unpack_lo64(b, c),
        bc1: s.u128_unpack_hi64(b, c),
    }
}

#[inline(always)]
fn mul_rf<S: Simd>(s: S, a: S::U128, rf: RfScalar<S::U128>, poly: S::U128) -> S::U128 {
    let l = s.u128_xor(s.u128_clmul_lo_lo(a, rf.bc0), s.u128_clmul_hi_hi(a, rf.bc0));
    let h = s.u128_xor(s.u128_clmul_lo_lo(a, rf.bc1), s.u128_clmul_hi_hi(a, rf.bc1));
    let red = s.u128_clmul_hi_hi(h, poly);
    s.u128_eor3(l, red, s.u128_shl64(h))
}

#[inline(always)]
fn mul_rf_add<S: Simd>(
    s: S,
    acc: S::U128,
    a: S::U128,
    rf: RfScalar<S::U128>,
    poly: S::U128,
) -> S::U128 {
    let l = s.u128_eor3(
        acc,
        s.u128_clmul_lo_lo(a, rf.bc0),
        s.u128_clmul_hi_hi(a, rf.bc0),
    );
    let h = s.u128_xor(s.u128_clmul_lo_lo(a, rf.bc1), s.u128_clmul_hi_hi(a, rf.bc1));
    let red = s.u128_clmul_hi_hi(h, poly);
    s.u128_eor3(l, red, s.u128_shl64(h))
}

#[inline(always)]
fn init_rf<S: Simd>(s: S, a: S::U128, rf: RfScalar<S::U128>) -> (S::U128, S::U128) {
    (
        s.u128_xor(s.u128_clmul_lo_lo(a, rf.bc0), s.u128_clmul_hi_hi(a, rf.bc0)),
        s.u128_xor(s.u128_clmul_lo_lo(a, rf.bc1), s.u128_clmul_hi_hi(a, rf.bc1)),
    )
}

#[inline(always)]
fn acc_rf<S: Simd>(s: S, l: &mut S::U128, h: &mut S::U128, a: S::U128, rf: RfScalar<S::U128>) {
    *l = s.u128_eor3(
        *l,
        s.u128_clmul_lo_lo(a, rf.bc0),
        s.u128_clmul_hi_hi(a, rf.bc0),
    );
    *h = s.u128_eor3(
        *h,
        s.u128_clmul_lo_lo(a, rf.bc1),
        s.u128_clmul_hi_hi(a, rf.bc1),
    );
}

#[inline(always)]
fn reduce_rf<S: Simd>(s: S, l: S::U128, h: S::U128, poly: S::U128) -> S::U128 {
    let red = s.u128_clmul_hi_hi(h, poly);
    s.u128_eor3(l, red, s.u128_shl64(h))
}

#[inline(always)]
fn mul_short<S: Simd>(s: S, a: S::U128, vlow: S::U128, poly: S::U128) -> S::U128 {
    let lower = s.u128_clmul_lo_lo(a, vlow);
    let upper = s.u128_clmul_hi_hi(a, vlow);
    let spill = s.u128_clmul_hi_hi(upper, poly);
    s.u128_eor3(lower, spill, s.u128_shl64(upper))
}

#[inline(always)]
fn mul_short_add<S: Simd>(s: S, acc: S::U128, a: S::U128, vlow: S::U128, poly: S::U128) -> S::U128 {
    let lower = s.u128_xor(acc, s.u128_clmul_lo_lo(a, vlow));
    let upper = s.u128_clmul_hi_hi(a, vlow);
    let spill = s.u128_clmul_hi_hi(upper, poly);
    s.u128_eor3(lower, spill, s.u128_shl64(upper))
}

#[inline(always)]
fn acc_kara<S: Simd>(
    s: S,
    lo: &mut S::U128,
    mid: &mut S::U128,
    hi: &mut S::U128,
    a: S::U128,
    b: S::U128,
) {
    *lo = s.u128_xor(*lo, s.u128_clmul_lo_lo(a, b));
    *hi = s.u128_xor(*hi, s.u128_clmul_hi_hi(a, b));
    let ax = s.u128_xor(a, s.u128_shr64(a));
    let bx = s.u128_xor(b, s.u128_shr64(b));
    *mid = s.u128_xor(*mid, s.u128_clmul_lo_lo(ax, bx));
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn acc_kara_pre<S: Simd>(
    s: S,
    lo: &mut S::U128,
    mid: &mut S::U128,
    hi: &mut S::U128,
    a: S::U128,
    ax: S::U128,
    b: S::U128,
    bx: S::U128,
) {
    *lo = s.u128_xor(*lo, s.u128_clmul_lo_lo(a, b));
    *hi = s.u128_xor(*hi, s.u128_clmul_hi_hi(a, b));
    *mid = s.u128_xor(*mid, s.u128_clmul_lo_lo(ax, bx));
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn acc_kara2<S: Simd>(
    s: S,
    lo: &mut S::U128,
    mid: &mut S::U128,
    hi: &mut S::U128,
    a0: S::U128,
    b0: S::U128,
    a1: S::U128,
    b1: S::U128,
) {
    *lo = s.u128_eor3(*lo, s.u128_clmul_lo_lo(a0, b0), s.u128_clmul_lo_lo(a1, b1));
    *hi = s.u128_eor3(*hi, s.u128_clmul_hi_hi(a0, b0), s.u128_clmul_hi_hi(a1, b1));
    let a0x = s.u128_xor(a0, s.u128_shr64(a0));
    let b0x = s.u128_xor(b0, s.u128_shr64(b0));
    let a1x = s.u128_xor(a1, s.u128_shr64(a1));
    let b1x = s.u128_xor(b1, s.u128_shr64(b1));
    *mid = s.u128_eor3(
        *mid,
        s.u128_clmul_lo_lo(a0x, b0x),
        s.u128_clmul_lo_lo(a1x, b1x),
    );
}

/// Reduce a vectorized Karatsuba accumulator `(lo, mid, hi)` into a single
/// scalar `F128` bit pattern. Because modular reduction is F2-linear, reducing
/// before folding saves two horizontal folds.
#[inline(always)]
fn fold_reduce_kara<S: Simd>(s: S, lo: S::U128, mid: S::U128, hi: S::U128, poly: S::U128) -> u128 {
    s.u128_xor_fold(reduce_kara(s, lo, mid, hi, poly))
}

#[inline(always)]
fn load_pairs<S: Simd>(s: S, slice: &[u128]) -> (S::U128, S::U128) {
    let l = S::U128_LANES;
    let v0 = s.u128_load(&slice[..l]);
    let v1 = s.u128_load(&slice[l..2 * l]);
    (s.u128_unzip_even(v0, v1), s.u128_unzip_odd(v0, v1))
}

// ---------------------------------------------------------------------------
// Scalar / small-batch operations
// ---------------------------------------------------------------------------

#[cfg(test)]
#[derive(Clone, Copy)]
pub(crate) struct Mul128 {
    pub a: u128,
    pub b: u128,
}

#[cfg(test)]
impl<S: Simd> Operation<S> for Mul128 {
    type Output = u128;

    #[inline(always)]
    fn portable(self, s: S) -> u128 {
        let poly = poly_vec(s);
        extract_lane0(
            s,
            mul_vec(s, s.u128_splat(self.a), s.u128_splat(self.b), poly),
        )
    }
}

#[cfg(test)]
#[derive(Clone, Copy)]
pub(crate) struct Square128 {
    pub a: u128,
}

#[cfg(test)]
impl<S: Simd> Operation<S> for Square128 {
    type Output = u128;

    #[inline(always)]
    fn portable(self, s: S) -> u128 {
        let poly = poly_vec(s);
        extract_lane0(s, square_vec(s, s.u128_splat(self.a), poly))
    }
}

/// Itoh-Tsujii inversion in `GF(2^128)`: 10 multiplications + 127 squarings.
#[allow(dead_code)]
#[derive(Clone, Copy)]
pub(crate) struct Inverse128 {
    pub a: u128,
}

impl<S: Simd> Operation<S> for Inverse128 {
    type Output = u128;

    #[inline(always)]
    fn portable(self, s: S) -> u128 {
        let poly = poly_vec(s);
        let x = s.u128_splat(self.a);
        let sq = |mut v: S::U128, n: usize| -> S::U128 {
            for _ in 0..n {
                v = square_vec(s, v, poly);
            }
            v
        };
        let mul = |u: S::U128, v: S::U128| -> S::U128 { mul_vec(s, u, v, poly) };
        let t2 = mul(sq(x, 1), x);
        let t3 = mul(sq(t2, 1), x);
        let t6 = mul(sq(t3, 3), t3);
        let t12 = mul(sq(t6, 6), t6);
        let t15 = mul(sq(t12, 3), t3);
        let t30 = mul(sq(t15, 15), t15);
        let t60 = mul(sq(t30, 30), t30);
        let t63 = mul(sq(t60, 3), t3);
        let t126 = mul(sq(t63, 63), t63);
        let t127 = mul(sq(t126, 1), x);
        extract_lane0(s, sq(t127, 1))
    }
}

#[cfg(test)]
pub(crate) struct AddProduct<'a> {
    pub acc: &'a mut [u128; 3],
    pub a: u128,
    pub b: u128,
}

#[cfg(test)]
impl<S: Simd> Operation<S> for AddProduct<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        let va = s.u128_splat(self.a);
        let vb = s.u128_splat(self.b);
        let ax = s.u128_xor(va, s.u128_shr64(va));
        let bx = s.u128_xor(vb, s.u128_shr64(vb));
        if S::U128_LANES == 1 {
            let lo = s.u128_xor(s.u128_load(&self.acc[0..1]), s.u128_clmul_lo_lo(va, vb));
            let mid = s.u128_xor(s.u128_load(&self.acc[1..2]), s.u128_clmul_lo_lo(ax, bx));
            let hi = s.u128_xor(s.u128_load(&self.acc[2..3]), s.u128_clmul_hi_hi(va, vb));
            s.u128_store(lo, &mut self.acc[0..1]);
            s.u128_store(mid, &mut self.acc[1..2]);
            s.u128_store(hi, &mut self.acc[2..3]);
            return;
        }
        self.acc[0] ^= extract_lane0(s, s.u128_clmul_lo_lo(va, vb));
        self.acc[1] ^= extract_lane0(s, s.u128_clmul_lo_lo(ax, bx));
        self.acc[2] ^= extract_lane0(s, s.u128_clmul_hi_hi(va, vb));
    }
}

#[cfg(test)]
#[derive(Clone, Copy)]
pub(crate) struct ReduceKaratsuba {
    pub parts: [u128; 3],
}

#[cfg(test)]
impl<S: Simd> Operation<S> for ReduceKaratsuba {
    type Output = u128;

    #[inline(always)]
    fn portable(self, s: S) -> u128 {
        let poly = poly_vec(s);
        let lo = s.u128_splat(self.parts[0]);
        let mid = s.u128_splat(self.parts[1]);
        let hi = s.u128_splat(self.parts[2]);
        extract_lane0(s, reduce_kara(s, lo, mid, hi, poly))
    }
}

#[derive(Clone, Copy)]
pub(crate) struct IndependentProducts<const N: usize> {
    pub a: [u128; N],
    pub b: [u128; N],
}

impl<const N: usize, S: Simd> Operation<S> for IndependentProducts<N> {
    type Output = [u128; N];

    #[inline(always)]
    fn portable(self, s: S) -> [u128; N] {
        let poly = poly_vec(s);
        let l = S::U128_LANES;
        let mut out = [0u128; N];
        let mut i = 0;
        while i + l <= N {
            let va = s.u128_load(&self.a[i..]);
            let vb = s.u128_load(&self.b[i..]);
            s.u128_store(mul_vec(s, va, vb, poly), &mut out[i..]);
            i += l;
        }
        if i < N {
            let va = load_tail(s, &self.a[i..]);
            let vb = load_tail(s, &self.b[i..]);
            store_tail(s, mul_vec(s, va, vb, poly), &mut out[i..]);
        }
        out
    }
}

#[derive(Clone, Copy)]
pub(crate) struct LowLimbProducts<const N: usize> {
    pub a: [u128; N],
    pub low: u64,
}

impl<const N: usize, S: Simd> Operation<S> for LowLimbProducts<N> {
    type Output = [u128; N];

    #[inline(always)]
    fn portable(self, s: S) -> [u128; N] {
        let poly = poly_vec(s);
        let vlow = s.u128_splat(dup_low(self.low));
        let l = S::U128_LANES;
        let mut out = [0u128; N];
        let mut i = 0;
        while i + l <= N {
            let va = s.u128_load(&self.a[i..]);
            s.u128_store(mul_short(s, va, vlow, poly), &mut out[i..]);
            i += l;
        }
        if i < N {
            let va = load_tail(s, &self.a[i..]);
            store_tail(s, mul_short(s, va, vlow, poly), &mut out[i..]);
        }
        out
    }
}

// ---------------------------------------------------------------------------
// ProductSum bulk accumulation
// ---------------------------------------------------------------------------

pub(crate) struct AddPairs<'a> {
    pub acc: &'a mut [u128; 3],
    pub a: &'a [u128],
    pub b: &'a [u128],
}

impl<S: Simd> Operation<S> for AddPairs<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        debug_assert_eq!(self.a.len(), self.b.len());
        let len = self.a.len();
        let l = S::U128_LANES;
        let zero = s.u128_zero();
        let mut lo0 = zero;
        let mut m0 = zero;
        let mut hi0 = zero;
        let mut lo1 = zero;
        let mut m1 = zero;
        let mut hi1 = zero;

        let mut i = 0;
        while i + 4 * l <= len {
            let a0 = s.u128_load(&self.a[i..]);
            let b0 = s.u128_load(&self.b[i..]);
            let a1 = s.u128_load(&self.a[i + l..]);
            let b1 = s.u128_load(&self.b[i + l..]);
            let a2 = s.u128_load(&self.a[i + 2 * l..]);
            let b2 = s.u128_load(&self.b[i + 2 * l..]);
            let a3 = s.u128_load(&self.a[i + 3 * l..]);
            let b3 = s.u128_load(&self.b[i + 3 * l..]);
            acc_kara2(s, &mut lo0, &mut m0, &mut hi0, a0, b0, a2, b2);
            acc_kara2(s, &mut lo1, &mut m1, &mut hi1, a1, b1, a3, b3);
            i += 4 * l;
        }
        while i + 2 * l <= len {
            let a0 = s.u128_load(&self.a[i..]);
            let b0 = s.u128_load(&self.b[i..]);
            let a1 = s.u128_load(&self.a[i + l..]);
            let b1 = s.u128_load(&self.b[i + l..]);
            acc_kara2(s, &mut lo0, &mut m0, &mut hi0, a0, b0, a1, b1);
            i += 2 * l;
        }
        while i + l <= len {
            let a0 = s.u128_load(&self.a[i..]);
            let b0 = s.u128_load(&self.b[i..]);
            acc_kara(s, &mut lo0, &mut m0, &mut hi0, a0, b0);
            i += l;
        }
        if i < len {
            let a0 = load_tail(s, &self.a[i..]);
            let b0 = load_tail(s, &self.b[i..]);
            acc_kara(s, &mut lo0, &mut m0, &mut hi0, a0, b0);
        }

        self.acc[0] ^= s.u128_xor_fold(s.u128_xor(lo0, lo1));
        self.acc[1] ^= s.u128_xor_fold(s.u128_xor(m0, m1));
        self.acc[2] ^= s.u128_xor_fold(s.u128_xor(hi0, hi1));
    }
}

// ---------------------------------------------------------------------------
// Slice / scalar kernels
// ---------------------------------------------------------------------------

pub(crate) struct MulSlices<'a> {
    pub a: &'a [u128],
    pub b: &'a [u128],
    pub out: &'a mut [u128],
}

impl<S: Simd> Operation<S> for MulSlices<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        debug_assert_eq!(self.a.len(), self.b.len());
        debug_assert_eq!(self.a.len(), self.out.len());
        let poly = poly_vec(s);
        let len = self.a.len();
        let l = S::U128_LANES;
        let mut i = 0;
        while i + 2 * l <= len {
            let a0 = s.u128_load(&self.a[i..]);
            let b0 = s.u128_load(&self.b[i..]);
            let a1 = s.u128_load(&self.a[i + l..]);
            let b1 = s.u128_load(&self.b[i + l..]);
            s.u128_store(mul_vec(s, a0, b0, poly), &mut self.out[i..]);
            s.u128_store(mul_vec(s, a1, b1, poly), &mut self.out[i + l..]);
            i += 2 * l;
        }
        while i + l <= len {
            let a0 = s.u128_load(&self.a[i..]);
            let b0 = s.u128_load(&self.b[i..]);
            s.u128_store(mul_vec(s, a0, b0, poly), &mut self.out[i..]);
            i += l;
        }
        if i < len {
            let a0 = load_tail(s, &self.a[i..]);
            let b0 = load_tail(s, &self.b[i..]);
            store_tail(s, mul_vec(s, a0, b0, poly), &mut self.out[i..]);
        }
    }
}

pub(crate) struct MulAssignSlice<'a> {
    pub a: &'a mut [u128],
    pub b: &'a [u128],
}

impl<S: Simd> Operation<S> for MulAssignSlice<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        debug_assert_eq!(self.a.len(), self.b.len());
        let poly = poly_vec(s);
        let len = self.a.len();
        let l = S::U128_LANES;
        let mut i = 0;
        while i + 2 * l <= len {
            let a0 = s.u128_load(&self.a[i..]);
            let b0 = s.u128_load(&self.b[i..]);
            let a1 = s.u128_load(&self.a[i + l..]);
            let b1 = s.u128_load(&self.b[i + l..]);
            s.u128_store(mul_vec(s, a0, b0, poly), &mut self.a[i..]);
            s.u128_store(mul_vec(s, a1, b1, poly), &mut self.a[i + l..]);
            i += 2 * l;
        }
        while i + l <= len {
            let a0 = s.u128_load(&self.a[i..]);
            let b0 = s.u128_load(&self.b[i..]);
            s.u128_store(mul_vec(s, a0, b0, poly), &mut self.a[i..]);
            i += l;
        }
        if i < len {
            let a0 = load_tail(s, &self.a[i..]);
            let b0 = load_tail(s, &self.b[i..]);
            store_tail(s, mul_vec(s, a0, b0, poly), &mut self.a[i..]);
        }
    }
}

pub(crate) struct SquareSlice<'a> {
    pub src: &'a [u128],
    pub dst: &'a mut [u128],
}

impl<S: Simd> Operation<S> for SquareSlice<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        debug_assert_eq!(self.src.len(), self.dst.len());
        let poly = poly_vec(s);
        let len = self.src.len();
        let l = S::U128_LANES;
        let mut i = 0;
        while i + 2 * l <= len {
            let a0 = s.u128_load(&self.src[i..]);
            let a1 = s.u128_load(&self.src[i + l..]);
            s.u128_store(square_vec(s, a0, poly), &mut self.dst[i..]);
            s.u128_store(square_vec(s, a1, poly), &mut self.dst[i + l..]);
            i += 2 * l;
        }
        while i + l <= len {
            let a0 = s.u128_load(&self.src[i..]);
            s.u128_store(square_vec(s, a0, poly), &mut self.dst[i..]);
            i += l;
        }
        if i < len {
            let a0 = load_tail(s, &self.src[i..]);
            store_tail(s, square_vec(s, a0, poly), &mut self.dst[i..]);
        }
    }
}

pub(crate) struct MulScalarInto<'a> {
    pub src: &'a [u128],
    pub dst: &'a mut [u128],
    pub scalar: u128,
}

impl<S: Simd> Operation<S> for MulScalarInto<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        debug_assert_eq!(self.src.len(), self.dst.len());
        let poly = poly_vec(s);
        let len = self.src.len();
        let l = S::U128_LANES;
        let mut i = 0;
        if self.scalar >> 64 == 0 {
            let vlow = s.u128_splat(dup_low(self.scalar as u64));
            while i + 2 * l <= len {
                let a0 = s.u128_load(&self.src[i..]);
                let a1 = s.u128_load(&self.src[i + l..]);
                s.u128_store(mul_short(s, a0, vlow, poly), &mut self.dst[i..]);
                s.u128_store(mul_short(s, a1, vlow, poly), &mut self.dst[i + l..]);
                i += 2 * l;
            }
            while i + l <= len {
                let a0 = s.u128_load(&self.src[i..]);
                s.u128_store(mul_short(s, a0, vlow, poly), &mut self.dst[i..]);
                i += l;
            }
            if i < len {
                let a0 = load_tail(s, &self.src[i..]);
                store_tail(s, mul_short(s, a0, vlow, poly), &mut self.dst[i..]);
            }
            return;
        }
        let rf = precompute_rf(s, s.u128_splat(self.scalar), poly);
        while i + 2 * l <= len {
            let a0 = s.u128_load(&self.src[i..]);
            let a1 = s.u128_load(&self.src[i + l..]);
            s.u128_store(mul_rf(s, a0, rf, poly), &mut self.dst[i..]);
            s.u128_store(mul_rf(s, a1, rf, poly), &mut self.dst[i + l..]);
            i += 2 * l;
        }
        while i + l <= len {
            let a0 = s.u128_load(&self.src[i..]);
            s.u128_store(mul_rf(s, a0, rf, poly), &mut self.dst[i..]);
            i += l;
        }
        if i < len {
            let a0 = load_tail(s, &self.src[i..]);
            store_tail(s, mul_rf(s, a0, rf, poly), &mut self.dst[i..]);
        }
    }
}

pub(crate) struct MulScalarInPlace<'a> {
    pub data: &'a mut [u128],
    pub scalar: u128,
}

impl<S: Simd> Operation<S> for MulScalarInPlace<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        let poly = poly_vec(s);
        let len = self.data.len();
        let l = S::U128_LANES;
        let mut i = 0;
        if self.scalar >> 64 == 0 {
            let vlow = s.u128_splat(dup_low(self.scalar as u64));
            while i + 2 * l <= len {
                let a0 = s.u128_load(&self.data[i..]);
                let a1 = s.u128_load(&self.data[i + l..]);
                s.u128_store(mul_short(s, a0, vlow, poly), &mut self.data[i..]);
                s.u128_store(mul_short(s, a1, vlow, poly), &mut self.data[i + l..]);
                i += 2 * l;
            }
            while i + l <= len {
                let a0 = s.u128_load(&self.data[i..]);
                s.u128_store(mul_short(s, a0, vlow, poly), &mut self.data[i..]);
                i += l;
            }
            if i < len {
                let a0 = load_tail(s, &self.data[i..]);
                store_tail(s, mul_short(s, a0, vlow, poly), &mut self.data[i..]);
            }
            return;
        }
        let rf = precompute_rf(s, s.u128_splat(self.scalar), poly);
        while i + 2 * l <= len {
            let a0 = s.u128_load(&self.data[i..]);
            let a1 = s.u128_load(&self.data[i + l..]);
            s.u128_store(mul_rf(s, a0, rf, poly), &mut self.data[i..]);
            s.u128_store(mul_rf(s, a1, rf, poly), &mut self.data[i + l..]);
            i += 2 * l;
        }
        while i + l <= len {
            let a0 = s.u128_load(&self.data[i..]);
            s.u128_store(mul_rf(s, a0, rf, poly), &mut self.data[i..]);
            i += l;
        }
        if i < len {
            let a0 = load_tail(s, &self.data[i..]);
            store_tail(s, mul_rf(s, a0, rf, poly), &mut self.data[i..]);
        }
    }
}

pub(crate) struct MulAndXorScalar<'a> {
    pub lo: &'a mut [u128],
    pub hi: &'a mut [u128],
    pub scalar: u128,
}

impl<S: Simd> Operation<S> for MulAndXorScalar<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        debug_assert_eq!(self.lo.len(), self.hi.len());
        let poly = poly_vec(s);
        let len = self.lo.len();
        let l = S::U128_LANES;
        let mut i = 0;
        if self.scalar >> 64 == 0 {
            let vlow = s.u128_splat(dup_low(self.scalar as u64));
            while i + 2 * l <= len {
                let a0 = s.u128_load(&self.lo[i..]);
                let a1 = s.u128_load(&self.lo[i + l..]);
                let h0 = mul_short(s, a0, vlow, poly);
                let h1 = mul_short(s, a1, vlow, poly);
                s.u128_store(s.u128_xor(a0, h0), &mut self.lo[i..]);
                s.u128_store(s.u128_xor(a1, h1), &mut self.lo[i + l..]);
                s.u128_store(h0, &mut self.hi[i..]);
                s.u128_store(h1, &mut self.hi[i + l..]);
                i += 2 * l;
            }
            while i + l <= len {
                let a0 = s.u128_load(&self.lo[i..]);
                let h0 = mul_short(s, a0, vlow, poly);
                s.u128_store(s.u128_xor(a0, h0), &mut self.lo[i..]);
                s.u128_store(h0, &mut self.hi[i..]);
                i += l;
            }
            if i < len {
                let a0 = load_tail(s, &self.lo[i..]);
                let h0 = mul_short(s, a0, vlow, poly);
                store_tail(s, s.u128_xor(a0, h0), &mut self.lo[i..]);
                store_tail(s, h0, &mut self.hi[i..]);
            }
            return;
        }
        let rf = precompute_rf(s, s.u128_splat(self.scalar), poly);
        while i + 2 * l <= len {
            let a0 = s.u128_load(&self.lo[i..]);
            let a1 = s.u128_load(&self.lo[i + l..]);
            let h0 = mul_rf(s, a0, rf, poly);
            let h1 = mul_rf(s, a1, rf, poly);
            s.u128_store(s.u128_xor(a0, h0), &mut self.lo[i..]);
            s.u128_store(s.u128_xor(a1, h1), &mut self.lo[i + l..]);
            s.u128_store(h0, &mut self.hi[i..]);
            s.u128_store(h1, &mut self.hi[i + l..]);
            i += 2 * l;
        }
        while i + l <= len {
            let a0 = s.u128_load(&self.lo[i..]);
            let h0 = mul_rf(s, a0, rf, poly);
            s.u128_store(s.u128_xor(a0, h0), &mut self.lo[i..]);
            s.u128_store(h0, &mut self.hi[i..]);
            i += l;
        }
        if i < len {
            let a0 = load_tail(s, &self.lo[i..]);
            let h0 = mul_rf(s, a0, rf, poly);
            store_tail(s, s.u128_xor(a0, h0), &mut self.lo[i..]);
            store_tail(s, h0, &mut self.hi[i..]);
        }
    }
}

pub(crate) struct MulAddScalarInto<'a> {
    pub lo: &'a [u128],
    pub hi: &'a [u128],
    pub out: &'a mut [u128],
    pub scalar: u128,
}

impl<S: Simd> Operation<S> for MulAddScalarInto<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        debug_assert_eq!(self.lo.len(), self.hi.len());
        debug_assert_eq!(self.lo.len(), self.out.len());
        let poly = poly_vec(s);
        let len = self.lo.len();
        let l = S::U128_LANES;
        let mut i = 0;
        if self.scalar >> 64 == 0 {
            let vlow = s.u128_splat(dup_low(self.scalar as u64));
            while i + l <= len {
                let vlo = s.u128_load(&self.lo[i..]);
                let vhi = s.u128_load(&self.hi[i..]);
                s.u128_store(mul_short_add(s, vlo, vhi, vlow, poly), &mut self.out[i..]);
                i += l;
            }
            if i < len {
                let vlo = load_tail(s, &self.lo[i..]);
                let vhi = load_tail(s, &self.hi[i..]);
                store_tail(
                    s,
                    mul_short_add(s, vlo, vhi, vlow, poly),
                    &mut self.out[i..],
                );
            }
            return;
        }
        let rf = precompute_rf(s, s.u128_splat(self.scalar), poly);
        while i + 2 * l <= len {
            let l0 = s.u128_load(&self.lo[i..]);
            let h0 = s.u128_load(&self.hi[i..]);
            let l1 = s.u128_load(&self.lo[i + l..]);
            let h1 = s.u128_load(&self.hi[i + l..]);
            s.u128_store(mul_rf_add(s, l0, h0, rf, poly), &mut self.out[i..]);
            s.u128_store(mul_rf_add(s, l1, h1, rf, poly), &mut self.out[i + l..]);
            i += 2 * l;
        }
        while i + l <= len {
            let vlo = s.u128_load(&self.lo[i..]);
            let vhi = s.u128_load(&self.hi[i..]);
            s.u128_store(mul_rf_add(s, vlo, vhi, rf, poly), &mut self.out[i..]);
            i += l;
        }
        if i < len {
            let vlo = load_tail(s, &self.lo[i..]);
            let vhi = load_tail(s, &self.hi[i..]);
            store_tail(s, mul_rf_add(s, vlo, vhi, rf, poly), &mut self.out[i..]);
        }
    }
}

pub(crate) struct BindPairsInPlace<'a> {
    pub values: &'a mut [u128],
    pub x: u128,
}

impl<S: Simd> Operation<S> for BindPairsInPlace<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        let half = self.values.len() / 2;
        let poly = poly_vec(s);
        let l = S::U128_LANES;
        let mut i = 0;
        if self.x >> 64 == 0 {
            let vlow = s.u128_splat(dup_low(self.x as u64));
            while i + l <= half {
                let (lo, hi) = load_pairs(s, &self.values[2 * i..]);
                let res = mul_short_add(s, lo, s.u128_xor(lo, hi), vlow, poly);
                s.u128_store(res, &mut self.values[i..]);
                i += l;
            }
            while i < half {
                let lo = s.u128_splat(self.values[2 * i]);
                let hi = s.u128_splat(self.values[2 * i + 1]);
                self.values[i] =
                    extract_lane0(s, mul_short_add(s, lo, s.u128_xor(lo, hi), vlow, poly));
                i += 1;
            }
            return;
        }
        let rf = precompute_rf(s, s.u128_splat(self.x), poly);
        while i + 2 * l <= half {
            let (lo0, hi0) = load_pairs(s, &self.values[2 * i..]);
            let (lo1, hi1) = load_pairs(s, &self.values[2 * (i + l)..]);
            let r0 = mul_rf_add(s, lo0, s.u128_xor(lo0, hi0), rf, poly);
            let r1 = mul_rf_add(s, lo1, s.u128_xor(lo1, hi1), rf, poly);
            s.u128_store(r0, &mut self.values[i..]);
            s.u128_store(r1, &mut self.values[i + l..]);
            i += 2 * l;
        }
        while i + l <= half {
            let (lo, hi) = load_pairs(s, &self.values[2 * i..]);
            let res = mul_rf_add(s, lo, s.u128_xor(lo, hi), rf, poly);
            s.u128_store(res, &mut self.values[i..]);
            i += l;
        }
        while i < half {
            let lo = s.u128_splat(self.values[2 * i]);
            let hi = s.u128_splat(self.values[2 * i + 1]);
            self.values[i] = extract_lane0(s, mul_rf_add(s, lo, s.u128_xor(lo, hi), rf, poly));
            i += 1;
        }
    }
}

pub(crate) struct BindHalvesInPlace<'a> {
    pub lo: &'a mut [u128],
    pub hi: &'a [u128],
    pub x: u128,
}

impl<S: Simd> Operation<S> for BindHalvesInPlace<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        debug_assert_eq!(self.lo.len(), self.hi.len());
        let len = self.lo.len();
        let poly = poly_vec(s);
        let l = S::U128_LANES;
        let mut i = 0;
        if self.x >> 64 == 0 {
            let vlow = s.u128_splat(dup_low(self.x as u64));
            while i + l <= len {
                let vlo = s.u128_load(&self.lo[i..]);
                let vhi = s.u128_load(&self.hi[i..]);
                let res = mul_short_add(s, vlo, s.u128_xor(vlo, vhi), vlow, poly);
                s.u128_store(res, &mut self.lo[i..]);
                i += l;
            }
            if i < len {
                let vlo = load_tail(s, &self.lo[i..]);
                let vhi = load_tail(s, &self.hi[i..]);
                let res = mul_short_add(s, vlo, s.u128_xor(vlo, vhi), vlow, poly);
                store_tail(s, res, &mut self.lo[i..]);
            }
            return;
        }
        let rf = precompute_rf(s, s.u128_splat(self.x), poly);
        while i + 2 * l <= len {
            let l0 = s.u128_load(&self.lo[i..]);
            let h0 = s.u128_load(&self.hi[i..]);
            let l1 = s.u128_load(&self.lo[i + l..]);
            let h1 = s.u128_load(&self.hi[i + l..]);
            s.u128_store(
                mul_rf_add(s, l0, s.u128_xor(l0, h0), rf, poly),
                &mut self.lo[i..],
            );
            s.u128_store(
                mul_rf_add(s, l1, s.u128_xor(l1, h1), rf, poly),
                &mut self.lo[i + l..],
            );
            i += 2 * l;
        }
        while i + l <= len {
            let vlo = s.u128_load(&self.lo[i..]);
            let vhi = s.u128_load(&self.hi[i..]);
            let res = mul_rf_add(s, vlo, s.u128_xor(vlo, vhi), rf, poly);
            s.u128_store(res, &mut self.lo[i..]);
            i += l;
        }
        if i < len {
            let vlo = load_tail(s, &self.lo[i..]);
            let vhi = load_tail(s, &self.hi[i..]);
            let res = mul_rf_add(s, vlo, s.u128_xor(vlo, vhi), rf, poly);
            store_tail(s, res, &mut self.lo[i..]);
        }
    }
}

// ---------------------------------------------------------------------------
// Sumcheck / BEEP / DEEP kernels
// ---------------------------------------------------------------------------

pub(crate) struct SumcheckDotRound<'a> {
    pub a: &'a [u128],
    pub b: &'a [u128],
}

impl<S: Simd> Operation<S> for SumcheckDotRound<'_> {
    type Output = [u128; 2];

    #[inline(always)]
    fn portable(self, s: S) -> [u128; 2] {
        debug_assert_eq!(self.a.len(), self.b.len());
        let len = self.a.len();
        let l = S::U128_LANES;
        let zero = s.u128_zero();
        let mut e_lo = zero;
        let mut e_m = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_m = zero;
        let mut q_hi = zero;

        let mut i = 0;
        while i + 2 * l <= len {
            let (a0, a1) = load_pairs(s, &self.a[i..]);
            let (b0, b1) = load_pairs(s, &self.b[i..]);
            acc_kara(s, &mut e_lo, &mut e_m, &mut e_hi, a0, b0);
            acc_kara(
                s,
                &mut q_lo,
                &mut q_m,
                &mut q_hi,
                s.u128_xor(a0, a1),
                s.u128_xor(b0, b1),
            );
            i += 2 * l;
        }
        if i < len {
            let mut a0_buf = [0u128; MAX_LANES];
            let mut a1_buf = [0u128; MAX_LANES];
            let mut b0_buf = [0u128; MAX_LANES];
            let mut b1_buf = [0u128; MAX_LANES];
            let mut lane = 0;
            while i < len {
                a0_buf[lane] = self.a[i];
                b0_buf[lane] = self.b[i];
                if i + 1 < len {
                    a1_buf[lane] = self.a[i + 1];
                    b1_buf[lane] = self.b[i + 1];
                }
                i += 2;
                lane += 1;
            }
            let a0 = s.u128_load(&a0_buf[..l]);
            let a1 = s.u128_load(&a1_buf[..l]);
            let b0 = s.u128_load(&b0_buf[..l]);
            let b1 = s.u128_load(&b1_buf[..l]);
            acc_kara(s, &mut e_lo, &mut e_m, &mut e_hi, a0, b0);
            acc_kara(
                s,
                &mut q_lo,
                &mut q_m,
                &mut q_hi,
                s.u128_xor(a0, a1),
                s.u128_xor(b0, b1),
            );
        }

        let poly = poly_vec(s);
        [
            fold_reduce_kara(s, e_lo, e_m, e_hi, poly),
            fold_reduce_kara(s, q_lo, q_m, q_hi, poly),
        ]
    }
}

pub(crate) struct FoldSumcheckDotRound<'a> {
    pub left: &'a mut [u128],
    pub right: &'a mut [u128],
    pub at: u128,
}

impl<S: Simd> Operation<S> for FoldSumcheckDotRound<'_> {
    type Output = [u128; 2];

    #[inline(always)]
    fn portable(self, s: S) -> [u128; 2] {
        debug_assert_eq!(self.left.len(), self.right.len());
        let len = self.left.len();
        let poly = poly_vec(s);
        let rf = precompute_rf(s, s.u128_splat(self.at), poly);
        let l = S::U128_LANES;
        let zero = s.u128_zero();
        let mut e_lo = zero;
        let mut e_m = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_m = zero;
        let mut q_hi = zero;

        let interp = |lo: S::U128, hi: S::U128| mul_rf_add(s, lo, s.u128_xor(lo, hi), rf, poly);

        let mut i = 0;
        while i + 4 * l <= len {
            let (le0, lo0) = load_pairs(s, &self.left[i..]);
            let (le1, lo1) = load_pairs(s, &self.left[i + 2 * l..]);
            let (re0, ro0) = load_pairs(s, &self.right[i..]);
            let (re1, ro1) = load_pairs(s, &self.right[i + 2 * l..]);

            let lf0 = interp(le0, lo0);
            let lf1 = interp(le1, lo1);
            let rf0 = interp(re0, ro0);
            let rf1 = interp(re1, ro1);

            let out = i / 2;
            s.u128_store(lf0, &mut self.left[out..]);
            s.u128_store(lf1, &mut self.left[out + l..]);
            s.u128_store(rf0, &mut self.right[out..]);
            s.u128_store(rf1, &mut self.right[out + l..]);

            let a0 = s.u128_unzip_even(lf0, lf1);
            let a1 = s.u128_unzip_odd(lf0, lf1);
            let b0 = s.u128_unzip_even(rf0, rf1);
            let b1 = s.u128_unzip_odd(rf0, rf1);

            acc_kara(s, &mut e_lo, &mut e_m, &mut e_hi, a0, b0);
            acc_kara(
                s,
                &mut q_lo,
                &mut q_m,
                &mut q_hi,
                s.u128_xor(a0, a1),
                s.u128_xor(b0, b1),
            );
            i += 4 * l;
        }

        if i < len {
            let mut a0_buf = [0u128; MAX_LANES];
            let mut a1_buf = [0u128; MAX_LANES];
            let mut b0_buf = [0u128; MAX_LANES];
            let mut b1_buf = [0u128; MAX_LANES];
            let mut lane = 0;
            while i < len {
                let l0 = self.left[i];
                let l1 = if i + 1 < len { self.left[i + 1] } else { 0 };
                let r0 = self.right[i];
                let r1 = if i + 1 < len { self.right[i + 1] } else { 0 };
                let a0_s = extract_lane0(s, interp(s.u128_splat(l0), s.u128_splat(l1)));
                let b0_s = extract_lane0(s, interp(s.u128_splat(r0), s.u128_splat(r1)));
                self.left[i / 2] = a0_s;
                self.right[i / 2] = b0_s;
                let (a1_s, b1_s) = if i + 2 < len {
                    let l2 = self.left[i + 2];
                    let l3 = if i + 3 < len { self.left[i + 3] } else { 0 };
                    let r2 = self.right[i + 2];
                    let r3 = if i + 3 < len { self.right[i + 3] } else { 0 };
                    let a1_v = extract_lane0(s, interp(s.u128_splat(l2), s.u128_splat(l3)));
                    let b1_v = extract_lane0(s, interp(s.u128_splat(r2), s.u128_splat(r3)));
                    self.left[i / 2 + 1] = a1_v;
                    self.right[i / 2 + 1] = b1_v;
                    (a1_v, b1_v)
                } else {
                    (0, 0)
                };
                a0_buf[lane] = a0_s;
                a1_buf[lane] = a1_s;
                b0_buf[lane] = b0_s;
                b1_buf[lane] = b1_s;
                i += 4;
                lane += 1;
            }
            let a0 = s.u128_load(&a0_buf[..l]);
            let a1 = s.u128_load(&a1_buf[..l]);
            let b0 = s.u128_load(&b0_buf[..l]);
            let b1 = s.u128_load(&b1_buf[..l]);
            acc_kara(s, &mut e_lo, &mut e_m, &mut e_hi, a0, b0);
            acc_kara(
                s,
                &mut q_lo,
                &mut q_m,
                &mut q_hi,
                s.u128_xor(a0, a1),
                s.u128_xor(b0, b1),
            );
        }

        [
            fold_reduce_kara(s, e_lo, e_m, e_hi, poly),
            fold_reduce_kara(s, q_lo, q_m, q_hi, poly),
        ]
    }
}

pub(crate) struct DotInterleavedPairs<'a> {
    pub pairs: &'a [u128],
    pub weights: &'a [u128],
}

impl<S: Simd> Operation<S> for DotInterleavedPairs<'_> {
    type Output = [u128; 2];

    #[inline(always)]
    fn portable(self, s: S) -> [u128; 2] {
        let len = (self.pairs.len() / 2).min(self.weights.len());
        let l = S::U128_LANES;
        let zero = s.u128_zero();
        let mut lo0 = zero;
        let mut m0 = zero;
        let mut hi0 = zero;
        let mut lo1 = zero;
        let mut m1 = zero;
        let mut hi1 = zero;

        let mut i = 0;
        while i + l <= len {
            let (p0, p1) = load_pairs(s, &self.pairs[2 * i..]);
            let w = s.u128_load(&self.weights[i..]);
            let wx = s.u128_xor(w, s.u128_shr64(w));
            let p0x = s.u128_xor(p0, s.u128_shr64(p0));
            let p1x = s.u128_xor(p1, s.u128_shr64(p1));
            acc_kara_pre(s, &mut lo0, &mut m0, &mut hi0, p0, p0x, w, wx);
            acc_kara_pre(s, &mut lo1, &mut m1, &mut hi1, p1, p1x, w, wx);
            i += l;
        }
        if i < len {
            let mut p0_buf = [0u128; MAX_LANES];
            let mut p1_buf = [0u128; MAX_LANES];
            let mut w_buf = [0u128; MAX_LANES];
            for k in 0..(len - i) {
                p0_buf[k] = self.pairs[2 * (i + k)];
                p1_buf[k] = self.pairs[2 * (i + k) + 1];
                w_buf[k] = self.weights[i + k];
            }
            let p0 = s.u128_load(&p0_buf[..l]);
            let p1 = s.u128_load(&p1_buf[..l]);
            let w = s.u128_load(&w_buf[..l]);
            let wx = s.u128_xor(w, s.u128_shr64(w));
            let p0x = s.u128_xor(p0, s.u128_shr64(p0));
            let p1x = s.u128_xor(p1, s.u128_shr64(p1));
            acc_kara_pre(s, &mut lo0, &mut m0, &mut hi0, p0, p0x, w, wx);
            acc_kara_pre(s, &mut lo1, &mut m1, &mut hi1, p1, p1x, w, wx);
        }

        let poly = poly_vec(s);
        [
            fold_reduce_kara(s, lo0, m0, hi0, poly),
            fold_reduce_kara(s, lo1, m1, hi1, poly),
        ]
    }
}

pub(crate) struct BatchWeights<'a> {
    pub weights: &'a mut [u128],
    pub gamma: &'a [u128],
    pub rows: &'a [&'a [u128]],
}

impl<S: Simd> Operation<S> for BatchWeights<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        let len = self.weights.len();
        let nrows = self.rows.len();
        let poly = poly_vec(s);
        let l = S::U128_LANES;
        let rf0 = precompute_rf(s, s.u128_splat(self.gamma[0]), poly);

        let zero_rf = RfScalar {
            bc0: s.u128_zero(),
            bc1: s.u128_zero(),
        };
        let mut rfs = [zero_rf; 16];
        let cached = nrows.min(16);
        for (r, slot) in rfs[..cached].iter_mut().enumerate() {
            *slot = precompute_rf(s, s.u128_splat(self.gamma[1 + r]), poly);
        }

        let mut i = 0;
        while i + l <= len {
            let (mut al, mut ah) = init_rf(s, s.u128_load(&self.weights[i..]), rf0);
            for (r, &rf) in rfs[..cached].iter().enumerate() {
                acc_rf(s, &mut al, &mut ah, s.u128_load(&self.rows[r][i..]), rf);
            }
            for r in cached..nrows {
                let rf = precompute_rf(s, s.u128_splat(self.gamma[1 + r]), poly);
                acc_rf(s, &mut al, &mut ah, s.u128_load(&self.rows[r][i..]), rf);
            }
            s.u128_store(reduce_rf(s, al, ah, poly), &mut self.weights[i..]);
            i += l;
        }
        if i < len {
            let (mut al, mut ah) = init_rf(s, load_tail(s, &self.weights[i..]), rf0);
            for (r, &rf) in rfs[..cached].iter().enumerate() {
                acc_rf(s, &mut al, &mut ah, load_tail(s, &self.rows[r][i..]), rf);
            }
            for r in cached..nrows {
                let rf = precompute_rf(s, s.u128_splat(self.gamma[1 + r]), poly);
                acc_rf(s, &mut al, &mut ah, load_tail(s, &self.rows[r][i..]), rf);
            }
            store_tail(s, reduce_rf(s, al, ah, poly), &mut self.weights[i..]);
        }
    }
}

pub(crate) struct BatchInterleaved<'a> {
    pub weights: &'a mut [u128],
    pub gamma0: u128,
    pub factors: &'a [(&'a [u128], &'a [u128])],
    pub lanes: usize,
}

impl<S: Simd> Operation<S> for BatchInterleaved<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        let poly = poly_vec(s);
        let l = S::U128_LANES;
        let rf0 = precompute_rf(s, s.u128_splat(self.gamma0), poly);
        let nf = self.factors.len();
        let zero_rf = RfScalar {
            bc0: s.u128_zero(),
            bc1: s.u128_zero(),
        };
        let mut rfs = [zero_rf; 16];
        let cached = nf.min(16);

        for (i, chunk) in self.weights.chunks_exact_mut(self.lanes).enumerate() {
            for (f, slot) in rfs[..cached].iter_mut().enumerate() {
                *slot = precompute_rf(s, s.u128_splat(self.factors[f].0[i]), poly);
            }
            let mut j = 0;
            while j + l <= self.lanes {
                let (mut al, mut ah) = init_rf(s, s.u128_load(&chunk[j..]), rf0);
                for (f, &rf) in rfs[..cached].iter().enumerate() {
                    acc_rf(
                        s,
                        &mut al,
                        &mut ah,
                        s.u128_load(&self.factors[f].1[j..]),
                        rf,
                    );
                }
                for &(outer, powers) in &self.factors[cached..] {
                    let rf = precompute_rf(s, s.u128_splat(outer[i]), poly);
                    acc_rf(s, &mut al, &mut ah, s.u128_load(&powers[j..]), rf);
                }
                s.u128_store(reduce_rf(s, al, ah, poly), &mut chunk[j..]);
                j += l;
            }
            if j < self.lanes {
                let (mut al, mut ah) = init_rf(s, load_tail(s, &chunk[j..]), rf0);
                for (f, &rf) in rfs[..cached].iter().enumerate() {
                    acc_rf(
                        s,
                        &mut al,
                        &mut ah,
                        load_tail(s, &self.factors[f].1[j..self.lanes]),
                        rf,
                    );
                }
                for &(outer, powers) in &self.factors[cached..] {
                    let rf = precompute_rf(s, s.u128_splat(outer[i]), poly);
                    acc_rf(
                        s,
                        &mut al,
                        &mut ah,
                        load_tail(s, &powers[j..self.lanes]),
                        rf,
                    );
                }
                store_tail(s, reduce_rf(s, al, ah, poly), &mut chunk[j..]);
            }
        }
    }
}

pub(crate) struct BindAndBatchWeights<'a> {
    pub weights: &'a mut [u128],
    pub x: u128,
    pub gamma: &'a [u128],
    pub rows: &'a [&'a [u128]],
}

impl<S: Simd> Operation<S> for BindAndBatchWeights<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        let half = self.weights.len() / 2;
        let nrows = self.rows.len();
        let poly = poly_vec(s);
        let l = S::U128_LANES;
        let g0 = s.u128_splat(self.gamma[0]);
        let vx = s.u128_splat(self.x);
        let c_odd = mul_vec(s, g0, vx, poly);
        let c_even = s.u128_xor(g0, c_odd);
        let rf_even = precompute_rf(s, c_even, poly);
        let rf_odd = precompute_rf(s, c_odd, poly);

        let zero_rf = RfScalar {
            bc0: s.u128_zero(),
            bc1: s.u128_zero(),
        };
        let mut rfs = [zero_rf; 16];
        let cached = nrows.min(16);
        for (r, slot) in rfs[..cached].iter_mut().enumerate() {
            *slot = precompute_rf(s, s.u128_splat(self.gamma[1 + r]), poly);
        }

        let mut i = 0;
        while i + l <= half {
            let (we, wo) = load_pairs(s, &self.weights[2 * i..]);
            let (mut al, mut ah) = init_rf(s, we, rf_even);
            acc_rf(s, &mut al, &mut ah, wo, rf_odd);
            for (r, &rf) in rfs[..cached].iter().enumerate() {
                acc_rf(s, &mut al, &mut ah, s.u128_load(&self.rows[r][i..]), rf);
            }
            for r in cached..nrows {
                let rf = precompute_rf(s, s.u128_splat(self.gamma[1 + r]), poly);
                acc_rf(s, &mut al, &mut ah, s.u128_load(&self.rows[r][i..]), rf);
            }
            s.u128_store(reduce_rf(s, al, ah, poly), &mut self.weights[i..]);
            i += l;
        }
        if i < half {
            let rem = half - i;
            let mut we_buf = [0u128; MAX_LANES];
            let mut wo_buf = [0u128; MAX_LANES];
            for k in 0..rem {
                we_buf[k] = self.weights[2 * (i + k)];
                wo_buf[k] = self.weights[2 * (i + k) + 1];
            }
            let (mut al, mut ah) = init_rf(s, s.u128_load(&we_buf[..l]), rf_even);
            acc_rf(s, &mut al, &mut ah, s.u128_load(&wo_buf[..l]), rf_odd);
            for (r, &rf) in rfs[..cached].iter().enumerate() {
                acc_rf(
                    s,
                    &mut al,
                    &mut ah,
                    load_tail(s, &self.rows[r][i..half]),
                    rf,
                );
            }
            for r in cached..nrows {
                let rf = precompute_rf(s, s.u128_splat(self.gamma[1 + r]), poly);
                acc_rf(
                    s,
                    &mut al,
                    &mut ah,
                    load_tail(s, &self.rows[r][i..half]),
                    rf,
                );
            }
            store_tail(s, reduce_rf(s, al, ah, poly), &mut self.weights[i..half]);
        }
    }
}

pub(crate) struct BindAndBatchInterleaved<'a> {
    pub weights: &'a mut [u128],
    pub x: u128,
    pub gamma0: u128,
    pub factors: &'a [(&'a [u128], &'a [u128])],
    pub lanes: usize,
}

impl<S: Simd> Operation<S> for BindAndBatchInterleaved<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        let half = self.weights.len() / 2;
        let rows = half / self.lanes;
        let poly = poly_vec(s);
        let l = S::U128_LANES;
        let g0 = s.u128_splat(self.gamma0);
        let vx = s.u128_splat(self.x);
        let c_odd = mul_vec(s, g0, vx, poly);
        let c_even = s.u128_xor(g0, c_odd);
        let rf_even = precompute_rf(s, c_even, poly);
        let rf_odd = precompute_rf(s, c_odd, poly);

        let nf = self.factors.len();
        let zero_rf = RfScalar {
            bc0: s.u128_zero(),
            bc1: s.u128_zero(),
        };
        let mut rfs = [zero_rf; 16];
        let cached = nf.min(16);

        for i in 0..rows {
            for (f, slot) in rfs[..cached].iter_mut().enumerate() {
                *slot = precompute_rf(s, s.u128_splat(self.factors[f].0[i]), poly);
            }
            let row_base = i * self.lanes;
            let mut j = 0;
            while j + l <= self.lanes {
                let idx = row_base + j;
                let (we, wo) = load_pairs(s, &self.weights[2 * idx..]);
                let (mut al, mut ah) = init_rf(s, we, rf_even);
                acc_rf(s, &mut al, &mut ah, wo, rf_odd);
                for (f, &rf) in rfs[..cached].iter().enumerate() {
                    acc_rf(
                        s,
                        &mut al,
                        &mut ah,
                        s.u128_load(&self.factors[f].1[j..]),
                        rf,
                    );
                }
                for &(outer, powers) in &self.factors[cached..] {
                    let rf = precompute_rf(s, s.u128_splat(outer[i]), poly);
                    acc_rf(s, &mut al, &mut ah, s.u128_load(&powers[j..]), rf);
                }
                s.u128_store(reduce_rf(s, al, ah, poly), &mut self.weights[idx..]);
                j += l;
            }
            if j < self.lanes {
                let rem = self.lanes - j;
                let idx = row_base + j;
                let mut we_buf = [0u128; MAX_LANES];
                let mut wo_buf = [0u128; MAX_LANES];
                for k in 0..rem {
                    we_buf[k] = self.weights[2 * (idx + k)];
                    wo_buf[k] = self.weights[2 * (idx + k) + 1];
                }
                let (mut al, mut ah) = init_rf(s, s.u128_load(&we_buf[..l]), rf_even);
                acc_rf(s, &mut al, &mut ah, s.u128_load(&wo_buf[..l]), rf_odd);
                for (f, &rf) in rfs[..cached].iter().enumerate() {
                    acc_rf(
                        s,
                        &mut al,
                        &mut ah,
                        load_tail(s, &self.factors[f].1[j..self.lanes]),
                        rf,
                    );
                }
                for &(outer, powers) in &self.factors[cached..] {
                    let rf = precompute_rf(s, s.u128_splat(outer[i]), poly);
                    acc_rf(
                        s,
                        &mut al,
                        &mut ah,
                        load_tail(s, &powers[j..self.lanes]),
                        rf,
                    );
                }
                store_tail(
                    s,
                    reduce_rf(s, al, ah, poly),
                    &mut self.weights[idx..idx + rem],
                );
            }
        }
    }
}

pub(crate) struct DeepEvalAndSumcheck<'a> {
    pub message: &'a [u128],
    pub weights: &'a [u128],
    pub deep_rows: &'a [&'a [u128]],
    pub deep_out: &'a mut [[u128; 2]],
}

impl<S: Simd> Operation<S> for DeepEvalAndSumcheck<'_> {
    type Output = [u128; 2];

    #[inline(always)]
    fn portable(self, s: S) -> [u128; 2] {
        let pairs_len = self.message.len() / 2;
        let nrows = self.deep_rows.len();
        let l = S::U128_LANES;
        let zero = s.u128_zero();
        let poly = poly_vec(s);

        let mut e_lo = zero;
        let mut e_m = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_m = zero;
        let mut q_hi = zero;

        // Fuse up to 4 DEEP rows in registers with the sumcheck round in a
        // single pass over `message`. Any rows beyond 4 are handled cleanly
        // afterward.
        let fused = nrows.min(4);
        let mut d_lo0 = [zero; 4];
        let mut d_m0 = [zero; 4];
        let mut d_hi0 = [zero; 4];
        let mut d_lo1 = [zero; 4];
        let mut d_m1 = [zero; 4];
        let mut d_hi1 = [zero; 4];

        let mut p = 0;
        while p + l <= pairs_len {
            let (m0, m1) = load_pairs(s, &self.message[2 * p..]);
            let (w0, w1) = load_pairs(s, &self.weights[2 * p..]);
            let m0x = s.u128_xor(m0, s.u128_shr64(m0));
            let m1x = s.u128_xor(m1, s.u128_shr64(m1));
            let w0x = s.u128_xor(w0, s.u128_shr64(w0));
            let dm = s.u128_xor(m0, m1);
            let dw = s.u128_xor(w0, w1);
            let dmx = s.u128_xor(m0x, m1x);
            let dwx = s.u128_xor(dw, s.u128_shr64(dw));
            acc_kara_pre(s, &mut e_lo, &mut e_m, &mut e_hi, m0, m0x, w0, w0x);
            acc_kara_pre(s, &mut q_lo, &mut q_m, &mut q_hi, dm, dmx, dw, dwx);

            for r in 0..fused {
                let dr = s.u128_load(&self.deep_rows[r][p..]);
                let drx = s.u128_xor(dr, s.u128_shr64(dr));
                acc_kara_pre(
                    s,
                    &mut d_lo0[r],
                    &mut d_m0[r],
                    &mut d_hi0[r],
                    m0,
                    m0x,
                    dr,
                    drx,
                );
                acc_kara_pre(
                    s,
                    &mut d_lo1[r],
                    &mut d_m1[r],
                    &mut d_hi1[r],
                    m1,
                    m1x,
                    dr,
                    drx,
                );
            }
            p += l;
        }
        if p < pairs_len {
            let rem = pairs_len - p;
            let mut m0_b = [0u128; MAX_LANES];
            let mut m1_b = [0u128; MAX_LANES];
            let mut w0_b = [0u128; MAX_LANES];
            let mut w1_b = [0u128; MAX_LANES];
            for k in 0..rem {
                m0_b[k] = self.message[2 * (p + k)];
                m1_b[k] = self.message[2 * (p + k) + 1];
                w0_b[k] = self.weights[2 * (p + k)];
                w1_b[k] = self.weights[2 * (p + k) + 1];
            }
            let m0 = s.u128_load(&m0_b[..l]);
            let m1 = s.u128_load(&m1_b[..l]);
            let w0 = s.u128_load(&w0_b[..l]);
            let w1 = s.u128_load(&w1_b[..l]);
            let m0x = s.u128_xor(m0, s.u128_shr64(m0));
            let m1x = s.u128_xor(m1, s.u128_shr64(m1));
            let w0x = s.u128_xor(w0, s.u128_shr64(w0));
            let dm = s.u128_xor(m0, m1);
            let dw = s.u128_xor(w0, w1);
            let dmx = s.u128_xor(m0x, m1x);
            let dwx = s.u128_xor(dw, s.u128_shr64(dw));
            acc_kara_pre(s, &mut e_lo, &mut e_m, &mut e_hi, m0, m0x, w0, w0x);
            acc_kara_pre(s, &mut q_lo, &mut q_m, &mut q_hi, dm, dmx, dw, dwx);

            for r in 0..fused {
                let dr = load_tail(s, &self.deep_rows[r][p..pairs_len]);
                let drx = s.u128_xor(dr, s.u128_shr64(dr));
                acc_kara_pre(
                    s,
                    &mut d_lo0[r],
                    &mut d_m0[r],
                    &mut d_hi0[r],
                    m0,
                    m0x,
                    dr,
                    drx,
                );
                acc_kara_pre(
                    s,
                    &mut d_lo1[r],
                    &mut d_m1[r],
                    &mut d_hi1[r],
                    m1,
                    m1x,
                    dr,
                    drx,
                );
            }
        }

        for r in 0..fused {
            self.deep_out[r] = [
                fold_reduce_kara(s, d_lo0[r], d_m0[r], d_hi0[r], poly),
                fold_reduce_kara(s, d_lo1[r], d_m1[r], d_hi1[r], poly),
            ];
        }
        for r in fused..nrows {
            self.deep_out[r] = DotInterleavedPairs {
                pairs: self.message,
                weights: self.deep_rows[r],
            }
            .portable(s);
        }

        [
            fold_reduce_kara(s, e_lo, e_m, e_hi, poly),
            fold_reduce_kara(s, q_lo, q_m, q_hi, poly),
        ]
    }
}

// ---------------------------------------------------------------------------
// GKR kernels
// ---------------------------------------------------------------------------

pub(crate) struct GkrEvalBlock<'a> {
    pub low: &'a [u128],
    pub a0: &'a [u128],
    pub a1: &'a [u128],
    pub b0: &'a [u128],
    pub b1: &'a [u128],
    pub send_one: bool,
}

impl<S: Simd> Operation<S> for GkrEvalBlock<'_> {
    type Output = [u128; 2];

    #[inline(always)]
    fn portable(self, s: S) -> [u128; 2] {
        let len = self.low.len();
        let poly = poly_vec(s);
        let l = S::U128_LANES;
        let zero = s.u128_zero();
        let mut e_lo = zero;
        let mut e_m = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_m = zero;
        let mut q_hi = zero;

        let mut i = 0;
        while i + l <= len {
            let w = s.u128_load(&self.low[i..]);
            let va0 = s.u128_load(&self.a0[i..]);
            let va1 = s.u128_load(&self.a1[i..]);
            let vb0 = s.u128_load(&self.b0[i..]);
            let vb1 = s.u128_load(&self.b1[i..]);
            let (va, vb) = if self.send_one {
                (va1, vb1)
            } else {
                (va0, vb0)
            };
            let ep = mul_vec(s, va, vb, poly);
            let qp = mul_vec(s, s.u128_xor(va0, va1), s.u128_xor(vb0, vb1), poly);
            let wx = s.u128_xor(w, s.u128_shr64(w));
            let epx = s.u128_xor(ep, s.u128_shr64(ep));
            let qpx = s.u128_xor(qp, s.u128_shr64(qp));
            acc_kara_pre(s, &mut e_lo, &mut e_m, &mut e_hi, w, wx, ep, epx);
            acc_kara_pre(s, &mut q_lo, &mut q_m, &mut q_hi, w, wx, qp, qpx);
            i += l;
        }
        if i < len {
            let w = load_tail(s, &self.low[i..len]);
            let va0 = load_tail(s, &self.a0[i..len]);
            let va1 = load_tail(s, &self.a1[i..len]);
            let vb0 = load_tail(s, &self.b0[i..len]);
            let vb1 = load_tail(s, &self.b1[i..len]);
            let (va, vb) = if self.send_one {
                (va1, vb1)
            } else {
                (va0, vb0)
            };
            let ep = mul_vec(s, va, vb, poly);
            let qp = mul_vec(s, s.u128_xor(va0, va1), s.u128_xor(vb0, vb1), poly);
            let wx = s.u128_xor(w, s.u128_shr64(w));
            let epx = s.u128_xor(ep, s.u128_shr64(ep));
            let qpx = s.u128_xor(qp, s.u128_shr64(qp));
            acc_kara_pre(s, &mut e_lo, &mut e_m, &mut e_hi, w, wx, ep, epx);
            acc_kara_pre(s, &mut q_lo, &mut q_m, &mut q_hi, w, wx, qp, qpx);
        }

        [
            fold_reduce_kara(s, e_lo, e_m, e_hi, poly),
            fold_reduce_kara(s, q_lo, q_m, q_hi, poly),
        ]
    }
}

pub(crate) struct GkrFoldRoundBlock<'a> {
    pub low: &'a [u128],
    pub a0: &'a mut [u128],
    pub a1: &'a mut [u128],
    pub b0: &'a mut [u128],
    pub b1: &'a mut [u128],
    pub a2: &'a [u128],
    pub a3: &'a [u128],
    pub b2: &'a [u128],
    pub b3: &'a [u128],
    pub challenge: u128,
    pub send_one: bool,
}

impl<S: Simd> Operation<S> for GkrFoldRoundBlock<'_> {
    type Output = [u128; 2];

    #[inline(always)]
    fn portable(self, s: S) -> [u128; 2] {
        let len = self.low.len();
        let poly = poly_vec(s);
        let rf = precompute_rf(s, s.u128_splat(self.challenge), poly);
        let l = S::U128_LANES;
        let zero = s.u128_zero();
        let mut e_lo = zero;
        let mut e_m = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_m = zero;
        let mut q_hi = zero;

        let interp = |lo: S::U128, hi: S::U128| mul_rf_add(s, lo, s.u128_xor(lo, hi), rf, poly);

        let mut i = 0;
        while i + l <= len {
            let w = s.u128_load(&self.low[i..]);
            let va0 = interp(s.u128_load(&self.a0[i..]), s.u128_load(&self.a2[i..]));
            let va1 = interp(s.u128_load(&self.a1[i..]), s.u128_load(&self.a3[i..]));
            let vb0 = interp(s.u128_load(&self.b0[i..]), s.u128_load(&self.b2[i..]));
            let vb1 = interp(s.u128_load(&self.b1[i..]), s.u128_load(&self.b3[i..]));
            s.u128_store(va0, &mut self.a0[i..]);
            s.u128_store(va1, &mut self.a1[i..]);
            s.u128_store(vb0, &mut self.b0[i..]);
            s.u128_store(vb1, &mut self.b1[i..]);

            let (va, vb) = if self.send_one {
                (va1, vb1)
            } else {
                (va0, vb0)
            };
            let ep = mul_vec(s, va, vb, poly);
            let qp = mul_vec(s, s.u128_xor(va0, va1), s.u128_xor(vb0, vb1), poly);
            let wx = s.u128_xor(w, s.u128_shr64(w));
            let epx = s.u128_xor(ep, s.u128_shr64(ep));
            let qpx = s.u128_xor(qp, s.u128_shr64(qp));
            acc_kara_pre(s, &mut e_lo, &mut e_m, &mut e_hi, w, wx, ep, epx);
            acc_kara_pre(s, &mut q_lo, &mut q_m, &mut q_hi, w, wx, qp, qpx);
            i += l;
        }
        if i < len {
            let w = load_tail(s, &self.low[i..len]);
            let va0 = interp(
                load_tail(s, &self.a0[i..len]),
                load_tail(s, &self.a2[i..len]),
            );
            let va1 = interp(
                load_tail(s, &self.a1[i..len]),
                load_tail(s, &self.a3[i..len]),
            );
            let vb0 = interp(
                load_tail(s, &self.b0[i..len]),
                load_tail(s, &self.b2[i..len]),
            );
            let vb1 = interp(
                load_tail(s, &self.b1[i..len]),
                load_tail(s, &self.b3[i..len]),
            );
            store_tail(s, va0, &mut self.a0[i..len]);
            store_tail(s, va1, &mut self.a1[i..len]);
            store_tail(s, vb0, &mut self.b0[i..len]);
            store_tail(s, vb1, &mut self.b1[i..len]);

            let (va, vb) = if self.send_one {
                (va1, vb1)
            } else {
                (va0, vb0)
            };
            let ep = mul_vec(s, va, vb, poly);
            let qp = mul_vec(s, s.u128_xor(va0, va1), s.u128_xor(vb0, vb1), poly);
            let wx = s.u128_xor(w, s.u128_shr64(w));
            let epx = s.u128_xor(ep, s.u128_shr64(ep));
            let qpx = s.u128_xor(qp, s.u128_shr64(qp));
            acc_kara_pre(s, &mut e_lo, &mut e_m, &mut e_hi, w, wx, ep, epx);
            acc_kara_pre(s, &mut q_lo, &mut q_m, &mut q_hi, w, wx, qp, qpx);
        }

        [
            fold_reduce_kara(s, e_lo, e_m, e_hi, poly),
            fold_reduce_kara(s, q_lo, q_m, q_hi, poly),
        ]
    }
}

// ---------------------------------------------------------------------------
// Coset additive FFT & row evaluation
// ---------------------------------------------------------------------------

#[inline(always)]
fn coset_twiddle_mul_add<const SHORT: bool, S: Simd>(
    s: S,
    acc: S::U128,
    v: S::U128,
    rf: RfScalar<S::U128>,
    poly: S::U128,
) -> S::U128 {
    if SHORT {
        mul_short_add(s, acc, v, rf.bc0, poly)
    } else {
        mul_rf_add(s, acc, v, rf, poly)
    }
}

#[inline(always)]
fn prep_coset_twiddle<const SHORT: bool, S: Simd>(
    s: S,
    twiddle: u128,
    poly: S::U128,
) -> RfScalar<S::U128> {
    if SHORT {
        RfScalar {
            bc0: s.u128_splat(dup_low(twiddle as u64)),
            bc1: s.u128_zero(),
        }
    } else {
        precompute_rf(s, s.u128_splat(twiddle), poly)
    }
}

#[inline(always)]
fn coset_one_stage_inner<const SHORT: bool, S: Simd>(
    s: S,
    block: &mut [u128],
    twiddle: u128,
    poly: S::U128,
) {
    let half = block.len() / 2;
    let rf = prep_coset_twiddle::<SHORT, S>(s, twiddle, poly);
    let (lo, hi) = block.split_at_mut(half);
    let l = S::U128_LANES;
    let mut k = 0;
    while k + l <= half {
        let a = s.u128_load(&lo[k..]);
        let b = s.u128_load(&hi[k..]);
        let oa = coset_twiddle_mul_add::<SHORT, S>(s, a, b, rf, poly);
        s.u128_store(oa, &mut lo[k..]);
        s.u128_store(s.u128_xor(oa, b), &mut hi[k..]);
        k += l;
    }
    if k < half {
        let a = load_tail(s, &lo[k..]);
        let b = load_tail(s, &hi[k..]);
        let oa = coset_twiddle_mul_add::<SHORT, S>(s, a, b, rf, poly);
        store_tail(s, oa, &mut lo[k..]);
        store_tail(s, s.u128_xor(oa, b), &mut hi[k..]);
    }
}

#[inline(always)]
fn coset_one_stage<S: Simd>(s: S, block: &mut [u128], twiddle: u128, poly: S::U128) {
    if twiddle >> 64 == 0 {
        coset_one_stage_inner::<true, S>(s, block, twiddle, poly);
    } else {
        coset_one_stage_inner::<false, S>(s, block, twiddle, poly);
    }
}

#[inline(always)]
fn coset_two_stage_inner<const SHORT_HIGH: bool, const SHORT_LOW: bool, S: Simd>(
    s: S,
    block: &mut [u128],
    high: u128,
    low_left: u128,
    low_right: u128,
    poly: S::U128,
) {
    let n = block.len() / 4;
    let rfh = prep_coset_twiddle::<SHORT_HIGH, S>(s, high, poly);
    let rfll = prep_coset_twiddle::<SHORT_LOW, S>(s, low_left, poly);
    let rflr = prep_coset_twiddle::<SHORT_LOW, S>(s, low_right, poly);
    let (left, right) = block.split_at_mut(2 * n);
    let (ba, bb) = left.split_at_mut(n);
    let (bc, bd) = right.split_at_mut(n);
    let l = S::U128_LANES;
    let mut k = 0;
    while k + l <= n {
        let a = s.u128_load(&ba[k..]);
        let b = s.u128_load(&bb[k..]);
        let c = s.u128_load(&bc[k..]);
        let d = s.u128_load(&bd[k..]);
        let ua = coset_twiddle_mul_add::<SHORT_HIGH, S>(s, a, c, rfh, poly);
        let ub = coset_twiddle_mul_add::<SHORT_HIGH, S>(s, b, d, rfh, poly);
        let uc = s.u128_xor(ua, c);
        let ud = s.u128_xor(ub, d);
        let oa = coset_twiddle_mul_add::<SHORT_LOW, S>(s, ua, ub, rfll, poly);
        let oc = coset_twiddle_mul_add::<SHORT_LOW, S>(s, uc, ud, rflr, poly);
        s.u128_store(oa, &mut ba[k..]);
        s.u128_store(s.u128_xor(oa, ub), &mut bb[k..]);
        s.u128_store(oc, &mut bc[k..]);
        s.u128_store(s.u128_xor(oc, ud), &mut bd[k..]);
        k += l;
    }
    if k < n {
        let a = load_tail(s, &ba[k..]);
        let b = load_tail(s, &bb[k..]);
        let c = load_tail(s, &bc[k..]);
        let d = load_tail(s, &bd[k..]);
        let ua = coset_twiddle_mul_add::<SHORT_HIGH, S>(s, a, c, rfh, poly);
        let ub = coset_twiddle_mul_add::<SHORT_HIGH, S>(s, b, d, rfh, poly);
        let uc = s.u128_xor(ua, c);
        let ud = s.u128_xor(ub, d);
        let oa = coset_twiddle_mul_add::<SHORT_LOW, S>(s, ua, ub, rfll, poly);
        let oc = coset_twiddle_mul_add::<SHORT_LOW, S>(s, uc, ud, rflr, poly);
        store_tail(s, oa, &mut ba[k..]);
        store_tail(s, s.u128_xor(oa, ub), &mut bb[k..]);
        store_tail(s, oc, &mut bc[k..]);
        store_tail(s, s.u128_xor(oc, ud), &mut bd[k..]);
    }
}

#[inline(always)]
fn coset_two_stage<S: Simd>(
    s: S,
    block: &mut [u128],
    high: u128,
    low_left: u128,
    low_right: u128,
    poly: S::U128,
) {
    let short_low = (low_left | low_right) >> 64 == 0;
    let short_high = high >> 64 == 0;
    match (short_high, short_low) {
        (true, true) => {
            coset_two_stage_inner::<true, true, S>(s, block, high, low_left, low_right, poly)
        }
        (true, false) => {
            coset_two_stage_inner::<true, false, S>(s, block, high, low_left, low_right, poly)
        }
        (false, true) => {
            coset_two_stage_inner::<false, true, S>(s, block, high, low_left, low_right, poly)
        }
        (false, false) => {
            coset_two_stage_inner::<false, false, S>(s, block, high, low_left, low_right, poly)
        }
    }
}

pub(crate) struct EvaluateCoset<'a> {
    pub values: &'a mut [u128],
    pub lanes: usize,
    pub shifts: &'a [u128],
    pub twiddles: &'a [&'a [u128]],
}

impl<S: Simd> Operation<S> for EvaluateCoset<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        const L1_BLOCK_ELEMS: usize = 2048;
        let poly = poly_vec(s);
        let mut stage = self.twiddles.len();
        while stage > 0 {
            let i = stage - 1;
            let block_width = self.lanes << (i + 1);
            if block_width <= L1_BLOCK_ELEMS && stage >= 2 {
                for (chunk_k, chunk) in self.values.chunks_exact_mut(block_width).enumerate() {
                    let s0 = i;
                    let mut st = stage;
                    while st > 0 {
                        let si = st - 1;
                        let sw = self.lanes << (si + 1);
                        let shift_bits = s0 - si;
                        if st >= 2 {
                            let sj = si - 1;
                            for (lk, sub) in chunk.chunks_exact_mut(sw).enumerate() {
                                let gk = (chunk_k << shift_bits) + lk;
                                coset_two_stage(
                                    s,
                                    sub,
                                    self.twiddles[si][gk] ^ self.shifts[si],
                                    self.twiddles[sj][2 * gk] ^ self.shifts[sj],
                                    self.twiddles[sj][2 * gk + 1] ^ self.shifts[sj],
                                    poly,
                                );
                            }
                            st -= 2;
                        } else {
                            for (lk, sub) in chunk.chunks_exact_mut(sw).enumerate() {
                                let gk = (chunk_k << shift_bits) + lk;
                                coset_one_stage(
                                    s,
                                    sub,
                                    self.twiddles[si][gk] ^ self.shifts[si],
                                    poly,
                                );
                            }
                            st -= 1;
                        }
                    }
                }
                return;
            }
            if stage >= 2 {
                let j = i - 1;
                for (k, block) in self.values.chunks_exact_mut(block_width).enumerate() {
                    coset_two_stage(
                        s,
                        block,
                        self.twiddles[i][k] ^ self.shifts[i],
                        self.twiddles[j][2 * k] ^ self.shifts[j],
                        self.twiddles[j][2 * k + 1] ^ self.shifts[j],
                        poly,
                    );
                }
                stage -= 2;
            } else {
                for (block, &twiddle) in self
                    .values
                    .chunks_exact_mut(block_width)
                    .zip(self.twiddles[i])
                {
                    coset_one_stage(s, block, twiddle ^ self.shifts[i], poly);
                }
                stage -= 1;
            }
        }
    }
}

pub(crate) struct EvaluateRows<'a> {
    pub coefficients: &'a [u128],
    pub weights: &'a [u128],
    pub lanes: usize,
    pub output: &'a mut [u128],
}

impl<S: Simd> Operation<S> for EvaluateRows<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        let poly = poly_vec(s);
        let l = S::U128_LANES;
        let zero = s.u128_zero();
        let mut col = 0;
        while col + 2 * l <= self.lanes {
            let mut lo0 = zero;
            let mut m0 = zero;
            let mut hi0 = zero;
            let mut lo1 = zero;
            let mut m1 = zero;
            let mut hi1 = zero;
            for (row, &weight) in self.coefficients.chunks_exact(self.lanes).zip(self.weights) {
                let w = s.u128_splat(weight);
                let wx = s.u128_xor(w, s.u128_shr64(w));
                let c0 = s.u128_load(&row[col..]);
                let c1 = s.u128_load(&row[col + l..]);
                let c0x = s.u128_xor(c0, s.u128_shr64(c0));
                let c1x = s.u128_xor(c1, s.u128_shr64(c1));
                acc_kara_pre(s, &mut lo0, &mut m0, &mut hi0, c0, c0x, w, wx);
                acc_kara_pre(s, &mut lo1, &mut m1, &mut hi1, c1, c1x, w, wx);
            }
            s.u128_store(reduce_kara(s, lo0, m0, hi0, poly), &mut self.output[col..]);
            s.u128_store(
                reduce_kara(s, lo1, m1, hi1, poly),
                &mut self.output[col + l..],
            );
            col += 2 * l;
        }
        while col + l <= self.lanes {
            let mut lo0 = zero;
            let mut m0 = zero;
            let mut hi0 = zero;
            for (row, &weight) in self.coefficients.chunks_exact(self.lanes).zip(self.weights) {
                let w = s.u128_splat(weight);
                let wx = s.u128_xor(w, s.u128_shr64(w));
                let c0 = s.u128_load(&row[col..]);
                let c0x = s.u128_xor(c0, s.u128_shr64(c0));
                acc_kara_pre(s, &mut lo0, &mut m0, &mut hi0, c0, c0x, w, wx);
            }
            s.u128_store(reduce_kara(s, lo0, m0, hi0, poly), &mut self.output[col..]);
            col += l;
        }
        if col < self.lanes {
            let mut lo0 = zero;
            let mut m0 = zero;
            let mut hi0 = zero;
            for (row, &weight) in self.coefficients.chunks_exact(self.lanes).zip(self.weights) {
                let w = s.u128_splat(weight);
                let wx = s.u128_xor(w, s.u128_shr64(w));
                let c0 = load_tail(s, &row[col..self.lanes]);
                let c0x = s.u128_xor(c0, s.u128_shr64(c0));
                acc_kara_pre(s, &mut lo0, &mut m0, &mut hi0, c0, c0x, w, wx);
            }
            store_tail(
                s,
                reduce_kara(s, lo0, m0, hi0, poly),
                &mut self.output[col..self.lanes],
            );
        }
    }
}

// ---------------------------------------------------------------------------
// BitZ word images, Ring Switch, GKR leaf cross, Projection
// ---------------------------------------------------------------------------

pub(crate) struct WordImagesBatch<'a> {
    pub rows: [&'a [u128]; 6],
    pub exponents: &'a [u64],
    pub out: &'a mut [u128],
}

impl<S: Simd> Operation<S> for WordImagesBatch<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        const WINDOW: usize = 11;
        const MASK: u64 = (1 << WINDOW) - 1;
        let poly = poly_vec(s);
        let len = self.exponents.len();
        let l = S::U128_LANES;
        let mut i = 0;
        while i + l <= len {
            let (va, vb, vc, vd, ve, vf) = if S::U128_LANES == 1 {
                let exp = self.exponents[i];
                (
                    s.u128_load(&self.rows[0][(exp & MASK) as usize..]),
                    s.u128_load(&self.rows[1][((exp >> WINDOW) & MASK) as usize..]),
                    s.u128_load(&self.rows[2][((exp >> (2 * WINDOW)) & MASK) as usize..]),
                    s.u128_load(&self.rows[3][((exp >> (3 * WINDOW)) & MASK) as usize..]),
                    s.u128_load(&self.rows[4][((exp >> (4 * WINDOW)) & MASK) as usize..]),
                    s.u128_load(&self.rows[5][((exp >> (5 * WINDOW)) & MASK) as usize..]),
                )
            } else {
                let mut a = [0u128; MAX_LANES];
                let mut b = [0u128; MAX_LANES];
                let mut c = [0u128; MAX_LANES];
                let mut d = [0u128; MAX_LANES];
                let mut e = [0u128; MAX_LANES];
                let mut f = [0u128; MAX_LANES];
                for k in 0..l {
                    let exp = self.exponents[i + k];
                    a[k] = self.rows[0][(exp & MASK) as usize];
                    b[k] = self.rows[1][((exp >> WINDOW) & MASK) as usize];
                    c[k] = self.rows[2][((exp >> (2 * WINDOW)) & MASK) as usize];
                    d[k] = self.rows[3][((exp >> (3 * WINDOW)) & MASK) as usize];
                    e[k] = self.rows[4][((exp >> (4 * WINDOW)) & MASK) as usize];
                    f[k] = self.rows[5][((exp >> (5 * WINDOW)) & MASK) as usize];
                }
                (
                    s.u128_load(&a[..l]),
                    s.u128_load(&b[..l]),
                    s.u128_load(&c[..l]),
                    s.u128_load(&d[..l]),
                    s.u128_load(&e[..l]),
                    s.u128_load(&f[..l]),
                )
            };
            let ab = mul_vec(s, va, vb, poly);
            let cd = mul_vec(s, vc, vd, poly);
            let ef = mul_vec(s, ve, vf, poly);
            let abcd = mul_vec(s, ab, cd, poly);
            s.u128_store(mul_vec(s, abcd, ef, poly), &mut self.out[i..]);
            i += l;
        }
        if i < len {
            let rem = len - i;
            let mut a = [0u128; MAX_LANES];
            let mut b = [0u128; MAX_LANES];
            let mut c = [0u128; MAX_LANES];
            let mut d = [0u128; MAX_LANES];
            let mut e = [0u128; MAX_LANES];
            let mut f = [0u128; MAX_LANES];
            for k in 0..rem {
                let exp = self.exponents[i + k];
                a[k] = self.rows[0][(exp & MASK) as usize];
                b[k] = self.rows[1][((exp >> WINDOW) & MASK) as usize];
                c[k] = self.rows[2][((exp >> (2 * WINDOW)) & MASK) as usize];
                d[k] = self.rows[3][((exp >> (3 * WINDOW)) & MASK) as usize];
                e[k] = self.rows[4][((exp >> (4 * WINDOW)) & MASK) as usize];
                f[k] = self.rows[5][((exp >> (5 * WINDOW)) & MASK) as usize];
            }
            let ab = mul_vec(s, s.u128_load(&a[..l]), s.u128_load(&b[..l]), poly);
            let cd = mul_vec(s, s.u128_load(&c[..l]), s.u128_load(&d[..l]), poly);
            let ef = mul_vec(s, s.u128_load(&e[..l]), s.u128_load(&f[..l]), poly);
            let abcd = mul_vec(s, ab, cd, poly);
            store_tail(s, mul_vec(s, abcd, ef, poly), &mut self.out[i..]);
        }
    }
}

pub(crate) struct RingSwitchPackedRound<'a> {
    pub words: &'a [u64],
    pub weights: &'a [u128],
    pub lookup: &'a [u128; 256],
    pub width: usize,
}

impl<S: Simd> Operation<S> for RingSwitchPackedRound<'_> {
    type Output = [u128; 2];

    #[inline(always)]
    fn portable(self, s: S) -> [u128; 2] {
        let per_word = 64 / self.width;
        let l = S::U128_LANES;
        debug_assert!(per_word.is_multiple_of(2 * l));
        let zero = s.u128_zero();
        let mut e_lo = zero;
        let mut e_m = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_m = zero;
        let mut q_hi = zero;

        for (&word, wchunk) in self.words.iter().zip(self.weights.chunks_exact(per_word)) {
            let mut bits = word;
            for p in (0..per_word).step_by(2 * l) {
                let (a0, a1) = if S::U128_LANES == 1 {
                    let v0 = s.u128_load(&self.lookup[usize::from(bits as u8)..]);
                    let v1 = s.u128_load(&self.lookup[usize::from((bits >> self.width) as u8)..]);
                    bits >>= 2 * self.width;
                    (v0, v1)
                } else {
                    let mut a0_b = [0u128; MAX_LANES];
                    let mut a1_b = [0u128; MAX_LANES];
                    for k in 0..l {
                        a0_b[k] = self.lookup[usize::from(bits as u8)];
                        a1_b[k] = self.lookup[usize::from((bits >> self.width) as u8)];
                        bits >>= 2 * self.width;
                    }
                    (s.u128_load(&a0_b[..l]), s.u128_load(&a1_b[..l]))
                };
                let (w0, w1) = load_pairs(s, &wchunk[p..]);
                acc_kara(s, &mut e_lo, &mut e_m, &mut e_hi, a0, w0);
                acc_kara(
                    s,
                    &mut q_lo,
                    &mut q_m,
                    &mut q_hi,
                    s.u128_xor(a0, a1),
                    s.u128_xor(w0, w1),
                );
            }
        }

        let poly = poly_vec(s);
        [
            fold_reduce_kara(s, e_lo, e_m, e_hi, poly),
            fold_reduce_kara(s, q_lo, q_m, q_hi, poly),
        ]
    }
}

pub(crate) struct RingSwitchBindAndPackedRound<'a> {
    pub words: &'a [u64],
    pub weights: &'a mut [u128],
    pub x: u128,
    pub lookup: &'a [u128; 256],
    pub width: usize,
}

impl<S: Simd> Operation<S> for RingSwitchBindAndPackedRound<'_> {
    type Output = [u128; 2];

    #[inline(always)]
    fn portable(self, s: S) -> [u128; 2] {
        let per_word = 64 / self.width;
        let l = S::U128_LANES;
        debug_assert!(per_word.is_multiple_of(2 * l));
        let poly = poly_vec(s);
        let rf = precompute_rf(s, s.u128_splat(self.x), poly);
        let zero = s.u128_zero();
        let mut e_lo = zero;
        let mut e_m = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_m = zero;
        let mut q_hi = zero;

        let interp = |lo: S::U128, hi: S::U128| mul_rf_add(s, lo, s.u128_xor(lo, hi), rf, poly);

        let mut out_idx = 0usize;
        for &word in self.words {
            let mut bits = word;
            for _ in (0..per_word).step_by(2 * l) {
                let in_idx = 2 * out_idx;
                let (e0, o0) = load_pairs(s, &self.weights[in_idx..]);
                let (e1, o1) = load_pairs(s, &self.weights[in_idx + 2 * l..]);
                let wp0 = interp(e0, o0);
                let wp1 = interp(e1, o1);
                s.u128_store(wp0, &mut self.weights[out_idx..]);
                s.u128_store(wp1, &mut self.weights[out_idx + l..]);
                out_idx += 2 * l;

                let (a0, a1) = if S::U128_LANES == 1 {
                    let v0 = s.u128_load(&self.lookup[usize::from(bits as u8)..]);
                    let v1 = s.u128_load(&self.lookup[usize::from((bits >> self.width) as u8)..]);
                    bits >>= 2 * self.width;
                    (v0, v1)
                } else {
                    let mut a0_b = [0u128; MAX_LANES];
                    let mut a1_b = [0u128; MAX_LANES];
                    for k in 0..l {
                        a0_b[k] = self.lookup[usize::from(bits as u8)];
                        a1_b[k] = self.lookup[usize::from((bits >> self.width) as u8)];
                        bits >>= 2 * self.width;
                    }
                    (s.u128_load(&a0_b[..l]), s.u128_load(&a1_b[..l]))
                };
                let w0 = s.u128_unzip_even(wp0, wp1);
                let w1 = s.u128_unzip_odd(wp0, wp1);
                acc_kara(s, &mut e_lo, &mut e_m, &mut e_hi, a0, w0);
                acc_kara(
                    s,
                    &mut q_lo,
                    &mut q_m,
                    &mut q_hi,
                    s.u128_xor(a0, a1),
                    s.u128_xor(w0, w1),
                );
            }
        }

        // Bind any trailing weight pairs past `words.len() * per_word`.
        let half = self.weights.len() / 2;
        while out_idx + l <= half {
            let (lo, hi) = load_pairs(s, &self.weights[2 * out_idx..]);
            s.u128_store(interp(lo, hi), &mut self.weights[out_idx..]);
            out_idx += l;
        }
        while out_idx < half {
            let lo = s.u128_splat(self.weights[2 * out_idx]);
            let hi = s.u128_splat(self.weights[2 * out_idx + 1]);
            self.weights[out_idx] = extract_lane0(s, interp(lo, hi));
            out_idx += 1;
        }

        [
            fold_reduce_kara(s, e_lo, e_m, e_hi, poly),
            fold_reduce_kara(s, q_lo, q_m, q_hi, poly),
        ]
    }
}

#[inline(always)]
fn xor_kara_into_lanes<S: Simd>(
    s: S,
    dst: &mut [[u128; 3]],
    lo: S::U128,
    mid: S::U128,
    hi: S::U128,
) {
    let l = S::U128_LANES;
    let mut b_lo = [0u128; MAX_LANES];
    let mut b_mid = [0u128; MAX_LANES];
    let mut b_hi = [0u128; MAX_LANES];
    s.u128_store(lo, &mut b_lo[..l]);
    s.u128_store(mid, &mut b_mid[..l]);
    s.u128_store(hi, &mut b_hi[..l]);
    for k in 0..l {
        dst[k][0] ^= b_lo[k];
        dst[k][1] ^= b_mid[k];
        dst[k][2] ^= b_hi[k];
    }
}

pub(crate) struct GkrCrossSums2Fold<'a> {
    pub acc_left: &'a mut [[u128; 3]; 8],
    pub acc_right: &'a mut [[u128; 3]; 8],
    pub acc_cross: &'a mut [[[u128; 3]; 8]; 8],
    pub left0: &'a [u128; 8],
    pub right0: &'a [u128; 8],
    pub scale0: u128,
    pub left1: &'a [u128; 8],
    pub right1: &'a [u128; 8],
    pub scale1: u128,
    pub left_sums: &'a [u128; 8],
    pub right_sums: &'a [u128; 8],
    pub intersections: &'a [[u128; 8]; 8],
}

impl<S: Simd> Operation<S> for GkrCrossSums2Fold<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        let poly = poly_vec(s);
        let l = S::U128_LANES;
        debug_assert!(8usize.is_multiple_of(l));
        let rf0 = precompute_rf(s, s.u128_splat(self.scale0), poly);
        let rf1 = precompute_rf(s, s.u128_splat(self.scale1), poly);

        let zero = s.u128_zero();
        let mut r0v = [zero; 8];
        let mut r0x = [zero; 8];
        let mut r1v = [zero; 8];
        let mut r1x = [zero; 8];
        let chunks = 8 / l;

        for p in 0..chunks {
            let off = p * l;
            let v0 = s.u128_load(&self.right0[off..]);
            let v1 = s.u128_load(&self.right1[off..]);
            r0v[p] = v0;
            r0x[p] = s.u128_xor(v0, s.u128_shr64(v0));
            r1v[p] = v1;
            r1x[p] = s.u128_xor(v1, s.u128_shr64(v1));

            // acc_right
            let (mut sl, mut sh) = init_rf(s, v0, rf0);
            acc_rf(s, &mut sl, &mut sh, v1, rf1);
            let sr = reduce_rf(s, sl, sh, poly);
            let srx = s.u128_xor(sr, s.u128_shr64(sr));
            let rs = s.u128_load(&self.right_sums[off..]);
            let rsx = s.u128_xor(rs, s.u128_shr64(rs));
            xor_kara_into_lanes(
                s,
                &mut self.acc_right[off..off + l],
                s.u128_clmul_lo_lo(sr, rs),
                s.u128_clmul_lo_lo(srx, rsx),
                s.u128_clmul_hi_hi(sr, rs),
            );

            // acc_left
            let lv = s.u128_xor(
                s.u128_load(&self.left0[off..]),
                s.u128_load(&self.left1[off..]),
            );
            let lvx = s.u128_xor(lv, s.u128_shr64(lv));
            let ls = s.u128_load(&self.left_sums[off..]);
            let lsx = s.u128_xor(ls, s.u128_shr64(ls));
            xor_kara_into_lanes(
                s,
                &mut self.acc_left[off..off + l],
                s.u128_clmul_lo_lo(lv, ls),
                s.u128_clmul_lo_lo(lvx, lsx),
                s.u128_clmul_hi_hi(lv, ls),
            );
        }

        for i in 0..8 {
            let l0 = s.u128_splat(self.left0[i]);
            let l0x = s.u128_xor(l0, s.u128_shr64(l0));
            let l1 = s.u128_splat(self.left1[i]);
            let l1x = s.u128_xor(l1, s.u128_shr64(l1));
            for p in 0..chunks {
                let off = p * l;
                let clo = s.u128_xor(
                    s.u128_clmul_lo_lo(l0, r0v[p]),
                    s.u128_clmul_lo_lo(l1, r1v[p]),
                );
                let chi = s.u128_xor(
                    s.u128_clmul_hi_hi(l0, r0v[p]),
                    s.u128_clmul_hi_hi(l1, r1v[p]),
                );
                let cmid = s.u128_xor(
                    s.u128_clmul_lo_lo(l0x, r0x[p]),
                    s.u128_clmul_lo_lo(l1x, r1x[p]),
                );
                let coeff = reduce_kara(s, clo, cmid, chi, poly);
                let coeffx = s.u128_xor(coeff, s.u128_shr64(coeff));
                let inter = s.u128_load(&self.intersections[i][off..]);
                let interx = s.u128_xor(inter, s.u128_shr64(inter));
                xor_kara_into_lanes(
                    s,
                    &mut self.acc_cross[i][off..off + l],
                    s.u128_clmul_lo_lo(coeff, inter),
                    s.u128_clmul_lo_lo(coeffx, interx),
                    s.u128_clmul_hi_hi(coeff, inter),
                );
            }
        }
    }
}

pub(crate) struct EvalBlocksProductStrip<'a> {
    pub left_acc: &'a mut [u128; 3],
    pub right_acc: &'a mut [u128; 3],
    pub p_w: &'a [u128],
    pub g_w: &'a [u128],
    pub left_v: &'a [u128],
    pub right_v: &'a [u128],
}

impl<S: Simd> Operation<S> for EvalBlocksProductStrip<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, s: S) {
        let len = self.p_w.len();
        let poly = poly_vec(s);
        let l = S::U128_LANES;
        let zero = s.u128_zero();
        let mut l_lo = zero;
        let mut l_m = zero;
        let mut l_hi = zero;
        let mut r_lo = zero;
        let mut r_m = zero;
        let mut r_hi = zero;

        let mut i = 0;
        while i + l <= len {
            let pw = s.u128_load(&self.p_w[i..]);
            let gw = s.u128_load(&self.g_w[i..]);
            let lv = s.u128_load(&self.left_v[i..]);
            let rv = s.u128_load(&self.right_v[i..]);
            let pg = mul_vec(s, pw, gw, poly);
            acc_kara(s, &mut l_lo, &mut l_m, &mut l_hi, pw, lv);
            acc_kara(s, &mut r_lo, &mut r_m, &mut r_hi, pg, rv);
            i += l;
        }
        if i < len {
            let pw = load_tail(s, &self.p_w[i..]);
            let gw = load_tail(s, &self.g_w[i..]);
            let lv = load_tail(s, &self.left_v[i..]);
            let rv = load_tail(s, &self.right_v[i..]);
            let pg = mul_vec(s, pw, gw, poly);
            acc_kara(s, &mut l_lo, &mut l_m, &mut l_hi, pw, lv);
            acc_kara(s, &mut r_lo, &mut r_m, &mut r_hi, pg, rv);
        }

        self.left_acc[0] ^= s.u128_xor_fold(l_lo);
        self.left_acc[1] ^= s.u128_xor_fold(l_m);
        self.left_acc[2] ^= s.u128_xor_fold(l_hi);
        self.right_acc[0] ^= s.u128_xor_fold(r_lo);
        self.right_acc[1] ^= s.u128_xor_fold(r_m);
        self.right_acc[2] ^= s.u128_xor_fold(r_hi);
    }
}

#[derive(Clone, Copy)]
pub(crate) struct TripleProducts4 {
    pub g_lo: [u128; 4],
    pub g_hi: u128,
    pub l_lo: [u128; 4],
    pub l_hi: u128,
}

impl<S: Simd> Operation<S> for TripleProducts4 {
    type Output = ([u128; 4], [u128; 4], [u128; 4]);

    #[inline(always)]
    fn portable(self, s: S) -> ([u128; 4], [u128; 4], [u128; 4]) {
        let poly = poly_vec(s);
        let l = S::U128_LANES;
        debug_assert!(4usize.is_multiple_of(l));
        let rf_g = precompute_rf(s, s.u128_splat(self.g_hi), poly);
        let rf_l = precompute_rf(s, s.u128_splat(self.l_hi), poly);
        let mut gs = [0u128; 4];
        let mut ls = [0u128; 4];
        let mut rs = [0u128; 4];
        let mut i = 0;
        while i < 4 {
            let g = mul_rf(s, s.u128_load(&self.g_lo[i..]), rf_g, poly);
            let lv = mul_rf(s, s.u128_load(&self.l_lo[i..]), rf_l, poly);
            let r = mul_vec(s, g, lv, poly);
            s.u128_store(g, &mut gs[i..]);
            s.u128_store(lv, &mut ls[i..]);
            s.u128_store(r, &mut rs[i..]);
            i += l;
        }
        (gs, ls, rs)
    }
}
