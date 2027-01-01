//! Pure-NEON 128-bit PMULL kernels for `GF(2^128)` modulo
//! `X^128 + X^7 + X^2 + X + 1` on little-endian AArch64 targets with `neon`
//! and `aes`.
//!
//! Uses 4-PMULL schoolbook multiplication with fused 2-PMULL pure-NEON
//! reduction (zero GPR round-trips) for variable-variable products, precomputed
//! shifted-scalar R/F 5-PMULL multiplication and 1-PMULL deferred reduction
//! (the standard-basis analogue of Tarsha Kurdi & Möller, ePrint 2025/2171,
//! Lemmas 2-3) for fixed-scalar sweeps and multi-term linear combinations,
//! and `veor3q_u64` (`EOR3`) when the build target guarantees `sha3`. Multi-accumulator
//! unreduced dot-product kernels with operand reuse (`evaluate_rows` and
//! `deep_eval_and_sumcheck`) use 3-PMULL Karatsuba accumulation to amortize
//! operand swaps across lanes and reduce once at the end.
//!
//! All `ProductSum` accumulators store unreduced schoolbook parts
//! `[lo, cross, hi]` where `lo = a0*b0`, `cross = a0*b1 ^ a1*b0`, `hi = a1*b1`.

#![allow(unsafe_code)]

use alloc::vec::Vec;
use core::arch::aarch64::*;
use core::mem::transmute;

use crate::binary_field::{F128, ProductSum};

// ---------------------------------------------------------------------------
// Core NEON / PMULL primitives
// ---------------------------------------------------------------------------

#[inline(always)]
unsafe fn load(p: *const F128) -> uint64x2_t {
    unsafe { vld1q_u64(p.cast::<u64>()) }
}

#[inline(always)]
unsafe fn store(p: *mut F128, v: uint64x2_t) {
    unsafe { vst1q_u64(p.cast::<u64>(), v) }
}

#[inline(always)]
unsafe fn from_u128(v: u128) -> uint64x2_t {
    unsafe { transmute(v) }
}

#[inline(always)]
unsafe fn to_u128(v: uint64x2_t) -> u128 {
    unsafe { transmute(v) }
}

#[inline(always)]
unsafe fn poly_vec() -> uint64x2_t {
    unsafe { vdupq_n_u64(0x87) }
}

#[inline(always)]
unsafe fn zero_vec() -> uint64x2_t {
    unsafe { vdupq_n_u64(0) }
}

#[inline(always)]
unsafe fn eor3(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
    #[cfg(target_feature = "sha3")]
    {
        unsafe { veor3q_u64(a, b, c) }
    }
    #[cfg(not(target_feature = "sha3"))]
    {
        unsafe { veorq_u64(a, veorq_u64(b, c)) }
    }
}

#[inline(always)]
unsafe fn swap64(v: uint64x2_t) -> uint64x2_t {
    unsafe { vextq_u64::<1>(v, v) }
}

#[inline(always)]
unsafe fn pmull_lo(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
    unsafe { transmute(vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b))) }
}

#[inline(always)]
unsafe fn pmull_hi(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
    unsafe {
        transmute(vmull_high_p64(
            vreinterpretq_p64_u64(a),
            vreinterpretq_p64_u64(b),
        ))
    }
}

/// Pure-NEON 2-PMULL reduction of `lo + cross * X^64 + hi * X^128` mod `X^128 + 0x87`.
#[inline(always)]
unsafe fn reduce_cross(
    lo: uint64x2_t,
    cross: uint64x2_t,
    hi: uint64x2_t,
    poly: uint64x2_t,
    zero: uint64x2_t,
) -> uint64x2_t {
    unsafe {
        let upper = pmull_hi(hi, poly);
        let mid = veorq_u64(cross, upper);
        let spill = veorq_u64(hi, swap64(mid));
        let lower = pmull_lo(spill, poly);
        let shifted = vextq_u64::<1>(zero, mid);
        eor3(lo, lower, shifted)
    }
}

/// Schoolbook 128-bit multiplication with fused `eor3(m0, m1, upper)` reduction.
#[inline(always)]
unsafe fn mul_vec(a: uint64x2_t, b: uint64x2_t, poly: uint64x2_t, zero: uint64x2_t) -> uint64x2_t {
    unsafe {
        let b_sw = swap64(b);
        let lo = pmull_lo(a, b);
        let hi = pmull_hi(a, b);
        let m0 = pmull_lo(a, b_sw);
        let m1 = pmull_hi(a, b_sw);
        let upper = pmull_hi(hi, poly);
        let mid = eor3(m0, m1, upper);
        let spill = veorq_u64(hi, swap64(mid));
        let lower = pmull_lo(spill, poly);
        let shifted = vextq_u64::<1>(zero, mid);
        eor3(lo, lower, shifted)
    }
}

/// Precomputed shifted-scalar R/F vectors for a fixed scalar `b` (the
/// standard-basis analogue of Tarsha Kurdi & Möller, ePrint 2025/2171,
/// Lemmas 2-3): `c = X^64 * b mod (X^128 + 0x87) = (b0 * X^64) ^ (b1 * 0x87)`.
///
/// Storing `bc0 = [b0, c0]` and `bc1 = [b1, c1]` lets any `a * b` split into
/// `L = a0*b0 ^ a1*c0` (deg <= 126) and `H = a0*b1 ^ a1*c1` (deg <= 126), so
/// `H_hi` has degree <= 62 and `H_hi * 0x87` has degree <= 69 < 128. Thus
/// modular reduction needs only one `pmull_hi(H, poly)` instead of two, and
/// multi-term fixed-scalar linear combinations need only two accumulators `(L, H)`.
#[derive(Clone, Copy)]
struct RfScalar {
    bc0: uint64x2_t,
    bc1: uint64x2_t,
}

#[inline(always)]
unsafe fn precompute_rf(b: uint64x2_t, poly: uint64x2_t, zero: uint64x2_t) -> RfScalar {
    unsafe {
        let t = pmull_hi(b, poly);
        let c = veorq_u64(vextq_u64::<1>(zero, b), t);
        RfScalar {
            bc0: vzip1q_u64(b, c),
            bc1: vzip2q_u64(b, c),
        }
    }
}

/// Fixed-scalar 128-bit multiplication via precomputed shifted-scalar R/F (5 PMULLs, 2-deep).
#[inline(always)]
unsafe fn mul_rf(a: uint64x2_t, s: RfScalar, poly: uint64x2_t, zero: uint64x2_t) -> uint64x2_t {
    unsafe {
        let l = veorq_u64(pmull_lo(a, s.bc0), pmull_hi(a, s.bc0));
        let h = veorq_u64(pmull_lo(a, s.bc1), pmull_hi(a, s.bc1));
        let red = pmull_hi(h, poly);
        let shifted = vextq_u64::<1>(zero, h);
        eor3(l, red, shifted)
    }
}

/// Fixed-scalar 128-bit multiplication fused with XOR into `acc` (5 PMULLs, 2-deep).
#[inline(always)]
unsafe fn mul_rf_add(
    acc: uint64x2_t,
    a: uint64x2_t,
    s: RfScalar,
    poly: uint64x2_t,
    zero: uint64x2_t,
) -> uint64x2_t {
    unsafe {
        let l = eor3(acc, pmull_lo(a, s.bc0), pmull_hi(a, s.bc0));
        let h = veorq_u64(pmull_lo(a, s.bc1), pmull_hi(a, s.bc1));
        let red = pmull_hi(h, poly);
        let shifted = vextq_u64::<1>(zero, h);
        eor3(l, red, shifted)
    }
}

/// Initialize unreduced R/F accumulators `(L, H)` from `a * s`.
#[inline(always)]
unsafe fn init_rf(a: uint64x2_t, s: RfScalar) -> (uint64x2_t, uint64x2_t) {
    unsafe {
        (
            veorq_u64(pmull_lo(a, s.bc0), pmull_hi(a, s.bc0)),
            veorq_u64(pmull_lo(a, s.bc1), pmull_hi(a, s.bc1)),
        )
    }
}

/// Accumulate `a * s` into unreduced R/F accumulators `(L, H)`.
#[inline(always)]
unsafe fn acc_rf(l: &mut uint64x2_t, h: &mut uint64x2_t, a: uint64x2_t, s: RfScalar) {
    unsafe {
        *l = eor3(*l, pmull_lo(a, s.bc0), pmull_hi(a, s.bc0));
        *h = eor3(*h, pmull_lo(a, s.bc1), pmull_hi(a, s.bc1));
    }
}

/// Single-PMULL reduction of unreduced R/F accumulators `L ^ X^64 * H mod (X^128 + 0x87)`.
#[inline(always)]
unsafe fn reduce_rf(
    l: uint64x2_t,
    h: uint64x2_t,
    poly: uint64x2_t,
    zero: uint64x2_t,
) -> uint64x2_t {
    unsafe {
        let red = pmull_hi(h, poly);
        let shifted = vextq_u64::<1>(zero, h);
        eor3(l, red, shifted)
    }
}

/// Multiply by a polynomial of degree below 64 (`vlow = vdupq_n_u64(low)`)
/// fused with XOR into `acc`.
#[inline(always)]
unsafe fn mul_short_add(
    acc: uint64x2_t,
    a: uint64x2_t,
    vlow: uint64x2_t,
    poly: uint64x2_t,
    zero: uint64x2_t,
) -> uint64x2_t {
    unsafe {
        let lower = veorq_u64(acc, pmull_lo(a, vlow));
        let upper = pmull_hi(a, vlow);
        let spill = pmull_hi(upper, poly);
        let shifted = vextq_u64::<1>(zero, upper);
        eor3(lower, spill, shifted)
    }
}

/// Accumulate two independent Karatsuba products into unreduced `(lo, mid, hi)`
/// where `cross = mid ^ lo ^ hi` is reconstructed once after the loop.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
unsafe fn acc_kara2(
    lo: &mut uint64x2_t,
    mid: &mut uint64x2_t,
    hi: &mut uint64x2_t,
    a0: uint64x2_t,
    a0x: uint64x2_t,
    b0: uint64x2_t,
    b0x: uint64x2_t,
    a1: uint64x2_t,
    a1x: uint64x2_t,
    b1: uint64x2_t,
    b1x: uint64x2_t,
) {
    unsafe {
        *lo = eor3(*lo, pmull_lo(a0, b0), pmull_lo(a1, b1));
        *hi = eor3(*hi, pmull_hi(a0, b0), pmull_hi(a1, b1));
        *mid = eor3(*mid, pmull_lo(a0x, b0x), pmull_lo(a1x, b1x));
    }
}

/// Accumulate a single Karatsuba product into unreduced `(lo, mid, hi)`.
#[inline(always)]
unsafe fn acc_kara1(
    lo: &mut uint64x2_t,
    mid: &mut uint64x2_t,
    hi: &mut uint64x2_t,
    a: uint64x2_t,
    ax: uint64x2_t,
    b: uint64x2_t,
    bx: uint64x2_t,
) {
    unsafe {
        *lo = veorq_u64(*lo, pmull_lo(a, b));
        *hi = veorq_u64(*hi, pmull_hi(a, b));
        *mid = veorq_u64(*mid, pmull_lo(ax, bx));
    }
}

/// Multiply by a polynomial of degree below 64 (`vlow = vdupq_n_u64(low)`).
#[inline(always)]
unsafe fn mul_short(
    a: uint64x2_t,
    vlow: uint64x2_t,
    poly: uint64x2_t,
    zero: uint64x2_t,
) -> uint64x2_t {
    unsafe {
        let lower = pmull_lo(a, vlow);
        let upper = pmull_hi(a, vlow);
        let spill = pmull_hi(upper, poly);
        let shifted = vextq_u64::<1>(zero, upper);
        eor3(lower, spill, shifted)
    }
}

/// Pure-NEON squaring in `GF(2^128)` (4 PMULLs total, no cross term).
#[inline(always)]
unsafe fn square_vec(a: uint64x2_t, poly: uint64x2_t, zero: uint64x2_t) -> uint64x2_t {
    unsafe {
        let lo = pmull_lo(a, a);
        let hi = pmull_hi(a, a);
        let upper = pmull_hi(hi, poly);
        let spill = veorq_u64(hi, swap64(upper));
        let lower = pmull_lo(spill, poly);
        let shifted = vextq_u64::<1>(zero, upper);
        eor3(lo, lower, shifted)
    }
}

/// Accumulate unreduced `a * b` into `(lo, cross, hi)` using precomputed `b_sw = swap64(b)`.
#[inline(always)]
unsafe fn acc_mul_sw(
    lo: &mut uint64x2_t,
    cross: &mut uint64x2_t,
    hi: &mut uint64x2_t,
    a: uint64x2_t,
    b: uint64x2_t,
    b_sw: uint64x2_t,
) {
    unsafe {
        *lo = veorq_u64(*lo, pmull_lo(a, b));
        *hi = veorq_u64(*hi, pmull_hi(a, b));
        *cross = eor3(*cross, pmull_lo(a, b_sw), pmull_hi(a, b_sw));
    }
}

/// Accumulate two independent unreduced products `(a0 * b0) ^ (a1 * b1)` into `(lo, cross, hi)`
/// with a single `eor3` on the loop-carried `*cross` accumulator to minimize latency.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
unsafe fn acc_mul2(
    lo: &mut uint64x2_t,
    cross: &mut uint64x2_t,
    hi: &mut uint64x2_t,
    a0: uint64x2_t,
    b0: uint64x2_t,
    b0_sw: uint64x2_t,
    a1: uint64x2_t,
    b1: uint64x2_t,
    b1_sw: uint64x2_t,
) {
    unsafe {
        *lo = eor3(*lo, pmull_lo(a0, b0), pmull_lo(a1, b1));
        *hi = eor3(*hi, pmull_hi(a0, b0), pmull_hi(a1, b1));
        let c0 = veorq_u64(pmull_lo(a0, b0_sw), pmull_hi(a0, b0_sw));
        let c1 = veorq_u64(pmull_lo(a1, b1_sw), pmull_hi(a1, b1_sw));
        *cross = eor3(*cross, c0, c1);
    }
}

/// Variant of [`acc_mul2`] with fewer total XORs when the caller already interleaves
/// two independent accumulators to hide the loop-carried `*cross` chain.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
unsafe fn acc_mul2_paired(
    lo: &mut uint64x2_t,
    cross: &mut uint64x2_t,
    hi: &mut uint64x2_t,
    a0: uint64x2_t,
    b0: uint64x2_t,
    b0_sw: uint64x2_t,
    a1: uint64x2_t,
    b1: uint64x2_t,
    b1_sw: uint64x2_t,
) {
    unsafe {
        *lo = eor3(*lo, pmull_lo(a0, b0), pmull_lo(a1, b1));
        *hi = eor3(*hi, pmull_hi(a0, b0), pmull_hi(a1, b1));
        *cross = eor3(*cross, pmull_lo(a0, b0_sw), pmull_hi(a0, b0_sw));
        *cross = eor3(*cross, pmull_lo(a1, b1_sw), pmull_hi(a1, b1_sw));
    }
}

// ---------------------------------------------------------------------------
// Scalar / small-batch operations
// ---------------------------------------------------------------------------

#[inline(always)]
pub(crate) unsafe fn mul_128(a: u128, b: u128) -> u128 {
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        to_u128(mul_vec(from_u128(a), from_u128(b), poly, zero))
    }
}

#[inline(always)]
pub(crate) unsafe fn square_128(a: u128) -> u128 {
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        to_u128(square_vec(from_u128(a), poly, zero))
    }
}

#[inline(always)]
pub(crate) unsafe fn reduce_schoolbook_128(parts: [u128; 3]) -> u128 {
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        to_u128(reduce_cross(
            from_u128(parts[0]),
            from_u128(parts[1]),
            from_u128(parts[2]),
            poly,
            zero,
        ))
    }
}

/// Itoh-Tsujii inversion in `GF(2^128)`: 10 multiplications + 127 squarings in NEON.
pub(crate) unsafe fn inverse_128(a: u128) -> u128 {
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let x = from_u128(a);
        let sq = |mut v: uint64x2_t, n: usize| -> uint64x2_t {
            for _ in 0..n {
                v = square_vec(v, poly, zero);
            }
            v
        };
        let mul = |u: uint64x2_t, v: uint64x2_t| -> uint64x2_t { mul_vec(u, v, poly, zero) };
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
        to_u128(sq(t127, 1))
    }
}

#[inline(always)]
pub(crate) unsafe fn independent_products<const N: usize>(a: [F128; N], b: [F128; N]) -> [F128; N] {
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let mut out = [F128::ZERO; N];
        let mut i = 0;
        while i + 4 <= N {
            let a0 = load(a.as_ptr().add(i));
            let b0 = load(b.as_ptr().add(i));
            let a1 = load(a.as_ptr().add(i + 1));
            let b1 = load(b.as_ptr().add(i + 1));
            let a2 = load(a.as_ptr().add(i + 2));
            let b2 = load(b.as_ptr().add(i + 2));
            let a3 = load(a.as_ptr().add(i + 3));
            let b3 = load(b.as_ptr().add(i + 3));
            let r0 = mul_vec(a0, b0, poly, zero);
            let r1 = mul_vec(a1, b1, poly, zero);
            let r2 = mul_vec(a2, b2, poly, zero);
            let r3 = mul_vec(a3, b3, poly, zero);
            store(out.as_mut_ptr().add(i), r0);
            store(out.as_mut_ptr().add(i + 1), r1);
            store(out.as_mut_ptr().add(i + 2), r2);
            store(out.as_mut_ptr().add(i + 3), r3);
            i += 4;
        }
        while i < N {
            let va = load(a.as_ptr().add(i));
            let vb = load(b.as_ptr().add(i));
            store(out.as_mut_ptr().add(i), mul_vec(va, vb, poly, zero));
            i += 1;
        }
        out
    }
}

#[inline(always)]
pub(crate) unsafe fn low_limb_products<const N: usize>(a: [F128; N], low: u64) -> [F128; N] {
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let vlow = vdupq_n_u64(low);
        let mut out = [F128::ZERO; N];
        let mut i = 0;
        while i + 4 <= N {
            let a0 = load(a.as_ptr().add(i));
            let a1 = load(a.as_ptr().add(i + 1));
            let a2 = load(a.as_ptr().add(i + 2));
            let a3 = load(a.as_ptr().add(i + 3));
            let r0 = mul_short(a0, vlow, poly, zero);
            let r1 = mul_short(a1, vlow, poly, zero);
            let r2 = mul_short(a2, vlow, poly, zero);
            let r3 = mul_short(a3, vlow, poly, zero);
            store(out.as_mut_ptr().add(i), r0);
            store(out.as_mut_ptr().add(i + 1), r1);
            store(out.as_mut_ptr().add(i + 2), r2);
            store(out.as_mut_ptr().add(i + 3), r3);
            i += 4;
        }
        while i < N {
            let va = load(a.as_ptr().add(i));
            store(out.as_mut_ptr().add(i), mul_short(va, vlow, poly, zero));
            i += 1;
        }
        out
    }
}

// ---------------------------------------------------------------------------
// ProductSum accumulation kernels
// ---------------------------------------------------------------------------

/// Accumulate one product into schoolbook `[lo, cross, hi]`.
#[inline(always)]
pub(crate) unsafe fn add_product(acc: &mut [u128; 3], a: F128, b: F128) {
    unsafe {
        let va = from_u128(a.bits());
        let vb = from_u128(b.bits());
        let vb_sw = swap64(vb);
        let lo = veorq_u64(from_u128(acc[0]), pmull_lo(va, vb));
        let cross = eor3(from_u128(acc[1]), pmull_lo(va, vb_sw), pmull_hi(va, vb_sw));
        let hi = veorq_u64(from_u128(acc[2]), pmull_hi(va, vb));
        acc[0] = to_u128(lo);
        acc[1] = to_u128(cross);
        acc[2] = to_u128(hi);
    }
}

/// Accumulate `a[i] * b[i]` into schoolbook `[lo, cross, hi]`, reducing zero times in the loop.
pub(crate) unsafe fn add_pairs(acc: &mut [u128; 3], a: &[F128], b: &[F128]) {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        let len = a.len();
        let pa = a.as_ptr();
        let pb = b.as_ptr();
        let zero = zero_vec();
        let mut lo0 = zero;
        let mut c0 = zero;
        let mut hi0 = zero;
        let mut lo1 = zero;
        let mut c1 = zero;
        let mut hi1 = zero;
        let mut i = 0;

        while i + 4 <= len {
            let a0 = load(pa.add(i));
            let b0 = load(pb.add(i));
            let a1 = load(pa.add(i + 1));
            let b1 = load(pb.add(i + 1));
            let a2 = load(pa.add(i + 2));
            let b2 = load(pb.add(i + 2));
            let a3 = load(pa.add(i + 3));
            let b3 = load(pb.add(i + 3));
            let b0s = swap64(b0);
            let b1s = swap64(b1);
            let b2s = swap64(b2);
            let b3s = swap64(b3);
            acc_mul2_paired(&mut lo0, &mut c0, &mut hi0, a0, b0, b0s, a2, b2, b2s);
            acc_mul2_paired(&mut lo1, &mut c1, &mut hi1, a1, b1, b1s, a3, b3, b3s);
            i += 4;
        }
        while i < len {
            let va = load(pa.add(i));
            let vb = load(pb.add(i));
            acc_mul_sw(&mut lo0, &mut c0, &mut hi0, va, vb, swap64(vb));
            i += 1;
        }

        acc[0] ^= to_u128(veorq_u64(lo0, lo1));
        acc[1] ^= to_u128(veorq_u64(c0, c1));
        acc[2] ^= to_u128(veorq_u64(hi0, hi1));
    }
}

// ---------------------------------------------------------------------------
// Slice / scalar kernels (4-way unrolled)
// ---------------------------------------------------------------------------

pub(crate) unsafe fn mul_slices(a: &[F128], b: &[F128], out: &mut [F128]) {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        debug_assert_eq!(a.len(), out.len());
        let poly = poly_vec();
        let zero = zero_vec();
        let len = a.len();
        let pa = a.as_ptr();
        let pb = b.as_ptr();
        let po = out.as_mut_ptr();
        let mut i = 0;
        while i + 4 <= len {
            let a0 = load(pa.add(i));
            let b0 = load(pb.add(i));
            let a1 = load(pa.add(i + 1));
            let b1 = load(pb.add(i + 1));
            let a2 = load(pa.add(i + 2));
            let b2 = load(pb.add(i + 2));
            let a3 = load(pa.add(i + 3));
            let b3 = load(pb.add(i + 3));
            let r0 = mul_vec(a0, b0, poly, zero);
            let r1 = mul_vec(a1, b1, poly, zero);
            let r2 = mul_vec(a2, b2, poly, zero);
            let r3 = mul_vec(a3, b3, poly, zero);
            store(po.add(i), r0);
            store(po.add(i + 1), r1);
            store(po.add(i + 2), r2);
            store(po.add(i + 3), r3);
            i += 4;
        }
        while i < len {
            store(
                po.add(i),
                mul_vec(load(pa.add(i)), load(pb.add(i)), poly, zero),
            );
            i += 1;
        }
    }
}

pub(crate) unsafe fn mul_assign_slice(a: &mut [F128], b: &[F128]) {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        let poly = poly_vec();
        let zero = zero_vec();
        let len = a.len();
        let pa = a.as_mut_ptr();
        let pb = b.as_ptr();
        let mut i = 0;
        while i + 4 <= len {
            let a0 = load(pa.add(i));
            let b0 = load(pb.add(i));
            let a1 = load(pa.add(i + 1));
            let b1 = load(pb.add(i + 1));
            let a2 = load(pa.add(i + 2));
            let b2 = load(pb.add(i + 2));
            let a3 = load(pa.add(i + 3));
            let b3 = load(pb.add(i + 3));
            let r0 = mul_vec(a0, b0, poly, zero);
            let r1 = mul_vec(a1, b1, poly, zero);
            let r2 = mul_vec(a2, b2, poly, zero);
            let r3 = mul_vec(a3, b3, poly, zero);
            store(pa.add(i), r0);
            store(pa.add(i + 1), r1);
            store(pa.add(i + 2), r2);
            store(pa.add(i + 3), r3);
            i += 4;
        }
        while i < len {
            store(
                pa.add(i),
                mul_vec(load(pa.add(i)), load(pb.add(i)), poly, zero),
            );
            i += 1;
        }
    }
}

pub(crate) unsafe fn square_slice(src: &[F128], dst: &mut [F128]) {
    unsafe {
        debug_assert_eq!(src.len(), dst.len());
        let poly = poly_vec();
        let zero = zero_vec();
        let len = src.len();
        let ps = src.as_ptr();
        let pd = dst.as_mut_ptr();
        let mut i = 0;
        while i + 4 <= len {
            let a0 = load(ps.add(i));
            let a1 = load(ps.add(i + 1));
            let a2 = load(ps.add(i + 2));
            let a3 = load(ps.add(i + 3));
            let r0 = square_vec(a0, poly, zero);
            let r1 = square_vec(a1, poly, zero);
            let r2 = square_vec(a2, poly, zero);
            let r3 = square_vec(a3, poly, zero);
            store(pd.add(i), r0);
            store(pd.add(i + 1), r1);
            store(pd.add(i + 2), r2);
            store(pd.add(i + 3), r3);
            i += 4;
        }
        while i < len {
            store(pd.add(i), square_vec(load(ps.add(i)), poly, zero));
            i += 1;
        }
    }
}

pub(crate) unsafe fn mul_scalar_into(src: &[F128], dst: &mut [F128], scalar: F128) {
    unsafe {
        debug_assert_eq!(src.len(), dst.len());
        let poly = poly_vec();
        let zero = zero_vec();
        let len = src.len();
        let ps = src.as_ptr();
        let pd = dst.as_mut_ptr();
        let mut i = 0;
        if let Some(low) = scalar.low_limb() {
            let vlow = vdupq_n_u64(low);
            while i + 4 <= len {
                let a0 = load(ps.add(i));
                let a1 = load(ps.add(i + 1));
                let a2 = load(ps.add(i + 2));
                let a3 = load(ps.add(i + 3));
                store(pd.add(i), mul_short(a0, vlow, poly, zero));
                store(pd.add(i + 1), mul_short(a1, vlow, poly, zero));
                store(pd.add(i + 2), mul_short(a2, vlow, poly, zero));
                store(pd.add(i + 3), mul_short(a3, vlow, poly, zero));
                i += 4;
            }
            while i < len {
                store(pd.add(i), mul_short(load(ps.add(i)), vlow, poly, zero));
                i += 1;
            }
            return;
        }
        let rf = precompute_rf(from_u128(scalar.bits()), poly, zero);
        while i + 4 <= len {
            let a0 = load(ps.add(i));
            let a1 = load(ps.add(i + 1));
            let a2 = load(ps.add(i + 2));
            let a3 = load(ps.add(i + 3));
            let r0 = mul_rf(a0, rf, poly, zero);
            let r1 = mul_rf(a1, rf, poly, zero);
            let r2 = mul_rf(a2, rf, poly, zero);
            let r3 = mul_rf(a3, rf, poly, zero);
            store(pd.add(i), r0);
            store(pd.add(i + 1), r1);
            store(pd.add(i + 2), r2);
            store(pd.add(i + 3), r3);
            i += 4;
        }
        while i < len {
            store(pd.add(i), mul_rf(load(ps.add(i)), rf, poly, zero));
            i += 1;
        }
    }
}

pub(crate) unsafe fn mul_scalar_in_place(data: &mut [F128], scalar: F128) {
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let len = data.len();
        let p = data.as_mut_ptr();
        let mut i = 0;
        if let Some(low) = scalar.low_limb() {
            let vlow = vdupq_n_u64(low);
            while i + 4 <= len {
                let a0 = load(p.add(i));
                let a1 = load(p.add(i + 1));
                let a2 = load(p.add(i + 2));
                let a3 = load(p.add(i + 3));
                store(p.add(i), mul_short(a0, vlow, poly, zero));
                store(p.add(i + 1), mul_short(a1, vlow, poly, zero));
                store(p.add(i + 2), mul_short(a2, vlow, poly, zero));
                store(p.add(i + 3), mul_short(a3, vlow, poly, zero));
                i += 4;
            }
            while i < len {
                store(p.add(i), mul_short(load(p.add(i)), vlow, poly, zero));
                i += 1;
            }
            return;
        }
        let rf = precompute_rf(from_u128(scalar.bits()), poly, zero);
        while i + 4 <= len {
            let a0 = load(p.add(i));
            let a1 = load(p.add(i + 1));
            let a2 = load(p.add(i + 2));
            let a3 = load(p.add(i + 3));
            let r0 = mul_rf(a0, rf, poly, zero);
            let r1 = mul_rf(a1, rf, poly, zero);
            let r2 = mul_rf(a2, rf, poly, zero);
            let r3 = mul_rf(a3, rf, poly, zero);
            store(p.add(i), r0);
            store(p.add(i + 1), r1);
            store(p.add(i + 2), r2);
            store(p.add(i + 3), r3);
            i += 4;
        }
        while i < len {
            store(p.add(i), mul_rf(load(p.add(i)), rf, poly, zero));
            i += 1;
        }
    }
}

pub(crate) unsafe fn mul_and_xor_scalar(lo: &mut [F128], hi: &mut [F128], scalar: F128) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        let poly = poly_vec();
        let zero = zero_vec();
        let rf = precompute_rf(from_u128(scalar.bits()), poly, zero);
        let len = lo.len();
        let plo = lo.as_mut_ptr();
        let phi = hi.as_mut_ptr();
        let mut i = 0;
        while i + 4 <= len {
            let a0 = load(plo.add(i));
            let a1 = load(plo.add(i + 1));
            let a2 = load(plo.add(i + 2));
            let a3 = load(plo.add(i + 3));
            let h0 = mul_rf(a0, rf, poly, zero);
            let h1 = mul_rf(a1, rf, poly, zero);
            let h2 = mul_rf(a2, rf, poly, zero);
            let h3 = mul_rf(a3, rf, poly, zero);
            store(plo.add(i), veorq_u64(a0, h0));
            store(plo.add(i + 1), veorq_u64(a1, h1));
            store(plo.add(i + 2), veorq_u64(a2, h2));
            store(plo.add(i + 3), veorq_u64(a3, h3));
            store(phi.add(i), h0);
            store(phi.add(i + 1), h1);
            store(phi.add(i + 2), h2);
            store(phi.add(i + 3), h3);
            i += 4;
        }
        while i < len {
            let a = load(plo.add(i));
            let h = mul_rf(a, rf, poly, zero);
            store(plo.add(i), veorq_u64(a, h));
            store(phi.add(i), h);
            i += 1;
        }
    }
}

pub(crate) unsafe fn mul_add_scalar_into(lo: &[F128], hi: &[F128], out: &mut [F128], scalar: F128) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        debug_assert_eq!(lo.len(), out.len());
        let poly = poly_vec();
        let zero = zero_vec();
        let rf = precompute_rf(from_u128(scalar.bits()), poly, zero);
        let len = lo.len();
        let plo = lo.as_ptr();
        let phi = hi.as_ptr();
        let po = out.as_mut_ptr();
        let mut i = 0;
        while i + 4 <= len {
            let l0 = load(plo.add(i));
            let l1 = load(plo.add(i + 1));
            let l2 = load(plo.add(i + 2));
            let l3 = load(plo.add(i + 3));
            let h0 = load(phi.add(i));
            let h1 = load(phi.add(i + 1));
            let h2 = load(phi.add(i + 2));
            let h3 = load(phi.add(i + 3));
            let r0 = mul_rf_add(l0, h0, rf, poly, zero);
            let r1 = mul_rf_add(l1, h1, rf, poly, zero);
            let r2 = mul_rf_add(l2, h2, rf, poly, zero);
            let r3 = mul_rf_add(l3, h3, rf, poly, zero);
            store(po.add(i), r0);
            store(po.add(i + 1), r1);
            store(po.add(i + 2), r2);
            store(po.add(i + 3), r3);
            i += 4;
        }
        while i < len {
            let l = load(plo.add(i));
            let h = load(phi.add(i));
            store(po.add(i), mul_rf_add(l, h, rf, poly, zero));
            i += 1;
        }
    }
}

pub(crate) unsafe fn bind_pairs_in_place(values: &mut [F128], x: F128) {
    unsafe {
        let half = values.len() / 2;
        let poly = poly_vec();
        let zero = zero_vec();
        let rf = precompute_rf(from_u128(x.bits()), poly, zero);
        let ptr = values.as_mut_ptr();
        let mut i = 0;
        while i + 4 <= half {
            // Load all 8 inputs before writing the 4 outputs (safe even at i = 0).
            let l0 = load(ptr.add(2 * i));
            let h0 = load(ptr.add(2 * i + 1));
            let l1 = load(ptr.add(2 * i + 2));
            let h1 = load(ptr.add(2 * i + 3));
            let l2 = load(ptr.add(2 * i + 4));
            let h2 = load(ptr.add(2 * i + 5));
            let l3 = load(ptr.add(2 * i + 6));
            let h3 = load(ptr.add(2 * i + 7));
            let r0 = mul_rf_add(l0, veorq_u64(l0, h0), rf, poly, zero);
            let r1 = mul_rf_add(l1, veorq_u64(l1, h1), rf, poly, zero);
            let r2 = mul_rf_add(l2, veorq_u64(l2, h2), rf, poly, zero);
            let r3 = mul_rf_add(l3, veorq_u64(l3, h3), rf, poly, zero);
            store(ptr.add(i), r0);
            store(ptr.add(i + 1), r1);
            store(ptr.add(i + 2), r2);
            store(ptr.add(i + 3), r3);
            i += 4;
        }
        while i < half {
            let l = load(ptr.add(2 * i));
            let h = load(ptr.add(2 * i + 1));
            let r = mul_rf_add(l, veorq_u64(l, h), rf, poly, zero);
            store(ptr.add(i), r);
            i += 1;
        }
    }
}

pub(crate) unsafe fn bind_halves_in_place(lo: &mut [F128], hi: &[F128], x: F128) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        let poly = poly_vec();
        let zero = zero_vec();
        let rf = precompute_rf(from_u128(x.bits()), poly, zero);
        let len = lo.len();
        let plo = lo.as_mut_ptr();
        let phi = hi.as_ptr();
        let mut i = 0;
        while i + 4 <= len {
            let l0 = load(plo.add(i));
            let h0 = load(phi.add(i));
            let l1 = load(plo.add(i + 1));
            let h1 = load(phi.add(i + 1));
            let l2 = load(plo.add(i + 2));
            let h2 = load(phi.add(i + 2));
            let l3 = load(plo.add(i + 3));
            let h3 = load(phi.add(i + 3));
            let r0 = mul_rf_add(l0, veorq_u64(l0, h0), rf, poly, zero);
            let r1 = mul_rf_add(l1, veorq_u64(l1, h1), rf, poly, zero);
            let r2 = mul_rf_add(l2, veorq_u64(l2, h2), rf, poly, zero);
            let r3 = mul_rf_add(l3, veorq_u64(l3, h3), rf, poly, zero);
            store(plo.add(i), r0);
            store(plo.add(i + 1), r1);
            store(plo.add(i + 2), r2);
            store(plo.add(i + 3), r3);
            i += 4;
        }
        while i < len {
            let l = load(plo.add(i));
            let h = load(phi.add(i));
            let r = mul_rf_add(l, veorq_u64(l, h), rf, poly, zero);
            store(plo.add(i), r);
            i += 1;
        }
    }
}

// ---------------------------------------------------------------------------
// Sumcheck and dot-product kernels
// ---------------------------------------------------------------------------

pub(crate) unsafe fn sumcheck_dot_round(a: &[F128], b: &[F128]) -> [F128; 2] {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        let len = a.len();
        let pairs = len / 2;
        let pa = a.as_ptr();
        let pb = b.as_ptr();
        let poly = poly_vec();
        let zero = zero_vec();
        let mut e_lo = zero;
        let mut e_c = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_c = zero;
        let mut q_hi = zero;

        let mut i = 0;
        while i + 2 <= pairs {
            let j = 2 * i;
            let a0 = load(pa.add(j));
            let a1 = load(pa.add(j + 1));
            let a2 = load(pa.add(j + 2));
            let a3 = load(pa.add(j + 3));
            let b0 = load(pb.add(j));
            let b1 = load(pb.add(j + 1));
            let b2 = load(pb.add(j + 2));
            let b3 = load(pb.add(j + 3));
            let da0 = veorq_u64(a0, a1);
            let db0 = veorq_u64(b0, b1);
            let da1 = veorq_u64(a2, a3);
            let db1 = veorq_u64(b2, b3);
            acc_mul2(
                &mut e_lo,
                &mut e_c,
                &mut e_hi,
                a0,
                b0,
                swap64(b0),
                a2,
                b2,
                swap64(b2),
            );
            acc_mul2(
                &mut q_lo,
                &mut q_c,
                &mut q_hi,
                da0,
                db0,
                swap64(db0),
                da1,
                db1,
                swap64(db1),
            );
            i += 2;
        }
        while i < pairs {
            let a0 = load(pa.add(2 * i));
            let a1 = load(pa.add(2 * i + 1));
            let b0 = load(pb.add(2 * i));
            let b1 = load(pb.add(2 * i + 1));
            let da = veorq_u64(a0, a1);
            let db = veorq_u64(b0, b1);
            acc_mul_sw(&mut e_lo, &mut e_c, &mut e_hi, a0, b0, swap64(b0));
            acc_mul_sw(&mut q_lo, &mut q_c, &mut q_hi, da, db, swap64(db));
            i += 1;
        }
        if len & 1 != 0 {
            let a0 = load(pa.add(len - 1));
            let b0 = load(pb.add(len - 1));
            let b0s = swap64(b0);
            let lo = pmull_lo(a0, b0);
            let hi = pmull_hi(a0, b0);
            let cross = veorq_u64(pmull_lo(a0, b0s), pmull_hi(a0, b0s));
            e_lo = veorq_u64(e_lo, lo);
            e_c = veorq_u64(e_c, cross);
            e_hi = veorq_u64(e_hi, hi);
            q_lo = veorq_u64(q_lo, lo);
            q_c = veorq_u64(q_c, cross);
            q_hi = veorq_u64(q_hi, hi);
        }
        [
            F128::from_bits(to_u128(reduce_cross(e_lo, e_c, e_hi, poly, zero))),
            F128::from_bits(to_u128(reduce_cross(q_lo, q_c, q_hi, poly, zero))),
        ]
    }
}

pub(crate) unsafe fn fold_sumcheck_dot_round(
    left: &mut [F128],
    right: &mut [F128],
    at: F128,
) -> [F128; 2] {
    unsafe {
        debug_assert_eq!(left.len(), right.len());
        let len = left.len();
        let poly = poly_vec();
        let zero = zero_vec();
        let rf_x = precompute_rf(from_u128(at.bits()), poly, zero);
        let pl = left.as_mut_ptr();
        let pr = right.as_mut_ptr();
        let mut e_lo = zero;
        let mut e_c = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_c = zero;
        let mut q_hi = zero;

        let interp = |lo: uint64x2_t, hi: uint64x2_t| -> uint64x2_t {
            mul_rf_add(lo, veorq_u64(lo, hi), rf_x, poly, zero)
        };

        let groups = len / 4;
        let mut i = 0;
        while i + 2 <= groups {
            let j = 4 * i;
            // Load 8 elements from each side before storing 4 folded elements (aliasing-safe at i = 0).
            let a0 = interp(load(pl.add(j)), load(pl.add(j + 1)));
            let a1 = interp(load(pl.add(j + 2)), load(pl.add(j + 3)));
            let a2 = interp(load(pl.add(j + 4)), load(pl.add(j + 5)));
            let a3 = interp(load(pl.add(j + 6)), load(pl.add(j + 7)));
            let b0 = interp(load(pr.add(j)), load(pr.add(j + 1)));
            let b1 = interp(load(pr.add(j + 2)), load(pr.add(j + 3)));
            let b2 = interp(load(pr.add(j + 4)), load(pr.add(j + 5)));
            let b3 = interp(load(pr.add(j + 6)), load(pr.add(j + 7)));
            store(pl.add(2 * i), a0);
            store(pl.add(2 * i + 1), a1);
            store(pl.add(2 * i + 2), a2);
            store(pl.add(2 * i + 3), a3);
            store(pr.add(2 * i), b0);
            store(pr.add(2 * i + 1), b1);
            store(pr.add(2 * i + 2), b2);
            store(pr.add(2 * i + 3), b3);

            let da0 = veorq_u64(a0, a1);
            let db0 = veorq_u64(b0, b1);
            let da1 = veorq_u64(a2, a3);
            let db1 = veorq_u64(b2, b3);
            acc_mul2(
                &mut e_lo,
                &mut e_c,
                &mut e_hi,
                a0,
                b0,
                swap64(b0),
                a2,
                b2,
                swap64(b2),
            );
            acc_mul2(
                &mut q_lo,
                &mut q_c,
                &mut q_hi,
                da0,
                db0,
                swap64(db0),
                da1,
                db1,
                swap64(db1),
            );
            i += 2;
        }
        while i < groups {
            let j = 4 * i;
            let a0 = interp(load(pl.add(j)), load(pl.add(j + 1)));
            let a1 = interp(load(pl.add(j + 2)), load(pl.add(j + 3)));
            let b0 = interp(load(pr.add(j)), load(pr.add(j + 1)));
            let b1 = interp(load(pr.add(j + 2)), load(pr.add(j + 3)));
            store(pl.add(2 * i), a0);
            store(pl.add(2 * i + 1), a1);
            store(pr.add(2 * i), b0);
            store(pr.add(2 * i + 1), b1);
            let da = veorq_u64(a0, a1);
            let db = veorq_u64(b0, b1);
            acc_mul_sw(&mut e_lo, &mut e_c, &mut e_hi, a0, b0, swap64(b0));
            acc_mul_sw(&mut q_lo, &mut q_c, &mut q_hi, da, db, swap64(db));
            i += 1;
        }

        let tail = len - (len % 4);
        if tail < len {
            let a0 = interp(
                load(pl.add(tail)),
                if tail + 1 < len {
                    load(pl.add(tail + 1))
                } else {
                    zero
                },
            );
            let b0 = interp(
                load(pr.add(tail)),
                if tail + 1 < len {
                    load(pr.add(tail + 1))
                } else {
                    zero
                },
            );
            let mut a1 = zero;
            let mut b1 = zero;
            if tail + 2 < len {
                a1 = interp(load(pl.add(tail + 2)), zero);
                b1 = interp(load(pr.add(tail + 2)), zero);
                store(pl.add(tail / 2 + 1), a1);
                store(pr.add(tail / 2 + 1), b1);
            }
            store(pl.add(tail / 2), a0);
            store(pr.add(tail / 2), b0);
            let da = veorq_u64(a0, a1);
            let db = veorq_u64(b0, b1);
            acc_mul_sw(&mut e_lo, &mut e_c, &mut e_hi, a0, b0, swap64(b0));
            acc_mul_sw(&mut q_lo, &mut q_c, &mut q_hi, da, db, swap64(db));
        }

        [
            F128::from_bits(to_u128(reduce_cross(e_lo, e_c, e_hi, poly, zero))),
            F128::from_bits(to_u128(reduce_cross(q_lo, q_c, q_hi, poly, zero))),
        ]
    }
}

pub(crate) unsafe fn dot_interleaved_pairs(pairs: &[[F128; 2]], weights: &[F128]) -> [F128; 2] {
    unsafe {
        let len = pairs.len().min(weights.len());
        let poly = poly_vec();
        let zero = zero_vec();
        let mut lo0 = zero;
        let mut c0 = zero;
        let mut hi0 = zero;
        let mut lo1 = zero;
        let mut c1 = zero;
        let mut hi1 = zero;
        let pp = pairs.as_ptr().cast::<F128>();
        let pw = weights.as_ptr();
        let mut i = 0;
        while i + 2 <= len {
            let p00 = load(pp.add(2 * i));
            let p01 = load(pp.add(2 * i + 1));
            let p10 = load(pp.add(2 * i + 2));
            let p11 = load(pp.add(2 * i + 3));
            let w0 = load(pw.add(i));
            let w1 = load(pw.add(i + 1));
            let w0s = swap64(w0);
            let w1s = swap64(w1);
            acc_mul2(&mut lo0, &mut c0, &mut hi0, p00, w0, w0s, p10, w1, w1s);
            acc_mul2(&mut lo1, &mut c1, &mut hi1, p01, w0, w0s, p11, w1, w1s);
            i += 2;
        }
        while i < len {
            let p0 = load(pp.add(2 * i));
            let p1 = load(pp.add(2 * i + 1));
            let w = load(pw.add(i));
            let ws = swap64(w);
            acc_mul_sw(&mut lo0, &mut c0, &mut hi0, p0, w, ws);
            acc_mul_sw(&mut lo1, &mut c1, &mut hi1, p1, w, ws);
            i += 1;
        }
        [
            F128::from_bits(to_u128(reduce_cross(lo0, c0, hi0, poly, zero))),
            F128::from_bits(to_u128(reduce_cross(lo1, c1, hi1, poly, zero))),
        ]
    }
}

// ---------------------------------------------------------------------------
// Batch weight & interleaved kernels
// ---------------------------------------------------------------------------

/// # Safety
/// Caller must ensure `gamma.len() >= rows.len() + 1` and every row in `rows` has `len >= weights.len()`.
pub(crate) unsafe fn batch_weights(weights: &mut [F128], gamma: &[F128], rows: &[Vec<F128>]) {
    debug_assert!(gamma.len() > rows.len());
    debug_assert!(rows.iter().all(|r| r.len() >= weights.len()));
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let rf_g0 = precompute_rf(from_u128(gamma[0].bits()), poly, zero);
        let nrows = rows.len();
        let len = weights.len();
        let pw = weights.as_mut_ptr();

        // Precompute shifted-scalar R/F vectors for up to 16 rows on the stack.
        let zero_rf = RfScalar {
            bc0: zero,
            bc1: zero,
        };
        let mut gs = [zero_rf; 16];
        let cached = nrows.min(16);
        for r in 0..cached {
            gs[r] = precompute_rf(from_u128(gamma[1 + r].bits()), poly, zero);
        }

        let mut i = 0;
        while i + 4 <= len {
            let (mut l0, mut h0) = init_rf(load(pw.add(i)), rf_g0);
            let (mut l1, mut h1) = init_rf(load(pw.add(i + 1)), rf_g0);
            let (mut l2, mut h2) = init_rf(load(pw.add(i + 2)), rf_g0);
            let (mut l3, mut h3) = init_rf(load(pw.add(i + 3)), rf_g0);

            for r in 0..nrows {
                let rf_g = if r < 16 {
                    gs[r]
                } else {
                    precompute_rf(from_u128(gamma[1 + r].bits()), poly, zero)
                };
                let rp = rows[r].as_ptr().add(i);
                acc_rf(&mut l0, &mut h0, load(rp), rf_g);
                acc_rf(&mut l1, &mut h1, load(rp.add(1)), rf_g);
                acc_rf(&mut l2, &mut h2, load(rp.add(2)), rf_g);
                acc_rf(&mut l3, &mut h3, load(rp.add(3)), rf_g);
            }
            store(pw.add(i), reduce_rf(l0, h0, poly, zero));
            store(pw.add(i + 1), reduce_rf(l1, h1, poly, zero));
            store(pw.add(i + 2), reduce_rf(l2, h2, poly, zero));
            store(pw.add(i + 3), reduce_rf(l3, h3, poly, zero));
            i += 4;
        }
        while i < len {
            let (mut l, mut h) = init_rf(load(pw.add(i)), rf_g0);
            for r in 0..nrows {
                let rf_g = if r < 16 {
                    gs[r]
                } else {
                    precompute_rf(from_u128(gamma[1 + r].bits()), poly, zero)
                };
                acc_rf(&mut l, &mut h, load(rows[r].as_ptr().add(i)), rf_g);
            }
            store(pw.add(i), reduce_rf(l, h, poly, zero));
            i += 1;
        }
    }
}

/// # Safety
/// Caller must ensure `lanes > 0`, `weights.len() % lanes == 0`, and each factor `(outer, powers)`
/// satisfies `outer.len() >= weights.len() / lanes` and `powers.len() >= lanes`.
pub(crate) unsafe fn batch_interleaved(
    weights: &mut [F128],
    gamma0: F128,
    factors: &[(Vec<F128>, Vec<F128>)],
    lanes: usize,
) {
    debug_assert!(lanes > 0 && weights.len().is_multiple_of(lanes));
    debug_assert!(
        factors
            .iter()
            .all(|(o, p)| o.len() >= weights.len() / lanes && p.len() >= lanes)
    );
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let rf_g0 = precompute_rf(from_u128(gamma0.bits()), poly, zero);
        let nfac = factors.len();
        let zero_rf = RfScalar {
            bc0: zero,
            bc1: zero,
        };
        let mut row_rf = [zero_rf; 16];
        let cached = nfac.min(16);

        for (i, chunk) in weights.chunks_exact_mut(lanes).enumerate() {
            for f in 0..cached {
                row_rf[f] = precompute_rf(load(factors[f].0.as_ptr().add(i)), poly, zero);
            }
            let cp = chunk.as_mut_ptr();
            let mut j = 0;
            while j + 4 <= lanes {
                let (mut l0, mut h0) = init_rf(load(cp.add(j)), rf_g0);
                let (mut l1, mut h1) = init_rf(load(cp.add(j + 1)), rf_g0);
                let (mut l2, mut h2) = init_rf(load(cp.add(j + 2)), rf_g0);
                let (mut l3, mut h3) = init_rf(load(cp.add(j + 3)), rf_g0);

                for (f, (outer, powers)) in factors.iter().enumerate() {
                    let rf_o = if f < 16 {
                        row_rf[f]
                    } else {
                        precompute_rf(load(outer.as_ptr().add(i)), poly, zero)
                    };
                    let pp = powers.as_ptr().add(j);
                    acc_rf(&mut l0, &mut h0, load(pp), rf_o);
                    acc_rf(&mut l1, &mut h1, load(pp.add(1)), rf_o);
                    acc_rf(&mut l2, &mut h2, load(pp.add(2)), rf_o);
                    acc_rf(&mut l3, &mut h3, load(pp.add(3)), rf_o);
                }
                store(cp.add(j), reduce_rf(l0, h0, poly, zero));
                store(cp.add(j + 1), reduce_rf(l1, h1, poly, zero));
                store(cp.add(j + 2), reduce_rf(l2, h2, poly, zero));
                store(cp.add(j + 3), reduce_rf(l3, h3, poly, zero));
                j += 4;
            }
            while j < lanes {
                let (mut l, mut h) = init_rf(load(cp.add(j)), rf_g0);
                for (f, (outer, powers)) in factors.iter().enumerate() {
                    let rf_o = if f < 16 {
                        row_rf[f]
                    } else {
                        precompute_rf(load(outer.as_ptr().add(i)), poly, zero)
                    };
                    acc_rf(&mut l, &mut h, load(powers.as_ptr().add(j)), rf_o);
                }
                store(cp.add(j), reduce_rf(l, h, poly, zero));
                j += 1;
            }
        }
    }
}

// ---------------------------------------------------------------------------
// GKR block kernels
// ---------------------------------------------------------------------------

/// # Safety
/// The slices `a0`, `a1`, `b0`, and `b1` must be at least as long as `low`.
pub(crate) unsafe fn gkr_eval_block(
    low: &[F128],
    a0: &[F128],
    a1: &[F128],
    b0: &[F128],
    b1: &[F128],
    send_one: bool,
) -> [F128; 2] {
    debug_assert!(a0.len() >= low.len());
    debug_assert!(a1.len() >= low.len());
    debug_assert!(b0.len() >= low.len());
    debug_assert!(b1.len() >= low.len());
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let len = low.len();
        let pl = low.as_ptr();
        let pa0 = a0.as_ptr();
        let pa1 = a1.as_ptr();
        let pb0 = b0.as_ptr();
        let pb1 = b1.as_ptr();
        let mut e_lo = zero;
        let mut e_c = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_c = zero;
        let mut q_hi = zero;

        let mut i = 0;
        while i + 2 <= len {
            let w0 = load(pl.add(i));
            let w1 = load(pl.add(i + 1));
            let va00 = load(pa0.add(i));
            let va10 = load(pa1.add(i));
            let vb00 = load(pb0.add(i));
            let vb10 = load(pb1.add(i));
            let va01 = load(pa0.add(i + 1));
            let va11 = load(pa1.add(i + 1));
            let vb01 = load(pb0.add(i + 1));
            let vb11 = load(pb1.add(i + 1));
            let (ea0, eb0, ea1, eb1) = if send_one {
                (va10, vb10, va11, vb11)
            } else {
                (va00, vb00, va01, vb01)
            };
            let ep0 = mul_vec(ea0, eb0, poly, zero);
            let qp0 = mul_vec(veorq_u64(va00, va10), veorq_u64(vb00, vb10), poly, zero);
            let ep1 = mul_vec(ea1, eb1, poly, zero);
            let qp1 = mul_vec(veorq_u64(va01, va11), veorq_u64(vb01, vb11), poly, zero);
            let w0s = swap64(w0);
            let w1s = swap64(w1);
            acc_mul2(&mut e_lo, &mut e_c, &mut e_hi, ep0, w0, w0s, ep1, w1, w1s);
            acc_mul2(&mut q_lo, &mut q_c, &mut q_hi, qp0, w0, w0s, qp1, w1, w1s);
            i += 2;
        }
        while i < len {
            let w = load(pl.add(i));
            let ws = swap64(w);
            let va0 = load(pa0.add(i));
            let va1 = load(pa1.add(i));
            let vb0 = load(pb0.add(i));
            let vb1 = load(pb1.add(i));
            let (va, vb) = if send_one { (va1, vb1) } else { (va0, vb0) };
            let ep = mul_vec(va, vb, poly, zero);
            let qp = mul_vec(veorq_u64(va0, va1), veorq_u64(vb0, vb1), poly, zero);
            acc_mul_sw(&mut e_lo, &mut e_c, &mut e_hi, ep, w, ws);
            acc_mul_sw(&mut q_lo, &mut q_c, &mut q_hi, qp, w, ws);
            i += 1;
        }

        [
            F128::from_bits(to_u128(reduce_cross(e_lo, e_c, e_hi, poly, zero))),
            F128::from_bits(to_u128(reduce_cross(q_lo, q_c, q_hi, poly, zero))),
        ]
    }
}

/// # Safety
/// Each input and output slice must be at least as long as `low`. The kernel
/// reads and updates only that prefix.
#[allow(clippy::too_many_arguments)]
pub(crate) unsafe fn gkr_fold_round_block(
    low: &[F128],
    a0: &mut [F128],
    a1: &mut [F128],
    b0: &mut [F128],
    b1: &mut [F128],
    a2: &[F128],
    a3: &[F128],
    b2: &[F128],
    b3: &[F128],
    challenge: F128,
    send_one: bool,
) -> [F128; 2] {
    debug_assert!(a0.len() >= low.len());
    debug_assert!(a1.len() >= low.len());
    debug_assert!(b0.len() >= low.len());
    debug_assert!(b1.len() >= low.len());
    debug_assert!(a2.len() >= low.len());
    debug_assert!(a3.len() >= low.len());
    debug_assert!(b2.len() >= low.len());
    debug_assert!(b3.len() >= low.len());
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let rf_x = precompute_rf(from_u128(challenge.bits()), poly, zero);
        let len = low.len();
        let pl = low.as_ptr();
        let pa0 = a0.as_mut_ptr();
        let pa1 = a1.as_mut_ptr();
        let pb0 = b0.as_mut_ptr();
        let pb1 = b1.as_mut_ptr();
        let pa2 = a2.as_ptr();
        let pa3 = a3.as_ptr();
        let pb2 = b2.as_ptr();
        let pb3 = b3.as_ptr();
        let mut e_lo = zero;
        let mut e_c = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_c = zero;
        let mut q_hi = zero;

        let interp = |lo: uint64x2_t, hi: uint64x2_t| -> uint64x2_t {
            mul_rf_add(lo, veorq_u64(lo, hi), rf_x, poly, zero)
        };

        let mut i = 0;
        while i + 2 <= len {
            let va00 = interp(load(pa0.add(i)), load(pa2.add(i)));
            let va10 = interp(load(pa1.add(i)), load(pa3.add(i)));
            let vb00 = interp(load(pb0.add(i)), load(pb2.add(i)));
            let vb10 = interp(load(pb1.add(i)), load(pb3.add(i)));
            let va01 = interp(load(pa0.add(i + 1)), load(pa2.add(i + 1)));
            let va11 = interp(load(pa1.add(i + 1)), load(pa3.add(i + 1)));
            let vb01 = interp(load(pb0.add(i + 1)), load(pb2.add(i + 1)));
            let vb11 = interp(load(pb1.add(i + 1)), load(pb3.add(i + 1)));
            store(pa0.add(i), va00);
            store(pa1.add(i), va10);
            store(pb0.add(i), vb00);
            store(pb1.add(i), vb10);
            store(pa0.add(i + 1), va01);
            store(pa1.add(i + 1), va11);
            store(pb0.add(i + 1), vb01);
            store(pb1.add(i + 1), vb11);

            let w0 = load(pl.add(i));
            let w1 = load(pl.add(i + 1));
            let (ea0, eb0, ea1, eb1) = if send_one {
                (va10, vb10, va11, vb11)
            } else {
                (va00, vb00, va01, vb01)
            };
            let ep0 = mul_vec(ea0, eb0, poly, zero);
            let qp0 = mul_vec(veorq_u64(va00, va10), veorq_u64(vb00, vb10), poly, zero);
            let ep1 = mul_vec(ea1, eb1, poly, zero);
            let qp1 = mul_vec(veorq_u64(va01, va11), veorq_u64(vb01, vb11), poly, zero);
            let w0s = swap64(w0);
            let w1s = swap64(w1);
            acc_mul2(&mut e_lo, &mut e_c, &mut e_hi, ep0, w0, w0s, ep1, w1, w1s);
            acc_mul2(&mut q_lo, &mut q_c, &mut q_hi, qp0, w0, w0s, qp1, w1, w1s);
            i += 2;
        }
        while i < len {
            let va0 = interp(load(pa0.add(i)), load(pa2.add(i)));
            let va1 = interp(load(pa1.add(i)), load(pa3.add(i)));
            let vb0 = interp(load(pb0.add(i)), load(pb2.add(i)));
            let vb1 = interp(load(pb1.add(i)), load(pb3.add(i)));
            store(pa0.add(i), va0);
            store(pa1.add(i), va1);
            store(pb0.add(i), vb0);
            store(pb1.add(i), vb1);

            let w = load(pl.add(i));
            let ws = swap64(w);
            let (va, vb) = if send_one { (va1, vb1) } else { (va0, vb0) };
            let ep = mul_vec(va, vb, poly, zero);
            let qp = mul_vec(veorq_u64(va0, va1), veorq_u64(vb0, vb1), poly, zero);
            acc_mul_sw(&mut e_lo, &mut e_c, &mut e_hi, ep, w, ws);
            acc_mul_sw(&mut q_lo, &mut q_c, &mut q_hi, qp, w, ws);
            i += 1;
        }

        [
            F128::from_bits(to_u128(reduce_cross(e_lo, e_c, e_hi, poly, zero))),
            F128::from_bits(to_u128(reduce_cross(q_lo, q_c, q_hi, poly, zero))),
        ]
    }
}

// ---------------------------------------------------------------------------
// Additive FFT coset evaluation kernel (L1-blocked, fused 3-/2-stage, R/F + short-twiddle)
// ---------------------------------------------------------------------------

#[inline(always)]
unsafe fn coset_twiddle_mul_add<const SHORT: bool>(
    acc: uint64x2_t,
    value: uint64x2_t,
    rf: RfScalar,
    poly: uint64x2_t,
    zero: uint64x2_t,
) -> uint64x2_t {
    unsafe {
        if SHORT {
            mul_short_add(acc, value, rf.bc0, poly, zero)
        } else {
            mul_rf_add(acc, value, rf, poly, zero)
        }
    }
}

#[inline(always)]
unsafe fn prep_coset_twiddle<const SHORT: bool>(
    twiddle: F128,
    poly: uint64x2_t,
    zero: uint64x2_t,
) -> RfScalar {
    unsafe {
        if SHORT {
            let vlow = vdupq_n_u64(twiddle.bits() as u64);
            RfScalar {
                bc0: vlow,
                bc1: zero,
            }
        } else {
            precompute_rf(from_u128(twiddle.bits()), poly, zero)
        }
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
unsafe fn coset_three_stage_inner<const SHORT_BOT: bool>(
    block: &mut [F128],
    t0: F128,
    t10: F128,
    t11: F128,
    t20: F128,
    t21: F128,
    t22: F128,
    t23: F128,
    poly: uint64x2_t,
    zero: uint64x2_t,
) {
    unsafe {
        let e = block.len() / 8;
        let r0 = precompute_rf(from_u128(t0.bits()), poly, zero);
        let r10 = precompute_rf(from_u128(t10.bits()), poly, zero);
        let r11 = precompute_rf(from_u128(t11.bits()), poly, zero);
        let r20 = prep_coset_twiddle::<SHORT_BOT>(t20, poly, zero);
        let r21 = prep_coset_twiddle::<SHORT_BOT>(t21, poly, zero);
        let r22 = prep_coset_twiddle::<SHORT_BOT>(t22, poly, zero);
        let r23 = prep_coset_twiddle::<SHORT_BOT>(t23, poly, zero);
        let ptr = block.as_mut_ptr();
        let mut k = 0;
        while k < e {
            let x0 = load(ptr.add(k));
            let x1 = load(ptr.add(e + k));
            let x2 = load(ptr.add(2 * e + k));
            let x3 = load(ptr.add(3 * e + k));
            let x4 = load(ptr.add(4 * e + k));
            let x5 = load(ptr.add(5 * e + k));
            let x6 = load(ptr.add(6 * e + k));
            let x7 = load(ptr.add(7 * e + k));

            // Top stage
            let y0 = mul_rf_add(x0, x4, r0, poly, zero);
            let y4 = veorq_u64(y0, x4);
            let y1 = mul_rf_add(x1, x5, r0, poly, zero);
            let y5 = veorq_u64(y1, x5);
            let y2 = mul_rf_add(x2, x6, r0, poly, zero);
            let y6 = veorq_u64(y2, x6);
            let y3 = mul_rf_add(x3, x7, r0, poly, zero);
            let y7 = veorq_u64(y3, x7);

            // Middle stage
            let z0 = mul_rf_add(y0, y2, r10, poly, zero);
            let z2 = veorq_u64(z0, y2);
            let z1 = mul_rf_add(y1, y3, r10, poly, zero);
            let z3 = veorq_u64(z1, y3);
            let z4 = mul_rf_add(y4, y6, r11, poly, zero);
            let z6 = veorq_u64(z4, y6);
            let z5 = mul_rf_add(y5, y7, r11, poly, zero);
            let z7 = veorq_u64(z5, y7);

            // Bottom stage
            let w0 = coset_twiddle_mul_add::<SHORT_BOT>(z0, z1, r20, poly, zero);
            let w2 = coset_twiddle_mul_add::<SHORT_BOT>(z2, z3, r21, poly, zero);
            let w4 = coset_twiddle_mul_add::<SHORT_BOT>(z4, z5, r22, poly, zero);
            let w6 = coset_twiddle_mul_add::<SHORT_BOT>(z6, z7, r23, poly, zero);

            store(ptr.add(k), w0);
            store(ptr.add(e + k), veorq_u64(w0, z1));
            store(ptr.add(2 * e + k), w2);
            store(ptr.add(3 * e + k), veorq_u64(w2, z3));
            store(ptr.add(4 * e + k), w4);
            store(ptr.add(5 * e + k), veorq_u64(w4, z5));
            store(ptr.add(6 * e + k), w6);
            store(ptr.add(7 * e + k), veorq_u64(w6, z7));
            k += 1;
        }
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
unsafe fn coset_three_stage(
    block: &mut [F128],
    t0: F128,
    t10: F128,
    t11: F128,
    t20: F128,
    t21: F128,
    t22: F128,
    t23: F128,
    poly: uint64x2_t,
    zero: uint64x2_t,
) {
    unsafe {
        if (t20.bits() | t21.bits() | t22.bits() | t23.bits()) >> 64 == 0 {
            coset_three_stage_inner::<true>(block, t0, t10, t11, t20, t21, t22, t23, poly, zero);
        } else {
            coset_three_stage_inner::<false>(block, t0, t10, t11, t20, t21, t22, t23, poly, zero);
        }
    }
}

#[inline(always)]
unsafe fn coset_two_stage_inner<const SHORT_HIGH: bool, const SHORT_LOW: bool>(
    block: &mut [F128],
    high: F128,
    low_left: F128,
    low_right: F128,
    poly: uint64x2_t,
    zero: uint64x2_t,
) {
    unsafe {
        let n = block.len() / 4;
        let rfh = prep_coset_twiddle::<SHORT_HIGH>(high, poly, zero);
        let rfll = prep_coset_twiddle::<SHORT_LOW>(low_left, poly, zero);
        let rflr = prep_coset_twiddle::<SHORT_LOW>(low_right, poly, zero);
        let ptr = block.as_mut_ptr();
        let mut k = 0;
        while k + 4 <= n {
            for j in 0..4 {
                let a = load(ptr.add(k + j));
                let b = load(ptr.add(n + k + j));
                let c = load(ptr.add(2 * n + k + j));
                let d = load(ptr.add(3 * n + k + j));
                let ua = coset_twiddle_mul_add::<SHORT_HIGH>(a, c, rfh, poly, zero);
                let ub = coset_twiddle_mul_add::<SHORT_HIGH>(b, d, rfh, poly, zero);
                let uc = veorq_u64(ua, c);
                let ud = veorq_u64(ub, d);
                let oa = coset_twiddle_mul_add::<SHORT_LOW>(ua, ub, rfll, poly, zero);
                let oc = coset_twiddle_mul_add::<SHORT_LOW>(uc, ud, rflr, poly, zero);
                store(ptr.add(k + j), oa);
                store(ptr.add(n + k + j), veorq_u64(oa, ub));
                store(ptr.add(2 * n + k + j), oc);
                store(ptr.add(3 * n + k + j), veorq_u64(oc, ud));
            }
            k += 4;
        }
        while k < n {
            let a = load(ptr.add(k));
            let b = load(ptr.add(n + k));
            let c = load(ptr.add(2 * n + k));
            let d = load(ptr.add(3 * n + k));
            let ua = coset_twiddle_mul_add::<SHORT_HIGH>(a, c, rfh, poly, zero);
            let ub = coset_twiddle_mul_add::<SHORT_HIGH>(b, d, rfh, poly, zero);
            let uc = veorq_u64(ua, c);
            let ud = veorq_u64(ub, d);
            let oa = coset_twiddle_mul_add::<SHORT_LOW>(ua, ub, rfll, poly, zero);
            let oc = coset_twiddle_mul_add::<SHORT_LOW>(uc, ud, rflr, poly, zero);
            store(ptr.add(k), oa);
            store(ptr.add(n + k), veorq_u64(oa, ub));
            store(ptr.add(2 * n + k), oc);
            store(ptr.add(3 * n + k), veorq_u64(oc, ud));
            k += 1;
        }
    }
}

#[inline(always)]
unsafe fn coset_two_stage(
    block: &mut [F128],
    high: F128,
    low_left: F128,
    low_right: F128,
    poly: uint64x2_t,
    zero: uint64x2_t,
) {
    unsafe {
        if (low_left.bits() | low_right.bits()) >> 64 != 0 {
            if high.low_limb().is_some() {
                coset_two_stage_inner::<true, false>(block, high, low_left, low_right, poly, zero);
            } else {
                coset_two_stage_inner::<false, false>(block, high, low_left, low_right, poly, zero);
            }
        } else if high.low_limb().is_some() {
            coset_two_stage_inner::<true, true>(block, high, low_left, low_right, poly, zero);
        } else {
            coset_two_stage_inner::<false, true>(block, high, low_left, low_right, poly, zero);
        }
    }
}

#[inline(always)]
unsafe fn coset_one_stage_inner<const SHORT: bool>(
    block: &mut [F128],
    twiddle: F128,
    poly: uint64x2_t,
    zero: uint64x2_t,
) {
    unsafe {
        let half = block.len() / 2;
        let rft = prep_coset_twiddle::<SHORT>(twiddle, poly, zero);
        let ptr = block.as_mut_ptr();
        let mut k = 0;
        while k + 4 <= half {
            let a0 = load(ptr.add(k));
            let a1 = load(ptr.add(k + 1));
            let a2 = load(ptr.add(k + 2));
            let a3 = load(ptr.add(k + 3));
            let b0 = load(ptr.add(half + k));
            let b1 = load(ptr.add(half + k + 1));
            let b2 = load(ptr.add(half + k + 2));
            let b3 = load(ptr.add(half + k + 3));
            let oa0 = coset_twiddle_mul_add::<SHORT>(a0, b0, rft, poly, zero);
            let oa1 = coset_twiddle_mul_add::<SHORT>(a1, b1, rft, poly, zero);
            let oa2 = coset_twiddle_mul_add::<SHORT>(a2, b2, rft, poly, zero);
            let oa3 = coset_twiddle_mul_add::<SHORT>(a3, b3, rft, poly, zero);
            store(ptr.add(k), oa0);
            store(ptr.add(k + 1), oa1);
            store(ptr.add(k + 2), oa2);
            store(ptr.add(k + 3), oa3);
            store(ptr.add(half + k), veorq_u64(b0, oa0));
            store(ptr.add(half + k + 1), veorq_u64(b1, oa1));
            store(ptr.add(half + k + 2), veorq_u64(b2, oa2));
            store(ptr.add(half + k + 3), veorq_u64(b3, oa3));
            k += 4;
        }
        while k < half {
            let a = load(ptr.add(k));
            let b = load(ptr.add(half + k));
            let oa = coset_twiddle_mul_add::<SHORT>(a, b, rft, poly, zero);
            store(ptr.add(k), oa);
            store(ptr.add(half + k), veorq_u64(b, oa));
            k += 1;
        }
    }
}

#[inline(always)]
unsafe fn coset_one_stage(block: &mut [F128], twiddle: F128, poly: uint64x2_t, zero: uint64x2_t) {
    unsafe {
        if twiddle.low_limb().is_some() {
            coset_one_stage_inner::<true>(block, twiddle, poly, zero);
        } else {
            coset_one_stage_inner::<false>(block, twiddle, poly, zero);
        }
    }
}

/// # Safety
/// `lanes` must be a power of two and `shifts` must cover every stage. For
/// each stage `i`, the block width `lanes * 2^(i + 1)` must fit in `usize`
/// and divide `values.len()`. Each table in `twiddles` must contain at least
/// one entry per block at its stage.
pub(crate) unsafe fn evaluate_coset(
    values: &mut [F128],
    lanes: usize,
    shifts: &[F128],
    twiddles: &[Vec<F128>],
) {
    debug_assert!(lanes.is_power_of_two());
    debug_assert!(shifts.len() >= twiddles.len());
    unsafe {
        // 4096 * 16 B = 64 KiB fits comfortably inside Apple Silicon L1D (128 KiB P-core / 64 KiB E-core).
        const L1_BLOCK_ELEMS: usize = 4096;
        let poly = poly_vec();
        let zero = zero_vec();
        let mut stage = twiddles.len();
        while stage > 0 {
            let i = stage - 1;
            let block_width = lanes << (i + 1);
            if block_width <= L1_BLOCK_ELEMS && stage >= 2 {
                // Depth-first within each L1-resident chunk, fusing 3 stages
                // (or 2+2 when 4 remain) to minimize passes and avoid lone 1-stage tails.
                for (chunk_k, chunk) in values.chunks_exact_mut(block_width).enumerate() {
                    let s0 = i;
                    let mut st = stage;
                    while st > 0 {
                        let si = st - 1;
                        let sw = lanes << (si + 1);
                        let shift_bits = s0 - si;
                        if st >= 3 && st != 4 {
                            let sj = si - 1;
                            let sm = si - 2;
                            for (lk, sub) in chunk.chunks_exact_mut(sw).enumerate() {
                                let gk = (chunk_k << shift_bits) + lk;
                                coset_three_stage(
                                    sub,
                                    twiddles[si][gk] + shifts[si],
                                    twiddles[sj][2 * gk] + shifts[sj],
                                    twiddles[sj][2 * gk + 1] + shifts[sj],
                                    twiddles[sm][4 * gk] + shifts[sm],
                                    twiddles[sm][4 * gk + 1] + shifts[sm],
                                    twiddles[sm][4 * gk + 2] + shifts[sm],
                                    twiddles[sm][4 * gk + 3] + shifts[sm],
                                    poly,
                                    zero,
                                );
                            }
                            st -= 3;
                        } else if st >= 2 {
                            let sj = si - 1;
                            for (lk, sub) in chunk.chunks_exact_mut(sw).enumerate() {
                                let gk = (chunk_k << shift_bits) + lk;
                                coset_two_stage(
                                    sub,
                                    twiddles[si][gk] + shifts[si],
                                    twiddles[sj][2 * gk] + shifts[sj],
                                    twiddles[sj][2 * gk + 1] + shifts[sj],
                                    poly,
                                    zero,
                                );
                            }
                            st -= 2;
                        } else {
                            for (lk, sub) in chunk.chunks_exact_mut(sw).enumerate() {
                                let gk = (chunk_k << shift_bits) + lk;
                                coset_one_stage(sub, twiddles[si][gk] + shifts[si], poly, zero);
                            }
                            st -= 1;
                        }
                    }
                }
                return;
            }
            if stage >= 3 && stage != 4 {
                let j = i - 1;
                let m = i - 2;
                for (k, block) in values.chunks_exact_mut(block_width).enumerate() {
                    coset_three_stage(
                        block,
                        twiddles[i][k] + shifts[i],
                        twiddles[j][2 * k] + shifts[j],
                        twiddles[j][2 * k + 1] + shifts[j],
                        twiddles[m][4 * k] + shifts[m],
                        twiddles[m][4 * k + 1] + shifts[m],
                        twiddles[m][4 * k + 2] + shifts[m],
                        twiddles[m][4 * k + 3] + shifts[m],
                        poly,
                        zero,
                    );
                }
                stage -= 3;
            } else if stage >= 2 {
                let j = i - 1;
                for (k, block) in values.chunks_exact_mut(block_width).enumerate() {
                    coset_two_stage(
                        block,
                        twiddles[i][k] + shifts[i],
                        twiddles[j][2 * k] + shifts[j],
                        twiddles[j][2 * k + 1] + shifts[j],
                        poly,
                        zero,
                    );
                }
                stage -= 2;
            } else {
                for (block, &twiddle) in values.chunks_exact_mut(block_width).zip(&twiddles[i]) {
                    coset_one_stage(block, twiddle + shifts[i], poly, zero);
                }
                stage -= 1;
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Fused copy + top butterfly stages for coset evaluation (no TopStage needed)
// ---------------------------------------------------------------------------

#[inline(always)]
unsafe fn coset_two_stage_from_inner<const SHORT_HIGH: bool, const SHORT_LOW: bool>(
    src: &[F128],
    dst: &mut [F128],
    high: F128,
    low_left: F128,
    low_right: F128,
    poly: uint64x2_t,
    zero: uint64x2_t,
) {
    unsafe {
        let n = src.len() / 4;
        let rfh = prep_coset_twiddle::<SHORT_HIGH>(high, poly, zero);
        let rfll = prep_coset_twiddle::<SHORT_LOW>(low_left, poly, zero);
        let rflr = prep_coset_twiddle::<SHORT_LOW>(low_right, poly, zero);
        let sp = src.as_ptr();
        let dp = dst.as_mut_ptr();
        let mut k = 0;
        while k + 2 <= n {
            let a0 = load(sp.add(k));
            let a1 = load(sp.add(k + 1));
            let b0 = load(sp.add(n + k));
            let b1 = load(sp.add(n + k + 1));
            let c0 = load(sp.add(2 * n + k));
            let c1 = load(sp.add(2 * n + k + 1));
            let d0 = load(sp.add(3 * n + k));
            let d1 = load(sp.add(3 * n + k + 1));

            let ua0 = coset_twiddle_mul_add::<SHORT_HIGH>(a0, c0, rfh, poly, zero);
            let ub0 = coset_twiddle_mul_add::<SHORT_HIGH>(b0, d0, rfh, poly, zero);
            let ua1 = coset_twiddle_mul_add::<SHORT_HIGH>(a1, c1, rfh, poly, zero);
            let ub1 = coset_twiddle_mul_add::<SHORT_HIGH>(b1, d1, rfh, poly, zero);

            let uc0 = veorq_u64(ua0, c0);
            let ud0 = veorq_u64(ub0, d0);
            let uc1 = veorq_u64(ua1, c1);
            let ud1 = veorq_u64(ub1, d1);

            let oa0 = coset_twiddle_mul_add::<SHORT_LOW>(ua0, ub0, rfll, poly, zero);
            let oc0 = coset_twiddle_mul_add::<SHORT_LOW>(uc0, ud0, rflr, poly, zero);
            let oa1 = coset_twiddle_mul_add::<SHORT_LOW>(ua1, ub1, rfll, poly, zero);
            let oc1 = coset_twiddle_mul_add::<SHORT_LOW>(uc1, ud1, rflr, poly, zero);

            store(dp.add(k), oa0);
            store(dp.add(k + 1), oa1);
            store(dp.add(n + k), veorq_u64(oa0, ub0));
            store(dp.add(n + k + 1), veorq_u64(oa1, ub1));
            store(dp.add(2 * n + k), oc0);
            store(dp.add(2 * n + k + 1), oc1);
            store(dp.add(3 * n + k), veorq_u64(oc0, ud0));
            store(dp.add(3 * n + k + 1), veorq_u64(oc1, ud1));
            k += 2;
        }
        while k < n {
            let a = load(sp.add(k));
            let b = load(sp.add(n + k));
            let c = load(sp.add(2 * n + k));
            let d = load(sp.add(3 * n + k));
            let ua = coset_twiddle_mul_add::<SHORT_HIGH>(a, c, rfh, poly, zero);
            let ub = coset_twiddle_mul_add::<SHORT_HIGH>(b, d, rfh, poly, zero);
            let uc = veorq_u64(ua, c);
            let ud = veorq_u64(ub, d);
            let oa = coset_twiddle_mul_add::<SHORT_LOW>(ua, ub, rfll, poly, zero);
            let oc = coset_twiddle_mul_add::<SHORT_LOW>(uc, ud, rflr, poly, zero);
            store(dp.add(k), oa);
            store(dp.add(n + k), veorq_u64(oa, ub));
            store(dp.add(2 * n + k), oc);
            store(dp.add(3 * n + k), veorq_u64(oc, ud));
            k += 1;
        }
    }
}

#[inline(always)]
unsafe fn coset_one_stage_from_inner<const SHORT: bool>(
    src: &[F128],
    dst: &mut [F128],
    twiddle: F128,
    poly: uint64x2_t,
    zero: uint64x2_t,
) {
    unsafe {
        let half = src.len() / 2;
        let rft = prep_coset_twiddle::<SHORT>(twiddle, poly, zero);
        let sp = src.as_ptr();
        let dp = dst.as_mut_ptr();
        let mut k = 0;
        while k + 4 <= half {
            let a0 = load(sp.add(k));
            let a1 = load(sp.add(k + 1));
            let a2 = load(sp.add(k + 2));
            let a3 = load(sp.add(k + 3));
            let b0 = load(sp.add(half + k));
            let b1 = load(sp.add(half + k + 1));
            let b2 = load(sp.add(half + k + 2));
            let b3 = load(sp.add(half + k + 3));
            let oa0 = coset_twiddle_mul_add::<SHORT>(a0, b0, rft, poly, zero);
            let oa1 = coset_twiddle_mul_add::<SHORT>(a1, b1, rft, poly, zero);
            let oa2 = coset_twiddle_mul_add::<SHORT>(a2, b2, rft, poly, zero);
            let oa3 = coset_twiddle_mul_add::<SHORT>(a3, b3, rft, poly, zero);
            store(dp.add(k), oa0);
            store(dp.add(k + 1), oa1);
            store(dp.add(k + 2), oa2);
            store(dp.add(k + 3), oa3);
            store(dp.add(half + k), veorq_u64(b0, oa0));
            store(dp.add(half + k + 1), veorq_u64(b1, oa1));
            store(dp.add(half + k + 2), veorq_u64(b2, oa2));
            store(dp.add(half + k + 3), veorq_u64(b3, oa3));
            k += 4;
        }
        while k < half {
            let a = load(sp.add(k));
            let b = load(sp.add(half + k));
            let oa = coset_twiddle_mul_add::<SHORT>(a, b, rft, poly, zero);
            store(dp.add(k), oa);
            store(dp.add(half + k), veorq_u64(b, oa));
            k += 1;
        }
    }
}

/// Evaluate all stages of a coset reading from `src` and writing to `dst`,
/// fusing the initial copy into the top stage(s) so `src` is read once.
pub(crate) unsafe fn evaluate_coset_from(
    src: &[F128],
    dst: &mut [F128],
    lanes: usize,
    shifts: &[F128],
    twiddles: &[Vec<F128>],
) {
    assert_eq!(src.len(), dst.len());
    let stages = twiddles.len();
    assert!(shifts.len() >= stages);
    if stages == 0 {
        dst.copy_from_slice(src);
        return;
    }
    assert!(
        lanes.is_power_of_two()
            && stages < usize::BITS as usize
            && lanes.checked_mul(1usize << stages) == Some(src.len())
    );
    for (s, table) in twiddles.iter().enumerate() {
        assert!(table.len() >= (1usize << (stages - 1 - s)));
    }
    let poly = unsafe { poly_vec() };
    let zero = unsafe { zero_vec() };
    let below = if stages >= 2 && stages.is_multiple_of(2) {
        let i = stages - 1;
        let j = stages - 2;
        assert!(!twiddles[i].is_empty() && twiddles[j].len() >= 2);
        let high = twiddles[i][0] + shifts[i];
        let ll = twiddles[j][0] + shifts[j];
        let lr = twiddles[j][1] + shifts[j];
        unsafe {
            if (ll.bits() | lr.bits()) >> 64 != 0 {
                if high.low_limb().is_some() {
                    coset_two_stage_from_inner::<true, false>(src, dst, high, ll, lr, poly, zero);
                } else {
                    coset_two_stage_from_inner::<false, false>(src, dst, high, ll, lr, poly, zero);
                }
            } else if high.low_limb().is_some() {
                coset_two_stage_from_inner::<true, true>(src, dst, high, ll, lr, poly, zero);
            } else {
                coset_two_stage_from_inner::<false, true>(src, dst, high, ll, lr, poly, zero);
            }
        }
        stages - 2
    } else {
        let i = stages - 1;
        assert!(!twiddles[i].is_empty());
        let twiddle = twiddles[i][0] + shifts[i];
        unsafe {
            if twiddle.low_limb().is_some() {
                coset_one_stage_from_inner::<true>(src, dst, twiddle, poly, zero);
            } else {
                coset_one_stage_from_inner::<false>(src, dst, twiddle, poly, zero);
            }
        }
        stages - 1
    };
    if below > 0 {
        unsafe {
            evaluate_coset(dst, lanes, shifts, &twiddles[..below]);
        }
    }
}

// ---------------------------------------------------------------------------
// Row evaluation & word-image kernels
// ---------------------------------------------------------------------------

#[inline(always)]
unsafe fn evaluate_rows_core<const XOR_OUT: bool>(
    coefficients: &[F128],
    weights: &[F128],
    lanes: usize,
    output: &mut [F128],
) {
    assert!(output.len() >= lanes);
    let needed = weights
        .len()
        .checked_mul(lanes)
        .expect("evaluate_rows length overflow");
    assert!(coefficients.len() >= needed);
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let rows = weights.len();
        let pw = weights.as_ptr();
        let pc = coefficients.as_ptr();
        let mut lane_base = 0;
        // 4 lanes x 2 rows with 3-PMULL Karatsuba accumulation: 12 accumulator
        // registers fit with zero spills and amortize `w ^ swap64(w)` across all 4 lanes.
        while lane_base + 4 <= lanes {
            let (mut lo0, mut m0, mut hi0) = (zero, zero, zero);
            let (mut lo1, mut m1, mut hi1) = (zero, zero, zero);
            let (mut lo2, mut m2, mut hi2) = (zero, zero, zero);
            let (mut lo3, mut m3, mut hi3) = (zero, zero, zero);
            let mut r = 0;
            while r + 2 <= rows {
                let w0 = load(pw.add(r));
                let w1 = load(pw.add(r + 1));
                let w0x = veorq_u64(w0, swap64(w0));
                let w1x = veorq_u64(w1, swap64(w1));
                let p0 = pc.add(r * lanes + lane_base);
                let p1 = p0.add(lanes);
                let a0 = load(p0);
                let b0 = load(p1);
                acc_kara2(
                    &mut lo0,
                    &mut m0,
                    &mut hi0,
                    a0,
                    veorq_u64(a0, swap64(a0)),
                    w0,
                    w0x,
                    b0,
                    veorq_u64(b0, swap64(b0)),
                    w1,
                    w1x,
                );
                let a1 = load(p0.add(1));
                let b1 = load(p1.add(1));
                acc_kara2(
                    &mut lo1,
                    &mut m1,
                    &mut hi1,
                    a1,
                    veorq_u64(a1, swap64(a1)),
                    w0,
                    w0x,
                    b1,
                    veorq_u64(b1, swap64(b1)),
                    w1,
                    w1x,
                );
                let a2 = load(p0.add(2));
                let b2 = load(p1.add(2));
                acc_kara2(
                    &mut lo2,
                    &mut m2,
                    &mut hi2,
                    a2,
                    veorq_u64(a2, swap64(a2)),
                    w0,
                    w0x,
                    b2,
                    veorq_u64(b2, swap64(b2)),
                    w1,
                    w1x,
                );
                let a3 = load(p0.add(3));
                let b3 = load(p1.add(3));
                acc_kara2(
                    &mut lo3,
                    &mut m3,
                    &mut hi3,
                    a3,
                    veorq_u64(a3, swap64(a3)),
                    w0,
                    w0x,
                    b3,
                    veorq_u64(b3, swap64(b3)),
                    w1,
                    w1x,
                );
                r += 2;
            }
            if r < rows {
                let w0 = load(pw.add(r));
                let w0x = veorq_u64(w0, swap64(w0));
                let p0 = pc.add(r * lanes + lane_base);
                let a0 = load(p0);
                let a1 = load(p0.add(1));
                let a2 = load(p0.add(2));
                let a3 = load(p0.add(3));
                acc_kara1(
                    &mut lo0,
                    &mut m0,
                    &mut hi0,
                    a0,
                    veorq_u64(a0, swap64(a0)),
                    w0,
                    w0x,
                );
                acc_kara1(
                    &mut lo1,
                    &mut m1,
                    &mut hi1,
                    a1,
                    veorq_u64(a1, swap64(a1)),
                    w0,
                    w0x,
                );
                acc_kara1(
                    &mut lo2,
                    &mut m2,
                    &mut hi2,
                    a2,
                    veorq_u64(a2, swap64(a2)),
                    w0,
                    w0x,
                );
                acc_kara1(
                    &mut lo3,
                    &mut m3,
                    &mut hi3,
                    a3,
                    veorq_u64(a3, swap64(a3)),
                    w0,
                    w0x,
                );
            }
            let po = output.as_mut_ptr().add(lane_base);
            let r0 = reduce_cross(lo0, eor3(m0, lo0, hi0), hi0, poly, zero);
            let r1 = reduce_cross(lo1, eor3(m1, lo1, hi1), hi1, poly, zero);
            let r2 = reduce_cross(lo2, eor3(m2, lo2, hi2), hi2, poly, zero);
            let r3 = reduce_cross(lo3, eor3(m3, lo3, hi3), hi3, poly, zero);
            if XOR_OUT {
                store(po, veorq_u64(load(po), r0));
                store(po.add(1), veorq_u64(load(po.add(1)), r1));
                store(po.add(2), veorq_u64(load(po.add(2)), r2));
                store(po.add(3), veorq_u64(load(po.add(3)), r3));
            } else {
                store(po, r0);
                store(po.add(1), r1);
                store(po.add(2), r2);
                store(po.add(3), r3);
            }
            lane_base += 4;
        }
        let rem = lanes - lane_base;
        if rem > 0 {
            let mut lo = [zero; 3];
            let mut c = [zero; 3];
            let mut hi = [zero; 3];
            for (row_idx, &weight) in weights.iter().enumerate() {
                let w = from_u128(weight.bits());
                let wsw = swap64(w);
                let rp = pc.add(row_idx * lanes + lane_base);
                for l in 0..rem {
                    acc_mul_sw(&mut lo[l], &mut c[l], &mut hi[l], load(rp.add(l)), w, wsw);
                }
            }
            let po = output.as_mut_ptr().add(lane_base);
            for l in 0..rem {
                let r = reduce_cross(lo[l], c[l], hi[l], poly, zero);
                if XOR_OUT {
                    store(po.add(l), veorq_u64(load(po.add(l)), r));
                } else {
                    store(po.add(l), r);
                }
            }
        }
    }
}

pub(crate) unsafe fn evaluate_rows(
    coefficients: &[F128],
    weights: &[F128],
    lanes: usize,
    output: &mut [F128],
) {
    unsafe {
        evaluate_rows_core::<false>(coefficients, weights, lanes, output);
    }
}

pub(crate) unsafe fn evaluate_rows_xor(
    coefficients: &[F128],
    weights: &[F128],
    lanes: usize,
    output: &mut [F128],
) {
    unsafe {
        evaluate_rows_core::<true>(coefficients, weights, lanes, output);
    }
}

/// 4-way interleaved word-image batch to hide multiplication latency and saturate PMULL pipes.
///
/// # Safety
/// Caller must ensure `rows[0..5]` each have length `>= 2048`, `rows[5].len() >= 512`, and `out.len() >= exponents.len()`.
pub(crate) unsafe fn word_images_batch(rows: &[Vec<F128>; 6], exponents: &[u64], out: &mut [F128]) {
    debug_assert!(rows[..5].iter().all(|r| r.len() >= (1 << 11)));
    debug_assert!(rows[5].len() >= (1 << 9));
    debug_assert!(out.len() >= exponents.len());
    unsafe {
        const WINDOW: usize = 11;
        const MASK: u64 = (1 << WINDOW) - 1;
        let poly = poly_vec();
        let zero = zero_vec();
        let r0 = rows[0].as_ptr();
        let r1 = rows[1].as_ptr();
        let r2 = rows[2].as_ptr();
        let r3 = rows[3].as_ptr();
        let r4 = rows[4].as_ptr();
        let r5 = rows[5].as_ptr();
        let po = out.as_mut_ptr();
        let len = exponents.len();
        let mut i = 0;

        while i + 4 <= len {
            let e0 = *exponents.get_unchecked(i);
            let e1 = *exponents.get_unchecked(i + 1);
            let e2 = *exponents.get_unchecked(i + 2);
            let e3 = *exponents.get_unchecked(i + 3);

            // Fold (a*b)*(c*d) immediately per lane so only 4 intermediates stay live across e*f loads.
            let ab0 = mul_vec(
                load(r0.add((e0 & MASK) as usize)),
                load(r1.add(((e0 >> WINDOW) & MASK) as usize)),
                poly,
                zero,
            );
            let cd0 = mul_vec(
                load(r2.add(((e0 >> (2 * WINDOW)) & MASK) as usize)),
                load(r3.add(((e0 >> (3 * WINDOW)) & MASK) as usize)),
                poly,
                zero,
            );
            let abcd0 = mul_vec(ab0, cd0, poly, zero);

            let ab1 = mul_vec(
                load(r0.add((e1 & MASK) as usize)),
                load(r1.add(((e1 >> WINDOW) & MASK) as usize)),
                poly,
                zero,
            );
            let cd1 = mul_vec(
                load(r2.add(((e1 >> (2 * WINDOW)) & MASK) as usize)),
                load(r3.add(((e1 >> (3 * WINDOW)) & MASK) as usize)),
                poly,
                zero,
            );
            let abcd1 = mul_vec(ab1, cd1, poly, zero);

            let ab2 = mul_vec(
                load(r0.add((e2 & MASK) as usize)),
                load(r1.add(((e2 >> WINDOW) & MASK) as usize)),
                poly,
                zero,
            );
            let cd2 = mul_vec(
                load(r2.add(((e2 >> (2 * WINDOW)) & MASK) as usize)),
                load(r3.add(((e2 >> (3 * WINDOW)) & MASK) as usize)),
                poly,
                zero,
            );
            let abcd2 = mul_vec(ab2, cd2, poly, zero);

            let ab3 = mul_vec(
                load(r0.add((e3 & MASK) as usize)),
                load(r1.add(((e3 >> WINDOW) & MASK) as usize)),
                poly,
                zero,
            );
            let cd3 = mul_vec(
                load(r2.add(((e3 >> (2 * WINDOW)) & MASK) as usize)),
                load(r3.add(((e3 >> (3 * WINDOW)) & MASK) as usize)),
                poly,
                zero,
            );
            let abcd3 = mul_vec(ab3, cd3, poly, zero);

            let ef0 = mul_vec(
                load(r4.add(((e0 >> (4 * WINDOW)) & MASK) as usize)),
                load(r5.add(((e0 >> (5 * WINDOW)) & MASK) as usize)),
                poly,
                zero,
            );
            let ef1 = mul_vec(
                load(r4.add(((e1 >> (4 * WINDOW)) & MASK) as usize)),
                load(r5.add(((e1 >> (5 * WINDOW)) & MASK) as usize)),
                poly,
                zero,
            );
            let ef2 = mul_vec(
                load(r4.add(((e2 >> (4 * WINDOW)) & MASK) as usize)),
                load(r5.add(((e2 >> (5 * WINDOW)) & MASK) as usize)),
                poly,
                zero,
            );
            let ef3 = mul_vec(
                load(r4.add(((e3 >> (4 * WINDOW)) & MASK) as usize)),
                load(r5.add(((e3 >> (5 * WINDOW)) & MASK) as usize)),
                poly,
                zero,
            );

            store(po.add(i), mul_vec(abcd0, ef0, poly, zero));
            store(po.add(i + 1), mul_vec(abcd1, ef1, poly, zero));
            store(po.add(i + 2), mul_vec(abcd2, ef2, poly, zero));
            store(po.add(i + 3), mul_vec(abcd3, ef3, poly, zero));
            i += 4;
        }
        while i < len {
            let exp = *exponents.get_unchecked(i);
            let ab = mul_vec(
                load(r0.add((exp & MASK) as usize)),
                load(r1.add(((exp >> WINDOW) & MASK) as usize)),
                poly,
                zero,
            );
            let cd = mul_vec(
                load(r2.add(((exp >> (2 * WINDOW)) & MASK) as usize)),
                load(r3.add(((exp >> (3 * WINDOW)) & MASK) as usize)),
                poly,
                zero,
            );
            let ef = mul_vec(
                load(r4.add(((exp >> (4 * WINDOW)) & MASK) as usize)),
                load(r5.add(((exp >> (5 * WINDOW)) & MASK) as usize)),
                poly,
                zero,
            );
            store(
                po.add(i),
                mul_vec(mul_vec(ab, cd, poly, zero), ef, poly, zero),
            );
            i += 1;
        }
    }
}

// ---------------------------------------------------------------------------
// Ring-switch packed round kernels
// ---------------------------------------------------------------------------

/// # Safety
/// Caller must ensure `matches!(width, 1 | 2 | 4 | 8)` and `weights.len() >= words.len() * (64 / width)`.
pub(crate) unsafe fn ring_switch_packed_round(
    words: &[u64],
    weights: &[F128],
    lookup: &[F128; 256],
    width: usize,
) -> [F128; 2] {
    debug_assert!(matches!(width, 1 | 2 | 4 | 8));
    debug_assert!(weights.len() >= words.len() * (64 / width));
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let mut e_lo = zero;
        let mut e_c = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_c = zero;
        let mut q_hi = zero;
        let per_word = 64 / width;
        let pairs_per_word = per_word / 2;
        let lptr = lookup.as_ptr();

        for (&word, wchunk) in words.iter().zip(weights.chunks_exact(per_word)) {
            let mut bits = word;
            let wptr = wchunk.as_ptr();
            let mut p = 0;
            // `pairs_per_word` is always 4, 8, 16, or 32 (always even).
            while p + 2 <= pairs_per_word {
                let a0 = load(lptr.add(usize::from(bits as u8)));
                let a1 = load(lptr.add(usize::from((bits >> width) as u8)));
                bits >>= 2 * width;
                let a2 = load(lptr.add(usize::from(bits as u8)));
                let a3 = load(lptr.add(usize::from((bits >> width) as u8)));
                bits >>= 2 * width;

                let w0 = load(wptr.add(2 * p));
                let w1 = load(wptr.add(2 * p + 1));
                let w2 = load(wptr.add(2 * p + 2));
                let w3 = load(wptr.add(2 * p + 3));

                let da0 = veorq_u64(a0, a1);
                let dw0 = veorq_u64(w0, w1);
                let da1 = veorq_u64(a2, a3);
                let dw1 = veorq_u64(w2, w3);

                acc_mul2(
                    &mut e_lo,
                    &mut e_c,
                    &mut e_hi,
                    a0,
                    w0,
                    swap64(w0),
                    a2,
                    w2,
                    swap64(w2),
                );
                acc_mul2(
                    &mut q_lo,
                    &mut q_c,
                    &mut q_hi,
                    da0,
                    dw0,
                    swap64(dw0),
                    da1,
                    dw1,
                    swap64(dw1),
                );
                p += 2;
            }
        }
        [
            F128::from_bits(to_u128(reduce_cross(e_lo, e_c, e_hi, poly, zero))),
            F128::from_bits(to_u128(reduce_cross(q_lo, q_c, q_hi, poly, zero))),
        ]
    }
}

/// # Safety
/// Caller must ensure `matches!(width, 1 | 2 | 4 | 8)` and `weights.len() / 2 >= words.len() * (64 / width)`.
pub(crate) unsafe fn ring_switch_bind_and_packed_round(
    words: &[u64],
    weights: &mut [F128],
    x: F128,
    lookup: &[F128; 256],
    width: usize,
) -> [F128; 2] {
    debug_assert!(matches!(width, 1 | 2 | 4 | 8));
    debug_assert!(weights.len() / 2 >= words.len() * (64 / width));
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let rf_x = precompute_rf(from_u128(x.bits()), poly, zero);
        let mut e_lo = zero;
        let mut e_c = zero;
        let mut e_hi = zero;
        let mut q_lo = zero;
        let mut q_c = zero;
        let mut q_hi = zero;
        let per_word = 64 / width;
        let pairs_per_word = per_word / 2;
        let lptr = lookup.as_ptr();
        let wptr = weights.as_mut_ptr();
        let half = weights.len() / 2;

        let interp = |lo: uint64x2_t, hi: uint64x2_t| -> uint64x2_t {
            mul_rf_add(lo, veorq_u64(lo, hi), rf_x, poly, zero)
        };

        let mut out_idx = 0usize;
        for &word in words {
            let mut bits = word;
            let mut p = 0;
            while p + 2 <= pairs_per_word {
                let in_idx = 2 * out_idx;
                // Load all 8 inputs before storing 4 bound weights (aliasing-safe at out_idx = 0).
                let w0 = interp(load(wptr.add(in_idx)), load(wptr.add(in_idx + 1)));
                let w1 = interp(load(wptr.add(in_idx + 2)), load(wptr.add(in_idx + 3)));
                let w2 = interp(load(wptr.add(in_idx + 4)), load(wptr.add(in_idx + 5)));
                let w3 = interp(load(wptr.add(in_idx + 6)), load(wptr.add(in_idx + 7)));
                store(wptr.add(out_idx), w0);
                store(wptr.add(out_idx + 1), w1);
                store(wptr.add(out_idx + 2), w2);
                store(wptr.add(out_idx + 3), w3);
                out_idx += 4;

                let a0 = load(lptr.add(usize::from(bits as u8)));
                let a1 = load(lptr.add(usize::from((bits >> width) as u8)));
                bits >>= 2 * width;
                let a2 = load(lptr.add(usize::from(bits as u8)));
                let a3 = load(lptr.add(usize::from((bits >> width) as u8)));
                bits >>= 2 * width;

                let da0 = veorq_u64(a0, a1);
                let dw0 = veorq_u64(w0, w1);
                let da1 = veorq_u64(a2, a3);
                let dw1 = veorq_u64(w2, w3);

                acc_mul2(
                    &mut e_lo,
                    &mut e_c,
                    &mut e_hi,
                    a0,
                    w0,
                    swap64(w0),
                    a2,
                    w2,
                    swap64(w2),
                );
                acc_mul2(
                    &mut q_lo,
                    &mut q_c,
                    &mut q_hi,
                    da0,
                    dw0,
                    swap64(dw0),
                    da1,
                    dw1,
                    swap64(dw1),
                );
                p += 2;
            }
        }

        // Bind any remaining tail weights beyond `words.len() * per_word` to match `bind_pairs_in_place`.
        while out_idx < half {
            let l = load(wptr.add(2 * out_idx));
            let h = load(wptr.add(2 * out_idx + 1));
            store(wptr.add(out_idx), interp(l, h));
            out_idx += 1;
        }

        [
            F128::from_bits(to_u128(reduce_cross(e_lo, e_c, e_hi, poly, zero))),
            F128::from_bits(to_u128(reduce_cross(q_lo, q_c, q_hi, poly, zero))),
        ]
    }
}

// ---------------------------------------------------------------------------
// Fused GKR cross-sums, evaluation strip, and triple products
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
pub(crate) unsafe fn gkr_cross_sums_2fold(
    acc_left: &mut [ProductSum; 8],
    acc_right: &mut [ProductSum; 8],
    acc_cross: &mut [[ProductSum; 8]; 8],
    left0: &[F128; 8],
    right0: &[F128; 8],
    scale0: F128,
    left1: &[F128; 8],
    right1: &[F128; 8],
    scale1: F128,
    left_sums: &[F128; 8],
    right_sums: &[F128; 8],
    intersections: &[[F128; 8]; 8],
) {
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let rf0 = precompute_rf(from_u128(scale0.bits()), poly, zero);
        let rf1 = precompute_rf(from_u128(scale1.bits()), poly, zero);

        let mut r0s = [zero; 8];
        let mut r0sw = [zero; 8];
        let mut r1s = [zero; 8];
        let mut r1sw = [zero; 8];
        for j in 0..8 {
            let v0 = load(right0.as_ptr().add(j));
            let v1 = load(right1.as_ptr().add(j));
            r0s[j] = v0;
            r0sw[j] = swap64(v0);
            r1s[j] = v1;
            r1sw[j] = swap64(v1);
            let rs = load(right_sums.as_ptr().add(j));
            let rssw = swap64(rs);
            let (mut sl, mut sh) = init_rf(v0, rf0);
            acc_rf(&mut sl, &mut sh, v1, rf1);
            let sr = reduce_rf(sl, sh, poly, zero);
            let raw = acc_right[j].raw_mut();
            raw[0] ^= to_u128(pmull_lo(sr, rs));
            raw[1] ^= to_u128(veorq_u64(pmull_lo(sr, rssw), pmull_hi(sr, rssw)));
            raw[2] ^= to_u128(pmull_hi(sr, rs));
        }

        for i in 0..8 {
            let l0 = load(left0.as_ptr().add(i));
            let l1 = load(left1.as_ptr().add(i));
            let lsum = veorq_u64(l0, l1);
            let ls = load(left_sums.as_ptr().add(i));
            let lssw = swap64(ls);
            let lraw = acc_left[i].raw_mut();
            lraw[0] ^= to_u128(pmull_lo(lsum, ls));
            lraw[1] ^= to_u128(veorq_u64(pmull_lo(lsum, lssw), pmull_hi(lsum, lssw)));
            lraw[2] ^= to_u128(pmull_hi(lsum, ls));

            for j in 0..8 {
                let r0 = r0s[j];
                let r0s_j = r0sw[j];
                let r1 = r1s[j];
                let r1s_j = r1sw[j];
                // Single reduction for `l0 * r0 + l1 * r1`, fusing `upper` via `eor3`.
                let clo = veorq_u64(pmull_lo(l0, r0), pmull_lo(l1, r1));
                let chi = veorq_u64(pmull_hi(l0, r0), pmull_hi(l1, r1));
                let upper = pmull_hi(chi, poly);
                let c0 = eor3(pmull_lo(l0, r0s_j), pmull_hi(l0, r0s_j), upper);
                let mid = eor3(c0, pmull_lo(l1, r1s_j), pmull_hi(l1, r1s_j));
                let spill = veorq_u64(chi, swap64(mid));
                let lower = pmull_lo(spill, poly);
                let shifted = vextq_u64::<1>(zero, mid);
                let coeff = eor3(clo, lower, shifted);
                let inter = load(intersections[i].as_ptr().add(j));
                let inter_sw = swap64(inter);
                let craw = acc_cross[i][j].raw_mut();
                craw[0] ^= to_u128(pmull_lo(coeff, inter));
                craw[1] ^= to_u128(veorq_u64(
                    pmull_lo(coeff, inter_sw),
                    pmull_hi(coeff, inter_sw),
                ));
                craw[2] ^= to_u128(pmull_hi(coeff, inter));
            }
        }
    }
}

/// # Safety
/// Caller must ensure `p_w`, `g_w`, `left_v`, and `right_v` all have identical lengths.
pub(crate) unsafe fn eval_blocks_product_strip(
    left_acc: &mut [u128; 3],
    right_acc: &mut [u128; 3],
    p_w: &[F128],
    g_w: &[F128],
    left_v: &[F128],
    right_v: &[F128],
) {
    debug_assert_eq!(p_w.len(), g_w.len());
    debug_assert_eq!(p_w.len(), left_v.len());
    debug_assert_eq!(p_w.len(), right_v.len());
    unsafe {
        let len = p_w.len();
        let poly = poly_vec();
        let zero = zero_vec();
        let ppw = p_w.as_ptr();
        let pgw = g_w.as_ptr();
        let plv = left_v.as_ptr();
        let prv = right_v.as_ptr();
        let mut l_lo = zero;
        let mut l_c = zero;
        let mut l_hi = zero;
        let mut r_lo = zero;
        let mut r_c = zero;
        let mut r_hi = zero;

        let mut i = 0;
        while i + 2 <= len {
            let pw0 = load(ppw.add(i));
            let gw0 = load(pgw.add(i));
            let lv0 = load(plv.add(i));
            let rv0 = load(prv.add(i));
            let pw1 = load(ppw.add(i + 1));
            let gw1 = load(pgw.add(i + 1));
            let lv1 = load(plv.add(i + 1));
            let rv1 = load(prv.add(i + 1));
            let pg0 = mul_vec(pw0, gw0, poly, zero);
            let pg1 = mul_vec(pw1, gw1, poly, zero);
            acc_mul2(
                &mut l_lo,
                &mut l_c,
                &mut l_hi,
                pw0,
                lv0,
                swap64(lv0),
                pw1,
                lv1,
                swap64(lv1),
            );
            acc_mul2(
                &mut r_lo,
                &mut r_c,
                &mut r_hi,
                pg0,
                rv0,
                swap64(rv0),
                pg1,
                rv1,
                swap64(rv1),
            );
            i += 2;
        }
        while i < len {
            let pw = load(ppw.add(i));
            let gw = load(pgw.add(i));
            let lv = load(plv.add(i));
            let rv = load(prv.add(i));
            let pg = mul_vec(pw, gw, poly, zero);
            acc_mul_sw(&mut l_lo, &mut l_c, &mut l_hi, pw, lv, swap64(lv));
            acc_mul_sw(&mut r_lo, &mut r_c, &mut r_hi, pg, rv, swap64(rv));
            i += 1;
        }

        left_acc[0] ^= to_u128(l_lo);
        left_acc[1] ^= to_u128(l_c);
        left_acc[2] ^= to_u128(l_hi);
        right_acc[0] ^= to_u128(r_lo);
        right_acc[1] ^= to_u128(r_c);
        right_acc[2] ^= to_u128(r_hi);
    }
}

pub(crate) unsafe fn triple_products_4(
    g_lo: [F128; 4],
    g_hi: F128,
    l_lo: [F128; 4],
    l_hi: F128,
) -> ([F128; 4], [F128; 4], [F128; 4]) {
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let rf_gh = precompute_rf(from_u128(g_hi.bits()), poly, zero);
        let rf_lh = precompute_rf(from_u128(l_hi.bits()), poly, zero);

        let g0 = mul_rf(load(g_lo.as_ptr()), rf_gh, poly, zero);
        let g1 = mul_rf(load(g_lo.as_ptr().add(1)), rf_gh, poly, zero);
        let g2 = mul_rf(load(g_lo.as_ptr().add(2)), rf_gh, poly, zero);
        let g3 = mul_rf(load(g_lo.as_ptr().add(3)), rf_gh, poly, zero);

        let l0 = mul_rf(load(l_lo.as_ptr()), rf_lh, poly, zero);
        let l1 = mul_rf(load(l_lo.as_ptr().add(1)), rf_lh, poly, zero);
        let l2 = mul_rf(load(l_lo.as_ptr().add(2)), rf_lh, poly, zero);
        let l3 = mul_rf(load(l_lo.as_ptr().add(3)), rf_lh, poly, zero);

        let r0 = mul_vec(g0, l0, poly, zero);
        let r1 = mul_vec(g1, l1, poly, zero);
        let r2 = mul_vec(g2, l2, poly, zero);
        let r3 = mul_vec(g3, l3, poly, zero);

        let mut gs = [F128::ZERO; 4];
        let mut ls = [F128::ZERO; 4];
        let mut rs = [F128::ZERO; 4];
        store(gs.as_mut_ptr(), g0);
        store(gs.as_mut_ptr().add(1), g1);
        store(gs.as_mut_ptr().add(2), g2);
        store(gs.as_mut_ptr().add(3), g3);
        store(ls.as_mut_ptr(), l0);
        store(ls.as_mut_ptr().add(1), l1);
        store(ls.as_mut_ptr().add(2), l2);
        store(ls.as_mut_ptr().add(3), l3);
        store(rs.as_mut_ptr(), r0);
        store(rs.as_mut_ptr().add(1), r1);
        store(rs.as_mut_ptr().add(2), r2);
        store(rs.as_mut_ptr().add(3), r3);
        (gs, ls, rs)
    }
}

// ---------------------------------------------------------------------------
// Fused BEEP fold + batch & DEEP + sumcheck kernels
// ---------------------------------------------------------------------------

/// Fused in-place weight fold and linear batching:
/// `weights[i] = gamma[0] * interpolate(weights[2*i], weights[2*i + 1], x)
///             + sum_r gamma[1 + r] * rows[r][i]`
/// for `i in 0..weights.len() / 2`, using a single reduction per output element.
///
/// # Safety
/// Caller must ensure `gamma.len() == rows.len() + 1` and every slice in `rows`
/// has length `>= weights.len() / 2`.
pub(crate) unsafe fn bind_and_batch_weights(
    weights: &mut [F128],
    x: F128,
    gamma: &[F128],
    rows: &[&[F128]],
) {
    let half = weights.len() / 2;
    debug_assert_eq!(gamma.len(), rows.len() + 1);
    debug_assert!(rows.iter().all(|r| r.len() >= half));
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let vx = from_u128(x.bits());
        let g0 = from_u128(gamma[0].bits());
        let c_odd = mul_vec(g0, vx, poly, zero);
        let c_even = veorq_u64(g0, c_odd);
        let rf_even = precompute_rf(c_even, poly, zero);
        let rf_odd = precompute_rf(c_odd, poly, zero);
        let nrows = rows.len();
        let pw = weights.as_mut_ptr();

        let zero_rf = RfScalar {
            bc0: zero,
            bc1: zero,
        };
        let mut gs = [zero_rf; 16];
        let cached = nrows.min(16);
        for r in 0..cached {
            gs[r] = precompute_rf(from_u128(gamma[1 + r].bits()), poly, zero);
        }

        let mut i = 0;
        while i + 4 <= half {
            // Load all 8 inputs before storing 4 outputs (aliasing-safe at i = 0).
            let (mut l0, mut h0) = init_rf(load(pw.add(2 * i)), rf_even);
            acc_rf(&mut l0, &mut h0, load(pw.add(2 * i + 1)), rf_odd);
            let (mut l1, mut h1) = init_rf(load(pw.add(2 * i + 2)), rf_even);
            acc_rf(&mut l1, &mut h1, load(pw.add(2 * i + 3)), rf_odd);
            let (mut l2, mut h2) = init_rf(load(pw.add(2 * i + 4)), rf_even);
            acc_rf(&mut l2, &mut h2, load(pw.add(2 * i + 5)), rf_odd);
            let (mut l3, mut h3) = init_rf(load(pw.add(2 * i + 6)), rf_even);
            acc_rf(&mut l3, &mut h3, load(pw.add(2 * i + 7)), rf_odd);

            for r in 0..nrows {
                let rf_g = if r < 16 {
                    gs[r]
                } else {
                    precompute_rf(from_u128(gamma[1 + r].bits()), poly, zero)
                };
                let rp = rows[r].as_ptr().add(i);
                acc_rf(&mut l0, &mut h0, load(rp), rf_g);
                acc_rf(&mut l1, &mut h1, load(rp.add(1)), rf_g);
                acc_rf(&mut l2, &mut h2, load(rp.add(2)), rf_g);
                acc_rf(&mut l3, &mut h3, load(rp.add(3)), rf_g);
            }
            store(pw.add(i), reduce_rf(l0, h0, poly, zero));
            store(pw.add(i + 1), reduce_rf(l1, h1, poly, zero));
            store(pw.add(i + 2), reduce_rf(l2, h2, poly, zero));
            store(pw.add(i + 3), reduce_rf(l3, h3, poly, zero));
            i += 4;
        }
        while i < half {
            let (mut l, mut h) = init_rf(load(pw.add(2 * i)), rf_even);
            acc_rf(&mut l, &mut h, load(pw.add(2 * i + 1)), rf_odd);
            for r in 0..nrows {
                let rf_g = if r < 16 {
                    gs[r]
                } else {
                    precompute_rf(from_u128(gamma[1 + r].bits()), poly, zero)
                };
                acc_rf(&mut l, &mut h, load(rows[r].as_ptr().add(i)), rf_g);
            }
            store(pw.add(i), reduce_rf(l, h, poly, zero));
            i += 1;
        }
    }
}

/// Fused in-place weight fold and factored interleaved batching for BEEP's
/// initial fold:
/// `weights[idx] = gamma0 * interpolate(weights[2*idx], weights[2*idx + 1], x)
///               + sum_k outer_k[i] * powers_k[j]`
/// where `idx = i * lanes + j`.
///
/// # Safety
/// Caller must ensure `lanes > 0`, `weights.len().is_multiple_of(2 * lanes)`,
/// and each `(outer, powers)` satisfies `outer.len() >= (weights.len() / 2) / lanes`
/// and `powers.len() >= lanes`.
pub(crate) unsafe fn bind_and_batch_interleaved(
    weights: &mut [F128],
    x: F128,
    gamma0: F128,
    factors: &[(&[F128], &[F128])],
    lanes: usize,
) {
    let half = weights.len() / 2;
    debug_assert!(lanes > 0 && weights.len().is_multiple_of(2 * lanes));
    debug_assert!(
        factors
            .iter()
            .all(|(o, p)| o.len() >= half / lanes && p.len() >= lanes)
    );
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let vx = from_u128(x.bits());
        let g0 = from_u128(gamma0.bits());
        let c_odd = mul_vec(g0, vx, poly, zero);
        let c_even = veorq_u64(g0, c_odd);
        let rf_even = precompute_rf(c_even, poly, zero);
        let rf_odd = precompute_rf(c_odd, poly, zero);
        let pw = weights.as_mut_ptr();
        let rows = half / lanes;
        let nfac = factors.len();
        let zero_rf = RfScalar {
            bc0: zero,
            bc1: zero,
        };
        let mut row_rf = [zero_rf; 16];
        let cached = nfac.min(16);

        for i in 0..rows {
            for f in 0..cached {
                row_rf[f] = precompute_rf(load(factors[f].0.as_ptr().add(i)), poly, zero);
            }
            let row_base = i * lanes;
            let mut j = 0;
            while j + 4 <= lanes {
                let idx = row_base + j;
                // Load all 8 inputs before storing 4 outputs (aliasing-safe at idx = 0).
                let (mut l0, mut h0) = init_rf(load(pw.add(2 * idx)), rf_even);
                acc_rf(&mut l0, &mut h0, load(pw.add(2 * idx + 1)), rf_odd);
                let (mut l1, mut h1) = init_rf(load(pw.add(2 * idx + 2)), rf_even);
                acc_rf(&mut l1, &mut h1, load(pw.add(2 * idx + 3)), rf_odd);
                let (mut l2, mut h2) = init_rf(load(pw.add(2 * idx + 4)), rf_even);
                acc_rf(&mut l2, &mut h2, load(pw.add(2 * idx + 5)), rf_odd);
                let (mut l3, mut h3) = init_rf(load(pw.add(2 * idx + 6)), rf_even);
                acc_rf(&mut l3, &mut h3, load(pw.add(2 * idx + 7)), rf_odd);

                for (f, &(outer, powers)) in factors.iter().enumerate() {
                    let rf_o = if f < 16 {
                        row_rf[f]
                    } else {
                        precompute_rf(load(outer.as_ptr().add(i)), poly, zero)
                    };
                    let pp = powers.as_ptr().add(j);
                    acc_rf(&mut l0, &mut h0, load(pp), rf_o);
                    acc_rf(&mut l1, &mut h1, load(pp.add(1)), rf_o);
                    acc_rf(&mut l2, &mut h2, load(pp.add(2)), rf_o);
                    acc_rf(&mut l3, &mut h3, load(pp.add(3)), rf_o);
                }
                store(pw.add(idx), reduce_rf(l0, h0, poly, zero));
                store(pw.add(idx + 1), reduce_rf(l1, h1, poly, zero));
                store(pw.add(idx + 2), reduce_rf(l2, h2, poly, zero));
                store(pw.add(idx + 3), reduce_rf(l3, h3, poly, zero));
                j += 4;
            }
            while j < lanes {
                let idx = row_base + j;
                let (mut l, mut h) = init_rf(load(pw.add(2 * idx)), rf_even);
                acc_rf(&mut l, &mut h, load(pw.add(2 * idx + 1)), rf_odd);
                for (f, &(outer, powers)) in factors.iter().enumerate() {
                    let rf_o = if f < 16 {
                        row_rf[f]
                    } else {
                        precompute_rf(load(outer.as_ptr().add(i)), poly, zero)
                    };
                    acc_rf(&mut l, &mut h, load(powers.as_ptr().add(j)), rf_o);
                }
                store(pw.add(idx), reduce_rf(l, h, poly, zero));
                j += 1;
            }
        }
    }
}

/// Fused single-pass DEEP evaluations + sumcheck round polynomial for 3 DEEP rows.
/// Uses 3-PMULL Karatsuba accumulation (24 NEON accumulator registers, zero spills)
/// so `message` is loaded once instead of four times.
unsafe fn deep_eval_and_sumcheck_3(
    message: &[F128],
    weights: &[F128],
    r0: &[F128],
    r1: &[F128],
    r2: &[F128],
    deep_out: &mut [[F128; 2]],
) -> [F128; 2] {
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let pairs = message.len() / 2;
        let pm = message.as_ptr();
        let pw = weights.as_ptr();
        let pr0 = r0.as_ptr();
        let pr1 = r1.as_ptr();
        let pr2 = r2.as_ptr();

        let (mut d00_l, mut d00_m, mut d00_h) = (zero, zero, zero);
        let (mut d01_l, mut d01_m, mut d01_h) = (zero, zero, zero);
        let (mut d10_l, mut d10_m, mut d10_h) = (zero, zero, zero);
        let (mut d11_l, mut d11_m, mut d11_h) = (zero, zero, zero);
        let (mut d20_l, mut d20_m, mut d20_h) = (zero, zero, zero);
        let (mut d21_l, mut d21_m, mut d21_h) = (zero, zero, zero);
        let (mut e_l, mut e_m, mut e_h) = (zero, zero, zero);
        let (mut q_l, mut q_m, mut q_h) = (zero, zero, zero);

        let mut i = 0;
        while i + 2 <= pairs {
            let j = 2 * i;
            let a0 = load(pm.add(j));
            let a1 = load(pm.add(j + 1));
            let a2 = load(pm.add(j + 2));
            let a3 = load(pm.add(j + 3));
            let a0x = veorq_u64(a0, swap64(a0));
            let a1x = veorq_u64(a1, swap64(a1));
            let a2x = veorq_u64(a2, swap64(a2));
            let a3x = veorq_u64(a3, swap64(a3));

            let x0 = load(pr0.add(i));
            let x1 = load(pr0.add(i + 1));
            let x0x = veorq_u64(x0, swap64(x0));
            let x1x = veorq_u64(x1, swap64(x1));
            acc_kara2(
                &mut d00_l, &mut d00_m, &mut d00_h, a0, a0x, x0, x0x, a2, a2x, x1, x1x,
            );
            acc_kara2(
                &mut d01_l, &mut d01_m, &mut d01_h, a1, a1x, x0, x0x, a3, a3x, x1, x1x,
            );

            let y0 = load(pr1.add(i));
            let y1 = load(pr1.add(i + 1));
            let y0x = veorq_u64(y0, swap64(y0));
            let y1x = veorq_u64(y1, swap64(y1));
            acc_kara2(
                &mut d10_l, &mut d10_m, &mut d10_h, a0, a0x, y0, y0x, a2, a2x, y1, y1x,
            );
            acc_kara2(
                &mut d11_l, &mut d11_m, &mut d11_h, a1, a1x, y0, y0x, a3, a3x, y1, y1x,
            );

            let z0 = load(pr2.add(i));
            let z1 = load(pr2.add(i + 1));
            let z0x = veorq_u64(z0, swap64(z0));
            let z1x = veorq_u64(z1, swap64(z1));
            acc_kara2(
                &mut d20_l, &mut d20_m, &mut d20_h, a0, a0x, z0, z0x, a2, a2x, z1, z1x,
            );
            acc_kara2(
                &mut d21_l, &mut d21_m, &mut d21_h, a1, a1x, z0, z0x, a3, a3x, z1, z1x,
            );

            let b0 = load(pw.add(j));
            let b1 = load(pw.add(j + 1));
            let b2 = load(pw.add(j + 2));
            let b3 = load(pw.add(j + 3));
            let da0 = veorq_u64(a0, a1);
            let da0x = veorq_u64(a0x, a1x);
            let da1 = veorq_u64(a2, a3);
            let da1x = veorq_u64(a2x, a3x);
            let db0 = veorq_u64(b0, b1);
            let db1 = veorq_u64(b2, b3);
            let b0x = veorq_u64(b0, swap64(b0));
            let b2x = veorq_u64(b2, swap64(b2));
            let db0x = veorq_u64(db0, swap64(db0));
            let db1x = veorq_u64(db1, swap64(db1));
            acc_kara2(
                &mut e_l, &mut e_m, &mut e_h, a0, a0x, b0, b0x, a2, a2x, b2, b2x,
            );
            acc_kara2(
                &mut q_l, &mut q_m, &mut q_h, da0, da0x, db0, db0x, da1, da1x, db1, db1x,
            );
            i += 2;
        }
        if i < pairs {
            let j = 2 * i;
            let a0 = load(pm.add(j));
            let a1 = load(pm.add(j + 1));
            let a0x = veorq_u64(a0, swap64(a0));
            let a1x = veorq_u64(a1, swap64(a1));

            let x0 = load(pr0.add(i));
            let x0x = veorq_u64(x0, swap64(x0));
            acc_kara1(&mut d00_l, &mut d00_m, &mut d00_h, a0, a0x, x0, x0x);
            acc_kara1(&mut d01_l, &mut d01_m, &mut d01_h, a1, a1x, x0, x0x);

            let y0 = load(pr1.add(i));
            let y0x = veorq_u64(y0, swap64(y0));
            acc_kara1(&mut d10_l, &mut d10_m, &mut d10_h, a0, a0x, y0, y0x);
            acc_kara1(&mut d11_l, &mut d11_m, &mut d11_h, a1, a1x, y0, y0x);

            let z0 = load(pr2.add(i));
            let z0x = veorq_u64(z0, swap64(z0));
            acc_kara1(&mut d20_l, &mut d20_m, &mut d20_h, a0, a0x, z0, z0x);
            acc_kara1(&mut d21_l, &mut d21_m, &mut d21_h, a1, a1x, z0, z0x);

            let b0 = load(pw.add(j));
            let b1 = load(pw.add(j + 1));
            let da = veorq_u64(a0, a1);
            let dax = veorq_u64(a0x, a1x);
            let db = veorq_u64(b0, b1);
            let b0x = veorq_u64(b0, swap64(b0));
            let dbx = veorq_u64(db, swap64(db));
            acc_kara1(&mut e_l, &mut e_m, &mut e_h, a0, a0x, b0, b0x);
            acc_kara1(&mut q_l, &mut q_m, &mut q_h, da, dax, db, dbx);
        }

        let red = |l, m, h| F128::from_bits(to_u128(reduce_cross(l, eor3(m, l, h), h, poly, zero)));
        deep_out[0] = [red(d00_l, d00_m, d00_h), red(d01_l, d01_m, d01_h)];
        deep_out[1] = [red(d10_l, d10_m, d10_h), red(d11_l, d11_m, d11_h)];
        deep_out[2] = [red(d20_l, d20_m, d20_h), red(d21_l, d21_m, d21_h)];
        [red(e_l, e_m, e_h), red(q_l, q_m, q_h)]
    }
}

/// Fused single-pass DEEP evaluations + sumcheck round polynomial for 2 DEEP rows.
unsafe fn deep_eval_and_sumcheck_2(
    message: &[F128],
    weights: &[F128],
    r0: &[F128],
    r1: &[F128],
    deep_out: &mut [[F128; 2]],
) -> [F128; 2] {
    unsafe {
        let poly = poly_vec();
        let zero = zero_vec();
        let pairs = message.len() / 2;
        let pm = message.as_ptr();
        let pw = weights.as_ptr();
        let pr0 = r0.as_ptr();
        let pr1 = r1.as_ptr();

        let (mut d00_l, mut d00_m, mut d00_h) = (zero, zero, zero);
        let (mut d01_l, mut d01_m, mut d01_h) = (zero, zero, zero);
        let (mut d10_l, mut d10_m, mut d10_h) = (zero, zero, zero);
        let (mut d11_l, mut d11_m, mut d11_h) = (zero, zero, zero);
        let (mut e_l, mut e_m, mut e_h) = (zero, zero, zero);
        let (mut q_l, mut q_m, mut q_h) = (zero, zero, zero);

        let mut i = 0;
        while i + 2 <= pairs {
            let j = 2 * i;
            let a0 = load(pm.add(j));
            let a1 = load(pm.add(j + 1));
            let a2 = load(pm.add(j + 2));
            let a3 = load(pm.add(j + 3));
            let a0x = veorq_u64(a0, swap64(a0));
            let a1x = veorq_u64(a1, swap64(a1));
            let a2x = veorq_u64(a2, swap64(a2));
            let a3x = veorq_u64(a3, swap64(a3));

            let x0 = load(pr0.add(i));
            let x1 = load(pr0.add(i + 1));
            let x0x = veorq_u64(x0, swap64(x0));
            let x1x = veorq_u64(x1, swap64(x1));
            acc_kara2(
                &mut d00_l, &mut d00_m, &mut d00_h, a0, a0x, x0, x0x, a2, a2x, x1, x1x,
            );
            acc_kara2(
                &mut d01_l, &mut d01_m, &mut d01_h, a1, a1x, x0, x0x, a3, a3x, x1, x1x,
            );

            let y0 = load(pr1.add(i));
            let y1 = load(pr1.add(i + 1));
            let y0x = veorq_u64(y0, swap64(y0));
            let y1x = veorq_u64(y1, swap64(y1));
            acc_kara2(
                &mut d10_l, &mut d10_m, &mut d10_h, a0, a0x, y0, y0x, a2, a2x, y1, y1x,
            );
            acc_kara2(
                &mut d11_l, &mut d11_m, &mut d11_h, a1, a1x, y0, y0x, a3, a3x, y1, y1x,
            );

            let b0 = load(pw.add(j));
            let b1 = load(pw.add(j + 1));
            let b2 = load(pw.add(j + 2));
            let b3 = load(pw.add(j + 3));
            let da0 = veorq_u64(a0, a1);
            let da0x = veorq_u64(a0x, a1x);
            let da1 = veorq_u64(a2, a3);
            let da1x = veorq_u64(a2x, a3x);
            let db0 = veorq_u64(b0, b1);
            let db1 = veorq_u64(b2, b3);
            let b0x = veorq_u64(b0, swap64(b0));
            let b2x = veorq_u64(b2, swap64(b2));
            let db0x = veorq_u64(db0, swap64(db0));
            let db1x = veorq_u64(db1, swap64(db1));
            acc_kara2(
                &mut e_l, &mut e_m, &mut e_h, a0, a0x, b0, b0x, a2, a2x, b2, b2x,
            );
            acc_kara2(
                &mut q_l, &mut q_m, &mut q_h, da0, da0x, db0, db0x, da1, da1x, db1, db1x,
            );
            i += 2;
        }
        if i < pairs {
            let j = 2 * i;
            let a0 = load(pm.add(j));
            let a1 = load(pm.add(j + 1));
            let a0x = veorq_u64(a0, swap64(a0));
            let a1x = veorq_u64(a1, swap64(a1));

            let x0 = load(pr0.add(i));
            let x0x = veorq_u64(x0, swap64(x0));
            acc_kara1(&mut d00_l, &mut d00_m, &mut d00_h, a0, a0x, x0, x0x);
            acc_kara1(&mut d01_l, &mut d01_m, &mut d01_h, a1, a1x, x0, x0x);

            let y0 = load(pr1.add(i));
            let y0x = veorq_u64(y0, swap64(y0));
            acc_kara1(&mut d10_l, &mut d10_m, &mut d10_h, a0, a0x, y0, y0x);
            acc_kara1(&mut d11_l, &mut d11_m, &mut d11_h, a1, a1x, y0, y0x);

            let b0 = load(pw.add(j));
            let b1 = load(pw.add(j + 1));
            let da = veorq_u64(a0, a1);
            let dax = veorq_u64(a0x, a1x);
            let db = veorq_u64(b0, b1);
            let b0x = veorq_u64(b0, swap64(b0));
            let dbx = veorq_u64(db, swap64(db));
            acc_kara1(&mut e_l, &mut e_m, &mut e_h, a0, a0x, b0, b0x);
            acc_kara1(&mut q_l, &mut q_m, &mut q_h, da, dax, db, dbx);
        }

        let red = |l, m, h| F128::from_bits(to_u128(reduce_cross(l, eor3(m, l, h), h, poly, zero)));
        deep_out[0] = [red(d00_l, d00_m, d00_h), red(d01_l, d01_m, d01_h)];
        deep_out[1] = [red(d10_l, d10_m, d10_h), red(d11_l, d11_m, d11_h)];
        [red(e_l, e_m, e_h), red(q_l, q_m, q_h)]
    }
}

/// Fused DEEP evaluations + sumcheck round polynomial in a single pass over
/// `message` for the common 2-point and 3-point BEEP schedules.
///
/// # Safety
/// Caller must ensure `message.len() == weights.len()`, `message.len().is_multiple_of(2)`,
/// `deep_out.len() == deep_rows.len()`, and every slice in `deep_rows` has length `message.len() / 2`.
pub(crate) unsafe fn deep_eval_and_sumcheck(
    message: &[F128],
    weights: &[F128],
    deep_rows: &[&[F128]],
    deep_out: &mut [[F128; 2]],
) -> [F128; 2] {
    debug_assert_eq!(message.len(), weights.len());
    debug_assert!(message.len().is_multiple_of(2));
    debug_assert_eq!(deep_out.len(), deep_rows.len());
    debug_assert!(deep_rows.iter().all(|r| r.len() == message.len() / 2));
    unsafe {
        match deep_rows {
            [r0, r1, r2] => deep_eval_and_sumcheck_3(message, weights, r0, r1, r2, deep_out),
            [r0, r1] => deep_eval_and_sumcheck_2(message, weights, r0, r1, deep_out),
            _ => {
                let (pairs, _) = message.as_chunks::<2>();
                for (dst, row) in deep_out.iter_mut().zip(deep_rows) {
                    *dst = dot_interleaved_pairs(pairs, row);
                }
                sumcheck_dot_round(message, weights)
            }
        }
    }
}
