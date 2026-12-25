//! Pure-XMM 128-bit PCLMULQDQ and 256-bit VEX AVX2+VPCLMULQDQ kernels for
//! `GF(2^128)` modulo `X^128 + X^7 + X^2 + X + 1`.
//!
//! Strictly zero AVX-512 instructions: every function uses only `pclmulqdq` or
//! `avx2,vpclmulqdq` (VEX-256), never `avx512f` or `avx512vl`.

#![allow(dead_code, unsafe_code, unused_unsafe)]

use core::arch::x86_64::*;
use core::mem::transmute;

use crate::binary_field::{F128, ProductSum};

// ============================================================================
// 128-bit SSE2 + PCLMULQDQ helpers
// ============================================================================

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn load_128(p: *const F128) -> __m128i {
    unsafe { _mm_loadu_si128(p.cast::<__m128i>()) }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn store_128(p: *mut F128, v: __m128i) {
    unsafe { _mm_storeu_si128(p.cast::<__m128i>(), v) }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn from_u128(v: u128) -> __m128i {
    unsafe { transmute(v) }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn to_u128(v: __m128i) -> u128 {
    unsafe { transmute(v) }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn poly_128() -> __m128i {
    unsafe { _mm_set_epi64x(0, 0x87) }
}

/// 2-PCLMUL reduction of `lo + cross * X^64 + hi * X^128` mod `X^128 + 0x87`.
#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn reduce_cross_clmul_128(
    lo: __m128i,
    cross: __m128i,
    hi: __m128i,
    poly: __m128i,
) -> __m128i {
    unsafe {
        let upper = _mm_clmulepi64_si128::<0x01>(hi, poly);
        let mid2 = _mm_xor_si128(cross, upper);
        let spill = _mm_xor_si128(hi, _mm_srli_si128::<8>(mid2));
        let lower = _mm_clmulepi64_si128::<0x00>(spill, poly);
        _mm_xor_si128(_mm_xor_si128(lo, lower), _mm_slli_si128::<8>(mid2))
    }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn reduce_cross_128(lo: __m128i, cross: __m128i, hi: __m128i, poly: __m128i) -> __m128i {
    unsafe { reduce_cross_clmul_128(lo, cross, hi, poly) }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn mul_vec_128(a: __m128i, b: __m128i, poly: __m128i) -> __m128i {
    unsafe {
        let lo = _mm_clmulepi64_si128::<0x00>(a, b);
        let hi = _mm_clmulepi64_si128::<0x11>(a, b);
        let cross = {
            let ax = _mm_xor_si128(a, _mm_srli_si128::<8>(a));
            let bx = _mm_xor_si128(b, _mm_srli_si128::<8>(b));
            let mid = _mm_clmulepi64_si128::<0x00>(ax, bx);
            _mm_xor_si128(mid, _mm_xor_si128(lo, hi))
        };
        reduce_cross_128(lo, cross, hi, poly)
    }
}

/// Constant-multiplier 128-bit Karatsuba with precomputed `b_xor = b ^ (b >> 64)`.
#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn mul_const_128(a: __m128i, b: __m128i, b_xor: __m128i, poly: __m128i) -> __m128i {
    unsafe {
        let lo = _mm_clmulepi64_si128::<0x00>(a, b);
        let hi = _mm_clmulepi64_si128::<0x11>(a, b);
        let ax = _mm_xor_si128(a, _mm_srli_si128::<8>(a));
        let mid = _mm_clmulepi64_si128::<0x00>(ax, b_xor);
        let cross = _mm_xor_si128(mid, _mm_xor_si128(lo, hi));
        reduce_cross_128(lo, cross, hi, poly)
    }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn square_vec_128(a: __m128i, poly: __m128i) -> __m128i {
    unsafe {
        let lo = _mm_clmulepi64_si128::<0x00>(a, a);
        let hi = _mm_clmulepi64_si128::<0x11>(a, a);
        {
            let upper = _mm_clmulepi64_si128::<0x01>(hi, poly);
            let spill = _mm_xor_si128(hi, _mm_srli_si128::<8>(upper));
            let lower = _mm_clmulepi64_si128::<0x00>(spill, poly);
            _mm_xor_si128(_mm_xor_si128(lo, lower), _mm_slli_si128::<8>(upper))
        }
    }
}

// ============================================================================
// Public 128-bit entrypoints (one CPU check per call)
// ============================================================================

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn mul_128(a: u128, b: u128) -> u128 {
    unsafe {
        let poly = poly_128();
        to_u128(mul_vec_128(from_u128(a), from_u128(b), poly))
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn square_128(a: u128) -> u128 {
    unsafe {
        let poly = poly_128();
        to_u128(square_vec_128(from_u128(a), poly))
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn reduce_karatsuba_128(parts: [u128; 3]) -> u128 {
    unsafe {
        let poly = poly_128();
        let lo = from_u128(parts[0]);
        let mid = from_u128(parts[1]);
        let hi = from_u128(parts[2]);
        let cross = _mm_xor_si128(mid, _mm_xor_si128(lo, hi));
        to_u128(reduce_cross_128(lo, cross, hi, poly))
    }
}

/// Itoh-Tsujii inversion in GF(2^128): 10 multiplications + 127 squarings in XMM.
#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn inverse_128(a: u128) -> u128 {
    unsafe {
        let poly = poly_128();
        let x = from_u128(a);
        let sq = |mut v: __m128i, n: usize| -> __m128i {
            for _ in 0..n {
                v = square_vec_128(v, poly);
            }
            v
        };
        let mul = |u: __m128i, v: __m128i| -> __m128i { mul_vec_128(u, v, poly) };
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

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn independent_products_128<const N: usize>(
    a: [F128; N],
    b: [F128; N],
) -> [F128; N] {
    unsafe {
        let poly = poly_128();
        let mut out = [F128::ZERO; N];
        let mut i = 0;
        while i < N {
            let va = load_128(a.as_ptr().add(i));
            let vb = load_128(b.as_ptr().add(i));
            store_128(out.as_mut_ptr().add(i), mul_vec_128(va, vb, poly));
            i += 1;
        }
        out
    }
}

/// Accumulate a single product `a * b` into Karatsuba `[lo, mid, hi]`.
#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn add_one_128(acc: &mut [u128; 3], a: u128, b: u128) {
    unsafe {
        let va = from_u128(a);
        let vb = from_u128(b);
        let lo = _mm_clmulepi64_si128::<0x00>(va, vb);
        let hi = _mm_clmulepi64_si128::<0x11>(va, vb);
        let ax = _mm_xor_si128(va, _mm_srli_si128::<8>(va));
        let bx = _mm_xor_si128(vb, _mm_srli_si128::<8>(vb));
        let mid = _mm_clmulepi64_si128::<0x00>(ax, bx);
        acc[0] ^= to_u128(lo);
        acc[1] ^= to_u128(mid);
        acc[2] ^= to_u128(hi);
    }
}

/// Accumulate `a[i] * b[i]` into Karatsuba `[lo, mid, hi]`, reducing zero times inside the loop.
#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn add_pairs_128(acc: &mut [u128; 3], a: &[F128], b: &[F128]) {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        let len = a.len();
        let pa = a.as_ptr();
        let pb = b.as_ptr();
        let mut lo0 = _mm_setzero_si128();
        let mut m0 = _mm_setzero_si128();
        let mut hi0 = _mm_setzero_si128();
        let mut lo1 = _mm_setzero_si128();
        let mut m1 = _mm_setzero_si128();
        let mut hi1 = _mm_setzero_si128();
        let mut i = 0;

        {
            while i + 2 <= len {
                let va0 = load_128(pa.add(i));
                let vb0 = load_128(pb.add(i));
                let va1 = load_128(pa.add(i + 1));
                let vb1 = load_128(pb.add(i + 1));
                lo0 = _mm_xor_si128(lo0, _mm_clmulepi64_si128::<0x00>(va0, vb0));
                hi0 = _mm_xor_si128(hi0, _mm_clmulepi64_si128::<0x11>(va0, vb0));
                lo1 = _mm_xor_si128(lo1, _mm_clmulepi64_si128::<0x00>(va1, vb1));
                hi1 = _mm_xor_si128(hi1, _mm_clmulepi64_si128::<0x11>(va1, vb1));
                {
                    let ax0 = _mm_xor_si128(va0, _mm_srli_si128::<8>(va0));
                    let bx0 = _mm_xor_si128(vb0, _mm_srli_si128::<8>(vb0));
                    m0 = _mm_xor_si128(m0, _mm_clmulepi64_si128::<0x00>(ax0, bx0));
                    let ax1 = _mm_xor_si128(va1, _mm_srli_si128::<8>(va1));
                    let bx1 = _mm_xor_si128(vb1, _mm_srli_si128::<8>(vb1));
                    m1 = _mm_xor_si128(m1, _mm_clmulepi64_si128::<0x00>(ax1, bx1));
                }
                i += 2;
            }
        }

        while i < len {
            let va = load_128(pa.add(i));
            let vb = load_128(pb.add(i));
            lo0 = _mm_xor_si128(lo0, _mm_clmulepi64_si128::<0x00>(va, vb));
            hi0 = _mm_xor_si128(hi0, _mm_clmulepi64_si128::<0x11>(va, vb));
            {
                let ax = _mm_xor_si128(va, _mm_srli_si128::<8>(va));
                let bx = _mm_xor_si128(vb, _mm_srli_si128::<8>(vb));
                m0 = _mm_xor_si128(m0, _mm_clmulepi64_si128::<0x00>(ax, bx));
            }
            i += 1;
        }

        let lo = _mm_xor_si128(lo0, lo1);
        let hi = _mm_xor_si128(hi0, hi1);
        let mid = _mm_xor_si128(m0, m1);

        acc[0] ^= to_u128(lo);
        acc[1] ^= to_u128(mid);
        acc[2] ^= to_u128(hi);
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn mul_slices_128(a: &[F128], b: &[F128], out: &mut [F128]) {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        debug_assert_eq!(a.len(), out.len());
        let poly = poly_128();
        for i in 0..a.len() {
            let va = load_128(a.as_ptr().add(i));
            let vb = load_128(b.as_ptr().add(i));
            store_128(out.as_mut_ptr().add(i), mul_vec_128(va, vb, poly));
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn mul_assign_slice_128(a: &mut [F128], b: &[F128]) {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        let poly = poly_128();
        for i in 0..a.len() {
            let va = load_128(a.as_ptr().add(i));
            let vb = load_128(b.as_ptr().add(i));
            store_128(a.as_mut_ptr().add(i), mul_vec_128(va, vb, poly));
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn square_slice_128(src: &[F128], dst: &mut [F128]) {
    unsafe {
        debug_assert_eq!(src.len(), dst.len());
        let poly = poly_128();
        for i in 0..src.len() {
            let va = load_128(src.as_ptr().add(i));
            store_128(dst.as_mut_ptr().add(i), square_vec_128(va, poly));
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn mul_scalar_into_128(src: &[F128], dst: &mut [F128], scalar: F128) {
    unsafe {
        debug_assert_eq!(src.len(), dst.len());
        let poly = poly_128();
        let vs = from_u128(scalar.bits());
        let vs_xor = _mm_xor_si128(vs, _mm_srli_si128::<8>(vs));
        for i in 0..src.len() {
            let va = load_128(src.as_ptr().add(i));
            store_128(dst.as_mut_ptr().add(i), mul_const_128(va, vs, vs_xor, poly));
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn mul_scalar_in_place_128(data: &mut [F128], scalar: F128) {
    unsafe {
        let poly = poly_128();
        let vs = from_u128(scalar.bits());
        let vs_xor = _mm_xor_si128(vs, _mm_srli_si128::<8>(vs));
        for i in 0..data.len() {
            let va = load_128(data.as_ptr().add(i));
            store_128(
                data.as_mut_ptr().add(i),
                mul_const_128(va, vs, vs_xor, poly),
            );
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn mul_and_xor_scalar_128(lo: &mut [F128], hi: &mut [F128], scalar: F128) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        let poly = poly_128();
        let vs = from_u128(scalar.bits());
        let vs_xor = _mm_xor_si128(vs, _mm_srli_si128::<8>(vs));
        for i in 0..lo.len() {
            let va = load_128(lo.as_ptr().add(i));
            let vh = mul_const_128(va, vs, vs_xor, poly);
            store_128(lo.as_mut_ptr().add(i), _mm_xor_si128(va, vh));
            store_128(hi.as_mut_ptr().add(i), vh);
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn mul_add_scalar_into_128(
    lo: &[F128],
    hi: &[F128],
    out: &mut [F128],
    scalar: F128,
) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        debug_assert_eq!(lo.len(), out.len());
        let poly = poly_128();
        let vs = from_u128(scalar.bits());
        let vs_xor = _mm_xor_si128(vs, _mm_srli_si128::<8>(vs));
        for i in 0..lo.len() {
            let vlo = load_128(lo.as_ptr().add(i));
            let vhi = load_128(hi.as_ptr().add(i));
            let p = mul_const_128(vhi, vs, vs_xor, poly);
            store_128(out.as_mut_ptr().add(i), _mm_xor_si128(vlo, p));
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn bind_pairs_128(values: &mut [F128], x: F128) {
    unsafe {
        let half = values.len() / 2;
        let poly = poly_128();
        let vx = from_u128(x.bits());
        let vx_xor = _mm_xor_si128(vx, _mm_srli_si128::<8>(vx));
        let ptr = values.as_mut_ptr();
        for i in 0..half {
            let lo = load_128(ptr.add(2 * i));
            let hi = load_128(ptr.add(2 * i + 1));
            let diff = _mm_xor_si128(lo, hi);
            let res = _mm_xor_si128(lo, mul_const_128(diff, vx, vx_xor, poly));
            store_128(ptr.add(i), res);
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn bind_halves_128(lo: &mut [F128], hi: &[F128], x: F128) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        let poly = poly_128();
        let vx = from_u128(x.bits());
        let vx_xor = _mm_xor_si128(vx, _mm_srli_si128::<8>(vx));
        for i in 0..lo.len() {
            let vlo = load_128(lo.as_ptr().add(i));
            let vhi = load_128(hi.as_ptr().add(i));
            let diff = _mm_xor_si128(vlo, vhi);
            let res = _mm_xor_si128(vlo, mul_const_128(diff, vx, vx_xor, poly));
            store_128(lo.as_mut_ptr().add(i), res);
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn sumcheck_dot_round_128(a: &[F128], b: &[F128]) -> [F128; 2] {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        let len = a.len();
        let pairs = len / 2;
        let pa = a.as_ptr();
        let pb = b.as_ptr();
        let mut e_lo = _mm_setzero_si128();
        let mut e_m = _mm_setzero_si128();
        let mut e_hi = _mm_setzero_si128();
        let mut q_lo = _mm_setzero_si128();
        let mut q_m = _mm_setzero_si128();
        let mut q_hi = _mm_setzero_si128();

        for i in 0..pairs {
            let a0 = load_128(pa.add(2 * i));
            let a1 = load_128(pa.add(2 * i + 1));
            let b0 = load_128(pb.add(2 * i));
            let b1 = load_128(pb.add(2 * i + 1));
            let da = _mm_xor_si128(a0, a1);
            let db = _mm_xor_si128(b0, b1);

            e_lo = _mm_xor_si128(e_lo, _mm_clmulepi64_si128::<0x00>(a0, b0));
            e_hi = _mm_xor_si128(e_hi, _mm_clmulepi64_si128::<0x11>(a0, b0));
            q_lo = _mm_xor_si128(q_lo, _mm_clmulepi64_si128::<0x00>(da, db));
            q_hi = _mm_xor_si128(q_hi, _mm_clmulepi64_si128::<0x11>(da, db));
            {
                let ax = _mm_xor_si128(a0, _mm_srli_si128::<8>(a0));
                let bx = _mm_xor_si128(b0, _mm_srli_si128::<8>(b0));
                e_m = _mm_xor_si128(e_m, _mm_clmulepi64_si128::<0x00>(ax, bx));
                let dax = _mm_xor_si128(da, _mm_srli_si128::<8>(da));
                let dbx = _mm_xor_si128(db, _mm_srli_si128::<8>(db));
                q_m = _mm_xor_si128(q_m, _mm_clmulepi64_si128::<0x00>(dax, dbx));
            }
        }
        if len & 1 != 0 {
            let a0 = load_128(pa.add(len - 1));
            let b0 = load_128(pb.add(len - 1));
            let lo = _mm_clmulepi64_si128::<0x00>(a0, b0);
            let hi = _mm_clmulepi64_si128::<0x11>(a0, b0);
            let m = {
                let ax = _mm_xor_si128(a0, _mm_srli_si128::<8>(a0));
                let bx = _mm_xor_si128(b0, _mm_srli_si128::<8>(b0));
                _mm_clmulepi64_si128::<0x00>(ax, bx)
            };
            e_lo = _mm_xor_si128(e_lo, lo);
            e_hi = _mm_xor_si128(e_hi, hi);
            e_m = _mm_xor_si128(e_m, m);
            q_lo = _mm_xor_si128(q_lo, lo);
            q_hi = _mm_xor_si128(q_hi, hi);
            q_m = _mm_xor_si128(q_m, m);
        }
        let poly = poly_128();
        let e_cross = { _mm_xor_si128(e_m, _mm_xor_si128(e_lo, e_hi)) };
        let q_cross = { _mm_xor_si128(q_m, _mm_xor_si128(q_lo, q_hi)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(e_lo, e_cross, e_hi, poly))),
            F128::from_bits(to_u128(reduce_cross_128(q_lo, q_cross, q_hi, poly))),
        ]
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn fold_sumcheck_dot_round_128(
    left: &mut [F128],
    right: &mut [F128],
    at: F128,
) -> [F128; 2] {
    unsafe {
        debug_assert_eq!(left.len(), right.len());
        let len = left.len();
        let poly = poly_128();
        let vx = from_u128(at.bits());
        let vx_xor = _mm_xor_si128(vx, _mm_srli_si128::<8>(vx));
        let pl = left.as_mut_ptr();
        let pr = right.as_mut_ptr();
        let mut e_lo = _mm_setzero_si128();
        let mut e_m = _mm_setzero_si128();
        let mut e_hi = _mm_setzero_si128();
        let mut q_lo = _mm_setzero_si128();
        let mut q_m = _mm_setzero_si128();
        let mut q_hi = _mm_setzero_si128();

        let interp = |lo: __m128i, hi: __m128i| -> __m128i {
            _mm_xor_si128(lo, mul_const_128(_mm_xor_si128(lo, hi), vx, vx_xor, poly))
        };

        for i in 0..len / 4 {
            let j = 4 * i;
            let a0 = interp(load_128(pl.add(j)), load_128(pl.add(j + 1)));
            let a1 = interp(load_128(pl.add(j + 2)), load_128(pl.add(j + 3)));
            let b0 = interp(load_128(pr.add(j)), load_128(pr.add(j + 1)));
            let b1 = interp(load_128(pr.add(j + 2)), load_128(pr.add(j + 3)));
            store_128(pl.add(2 * i), a0);
            store_128(pl.add(2 * i + 1), a1);
            store_128(pr.add(2 * i), b0);
            store_128(pr.add(2 * i + 1), b1);
            let da = _mm_xor_si128(a0, a1);
            let db = _mm_xor_si128(b0, b1);

            e_lo = _mm_xor_si128(e_lo, _mm_clmulepi64_si128::<0x00>(a0, b0));
            e_hi = _mm_xor_si128(e_hi, _mm_clmulepi64_si128::<0x11>(a0, b0));
            q_lo = _mm_xor_si128(q_lo, _mm_clmulepi64_si128::<0x00>(da, db));
            q_hi = _mm_xor_si128(q_hi, _mm_clmulepi64_si128::<0x11>(da, db));
            {
                let ax = _mm_xor_si128(a0, _mm_srli_si128::<8>(a0));
                let bx = _mm_xor_si128(b0, _mm_srli_si128::<8>(b0));
                e_m = _mm_xor_si128(e_m, _mm_clmulepi64_si128::<0x00>(ax, bx));
                let dax = _mm_xor_si128(da, _mm_srli_si128::<8>(da));
                let dbx = _mm_xor_si128(db, _mm_srli_si128::<8>(db));
                q_m = _mm_xor_si128(q_m, _mm_clmulepi64_si128::<0x00>(dax, dbx));
            }
        }

        let tail = len - (len % 4);
        if tail < len {
            let zero = _mm_setzero_si128();
            let a0 = interp(
                load_128(pl.add(tail)),
                if tail + 1 < len {
                    load_128(pl.add(tail + 1))
                } else {
                    zero
                },
            );
            let b0 = interp(
                load_128(pr.add(tail)),
                if tail + 1 < len {
                    load_128(pr.add(tail + 1))
                } else {
                    zero
                },
            );
            let mut a1 = zero;
            let mut b1 = zero;
            if tail + 2 < len {
                a1 = interp(load_128(pl.add(tail + 2)), zero);
                b1 = interp(load_128(pr.add(tail + 2)), zero);
                store_128(pl.add(tail / 2 + 1), a1);
                store_128(pr.add(tail / 2 + 1), b1);
            }
            store_128(pl.add(tail / 2), a0);
            store_128(pr.add(tail / 2), b0);
            let da = _mm_xor_si128(a0, a1);
            let db = _mm_xor_si128(b0, b1);
            e_lo = _mm_xor_si128(e_lo, _mm_clmulepi64_si128::<0x00>(a0, b0));
            e_hi = _mm_xor_si128(e_hi, _mm_clmulepi64_si128::<0x11>(a0, b0));
            q_lo = _mm_xor_si128(q_lo, _mm_clmulepi64_si128::<0x00>(da, db));
            q_hi = _mm_xor_si128(q_hi, _mm_clmulepi64_si128::<0x11>(da, db));
            {
                let ax = _mm_xor_si128(a0, _mm_srli_si128::<8>(a0));
                let bx = _mm_xor_si128(b0, _mm_srli_si128::<8>(b0));
                e_m = _mm_xor_si128(e_m, _mm_clmulepi64_si128::<0x00>(ax, bx));
                let dax = _mm_xor_si128(da, _mm_srli_si128::<8>(da));
                let dbx = _mm_xor_si128(db, _mm_srli_si128::<8>(db));
                q_m = _mm_xor_si128(q_m, _mm_clmulepi64_si128::<0x00>(dax, dbx));
            }
        }
        let e_cross = { _mm_xor_si128(e_m, _mm_xor_si128(e_lo, e_hi)) };
        let q_cross = { _mm_xor_si128(q_m, _mm_xor_si128(q_lo, q_hi)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(e_lo, e_cross, e_hi, poly))),
            F128::from_bits(to_u128(reduce_cross_128(q_lo, q_cross, q_hi, poly))),
        ]
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn dot_interleaved_pairs_128(pairs: &[[F128; 2]], weights: &[F128]) -> [F128; 2] {
    unsafe {
        let len = pairs.len().min(weights.len());
        let mut lo0 = _mm_setzero_si128();
        let mut m0 = _mm_setzero_si128();
        let mut hi0 = _mm_setzero_si128();
        let mut lo1 = _mm_setzero_si128();
        let mut m1 = _mm_setzero_si128();
        let mut hi1 = _mm_setzero_si128();
        for i in 0..len {
            let p0 = load_128(pairs.as_ptr().add(i).cast::<F128>());
            let p1 = load_128(pairs.as_ptr().add(i).cast::<F128>().add(1));
            let w = load_128(weights.as_ptr().add(i));
            lo0 = _mm_xor_si128(lo0, _mm_clmulepi64_si128::<0x00>(p0, w));
            hi0 = _mm_xor_si128(hi0, _mm_clmulepi64_si128::<0x11>(p0, w));
            lo1 = _mm_xor_si128(lo1, _mm_clmulepi64_si128::<0x00>(p1, w));
            hi1 = _mm_xor_si128(hi1, _mm_clmulepi64_si128::<0x11>(p1, w));
            {
                let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
                let p0x = _mm_xor_si128(p0, _mm_srli_si128::<8>(p0));
                let p1x = _mm_xor_si128(p1, _mm_srli_si128::<8>(p1));
                m0 = _mm_xor_si128(m0, _mm_clmulepi64_si128::<0x00>(p0x, wx));
                m1 = _mm_xor_si128(m1, _mm_clmulepi64_si128::<0x00>(p1x, wx));
            }
        }
        let poly = poly_128();
        let c0 = { _mm_xor_si128(m0, _mm_xor_si128(lo0, hi0)) };
        let c1 = { _mm_xor_si128(m1, _mm_xor_si128(lo1, hi1)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(lo0, c0, hi0, poly))),
            F128::from_bits(to_u128(reduce_cross_128(lo1, c1, hi1, poly))),
        ]
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn mul_add_scalar_in_place_128(dst: &mut [F128], src: &[F128], scalar: F128) {
    unsafe {
        debug_assert_eq!(dst.len(), src.len());
        let poly = poly_128();
        let vs = from_u128(scalar.bits());
        let vs_xor = _mm_xor_si128(vs, _mm_srli_si128::<8>(vs));
        for i in 0..dst.len() {
            let vd = load_128(dst.as_ptr().add(i));
            let va = load_128(src.as_ptr().add(i));
            let p = mul_const_128(va, vs, vs_xor, poly);
            store_128(dst.as_mut_ptr().add(i), _mm_xor_si128(vd, p));
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn fused_row_scale_128(
    out: &mut [F128],
    img0: &[F128],
    img1: &[F128],
    alpha0: F128,
    alpha1: F128,
) {
    unsafe {
        debug_assert_eq!(out.len(), img0.len());
        debug_assert_eq!(out.len(), img1.len());
        let poly = poly_128();
        let a0 = from_u128(alpha0.bits());
        let a0x = _mm_xor_si128(a0, _mm_srli_si128::<8>(a0));
        let a1 = from_u128(alpha1.bits());
        let a1x = _mm_xor_si128(a1, _mm_srli_si128::<8>(a1));
        let a01 = _mm_xor_si128(a0, a1);
        for i in 0..out.len() {
            let v0 = load_128(img0.as_ptr().add(i));
            let v1 = load_128(img1.as_ptr().add(i));
            let v0x = _mm_xor_si128(v0, _mm_srli_si128::<8>(v0));
            let v1x = _mm_xor_si128(v1, _mm_srli_si128::<8>(v1));
            let lo = _mm_xor_si128(
                _mm_clmulepi64_si128::<0x00>(v0, a0),
                _mm_clmulepi64_si128::<0x00>(v1, a1),
            );
            let hi = _mm_xor_si128(
                _mm_clmulepi64_si128::<0x11>(v0, a0),
                _mm_clmulepi64_si128::<0x11>(v1, a1),
            );
            let mid = _mm_xor_si128(
                _mm_clmulepi64_si128::<0x00>(v0x, a0x),
                _mm_clmulepi64_si128::<0x00>(v1x, a1x),
            );
            let cross = _mm_xor_si128(mid, _mm_xor_si128(lo, hi));
            let coeff = _mm_xor_si128(reduce_cross_128(lo, cross, hi, poly), a01);
            let vo = load_128(out.as_ptr().add(i));
            store_128(out.as_mut_ptr().add(i), mul_vec_128(vo, coeff, poly));
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn batch_weights_slices_128(
    weights: &mut [F128],
    gamma: &[F128],
    rows: &[&[F128]],
) {
    unsafe {
        let poly = poly_128();
        let g0 = from_u128(gamma[0].bits());
        let g0x = _mm_xor_si128(g0, _mm_srli_si128::<8>(g0));
        let mut gs = [(_mm_setzero_si128(), _mm_setzero_si128()); 16];
        let nrows = rows.len();
        if nrows <= 16 {
            for r in 0..nrows {
                let v = from_u128(gamma[1 + r].bits());
                gs[r] = (v, _mm_xor_si128(v, _mm_srli_si128::<8>(v)));
            }
            for i in 0..weights.len() {
                let w = load_128(weights.as_ptr().add(i));
                let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
                let mut lo = _mm_clmulepi64_si128::<0x00>(w, g0);
                let mut hi = _mm_clmulepi64_si128::<0x11>(w, g0);
                let mut mid = _mm_clmulepi64_si128::<0x00>(wx, g0x);
                for r in 0..nrows {
                    let v = load_128(rows[r].as_ptr().add(i));
                    let vx = _mm_xor_si128(v, _mm_srli_si128::<8>(v));
                    lo = _mm_xor_si128(lo, _mm_clmulepi64_si128::<0x00>(v, gs[r].0));
                    hi = _mm_xor_si128(hi, _mm_clmulepi64_si128::<0x11>(v, gs[r].0));
                    mid = _mm_xor_si128(mid, _mm_clmulepi64_si128::<0x00>(vx, gs[r].1));
                }
                let cross = _mm_xor_si128(mid, _mm_xor_si128(lo, hi));
                store_128(
                    weights.as_mut_ptr().add(i),
                    reduce_cross_128(lo, cross, hi, poly),
                );
            }
        } else {
            for i in 0..weights.len() {
                let w = load_128(weights.as_ptr().add(i));
                let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
                let mut lo = _mm_clmulepi64_si128::<0x00>(w, g0);
                let mut hi = _mm_clmulepi64_si128::<0x11>(w, g0);
                let mut mid = _mm_clmulepi64_si128::<0x00>(wx, g0x);
                for r in 0..nrows {
                    let g = from_u128(gamma[1 + r].bits());
                    let gx = _mm_xor_si128(g, _mm_srli_si128::<8>(g));
                    let v = load_128(rows[r].as_ptr().add(i));
                    let vx = _mm_xor_si128(v, _mm_srli_si128::<8>(v));
                    lo = _mm_xor_si128(lo, _mm_clmulepi64_si128::<0x00>(v, g));
                    hi = _mm_xor_si128(hi, _mm_clmulepi64_si128::<0x11>(v, g));
                    mid = _mm_xor_si128(mid, _mm_clmulepi64_si128::<0x00>(vx, gx));
                }
                let cross = _mm_xor_si128(mid, _mm_xor_si128(lo, hi));
                store_128(
                    weights.as_mut_ptr().add(i),
                    reduce_cross_128(lo, cross, hi, poly),
                );
            }
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn batch_weights_128(weights: &mut [F128], gamma: &[F128], rows: &[Vec<F128>]) {
    unsafe {
        if rows.len() <= 16 {
            let mut slices: [&[F128]; 16] = [&[]; 16];
            for (dst, src) in slices.iter_mut().zip(rows) {
                *dst = src.as_slice();
            }
            batch_weights_slices_128(weights, gamma, &slices[..rows.len()]);
        } else {
            let slices: Vec<&[F128]> = rows.iter().map(Vec::as_slice).collect();
            batch_weights_slices_128(weights, gamma, &slices);
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn batch_interleaved_slices_128(
    weights: &mut [F128],
    gamma0: F128,
    factors: &[(&[F128], &[F128])],
    lanes: usize,
) {
    unsafe {
        let poly = poly_128();
        let g0 = from_u128(gamma0.bits());
        let g0x = _mm_xor_si128(g0, _mm_srli_si128::<8>(g0));
        for (i, chunk) in weights.chunks_exact_mut(lanes).enumerate() {
            for j in 0..lanes {
                let w = load_128(chunk.as_ptr().add(j));
                let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
                let mut lo = _mm_clmulepi64_si128::<0x00>(w, g0);
                let mut hi = _mm_clmulepi64_si128::<0x11>(w, g0);
                let mut mid = _mm_clmulepi64_si128::<0x00>(wx, g0x);
                for (outer, powers) in factors {
                    let o = load_128(outer.as_ptr().add(i));
                    let p = load_128(powers.as_ptr().add(j));
                    let ox = _mm_xor_si128(o, _mm_srli_si128::<8>(o));
                    let px = _mm_xor_si128(p, _mm_srli_si128::<8>(p));
                    lo = _mm_xor_si128(lo, _mm_clmulepi64_si128::<0x00>(o, p));
                    hi = _mm_xor_si128(hi, _mm_clmulepi64_si128::<0x11>(o, p));
                    mid = _mm_xor_si128(mid, _mm_clmulepi64_si128::<0x00>(ox, px));
                }
                let cross = _mm_xor_si128(mid, _mm_xor_si128(lo, hi));
                store_128(
                    chunk.as_mut_ptr().add(j),
                    reduce_cross_128(lo, cross, hi, poly),
                );
            }
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn batch_interleaved_128(
    weights: &mut [F128],
    gamma0: F128,
    factors: &[(Vec<F128>, Vec<F128>)],
    lanes: usize,
) {
    unsafe {
        if factors.len() <= 16 {
            let mut slices: [(&[F128], &[F128]); 16] = [(&[], &[]); 16];
            for (dst, (o, p)) in slices.iter_mut().zip(factors) {
                *dst = (o.as_slice(), p.as_slice());
            }
            batch_interleaved_slices_128(weights, gamma0, &slices[..factors.len()], lanes);
        } else {
            let slices: Vec<(&[F128], &[F128])> = factors
                .iter()
                .map(|(o, p)| (o.as_slice(), p.as_slice()))
                .collect();
            batch_interleaved_slices_128(weights, gamma0, &slices, lanes);
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn gkr_eval_block_128(
    low: &[F128],
    a0: &[F128],
    a1: &[F128],
    b0: &[F128],
    b1: &[F128],
    send_one: bool,
) -> [F128; 2] {
    unsafe {
        let poly = poly_128();
        let mut e_lo = _mm_setzero_si128();
        let mut e_m = _mm_setzero_si128();
        let mut e_hi = _mm_setzero_si128();
        let mut q_lo = _mm_setzero_si128();
        let mut q_m = _mm_setzero_si128();
        let mut q_hi = _mm_setzero_si128();
        for i in 0..low.len() {
            let w = load_128(low.as_ptr().add(i));
            let va0 = load_128(a0.as_ptr().add(i));
            let va1 = load_128(a1.as_ptr().add(i));
            let vb0 = load_128(b0.as_ptr().add(i));
            let vb1 = load_128(b1.as_ptr().add(i));
            let (va, vb) = if send_one { (va1, vb1) } else { (va0, vb0) };
            let ep = mul_vec_128(va, vb, poly);
            let qp = mul_vec_128(_mm_xor_si128(va0, va1), _mm_xor_si128(vb0, vb1), poly);
            e_lo = _mm_xor_si128(e_lo, _mm_clmulepi64_si128::<0x00>(w, ep));
            e_hi = _mm_xor_si128(e_hi, _mm_clmulepi64_si128::<0x11>(w, ep));
            q_lo = _mm_xor_si128(q_lo, _mm_clmulepi64_si128::<0x00>(w, qp));
            q_hi = _mm_xor_si128(q_hi, _mm_clmulepi64_si128::<0x11>(w, qp));
            {
                let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
                let epx = _mm_xor_si128(ep, _mm_srli_si128::<8>(ep));
                let qpx = _mm_xor_si128(qp, _mm_srli_si128::<8>(qp));
                e_m = _mm_xor_si128(e_m, _mm_clmulepi64_si128::<0x00>(wx, epx));
                q_m = _mm_xor_si128(q_m, _mm_clmulepi64_si128::<0x00>(wx, qpx));
            }
        }
        let e_cross = { _mm_xor_si128(e_m, _mm_xor_si128(e_lo, e_hi)) };
        let q_cross = { _mm_xor_si128(q_m, _mm_xor_si128(q_lo, q_hi)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(e_lo, e_cross, e_hi, poly))),
            F128::from_bits(to_u128(reduce_cross_128(q_lo, q_cross, q_hi, poly))),
        ]
    }
}

#[allow(clippy::too_many_arguments)]
#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn gkr_fold_round_block_128(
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
    unsafe {
        let poly = poly_128();
        let vx = from_u128(challenge.bits());
        let vx_xor = _mm_xor_si128(vx, _mm_srli_si128::<8>(vx));
        let mut e_lo = _mm_setzero_si128();
        let mut e_m = _mm_setzero_si128();
        let mut e_hi = _mm_setzero_si128();
        let mut q_lo = _mm_setzero_si128();
        let mut q_m = _mm_setzero_si128();
        let mut q_hi = _mm_setzero_si128();
        let interp = |lo: __m128i, hi: __m128i| -> __m128i {
            _mm_xor_si128(lo, mul_const_128(_mm_xor_si128(lo, hi), vx, vx_xor, poly))
        };
        for i in 0..low.len() {
            let va0 = interp(load_128(a0.as_ptr().add(i)), load_128(a2.as_ptr().add(i)));
            let va1 = interp(load_128(a1.as_ptr().add(i)), load_128(a3.as_ptr().add(i)));
            let vb0 = interp(load_128(b0.as_ptr().add(i)), load_128(b2.as_ptr().add(i)));
            let vb1 = interp(load_128(b1.as_ptr().add(i)), load_128(b3.as_ptr().add(i)));
            store_128(a0.as_mut_ptr().add(i), va0);
            store_128(a1.as_mut_ptr().add(i), va1);
            store_128(b0.as_mut_ptr().add(i), vb0);
            store_128(b1.as_mut_ptr().add(i), vb1);

            let w = load_128(low.as_ptr().add(i));
            let (va, vb) = if send_one { (va1, vb1) } else { (va0, vb0) };
            let ep = mul_vec_128(va, vb, poly);
            let qp = mul_vec_128(_mm_xor_si128(va0, va1), _mm_xor_si128(vb0, vb1), poly);
            e_lo = _mm_xor_si128(e_lo, _mm_clmulepi64_si128::<0x00>(w, ep));
            e_hi = _mm_xor_si128(e_hi, _mm_clmulepi64_si128::<0x11>(w, ep));
            q_lo = _mm_xor_si128(q_lo, _mm_clmulepi64_si128::<0x00>(w, qp));
            q_hi = _mm_xor_si128(q_hi, _mm_clmulepi64_si128::<0x11>(w, qp));
            {
                let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
                let epx = _mm_xor_si128(ep, _mm_srli_si128::<8>(ep));
                let qpx = _mm_xor_si128(qp, _mm_srli_si128::<8>(qp));
                e_m = _mm_xor_si128(e_m, _mm_clmulepi64_si128::<0x00>(wx, epx));
                q_m = _mm_xor_si128(q_m, _mm_clmulepi64_si128::<0x00>(wx, qpx));
            }
        }
        let e_cross = { _mm_xor_si128(e_m, _mm_xor_si128(e_lo, e_hi)) };
        let q_cross = { _mm_xor_si128(q_m, _mm_xor_si128(q_lo, q_hi)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(e_lo, e_cross, e_hi, poly))),
            F128::from_bits(to_u128(reduce_cross_128(q_lo, q_cross, q_hi, poly))),
        ]
    }
}

/// 128-bit butterfly stage helpers for `evaluate_coset`.
#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn coset_two_stage_128(
    block: &mut [F128],
    high: F128,
    low_left: F128,
    low_right: F128,
    poly: __m128i,
) {
    unsafe {
        let n = block.len() / 4;
        let vh = from_u128(high.bits());
        let vh_x = _mm_xor_si128(vh, _mm_srli_si128::<8>(vh));
        let vll = from_u128(low_left.bits());
        let vll_x = _mm_xor_si128(vll, _mm_srli_si128::<8>(vll));
        let vlr = from_u128(low_right.bits());
        let vlr_x = _mm_xor_si128(vlr, _mm_srli_si128::<8>(vlr));
        let ptr = block.as_mut_ptr();
        for k in 0..n {
            let a = load_128(ptr.add(k));
            let b = load_128(ptr.add(n + k));
            let c = load_128(ptr.add(2 * n + k));
            let d = load_128(ptr.add(3 * n + k));
            let upper_a = _mm_xor_si128(a, mul_const_128(c, vh, vh_x, poly));
            let upper_b = _mm_xor_si128(b, mul_const_128(d, vh, vh_x, poly));
            let upper_c = _mm_xor_si128(upper_a, c);
            let upper_d = _mm_xor_si128(upper_b, d);
            let out_a = _mm_xor_si128(upper_a, mul_const_128(upper_b, vll, vll_x, poly));
            let out_b = _mm_xor_si128(out_a, upper_b);
            let out_c = _mm_xor_si128(upper_c, mul_const_128(upper_d, vlr, vlr_x, poly));
            let out_d = _mm_xor_si128(out_c, upper_d);
            store_128(ptr.add(k), out_a);
            store_128(ptr.add(n + k), out_b);
            store_128(ptr.add(2 * n + k), out_c);
            store_128(ptr.add(3 * n + k), out_d);
        }
    }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn coset_one_stage_128(block: &mut [F128], twiddle: F128, poly: __m128i) {
    unsafe {
        let half = block.len() / 2;
        let vt = from_u128(twiddle.bits());
        let vt_x = _mm_xor_si128(vt, _mm_srli_si128::<8>(vt));
        let ptr = block.as_mut_ptr();
        for k in 0..half {
            let a = load_128(ptr.add(k));
            let b = load_128(ptr.add(half + k));
            let out_a = _mm_xor_si128(a, mul_const_128(b, vt, vt_x, poly));
            let out_b = _mm_xor_si128(b, out_a);
            store_128(ptr.add(k), out_a);
            store_128(ptr.add(half + k), out_b);
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn evaluate_coset_128(
    values: &mut [F128],
    lanes: usize,
    shifts: &[F128],
    twiddles: &[Vec<F128>],
) {
    unsafe {
        const L1_BLOCK_ELEMS: usize = 2048; // 32 KiB fits comfortably inside 48 KiB L1D
        let poly = poly_128();
        let mut stage = twiddles.len();
        while stage > 0 {
            let i = stage - 1;
            let block_width = lanes << (i + 1);
            if block_width <= L1_BLOCK_ELEMS && stage >= 2 {
                // Depth-first within each L1-resident chunk.
                for (chunk_k, chunk) in values.chunks_exact_mut(block_width).enumerate() {
                    let s0 = i;
                    let mut st = stage;
                    while st > 0 {
                        let si = st - 1;
                        let sw = lanes << (si + 1);
                        let shift_bits = s0 - si;
                        if st >= 2 {
                            let sj = si - 1;
                            for (lk, sub) in chunk.chunks_exact_mut(sw).enumerate() {
                                let gk = (chunk_k << shift_bits) + lk;
                                coset_two_stage_128(
                                    sub,
                                    twiddles[si][gk] + shifts[si],
                                    twiddles[sj][2 * gk] + shifts[sj],
                                    twiddles[sj][2 * gk + 1] + shifts[sj],
                                    poly,
                                );
                            }
                            st -= 2;
                        } else {
                            for (lk, sub) in chunk.chunks_exact_mut(sw).enumerate() {
                                let gk = (chunk_k << shift_bits) + lk;
                                coset_one_stage_128(sub, twiddles[si][gk] + shifts[si], poly);
                            }
                            st -= 1;
                        }
                    }
                }
                return;
            }
            if stage >= 2 {
                let j = i - 1;
                for (k, block) in values.chunks_exact_mut(block_width).enumerate() {
                    coset_two_stage_128(
                        block,
                        twiddles[i][k] + shifts[i],
                        twiddles[j][2 * k] + shifts[j],
                        twiddles[j][2 * k + 1] + shifts[j],
                        poly,
                    );
                }
                stage -= 2;
            } else {
                for (block, &twiddle) in values.chunks_exact_mut(block_width).zip(&twiddles[i]) {
                    coset_one_stage_128(block, twiddle + shifts[i], poly);
                }
                stage -= 1;
            }
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn evaluate_rows_128(
    coefficients: &[F128],
    weights: &[F128],
    lanes: usize,
    output: &mut [F128],
) {
    unsafe {
        let poly = poly_128();
        let mut lane_base = 0;
        while lane_base < lanes {
            let tile = (lanes - lane_base).min(4);
            let mut lo = [_mm_setzero_si128(); 4];
            let mut mid = [_mm_setzero_si128(); 4];
            let mut hi = [_mm_setzero_si128(); 4];
            for (row_idx, &weight) in weights.iter().enumerate() {
                let w = from_u128(weight.bits());
                let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
                let row_ptr = coefficients.as_ptr().add(row_idx * lanes + lane_base);
                for l in 0..tile {
                    let v = load_128(row_ptr.add(l));
                    let vx = _mm_xor_si128(v, _mm_srli_si128::<8>(v));
                    lo[l] = _mm_xor_si128(lo[l], _mm_clmulepi64_si128::<0x00>(v, w));
                    hi[l] = _mm_xor_si128(hi[l], _mm_clmulepi64_si128::<0x11>(v, w));
                    mid[l] = _mm_xor_si128(mid[l], _mm_clmulepi64_si128::<0x00>(vx, wx));
                }
            }
            for l in 0..tile {
                let cross = _mm_xor_si128(mid[l], _mm_xor_si128(lo[l], hi[l]));
                store_128(
                    output.as_mut_ptr().add(lane_base + l),
                    reduce_cross_128(lo[l], cross, hi[l], poly),
                );
            }
            lane_base += tile;
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn word_images_batch_128(
    rows: &[Vec<F128>; 6],
    exponents: &[u64],
    out: &mut [F128],
) {
    unsafe {
        const WINDOW: usize = 11;
        const MASK: u64 = (1 << WINDOW) - 1;
        let poly = poly_128();
        let r0 = rows[0].as_ptr();
        let r1 = rows[1].as_ptr();
        let r2 = rows[2].as_ptr();
        let r3 = rows[3].as_ptr();
        let r4 = rows[4].as_ptr();
        let r5 = rows[5].as_ptr();
        for (i, &exp) in exponents.iter().enumerate() {
            let a = load_128(r0.add((exp & MASK) as usize));
            let b = load_128(r1.add(((exp >> WINDOW) & MASK) as usize));
            let c = load_128(r2.add(((exp >> (2 * WINDOW)) & MASK) as usize));
            let d = load_128(r3.add(((exp >> (3 * WINDOW)) & MASK) as usize));
            let e = load_128(r4.add(((exp >> (4 * WINDOW)) & MASK) as usize));
            let f = load_128(r5.add(((exp >> (5 * WINDOW)) & MASK) as usize));
            let ab = mul_vec_128(a, b, poly);
            let cd = mul_vec_128(c, d, poly);
            let ef = mul_vec_128(e, f, poly);
            let abcd = mul_vec_128(ab, cd, poly);
            store_128(out.as_mut_ptr().add(i), mul_vec_128(abcd, ef, poly));
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn ring_switch_packed_round_128(
    words: &[u64],
    weights: &[F128],
    lookup: &[F128; 256],
    width: usize,
) -> [F128; 2] {
    unsafe {
        let mut e_lo = _mm_setzero_si128();
        let mut e_m = _mm_setzero_si128();
        let mut e_hi = _mm_setzero_si128();
        let mut q_lo = _mm_setzero_si128();
        let mut q_m = _mm_setzero_si128();
        let mut q_hi = _mm_setzero_si128();
        let per_word = 64 / width;
        let lptr = lookup.as_ptr();
        for (&word, wchunk) in words.iter().zip(weights.chunks_exact(per_word)) {
            let mut bits = word;
            let wptr = wchunk.as_ptr();
            for p in 0..per_word / 2 {
                let a0 = load_128(lptr.add(usize::from(bits as u8)));
                let a1 = load_128(lptr.add(usize::from((bits >> width) as u8)));
                let w0 = load_128(wptr.add(2 * p));
                let w1 = load_128(wptr.add(2 * p + 1));
                let da = _mm_xor_si128(a0, a1);
                let dw = _mm_xor_si128(w0, w1);
                e_lo = _mm_xor_si128(e_lo, _mm_clmulepi64_si128::<0x00>(a0, w0));
                e_hi = _mm_xor_si128(e_hi, _mm_clmulepi64_si128::<0x11>(a0, w0));
                q_lo = _mm_xor_si128(q_lo, _mm_clmulepi64_si128::<0x00>(da, dw));
                q_hi = _mm_xor_si128(q_hi, _mm_clmulepi64_si128::<0x11>(da, dw));
                {
                    let a0x = _mm_xor_si128(a0, _mm_srli_si128::<8>(a0));
                    let w0x = _mm_xor_si128(w0, _mm_srli_si128::<8>(w0));
                    let dax = _mm_xor_si128(da, _mm_srli_si128::<8>(da));
                    let dwx = _mm_xor_si128(dw, _mm_srli_si128::<8>(dw));
                    e_m = _mm_xor_si128(e_m, _mm_clmulepi64_si128::<0x00>(a0x, w0x));
                    q_m = _mm_xor_si128(q_m, _mm_clmulepi64_si128::<0x00>(dax, dwx));
                }
                bits >>= 2 * width;
            }
        }
        let poly = poly_128();
        let ec = { _mm_xor_si128(e_m, _mm_xor_si128(e_lo, e_hi)) };
        let qc = { _mm_xor_si128(q_m, _mm_xor_si128(q_lo, q_hi)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(e_lo, ec, e_hi, poly))),
            F128::from_bits(to_u128(reduce_cross_128(q_lo, qc, q_hi, poly))),
        ]
    }
}

/// Fused `bind(weights, x)` + `packed_round(words, weights, lookup, width)` in one pass!
#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn ring_switch_bind_and_packed_round_128(
    words: &[u64],
    weights: &mut [F128],
    x: F128,
    lookup: &[F128; 256],
    width: usize,
) -> [F128; 2] {
    unsafe {
        let poly = poly_128();
        let vx = from_u128(x.bits());
        let vx_xor = _mm_xor_si128(vx, _mm_srli_si128::<8>(vx));
        let mut e_lo = _mm_setzero_si128();
        let mut e_m = _mm_setzero_si128();
        let mut e_hi = _mm_setzero_si128();
        let mut q_lo = _mm_setzero_si128();
        let mut q_m = _mm_setzero_si128();
        let mut q_hi = _mm_setzero_si128();
        let per_word = 64 / width; // bound weights per word
        let lptr = lookup.as_ptr();
        let wptr = weights.as_mut_ptr();
        let interp = |lo: __m128i, hi: __m128i| -> __m128i {
            _mm_xor_si128(lo, mul_const_128(_mm_xor_si128(lo, hi), vx, vx_xor, poly))
        };
        let mut out_idx = 0usize;
        for &word in words {
            let mut bits = word;
            for _ in 0..per_word / 2 {
                let in_idx = 2 * out_idx;
                let w0 = interp(load_128(wptr.add(in_idx)), load_128(wptr.add(in_idx + 1)));
                let w1 = interp(
                    load_128(wptr.add(in_idx + 2)),
                    load_128(wptr.add(in_idx + 3)),
                );
                store_128(wptr.add(out_idx), w0);
                store_128(wptr.add(out_idx + 1), w1);
                out_idx += 2;

                let a0 = load_128(lptr.add(usize::from(bits as u8)));
                let a1 = load_128(lptr.add(usize::from((bits >> width) as u8)));
                let da = _mm_xor_si128(a0, a1);
                let dw = _mm_xor_si128(w0, w1);
                e_lo = _mm_xor_si128(e_lo, _mm_clmulepi64_si128::<0x00>(a0, w0));
                e_hi = _mm_xor_si128(e_hi, _mm_clmulepi64_si128::<0x11>(a0, w0));
                q_lo = _mm_xor_si128(q_lo, _mm_clmulepi64_si128::<0x00>(da, dw));
                q_hi = _mm_xor_si128(q_hi, _mm_clmulepi64_si128::<0x11>(da, dw));
                {
                    let a0x = _mm_xor_si128(a0, _mm_srli_si128::<8>(a0));
                    let w0x = _mm_xor_si128(w0, _mm_srli_si128::<8>(w0));
                    let dax = _mm_xor_si128(da, _mm_srli_si128::<8>(da));
                    let dwx = _mm_xor_si128(dw, _mm_srli_si128::<8>(dw));
                    e_m = _mm_xor_si128(e_m, _mm_clmulepi64_si128::<0x00>(a0x, w0x));
                    q_m = _mm_xor_si128(q_m, _mm_clmulepi64_si128::<0x00>(dax, dwx));
                }
                bits >>= 2 * width;
            }
        }
        let ec = { _mm_xor_si128(e_m, _mm_xor_si128(e_lo, e_hi)) };
        let qc = { _mm_xor_si128(q_m, _mm_xor_si128(q_lo, q_hi)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(e_lo, ec, e_hi, poly))),
            F128::from_bits(to_u128(reduce_cross_128(q_lo, qc, q_hi, poly))),
        ]
    }
}

/// Fused 2-fold GKR `CrossSums` row update (25% fewer muls, 50% fewer reductions!).
#[allow(clippy::too_many_arguments)]
#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn gkr_cross_sums_2fold_128(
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
        let poly = poly_128();
        let sc0 = from_u128(scale0.bits());
        let sc0x = _mm_xor_si128(sc0, _mm_srli_si128::<8>(sc0));
        let sc1 = from_u128(scale1.bits());
        let sc1x = _mm_xor_si128(sc1, _mm_srli_si128::<8>(sc1));

        let mut r0s = [_mm_setzero_si128(); 8];
        let mut r0x = [_mm_setzero_si128(); 8];
        let mut r1s = [_mm_setzero_si128(); 8];
        let mut r1x = [_mm_setzero_si128(); 8];
        for j in 0..8 {
            let v0 = load_128(right0.as_ptr().add(j));
            let v1 = load_128(right1.as_ptr().add(j));
            r0s[j] = v0;
            r0x[j] = _mm_xor_si128(v0, _mm_srli_si128::<8>(v0));
            r1s[j] = v1;
            r1x[j] = _mm_xor_si128(v1, _mm_srli_si128::<8>(v1));
            let rs = load_128(right_sums.as_ptr().add(j));
            let rsx = _mm_xor_si128(rs, _mm_srli_si128::<8>(rs));
            let sr = _mm_xor_si128(
                mul_const_128(v0, sc0, sc0x, poly),
                mul_const_128(v1, sc1, sc1x, poly),
            );
            let srx = _mm_xor_si128(sr, _mm_srli_si128::<8>(sr));
            acc_right[j].raw_mut()[0] ^= to_u128(_mm_clmulepi64_si128::<0x00>(sr, rs));
            acc_right[j].raw_mut()[1] ^= to_u128(_mm_clmulepi64_si128::<0x00>(srx, rsx));
            acc_right[j].raw_mut()[2] ^= to_u128(_mm_clmulepi64_si128::<0x11>(sr, rs));
        }

        for i in 0..8 {
            let l0 = load_128(left0.as_ptr().add(i));
            let l0x = _mm_xor_si128(l0, _mm_srli_si128::<8>(l0));
            let l1 = load_128(left1.as_ptr().add(i));
            let l1x = _mm_xor_si128(l1, _mm_srli_si128::<8>(l1));
            let lsum_val = _mm_xor_si128(l0, l1);
            let lsum_valx = _mm_xor_si128(lsum_val, _mm_srli_si128::<8>(lsum_val));
            let ls = load_128(left_sums.as_ptr().add(i));
            let lsx = _mm_xor_si128(ls, _mm_srli_si128::<8>(ls));
            acc_left[i].raw_mut()[0] ^= to_u128(_mm_clmulepi64_si128::<0x00>(lsum_val, ls));
            acc_left[i].raw_mut()[1] ^= to_u128(_mm_clmulepi64_si128::<0x00>(lsum_valx, lsx));
            acc_left[i].raw_mut()[2] ^= to_u128(_mm_clmulepi64_si128::<0x11>(lsum_val, ls));

            for j in 0..8 {
                // coeff = reduce(l0*r0 + l1*r1) (1 reduction for both folds!)
                let clo = _mm_xor_si128(
                    _mm_clmulepi64_si128::<0x00>(l0, r0s[j]),
                    _mm_clmulepi64_si128::<0x00>(l1, r1s[j]),
                );
                let chi = _mm_xor_si128(
                    _mm_clmulepi64_si128::<0x11>(l0, r0s[j]),
                    _mm_clmulepi64_si128::<0x11>(l1, r1s[j]),
                );
                let cmid = _mm_xor_si128(
                    _mm_clmulepi64_si128::<0x00>(l0x, r0x[j]),
                    _mm_clmulepi64_si128::<0x00>(l1x, r1x[j]),
                );
                let ccross = _mm_xor_si128(cmid, _mm_xor_si128(clo, chi));
                let coeff = reduce_cross_128(clo, ccross, chi, poly);
                let coeffx = _mm_xor_si128(coeff, _mm_srli_si128::<8>(coeff));
                let inter = load_128(intersections[i].as_ptr().add(j));
                let interx = _mm_xor_si128(inter, _mm_srli_si128::<8>(inter));
                acc_cross[i][j].raw_mut()[0] ^= to_u128(_mm_clmulepi64_si128::<0x00>(coeff, inter));
                acc_cross[i][j].raw_mut()[1] ^=
                    to_u128(_mm_clmulepi64_si128::<0x00>(coeffx, interx));
                acc_cross[i][j].raw_mut()[2] ^= to_u128(_mm_clmulepi64_si128::<0x11>(coeff, inter));
            }
        }
    }
}

/// Fused strip update for `BinaryEvaluation::evaluate_blocks`:
/// accumulates `left_sum += p_w[k] * left_v[k]` and
/// `right_sum += (p_w[k] * g_w[k]) * right_v[k]` for `k in 0..len`.
#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn eval_blocks_product_strip_128(
    left_acc: &mut [u128; 3],
    right_acc: &mut [u128; 3],
    p_w: &[F128],
    g_w: &[F128],
    left_v: &[F128],
    right_v: &[F128],
) {
    unsafe {
        let len = p_w.len();
        let poly = poly_128();
        let mut l_lo = _mm_setzero_si128();
        let mut l_m = _mm_setzero_si128();
        let mut l_hi = _mm_setzero_si128();
        let mut r_lo = _mm_setzero_si128();
        let mut r_m = _mm_setzero_si128();
        let mut r_hi = _mm_setzero_si128();
        for i in 0..len {
            let pw = load_128(p_w.as_ptr().add(i));
            let gw = load_128(g_w.as_ptr().add(i));
            let lv = load_128(left_v.as_ptr().add(i));
            let rv = load_128(right_v.as_ptr().add(i));
            let pg = mul_vec_128(pw, gw, poly);

            l_lo = _mm_xor_si128(l_lo, _mm_clmulepi64_si128::<0x00>(pw, lv));
            l_hi = _mm_xor_si128(l_hi, _mm_clmulepi64_si128::<0x11>(pw, lv));
            r_lo = _mm_xor_si128(r_lo, _mm_clmulepi64_si128::<0x00>(pg, rv));
            r_hi = _mm_xor_si128(r_hi, _mm_clmulepi64_si128::<0x11>(pg, rv));
            {
                let pwx = _mm_xor_si128(pw, _mm_srli_si128::<8>(pw));
                let lvx = _mm_xor_si128(lv, _mm_srli_si128::<8>(lv));
                let pgx = _mm_xor_si128(pg, _mm_srli_si128::<8>(pg));
                let rvx = _mm_xor_si128(rv, _mm_srli_si128::<8>(rv));
                l_m = _mm_xor_si128(l_m, _mm_clmulepi64_si128::<0x00>(pwx, lvx));
                r_m = _mm_xor_si128(r_m, _mm_clmulepi64_si128::<0x00>(pgx, rvx));
            }
        }

        left_acc[0] ^= to_u128(l_lo);
        left_acc[1] ^= to_u128(l_m);
        left_acc[2] ^= to_u128(l_hi);
        right_acc[0] ^= to_u128(r_lo);
        right_acc[1] ^= to_u128(r_m);
        right_acc[2] ^= to_u128(r_hi);
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn triple_products_4_128(
    g_lo: [F128; 4],
    g_hi: F128,
    l_lo: [F128; 4],
    l_hi: F128,
) -> ([F128; 4], [F128; 4], [F128; 4]) {
    unsafe {
        let poly = poly_128();
        let vgh = from_u128(g_hi.bits());
        let vghx = _mm_xor_si128(vgh, _mm_srli_si128::<8>(vgh));
        let vlh = from_u128(l_hi.bits());
        let vlhx = _mm_xor_si128(vlh, _mm_srli_si128::<8>(vlh));
        let mut gs = [F128::ZERO; 4];
        let mut ls = [F128::ZERO; 4];
        let mut rs = [F128::ZERO; 4];
        for k in 0..4 {
            let g = mul_const_128(load_128(g_lo.as_ptr().add(k)), vgh, vghx, poly);
            let l = mul_const_128(load_128(l_lo.as_ptr().add(k)), vlh, vlhx, poly);
            let r = mul_vec_128(g, l, poly);
            store_128(gs.as_mut_ptr().add(k), g);
            store_128(ls.as_mut_ptr().add(k), l);
            store_128(rs.as_mut_ptr().add(k), r);
        }
        (gs, ls, rs)
    }
}

// ============================================================================
// 256-bit VEX AVX2 + VPCLMULQDQ helpers (STRICTLY ZERO AVX-512!)
// ============================================================================

#[inline]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn load_256(p: *const F128) -> __m256i {
    unsafe { _mm256_loadu_si256(p.cast::<__m256i>()) }
}

#[inline]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn store_256(p: *mut F128, v: __m256i) {
    unsafe { _mm256_storeu_si256(p.cast::<__m256i>(), v) }
}

#[inline]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn broadcast_256(v: F128) -> __m256i {
    unsafe { _mm256_broadcastsi128_si256(from_u128(v.bits())) }
}

#[inline]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn poly_256() -> __m256i {
    unsafe { _mm256_set_epi64x(0, 0x87, 0, 0x87) }
}

#[inline]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn fold_256_to_128(v: __m256i) -> __m128i {
    unsafe { _mm_xor_si128(_mm256_castsi256_si128(v), _mm256_extracti128_si256::<1>(v)) }
}

#[inline]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn reduce_cross_256(lo: __m256i, cross: __m256i, hi: __m256i, poly: __m256i) -> __m256i {
    unsafe {
        {
            let upper = _mm256_clmulepi64_epi128::<0x01>(hi, poly);
            let mid2 = _mm256_xor_si256(cross, upper);
            let spill = _mm256_xor_si256(hi, _mm256_srli_si256::<8>(mid2));
            let lower = _mm256_clmulepi64_epi128::<0x00>(spill, poly);
            _mm256_xor_si256(_mm256_xor_si256(lo, lower), _mm256_slli_si256::<8>(mid2))
        }
    }
}

#[inline]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn mul_vec_256(a: __m256i, b: __m256i, poly: __m256i) -> __m256i {
    unsafe {
        let lo = _mm256_clmulepi64_epi128::<0x00>(a, b);
        let hi = _mm256_clmulepi64_epi128::<0x11>(a, b);
        let cross = {
            let ax = _mm256_xor_si256(a, _mm256_srli_si256::<8>(a));
            let bx = _mm256_xor_si256(b, _mm256_srli_si256::<8>(b));
            let mid = _mm256_clmulepi64_epi128::<0x00>(ax, bx);
            _mm256_xor_si256(mid, _mm256_xor_si256(lo, hi))
        };
        reduce_cross_256(lo, cross, hi, poly)
    }
}

#[inline]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn mul_const_256(a: __m256i, b: __m256i, b_xor: __m256i, poly: __m256i) -> __m256i {
    unsafe {
        let lo = _mm256_clmulepi64_epi128::<0x00>(a, b);
        let hi = _mm256_clmulepi64_epi128::<0x11>(a, b);
        let ax = _mm256_xor_si256(a, _mm256_srli_si256::<8>(a));
        let mid = _mm256_clmulepi64_epi128::<0x00>(ax, b_xor);
        let cross = _mm256_xor_si256(mid, _mm256_xor_si256(lo, hi));
        reduce_cross_256(lo, cross, hi, poly)
    }
}

#[inline]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn square_vec_256(a: __m256i, poly: __m256i) -> __m256i {
    unsafe {
        let lo = _mm256_clmulepi64_epi128::<0x00>(a, a);
        let hi = _mm256_clmulepi64_epi128::<0x11>(a, a);
        {
            let upper = _mm256_clmulepi64_epi128::<0x01>(hi, poly);
            let spill = _mm256_xor_si256(hi, _mm256_srli_si256::<8>(upper));
            let lower = _mm256_clmulepi64_epi128::<0x00>(spill, poly);
            _mm256_xor_si256(_mm256_xor_si256(lo, lower), _mm256_slli_si256::<8>(upper))
        }
    }
}

// ============================================================================
// Public 256-bit VEX AVX2+VPCLMULQDQ entrypoints
// ============================================================================

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn independent_products_256<const N: usize>(
    a: [F128; N],
    b: [F128; N],
) -> [F128; N] {
    unsafe {
        let poly = poly_256();
        let mut out = [F128::ZERO; N];
        let mut i = 0;
        while i + 2 <= N {
            let va = load_256(a.as_ptr().add(i));
            let vb = load_256(b.as_ptr().add(i));
            store_256(out.as_mut_ptr().add(i), mul_vec_256(va, vb, poly));
            i += 2;
        }
        if i < N {
            let poly128 = _mm256_castsi256_si128(poly);
            let va = load_128(a.as_ptr().add(i));
            let vb = load_128(b.as_ptr().add(i));
            store_128(out.as_mut_ptr().add(i), mul_vec_128(va, vb, poly128));
        }
        out
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn add_pairs_256(acc: &mut [u128; 3], a: &[F128], b: &[F128]) {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        let len = a.len();
        let pa = a.as_ptr();
        let pb = b.as_ptr();
        let mut lo0 = _mm256_setzero_si256();
        let mut m0 = _mm256_setzero_si256();
        let mut hi0 = _mm256_setzero_si256();
        let mut lo1 = _mm256_setzero_si256();
        let mut m1 = _mm256_setzero_si256();
        let mut hi1 = _mm256_setzero_si256();
        let mut i = 0;

        {
            // 2x YMM = 4 F128 products per iteration (1 cache line per input).
            while i + 4 <= len {
                let va0 = load_256(pa.add(i));
                let vb0 = load_256(pb.add(i));
                let va1 = load_256(pa.add(i + 2));
                let vb1 = load_256(pb.add(i + 2));
                lo0 = _mm256_xor_si256(lo0, _mm256_clmulepi64_epi128::<0x00>(va0, vb0));
                hi0 = _mm256_xor_si256(hi0, _mm256_clmulepi64_epi128::<0x11>(va0, vb0));
                lo1 = _mm256_xor_si256(lo1, _mm256_clmulepi64_epi128::<0x00>(va1, vb1));
                hi1 = _mm256_xor_si256(hi1, _mm256_clmulepi64_epi128::<0x11>(va1, vb1));
                {
                    let ax0 = _mm256_xor_si256(va0, _mm256_srli_si256::<8>(va0));
                    let bx0 = _mm256_xor_si256(vb0, _mm256_srli_si256::<8>(vb0));
                    m0 = _mm256_xor_si256(m0, _mm256_clmulepi64_epi128::<0x00>(ax0, bx0));
                    let ax1 = _mm256_xor_si256(va1, _mm256_srli_si256::<8>(va1));
                    let bx1 = _mm256_xor_si256(vb1, _mm256_srli_si256::<8>(vb1));
                    m1 = _mm256_xor_si256(m1, _mm256_clmulepi64_epi128::<0x00>(ax1, bx1));
                }
                i += 4;
            }
        }
        while i + 2 <= len {
            let va = load_256(pa.add(i));
            let vb = load_256(pb.add(i));
            lo0 = _mm256_xor_si256(lo0, _mm256_clmulepi64_epi128::<0x00>(va, vb));
            hi0 = _mm256_xor_si256(hi0, _mm256_clmulepi64_epi128::<0x11>(va, vb));
            {
                let ax = _mm256_xor_si256(va, _mm256_srli_si256::<8>(va));
                let bx = _mm256_xor_si256(vb, _mm256_srli_si256::<8>(vb));
                m0 = _mm256_xor_si256(m0, _mm256_clmulepi64_epi128::<0x00>(ax, bx));
            }
            i += 2;
        }

        let mut lo = fold_256_to_128(_mm256_xor_si256(lo0, lo1));
        let mut mid = fold_256_to_128(_mm256_xor_si256(m0, m1));
        let mut hi = fold_256_to_128(_mm256_xor_si256(hi0, hi1));

        if i < len {
            let va = load_128(pa.add(i));
            let vb = load_128(pb.add(i));
            lo = _mm_xor_si128(lo, _mm_clmulepi64_si128::<0x00>(va, vb));
            hi = _mm_xor_si128(hi, _mm_clmulepi64_si128::<0x11>(va, vb));
            {
                let ax = _mm_xor_si128(va, _mm_srli_si128::<8>(va));
                let bx = _mm_xor_si128(vb, _mm_srli_si128::<8>(vb));
                mid = _mm_xor_si128(mid, _mm_clmulepi64_si128::<0x00>(ax, bx));
            }
        }

        acc[0] ^= to_u128(lo);
        acc[1] ^= to_u128(mid);
        acc[2] ^= to_u128(hi);
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn mul_slices_256(a: &[F128], b: &[F128], out: &mut [F128]) {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        debug_assert_eq!(a.len(), out.len());
        let poly = poly_256();
        let len = a.len();
        let mut i = 0;
        while i + 4 <= len {
            let va0 = load_256(a.as_ptr().add(i));
            let vb0 = load_256(b.as_ptr().add(i));
            let va1 = load_256(a.as_ptr().add(i + 2));
            let vb1 = load_256(b.as_ptr().add(i + 2));
            store_256(out.as_mut_ptr().add(i), mul_vec_256(va0, vb0, poly));
            store_256(out.as_mut_ptr().add(i + 2), mul_vec_256(va1, vb1, poly));
            i += 4;
        }
        while i + 2 <= len {
            let va = load_256(a.as_ptr().add(i));
            let vb = load_256(b.as_ptr().add(i));
            store_256(out.as_mut_ptr().add(i), mul_vec_256(va, vb, poly));
            i += 2;
        }
        if i < len {
            let poly128 = _mm256_castsi256_si128(poly);
            let va = load_128(a.as_ptr().add(i));
            let vb = load_128(b.as_ptr().add(i));
            store_128(out.as_mut_ptr().add(i), mul_vec_128(va, vb, poly128));
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn mul_assign_slice_256(a: &mut [F128], b: &[F128]) {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        let poly = poly_256();
        let len = a.len();
        let mut i = 0;
        while i + 4 <= len {
            let va0 = load_256(a.as_ptr().add(i));
            let vb0 = load_256(b.as_ptr().add(i));
            let va1 = load_256(a.as_ptr().add(i + 2));
            let vb1 = load_256(b.as_ptr().add(i + 2));
            store_256(a.as_mut_ptr().add(i), mul_vec_256(va0, vb0, poly));
            store_256(a.as_mut_ptr().add(i + 2), mul_vec_256(va1, vb1, poly));
            i += 4;
        }
        while i + 2 <= len {
            let va = load_256(a.as_ptr().add(i));
            let vb = load_256(b.as_ptr().add(i));
            store_256(a.as_mut_ptr().add(i), mul_vec_256(va, vb, poly));
            i += 2;
        }
        if i < len {
            let poly128 = _mm256_castsi256_si128(poly);
            let va = load_128(a.as_ptr().add(i));
            let vb = load_128(b.as_ptr().add(i));
            store_128(a.as_mut_ptr().add(i), mul_vec_128(va, vb, poly128));
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn square_slice_256(src: &[F128], dst: &mut [F128]) {
    unsafe {
        debug_assert_eq!(src.len(), dst.len());
        let poly = poly_256();
        let len = src.len();
        let mut i = 0;
        while i + 4 <= len {
            let va0 = load_256(src.as_ptr().add(i));
            let va1 = load_256(src.as_ptr().add(i + 2));
            store_256(dst.as_mut_ptr().add(i), square_vec_256(va0, poly));
            store_256(dst.as_mut_ptr().add(i + 2), square_vec_256(va1, poly));
            i += 4;
        }
        while i + 2 <= len {
            let va = load_256(src.as_ptr().add(i));
            store_256(dst.as_mut_ptr().add(i), square_vec_256(va, poly));
            i += 2;
        }
        if i < len {
            let poly128 = _mm256_castsi256_si128(poly);
            let va = load_128(src.as_ptr().add(i));
            store_128(dst.as_mut_ptr().add(i), square_vec_128(va, poly128));
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn mul_scalar_into_256(src: &[F128], dst: &mut [F128], scalar: F128) {
    unsafe {
        debug_assert_eq!(src.len(), dst.len());
        let poly = poly_256();
        let vs = broadcast_256(scalar);
        let vs_xor = _mm256_xor_si256(vs, _mm256_srli_si256::<8>(vs));
        let len = src.len();
        let mut i = 0;
        while i + 4 <= len {
            let v0 = load_256(src.as_ptr().add(i));
            let v1 = load_256(src.as_ptr().add(i + 2));
            store_256(dst.as_mut_ptr().add(i), mul_const_256(v0, vs, vs_xor, poly));
            store_256(
                dst.as_mut_ptr().add(i + 2),
                mul_const_256(v1, vs, vs_xor, poly),
            );
            i += 4;
        }
        while i + 2 <= len {
            let v0 = load_256(src.as_ptr().add(i));
            store_256(dst.as_mut_ptr().add(i), mul_const_256(v0, vs, vs_xor, poly));
            i += 2;
        }
        if i < len {
            let va = load_128(src.as_ptr().add(i));
            store_128(
                dst.as_mut_ptr().add(i),
                mul_const_128(
                    va,
                    _mm256_castsi256_si128(vs),
                    _mm256_castsi256_si128(vs_xor),
                    _mm256_castsi256_si128(poly),
                ),
            );
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn mul_scalar_in_place_256(data: &mut [F128], scalar: F128) {
    unsafe {
        let poly = poly_256();
        let vs = broadcast_256(scalar);
        let vs_xor = _mm256_xor_si256(vs, _mm256_srli_si256::<8>(vs));
        let len = data.len();
        let mut i = 0;
        while i + 4 <= len {
            let v0 = load_256(data.as_ptr().add(i));
            let v1 = load_256(data.as_ptr().add(i + 2));
            store_256(
                data.as_mut_ptr().add(i),
                mul_const_256(v0, vs, vs_xor, poly),
            );
            store_256(
                data.as_mut_ptr().add(i + 2),
                mul_const_256(v1, vs, vs_xor, poly),
            );
            i += 4;
        }
        while i + 2 <= len {
            let v0 = load_256(data.as_ptr().add(i));
            store_256(
                data.as_mut_ptr().add(i),
                mul_const_256(v0, vs, vs_xor, poly),
            );
            i += 2;
        }
        if i < len {
            let va = load_128(data.as_ptr().add(i));
            store_128(
                data.as_mut_ptr().add(i),
                mul_const_128(
                    va,
                    _mm256_castsi256_si128(vs),
                    _mm256_castsi256_si128(vs_xor),
                    _mm256_castsi256_si128(poly),
                ),
            );
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn mul_and_xor_scalar_256(lo: &mut [F128], hi: &mut [F128], scalar: F128) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        let poly = poly_256();
        let vs = broadcast_256(scalar);
        let vs_xor = _mm256_xor_si256(vs, _mm256_srli_si256::<8>(vs));
        let len = lo.len();
        let mut i = 0;
        while i + 4 <= len {
            let a0 = load_256(lo.as_ptr().add(i));
            let a1 = load_256(lo.as_ptr().add(i + 2));
            let h0 = mul_const_256(a0, vs, vs_xor, poly);
            let h1 = mul_const_256(a1, vs, vs_xor, poly);
            store_256(lo.as_mut_ptr().add(i), _mm256_xor_si256(a0, h0));
            store_256(hi.as_mut_ptr().add(i), h0);
            store_256(lo.as_mut_ptr().add(i + 2), _mm256_xor_si256(a1, h1));
            store_256(hi.as_mut_ptr().add(i + 2), h1);
            i += 4;
        }
        while i + 2 <= len {
            let a0 = load_256(lo.as_ptr().add(i));
            let h0 = mul_const_256(a0, vs, vs_xor, poly);
            store_256(lo.as_mut_ptr().add(i), _mm256_xor_si256(a0, h0));
            store_256(hi.as_mut_ptr().add(i), h0);
            i += 2;
        }
        if i < len {
            let va = load_128(lo.as_ptr().add(i));
            let vh = mul_const_128(
                va,
                _mm256_castsi256_si128(vs),
                _mm256_castsi256_si128(vs_xor),
                _mm256_castsi256_si128(poly),
            );
            store_128(lo.as_mut_ptr().add(i), _mm_xor_si128(va, vh));
            store_128(hi.as_mut_ptr().add(i), vh);
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn mul_add_scalar_into_256(
    lo: &[F128],
    hi: &[F128],
    out: &mut [F128],
    scalar: F128,
) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        debug_assert_eq!(lo.len(), out.len());
        let poly = poly_256();
        let vs = broadcast_256(scalar);
        let vs_xor = _mm256_xor_si256(vs, _mm256_srli_si256::<8>(vs));
        let len = lo.len();
        let mut i = 0;
        while i + 4 <= len {
            let vlo0 = load_256(lo.as_ptr().add(i));
            let vhi0 = load_256(hi.as_ptr().add(i));
            let vlo1 = load_256(lo.as_ptr().add(i + 2));
            let vhi1 = load_256(hi.as_ptr().add(i + 2));
            let p0 = mul_const_256(vhi0, vs, vs_xor, poly);
            let p1 = mul_const_256(vhi1, vs, vs_xor, poly);
            store_256(out.as_mut_ptr().add(i), _mm256_xor_si256(vlo0, p0));
            store_256(out.as_mut_ptr().add(i + 2), _mm256_xor_si256(vlo1, p1));
            i += 4;
        }
        while i + 2 <= len {
            let vlo = load_256(lo.as_ptr().add(i));
            let vhi = load_256(hi.as_ptr().add(i));
            let p = mul_const_256(vhi, vs, vs_xor, poly);
            store_256(out.as_mut_ptr().add(i), _mm256_xor_si256(vlo, p));
            i += 2;
        }
        if i < len {
            let vlo = load_128(lo.as_ptr().add(i));
            let vhi = load_128(hi.as_ptr().add(i));
            let p = mul_const_128(
                vhi,
                _mm256_castsi256_si128(vs),
                _mm256_castsi256_si128(vs_xor),
                _mm256_castsi256_si128(poly),
            );
            store_128(out.as_mut_ptr().add(i), _mm_xor_si128(vlo, p));
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn mul_add_scalar_in_place_256(dst: &mut [F128], src: &[F128], scalar: F128) {
    unsafe {
        debug_assert_eq!(dst.len(), src.len());
        let poly = poly_256();
        let vs = broadcast_256(scalar);
        let vs_xor = _mm256_xor_si256(vs, _mm256_srli_si256::<8>(vs));
        let len = dst.len();
        let mut i = 0;
        while i + 4 <= len {
            let vd0 = load_256(dst.as_ptr().add(i));
            let va0 = load_256(src.as_ptr().add(i));
            let vd1 = load_256(dst.as_ptr().add(i + 2));
            let va1 = load_256(src.as_ptr().add(i + 2));
            let p0 = mul_const_256(va0, vs, vs_xor, poly);
            let p1 = mul_const_256(va1, vs, vs_xor, poly);
            store_256(dst.as_mut_ptr().add(i), _mm256_xor_si256(vd0, p0));
            store_256(dst.as_mut_ptr().add(i + 2), _mm256_xor_si256(vd1, p1));
            i += 4;
        }
        while i + 2 <= len {
            let vd = load_256(dst.as_ptr().add(i));
            let va = load_256(src.as_ptr().add(i));
            let p = mul_const_256(va, vs, vs_xor, poly);
            store_256(dst.as_mut_ptr().add(i), _mm256_xor_si256(vd, p));
            i += 2;
        }
        if i < len {
            let vd = load_128(dst.as_ptr().add(i));
            let va = load_128(src.as_ptr().add(i));
            let p = mul_const_128(
                va,
                _mm256_castsi256_si128(vs),
                _mm256_castsi256_si128(vs_xor),
                _mm256_castsi256_si128(poly),
            );
            store_128(dst.as_mut_ptr().add(i), _mm_xor_si128(vd, p));
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn fused_row_scale_256(
    out: &mut [F128],
    img0: &[F128],
    img1: &[F128],
    alpha0: F128,
    alpha1: F128,
) {
    unsafe {
        debug_assert_eq!(out.len(), img0.len());
        debug_assert_eq!(out.len(), img1.len());
        let poly = poly_256();
        let a0 = broadcast_256(alpha0);
        let a0x = _mm256_xor_si256(a0, _mm256_srli_si256::<8>(a0));
        let a1 = broadcast_256(alpha1);
        let a1x = _mm256_xor_si256(a1, _mm256_srli_si256::<8>(a1));
        let a01 = _mm256_xor_si256(a0, a1);
        let len = out.len();
        let mut i = 0;
        while i + 4 <= len {
            let u0 = load_256(img0.as_ptr().add(i));
            let v0 = load_256(img1.as_ptr().add(i));
            let u1 = load_256(img0.as_ptr().add(i + 2));
            let v1 = load_256(img1.as_ptr().add(i + 2));
            let u0x = _mm256_xor_si256(u0, _mm256_srli_si256::<8>(u0));
            let v0x = _mm256_xor_si256(v0, _mm256_srli_si256::<8>(v0));
            let u1x = _mm256_xor_si256(u1, _mm256_srli_si256::<8>(u1));
            let v1x = _mm256_xor_si256(v1, _mm256_srli_si256::<8>(v1));

            let lo0 = _mm256_xor_si256(
                _mm256_clmulepi64_epi128::<0x00>(u0, a0),
                _mm256_clmulepi64_epi128::<0x00>(v0, a1),
            );
            let hi0 = _mm256_xor_si256(
                _mm256_clmulepi64_epi128::<0x11>(u0, a0),
                _mm256_clmulepi64_epi128::<0x11>(v0, a1),
            );
            let mid0 = _mm256_xor_si256(
                _mm256_clmulepi64_epi128::<0x00>(u0x, a0x),
                _mm256_clmulepi64_epi128::<0x00>(v0x, a1x),
            );
            let lo1 = _mm256_xor_si256(
                _mm256_clmulepi64_epi128::<0x00>(u1, a0),
                _mm256_clmulepi64_epi128::<0x00>(v1, a1),
            );
            let hi1 = _mm256_xor_si256(
                _mm256_clmulepi64_epi128::<0x11>(u1, a0),
                _mm256_clmulepi64_epi128::<0x11>(v1, a1),
            );
            let mid1 = _mm256_xor_si256(
                _mm256_clmulepi64_epi128::<0x00>(u1x, a0x),
                _mm256_clmulepi64_epi128::<0x00>(v1x, a1x),
            );
            let c0 = _mm256_xor_si256(
                reduce_cross_256(
                    lo0,
                    _mm256_xor_si256(mid0, _mm256_xor_si256(lo0, hi0)),
                    hi0,
                    poly,
                ),
                a01,
            );
            let c1 = _mm256_xor_si256(
                reduce_cross_256(
                    lo1,
                    _mm256_xor_si256(mid1, _mm256_xor_si256(lo1, hi1)),
                    hi1,
                    poly,
                ),
                a01,
            );
            let o0 = load_256(out.as_ptr().add(i));
            let o1 = load_256(out.as_ptr().add(i + 2));
            store_256(out.as_mut_ptr().add(i), mul_vec_256(o0, c0, poly));
            store_256(out.as_mut_ptr().add(i + 2), mul_vec_256(o1, c1, poly));
            i += 4;
        }
        while i + 2 <= len {
            let u0 = load_256(img0.as_ptr().add(i));
            let v0 = load_256(img1.as_ptr().add(i));
            let u0x = _mm256_xor_si256(u0, _mm256_srli_si256::<8>(u0));
            let v0x = _mm256_xor_si256(v0, _mm256_srli_si256::<8>(v0));
            let lo0 = _mm256_xor_si256(
                _mm256_clmulepi64_epi128::<0x00>(u0, a0),
                _mm256_clmulepi64_epi128::<0x00>(v0, a1),
            );
            let hi0 = _mm256_xor_si256(
                _mm256_clmulepi64_epi128::<0x11>(u0, a0),
                _mm256_clmulepi64_epi128::<0x11>(v0, a1),
            );
            let mid0 = _mm256_xor_si256(
                _mm256_clmulepi64_epi128::<0x00>(u0x, a0x),
                _mm256_clmulepi64_epi128::<0x00>(v0x, a1x),
            );
            let c0 = _mm256_xor_si256(
                reduce_cross_256(
                    lo0,
                    _mm256_xor_si256(mid0, _mm256_xor_si256(lo0, hi0)),
                    hi0,
                    poly,
                ),
                a01,
            );
            let o0 = load_256(out.as_ptr().add(i));
            store_256(out.as_mut_ptr().add(i), mul_vec_256(o0, c0, poly));
            i += 2;
        }
        if i < len {
            let poly128 = _mm256_castsi256_si128(poly);
            let a0_128 = _mm256_castsi256_si128(a0);
            let a0x_128 = _mm256_castsi256_si128(a0x);
            let a1_128 = _mm256_castsi256_si128(a1);
            let a1x_128 = _mm256_castsi256_si128(a1x);
            let a01_128 = _mm256_castsi256_si128(a01);
            let u0 = load_128(img0.as_ptr().add(i));
            let v0 = load_128(img1.as_ptr().add(i));
            let u0x = _mm_xor_si128(u0, _mm_srli_si128::<8>(u0));
            let v0x = _mm_xor_si128(v0, _mm_srli_si128::<8>(v0));
            let lo = _mm_xor_si128(
                _mm_clmulepi64_si128::<0x00>(u0, a0_128),
                _mm_clmulepi64_si128::<0x00>(v0, a1_128),
            );
            let hi = _mm_xor_si128(
                _mm_clmulepi64_si128::<0x11>(u0, a0_128),
                _mm_clmulepi64_si128::<0x11>(v0, a1_128),
            );
            let mid = _mm_xor_si128(
                _mm_clmulepi64_si128::<0x00>(u0x, a0x_128),
                _mm_clmulepi64_si128::<0x00>(v0x, a1x_128),
            );
            let c0 = _mm_xor_si128(
                reduce_cross_128(lo, _mm_xor_si128(mid, _mm_xor_si128(lo, hi)), hi, poly128),
                a01_128,
            );
            let o0 = load_128(out.as_ptr().add(i));
            store_128(out.as_mut_ptr().add(i), mul_vec_128(o0, c0, poly128));
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn bind_pairs_256(values: &mut [F128], x: F128) {
    unsafe {
        let half = values.len() / 2;
        let poly = poly_256();
        let vx = broadcast_256(x);
        let vx_xor = _mm256_xor_si256(vx, _mm256_srli_si256::<8>(vx));
        let ptr = values.as_mut_ptr();
        let mut i = 0;
        while i + 4 <= half {
            let p0 = load_256(ptr.add(2 * i));
            let p1 = load_256(ptr.add(2 * i + 2));
            let p2 = load_256(ptr.add(2 * i + 4));
            let p3 = load_256(ptr.add(2 * i + 6));
            let lo0 = _mm256_permute2x128_si256::<0x20>(p0, p1);
            let hi0 = _mm256_permute2x128_si256::<0x31>(p0, p1);
            let lo1 = _mm256_permute2x128_si256::<0x20>(p2, p3);
            let hi1 = _mm256_permute2x128_si256::<0x31>(p2, p3);
            let res0 = _mm256_xor_si256(
                lo0,
                mul_const_256(_mm256_xor_si256(lo0, hi0), vx, vx_xor, poly),
            );
            let res1 = _mm256_xor_si256(
                lo1,
                mul_const_256(_mm256_xor_si256(lo1, hi1), vx, vx_xor, poly),
            );
            store_256(ptr.add(i), res0);
            store_256(ptr.add(i + 2), res1);
            i += 4;
        }
        while i + 2 <= half {
            // Pair 0 at (2i, 2i+1), Pair 1 at (2i+2, 2i+3).
            let p0 = load_256(ptr.add(2 * i)); // [v[2i],   v[2i+1]]
            let p1 = load_256(ptr.add(2 * i + 2)); // [v[2i+2], v[2i+3]]
            let lo = _mm256_permute2x128_si256::<0x20>(p0, p1); // [v[2i], v[2i+2]]
            let hi = _mm256_permute2x128_si256::<0x31>(p0, p1); // [v[2i+1], v[2i+3]]
            let diff = _mm256_xor_si256(lo, hi);
            let res = _mm256_xor_si256(lo, mul_const_256(diff, vx, vx_xor, poly));
            store_256(ptr.add(i), res);
            i += 2;
        }
        if i < half {
            let lo = load_128(ptr.add(2 * i));
            let hi = load_128(ptr.add(2 * i + 1));
            let diff = _mm_xor_si128(lo, hi);
            let res = _mm_xor_si128(
                lo,
                mul_const_128(
                    diff,
                    _mm256_castsi256_si128(vx),
                    _mm256_castsi256_si128(vx_xor),
                    _mm256_castsi256_si128(poly),
                ),
            );
            store_128(ptr.add(i), res);
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn bind_halves_256(lo: &mut [F128], hi: &[F128], x: F128) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        let poly = poly_256();
        let vx = broadcast_256(x);
        let vx_xor = _mm256_xor_si256(vx, _mm256_srli_si256::<8>(vx));
        let len = lo.len();
        let mut i = 0;
        while i + 4 <= len {
            let vlo0 = load_256(lo.as_ptr().add(i));
            let vhi0 = load_256(hi.as_ptr().add(i));
            let vlo1 = load_256(lo.as_ptr().add(i + 2));
            let vhi1 = load_256(hi.as_ptr().add(i + 2));
            let res0 = _mm256_xor_si256(
                vlo0,
                mul_const_256(_mm256_xor_si256(vlo0, vhi0), vx, vx_xor, poly),
            );
            let res1 = _mm256_xor_si256(
                vlo1,
                mul_const_256(_mm256_xor_si256(vlo1, vhi1), vx, vx_xor, poly),
            );
            store_256(lo.as_mut_ptr().add(i), res0);
            store_256(lo.as_mut_ptr().add(i + 2), res1);
            i += 4;
        }
        while i + 2 <= len {
            let vlo = load_256(lo.as_ptr().add(i));
            let vhi = load_256(hi.as_ptr().add(i));
            let diff = _mm256_xor_si256(vlo, vhi);
            let res = _mm256_xor_si256(vlo, mul_const_256(diff, vx, vx_xor, poly));
            store_256(lo.as_mut_ptr().add(i), res);
            i += 2;
        }
        if i < len {
            let vlo = load_128(lo.as_ptr().add(i));
            let vhi = load_128(hi.as_ptr().add(i));
            let diff = _mm_xor_si128(vlo, vhi);
            let res = _mm_xor_si128(
                vlo,
                mul_const_128(
                    diff,
                    _mm256_castsi256_si128(vx),
                    _mm256_castsi256_si128(vx_xor),
                    _mm256_castsi256_si128(poly),
                ),
            );
            store_128(lo.as_mut_ptr().add(i), res);
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn sumcheck_dot_round_256(a: &[F128], b: &[F128]) -> [F128; 2] {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        let len = a.len();
        let pa = a.as_ptr();
        let pb = b.as_ptr();
        let mut e_lo = _mm256_setzero_si256();
        let mut e_m = _mm256_setzero_si256();
        let mut e_hi = _mm256_setzero_si256();
        let mut q_lo = _mm256_setzero_si256();
        let mut q_m = _mm256_setzero_si256();
        let mut q_hi = _mm256_setzero_si256();

        let mut i = 0;
        while i + 4 <= len {
            let ap0 = load_256(pa.add(i));
            let ap1 = load_256(pa.add(i + 2));
            let bp0 = load_256(pb.add(i));
            let bp1 = load_256(pb.add(i + 2));
            let a0 = _mm256_permute2x128_si256::<0x20>(ap0, ap1);
            let a1 = _mm256_permute2x128_si256::<0x31>(ap0, ap1);
            let b0 = _mm256_permute2x128_si256::<0x20>(bp0, bp1);
            let b1 = _mm256_permute2x128_si256::<0x31>(bp0, bp1);
            let da = _mm256_xor_si256(a0, a1);
            let db = _mm256_xor_si256(b0, b1);

            e_lo = _mm256_xor_si256(e_lo, _mm256_clmulepi64_epi128::<0x00>(a0, b0));
            e_hi = _mm256_xor_si256(e_hi, _mm256_clmulepi64_epi128::<0x11>(a0, b0));
            q_lo = _mm256_xor_si256(q_lo, _mm256_clmulepi64_epi128::<0x00>(da, db));
            q_hi = _mm256_xor_si256(q_hi, _mm256_clmulepi64_epi128::<0x11>(da, db));
            {
                let ax = _mm256_xor_si256(a0, _mm256_srli_si256::<8>(a0));
                let bx = _mm256_xor_si256(b0, _mm256_srli_si256::<8>(b0));
                let dax = _mm256_xor_si256(da, _mm256_srli_si256::<8>(da));
                let dbx = _mm256_xor_si256(db, _mm256_srli_si256::<8>(db));
                e_m = _mm256_xor_si256(e_m, _mm256_clmulepi64_epi128::<0x00>(ax, bx));
                q_m = _mm256_xor_si256(q_m, _mm256_clmulepi64_epi128::<0x00>(dax, dbx));
            }
            i += 4;
        }

        let mut e_lo128 = fold_256_to_128(e_lo);
        let mut e_m128 = fold_256_to_128(e_m);
        let mut e_hi128 = fold_256_to_128(e_hi);
        let mut q_lo128 = fold_256_to_128(q_lo);
        let mut q_m128 = fold_256_to_128(q_m);
        let mut q_hi128 = fold_256_to_128(q_hi);

        while i < len {
            let a0 = load_128(pa.add(i));
            let b0 = load_128(pb.add(i));
            let a1 = if i + 1 < len {
                load_128(pa.add(i + 1))
            } else {
                _mm_setzero_si128()
            };
            let b1 = if i + 1 < len {
                load_128(pb.add(i + 1))
            } else {
                _mm_setzero_si128()
            };
            let da = _mm_xor_si128(a0, a1);
            let db = _mm_xor_si128(b0, b1);
            e_lo128 = _mm_xor_si128(e_lo128, _mm_clmulepi64_si128::<0x00>(a0, b0));
            e_hi128 = _mm_xor_si128(e_hi128, _mm_clmulepi64_si128::<0x11>(a0, b0));
            q_lo128 = _mm_xor_si128(q_lo128, _mm_clmulepi64_si128::<0x00>(da, db));
            q_hi128 = _mm_xor_si128(q_hi128, _mm_clmulepi64_si128::<0x11>(da, db));
            {
                let ax = _mm_xor_si128(a0, _mm_srli_si128::<8>(a0));
                let bx = _mm_xor_si128(b0, _mm_srli_si128::<8>(b0));
                let dax = _mm_xor_si128(da, _mm_srli_si128::<8>(da));
                let dbx = _mm_xor_si128(db, _mm_srli_si128::<8>(db));
                e_m128 = _mm_xor_si128(e_m128, _mm_clmulepi64_si128::<0x00>(ax, bx));
                q_m128 = _mm_xor_si128(q_m128, _mm_clmulepi64_si128::<0x00>(dax, dbx));
            }
            i += 2;
        }

        let poly = poly_128();
        let ec = { _mm_xor_si128(e_m128, _mm_xor_si128(e_lo128, e_hi128)) };
        let qc = { _mm_xor_si128(q_m128, _mm_xor_si128(q_lo128, q_hi128)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(e_lo128, ec, e_hi128, poly))),
            F128::from_bits(to_u128(reduce_cross_128(q_lo128, qc, q_hi128, poly))),
        ]
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn fold_sumcheck_dot_round_256(
    left: &mut [F128],
    right: &mut [F128],
    at: F128,
) -> [F128; 2] {
    unsafe {
        debug_assert_eq!(left.len(), right.len());
        let len = left.len();
        let poly = poly_256();
        let vx = broadcast_256(at);
        let vx_xor = _mm256_xor_si256(vx, _mm256_srli_si256::<8>(vx));
        let pl = left.as_mut_ptr();
        let pr = right.as_mut_ptr();
        let mut e_lo = _mm256_setzero_si256();
        let mut e_m = _mm256_setzero_si256();
        let mut e_hi = _mm256_setzero_si256();
        let mut q_lo = _mm256_setzero_si256();
        let mut q_m = _mm256_setzero_si256();
        let mut q_hi = _mm256_setzero_si256();

        let interp = |lo: __m256i, hi: __m256i| -> __m256i {
            _mm256_xor_si256(
                lo,
                mul_const_256(_mm256_xor_si256(lo, hi), vx, vx_xor, poly),
            )
        };

        // Process 8 input elements -> 4 folded elements (2 pairs) per iteration!
        let mut i = 0;
        while i + 8 <= len {
            let l0 = load_256(pl.add(i));
            let l1 = load_256(pl.add(i + 2));
            let l2 = load_256(pl.add(i + 4));
            let l3 = load_256(pl.add(i + 6));
            let a_p0 = interp(
                _mm256_permute2x128_si256::<0x20>(l0, l1),
                _mm256_permute2x128_si256::<0x31>(l0, l1),
            ); // [a[out], a[out+1]]
            let a_p1 = interp(
                _mm256_permute2x128_si256::<0x20>(l2, l3),
                _mm256_permute2x128_si256::<0x31>(l2, l3),
            ); // [a[out+2], a[out+3]]
            let out = i / 2;
            store_256(pl.add(out), a_p0);
            store_256(pl.add(out + 2), a_p1);

            let r0 = load_256(pr.add(i));
            let r1 = load_256(pr.add(i + 2));
            let r2 = load_256(pr.add(i + 4));
            let r3 = load_256(pr.add(i + 6));
            let b_p0 = interp(
                _mm256_permute2x128_si256::<0x20>(r0, r1),
                _mm256_permute2x128_si256::<0x31>(r0, r1),
            );
            let b_p1 = interp(
                _mm256_permute2x128_si256::<0x20>(r2, r3),
                _mm256_permute2x128_si256::<0x31>(r2, r3),
            );
            store_256(pr.add(out), b_p0);
            store_256(pr.add(out + 2), b_p1);

            let a0 = _mm256_permute2x128_si256::<0x20>(a_p0, a_p1);
            let a1 = _mm256_permute2x128_si256::<0x31>(a_p0, a_p1);
            let b0 = _mm256_permute2x128_si256::<0x20>(b_p0, b_p1);
            let b1 = _mm256_permute2x128_si256::<0x31>(b_p0, b_p1);
            let da = _mm256_xor_si256(a0, a1);
            let db = _mm256_xor_si256(b0, b1);

            e_lo = _mm256_xor_si256(e_lo, _mm256_clmulepi64_epi128::<0x00>(a0, b0));
            e_hi = _mm256_xor_si256(e_hi, _mm256_clmulepi64_epi128::<0x11>(a0, b0));
            q_lo = _mm256_xor_si256(q_lo, _mm256_clmulepi64_epi128::<0x00>(da, db));
            q_hi = _mm256_xor_si256(q_hi, _mm256_clmulepi64_epi128::<0x11>(da, db));
            {
                let ax = _mm256_xor_si256(a0, _mm256_srli_si256::<8>(a0));
                let bx = _mm256_xor_si256(b0, _mm256_srli_si256::<8>(b0));
                let dax = _mm256_xor_si256(da, _mm256_srli_si256::<8>(da));
                let dbx = _mm256_xor_si256(db, _mm256_srli_si256::<8>(db));
                e_m = _mm256_xor_si256(e_m, _mm256_clmulepi64_epi128::<0x00>(ax, bx));
                q_m = _mm256_xor_si256(q_m, _mm256_clmulepi64_epi128::<0x00>(dax, dbx));
            }
            i += 8;
        }

        let mut e_lo128 = fold_256_to_128(e_lo);
        let mut e_m128 = fold_256_to_128(e_m);
        let mut e_hi128 = fold_256_to_128(e_hi);
        let mut q_lo128 = fold_256_to_128(q_lo);
        let mut q_m128 = fold_256_to_128(q_m);
        let mut q_hi128 = fold_256_to_128(q_hi);

        let poly128 = _mm256_castsi256_si128(poly);
        let vx128 = _mm256_castsi256_si128(vx);
        let vx128_xor = _mm256_castsi256_si128(vx_xor);
        let interp128 = |lo: __m128i, hi: __m128i| -> __m128i {
            _mm_xor_si128(
                lo,
                mul_const_128(_mm_xor_si128(lo, hi), vx128, vx128_xor, poly128),
            )
        };
        let zero = _mm_setzero_si128();
        while i < len {
            let out = i / 2;
            let a0 = interp128(
                load_128(pl.add(i)),
                if i + 1 < len {
                    load_128(pl.add(i + 1))
                } else {
                    zero
                },
            );
            let b0 = interp128(
                load_128(pr.add(i)),
                if i + 1 < len {
                    load_128(pr.add(i + 1))
                } else {
                    zero
                },
            );
            let mut a1 = zero;
            let mut b1 = zero;
            if i + 2 < len {
                a1 = interp128(
                    load_128(pl.add(i + 2)),
                    if i + 3 < len {
                        load_128(pl.add(i + 3))
                    } else {
                        zero
                    },
                );
                b1 = interp128(
                    load_128(pr.add(i + 2)),
                    if i + 3 < len {
                        load_128(pr.add(i + 3))
                    } else {
                        zero
                    },
                );
                store_128(pl.add(out + 1), a1);
                store_128(pr.add(out + 1), b1);
            }
            store_128(pl.add(out), a0);
            store_128(pr.add(out), b0);
            let da = _mm_xor_si128(a0, a1);
            let db = _mm_xor_si128(b0, b1);
            e_lo128 = _mm_xor_si128(e_lo128, _mm_clmulepi64_si128::<0x00>(a0, b0));
            e_hi128 = _mm_xor_si128(e_hi128, _mm_clmulepi64_si128::<0x11>(a0, b0));
            q_lo128 = _mm_xor_si128(q_lo128, _mm_clmulepi64_si128::<0x00>(da, db));
            q_hi128 = _mm_xor_si128(q_hi128, _mm_clmulepi64_si128::<0x11>(da, db));
            {
                let ax = _mm_xor_si128(a0, _mm_srli_si128::<8>(a0));
                let bx = _mm_xor_si128(b0, _mm_srli_si128::<8>(b0));
                let dax = _mm_xor_si128(da, _mm_srli_si128::<8>(da));
                let dbx = _mm_xor_si128(db, _mm_srli_si128::<8>(db));
                e_m128 = _mm_xor_si128(e_m128, _mm_clmulepi64_si128::<0x00>(ax, bx));
                q_m128 = _mm_xor_si128(q_m128, _mm_clmulepi64_si128::<0x00>(dax, dbx));
            }
            i += 4;
        }

        let ec = { _mm_xor_si128(e_m128, _mm_xor_si128(e_lo128, e_hi128)) };
        let qc = { _mm_xor_si128(q_m128, _mm_xor_si128(q_lo128, q_hi128)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(e_lo128, ec, e_hi128, poly128))),
            F128::from_bits(to_u128(reduce_cross_128(q_lo128, qc, q_hi128, poly128))),
        ]
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn dot_interleaved_pairs_256(pairs: &[[F128; 2]], weights: &[F128]) -> [F128; 2] {
    unsafe {
        let len = pairs.len().min(weights.len());
        let mut lo0 = _mm256_setzero_si256();
        let mut m0 = _mm256_setzero_si256();
        let mut hi0 = _mm256_setzero_si256();
        let mut lo1 = _mm256_setzero_si256();
        let mut m1 = _mm256_setzero_si256();
        let mut hi1 = _mm256_setzero_si256();
        let pp = pairs.as_ptr().cast::<F128>();
        let pw = weights.as_ptr();
        let mut i = 0;
        while i + 2 <= len {
            let pair_a = load_256(pp.add(2 * i)); // [p[i][0], p[i][1]]
            let pair_b = load_256(pp.add(2 * i + 2)); // [p[i+1][0], p[i+1][1]]
            let p0 = _mm256_permute2x128_si256::<0x20>(pair_a, pair_b);
            let p1 = _mm256_permute2x128_si256::<0x31>(pair_a, pair_b);
            let w = load_256(pw.add(i));
            lo0 = _mm256_xor_si256(lo0, _mm256_clmulepi64_epi128::<0x00>(p0, w));
            hi0 = _mm256_xor_si256(hi0, _mm256_clmulepi64_epi128::<0x11>(p0, w));
            lo1 = _mm256_xor_si256(lo1, _mm256_clmulepi64_epi128::<0x00>(p1, w));
            hi1 = _mm256_xor_si256(hi1, _mm256_clmulepi64_epi128::<0x11>(p1, w));
            {
                let wx = _mm256_xor_si256(w, _mm256_srli_si256::<8>(w));
                let p0x = _mm256_xor_si256(p0, _mm256_srli_si256::<8>(p0));
                let p1x = _mm256_xor_si256(p1, _mm256_srli_si256::<8>(p1));
                m0 = _mm256_xor_si256(m0, _mm256_clmulepi64_epi128::<0x00>(p0x, wx));
                m1 = _mm256_xor_si256(m1, _mm256_clmulepi64_epi128::<0x00>(p1x, wx));
            }
            i += 2;
        }
        let mut lo0_128 = fold_256_to_128(lo0);
        let mut m0_128 = fold_256_to_128(m0);
        let mut hi0_128 = fold_256_to_128(hi0);
        let mut lo1_128 = fold_256_to_128(lo1);
        let mut m1_128 = fold_256_to_128(m1);
        let mut hi1_128 = fold_256_to_128(hi1);
        if i < len {
            let p0 = load_128(pp.add(2 * i));
            let p1 = load_128(pp.add(2 * i + 1));
            let w = load_128(pw.add(i));
            lo0_128 = _mm_xor_si128(lo0_128, _mm_clmulepi64_si128::<0x00>(p0, w));
            hi0_128 = _mm_xor_si128(hi0_128, _mm_clmulepi64_si128::<0x11>(p0, w));
            lo1_128 = _mm_xor_si128(lo1_128, _mm_clmulepi64_si128::<0x00>(p1, w));
            hi1_128 = _mm_xor_si128(hi1_128, _mm_clmulepi64_si128::<0x11>(p1, w));
            {
                let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
                let p0x = _mm_xor_si128(p0, _mm_srli_si128::<8>(p0));
                let p1x = _mm_xor_si128(p1, _mm_srli_si128::<8>(p1));
                m0_128 = _mm_xor_si128(m0_128, _mm_clmulepi64_si128::<0x00>(p0x, wx));
                m1_128 = _mm_xor_si128(m1_128, _mm_clmulepi64_si128::<0x00>(p1x, wx));
            }
        }
        let poly = poly_128();
        let c0 = { _mm_xor_si128(m0_128, _mm_xor_si128(lo0_128, hi0_128)) };
        let c1 = { _mm_xor_si128(m1_128, _mm_xor_si128(lo1_128, hi1_128)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(lo0_128, c0, hi0_128, poly))),
            F128::from_bits(to_u128(reduce_cross_128(lo1_128, c1, hi1_128, poly))),
        ]
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn batch_weights_slices_256(
    weights: &mut [F128],
    gamma: &[F128],
    rows: &[&[F128]],
) {
    unsafe {
        let poly = poly_256();
        let g0 = broadcast_256(gamma[0]);
        let g0x = _mm256_xor_si256(g0, _mm256_srli_si256::<8>(g0));
        let nrows = rows.len();
        let mut gs = [(_mm256_setzero_si256(), _mm256_setzero_si256()); 16];
        let cached = nrows <= 16;
        if cached {
            for r in 0..nrows {
                let v = broadcast_256(gamma[1 + r]);
                gs[r] = (v, _mm256_xor_si256(v, _mm256_srli_si256::<8>(v)));
            }
        }
        let len = weights.len();
        let mut i = 0;
        if cached {
            while i + 4 <= len {
                let w0 = load_256(weights.as_ptr().add(i));
                let w1 = load_256(weights.as_ptr().add(i + 2));
                let w0x = _mm256_xor_si256(w0, _mm256_srli_si256::<8>(w0));
                let w1x = _mm256_xor_si256(w1, _mm256_srli_si256::<8>(w1));
                let mut lo0 = _mm256_clmulepi64_epi128::<0x00>(w0, g0);
                let mut hi0 = _mm256_clmulepi64_epi128::<0x11>(w0, g0);
                let mut mid0 = _mm256_clmulepi64_epi128::<0x00>(w0x, g0x);
                let mut lo1 = _mm256_clmulepi64_epi128::<0x00>(w1, g0);
                let mut hi1 = _mm256_clmulepi64_epi128::<0x11>(w1, g0);
                let mut mid1 = _mm256_clmulepi64_epi128::<0x00>(w1x, g0x);
                for r in 0..nrows {
                    let v0 = load_256(rows[r].as_ptr().add(i));
                    let v1 = load_256(rows[r].as_ptr().add(i + 2));
                    let v0x = _mm256_xor_si256(v0, _mm256_srli_si256::<8>(v0));
                    let v1x = _mm256_xor_si256(v1, _mm256_srli_si256::<8>(v1));
                    lo0 = _mm256_xor_si256(lo0, _mm256_clmulepi64_epi128::<0x00>(v0, gs[r].0));
                    hi0 = _mm256_xor_si256(hi0, _mm256_clmulepi64_epi128::<0x11>(v0, gs[r].0));
                    mid0 = _mm256_xor_si256(mid0, _mm256_clmulepi64_epi128::<0x00>(v0x, gs[r].1));
                    lo1 = _mm256_xor_si256(lo1, _mm256_clmulepi64_epi128::<0x00>(v1, gs[r].0));
                    hi1 = _mm256_xor_si256(hi1, _mm256_clmulepi64_epi128::<0x11>(v1, gs[r].0));
                    mid1 = _mm256_xor_si256(mid1, _mm256_clmulepi64_epi128::<0x00>(v1x, gs[r].1));
                }
                let cross0 = _mm256_xor_si256(mid0, _mm256_xor_si256(lo0, hi0));
                let cross1 = _mm256_xor_si256(mid1, _mm256_xor_si256(lo1, hi1));
                store_256(
                    weights.as_mut_ptr().add(i),
                    reduce_cross_256(lo0, cross0, hi0, poly),
                );
                store_256(
                    weights.as_mut_ptr().add(i + 2),
                    reduce_cross_256(lo1, cross1, hi1, poly),
                );
                i += 4;
            }
        }
        while i + 2 <= len {
            let w = load_256(weights.as_ptr().add(i));
            let wx = _mm256_xor_si256(w, _mm256_srli_si256::<8>(w));
            let mut lo = _mm256_clmulepi64_epi128::<0x00>(w, g0);
            let mut hi = _mm256_clmulepi64_epi128::<0x11>(w, g0);
            let mut mid = _mm256_clmulepi64_epi128::<0x00>(wx, g0x);
            if cached {
                for r in 0..nrows {
                    let v = load_256(rows[r].as_ptr().add(i));
                    let vx = _mm256_xor_si256(v, _mm256_srli_si256::<8>(v));
                    lo = _mm256_xor_si256(lo, _mm256_clmulepi64_epi128::<0x00>(v, gs[r].0));
                    hi = _mm256_xor_si256(hi, _mm256_clmulepi64_epi128::<0x11>(v, gs[r].0));
                    mid = _mm256_xor_si256(mid, _mm256_clmulepi64_epi128::<0x00>(vx, gs[r].1));
                }
            } else {
                for r in 0..nrows {
                    let g = broadcast_256(gamma[1 + r]);
                    let gx = _mm256_xor_si256(g, _mm256_srli_si256::<8>(g));
                    let v = load_256(rows[r].as_ptr().add(i));
                    let vx = _mm256_xor_si256(v, _mm256_srli_si256::<8>(v));
                    lo = _mm256_xor_si256(lo, _mm256_clmulepi64_epi128::<0x00>(v, g));
                    hi = _mm256_xor_si256(hi, _mm256_clmulepi64_epi128::<0x11>(v, g));
                    mid = _mm256_xor_si256(mid, _mm256_clmulepi64_epi128::<0x00>(vx, gx));
                }
            }
            let cross = _mm256_xor_si256(mid, _mm256_xor_si256(lo, hi));
            store_256(
                weights.as_mut_ptr().add(i),
                reduce_cross_256(lo, cross, hi, poly),
            );
            i += 2;
        }
        if i < len {
            let poly128 = _mm256_castsi256_si128(poly);
            let g0_128 = _mm256_castsi256_si128(g0);
            let g0x_128 = _mm256_castsi256_si128(g0x);
            let w = load_128(weights.as_ptr().add(i));
            let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
            let mut lo = _mm_clmulepi64_si128::<0x00>(w, g0_128);
            let mut hi = _mm_clmulepi64_si128::<0x11>(w, g0_128);
            let mut mid = _mm_clmulepi64_si128::<0x00>(wx, g0x_128);
            for r in 0..nrows {
                let g = from_u128(gamma[1 + r].bits());
                let gx = _mm_xor_si128(g, _mm_srli_si128::<8>(g));
                let v = load_128(rows[r].as_ptr().add(i));
                let vx = _mm_xor_si128(v, _mm_srli_si128::<8>(v));
                lo = _mm_xor_si128(lo, _mm_clmulepi64_si128::<0x00>(v, g));
                hi = _mm_xor_si128(hi, _mm_clmulepi64_si128::<0x11>(v, g));
                mid = _mm_xor_si128(mid, _mm_clmulepi64_si128::<0x00>(vx, gx));
            }
            let cross = _mm_xor_si128(mid, _mm_xor_si128(lo, hi));
            store_128(
                weights.as_mut_ptr().add(i),
                reduce_cross_128(lo, cross, hi, poly128),
            );
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn batch_weights_256(weights: &mut [F128], gamma: &[F128], rows: &[Vec<F128>]) {
    unsafe {
        if rows.len() <= 16 {
            let mut slices: [&[F128]; 16] = [&[]; 16];
            for (dst, src) in slices.iter_mut().zip(rows) {
                *dst = src.as_slice();
            }
            batch_weights_slices_256(weights, gamma, &slices[..rows.len()]);
        } else {
            let slices: Vec<&[F128]> = rows.iter().map(Vec::as_slice).collect();
            batch_weights_slices_256(weights, gamma, &slices);
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn batch_interleaved_slices_256(
    weights: &mut [F128],
    gamma0: F128,
    factors: &[(&[F128], &[F128])],
    lanes: usize,
) {
    unsafe {
        if lanes < 2 || !lanes.is_multiple_of(2) {
            batch_interleaved_slices_128(weights, gamma0, factors, lanes);
            return;
        }
        let poly = poly_256();
        let g0 = broadcast_256(gamma0);
        let g0x = _mm256_xor_si256(g0, _mm256_srli_si256::<8>(g0));
        let nfac = factors.len();
        let mut outers = [(_mm256_setzero_si256(), _mm256_setzero_si256()); 16];
        let cached = nfac <= 16;

        for (i, chunk) in weights.chunks_exact_mut(lanes).enumerate() {
            if cached {
                for f in 0..nfac {
                    let o = broadcast_256(factors[f].0[i]);
                    outers[f] = (o, _mm256_xor_si256(o, _mm256_srli_si256::<8>(o)));
                }
            }
            let mut j = 0;
            if cached {
                while j + 4 <= lanes {
                    let w0 = load_256(chunk.as_ptr().add(j));
                    let w1 = load_256(chunk.as_ptr().add(j + 2));
                    let w0x = _mm256_xor_si256(w0, _mm256_srli_si256::<8>(w0));
                    let w1x = _mm256_xor_si256(w1, _mm256_srli_si256::<8>(w1));
                    let mut lo0 = _mm256_clmulepi64_epi128::<0x00>(w0, g0);
                    let mut hi0 = _mm256_clmulepi64_epi128::<0x11>(w0, g0);
                    let mut mid0 = _mm256_clmulepi64_epi128::<0x00>(w0x, g0x);
                    let mut lo1 = _mm256_clmulepi64_epi128::<0x00>(w1, g0);
                    let mut hi1 = _mm256_clmulepi64_epi128::<0x11>(w1, g0);
                    let mut mid1 = _mm256_clmulepi64_epi128::<0x00>(w1x, g0x);
                    for f in 0..nfac {
                        let p0 = load_256(factors[f].1.as_ptr().add(j));
                        let p1 = load_256(factors[f].1.as_ptr().add(j + 2));
                        let p0x = _mm256_xor_si256(p0, _mm256_srli_si256::<8>(p0));
                        let p1x = _mm256_xor_si256(p1, _mm256_srli_si256::<8>(p1));
                        lo0 = _mm256_xor_si256(
                            lo0,
                            _mm256_clmulepi64_epi128::<0x00>(p0, outers[f].0),
                        );
                        hi0 = _mm256_xor_si256(
                            hi0,
                            _mm256_clmulepi64_epi128::<0x11>(p0, outers[f].0),
                        );
                        mid0 = _mm256_xor_si256(
                            mid0,
                            _mm256_clmulepi64_epi128::<0x00>(p0x, outers[f].1),
                        );
                        lo1 = _mm256_xor_si256(
                            lo1,
                            _mm256_clmulepi64_epi128::<0x00>(p1, outers[f].0),
                        );
                        hi1 = _mm256_xor_si256(
                            hi1,
                            _mm256_clmulepi64_epi128::<0x11>(p1, outers[f].0),
                        );
                        mid1 = _mm256_xor_si256(
                            mid1,
                            _mm256_clmulepi64_epi128::<0x00>(p1x, outers[f].1),
                        );
                    }
                    let cross0 = _mm256_xor_si256(mid0, _mm256_xor_si256(lo0, hi0));
                    let cross1 = _mm256_xor_si256(mid1, _mm256_xor_si256(lo1, hi1));
                    store_256(
                        chunk.as_mut_ptr().add(j),
                        reduce_cross_256(lo0, cross0, hi0, poly),
                    );
                    store_256(
                        chunk.as_mut_ptr().add(j + 2),
                        reduce_cross_256(lo1, cross1, hi1, poly),
                    );
                    j += 4;
                }
            }
            while j + 2 <= lanes {
                let w = load_256(chunk.as_ptr().add(j));
                let wx = _mm256_xor_si256(w, _mm256_srli_si256::<8>(w));
                let mut lo = _mm256_clmulepi64_epi128::<0x00>(w, g0);
                let mut hi = _mm256_clmulepi64_epi128::<0x11>(w, g0);
                let mut mid = _mm256_clmulepi64_epi128::<0x00>(wx, g0x);
                if cached {
                    for f in 0..nfac {
                        let p = load_256(factors[f].1.as_ptr().add(j));
                        let px = _mm256_xor_si256(p, _mm256_srli_si256::<8>(p));
                        lo = _mm256_xor_si256(lo, _mm256_clmulepi64_epi128::<0x00>(p, outers[f].0));
                        hi = _mm256_xor_si256(hi, _mm256_clmulepi64_epi128::<0x11>(p, outers[f].0));
                        mid = _mm256_xor_si256(
                            mid,
                            _mm256_clmulepi64_epi128::<0x00>(px, outers[f].1),
                        );
                    }
                } else {
                    for (outer, powers) in factors {
                        let o = broadcast_256(outer[i]);
                        let ox = _mm256_xor_si256(o, _mm256_srli_si256::<8>(o));
                        let p = load_256(powers.as_ptr().add(j));
                        let px = _mm256_xor_si256(p, _mm256_srli_si256::<8>(p));
                        lo = _mm256_xor_si256(lo, _mm256_clmulepi64_epi128::<0x00>(p, o));
                        hi = _mm256_xor_si256(hi, _mm256_clmulepi64_epi128::<0x11>(p, o));
                        mid = _mm256_xor_si256(mid, _mm256_clmulepi64_epi128::<0x00>(px, ox));
                    }
                }
                let cross = _mm256_xor_si256(mid, _mm256_xor_si256(lo, hi));
                store_256(
                    chunk.as_mut_ptr().add(j),
                    reduce_cross_256(lo, cross, hi, poly),
                );
                j += 2;
            }
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn batch_interleaved_256(
    weights: &mut [F128],
    gamma0: F128,
    factors: &[(Vec<F128>, Vec<F128>)],
    lanes: usize,
) {
    unsafe {
        if factors.len() <= 16 {
            let mut slices: [(&[F128], &[F128]); 16] = [(&[], &[]); 16];
            for (dst, (o, p)) in slices.iter_mut().zip(factors) {
                *dst = (o.as_slice(), p.as_slice());
            }
            batch_interleaved_slices_256(weights, gamma0, &slices[..factors.len()], lanes);
        } else {
            let slices: Vec<(&[F128], &[F128])> = factors
                .iter()
                .map(|(o, p)| (o.as_slice(), p.as_slice()))
                .collect();
            batch_interleaved_slices_256(weights, gamma0, &slices, lanes);
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn gkr_eval_block_256(
    low: &[F128],
    a0: &[F128],
    a1: &[F128],
    b0: &[F128],
    b1: &[F128],
    send_one: bool,
) -> [F128; 2] {
    unsafe {
        let poly = poly_256();
        let mut e_lo = _mm256_setzero_si256();
        let mut e_m = _mm256_setzero_si256();
        let mut e_hi = _mm256_setzero_si256();
        let mut q_lo = _mm256_setzero_si256();
        let mut q_m = _mm256_setzero_si256();
        let mut q_hi = _mm256_setzero_si256();
        let len = low.len();
        let mut i = 0;
        while i + 2 <= len {
            let w = load_256(low.as_ptr().add(i));
            let va0 = load_256(a0.as_ptr().add(i));
            let va1 = load_256(a1.as_ptr().add(i));
            let vb0 = load_256(b0.as_ptr().add(i));
            let vb1 = load_256(b1.as_ptr().add(i));
            let (va, vb) = if send_one { (va1, vb1) } else { (va0, vb0) };
            let ep = mul_vec_256(va, vb, poly);
            let qp = mul_vec_256(_mm256_xor_si256(va0, va1), _mm256_xor_si256(vb0, vb1), poly);
            e_lo = _mm256_xor_si256(e_lo, _mm256_clmulepi64_epi128::<0x00>(w, ep));
            e_hi = _mm256_xor_si256(e_hi, _mm256_clmulepi64_epi128::<0x11>(w, ep));
            q_lo = _mm256_xor_si256(q_lo, _mm256_clmulepi64_epi128::<0x00>(w, qp));
            q_hi = _mm256_xor_si256(q_hi, _mm256_clmulepi64_epi128::<0x11>(w, qp));
            {
                let wx = _mm256_xor_si256(w, _mm256_srli_si256::<8>(w));
                let epx = _mm256_xor_si256(ep, _mm256_srli_si256::<8>(ep));
                let qpx = _mm256_xor_si256(qp, _mm256_srli_si256::<8>(qp));
                e_m = _mm256_xor_si256(e_m, _mm256_clmulepi64_epi128::<0x00>(wx, epx));
                q_m = _mm256_xor_si256(q_m, _mm256_clmulepi64_epi128::<0x00>(wx, qpx));
            }
            i += 2;
        }
        let mut e_lo128 = fold_256_to_128(e_lo);
        let mut e_m128 = fold_256_to_128(e_m);
        let mut e_hi128 = fold_256_to_128(e_hi);
        let mut q_lo128 = fold_256_to_128(q_lo);
        let mut q_m128 = fold_256_to_128(q_m);
        let mut q_hi128 = fold_256_to_128(q_hi);
        let poly128 = _mm256_castsi256_si128(poly);
        if i < len {
            let w = load_128(low.as_ptr().add(i));
            let va0 = load_128(a0.as_ptr().add(i));
            let va1 = load_128(a1.as_ptr().add(i));
            let vb0 = load_128(b0.as_ptr().add(i));
            let vb1 = load_128(b1.as_ptr().add(i));
            let (va, vb) = if send_one { (va1, vb1) } else { (va0, vb0) };
            let ep = mul_vec_128(va, vb, poly128);
            let qp = mul_vec_128(_mm_xor_si128(va0, va1), _mm_xor_si128(vb0, vb1), poly128);
            e_lo128 = _mm_xor_si128(e_lo128, _mm_clmulepi64_si128::<0x00>(w, ep));
            e_hi128 = _mm_xor_si128(e_hi128, _mm_clmulepi64_si128::<0x11>(w, ep));
            q_lo128 = _mm_xor_si128(q_lo128, _mm_clmulepi64_si128::<0x00>(w, qp));
            q_hi128 = _mm_xor_si128(q_hi128, _mm_clmulepi64_si128::<0x11>(w, qp));
            {
                let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
                let epx = _mm_xor_si128(ep, _mm_srli_si128::<8>(ep));
                let qpx = _mm_xor_si128(qp, _mm_srli_si128::<8>(qp));
                e_m128 = _mm_xor_si128(e_m128, _mm_clmulepi64_si128::<0x00>(wx, epx));
                q_m128 = _mm_xor_si128(q_m128, _mm_clmulepi64_si128::<0x00>(wx, qpx));
            }
        }
        let ec = { _mm_xor_si128(e_m128, _mm_xor_si128(e_lo128, e_hi128)) };
        let qc = { _mm_xor_si128(q_m128, _mm_xor_si128(q_lo128, q_hi128)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(e_lo128, ec, e_hi128, poly128))),
            F128::from_bits(to_u128(reduce_cross_128(q_lo128, qc, q_hi128, poly128))),
        ]
    }
}

#[allow(clippy::too_many_arguments)]
#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn gkr_fold_round_block_256(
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
    unsafe {
        let poly = poly_256();
        let vx = broadcast_256(challenge);
        let vx_xor = _mm256_xor_si256(vx, _mm256_srli_si256::<8>(vx));
        let mut e_lo = _mm256_setzero_si256();
        let mut e_m = _mm256_setzero_si256();
        let mut e_hi = _mm256_setzero_si256();
        let mut q_lo = _mm256_setzero_si256();
        let mut q_m = _mm256_setzero_si256();
        let mut q_hi = _mm256_setzero_si256();
        let interp = |lo: __m256i, hi: __m256i| -> __m256i {
            _mm256_xor_si256(
                lo,
                mul_const_256(_mm256_xor_si256(lo, hi), vx, vx_xor, poly),
            )
        };
        let len = low.len();
        let mut i = 0;
        while i + 2 <= len {
            let va0 = interp(load_256(a0.as_ptr().add(i)), load_256(a2.as_ptr().add(i)));
            let va1 = interp(load_256(a1.as_ptr().add(i)), load_256(a3.as_ptr().add(i)));
            let vb0 = interp(load_256(b0.as_ptr().add(i)), load_256(b2.as_ptr().add(i)));
            let vb1 = interp(load_256(b1.as_ptr().add(i)), load_256(b3.as_ptr().add(i)));
            store_256(a0.as_mut_ptr().add(i), va0);
            store_256(a1.as_mut_ptr().add(i), va1);
            store_256(b0.as_mut_ptr().add(i), vb0);
            store_256(b1.as_mut_ptr().add(i), vb1);

            let w = load_256(low.as_ptr().add(i));
            let (va, vb) = if send_one { (va1, vb1) } else { (va0, vb0) };
            let ep = mul_vec_256(va, vb, poly);
            let qp = mul_vec_256(_mm256_xor_si256(va0, va1), _mm256_xor_si256(vb0, vb1), poly);
            e_lo = _mm256_xor_si256(e_lo, _mm256_clmulepi64_epi128::<0x00>(w, ep));
            e_hi = _mm256_xor_si256(e_hi, _mm256_clmulepi64_epi128::<0x11>(w, ep));
            q_lo = _mm256_xor_si256(q_lo, _mm256_clmulepi64_epi128::<0x00>(w, qp));
            q_hi = _mm256_xor_si256(q_hi, _mm256_clmulepi64_epi128::<0x11>(w, qp));
            {
                let wx = _mm256_xor_si256(w, _mm256_srli_si256::<8>(w));
                let epx = _mm256_xor_si256(ep, _mm256_srli_si256::<8>(ep));
                let qpx = _mm256_xor_si256(qp, _mm256_srli_si256::<8>(qp));
                e_m = _mm256_xor_si256(e_m, _mm256_clmulepi64_epi128::<0x00>(wx, epx));
                q_m = _mm256_xor_si256(q_m, _mm256_clmulepi64_epi128::<0x00>(wx, qpx));
            }
            i += 2;
        }
        let mut e_lo128 = fold_256_to_128(e_lo);
        let mut e_m128 = fold_256_to_128(e_m);
        let mut e_hi128 = fold_256_to_128(e_hi);
        let mut q_lo128 = fold_256_to_128(q_lo);
        let mut q_m128 = fold_256_to_128(q_m);
        let mut q_hi128 = fold_256_to_128(q_hi);
        let poly128 = _mm256_castsi256_si128(poly);
        if i < len {
            let vx128 = _mm256_castsi256_si128(vx);
            let vx128_x = _mm256_castsi256_si128(vx_xor);
            let interp128 = |lo: __m128i, hi: __m128i| -> __m128i {
                _mm_xor_si128(
                    lo,
                    mul_const_128(_mm_xor_si128(lo, hi), vx128, vx128_x, poly128),
                )
            };
            let va0 = interp128(load_128(a0.as_ptr().add(i)), load_128(a2.as_ptr().add(i)));
            let va1 = interp128(load_128(a1.as_ptr().add(i)), load_128(a3.as_ptr().add(i)));
            let vb0 = interp128(load_128(b0.as_ptr().add(i)), load_128(b2.as_ptr().add(i)));
            let vb1 = interp128(load_128(b1.as_ptr().add(i)), load_128(b3.as_ptr().add(i)));
            store_128(a0.as_mut_ptr().add(i), va0);
            store_128(a1.as_mut_ptr().add(i), va1);
            store_128(b0.as_mut_ptr().add(i), vb0);
            store_128(b1.as_mut_ptr().add(i), vb1);

            let w = load_128(low.as_ptr().add(i));
            let (va, vb) = if send_one { (va1, vb1) } else { (va0, vb0) };
            let ep = mul_vec_128(va, vb, poly128);
            let qp = mul_vec_128(_mm_xor_si128(va0, va1), _mm_xor_si128(vb0, vb1), poly128);
            e_lo128 = _mm_xor_si128(e_lo128, _mm_clmulepi64_si128::<0x00>(w, ep));
            e_hi128 = _mm_xor_si128(e_hi128, _mm_clmulepi64_si128::<0x11>(w, ep));
            q_lo128 = _mm_xor_si128(q_lo128, _mm_clmulepi64_si128::<0x00>(w, qp));
            q_hi128 = _mm_xor_si128(q_hi128, _mm_clmulepi64_si128::<0x11>(w, qp));
            {
                let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
                let epx = _mm_xor_si128(ep, _mm_srli_si128::<8>(ep));
                let qpx = _mm_xor_si128(qp, _mm_srli_si128::<8>(qp));
                e_m128 = _mm_xor_si128(e_m128, _mm_clmulepi64_si128::<0x00>(wx, epx));
                q_m128 = _mm_xor_si128(q_m128, _mm_clmulepi64_si128::<0x00>(wx, qpx));
            }
        }
        let ec = { _mm_xor_si128(e_m128, _mm_xor_si128(e_lo128, e_hi128)) };
        let qc = { _mm_xor_si128(q_m128, _mm_xor_si128(q_lo128, q_hi128)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(e_lo128, ec, e_hi128, poly128))),
            F128::from_bits(to_u128(reduce_cross_128(q_lo128, qc, q_hi128, poly128))),
        ]
    }
}

#[inline]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn coset_two_stage_256(
    block: &mut [F128],
    high: F128,
    low_left: F128,
    low_right: F128,
    poly: __m256i,
) {
    unsafe {
        let n = block.len() / 4;
        if n < 2 {
            coset_two_stage_128(
                block,
                high,
                low_left,
                low_right,
                _mm256_castsi256_si128(poly),
            );
            return;
        }
        let vh = broadcast_256(high);
        let vh_x = _mm256_xor_si256(vh, _mm256_srli_si256::<8>(vh));
        let vll = broadcast_256(low_left);
        let vll_x = _mm256_xor_si256(vll, _mm256_srli_si256::<8>(vll));
        let vlr = broadcast_256(low_right);
        let vlr_x = _mm256_xor_si256(vlr, _mm256_srli_si256::<8>(vlr));
        let ptr = block.as_mut_ptr();
        let mut k = 0;
        while k + 2 <= n {
            let a = load_256(ptr.add(k));
            let b = load_256(ptr.add(n + k));
            let c = load_256(ptr.add(2 * n + k));
            let d = load_256(ptr.add(3 * n + k));
            let upper_a = _mm256_xor_si256(a, mul_const_256(c, vh, vh_x, poly));
            let upper_b = _mm256_xor_si256(b, mul_const_256(d, vh, vh_x, poly));
            let upper_c = _mm256_xor_si256(upper_a, c);
            let upper_d = _mm256_xor_si256(upper_b, d);
            let out_a = _mm256_xor_si256(upper_a, mul_const_256(upper_b, vll, vll_x, poly));
            let out_b = _mm256_xor_si256(out_a, upper_b);
            let out_c = _mm256_xor_si256(upper_c, mul_const_256(upper_d, vlr, vlr_x, poly));
            let out_d = _mm256_xor_si256(out_c, upper_d);
            store_256(ptr.add(k), out_a);
            store_256(ptr.add(n + k), out_b);
            store_256(ptr.add(2 * n + k), out_c);
            store_256(ptr.add(3 * n + k), out_d);
            k += 2;
        }
        if k < n {
            let poly128 = _mm256_castsi256_si128(poly);
            let a = load_128(ptr.add(k));
            let b = load_128(ptr.add(n + k));
            let c = load_128(ptr.add(2 * n + k));
            let d = load_128(ptr.add(3 * n + k));
            let upper_a = _mm_xor_si128(
                a,
                mul_const_128(
                    c,
                    _mm256_castsi256_si128(vh),
                    _mm256_castsi256_si128(vh_x),
                    poly128,
                ),
            );
            let upper_b = _mm_xor_si128(
                b,
                mul_const_128(
                    d,
                    _mm256_castsi256_si128(vh),
                    _mm256_castsi256_si128(vh_x),
                    poly128,
                ),
            );
            let upper_c = _mm_xor_si128(upper_a, c);
            let upper_d = _mm_xor_si128(upper_b, d);
            let out_a = _mm_xor_si128(
                upper_a,
                mul_const_128(
                    upper_b,
                    _mm256_castsi256_si128(vll),
                    _mm256_castsi256_si128(vll_x),
                    poly128,
                ),
            );
            let out_b = _mm_xor_si128(out_a, upper_b);
            let out_c = _mm_xor_si128(
                upper_c,
                mul_const_128(
                    upper_d,
                    _mm256_castsi256_si128(vlr),
                    _mm256_castsi256_si128(vlr_x),
                    poly128,
                ),
            );
            let out_d = _mm_xor_si128(out_c, upper_d);
            store_128(ptr.add(k), out_a);
            store_128(ptr.add(n + k), out_b);
            store_128(ptr.add(2 * n + k), out_c);
            store_128(ptr.add(3 * n + k), out_d);
        }
    }
}

#[inline]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn coset_one_stage_256(block: &mut [F128], twiddle: F128, poly: __m256i) {
    unsafe {
        let half = block.len() / 2;
        if half < 2 {
            coset_one_stage_128(block, twiddle, _mm256_castsi256_si128(poly));
            return;
        }
        let vt = broadcast_256(twiddle);
        let vt_x = _mm256_xor_si256(vt, _mm256_srli_si256::<8>(vt));
        let ptr = block.as_mut_ptr();
        let mut k = 0;
        while k + 2 <= half {
            let a = load_256(ptr.add(k));
            let b = load_256(ptr.add(half + k));
            let out_a = _mm256_xor_si256(a, mul_const_256(b, vt, vt_x, poly));
            let out_b = _mm256_xor_si256(b, out_a);
            store_256(ptr.add(k), out_a);
            store_256(ptr.add(half + k), out_b);
            k += 2;
        }
        if k < half {
            let poly128 = _mm256_castsi256_si128(poly);
            let a = load_128(ptr.add(k));
            let b = load_128(ptr.add(half + k));
            let out_a = _mm_xor_si128(
                a,
                mul_const_128(
                    b,
                    _mm256_castsi256_si128(vt),
                    _mm256_castsi256_si128(vt_x),
                    poly128,
                ),
            );
            let out_b = _mm_xor_si128(b, out_a);
            store_128(ptr.add(k), out_a);
            store_128(ptr.add(half + k), out_b);
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn evaluate_coset_256(
    values: &mut [F128],
    lanes: usize,
    shifts: &[F128],
    twiddles: &[Vec<F128>],
) {
    unsafe {
        const L1_BLOCK_ELEMS: usize = 2048; // 32 KiB fits comfortably inside 48 KiB L1D
        let poly = poly_256();
        let mut stage = twiddles.len();
        while stage > 0 {
            let i = stage - 1;
            let block_width = lanes << (i + 1);
            if block_width <= L1_BLOCK_ELEMS && stage >= 2 {
                for (chunk_k, chunk) in values.chunks_exact_mut(block_width).enumerate() {
                    let s0 = i;
                    let mut st = stage;
                    while st > 0 {
                        let si = st - 1;
                        let sw = lanes << (si + 1);
                        let shift_bits = s0 - si;
                        if st >= 2 {
                            let sj = si - 1;
                            for (lk, sub) in chunk.chunks_exact_mut(sw).enumerate() {
                                let gk = (chunk_k << shift_bits) + lk;
                                coset_two_stage_256(
                                    sub,
                                    twiddles[si][gk] + shifts[si],
                                    twiddles[sj][2 * gk] + shifts[sj],
                                    twiddles[sj][2 * gk + 1] + shifts[sj],
                                    poly,
                                );
                            }
                            st -= 2;
                        } else {
                            for (lk, sub) in chunk.chunks_exact_mut(sw).enumerate() {
                                let gk = (chunk_k << shift_bits) + lk;
                                coset_one_stage_256(sub, twiddles[si][gk] + shifts[si], poly);
                            }
                            st -= 1;
                        }
                    }
                }
                return;
            }
            if stage >= 2 {
                let j = i - 1;
                for (k, block) in values.chunks_exact_mut(block_width).enumerate() {
                    coset_two_stage_256(
                        block,
                        twiddles[i][k] + shifts[i],
                        twiddles[j][2 * k] + shifts[j],
                        twiddles[j][2 * k + 1] + shifts[j],
                        poly,
                    );
                }
                stage -= 2;
            } else {
                for (block, &twiddle) in values.chunks_exact_mut(block_width).zip(&twiddles[i]) {
                    coset_one_stage_256(block, twiddle + shifts[i], poly);
                }
                stage -= 1;
            }
        }
    }
}

/// Tiled 8-lane (4 YMM) delayed-reduction evaluation for `Code::evaluate_rows`.
#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn evaluate_rows_256(
    coefficients: &[F128],
    weights: &[F128],
    lanes: usize,
    output: &mut [F128],
) {
    unsafe {
        if lanes < 2 {
            evaluate_rows_128(coefficients, weights, lanes, output);
            return;
        }
        let poly = poly_256();
        let mut lane_base = 0;
        while lane_base + 2 <= lanes {
            let pairs = ((lanes - lane_base) / 2).min(4);
            let mut lo = [_mm256_setzero_si256(); 4];
            let mut mid = [_mm256_setzero_si256(); 4];
            let mut hi = [_mm256_setzero_si256(); 4];
            for (row_idx, &weight) in weights.iter().enumerate() {
                let w = broadcast_256(weight);
                let wx = _mm256_xor_si256(w, _mm256_srli_si256::<8>(w));
                let row_ptr = coefficients.as_ptr().add(row_idx * lanes + lane_base);
                for p in 0..pairs {
                    let v = load_256(row_ptr.add(2 * p));
                    let vx = _mm256_xor_si256(v, _mm256_srli_si256::<8>(v));
                    lo[p] = _mm256_xor_si256(lo[p], _mm256_clmulepi64_epi128::<0x00>(v, w));
                    hi[p] = _mm256_xor_si256(hi[p], _mm256_clmulepi64_epi128::<0x11>(v, w));
                    mid[p] = _mm256_xor_si256(mid[p], _mm256_clmulepi64_epi128::<0x00>(vx, wx));
                }
            }
            for p in 0..pairs {
                let cross = _mm256_xor_si256(mid[p], _mm256_xor_si256(lo[p], hi[p]));
                store_256(
                    output.as_mut_ptr().add(lane_base + 2 * p),
                    reduce_cross_256(lo[p], cross, hi[p], poly),
                );
            }
            lane_base += 2 * pairs;
        }
        if lane_base < lanes {
            let poly128 = _mm256_castsi256_si128(poly);
            let mut lo = _mm_setzero_si128();
            let mut mid = _mm_setzero_si128();
            let mut hi = _mm_setzero_si128();
            for (row_idx, &weight) in weights.iter().enumerate() {
                let w = from_u128(weight.bits());
                let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
                let v = load_128(coefficients.as_ptr().add(row_idx * lanes + lane_base));
                let vx = _mm_xor_si128(v, _mm_srli_si128::<8>(v));
                lo = _mm_xor_si128(lo, _mm_clmulepi64_si128::<0x00>(v, w));
                hi = _mm_xor_si128(hi, _mm_clmulepi64_si128::<0x11>(v, w));
                mid = _mm_xor_si128(mid, _mm_clmulepi64_si128::<0x00>(vx, wx));
            }
            let cross = _mm_xor_si128(mid, _mm_xor_si128(lo, hi));
            store_128(
                output.as_mut_ptr().add(lane_base),
                reduce_cross_128(lo, cross, hi, poly128),
            );
        }
    }
}

/// 256-bit vectorized `Powers::word_images_batch`: 2 exponents per YMM (unrolled 2x = 4 in flight!).
#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn word_images_batch_256(
    rows: &[Vec<F128>; 6],
    exponents: &[u64],
    out: &mut [F128],
) {
    unsafe {
        const WINDOW: usize = 11;
        const MASK: u64 = (1 << WINDOW) - 1;
        let poly = poly_256();
        let r0 = rows[0].as_ptr();
        let r1 = rows[1].as_ptr();
        let r2 = rows[2].as_ptr();
        let r3 = rows[3].as_ptr();
        let r4 = rows[4].as_ptr();
        let r5 = rows[5].as_ptr();
        let pair_load = |tbl: *const F128, idx0: usize, idx1: usize| -> __m256i {
            let v0 = load_128(tbl.add(idx0));
            let v1 = load_128(tbl.add(idx1));
            _mm256_set_m128i(v1, v0)
        };
        let len = exponents.len();
        let mut i = 0;
        while i + 4 <= len {
            let e0 = exponents[i];
            let e1 = exponents[i + 1];
            let e2 = exponents[i + 2];
            let e3 = exponents[i + 3];
            let a0 = pair_load(r0, (e0 & MASK) as usize, (e1 & MASK) as usize);
            let b0 = pair_load(
                r1,
                ((e0 >> WINDOW) & MASK) as usize,
                ((e1 >> WINDOW) & MASK) as usize,
            );
            let c0 = pair_load(
                r2,
                ((e0 >> (2 * WINDOW)) & MASK) as usize,
                ((e1 >> (2 * WINDOW)) & MASK) as usize,
            );
            let d0 = pair_load(
                r3,
                ((e0 >> (3 * WINDOW)) & MASK) as usize,
                ((e1 >> (3 * WINDOW)) & MASK) as usize,
            );
            let f0a = pair_load(
                r4,
                ((e0 >> (4 * WINDOW)) & MASK) as usize,
                ((e1 >> (4 * WINDOW)) & MASK) as usize,
            );
            let f0b = pair_load(
                r5,
                ((e0 >> (5 * WINDOW)) & MASK) as usize,
                ((e1 >> (5 * WINDOW)) & MASK) as usize,
            );

            let a1 = pair_load(r0, (e2 & MASK) as usize, (e3 & MASK) as usize);
            let b1 = pair_load(
                r1,
                ((e2 >> WINDOW) & MASK) as usize,
                ((e3 >> WINDOW) & MASK) as usize,
            );
            let c1 = pair_load(
                r2,
                ((e2 >> (2 * WINDOW)) & MASK) as usize,
                ((e3 >> (2 * WINDOW)) & MASK) as usize,
            );
            let d1 = pair_load(
                r3,
                ((e2 >> (3 * WINDOW)) & MASK) as usize,
                ((e3 >> (3 * WINDOW)) & MASK) as usize,
            );
            let f1a = pair_load(
                r4,
                ((e2 >> (4 * WINDOW)) & MASK) as usize,
                ((e3 >> (4 * WINDOW)) & MASK) as usize,
            );
            let f1b = pair_load(
                r5,
                ((e2 >> (5 * WINDOW)) & MASK) as usize,
                ((e3 >> (5 * WINDOW)) & MASK) as usize,
            );

            let ab0 = mul_vec_256(a0, b0, poly);
            let ab1 = mul_vec_256(a1, b1, poly);
            let cd0 = mul_vec_256(c0, d0, poly);
            let cd1 = mul_vec_256(c1, d1, poly);
            let ef0 = mul_vec_256(f0a, f0b, poly);
            let ef1 = mul_vec_256(f1a, f1b, poly);

            let abcd0 = mul_vec_256(ab0, cd0, poly);
            let abcd1 = mul_vec_256(ab1, cd1, poly);
            store_256(out.as_mut_ptr().add(i), mul_vec_256(abcd0, ef0, poly));
            store_256(out.as_mut_ptr().add(i + 2), mul_vec_256(abcd1, ef1, poly));
            i += 4;
        }
        while i + 2 <= len {
            let e0 = exponents[i];
            let e1 = exponents[i + 1];
            let a = pair_load(r0, (e0 & MASK) as usize, (e1 & MASK) as usize);
            let b = pair_load(
                r1,
                ((e0 >> WINDOW) & MASK) as usize,
                ((e1 >> WINDOW) & MASK) as usize,
            );
            let c = pair_load(
                r2,
                ((e0 >> (2 * WINDOW)) & MASK) as usize,
                ((e1 >> (2 * WINDOW)) & MASK) as usize,
            );
            let d = pair_load(
                r3,
                ((e0 >> (3 * WINDOW)) & MASK) as usize,
                ((e1 >> (3 * WINDOW)) & MASK) as usize,
            );
            let e = pair_load(
                r4,
                ((e0 >> (4 * WINDOW)) & MASK) as usize,
                ((e1 >> (4 * WINDOW)) & MASK) as usize,
            );
            let f = pair_load(
                r5,
                ((e0 >> (5 * WINDOW)) & MASK) as usize,
                ((e1 >> (5 * WINDOW)) & MASK) as usize,
            );
            let ab = mul_vec_256(a, b, poly);
            let cd = mul_vec_256(c, d, poly);
            let ef = mul_vec_256(e, f, poly);
            let abcd = mul_vec_256(ab, cd, poly);
            store_256(out.as_mut_ptr().add(i), mul_vec_256(abcd, ef, poly));
            i += 2;
        }
        if i < len {
            let poly128 = _mm256_castsi256_si128(poly);
            let exp = exponents[i];
            let a = load_128(r0.add((exp & MASK) as usize));
            let b = load_128(r1.add(((exp >> WINDOW) & MASK) as usize));
            let c = load_128(r2.add(((exp >> (2 * WINDOW)) & MASK) as usize));
            let d = load_128(r3.add(((exp >> (3 * WINDOW)) & MASK) as usize));
            let e = load_128(r4.add(((exp >> (4 * WINDOW)) & MASK) as usize));
            let f = load_128(r5.add(((exp >> (5 * WINDOW)) & MASK) as usize));
            let ab = mul_vec_128(a, b, poly128);
            let cd = mul_vec_128(c, d, poly128);
            let ef = mul_vec_128(e, f, poly128);
            let abcd = mul_vec_128(ab, cd, poly128);
            store_128(out.as_mut_ptr().add(i), mul_vec_128(abcd, ef, poly128));
        }
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn ring_switch_packed_round_256(
    words: &[u64],
    weights: &[F128],
    lookup: &[F128; 256],
    width: usize,
) -> [F128; 2] {
    unsafe {
        let per_word = 64 / width;
        if per_word < 4 || !per_word.is_multiple_of(4) {
            return ring_switch_packed_round_128(words, weights, lookup, width);
        }
        let mut e_lo = _mm256_setzero_si256();
        let mut e_m = _mm256_setzero_si256();
        let mut e_hi = _mm256_setzero_si256();
        let mut q_lo = _mm256_setzero_si256();
        let mut q_m = _mm256_setzero_si256();
        let mut q_hi = _mm256_setzero_si256();
        let lptr = lookup.as_ptr();
        for (&word, wchunk) in words.iter().zip(weights.chunks_exact(per_word)) {
            let mut bits = word;
            let wptr = wchunk.as_ptr();
            for p in (0..per_word).step_by(4) {
                let a0_0 = load_128(lptr.add(usize::from(bits as u8)));
                let a1_0 = load_128(lptr.add(usize::from((bits >> width) as u8)));
                bits >>= 2 * width;
                let a0_1 = load_128(lptr.add(usize::from(bits as u8)));
                let a1_1 = load_128(lptr.add(usize::from((bits >> width) as u8)));
                bits >>= 2 * width;

                let a0 = _mm256_set_m128i(a0_1, a0_0);
                let a1 = _mm256_set_m128i(a1_1, a1_0);
                let wp0 = load_256(wptr.add(p));
                let wp1 = load_256(wptr.add(p + 2));
                let w0 = _mm256_permute2x128_si256::<0x20>(wp0, wp1);
                let w1 = _mm256_permute2x128_si256::<0x31>(wp0, wp1);
                let da = _mm256_xor_si256(a0, a1);
                let dw = _mm256_xor_si256(w0, w1);
                e_lo = _mm256_xor_si256(e_lo, _mm256_clmulepi64_epi128::<0x00>(a0, w0));
                e_hi = _mm256_xor_si256(e_hi, _mm256_clmulepi64_epi128::<0x11>(a0, w0));
                q_lo = _mm256_xor_si256(q_lo, _mm256_clmulepi64_epi128::<0x00>(da, dw));
                q_hi = _mm256_xor_si256(q_hi, _mm256_clmulepi64_epi128::<0x11>(da, dw));
                {
                    let a0x = _mm256_xor_si256(a0, _mm256_srli_si256::<8>(a0));
                    let w0x = _mm256_xor_si256(w0, _mm256_srli_si256::<8>(w0));
                    let dax = _mm256_xor_si256(da, _mm256_srli_si256::<8>(da));
                    let dwx = _mm256_xor_si256(dw, _mm256_srli_si256::<8>(dw));
                    e_m = _mm256_xor_si256(e_m, _mm256_clmulepi64_epi128::<0x00>(a0x, w0x));
                    q_m = _mm256_xor_si256(q_m, _mm256_clmulepi64_epi128::<0x00>(dax, dwx));
                }
            }
        }
        let poly = poly_128();
        let e_lo128 = fold_256_to_128(e_lo);
        let e_m128 = fold_256_to_128(e_m);
        let e_hi128 = fold_256_to_128(e_hi);
        let q_lo128 = fold_256_to_128(q_lo);
        let q_m128 = fold_256_to_128(q_m);
        let q_hi128 = fold_256_to_128(q_hi);
        let ec = { _mm_xor_si128(e_m128, _mm_xor_si128(e_lo128, e_hi128)) };
        let qc = { _mm_xor_si128(q_m128, _mm_xor_si128(q_lo128, q_hi128)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(e_lo128, ec, e_hi128, poly))),
            F128::from_bits(to_u128(reduce_cross_128(q_lo128, qc, q_hi128, poly))),
        ]
    }
}

#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn ring_switch_bind_and_packed_round_256(
    words: &[u64],
    weights: &mut [F128],
    x: F128,
    lookup: &[F128; 256],
    width: usize,
) -> [F128; 2] {
    unsafe {
        let per_word = 64 / width;
        if per_word < 4 || !per_word.is_multiple_of(4) {
            return ring_switch_bind_and_packed_round_128(words, weights, x, lookup, width);
        }
        let poly = poly_256();
        let vx = broadcast_256(x);
        let vx_xor = _mm256_xor_si256(vx, _mm256_srli_si256::<8>(vx));
        let mut e_lo = _mm256_setzero_si256();
        let mut e_m = _mm256_setzero_si256();
        let mut e_hi = _mm256_setzero_si256();
        let mut q_lo = _mm256_setzero_si256();
        let mut q_m = _mm256_setzero_si256();
        let mut q_hi = _mm256_setzero_si256();
        let lptr = lookup.as_ptr();
        let wptr = weights.as_mut_ptr();
        let interp = |lo: __m256i, hi: __m256i| -> __m256i {
            _mm256_xor_si256(
                lo,
                mul_const_256(_mm256_xor_si256(lo, hi), vx, vx_xor, poly),
            )
        };
        let mut out_idx = 0usize;
        for &word in words {
            let mut bits = word;
            for _ in (0..per_word).step_by(4) {
                let in_idx = 2 * out_idx;
                let r0 = load_256(wptr.add(in_idx));
                let r1 = load_256(wptr.add(in_idx + 2));
                let r2 = load_256(wptr.add(in_idx + 4));
                let r3 = load_256(wptr.add(in_idx + 6));
                let wp0 = interp(
                    _mm256_permute2x128_si256::<0x20>(r0, r1),
                    _mm256_permute2x128_si256::<0x31>(r0, r1),
                );
                let wp1 = interp(
                    _mm256_permute2x128_si256::<0x20>(r2, r3),
                    _mm256_permute2x128_si256::<0x31>(r2, r3),
                );
                store_256(wptr.add(out_idx), wp0);
                store_256(wptr.add(out_idx + 2), wp1);
                out_idx += 4;

                let a0_0 = load_128(lptr.add(usize::from(bits as u8)));
                let a1_0 = load_128(lptr.add(usize::from((bits >> width) as u8)));
                bits >>= 2 * width;
                let a0_1 = load_128(lptr.add(usize::from(bits as u8)));
                let a1_1 = load_128(lptr.add(usize::from((bits >> width) as u8)));
                bits >>= 2 * width;
                let a0 = _mm256_set_m128i(a0_1, a0_0);
                let a1 = _mm256_set_m128i(a1_1, a1_0);
                let w0 = _mm256_permute2x128_si256::<0x20>(wp0, wp1);
                let w1 = _mm256_permute2x128_si256::<0x31>(wp0, wp1);
                let da = _mm256_xor_si256(a0, a1);
                let dw = _mm256_xor_si256(w0, w1);
                e_lo = _mm256_xor_si256(e_lo, _mm256_clmulepi64_epi128::<0x00>(a0, w0));
                e_hi = _mm256_xor_si256(e_hi, _mm256_clmulepi64_epi128::<0x11>(a0, w0));
                q_lo = _mm256_xor_si256(q_lo, _mm256_clmulepi64_epi128::<0x00>(da, dw));
                q_hi = _mm256_xor_si256(q_hi, _mm256_clmulepi64_epi128::<0x11>(da, dw));
                {
                    let a0x = _mm256_xor_si256(a0, _mm256_srli_si256::<8>(a0));
                    let w0x = _mm256_xor_si256(w0, _mm256_srli_si256::<8>(w0));
                    let dax = _mm256_xor_si256(da, _mm256_srli_si256::<8>(da));
                    let dwx = _mm256_xor_si256(dw, _mm256_srli_si256::<8>(dw));
                    e_m = _mm256_xor_si256(e_m, _mm256_clmulepi64_epi128::<0x00>(a0x, w0x));
                    q_m = _mm256_xor_si256(q_m, _mm256_clmulepi64_epi128::<0x00>(dax, dwx));
                }
            }
        }
        let poly128 = _mm256_castsi256_si128(poly);
        let e_lo128 = fold_256_to_128(e_lo);
        let e_m128 = fold_256_to_128(e_m);
        let e_hi128 = fold_256_to_128(e_hi);
        let q_lo128 = fold_256_to_128(q_lo);
        let q_m128 = fold_256_to_128(q_m);
        let q_hi128 = fold_256_to_128(q_hi);
        let ec = { _mm_xor_si128(e_m128, _mm_xor_si128(e_lo128, e_hi128)) };
        let qc = { _mm_xor_si128(q_m128, _mm_xor_si128(q_lo128, q_hi128)) };
        [
            F128::from_bits(to_u128(reduce_cross_128(e_lo128, ec, e_hi128, poly128))),
            F128::from_bits(to_u128(reduce_cross_128(q_lo128, qc, q_hi128, poly128))),
        ]
    }
}

/// Fused 2-fold GKR `CrossSums` row update in 256-bit VEX AVX2+VPCLMULQDQ (4 YMMs per `i`!).
#[allow(clippy::too_many_arguments)]
#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn gkr_cross_sums_2fold_256(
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
        let poly = poly_256();
        let sc0 = broadcast_256(scale0);
        let sc0x = _mm256_xor_si256(sc0, _mm256_srli_si256::<8>(sc0));
        let sc1 = broadcast_256(scale1);
        let sc1x = _mm256_xor_si256(sc1, _mm256_srli_si256::<8>(sc1));

        let mut r0v = [_mm256_setzero_si256(); 4];
        let mut r0x = [_mm256_setzero_si256(); 4];
        let mut r1v = [_mm256_setzero_si256(); 4];
        let mut r1x = [_mm256_setzero_si256(); 4];
        for p in 0..4 {
            let v0 = load_256(right0.as_ptr().add(2 * p));
            let v1 = load_256(right1.as_ptr().add(2 * p));
            r0v[p] = v0;
            r0x[p] = _mm256_xor_si256(v0, _mm256_srli_si256::<8>(v0));
            r1v[p] = v1;
            r1x[p] = _mm256_xor_si256(v1, _mm256_srli_si256::<8>(v1));

            let rs = load_256(right_sums.as_ptr().add(2 * p));
            let rsx = _mm256_xor_si256(rs, _mm256_srli_si256::<8>(rs));
            let sr = _mm256_xor_si256(
                mul_const_256(v0, sc0, sc0x, poly),
                mul_const_256(v1, sc1, sc1x, poly),
            );
            let srx = _mm256_xor_si256(sr, _mm256_srli_si256::<8>(sr));
            let plo = _mm256_clmulepi64_epi128::<0x00>(sr, rs);
            let pmid = _mm256_clmulepi64_epi128::<0x00>(srx, rsx);
            let phi = _mm256_clmulepi64_epi128::<0x11>(sr, rs);
            acc_right[2 * p].raw_mut()[0] ^= to_u128(_mm256_castsi256_si128(plo));
            acc_right[2 * p].raw_mut()[1] ^= to_u128(_mm256_castsi256_si128(pmid));
            acc_right[2 * p].raw_mut()[2] ^= to_u128(_mm256_castsi256_si128(phi));
            acc_right[2 * p + 1].raw_mut()[0] ^= to_u128(_mm256_extracti128_si256::<1>(plo));
            acc_right[2 * p + 1].raw_mut()[1] ^= to_u128(_mm256_extracti128_si256::<1>(pmid));
            acc_right[2 * p + 1].raw_mut()[2] ^= to_u128(_mm256_extracti128_si256::<1>(phi));
        }

        for i in 0..8 {
            let l0 = broadcast_256(left0[i]);
            let l0x = _mm256_xor_si256(l0, _mm256_srli_si256::<8>(l0));
            let l1 = broadcast_256(left1[i]);
            let l1x = _mm256_xor_si256(l1, _mm256_srli_si256::<8>(l1));

            let lsum = _mm_xor_si128(_mm256_castsi256_si128(l0), _mm256_castsi256_si128(l1));
            let lsumx = _mm_xor_si128(lsum, _mm_srli_si128::<8>(lsum));
            let ls = load_128(left_sums.as_ptr().add(i));
            let lsx = _mm_xor_si128(ls, _mm_srli_si128::<8>(ls));
            acc_left[i].raw_mut()[0] ^= to_u128(_mm_clmulepi64_si128::<0x00>(lsum, ls));
            acc_left[i].raw_mut()[1] ^= to_u128(_mm_clmulepi64_si128::<0x00>(lsumx, lsx));
            acc_left[i].raw_mut()[2] ^= to_u128(_mm_clmulepi64_si128::<0x11>(lsum, ls));

            for p in 0..4 {
                let clo = _mm256_xor_si256(
                    _mm256_clmulepi64_epi128::<0x00>(l0, r0v[p]),
                    _mm256_clmulepi64_epi128::<0x00>(l1, r1v[p]),
                );
                let chi = _mm256_xor_si256(
                    _mm256_clmulepi64_epi128::<0x11>(l0, r0v[p]),
                    _mm256_clmulepi64_epi128::<0x11>(l1, r1v[p]),
                );
                let cmid = _mm256_xor_si256(
                    _mm256_clmulepi64_epi128::<0x00>(l0x, r0x[p]),
                    _mm256_clmulepi64_epi128::<0x00>(l1x, r1x[p]),
                );
                let ccross = _mm256_xor_si256(cmid, _mm256_xor_si256(clo, chi));
                let coeff = reduce_cross_256(clo, ccross, chi, poly);
                let coeffx = _mm256_xor_si256(coeff, _mm256_srli_si256::<8>(coeff));
                let inter = load_256(intersections[i].as_ptr().add(2 * p));
                let interx = _mm256_xor_si256(inter, _mm256_srli_si256::<8>(inter));
                let plo = _mm256_clmulepi64_epi128::<0x00>(coeff, inter);
                let pmid = _mm256_clmulepi64_epi128::<0x00>(coeffx, interx);
                let phi = _mm256_clmulepi64_epi128::<0x11>(coeff, inter);
                acc_cross[i][2 * p].raw_mut()[0] ^= to_u128(_mm256_castsi256_si128(plo));
                acc_cross[i][2 * p].raw_mut()[1] ^= to_u128(_mm256_castsi256_si128(pmid));
                acc_cross[i][2 * p].raw_mut()[2] ^= to_u128(_mm256_castsi256_si128(phi));
                acc_cross[i][2 * p + 1].raw_mut()[0] ^= to_u128(_mm256_extracti128_si256::<1>(plo));
                acc_cross[i][2 * p + 1].raw_mut()[1] ^=
                    to_u128(_mm256_extracti128_si256::<1>(pmid));
                acc_cross[i][2 * p + 1].raw_mut()[2] ^= to_u128(_mm256_extracti128_si256::<1>(phi));
            }
        }
    }
}

/// Fused strip update for `BinaryEvaluation::evaluate_blocks` in 256-bit VEX AVX2+VPCLMULQDQ.
#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn eval_blocks_product_strip_256(
    left_acc: &mut [u128; 3],
    right_acc: &mut [u128; 3],
    p_w: &[F128],
    g_w: &[F128],
    left_v: &[F128],
    right_v: &[F128],
) {
    unsafe {
        let len = p_w.len();
        let poly = poly_256();
        let mut l_lo = _mm256_setzero_si256();
        let mut l_m = _mm256_setzero_si256();
        let mut l_hi = _mm256_setzero_si256();
        let mut r_lo = _mm256_setzero_si256();
        let mut r_m = _mm256_setzero_si256();
        let mut r_hi = _mm256_setzero_si256();
        let mut i = 0;
        while i + 2 <= len {
            let pw = load_256(p_w.as_ptr().add(i));
            let gw = load_256(g_w.as_ptr().add(i));
            let lv = load_256(left_v.as_ptr().add(i));
            let rv = load_256(right_v.as_ptr().add(i));
            let pg = mul_vec_256(pw, gw, poly);

            l_lo = _mm256_xor_si256(l_lo, _mm256_clmulepi64_epi128::<0x00>(pw, lv));
            l_hi = _mm256_xor_si256(l_hi, _mm256_clmulepi64_epi128::<0x11>(pw, lv));
            r_lo = _mm256_xor_si256(r_lo, _mm256_clmulepi64_epi128::<0x00>(pg, rv));
            r_hi = _mm256_xor_si256(r_hi, _mm256_clmulepi64_epi128::<0x11>(pg, rv));
            {
                let pwx = _mm256_xor_si256(pw, _mm256_srli_si256::<8>(pw));
                let lvx = _mm256_xor_si256(lv, _mm256_srli_si256::<8>(lv));
                let pgx = _mm256_xor_si256(pg, _mm256_srli_si256::<8>(pg));
                let rvx = _mm256_xor_si256(rv, _mm256_srli_si256::<8>(rv));
                l_m = _mm256_xor_si256(l_m, _mm256_clmulepi64_epi128::<0x00>(pwx, lvx));
                r_m = _mm256_xor_si256(r_m, _mm256_clmulepi64_epi128::<0x00>(pgx, rvx));
            }
            i += 2;
        }
        let mut l_lo128 = fold_256_to_128(l_lo);
        let mut l_m128 = fold_256_to_128(l_m);
        let mut l_hi128 = fold_256_to_128(l_hi);
        let mut r_lo128 = fold_256_to_128(r_lo);
        let mut r_m128 = fold_256_to_128(r_m);
        let mut r_hi128 = fold_256_to_128(r_hi);
        if i < len {
            let poly128 = _mm256_castsi256_si128(poly);
            let pw = load_128(p_w.as_ptr().add(i));
            let gw = load_128(g_w.as_ptr().add(i));
            let lv = load_128(left_v.as_ptr().add(i));
            let rv = load_128(right_v.as_ptr().add(i));
            let pg = mul_vec_128(pw, gw, poly128);
            l_lo128 = _mm_xor_si128(l_lo128, _mm_clmulepi64_si128::<0x00>(pw, lv));
            l_hi128 = _mm_xor_si128(l_hi128, _mm_clmulepi64_si128::<0x11>(pw, lv));
            r_lo128 = _mm_xor_si128(r_lo128, _mm_clmulepi64_si128::<0x00>(pg, rv));
            r_hi128 = _mm_xor_si128(r_hi128, _mm_clmulepi64_si128::<0x11>(pg, rv));
            {
                let pwx = _mm_xor_si128(pw, _mm_srli_si128::<8>(pw));
                let lvx = _mm_xor_si128(lv, _mm_srli_si128::<8>(lv));
                let pgx = _mm_xor_si128(pg, _mm_srli_si128::<8>(pg));
                let rvx = _mm_xor_si128(rv, _mm_srli_si128::<8>(rv));
                l_m128 = _mm_xor_si128(l_m128, _mm_clmulepi64_si128::<0x00>(pwx, lvx));
                r_m128 = _mm_xor_si128(r_m128, _mm_clmulepi64_si128::<0x00>(pgx, rvx));
            }
        }

        left_acc[0] ^= to_u128(l_lo128);
        left_acc[1] ^= to_u128(l_m128);
        left_acc[2] ^= to_u128(l_hi128);
        right_acc[0] ^= to_u128(r_lo128);
        right_acc[1] ^= to_u128(r_m128);
        right_acc[2] ^= to_u128(r_hi128);
    }
}

/// Fused batch computation of `out_r[k] = g_lo[k]*g_hi * l_lo[k]*l_hi * eta` etc. for
/// `gate_coefficients` and `Block::evaluate_at`.
#[target_feature(enable = "avx2,vpclmulqdq")]
pub(crate) unsafe fn triple_products_4_256(
    g_lo: [F128; 4],
    g_hi: F128,
    l_lo: [F128; 4],
    l_hi: F128,
) -> ([F128; 4], [F128; 4], [F128; 4]) {
    unsafe {
        let poly = poly_256();
        let vgh = broadcast_256(g_hi);
        let vghx = _mm256_xor_si256(vgh, _mm256_srli_si256::<8>(vgh));
        let vlh = broadcast_256(l_hi);
        let vlhx = _mm256_xor_si256(vlh, _mm256_srli_si256::<8>(vlh));

        let g0 = mul_const_256(load_256(g_lo.as_ptr()), vgh, vghx, poly);
        let g1 = mul_const_256(load_256(g_lo.as_ptr().add(2)), vgh, vghx, poly);
        let l0 = mul_const_256(load_256(l_lo.as_ptr()), vlh, vlhx, poly);
        let l1 = mul_const_256(load_256(l_lo.as_ptr().add(2)), vlh, vlhx, poly);
        let r0 = mul_vec_256(g0, l0, poly);
        let r1 = mul_vec_256(g1, l1, poly);

        let mut gs = [F128::ZERO; 4];
        let mut ls = [F128::ZERO; 4];
        let mut rs = [F128::ZERO; 4];
        store_256(gs.as_mut_ptr(), g0);
        store_256(gs.as_mut_ptr().add(2), g1);
        store_256(ls.as_mut_ptr(), l0);
        store_256(ls.as_mut_ptr().add(2), l1);
        store_256(rs.as_mut_ptr(), r0);
        store_256(rs.as_mut_ptr().add(2), r1);
        (gs, ls, rs)
    }
}

// ============================================================================
// BitLinearMap: VEX-256 GFNI (`avx2,gfni`) and AVX2 `vpshufb` (ZERO AVX-512!)
// ============================================================================

/// Transpose 8 consecutive `F128` elements (`src[0..8]`) into 8 `__m128i` pairs
/// where `out[k]` has byte `2*k` of all 8 elements in its low 64 bits and byte
/// `2*k + 1` of all 8 elements in its high 64 bits.
#[inline]
#[target_feature(enable = "avx2")]
unsafe fn transpose_8x16_in(src: *const F128) -> [__m128i; 8] {
    unsafe {
        let a0 = _mm256_loadu_si256(src.cast::<__m256i>());
        let a1 = _mm256_loadu_si256(src.add(2).cast::<__m256i>());
        let a2 = _mm256_loadu_si256(src.add(4).cast::<__m256i>());
        let a3 = _mm256_loadu_si256(src.add(6).cast::<__m256i>());

        let x0 = _mm256_permute2x128_si256::<0x20>(a0, a2); // [e0 | e4]
        let x1 = _mm256_permute2x128_si256::<0x31>(a0, a2); // [e1 | e5]
        let x2 = _mm256_permute2x128_si256::<0x20>(a1, a3); // [e2 | e6]
        let x3 = _mm256_permute2x128_si256::<0x31>(a1, a3); // [e3 | e7]

        let s0 = _mm256_unpacklo_epi8(x0, x1);
        let s1 = _mm256_unpackhi_epi8(x0, x1);
        let s2 = _mm256_unpacklo_epi8(x2, x3);
        let s3 = _mm256_unpackhi_epi8(x2, x3);

        let t0 = _mm256_unpacklo_epi16(s0, s2);
        let t1 = _mm256_unpackhi_epi16(s0, s2);
        let t2 = _mm256_unpacklo_epi16(s1, s3);
        let t3 = _mm256_unpackhi_epi16(s1, s3);

        let lo0 = _mm256_castsi256_si128(t0);
        let hi0 = _mm256_extracti128_si256::<1>(t0);
        let lo1 = _mm256_castsi256_si128(t1);
        let hi1 = _mm256_extracti128_si256::<1>(t1);
        let lo2 = _mm256_castsi256_si128(t2);
        let hi2 = _mm256_extracti128_si256::<1>(t2);
        let lo3 = _mm256_castsi256_si128(t3);
        let hi3 = _mm256_extracti128_si256::<1>(t3);

        [
            _mm_unpacklo_epi32(lo0, hi0),
            _mm_unpackhi_epi32(lo0, hi0),
            _mm_unpacklo_epi32(lo1, hi1),
            _mm_unpackhi_epi32(lo1, hi1),
            _mm_unpacklo_epi32(lo2, hi2),
            _mm_unpackhi_epi32(lo2, hi2),
            _mm_unpacklo_epi32(lo3, hi3),
            _mm_unpackhi_epi32(lo3, hi3),
        ]
    }
}

/// 2 KiB GFNI matrix plan for evaluating a GF(2)-linear map `F128 -> F128`
/// using pure VEX-256 `vgf2p8affineqb` (`avx2,gfni`, zero AVX-512).
#[repr(C, align(32))]
pub(crate) struct BitLinearGfni {
    // mats[g][k] holds 4 8x8 GF(2) affine matrices for input byte `g`:
    //   k=0: output bytes [0, 2, 8, 10]
    //   k=1: output bytes [1, 3, 9, 11]
    //   k=2: output bytes [4, 6, 12, 14]
    //   k=3: output bytes [5, 7, 13, 15]
    mats: [[[u64; 4]; 4]; 16],
    groups: usize,
}

impl BitLinearGfni {
    pub(crate) fn from_tables(tables: &[[F128; 256]]) -> Self {
        const OUT_ORDER: [[usize; 4]; 4] =
            [[0, 2, 8, 10], [1, 3, 9, 11], [4, 6, 12, 14], [5, 7, 13, 15]];
        let groups = tables.len().min(16);
        let mut mats = [[[0u64; 4]; 4]; 16];
        for g in 0..groups {
            let basis: [[u8; 16]; 8] = core::array::from_fn(|k| tables[g][1 << k].to_bytes());
            for (k, &out_bytes) in OUT_ORDER.iter().enumerate() {
                for (q, &o) in out_bytes.iter().enumerate() {
                    let mut rows = [0u8; 8];
                    for (bit_in, b_bytes) in basis.iter().enumerate() {
                        let out_b = b_bytes[o];
                        for bit_out in 0..8 {
                            if (out_b >> bit_out) & 1 != 0 {
                                rows[7 - bit_out] |= 1 << bit_in;
                            }
                        }
                    }
                    mats[g][k][q] = u64::from_le_bytes(rows);
                }
            }
        }
        Self { mats, groups }
    }
}

#[inline]
#[target_feature(enable = "avx2,gfni")]
unsafe fn bit_linear_8_gfni(plan: &BitLinearGfni, src: *const F128, dst: *mut F128) {
    unsafe {
        let u = transpose_8x16_in(src);
        let mut acc0 = _mm256_setzero_si256();
        let mut acc1 = _mm256_setzero_si256();
        let mut acc2 = _mm256_setzero_si256();
        let mut acc3 = _mm256_setzero_si256();

        for g in 0..plan.groups {
            let pair = u[g >> 1];
            let xg = if (g & 1) == 0 {
                _mm256_broadcastq_epi64(pair)
            } else {
                _mm256_broadcastq_epi64(_mm_unpackhi_epi64(pair, pair))
            };
            let mptr = plan.mats[g].as_ptr().cast::<__m256i>();
            let m0 = _mm256_load_si256(mptr);
            let m1 = _mm256_load_si256(mptr.add(1));
            let m2 = _mm256_load_si256(mptr.add(2));
            let m3 = _mm256_load_si256(mptr.add(3));
            acc0 = _mm256_xor_si256(acc0, _mm256_gf2p8affine_epi64_epi8::<0>(xg, m0));
            acc1 = _mm256_xor_si256(acc1, _mm256_gf2p8affine_epi64_epi8::<0>(xg, m1));
            acc2 = _mm256_xor_si256(acc2, _mm256_gf2p8affine_epi64_epi8::<0>(xg, m2));
            acc3 = _mm256_xor_si256(acc3, _mm256_gf2p8affine_epi64_epi8::<0>(xg, m3));
        }

        let p0 = _mm256_unpacklo_epi8(acc0, acc1);
        let p1 = _mm256_unpackhi_epi8(acc0, acc1);
        let p2 = _mm256_unpacklo_epi8(acc2, acc3);
        let p3 = _mm256_unpackhi_epi8(acc2, acc3);

        let q0 = _mm256_unpacklo_epi16(p0, p1);
        let q1 = _mm256_unpackhi_epi16(p0, p1);
        let q2 = _mm256_unpacklo_epi16(p2, p3);
        let q3 = _mm256_unpackhi_epi16(p2, p3);

        let r0 = _mm256_unpacklo_epi32(q0, q2);
        let r1 = _mm256_unpackhi_epi32(q0, q2);
        let r2 = _mm256_unpacklo_epi32(q1, q3);
        let r3 = _mm256_unpackhi_epi32(q1, q3);

        for (m, r) in [r0, r1, r2, r3].into_iter().enumerate() {
            let lo = _mm256_castsi256_si128(r);
            let hi = _mm256_extracti128_si256::<1>(r);
            _mm_storeu_si128(dst.add(2 * m).cast::<__m128i>(), _mm_unpacklo_epi64(lo, hi));
            _mm_storeu_si128(
                dst.add(2 * m + 1).cast::<__m128i>(),
                _mm_unpackhi_epi64(lo, hi),
            );
        }
    }
}

#[target_feature(enable = "avx2,gfni")]
pub(crate) unsafe fn bit_linear_apply_gfni(plan: &BitLinearGfni, input: &[F128], out: &mut [F128]) {
    unsafe {
        debug_assert_eq!(input.len(), out.len());
        let len = input.len();
        let mut i = 0;
        while i + 8 <= len {
            bit_linear_8_gfni(plan, input.as_ptr().add(i), out.as_mut_ptr().add(i));
            i += 8;
        }
        let rem = len - i;
        if rem > 0 {
            let mut in_buf = [F128::ZERO; 8];
            let mut out_buf = [F128::ZERO; 8];
            in_buf[..rem].copy_from_slice(&input[i..]);
            bit_linear_8_gfni(plan, in_buf.as_ptr(), out_buf.as_mut_ptr());
            out[i..].copy_from_slice(&out_buf[..rem]);
        }
    }
}

/// 8 KiB nibble-table plan for evaluating a GF(2)-linear map `F128 -> F128`
/// using pure VEX-256 AVX2 `vpshufb` (zero AVX-512, L1d-resident).
#[repr(C, align(32))]
pub(crate) struct BitLinearAvx2 {
    // nib_tables[2*g + 0] = low nibble of byte g; nib_tables[2*g + 1] = high nibble of byte g.
    // nib_tables[n][k] packs [output byte k LUT (16B) | output byte k+8 LUT (16B)].
    nib_tables: [[[[u8; 16]; 2]; 8]; 32],
    groups: usize,
}

impl BitLinearAvx2 {
    pub(crate) fn from_tables(tables: &[[F128; 256]]) -> Self {
        let groups = tables.len().min(16);
        let mut nib_tables = [[[[0u8; 16]; 2]; 8]; 32];
        for g in 0..groups {
            for nib in 0..16 {
                let lo_bytes = tables[g][nib].to_bytes();
                let hi_bytes = tables[g][nib << 4].to_bytes();
                for k in 0..8 {
                    nib_tables[2 * g][k][0][nib] = lo_bytes[k];
                    nib_tables[2 * g][k][1][nib] = lo_bytes[k + 8];
                    nib_tables[2 * g + 1][k][0][nib] = hi_bytes[k];
                    nib_tables[2 * g + 1][k][1][nib] = hi_bytes[k + 8];
                }
            }
        }
        Self { nib_tables, groups }
    }
}

#[inline]
#[target_feature(enable = "avx2")]
unsafe fn bit_linear_16_avx2(plan: &BitLinearAvx2, src: *const F128, dst: *mut F128) {
    unsafe {
        let ua = transpose_8x16_in(src);
        let ub = transpose_8x16_in(src.add(8));
        let mask_0f = _mm_set1_epi8(0x0f);
        let mut acc = [_mm256_setzero_si256(); 8];

        for g in 0..plan.groups {
            let k = g >> 1;
            let raw = if (g & 1) == 0 {
                _mm_unpacklo_epi64(ua[k], ub[k])
            } else {
                _mm_unpackhi_epi64(ua[k], ub[k])
            };
            let lo_idx = _mm256_broadcastsi128_si256(_mm_and_si128(raw, mask_0f));
            let hi_idx =
                _mm256_broadcastsi128_si256(_mm_and_si128(_mm_srli_epi16::<4>(raw), mask_0f));

            let lo_ptr = plan.nib_tables[2 * g].as_ptr().cast::<__m256i>();
            let hi_ptr = plan.nib_tables[2 * g + 1].as_ptr().cast::<__m256i>();
            for (out_k, acc_k) in acc.iter_mut().enumerate() {
                let tl = _mm256_load_si256(lo_ptr.add(out_k));
                let th = _mm256_load_si256(hi_ptr.add(out_k));
                let vl = _mm256_shuffle_epi8(tl, lo_idx);
                let vh = _mm256_shuffle_epi8(th, hi_idx);
                *acc_k = _mm256_xor_si256(*acc_k, _mm256_xor_si256(vl, vh));
            }
        }

        // Transpose 16 output bytes x 16 elements back to 16 contiguous F128s.
        let s0 = _mm256_unpacklo_epi8(acc[0], acc[1]);
        let s1 = _mm256_unpackhi_epi8(acc[0], acc[1]);
        let s2 = _mm256_unpacklo_epi8(acc[2], acc[3]);
        let s3 = _mm256_unpackhi_epi8(acc[2], acc[3]);
        let s4 = _mm256_unpacklo_epi8(acc[4], acc[5]);
        let s5 = _mm256_unpackhi_epi8(acc[4], acc[5]);
        let s6 = _mm256_unpacklo_epi8(acc[6], acc[7]);
        let s7 = _mm256_unpackhi_epi8(acc[6], acc[7]);

        let t0 = _mm256_unpacklo_epi16(s0, s2);
        let t1 = _mm256_unpackhi_epi16(s0, s2);
        let t2 = _mm256_unpacklo_epi16(s1, s3);
        let t3 = _mm256_unpackhi_epi16(s1, s3);
        let t4 = _mm256_unpacklo_epi16(s4, s6);
        let t5 = _mm256_unpackhi_epi16(s4, s6);
        let t6 = _mm256_unpacklo_epi16(s5, s7);
        let t7 = _mm256_unpackhi_epi16(s5, s7);

        let u = [
            _mm256_unpacklo_epi32(t0, t4),
            _mm256_unpackhi_epi32(t0, t4),
            _mm256_unpacklo_epi32(t1, t5),
            _mm256_unpackhi_epi32(t1, t5),
            _mm256_unpacklo_epi32(t2, t6),
            _mm256_unpackhi_epi32(t2, t6),
            _mm256_unpacklo_epi32(t3, t7),
            _mm256_unpackhi_epi32(t3, t7),
        ];

        for (m, v) in u.into_iter().enumerate() {
            let lo = _mm256_castsi256_si128(v);
            let hi = _mm256_extracti128_si256::<1>(v);
            _mm_storeu_si128(dst.add(2 * m).cast::<__m128i>(), _mm_unpacklo_epi64(lo, hi));
            _mm_storeu_si128(
                dst.add(2 * m + 1).cast::<__m128i>(),
                _mm_unpackhi_epi64(lo, hi),
            );
        }
    }
}

#[target_feature(enable = "avx2")]
pub(crate) unsafe fn bit_linear_apply_avx2(plan: &BitLinearAvx2, input: &[F128], out: &mut [F128]) {
    unsafe {
        debug_assert_eq!(input.len(), out.len());
        let len = input.len();
        let mut i = 0;
        while i + 16 <= len {
            bit_linear_16_avx2(plan, input.as_ptr().add(i), out.as_mut_ptr().add(i));
            i += 16;
        }
        let rem = len - i;
        if rem > 0 {
            let mut in_buf = [F128::ZERO; 16];
            let mut out_buf = [F128::ZERO; 16];
            in_buf[..rem].copy_from_slice(&input[i..]);
            bit_linear_16_avx2(plan, in_buf.as_ptr(), out_buf.as_mut_ptr());
            out[i..].copy_from_slice(&out_buf[..rem]);
        }
    }
}
