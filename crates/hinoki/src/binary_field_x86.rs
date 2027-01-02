//! Pure-XMM 128-bit PCLMULQDQ kernels for `GF(2^128)` modulo
//! `X^128 + X^7 + X^2 + X + 1`.
//!
//! Used for single-element scalar operations (avoiding wide-register warmup)
//! and as a runtime fallback on x86-64 CPUs with PCLMULQDQ but without AVX2.
//! Wider 256-bit and 512-bit batch kernels live in `binary_field_simd`.

#![allow(unsafe_code)]

use core::arch::x86_64::*;
use core::mem::transmute;

use crate::binary_field::{F128, ProductSum};

// 128-bit SSE2 + PCLMULQDQ helpers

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
    _mm_set_epi64x(0, 0x87)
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
    let upper = _mm_clmulepi64_si128::<0x01>(hi, poly);
    let mid2 = _mm_xor_si128(cross, upper);
    let spill = _mm_xor_si128(hi, _mm_srli_si128::<8>(mid2));
    let lower = _mm_clmulepi64_si128::<0x00>(spill, poly);
    _mm_xor_si128(_mm_xor_si128(lo, lower), _mm_slli_si128::<8>(mid2))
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

/// Precompute shifted-scalar R/F vectors `(bc0, bc1)` for a fixed scalar `b`
/// (the standard-basis analogue of Tarsha Kurdi & Möller, ePrint 2025/2171,
/// Lemmas 2-3): `c = X^64 * b mod (X^128 + 0x87) = (b0 * X^64) ^ (b1 * 0x87)`,
/// `bc0 = [b0, c0]`, `bc1 = [b1, c1]`.
///
/// When `b` is short (`b1 == 0`), `c0 == 0` so `bc0 == b`, allowing `bc0` to
/// be passed directly to the short-twiddle fast path.
#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn precompute_rf_128(b: __m128i, poly: __m128i) -> (__m128i, __m128i) {
    let t = _mm_clmulepi64_si128::<0x01>(b, poly);
    let c = _mm_xor_si128(_mm_slli_si128::<8>(b), t);
    (_mm_unpacklo_epi64(b, c), _mm_unpackhi_epi64(b, c))
}

/// Constant-multiplier 128-bit multiplication via precomputed shifted-scalar
/// R/F (5 PCLMULs, 9 instructions, 2 serial PCLMULs deep vs. 13 instructions / 4 deep for Karatsuba).
#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn mul_const_128(a: __m128i, bc0: __m128i, bc1: __m128i, poly: __m128i) -> __m128i {
    let l = _mm_xor_si128(
        _mm_clmulepi64_si128::<0x00>(a, bc0),
        _mm_clmulepi64_si128::<0x11>(a, bc0),
    );
    let h = _mm_xor_si128(
        _mm_clmulepi64_si128::<0x00>(a, bc1),
        _mm_clmulepi64_si128::<0x11>(a, bc1),
    );
    let red = _mm_clmulepi64_si128::<0x01>(h, poly);
    _mm_xor_si128(_mm_xor_si128(l, red), _mm_slli_si128::<8>(h))
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn square_vec_128(a: __m128i, poly: __m128i) -> __m128i {
    let lo = _mm_clmulepi64_si128::<0x00>(a, a);
    let hi = _mm_clmulepi64_si128::<0x11>(a, a);
    {
        let upper = _mm_clmulepi64_si128::<0x01>(hi, poly);
        let spill = _mm_xor_si128(hi, _mm_srli_si128::<8>(upper));
        let lower = _mm_clmulepi64_si128::<0x00>(spill, poly);
        _mm_xor_si128(_mm_xor_si128(lo, lower), _mm_slli_si128::<8>(upper))
    }
}

// The caller checks PCLMULQDQ once before entering a kernel.

#[inline]
#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn mul_128(a: u128, b: u128) -> u128 {
    unsafe {
        let poly = poly_128();
        to_u128(mul_vec_128(from_u128(a), from_u128(b), poly))
    }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn square_128(a: u128) -> u128 {
    unsafe {
        let poly = poly_128();
        to_u128(square_vec_128(from_u128(a), poly))
    }
}

#[inline]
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

#[inline]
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

/// Accumulate one product into Karatsuba `[lo, mid, hi]`.
///
/// Inlined, so that an accumulator the caller holds in a local stays in
/// vector registers between products, and a single product costs neither a
/// call nor the slice loop of [`add_pairs_128`].
#[inline]
#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn add_product_128(acc: &mut [u128; 3], a: F128, b: F128) {
    unsafe {
        let va = load_128(&a);
        let vb = load_128(&b);
        let ax = _mm_xor_si128(va, _mm_srli_si128::<8>(va));
        let bx = _mm_xor_si128(vb, _mm_srli_si128::<8>(vb));
        let parts = [
            _mm_clmulepi64_si128::<0x00>(va, vb),
            _mm_clmulepi64_si128::<0x00>(ax, bx),
            _mm_clmulepi64_si128::<0x11>(va, vb),
        ];
        let acc = acc.as_mut_ptr().cast::<__m128i>();
        for (i, part) in parts.into_iter().enumerate() {
            let sum = _mm_xor_si128(_mm_loadu_si128(acc.add(i)), part);
            _mm_storeu_si128(acc.add(i), sum);
        }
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
        let (bc0, bc1) = precompute_rf_128(from_u128(scalar.bits()), poly);
        for i in 0..src.len() {
            let va = load_128(src.as_ptr().add(i));
            store_128(dst.as_mut_ptr().add(i), mul_const_128(va, bc0, bc1, poly));
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn mul_scalar_in_place_128(data: &mut [F128], scalar: F128) {
    unsafe {
        let poly = poly_128();
        let (bc0, bc1) = precompute_rf_128(from_u128(scalar.bits()), poly);
        for i in 0..data.len() {
            let va = load_128(data.as_ptr().add(i));
            store_128(data.as_mut_ptr().add(i), mul_const_128(va, bc0, bc1, poly));
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn mul_and_xor_scalar_128(lo: &mut [F128], hi: &mut [F128], scalar: F128) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        let poly = poly_128();
        let (bc0, bc1) = precompute_rf_128(from_u128(scalar.bits()), poly);
        for i in 0..lo.len() {
            let va = load_128(lo.as_ptr().add(i));
            let vh = mul_const_128(va, bc0, bc1, poly);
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
        let (bc0, bc1) = precompute_rf_128(from_u128(scalar.bits()), poly);
        for i in 0..lo.len() {
            let vlo = load_128(lo.as_ptr().add(i));
            let vhi = load_128(hi.as_ptr().add(i));
            let p = mul_const_128(vhi, bc0, bc1, poly);
            store_128(out.as_mut_ptr().add(i), _mm_xor_si128(vlo, p));
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn bind_pairs_128(values: &mut [F128], x: F128) {
    unsafe {
        let half = values.len() / 2;
        let poly = poly_128();
        let (bc0, bc1) = precompute_rf_128(from_u128(x.bits()), poly);
        let ptr = values.as_mut_ptr();
        for i in 0..half {
            let lo = load_128(ptr.add(2 * i));
            let hi = load_128(ptr.add(2 * i + 1));
            let diff = _mm_xor_si128(lo, hi);
            let res = _mm_xor_si128(lo, mul_const_128(diff, bc0, bc1, poly));
            store_128(ptr.add(i), res);
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
pub(crate) unsafe fn bind_halves_128(lo: &mut [F128], hi: &[F128], x: F128) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        let poly = poly_128();
        let (bc0, bc1) = precompute_rf_128(from_u128(x.bits()), poly);
        for i in 0..lo.len() {
            let vlo = load_128(lo.as_ptr().add(i));
            let vhi = load_128(hi.as_ptr().add(i));
            let diff = _mm_xor_si128(vlo, vhi);
            let res = _mm_xor_si128(vlo, mul_const_128(diff, bc0, bc1, poly));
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
        let (vx, vx_xor) = precompute_rf_128(from_u128(at.bits()), poly);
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
pub(crate) unsafe fn batch_weights_128(weights: &mut [F128], gamma: &[F128], rows: &[Vec<F128>]) {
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
pub(crate) unsafe fn batch_interleaved_128(
    weights: &mut [F128],
    gamma0: F128,
    factors: &[(Vec<F128>, Vec<F128>)],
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
        let (vx, vx_xor) = precompute_rf_128(from_u128(challenge.bits()), poly);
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
unsafe fn coset_twiddle_product_128<const SHORT: bool>(
    value: __m128i,
    twiddle: __m128i,
    twiddle_xor: __m128i,
    poly: __m128i,
) -> __m128i {
    unsafe {
        if SHORT {
            let low = _mm_clmulepi64_si128::<0x00>(value, twiddle);
            let high = _mm_clmulepi64_si128::<0x01>(value, twiddle);
            // A short twiddle has no high limb product. The spill from
            // the cross product needs one fold, as in the portable path.
            let spill = _mm_clmulepi64_si128::<0x01>(high, poly);
            _mm_xor_si128(low, _mm_xor_si128(_mm_slli_si128::<8>(high), spill))
        } else {
            mul_const_128(value, twiddle, twiddle_xor, poly)
        }
    }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn coset_two_stage_128(
    block: &mut [F128],
    high: F128,
    low_left: F128,
    low_right: F128,
    poly: __m128i,
) {
    // Twiddles depend on the public coset and block. Select once per block.
    unsafe {
        if (low_left.bits() | low_right.bits()) >> 64 != 0 {
            coset_two_stage_128_inner::<false, false>(block, high, low_left, low_right, poly);
        } else if high.low_limb().is_some() {
            coset_two_stage_128_inner::<true, true>(block, high, low_left, low_right, poly);
        } else {
            coset_two_stage_128_inner::<false, true>(block, high, low_left, low_right, poly);
        }
    }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn coset_two_stage_128_inner<const SHORT_HIGH: bool, const SHORT_LOW: bool>(
    block: &mut [F128],
    high: F128,
    low_left: F128,
    low_right: F128,
    poly: __m128i,
) {
    unsafe {
        let n = block.len() / 4;
        let (vh, vh_x) = precompute_rf_128(from_u128(high.bits()), poly);
        let (vll, vll_x) = precompute_rf_128(from_u128(low_left.bits()), poly);
        let (vlr, vlr_x) = precompute_rf_128(from_u128(low_right.bits()), poly);
        let ptr = block.as_mut_ptr();
        for k in 0..n {
            let a = load_128(ptr.add(k));
            let b = load_128(ptr.add(n + k));
            let c = load_128(ptr.add(2 * n + k));
            let d = load_128(ptr.add(3 * n + k));
            let upper_a = _mm_xor_si128(
                a,
                coset_twiddle_product_128::<SHORT_HIGH>(c, vh, vh_x, poly),
            );
            let upper_b = _mm_xor_si128(
                b,
                coset_twiddle_product_128::<SHORT_HIGH>(d, vh, vh_x, poly),
            );
            let upper_c = _mm_xor_si128(upper_a, c);
            let upper_d = _mm_xor_si128(upper_b, d);
            let out_a = _mm_xor_si128(
                upper_a,
                coset_twiddle_product_128::<SHORT_LOW>(upper_b, vll, vll_x, poly),
            );
            let out_b = _mm_xor_si128(out_a, upper_b);
            let out_c = _mm_xor_si128(
                upper_c,
                coset_twiddle_product_128::<SHORT_LOW>(upper_d, vlr, vlr_x, poly),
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
#[target_feature(enable = "pclmulqdq")]
unsafe fn coset_one_stage_128(block: &mut [F128], twiddle: F128, poly: __m128i) {
    unsafe {
        if twiddle.low_limb().is_some() {
            coset_one_stage_128_inner::<true>(block, twiddle, poly);
        } else {
            coset_one_stage_128_inner::<false>(block, twiddle, poly);
        }
    }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn coset_one_stage_128_inner<const SHORT: bool>(
    block: &mut [F128],
    twiddle: F128,
    poly: __m128i,
) {
    unsafe {
        let half = block.len() / 2;
        let (vt, vt_x) = precompute_rf_128(from_u128(twiddle.bits()), poly);
        let ptr = block.as_mut_ptr();
        for k in 0..half {
            let a = load_128(ptr.add(k));
            let b = load_128(ptr.add(half + k));
            let out_a = _mm_xor_si128(a, coset_twiddle_product_128::<SHORT>(b, vt, vt_x, poly));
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
        let (vx, vx_xor) = precompute_rf_128(from_u128(x.bits()), poly);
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
        let half = weights.len() / 2;
        while out_idx < half {
            let w = interp(
                load_128(wptr.add(2 * out_idx)),
                load_128(wptr.add(2 * out_idx + 1)),
            );
            store_128(wptr.add(out_idx), w);
            out_idx += 1;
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
        let (sc0, sc0x) = precompute_rf_128(from_u128(scale0.bits()), poly);
        let (sc1, sc1x) = precompute_rf_128(from_u128(scale1.bits()), poly);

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
                // coeff = reduce(l0*r0 + l1*r1) (one reduction for both folds)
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
        let (vgh, vghx) = precompute_rf_128(from_u128(g_hi.bits()), poly);
        let (vlh, vlhx) = precompute_rf_128(from_u128(l_hi.bits()), poly);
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
