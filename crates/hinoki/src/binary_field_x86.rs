//! Pure-XMM 128-bit PCLMULQDQ and 256-bit VEX AVX2+VPCLMULQDQ kernels for
//! `GF(2^128)` modulo `X^128 + X^7 + X^2 + X + 1`.
//!
//! The safe wrappers in `binary_field` check operand lengths and use kernels
//! only when the build target guarantees their CPU features.
//! The 256-bit paths also need PCLMULQDQ to process tails. Each 128-bit
//! load reads one field element. Each 256-bit load reads two.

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

// 256-bit VEX AVX2 + VPCLMULQDQ helpers (STRICTLY ZERO AVX-512!)

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn load_256(p: *const F128) -> __m256i {
    unsafe { _mm256_loadu_si256(p.cast::<__m256i>()) }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn store_256(p: *mut F128, v: __m256i) {
    unsafe { _mm256_storeu_si256(p.cast::<__m256i>(), v) }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn broadcast_256(v: F128) -> __m256i {
    unsafe { _mm256_broadcastsi128_si256(from_u128(v.bits())) }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn poly_256() -> __m256i {
    _mm256_set_epi64x(0, 0x87, 0, 0x87)
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn fold_256_to_128(v: __m256i) -> __m128i {
    _mm_xor_si128(_mm256_castsi256_si128(v), _mm256_extracti128_si256::<1>(v))
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn reduce_cross_256(lo: __m256i, cross: __m256i, hi: __m256i, poly: __m256i) -> __m256i {
    let upper = _mm256_clmulepi64_epi128::<0x01>(hi, poly);
    let mid2 = _mm256_xor_si256(cross, upper);
    let spill = _mm256_xor_si256(hi, _mm256_srli_si256::<8>(mid2));
    let lower = _mm256_clmulepi64_epi128::<0x00>(spill, poly);
    _mm256_xor_si256(_mm256_xor_si256(lo, lower), _mm256_slli_si256::<8>(mid2))
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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

/// Precompute shifted-scalar R/F vectors `(bc0, bc1)` per 128-bit lane for a
/// fixed scalar `b` (standard-basis analogue of Tarsha Kurdi & Möller, ePrint 2025/2171).
#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn precompute_rf_256(b: __m256i, poly: __m256i) -> (__m256i, __m256i) {
    let t = _mm256_clmulepi64_epi128::<0x01>(b, poly);
    let c = _mm256_xor_si256(_mm256_slli_si256::<8>(b), t);
    (_mm256_unpacklo_epi64(b, c), _mm256_unpackhi_epi64(b, c))
}

/// Constant-multiplier 256-bit (2 x GF(2^128)) multiplication via precomputed
/// shifted-scalar R/F (5 VPCLMULs, 9 instructions, 2 serial VPCLMULs deep vs. 13 / 4 deep).
#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn mul_const_256(a: __m256i, bc0: __m256i, bc1: __m256i, poly: __m256i) -> __m256i {
    let l = _mm256_xor_si256(
        _mm256_clmulepi64_epi128::<0x00>(a, bc0),
        _mm256_clmulepi64_epi128::<0x11>(a, bc0),
    );
    let h = _mm256_xor_si256(
        _mm256_clmulepi64_epi128::<0x00>(a, bc1),
        _mm256_clmulepi64_epi128::<0x11>(a, bc1),
    );
    let red = _mm256_clmulepi64_epi128::<0x01>(h, poly);
    _mm256_xor_si256(_mm256_xor_si256(l, red), _mm256_slli_si256::<8>(h))
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn square_vec_256(a: __m256i, poly: __m256i) -> __m256i {
    let lo = _mm256_clmulepi64_epi128::<0x00>(a, a);
    let hi = _mm256_clmulepi64_epi128::<0x11>(a, a);
    {
        let upper = _mm256_clmulepi64_epi128::<0x01>(hi, poly);
        let spill = _mm256_xor_si256(hi, _mm256_srli_si256::<8>(upper));
        let lower = _mm256_clmulepi64_epi128::<0x00>(spill, poly);
        _mm256_xor_si256(_mm256_xor_si256(lo, lower), _mm256_slli_si256::<8>(upper))
    }
}

// The 256-bit kernels use two independent 128-bit lanes.

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn mul_slices_256(a: &[F128], b: &[F128], out: &mut [F128]) {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        debug_assert_eq!(a.len(), out.len());
        let poly = poly_256();
        let len = a.len();
        let mut i = 0;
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn mul_assign_slice_256(a: &mut [F128], b: &[F128]) {
    unsafe {
        debug_assert_eq!(a.len(), b.len());
        let poly = poly_256();
        let len = a.len();
        let mut i = 0;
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn square_slice_256(src: &[F128], dst: &mut [F128]) {
    unsafe {
        debug_assert_eq!(src.len(), dst.len());
        let poly = poly_256();
        let len = src.len();
        let mut i = 0;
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn mul_scalar_into_256(src: &[F128], dst: &mut [F128], scalar: F128) {
    unsafe {
        debug_assert_eq!(src.len(), dst.len());
        let poly = poly_256();
        let (vs, vs_xor) = precompute_rf_256(broadcast_256(scalar), poly);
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn mul_scalar_in_place_256(data: &mut [F128], scalar: F128) {
    unsafe {
        let poly = poly_256();
        let (vs, vs_xor) = precompute_rf_256(broadcast_256(scalar), poly);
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn mul_and_xor_scalar_256(lo: &mut [F128], hi: &mut [F128], scalar: F128) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        let poly = poly_256();
        let (vs, vs_xor) = precompute_rf_256(broadcast_256(scalar), poly);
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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
        let (vs, vs_xor) = precompute_rf_256(broadcast_256(scalar), poly);
        let len = lo.len();
        let mut i = 0;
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn bind_pairs_256(values: &mut [F128], x: F128) {
    unsafe {
        let half = values.len() / 2;
        let poly = poly_256();
        let (vx, vx_xor) = precompute_rf_256(broadcast_256(x), poly);
        let ptr = values.as_mut_ptr();
        let mut i = 0;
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn bind_halves_256(lo: &mut [F128], hi: &[F128], x: F128) {
    unsafe {
        debug_assert_eq!(lo.len(), hi.len());
        let poly = poly_256();
        let (vx, vx_xor) = precompute_rf_256(broadcast_256(x), poly);
        let len = lo.len();
        let mut i = 0;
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn fold_sumcheck_dot_round_256(
    left: &mut [F128],
    right: &mut [F128],
    at: F128,
) -> [F128; 2] {
    unsafe {
        debug_assert_eq!(left.len(), right.len());
        let len = left.len();
        let poly = poly_256();
        let (vx, vx_xor) = precompute_rf_256(broadcast_256(at), poly);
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn batch_weights_256(weights: &mut [F128], gamma: &[F128], rows: &[Vec<F128>]) {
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn batch_interleaved_256(
    weights: &mut [F128],
    gamma0: F128,
    factors: &[(Vec<F128>, Vec<F128>)],
    lanes: usize,
) {
    unsafe {
        if lanes < 2 || !lanes.is_multiple_of(2) {
            batch_interleaved_128(weights, gamma0, factors, lanes);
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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
        let (vx, vx_xor) = precompute_rf_256(broadcast_256(challenge), poly);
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
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn coset_twiddle_product_256<const SHORT: bool>(
    value: __m256i,
    twiddle: __m256i,
    twiddle_xor: __m256i,
    poly: __m256i,
) -> __m256i {
    unsafe {
        if SHORT {
            let low = _mm256_clmulepi64_epi128::<0x00>(value, twiddle);
            let high = _mm256_clmulepi64_epi128::<0x01>(value, twiddle);
            // A short twiddle has no high limb product. The spill from
            // the cross product needs one fold, as in the portable path.
            let spill = _mm256_clmulepi64_epi128::<0x01>(high, poly);
            _mm256_xor_si256(low, _mm256_xor_si256(_mm256_slli_si256::<8>(high), spill))
        } else {
            mul_const_256(value, twiddle, twiddle_xor, poly)
        }
    }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn coset_two_stage_256(
    block: &mut [F128],
    high: F128,
    low_left: F128,
    low_right: F128,
    poly: __m256i,
) {
    // Twiddles depend on the public coset and block. Select once per block.
    unsafe {
        if (low_left.bits() | low_right.bits()) >> 64 != 0 {
            coset_two_stage_256_inner::<false, false>(block, high, low_left, low_right, poly);
        } else if high.low_limb().is_some() {
            coset_two_stage_256_inner::<true, true>(block, high, low_left, low_right, poly);
        } else {
            coset_two_stage_256_inner::<false, true>(block, high, low_left, low_right, poly);
        }
    }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn coset_two_stage_256_inner<const SHORT_HIGH: bool, const SHORT_LOW: bool>(
    block: &mut [F128],
    high: F128,
    low_left: F128,
    low_right: F128,
    poly: __m256i,
) {
    unsafe {
        let n = block.len() / 4;
        if n < 2 {
            coset_two_stage_128_inner::<SHORT_HIGH, SHORT_LOW>(
                block,
                high,
                low_left,
                low_right,
                _mm256_castsi256_si128(poly),
            );
            return;
        }
        let (vh, vh_x) = precompute_rf_256(broadcast_256(high), poly);
        let (vll, vll_x) = precompute_rf_256(broadcast_256(low_left), poly);
        let (vlr, vlr_x) = precompute_rf_256(broadcast_256(low_right), poly);
        let ptr = block.as_mut_ptr();
        let mut k = 0;
        while k + 2 <= n {
            let a = load_256(ptr.add(k));
            let b = load_256(ptr.add(n + k));
            let c = load_256(ptr.add(2 * n + k));
            let d = load_256(ptr.add(3 * n + k));
            let upper_a = _mm256_xor_si256(
                a,
                coset_twiddle_product_256::<SHORT_HIGH>(c, vh, vh_x, poly),
            );
            let upper_b = _mm256_xor_si256(
                b,
                coset_twiddle_product_256::<SHORT_HIGH>(d, vh, vh_x, poly),
            );
            let upper_c = _mm256_xor_si256(upper_a, c);
            let upper_d = _mm256_xor_si256(upper_b, d);
            let out_a = _mm256_xor_si256(
                upper_a,
                coset_twiddle_product_256::<SHORT_LOW>(upper_b, vll, vll_x, poly),
            );
            let out_b = _mm256_xor_si256(out_a, upper_b);
            let out_c = _mm256_xor_si256(
                upper_c,
                coset_twiddle_product_256::<SHORT_LOW>(upper_d, vlr, vlr_x, poly),
            );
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
                coset_twiddle_product_128::<SHORT_HIGH>(
                    c,
                    _mm256_castsi256_si128(vh),
                    _mm256_castsi256_si128(vh_x),
                    poly128,
                ),
            );
            let upper_b = _mm_xor_si128(
                b,
                coset_twiddle_product_128::<SHORT_HIGH>(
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
                coset_twiddle_product_128::<SHORT_LOW>(
                    upper_b,
                    _mm256_castsi256_si128(vll),
                    _mm256_castsi256_si128(vll_x),
                    poly128,
                ),
            );
            let out_b = _mm_xor_si128(out_a, upper_b);
            let out_c = _mm_xor_si128(
                upper_c,
                coset_twiddle_product_128::<SHORT_LOW>(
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
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn coset_one_stage_256(block: &mut [F128], twiddle: F128, poly: __m256i) {
    unsafe {
        if twiddle.low_limb().is_some() {
            coset_one_stage_256_inner::<true>(block, twiddle, poly);
        } else {
            coset_one_stage_256_inner::<false>(block, twiddle, poly);
        }
    }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn coset_one_stage_256_inner<const SHORT: bool>(
    block: &mut [F128],
    twiddle: F128,
    poly: __m256i,
) {
    unsafe {
        let half = block.len() / 2;
        if half < 2 {
            coset_one_stage_128_inner::<SHORT>(block, twiddle, _mm256_castsi256_si128(poly));
            return;
        }
        let (vt, vt_x) = precompute_rf_256(broadcast_256(twiddle), poly);
        let ptr = block.as_mut_ptr();
        let mut k = 0;
        while k + 2 <= half {
            let a = load_256(ptr.add(k));
            let b = load_256(ptr.add(half + k));
            let out_a = _mm256_xor_si256(a, coset_twiddle_product_256::<SHORT>(b, vt, vt_x, poly));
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
                coset_twiddle_product_128::<SHORT>(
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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

/// 256-bit vectorized `Powers::word_images_batch`: 2 exponents per YMM.
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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

#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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
        let (vx, vx_xor) = precompute_rf_256(broadcast_256(x), poly);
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
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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
        let (sc0, sc0x) = precompute_rf_256(broadcast_256(scale0), poly);
        let (sc1, sc1x) = precompute_rf_256(broadcast_256(scale1), poly);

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
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn triple_products_4_256(
    g_lo: [F128; 4],
    g_hi: F128,
    l_lo: [F128; 4],
    l_hi: F128,
) -> ([F128; 4], [F128; 4], [F128; 4]) {
    unsafe {
        let poly = poly_256();
        let (vgh, vghx) = precompute_rf_256(broadcast_256(g_hi), poly);
        let (vlh, vlhx) = precompute_rf_256(broadcast_256(l_hi), poly);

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

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
fn select_run_weights<const TERMS: u8>(g: __m256i, l: __m256i, r: __m256i) -> __m256i {
    let mut weight = _mm256_setzero_si256();
    if TERMS & 1 != 0 {
        weight = _mm256_xor_si256(weight, g);
    }
    if TERMS & 2 != 0 {
        weight = _mm256_xor_si256(weight, l);
    }
    if TERMS & 4 != 0 {
        weight = _mm256_xor_si256(weight, r);
    }
    weight
}

/// Seed the three disjoint destination ranges of a segment of a carry run.
/// Each low-weight slice and destination must have the same nonzero even
/// length. The term masks select contributions from the gate, its left
/// factor and its right factor in bits zero through two.
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(crate) unsafe fn accumulate_carry_row<const CARRY: u8, const X: u8, const SUM: u8>(
    (g, gh): (&[F128], F128),
    (l, lh): (&[F128], F128),
    carry: &mut [F128],
    x: &mut [F128],
    sum: &mut [F128],
    previous: F128,
) -> F128 {
    debug_assert!(
        g.len() >= 2
            && g.len() % 2 == 0
            && g.len() == l.len()
            && g.len() == carry.len()
            && g.len() == x.len()
            && g.len() == sum.len()
    );
    unsafe {
        let poly = poly_256();
        let (gh, ghx) = precompute_rf_256(broadcast_256(gh), poly);
        let (lh, lhx) = precompute_rf_256(broadcast_256(lh), poly);
        let mut previous = broadcast_256(previous);
        for i in (0..g.len()).step_by(2) {
            let g = mul_const_256(load_256(g.as_ptr().add(i)), gh, ghx, poly);
            let l = mul_const_256(load_256(l.as_ptr().add(i)), lh, lhx, poly);
            let r = mul_vec_256(g, l, poly);
            let c = select_run_weights::<CARRY>(g, l, r);
            let a = select_run_weights::<X>(g, l, r);
            let b = select_run_weights::<SUM>(g, l, r);
            // Put the previous gate's weight before this pair's first one.
            let shifted = _mm256_permute2x128_si256::<0x21>(previous, g);
            let c = _mm256_xor_si256(c, shifted);
            previous = g;
            for (dst, weight) in [
                (carry.as_mut_ptr(), c),
                (x.as_mut_ptr(), a),
                (sum.as_mut_ptr(), b),
            ] {
                let dst = dst.add(i);
                store_256(dst, _mm256_xor_si256(load_256(dst), weight));
            }
        }
        F128::from_bits(transmute::<__m128i, u128>(_mm256_extracti128_si256::<1>(
            previous,
        )))
    }
}
