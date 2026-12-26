//! Pure-XMM 128-bit PCLMULQDQ and VEX-256 AVX2+VPCLMULQDQ kernels for
//! binary circuit projection (`Block::evaluate_at`, `Block::propagate`,
//! grouped `combine`, and `Shared::evaluate_templates`).
//!
//! Strictly zero AVX-512 instructions: every function uses only `pclmulqdq`,
//! `avx2`, or `avx2,pclmulqdq,vpclmulqdq` (VEX-256), never `avx512f`/`avx512vl`.

#![allow(unsafe_code, unused_unsafe)]

use core::arch::x86_64::*;
use core::mem::transmute;
use std::sync::Arc;

use super::{
    COMPACT_FEEDBACK, LEFT_FEEDBACK, LEFT_SUM, PRODUCT, RIGHT_FEEDBACK, RUN, execute::Components,
};
use crate::binary_field::F128 as F;

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn load_128(p: *const F) -> __m128i {
    unsafe { _mm_loadu_si128(p.cast::<__m128i>()) }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn store_128(p: *mut F, v: __m128i) {
    unsafe { _mm_storeu_si128(p.cast::<__m128i>(), v) }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn xor_store_128(p: *mut F, v: __m128i) {
    unsafe {
        let cur = _mm_loadu_si128(p.cast::<__m128i>());
        _mm_storeu_si128(p.cast::<__m128i>(), _mm_xor_si128(cur, v));
    }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn from_f(v: F) -> __m128i {
    unsafe { transmute(v.bits()) }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn to_f(v: __m128i) -> F {
    F::from_bits(unsafe { transmute::<__m128i, u128>(v) })
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn poly_128() -> __m128i {
    unsafe { _mm_set_epi64x(0, 0x87) }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn reduce_cross_128(lo: __m128i, cross: __m128i, hi: __m128i, poly: __m128i) -> __m128i {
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
unsafe fn mul_vec_128(a: __m128i, b: __m128i, poly: __m128i) -> __m128i {
    unsafe {
        let lo = _mm_clmulepi64_si128::<0x00>(a, b);
        let hi = _mm_clmulepi64_si128::<0x11>(a, b);
        let ax = _mm_xor_si128(a, _mm_srli_si128::<8>(a));
        let bx = _mm_xor_si128(b, _mm_srli_si128::<8>(b));
        let mid = _mm_clmulepi64_si128::<0x00>(ax, bx);
        let cross = _mm_xor_si128(mid, _mm_xor_si128(lo, hi));
        reduce_cross_128(lo, cross, hi, poly)
    }
}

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
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn load_256(p: *const F) -> __m256i {
    unsafe { _mm256_loadu_si256(p.cast::<__m256i>()) }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn store_256(p: *mut F, v: __m256i) {
    unsafe { _mm256_storeu_si256(p.cast::<__m256i>(), v) }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn xor_store_256(p: *mut F, v: __m256i) {
    unsafe {
        let cur = _mm256_loadu_si256(p.cast::<__m256i>());
        _mm256_storeu_si256(p.cast::<__m256i>(), _mm256_xor_si256(cur, v));
    }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn broadcast_256(v: F) -> __m256i {
    unsafe { _mm256_broadcastsi128_si256(from_f(v)) }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn poly_256() -> __m256i {
    unsafe { _mm256_set_epi64x(0, 0x87, 0, 0x87) }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn fold_256_to_128(v: __m256i) -> __m128i {
    unsafe { _mm_xor_si128(_mm256_castsi256_si128(v), _mm256_extracti128_si256::<1>(v)) }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn reduce_cross_256(lo: __m256i, cross: __m256i, hi: __m256i, poly: __m256i) -> __m256i {
    unsafe {
        let upper = _mm256_clmulepi64_epi128::<0x01>(hi, poly);
        let mid2 = _mm256_xor_si256(cross, upper);
        let spill = _mm256_xor_si256(hi, _mm256_srli_si256::<8>(mid2));
        let lower = _mm256_clmulepi64_epi128::<0x00>(spill, poly);
        _mm256_xor_si256(_mm256_xor_si256(lo, lower), _mm256_slli_si256::<8>(mid2))
    }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn mul_vec_256(a: __m256i, b: __m256i, poly: __m256i) -> __m256i {
    unsafe {
        let lo = _mm256_clmulepi64_epi128::<0x00>(a, b);
        let hi = _mm256_clmulepi64_epi128::<0x11>(a, b);
        let ax = _mm256_xor_si256(a, _mm256_srli_si256::<8>(a));
        let bx = _mm256_xor_si256(b, _mm256_srli_si256::<8>(b));
        let mid = _mm256_clmulepi64_epi128::<0x00>(ax, bx);
        let cross = _mm256_xor_si256(mid, _mm256_xor_si256(lo, hi));
        reduce_cross_256(lo, cross, hi, poly)
    }
}

#[inline]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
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
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
unsafe fn run_weights_256(kind: u32, g: __m256i, l: __m256i, r: __m256i) -> [__m256i; 3] {
    unsafe {
        match kind {
            LEFT_SUM => [_mm256_xor_si256(l, r), _mm256_xor_si256(g, r), l],
            LEFT_FEEDBACK => [_mm256_xor_si256(g, r), _mm256_xor_si256(l, r), l],
            RIGHT_FEEDBACK => [_mm256_xor_si256(g, l), _mm256_xor_si256(l, r), r],
            COMPACT_FEEDBACK => [r, _mm256_xor_si256(g, _mm256_xor_si256(l, r)), l],
            _ => unreachable!("only compiler-generated runs are evaluated"),
        }
    }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn run_weights_128(kind: u32, g: __m128i, l: __m128i, r: __m128i) -> [__m128i; 3] {
    unsafe {
        match kind {
            LEFT_SUM => [_mm_xor_si128(l, r), _mm_xor_si128(g, r), l],
            LEFT_FEEDBACK => [_mm_xor_si128(g, r), _mm_xor_si128(l, r), l],
            RIGHT_FEEDBACK => [_mm_xor_si128(g, l), _mm_xor_si128(l, r), r],
            COMPACT_FEEDBACK => [r, _mm_xor_si128(g, _mm_xor_si128(l, r)), l],
            _ => unreachable!("only compiler-generated runs are evaluated"),
        }
    }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn add_compact_f_128(work: &mut [F], short: &[u32], g: __m128i, l: __m128i, r: __m128i) {
    unsafe {
        let idx0 = (short[0] & !PRODUCT) as usize;
        assert!(idx0 < work.len());
        xor_store_128(work.as_mut_ptr().add(idx0), g);
        if short[1] & PRODUCT != 0 {
            let (sum, other) = if short[2] & PRODUCT == 0 {
                (l, r)
            } else {
                (r, l)
            };
            let idx1 = (short[1] & !PRODUCT) as usize;
            let idx2 = (short[2] & !PRODUCT) as usize;
            assert!(idx1 < work.len() && idx2 < work.len());
            xor_store_128(work.as_mut_ptr().add(idx1), _mm_xor_si128(g, other));
            xor_store_128(work.as_mut_ptr().add(idx2), sum);
            if short[3] != u32::MAX {
                let idx3 = short[3] as usize;
                assert!(idx3 < work.len());
                xor_store_128(work.as_mut_ptr().add(idx3), _mm_xor_si128(l, r));
            }
            return;
        }
        let idx1 = short[1] as usize;
        let idx2 = short[2] as usize;
        let idx3 = short[3] as usize;
        assert!(idx1 < work.len() && idx2 < work.len() && idx3 < work.len());
        let glr = _mm_xor_si128(g, _mm_xor_si128(l, r));
        xor_store_128(work.as_mut_ptr().add(idx1), glr);
        xor_store_128(work.as_mut_ptr().add(idx2), l);
        xor_store_128(work.as_mut_ptr().add(idx3), r);
    }
}

#[inline]
#[target_feature(enable = "pclmulqdq")]
unsafe fn scatter_f_128(code: &mut &[u32], work: &mut [F], weight: __m128i) -> bool {
    unsafe {
        let header = (*code)[0];
        let (indices, rest) = (*code)[1..].split_at((header & !PRODUCT) as usize);
        *code = rest;
        let wptr = work.as_mut_ptr();
        let wlen = work.len();
        for &idx in indices {
            let idx = idx as usize;
            assert!(idx < wlen);
            xor_store_128(wptr.add(idx), weight);
        }
        header & PRODUCT != 0
    }
}

/// Hoisted VEX-256 AVX2+VPCLMULQDQ gate evaluator for `C = F` with factored
/// equality tables `(g_lo, g_hi)` and `(l_lo, l_hi)`.
#[allow(clippy::too_many_arguments)]
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(super) unsafe fn evaluate_at_f_vpclmul256(
    pages: &[Arc<[u32]>],
    work: &mut [F],
    g_lo: &[F],
    g_hi: &[F],
    l_lo: &[F],
    l_hi: &[F],
    mut i: usize,
    mut p: usize,
) {
    unsafe {
        let g_width = g_lo.len();
        let l_width = l_lo.len();
        debug_assert!(g_width.is_power_of_two() && l_width.is_power_of_two());
        let g_mask = g_width - 1;
        let g_shift = g_width.trailing_zeros();
        let l_mask = l_width - 1;
        let l_shift = l_width.trailing_zeros();

        let poly256 = poly_256();
        let poly128 = _mm256_castsi256_si128(poly256);
        let g_lo_ptr = g_lo.as_ptr();
        let l_lo_ptr = l_lo.as_ptr();

        let mut cur_g_hi = usize::MAX;
        let mut vgh = _mm256_setzero_si256();
        let mut vghx = _mm256_setzero_si256();
        let mut cur_l_hi = usize::MAX;
        let mut vlh = _mm256_setzero_si256();
        let mut vlhx = _mm256_setzero_si256();

        macro_rules! ensure_g_hi {
            ($idx:expr) => {{
                let hi_idx = $idx >> g_shift;
                if hi_idx != cur_g_hi {
                    cur_g_hi = hi_idx;
                    vgh = broadcast_256(g_hi[hi_idx]);
                    vghx = _mm256_xor_si256(vgh, _mm256_srli_si256::<8>(vgh));
                }
            }};
        }
        macro_rules! ensure_l_hi {
            ($idx:expr) => {{
                let hi_idx = $idx >> l_shift;
                if hi_idx != cur_l_hi {
                    cur_l_hi = hi_idx;
                    vlh = broadcast_256(l_hi[hi_idx]);
                    vlhx = _mm256_xor_si256(vlh, _mm256_srli_si256::<8>(vlh));
                }
            }};
        }

        for page in pages {
            let mut code = &page[..];
            while !code.is_empty() {
                if code[0] == PRODUCT {
                    let count = code[1] as usize;
                    let kind = code[2];
                    let out = code[3] as usize;
                    let a = code[4] as usize;
                    let sum = code[5] as usize;
                    assert!(
                        out >= 1
                            && work.len() >= out + count
                            && work.len() >= a + count
                            && work.len() >= sum + count
                    );
                    let wptr = work.as_mut_ptr();
                    let mut prev = _mm_setzero_si128();
                    let mut k = 0usize;
                    while k < count {
                        let gi = i + k;
                        let pi = p + k;
                        let g_off = gi & g_mask;
                        let l_off = pi & l_mask;
                        let span = (count - k).min(g_width - g_off).min(l_width - l_off);
                        ensure_g_hi!(gi);
                        ensure_l_hi!(pi);
                        let mut s = 0usize;
                        while s + 4 <= span {
                            let g0 = mul_const_256(
                                load_256(g_lo_ptr.add(g_off + s)),
                                vgh,
                                vghx,
                                poly256,
                            );
                            let g1 = mul_const_256(
                                load_256(g_lo_ptr.add(g_off + s + 2)),
                                vgh,
                                vghx,
                                poly256,
                            );
                            let l0 = mul_const_256(
                                load_256(l_lo_ptr.add(l_off + s)),
                                vlh,
                                vlhx,
                                poly256,
                            );
                            let l1 = mul_const_256(
                                load_256(l_lo_ptr.add(l_off + s + 2)),
                                vlh,
                                vlhx,
                                poly256,
                            );
                            let r0 = mul_vec_256(g0, l0, poly256);
                            let r1 = mul_vec_256(g1, l1, poly256);
                            let [c0, x0, s0] = run_weights_256(kind, g0, l0, r0);
                            let [c1, x1, s1] = run_weights_256(kind, g1, l1, r1);

                            let prev0 = _mm256_set_m128i(_mm256_castsi256_si128(g0), prev);
                            let prev1 = _mm256_permute2x128_si256::<0x21>(g0, g1);
                            prev = _mm256_extracti128_si256::<1>(g1);

                            let kk = k + s;
                            xor_store_256(wptr.add(out - 1 + kk), _mm256_xor_si256(prev0, c0));
                            xor_store_256(wptr.add(out - 1 + kk + 2), _mm256_xor_si256(prev1, c1));
                            xor_store_256(wptr.add(a + kk), x0);
                            xor_store_256(wptr.add(a + kk + 2), x1);
                            xor_store_256(wptr.add(sum + kk), s0);
                            xor_store_256(wptr.add(sum + kk + 2), s1);
                            s += 4;
                        }
                        if s + 2 <= span {
                            let g0 = mul_const_256(
                                load_256(g_lo_ptr.add(g_off + s)),
                                vgh,
                                vghx,
                                poly256,
                            );
                            let l0 = mul_const_256(
                                load_256(l_lo_ptr.add(l_off + s)),
                                vlh,
                                vlhx,
                                poly256,
                            );
                            let r0 = mul_vec_256(g0, l0, poly256);
                            let [c0, x0, s0] = run_weights_256(kind, g0, l0, r0);
                            let prev0 = _mm256_set_m128i(_mm256_castsi256_si128(g0), prev);
                            prev = _mm256_extracti128_si256::<1>(g0);
                            let kk = k + s;
                            xor_store_256(wptr.add(out - 1 + kk), _mm256_xor_si256(prev0, c0));
                            xor_store_256(wptr.add(a + kk), x0);
                            xor_store_256(wptr.add(sum + kk), s0);
                            s += 2;
                        }
                        if s < span {
                            let gh128 = _mm256_castsi256_si128(vgh);
                            let ghx128 = _mm256_castsi256_si128(vghx);
                            let lh128 = _mm256_castsi256_si128(vlh);
                            let lhx128 = _mm256_castsi256_si128(vlhx);
                            let g0 = mul_const_128(
                                load_128(g_lo_ptr.add(g_off + s)),
                                gh128,
                                ghx128,
                                poly128,
                            );
                            let l0 = mul_const_128(
                                load_128(l_lo_ptr.add(l_off + s)),
                                lh128,
                                lhx128,
                                poly128,
                            );
                            let r0 = mul_vec_128(g0, l0, poly128);
                            let [c0, x0, s0] = run_weights_128(kind, g0, l0, r0);
                            let kk = k + s;
                            xor_store_128(wptr.add(out - 1 + kk), _mm_xor_si128(prev, c0));
                            prev = g0;
                            xor_store_128(wptr.add(a + kk), x0);
                            xor_store_128(wptr.add(sum + kk), s0);
                        }
                        k += span;
                    }
                    if count > 0 {
                        xor_store_128(wptr.add(out + count - 1), prev);
                    }
                    i += count;
                    p += count;
                    code = &code[6..];
                    continue;
                }

                // Batch 4 consecutive single compact gates (carry-save majority runs in add_three).
                if code.len() >= 16
                    && code[0] > PRODUCT
                    && code[4] > PRODUCT
                    && code[8] > PRODUCT
                    && code[12] > PRODUCT
                {
                    let g_off = i & g_mask;
                    let l_off = p & l_mask;
                    if g_off + 4 <= g_width && l_off + 4 <= l_width {
                        ensure_g_hi!(i);
                        ensure_l_hi!(p);
                        let g0 = mul_const_256(load_256(g_lo_ptr.add(g_off)), vgh, vghx, poly256);
                        let g1 =
                            mul_const_256(load_256(g_lo_ptr.add(g_off + 2)), vgh, vghx, poly256);
                        let l0 = mul_const_256(load_256(l_lo_ptr.add(l_off)), vlh, vlhx, poly256);
                        let l1 =
                            mul_const_256(load_256(l_lo_ptr.add(l_off + 2)), vlh, vlhx, poly256);
                        let r0 = mul_vec_256(g0, l0, poly256);
                        let r1 = mul_vec_256(g1, l1, poly256);
                        add_compact_f_128(
                            work,
                            &code[0..4],
                            _mm256_castsi256_si128(g0),
                            _mm256_castsi256_si128(l0),
                            _mm256_castsi256_si128(r0),
                        );
                        add_compact_f_128(
                            work,
                            &code[4..8],
                            _mm256_extracti128_si256::<1>(g0),
                            _mm256_extracti128_si256::<1>(l0),
                            _mm256_extracti128_si256::<1>(r0),
                        );
                        add_compact_f_128(
                            work,
                            &code[8..12],
                            _mm256_castsi256_si128(g1),
                            _mm256_castsi256_si128(l1),
                            _mm256_castsi256_si128(r1),
                        );
                        add_compact_f_128(
                            work,
                            &code[12..16],
                            _mm256_extracti128_si256::<1>(g1),
                            _mm256_extracti128_si256::<1>(l1),
                            _mm256_extracti128_si256::<1>(r1),
                        );
                        i += 4;
                        p += 4;
                        code = &code[16..];
                        continue;
                    }
                }

                // Batch 2 consecutive single compact gates.
                if code.len() >= 8 && code[0] > PRODUCT && code[4] > PRODUCT {
                    let g_off = i & g_mask;
                    let l_off = p & l_mask;
                    if g_off + 2 <= g_width && l_off + 2 <= l_width {
                        ensure_g_hi!(i);
                        ensure_l_hi!(p);
                        let g0 = mul_const_256(load_256(g_lo_ptr.add(g_off)), vgh, vghx, poly256);
                        let l0 = mul_const_256(load_256(l_lo_ptr.add(l_off)), vlh, vlhx, poly256);
                        let r0 = mul_vec_256(g0, l0, poly256);
                        add_compact_f_128(
                            work,
                            &code[0..4],
                            _mm256_castsi256_si128(g0),
                            _mm256_castsi256_si128(l0),
                            _mm256_castsi256_si128(r0),
                        );
                        add_compact_f_128(
                            work,
                            &code[4..8],
                            _mm256_extracti128_si256::<1>(g0),
                            _mm256_extracti128_si256::<1>(l0),
                            _mm256_extracti128_si256::<1>(r0),
                        );
                        i += 2;
                        p += 2;
                        code = &code[8..];
                        continue;
                    }
                }

                ensure_g_hi!(i);
                let g = mul_const_128(
                    load_128(g_lo_ptr.add(i & g_mask)),
                    _mm256_castsi256_si128(vgh),
                    _mm256_castsi256_si128(vghx),
                    poly128,
                );
                i += 1;
                if code[0] & PRODUCT != 0 {
                    ensure_l_hi!(p);
                    let l = mul_const_128(
                        load_128(l_lo_ptr.add(p & l_mask)),
                        _mm256_castsi256_si128(vlh),
                        _mm256_castsi256_si128(vlhx),
                        poly128,
                    );
                    p += 1;
                    let r = mul_vec_128(g, l, poly128);
                    let (short, rest) = code.split_at(4);
                    add_compact_f_128(work, short, g, l, r);
                    code = rest;
                    continue;
                }
                let out_idx = code[0] as usize;
                assert!(out_idx < work.len());
                xor_store_128(work.as_mut_ptr().add(out_idx), g);
                code = &code[1..];
                if scatter_f_128(&mut code, work, g) {
                    ensure_l_hi!(p);
                    let l = mul_const_128(
                        load_128(l_lo_ptr.add(p & l_mask)),
                        _mm256_castsi256_si128(vlh),
                        _mm256_castsi256_si128(vlhx),
                        poly128,
                    );
                    p += 1;
                    let r = mul_vec_128(g, l, poly128);
                    scatter_f_128(&mut code, work, l);
                    scatter_f_128(&mut code, work, r);
                }
            }
        }
    }
}

/// Hoisted 128-bit SSE2+PCLMULQDQ gate evaluator for `C = F` (for CPUs without VPCLMULQDQ).
#[allow(clippy::too_many_arguments)]
#[target_feature(enable = "pclmulqdq")]
pub(super) unsafe fn evaluate_at_f_pclmul128(
    pages: &[Arc<[u32]>],
    work: &mut [F],
    g_lo: &[F],
    g_hi: &[F],
    l_lo: &[F],
    l_hi: &[F],
    mut i: usize,
    mut p: usize,
) {
    unsafe {
        let g_width = g_lo.len();
        let l_width = l_lo.len();
        debug_assert!(g_width.is_power_of_two() && l_width.is_power_of_two());
        let g_mask = g_width - 1;
        let g_shift = g_width.trailing_zeros();
        let l_mask = l_width - 1;
        let l_shift = l_width.trailing_zeros();
        let poly = poly_128();
        let g_lo_ptr = g_lo.as_ptr();
        let l_lo_ptr = l_lo.as_ptr();

        let mut cur_g_hi = usize::MAX;
        let mut gh = _mm_setzero_si128();
        let mut ghx = _mm_setzero_si128();
        let mut cur_l_hi = usize::MAX;
        let mut lh = _mm_setzero_si128();
        let mut lhx = _mm_setzero_si128();

        macro_rules! ensure_g_hi {
            ($idx:expr) => {{
                let hi_idx = $idx >> g_shift;
                if hi_idx != cur_g_hi {
                    cur_g_hi = hi_idx;
                    gh = from_f(g_hi[hi_idx]);
                    ghx = _mm_xor_si128(gh, _mm_srli_si128::<8>(gh));
                }
            }};
        }
        macro_rules! ensure_l_hi {
            ($idx:expr) => {{
                let hi_idx = $idx >> l_shift;
                if hi_idx != cur_l_hi {
                    cur_l_hi = hi_idx;
                    lh = from_f(l_hi[hi_idx]);
                    lhx = _mm_xor_si128(lh, _mm_srli_si128::<8>(lh));
                }
            }};
        }

        for page in pages {
            let mut code = &page[..];
            while !code.is_empty() {
                if code[0] == PRODUCT {
                    let count = code[1] as usize;
                    let kind = code[2];
                    let out = code[3] as usize;
                    let a = code[4] as usize;
                    let sum = code[5] as usize;
                    assert!(
                        out >= 1
                            && work.len() >= out + count
                            && work.len() >= a + count
                            && work.len() >= sum + count
                    );
                    let wptr = work.as_mut_ptr();
                    let mut prev = _mm_setzero_si128();
                    for k in 0..count {
                        let gi = i + k;
                        let pi = p + k;
                        ensure_g_hi!(gi);
                        ensure_l_hi!(pi);
                        let g = mul_const_128(load_128(g_lo_ptr.add(gi & g_mask)), gh, ghx, poly);
                        let l = mul_const_128(load_128(l_lo_ptr.add(pi & l_mask)), lh, lhx, poly);
                        let r = mul_vec_128(g, l, poly);
                        let [c, x, s] = run_weights_128(kind, g, l, r);
                        xor_store_128(wptr.add(out - 1 + k), _mm_xor_si128(prev, c));
                        prev = g;
                        xor_store_128(wptr.add(a + k), x);
                        xor_store_128(wptr.add(sum + k), s);
                    }
                    if count > 0 {
                        xor_store_128(wptr.add(out + count - 1), prev);
                    }
                    i += count;
                    p += count;
                    code = &code[6..];
                    continue;
                }
                ensure_g_hi!(i);
                let g = mul_const_128(load_128(g_lo_ptr.add(i & g_mask)), gh, ghx, poly);
                i += 1;
                if code[0] & PRODUCT != 0 {
                    ensure_l_hi!(p);
                    let l = mul_const_128(load_128(l_lo_ptr.add(p & l_mask)), lh, lhx, poly);
                    p += 1;
                    let r = mul_vec_128(g, l, poly);
                    let (short, rest) = code.split_at(4);
                    add_compact_f_128(work, short, g, l, r);
                    code = rest;
                    continue;
                }
                let out_idx = code[0] as usize;
                assert!(out_idx < work.len());
                xor_store_128(work.as_mut_ptr().add(out_idx), g);
                code = &code[1..];
                if scatter_f_128(&mut code, work, g) {
                    ensure_l_hi!(p);
                    let l = mul_const_128(load_128(l_lo_ptr.add(p & l_mask)), lh, lhx, poly);
                    p += 1;
                    let r = mul_vec_128(g, l, poly);
                    scatter_f_128(&mut code, work, l);
                    scatter_f_128(&mut code, work, r);
                }
            }
        }
    }
}

#[inline]
#[target_feature(enable = "avx2")]
unsafe fn xor_slices_avx2(dst: &mut [F], src: &[F]) {
    unsafe {
        debug_assert_eq!(dst.len(), src.len());
        let len = dst.len();
        let dp = dst.as_mut_ptr().cast::<__m128i>();
        let sp = src.as_ptr().cast::<__m128i>();
        let mut i = 0usize;
        while i + 4 <= len {
            let d0 = _mm256_loadu_si256(dp.add(i).cast::<__m256i>());
            let s0 = _mm256_loadu_si256(sp.add(i).cast::<__m256i>());
            let d1 = _mm256_loadu_si256(dp.add(i + 2).cast::<__m256i>());
            let s1 = _mm256_loadu_si256(sp.add(i + 2).cast::<__m256i>());
            _mm256_storeu_si256(dp.add(i).cast::<__m256i>(), _mm256_xor_si256(d0, s0));
            _mm256_storeu_si256(dp.add(i + 2).cast::<__m256i>(), _mm256_xor_si256(d1, s1));
            i += 4;
        }
        if i + 2 <= len {
            let d0 = _mm256_loadu_si256(dp.add(i).cast::<__m256i>());
            let s0 = _mm256_loadu_si256(sp.add(i).cast::<__m256i>());
            _mm256_storeu_si256(dp.add(i).cast::<__m256i>(), _mm256_xor_si256(d0, s0));
            i += 2;
        }
        if i < len {
            let d0 = _mm_loadu_si128(dp.add(i));
            let s0 = _mm_loadu_si128(sp.add(i));
            _mm_storeu_si128(dp.add(i), _mm_xor_si128(d0, s0));
        }
    }
}

#[inline]
#[target_feature(enable = "avx2")]
unsafe fn propagate_fixed_f_avx2<const N: usize>(code: &mut &[u32], j: &mut usize, work: &mut [F]) {
    unsafe {
        let stride = N + 1;
        let grouped = code.len() >= 4 * stride && (1..4).all(|k| (*code)[k * stride] == N as u32);
        let count = if grouped { 4 } else { 1 };
        let (run, rest) = (*code).split_at(count * stride);
        let wptr = work.as_mut_ptr().cast::<__m128i>();
        let wlen = work.len();
        for k in 0..count {
            *j -= 1;
            let weight = _mm_loadu_si128(wptr.add(*j));
            for s in 0..N {
                let idx = run[k * stride + 1 + s] as usize;
                assert!(idx < wlen);
                let dst = wptr.add(idx);
                _mm_storeu_si128(dst, _mm_xor_si128(_mm_loadu_si128(dst), weight));
            }
        }
        *code = rest;
    }
}

/// Pure AVX2 definition propagation for `C = F`: 256-bit `vpxor` on `RUN`s
/// and 128-bit `vpxor` (single load/store) on fixed-arity and scatter definitions.
#[target_feature(enable = "avx2")]
pub(super) unsafe fn propagate_f_avx2(pages: &[Arc<[u32]>], mut j: usize, work: &mut [F]) {
    unsafe {
        let wlen = work.len();
        for page in pages {
            let mut code = &page[..];
            while !code.is_empty() {
                match code[0] {
                    header if header & RUN != 0 => {
                        let count = code[1] as usize;
                        let (ends, rest) = code[2..].split_at((header & !RUN) as usize);
                        let (below, tail) = work.split_at_mut(j - count);
                        let (source, above) = tail.split_at_mut(count);
                        for &last in ends {
                            let end = last as usize + 1;
                            let dest = if end <= j {
                                &mut below[end - count..end]
                            } else {
                                &mut above[end - j - count..end - j]
                            };
                            xor_slices_avx2(dest, source);
                        }
                        j -= count;
                        code = rest;
                    }
                    2 => propagate_fixed_f_avx2::<2>(&mut code, &mut j, work),
                    3 => propagate_fixed_f_avx2::<3>(&mut code, &mut j, work),
                    4 => propagate_fixed_f_avx2::<4>(&mut code, &mut j, work),
                    5 => propagate_fixed_f_avx2::<5>(&mut code, &mut j, work),
                    6 => propagate_fixed_f_avx2::<6>(&mut code, &mut j, work),
                    _ => {
                        j -= 1;
                        let wptr = work.as_mut_ptr().cast::<__m128i>();
                        let weight = _mm_loadu_si128(wptr.add(j));
                        let header = code[0];
                        let (indices, rest) = code[1..].split_at((header & !PRODUCT) as usize);
                        code = rest;
                        for &idx in indices {
                            let idx = idx as usize;
                            assert!(idx < wlen);
                            let dst = wptr.add(idx);
                            _mm_storeu_si128(dst, _mm_xor_si128(_mm_loadu_si128(dst), weight));
                        }
                    }
                }
            }
        }
    }
}

/// Pure AVX2 definition propagation for `Components<3>` (`Template<3>`).
#[target_feature(enable = "avx2")]
pub(super) unsafe fn propagate_comp3_avx2(
    pages: &[Arc<[u32]>],
    mut j: usize,
    work: &mut [Components<3>],
) {
    unsafe {
        let wlen = work.len();
        for page in pages {
            let mut code = &page[..];
            while !code.is_empty() {
                match code[0] {
                    header if header & RUN != 0 => {
                        let count = code[1] as usize;
                        let (ends, rest) = code[2..].split_at((header & !RUN) as usize);
                        let (below, tail) = work.split_at_mut(j - count);
                        let (source, above) = tail.split_at_mut(count);
                        let src_f =
                            core::slice::from_raw_parts(source.as_ptr().cast::<F>(), count * 3);
                        for &last in ends {
                            let end = last as usize + 1;
                            let dest = if end <= j {
                                &mut below[end - count..end]
                            } else {
                                &mut above[end - j - count..end - j]
                            };
                            let dst_f = core::slice::from_raw_parts_mut(
                                dest.as_mut_ptr().cast::<F>(),
                                count * 3,
                            );
                            xor_slices_avx2(dst_f, src_f);
                        }
                        j -= count;
                        code = rest;
                    }
                    _ => {
                        j -= 1;
                        let wptr = work.as_mut_ptr().cast::<__m128i>();
                        let sptr = wptr.add(j * 3);
                        let w0 = _mm_loadu_si128(sptr);
                        let w1 = _mm_loadu_si128(sptr.add(1));
                        let w2 = _mm_loadu_si128(sptr.add(2));
                        let header = code[0];
                        let (indices, rest) = code[1..].split_at((header & !PRODUCT) as usize);
                        code = rest;
                        for &idx in indices {
                            let idx = idx as usize;
                            assert!(idx < wlen);
                            let dptr = wptr.add(idx * 3);
                            _mm_storeu_si128(dptr, _mm_xor_si128(_mm_loadu_si128(dptr), w0));
                            _mm_storeu_si128(
                                dptr.add(1),
                                _mm_xor_si128(_mm_loadu_si128(dptr.add(1)), w1),
                            );
                            _mm_storeu_si128(
                                dptr.add(2),
                                _mm_xor_si128(_mm_loadu_si128(dptr.add(2)), w2),
                            );
                        }
                    }
                }
            }
        }
    }
}

/// Batched VEX-256 AVX2+VPCLMULQDQ linear combination of `Components<3>`:
/// `out[k] = comp[k][0]*f[0] + comp[k][1]*f[1] + comp[k][2]*f[2]` with 1 reduction per 2 outputs.
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(super) unsafe fn combine_components_3_vpclmul256(
    components: &[Components<3>],
    factors: [F; 3],
    out: &mut [F],
) {
    unsafe {
        debug_assert_eq!(components.len(), out.len());
        let len = components.len();
        let poly256 = poly_256();
        let poly128 = _mm256_castsi256_si128(poly256);
        let f0 = broadcast_256(factors[0]);
        let f0x = _mm256_xor_si256(f0, _mm256_srli_si256::<8>(f0));
        let f1 = broadcast_256(factors[1]);
        let f1x = _mm256_xor_si256(f1, _mm256_srli_si256::<8>(f1));
        let f2 = broadcast_256(factors[2]);
        let f2x = _mm256_xor_si256(f2, _mm256_srli_si256::<8>(f2));

        let cptr = components.as_ptr().cast::<F>();
        let optr = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 2 <= len {
            let p0 = cptr.add(i * 3);
            let p1 = cptr.add((i + 1) * 3);
            let c0 = _mm256_set_m128i(load_128(p1), load_128(p0));
            let c1 = _mm256_set_m128i(load_128(p1.add(1)), load_128(p0.add(1)));
            let c2 = _mm256_set_m128i(load_128(p1.add(2)), load_128(p0.add(2)));

            let c0x = _mm256_xor_si256(c0, _mm256_srli_si256::<8>(c0));
            let c1x = _mm256_xor_si256(c1, _mm256_srli_si256::<8>(c1));
            let c2x = _mm256_xor_si256(c2, _mm256_srli_si256::<8>(c2));

            let lo = _mm256_xor_si256(
                _mm256_clmulepi64_epi128::<0x00>(c0, f0),
                _mm256_xor_si256(
                    _mm256_clmulepi64_epi128::<0x00>(c1, f1),
                    _mm256_clmulepi64_epi128::<0x00>(c2, f2),
                ),
            );
            let hi = _mm256_xor_si256(
                _mm256_clmulepi64_epi128::<0x11>(c0, f0),
                _mm256_xor_si256(
                    _mm256_clmulepi64_epi128::<0x11>(c1, f1),
                    _mm256_clmulepi64_epi128::<0x11>(c2, f2),
                ),
            );
            let mid = _mm256_xor_si256(
                _mm256_clmulepi64_epi128::<0x00>(c0x, f0x),
                _mm256_xor_si256(
                    _mm256_clmulepi64_epi128::<0x00>(c1x, f1x),
                    _mm256_clmulepi64_epi128::<0x00>(c2x, f2x),
                ),
            );
            let cross = _mm256_xor_si256(mid, _mm256_xor_si256(lo, hi));
            store_256(optr.add(i), reduce_cross_256(lo, cross, hi, poly256));
            i += 2;
        }
        if i < len {
            let p0 = cptr.add(i * 3);
            let c0 = load_128(p0);
            let c1 = load_128(p0.add(1));
            let c2 = load_128(p0.add(2));
            let c0x = _mm_xor_si128(c0, _mm_srli_si128::<8>(c0));
            let c1x = _mm_xor_si128(c1, _mm_srli_si128::<8>(c1));
            let c2x = _mm_xor_si128(c2, _mm_srli_si128::<8>(c2));
            let f0 = _mm256_castsi256_si128(f0);
            let f0x = _mm256_castsi256_si128(f0x);
            let f1 = _mm256_castsi256_si128(f1);
            let f1x = _mm256_castsi256_si128(f1x);
            let f2 = _mm256_castsi256_si128(f2);
            let f2x = _mm256_castsi256_si128(f2x);
            let lo = _mm_xor_si128(
                _mm_clmulepi64_si128::<0x00>(c0, f0),
                _mm_xor_si128(
                    _mm_clmulepi64_si128::<0x00>(c1, f1),
                    _mm_clmulepi64_si128::<0x00>(c2, f2),
                ),
            );
            let hi = _mm_xor_si128(
                _mm_clmulepi64_si128::<0x11>(c0, f0),
                _mm_xor_si128(
                    _mm_clmulepi64_si128::<0x11>(c1, f1),
                    _mm_clmulepi64_si128::<0x11>(c2, f2),
                ),
            );
            let mid = _mm_xor_si128(
                _mm_clmulepi64_si128::<0x00>(c0x, f0x),
                _mm_xor_si128(
                    _mm_clmulepi64_si128::<0x00>(c1x, f1x),
                    _mm_clmulepi64_si128::<0x00>(c2x, f2x),
                ),
            );
            let cross = _mm_xor_si128(mid, _mm_xor_si128(lo, hi));
            store_128(optr.add(i), reduce_cross_128(lo, cross, hi, poly128));
        }
    }
}

/// 128-bit PCLMULQDQ linear combination of `Components<3>`.
#[target_feature(enable = "pclmulqdq")]
pub(super) unsafe fn combine_components_3_pclmul128(
    components: &[Components<3>],
    factors: [F; 3],
    out: &mut [F],
) {
    unsafe {
        debug_assert_eq!(components.len(), out.len());
        let poly = poly_128();
        let f0 = from_f(factors[0]);
        let f0x = _mm_xor_si128(f0, _mm_srli_si128::<8>(f0));
        let f1 = from_f(factors[1]);
        let f1x = _mm_xor_si128(f1, _mm_srli_si128::<8>(f1));
        let f2 = from_f(factors[2]);
        let f2x = _mm_xor_si128(f2, _mm_srli_si128::<8>(f2));
        let cptr = components.as_ptr().cast::<F>();
        let optr = out.as_mut_ptr();
        for i in 0..components.len() {
            let p0 = cptr.add(i * 3);
            let c0 = load_128(p0);
            let c1 = load_128(p0.add(1));
            let c2 = load_128(p0.add(2));
            let c0x = _mm_xor_si128(c0, _mm_srli_si128::<8>(c0));
            let c1x = _mm_xor_si128(c1, _mm_srli_si128::<8>(c1));
            let c2x = _mm_xor_si128(c2, _mm_srli_si128::<8>(c2));
            let lo = _mm_xor_si128(
                _mm_clmulepi64_si128::<0x00>(c0, f0),
                _mm_xor_si128(
                    _mm_clmulepi64_si128::<0x00>(c1, f1),
                    _mm_clmulepi64_si128::<0x00>(c2, f2),
                ),
            );
            let hi = _mm_xor_si128(
                _mm_clmulepi64_si128::<0x11>(c0, f0),
                _mm_xor_si128(
                    _mm_clmulepi64_si128::<0x11>(c1, f1),
                    _mm_clmulepi64_si128::<0x11>(c2, f2),
                ),
            );
            let mid = _mm_xor_si128(
                _mm_clmulepi64_si128::<0x00>(c0x, f0x),
                _mm_xor_si128(
                    _mm_clmulepi64_si128::<0x00>(c1x, f1x),
                    _mm_clmulepi64_si128::<0x00>(c2x, f2x),
                ),
            );
            let cross = _mm_xor_si128(mid, _mm_xor_si128(lo, hi));
            store_128(optr.add(i), reduce_cross_128(lo, cross, hi, poly));
        }
    }
}

/// Batched VEX-256 AVX2+VPCLMULQDQ 3-component dot product against shared `weights`:
/// returns `[sum comp[k][0]*w[k], sum comp[k][1]*w[k], sum comp[k][2]*w[k]]` with 3 total reductions.
#[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
pub(super) unsafe fn dot_components_3_vpclmul256(
    components: &[Components<3>],
    weights: &[F],
) -> [F; 3] {
    unsafe {
        debug_assert_eq!(components.len(), weights.len());
        let len = components.len();
        let cptr = components.as_ptr().cast::<F>();
        let wptr = weights.as_ptr();
        let mut lo = [_mm256_setzero_si256(); 3];
        let mut mid = [_mm256_setzero_si256(); 3];
        let mut hi = [_mm256_setzero_si256(); 3];

        let mut i = 0usize;
        while i + 2 <= len {
            let w = load_256(wptr.add(i));
            let wx = _mm256_xor_si256(w, _mm256_srli_si256::<8>(w));
            let p0 = cptr.add(i * 3);
            let p1 = cptr.add((i + 1) * 3);
            for c in 0..3 {
                let v = _mm256_set_m128i(load_128(p1.add(c)), load_128(p0.add(c)));
                let vx = _mm256_xor_si256(v, _mm256_srli_si256::<8>(v));
                lo[c] = _mm256_xor_si256(lo[c], _mm256_clmulepi64_epi128::<0x00>(v, w));
                hi[c] = _mm256_xor_si256(hi[c], _mm256_clmulepi64_epi128::<0x11>(v, w));
                mid[c] = _mm256_xor_si256(mid[c], _mm256_clmulepi64_epi128::<0x00>(vx, wx));
            }
            i += 2;
        }
        let mut lo128 = [
            fold_256_to_128(lo[0]),
            fold_256_to_128(lo[1]),
            fold_256_to_128(lo[2]),
        ];
        let mut mid128 = [
            fold_256_to_128(mid[0]),
            fold_256_to_128(mid[1]),
            fold_256_to_128(mid[2]),
        ];
        let mut hi128 = [
            fold_256_to_128(hi[0]),
            fold_256_to_128(hi[1]),
            fold_256_to_128(hi[2]),
        ];
        if i < len {
            let w = load_128(wptr.add(i));
            let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
            let p0 = cptr.add(i * 3);
            for c in 0..3 {
                let v = load_128(p0.add(c));
                let vx = _mm_xor_si128(v, _mm_srli_si128::<8>(v));
                lo128[c] = _mm_xor_si128(lo128[c], _mm_clmulepi64_si128::<0x00>(v, w));
                hi128[c] = _mm_xor_si128(hi128[c], _mm_clmulepi64_si128::<0x11>(v, w));
                mid128[c] = _mm_xor_si128(mid128[c], _mm_clmulepi64_si128::<0x00>(vx, wx));
            }
        }
        let poly = poly_128();
        std::array::from_fn(|c| {
            let cross = _mm_xor_si128(mid128[c], _mm_xor_si128(lo128[c], hi128[c]));
            to_f(reduce_cross_128(lo128[c], cross, hi128[c], poly))
        })
    }
}

/// 128-bit PCLMULQDQ 3-component dot product against shared `weights`.
#[target_feature(enable = "pclmulqdq")]
pub(super) unsafe fn dot_components_3_pclmul128(
    components: &[Components<3>],
    weights: &[F],
) -> [F; 3] {
    unsafe {
        debug_assert_eq!(components.len(), weights.len());
        let cptr = components.as_ptr().cast::<F>();
        let wptr = weights.as_ptr();
        let mut lo = [_mm_setzero_si128(); 3];
        let mut mid = [_mm_setzero_si128(); 3];
        let mut hi = [_mm_setzero_si128(); 3];
        for i in 0..components.len() {
            let w = load_128(wptr.add(i));
            let wx = _mm_xor_si128(w, _mm_srli_si128::<8>(w));
            let p0 = cptr.add(i * 3);
            for c in 0..3 {
                let v = load_128(p0.add(c));
                let vx = _mm_xor_si128(v, _mm_srli_si128::<8>(v));
                lo[c] = _mm_xor_si128(lo[c], _mm_clmulepi64_si128::<0x00>(v, w));
                hi[c] = _mm_xor_si128(hi[c], _mm_clmulepi64_si128::<0x11>(v, w));
                mid[c] = _mm_xor_si128(mid[c], _mm_clmulepi64_si128::<0x00>(vx, wx));
            }
        }
        let poly = poly_128();
        std::array::from_fn(|c| {
            let cross = _mm_xor_si128(mid[c], _mm_xor_si128(lo[c], hi[c]));
            to_f(reduce_cross_128(lo[c], cross, hi[c], poly))
        })
    }
}
