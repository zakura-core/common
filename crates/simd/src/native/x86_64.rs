//! Native x86-64 SIMD backends: [`NativeX86V3`] (AVX2), [`NativeX86V3C`]
//! (AVX2 + VPCLMULQDQ + GFNI), and [`NativeX86V4C`] (AVX-512 + IFMA + GFNI +
//! SHA-NI + VAES + VPCLMULQDQ).

use core::arch::x86_64::{
    __m128i, __m256i, __m512i, _MM_HINT_T0, _MM_PERM_BADC, _mm_add_epi32, _mm_alignr_epi8,
    _mm_and_si128, _mm_clmulepi64_si128, _mm_crc32_u8, _mm_crc32_u16, _mm_crc32_u32, _mm_crc32_u64,
    _mm_cvtsi128_si64, _mm_extract_epi64, _mm_loadu_si128, _mm_or_si128, _mm_prefetch,
    _mm_set_epi64x, _mm_set1_epi32, _mm_setr_epi8, _mm_setzero_si128, _mm_sha256msg1_epu32,
    _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32, _mm_shuffle_epi8, _mm_shuffle_epi32,
    _mm_slli_si128, _mm_srli_si128, _mm_storeu_si128, _mm_sub_epi32, _mm_unpackhi_epi32,
    _mm_unpackhi_epi64, _mm_unpacklo_epi32, _mm_unpacklo_epi64, _mm_xor_si128, _mm256_add_epi8,
    _mm256_add_epi16, _mm256_add_epi32, _mm256_add_epi64, _mm256_adds_epu8, _mm256_and_si256,
    _mm256_andnot_si256, _mm256_broadcastsi128_si256, _mm256_castsi256_si128,
    _mm256_clmulepi64_epi128, _mm256_cmpeq_epi8, _mm256_cmpeq_epi32, _mm256_cmpeq_epi64,
    _mm256_cmpgt_epi8, _mm256_cmpgt_epi64, _mm256_extracti128_si256, _mm256_gf2p8affine_epi64_epi8,
    _mm256_gf2p8mul_epi8, _mm256_loadu_si256, _mm256_max_epu8, _mm256_max_epu16, _mm256_max_epu32,
    _mm256_min_epu8, _mm256_min_epu16, _mm256_min_epu32, _mm256_movemask_epi8, _mm256_mul_epu32,
    _mm256_mulhi_epu16, _mm256_mullo_epi16, _mm256_mullo_epi32, _mm256_or_si256,
    _mm256_permute2x128_si256, _mm256_permute4x64_epi64, _mm256_set1_epi8, _mm256_set1_epi16,
    _mm256_set1_epi32, _mm256_set1_epi64x, _mm256_setzero_si256, _mm256_shuffle_epi8,
    _mm256_shuffle_epi32, _mm256_slli_si256, _mm256_srli_epi64, _mm256_srli_si256,
    _mm256_storeu_si256, _mm256_sub_epi8, _mm256_sub_epi16, _mm256_sub_epi32, _mm256_sub_epi64,
    _mm256_subs_epu8, _mm256_unpackhi_epi8, _mm256_unpackhi_epi16, _mm256_unpackhi_epi32,
    _mm256_unpackhi_epi64, _mm256_unpacklo_epi8, _mm256_unpacklo_epi16, _mm256_unpacklo_epi32,
    _mm256_unpacklo_epi64, _mm256_xor_si256, _mm512_add_epi8, _mm512_add_epi16, _mm512_add_epi32,
    _mm512_add_epi64, _mm512_adds_epu8, _mm512_aesenc_epi128, _mm512_aesenclast_epi128,
    _mm512_and_si512, _mm512_andnot_si512, _mm512_broadcast_i32x4, _mm512_bslli_epi128,
    _mm512_bsrli_epi128, _mm512_clmulepi64_epi128, _mm512_cmpeq_epi8_mask, _mm512_cmpeq_epi32_mask,
    _mm512_cmpeq_epi64_mask, _mm512_cmpgt_epi64_mask, _mm512_cmpgt_epu8_mask,
    _mm512_cmplt_epu64_mask, _mm512_extracti64x4_epi64, _mm512_gf2p8affine_epi64_epi8,
    _mm512_gf2p8mul_epi8, _mm512_loadu_si512, _mm512_lzcnt_epi64, _mm512_madd52hi_epu64,
    _mm512_madd52lo_epu64, _mm512_maskz_set1_epi8, _mm512_maskz_set1_epi32,
    _mm512_maskz_set1_epi64, _mm512_max_epu8, _mm512_max_epu16, _mm512_max_epu32, _mm512_min_epu8,
    _mm512_min_epu16, _mm512_min_epu32, _mm512_movepi8_mask, _mm512_mul_epu32, _mm512_mulhi_epu16,
    _mm512_mullo_epi16, _mm512_mullo_epi32, _mm512_or_si512, _mm512_permutex2var_epi64,
    _mm512_permutexvar_epi64, _mm512_rol_epi32, _mm512_rol_epi64, _mm512_ror_epi32,
    _mm512_ror_epi64, _mm512_set1_epi8, _mm512_set1_epi16, _mm512_set1_epi32, _mm512_set1_epi64,
    _mm512_setr_epi64, _mm512_setzero_si512, _mm512_shuffle_epi8, _mm512_shuffle_epi32,
    _mm512_shuffle_i64x2, _mm512_srli_epi64, _mm512_storeu_si512, _mm512_sub_epi8,
    _mm512_sub_epi16, _mm512_sub_epi32, _mm512_sub_epi64, _mm512_subs_epu8,
    _mm512_ternarylogic_epi32, _mm512_ternarylogic_epi64, _mm512_unpackhi_epi8,
    _mm512_unpackhi_epi16, _mm512_unpackhi_epi32, _mm512_unpackhi_epi64, _mm512_unpacklo_epi8,
    _mm512_unpacklo_epi16, _mm512_unpacklo_epi32, _mm512_unpacklo_epi64, _mm512_xor_si512,
};

use crate::{Operation, Simd, X86V3C, X86V4C};

/// Native x86-64-v3 capability token (AVX2 + SSSE3 + SSE4.2 + PCLMULQDQ).
///
/// Runs the portable [`Operation::portable`] path with 256-bit registers and
/// 2-lane 128-bit PCLMULQDQ.
#[derive(Clone, Copy, Debug)]
pub struct NativeX86V3 {
    _private: (),
}

/// Native x86-64-v3 + crypto capability token (AVX2 + SSSE3 + SSE4.2 + BMI2 +
/// PCLMULQDQ + VPCLMULQDQ + GFNI).
///
/// Targets Intel 12th-15th gen consumer CPUs without AVX-512 and AMD Zen 4/5
/// when AVX-512 is masked.
#[derive(Clone, Copy, Debug)]
pub struct NativeX86V3C {
    _private: (),
}

/// Native x86-64-v4 + crypto capability token (AVX-512F/BW/CD/VL/IFMA + GFNI
/// + SHA-NI + PCLMULQDQ + VAES + VPCLMULQDQ + AVX2 + SSE4.2 + BMI2).
#[derive(Clone, Copy, Debug)]
pub struct NativeX86V4C {
    _private: (),
}

impl NativeX86V3 {
    /// Detects whether the current CPU supports AVX2, SSSE3, SSE4.2, and PCLMULQDQ.
    #[inline]
    pub fn new() -> Option<Self> {
        #[cfg(feature = "std")]
        let supported = std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("ssse3")
            && std::arch::is_x86_feature_detected!("sse4.2")
            && std::arch::is_x86_feature_detected!("pclmulqdq");

        #[cfg(not(feature = "std"))]
        let supported = cfg!(all(
            target_feature = "avx2",
            target_feature = "ssse3",
            target_feature = "sse4.2",
            target_feature = "pclmulqdq",
        ));

        supported.then_some(Self { _private: () })
    }

    #[inline]
    #[target_feature(enable = "avx2,ssse3,sse4.2,pclmulqdq")]
    unsafe fn execute_v3<O: Operation<Self>>(self, operation: O) -> O::Output {
        operation.portable(self)
    }
}

impl NativeX86V3C {
    /// Detects whether the current CPU supports the complete x86v3c profile
    /// (AVX2, SSSE3, SSE4.2, BMI2, PCLMULQDQ, VPCLMULQDQ, and GFNI).
    #[inline]
    pub fn new() -> Option<Self> {
        #[cfg(feature = "std")]
        let supported = std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("ssse3")
            && std::arch::is_x86_feature_detected!("sse4.2")
            && std::arch::is_x86_feature_detected!("bmi2")
            && std::arch::is_x86_feature_detected!("pclmulqdq")
            && std::arch::is_x86_feature_detected!("vpclmulqdq")
            && std::arch::is_x86_feature_detected!("gfni");

        #[cfg(not(feature = "std"))]
        let supported = cfg!(all(
            target_feature = "avx2",
            target_feature = "ssse3",
            target_feature = "sse4.2",
            target_feature = "bmi2",
            target_feature = "pclmulqdq",
            target_feature = "vpclmulqdq",
            target_feature = "gfni",
        ));

        supported.then_some(Self { _private: () })
    }

    #[inline]
    #[target_feature(enable = "avx2,ssse3,sse4.2,bmi2,pclmulqdq,vpclmulqdq,gfni")]
    unsafe fn execute_v3c<O: Operation<Self>>(self, operation: O) -> O::Output {
        operation.x86_v3c(self)
    }

    #[inline]
    #[target_feature(enable = "avx2,ssse3,sse4.2,bmi2,pclmulqdq,vpclmulqdq")]
    unsafe fn execute_v3_vpclmul<O: Operation<Self>>(self, operation: O) -> O::Output {
        operation.portable(self)
    }

    /// Executes `operation`'s [`Operation::portable`] path under the 256-bit
    /// AVX2 + VPCLMULQDQ target-feature set without enabling `gfni`.
    ///
    /// This lets builds compiled with `-C target-feature=+avx2,+pclmulqdq,+vpclmulqdq`
    /// (and without `+gfni`) inline portable `GF(2^128)` kernels directly into
    /// callers without crossing a `gfni` target-feature boundary.
    #[inline(always)]
    pub fn execute_portable<O: Operation<Self>>(self, operation: O) -> O::Output {
        // SAFETY: Holding `self` proves AVX2, SSSE3, SSE4.2, BMI2, PCLMULQDQ,
        // and VPCLMULQDQ are supported by the current CPU.
        unsafe { self.execute_v3_vpclmul(operation) }
    }
}

impl NativeX86V4C {
    /// Detects whether the current CPU supports the complete x86v4c profile.
    #[inline]
    pub fn new() -> Option<Self> {
        #[cfg(feature = "std")]
        let supported = std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("ssse3")
            && std::arch::is_x86_feature_detected!("sse4.2")
            && std::arch::is_x86_feature_detected!("bmi2")
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("avx512cd")
            && std::arch::is_x86_feature_detected!("avx512vl")
            && std::arch::is_x86_feature_detected!("avx512ifma")
            && std::arch::is_x86_feature_detected!("gfni")
            && std::arch::is_x86_feature_detected!("sha")
            && std::arch::is_x86_feature_detected!("pclmulqdq")
            && std::arch::is_x86_feature_detected!("vaes")
            && std::arch::is_x86_feature_detected!("vpclmulqdq");

        #[cfg(not(feature = "std"))]
        let supported = cfg!(all(
            target_feature = "avx2",
            target_feature = "ssse3",
            target_feature = "sse4.2",
            target_feature = "bmi2",
            target_feature = "avx512f",
            target_feature = "avx512bw",
            target_feature = "avx512cd",
            target_feature = "avx512vl",
            target_feature = "avx512ifma",
            target_feature = "gfni",
            target_feature = "sha",
            target_feature = "pclmulqdq",
            target_feature = "vaes",
            target_feature = "vpclmulqdq",
        ));

        supported.then_some(Self { _private: () })
    }

    #[inline]
    #[target_feature(
        enable = "avx2,ssse3,sse4.2,bmi2,avx512f,avx512bw,avx512cd,avx512vl,avx512ifma,gfni,sha,pclmulqdq,vaes,vpclmulqdq"
    )]
    unsafe fn execute_v4c<O: Operation<Self>>(self, operation: O) -> O::Output {
        operation.x86_v4c(self)
    }
}

/// Shared 128-bit (`U32x4`) and scalar hardware helpers for SSE4.2 + PCLMULQDQ.
#[inline]
#[target_feature(enable = "sse4.2,pclmulqdq")]
unsafe fn x86_clmul_u64(a: u64, b: u64) -> u128 {
    // Bit-preserving reinterpretation into signed lane inputs for `_mm_set_epi64x`.
    let va = _mm_set_epi64x(0, a as i64);
    let vb = _mm_set_epi64x(0, b as i64);
    let prod = _mm_clmulepi64_si128::<0x00>(va, vb);
    // Bit-preserving reinterpretation back to unsigned 64-bit halves.
    let lo = _mm_cvtsi128_si64(prod) as u64;
    let hi = _mm_extract_epi64::<1>(prod) as u64;
    u128::from(lo) | (u128::from(hi) << 64)
}

#[inline]
#[target_feature(enable = "ssse3")]
unsafe fn bswap32_mask_128() -> __m128i {
    _mm_setr_epi8(3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12)
}

#[inline]
#[target_feature(enable = "ssse3")]
unsafe fn x86_u32x4_align<const N: i32>(a: __m128i, b: __m128i) -> __m128i {
    match N & 3 {
        0 => b,
        1 => _mm_alignr_epi8::<4>(a, b),
        2 => _mm_alignr_epi8::<8>(a, b),
        _ => _mm_alignr_epi8::<12>(a, b),
    }
}

#[inline]
#[target_feature(enable = "sse2")]
unsafe fn x86_u32x4_blend<const MASK: i32>(a: __m128i, b: __m128i) -> __m128i {
    let raw: [u32; 4] = [
        if (MASK & 1) != 0 { u32::MAX } else { 0 },
        if (MASK & 2) != 0 { u32::MAX } else { 0 },
        if (MASK & 4) != 0 { u32::MAX } else { 0 },
        if (MASK & 8) != 0 { u32::MAX } else { 0 },
    ];
    let m = _mm_loadu_si128(raw.as_ptr().cast());
    _mm_or_si128(
        _mm_and_si128(m, b),
        core::arch::x86_64::_mm_andnot_si128(m, a),
    )
}

macro_rules! impl_x86_common_u32x4_and_scalar {
    () => {
        #[inline(always)]
        fn clmul_u64(self, a: u64, b: u64) -> u128 {
            // SAFETY: Token proves `sse4.2` and `pclmulqdq` are available.
            unsafe { x86_clmul_u64(a, b) }
        }

        #[inline(always)]
        fn crc32c_u8(self, crc: u32, byte: u8) -> u32 {
            #[target_feature(enable = "sse4.2")]
            #[inline]
            unsafe fn inner(crc: u32, byte: u8) -> u32 {
                _mm_crc32_u8(crc, byte)
            }
            // SAFETY: Token proves `sse4.2` is available.
            unsafe { inner(crc, byte) }
        }

        #[inline(always)]
        fn crc32c_u16(self, crc: u32, word: u16) -> u32 {
            #[target_feature(enable = "sse4.2")]
            #[inline]
            unsafe fn inner(crc: u32, word: u16) -> u32 {
                _mm_crc32_u16(crc, word)
            }
            // SAFETY: Token proves `sse4.2` is available.
            unsafe { inner(crc, word) }
        }

        #[inline(always)]
        fn crc32c_u32(self, crc: u32, word: u32) -> u32 {
            #[target_feature(enable = "sse4.2")]
            #[inline]
            unsafe fn inner(crc: u32, word: u32) -> u32 {
                _mm_crc32_u32(crc, word)
            }
            // SAFETY: Token proves `sse4.2` is available.
            unsafe { inner(crc, word) }
        }

        #[inline(always)]
        fn crc32c_u64(self, crc: u32, word: u64) -> u32 {
            #[target_feature(enable = "sse4.2")]
            #[inline]
            unsafe fn inner(crc: u32, word: u64) -> u32 {
                // `_mm_crc32_u64` returns a 32-bit CRC zero-extended into `u64`.
                _mm_crc32_u64(u64::from(crc), word) as u32
            }
            // SAFETY: Token proves `sse4.2` is available.
            unsafe { inner(crc, word) }
        }

        #[inline(always)]
        fn prefetch_read(self, data: &[u8]) {
            if !data.is_empty() {
                // SAFETY: Prefetch is a non-faulting hint; `data.as_ptr()` is valid.
                unsafe { _mm_prefetch(data.as_ptr().cast(), _MM_HINT_T0) };
            }
        }

        #[inline(always)]
        fn u32x4_load(self, input: &[u32]) -> __m128i {
            assert!(input.len() >= 4, "u32x4_load requires at least 4 elements");
            // SAFETY: Bounds checked above; `_mm_loadu_si128` supports unaligned pointers.
            unsafe { _mm_loadu_si128(input.as_ptr().cast()) }
        }

        #[inline(always)]
        fn u32x4_store(self, value: __m128i, output: &mut [u32]) {
            assert!(
                output.len() >= 4,
                "u32x4_store requires at least 4 elements"
            );
            // SAFETY: Bounds checked above.
            unsafe { _mm_storeu_si128(output.as_mut_ptr().cast(), value) }
        }

        #[inline(always)]
        fn u32x4_load_le(self, input: &[u8]) -> __m128i {
            assert!(
                input.len() >= 16,
                "u32x4_load_le requires at least 16 bytes"
            );
            // SAFETY: Bounds checked above; x86-64 is little-endian.
            unsafe { _mm_loadu_si128(input.as_ptr().cast()) }
        }

        #[inline(always)]
        fn u32x4_store_le(self, value: __m128i, output: &mut [u8]) {
            assert!(
                output.len() >= 16,
                "u32x4_store_le requires at least 16 bytes"
            );
            // SAFETY: Bounds checked above.
            unsafe { _mm_storeu_si128(output.as_mut_ptr().cast(), value) }
        }

        #[inline(always)]
        fn u32x4_load_be(self, input: &[u8]) -> __m128i {
            assert!(
                input.len() >= 16,
                "u32x4_load_be requires at least 16 bytes"
            );
            #[target_feature(enable = "ssse3")]
            #[inline]
            unsafe fn inner(ptr: *const u8) -> __m128i {
                _mm_shuffle_epi8(_mm_loadu_si128(ptr.cast()), bswap32_mask_128())
            }
            // SAFETY: Bounds checked above; token proves SSSE3 is available.
            unsafe { inner(input.as_ptr()) }
        }

        #[inline(always)]
        fn u32x4_store_be(self, value: __m128i, output: &mut [u8]) {
            assert!(
                output.len() >= 16,
                "u32x4_store_be requires at least 16 bytes"
            );
            #[target_feature(enable = "ssse3")]
            #[inline]
            unsafe fn inner(value: __m128i, ptr: *mut u8) {
                let swapped = _mm_shuffle_epi8(value, bswap32_mask_128());
                _mm_storeu_si128(ptr.cast(), swapped);
            }
            // SAFETY: Bounds checked above; token proves SSSE3 is available.
            unsafe { inner(value, output.as_mut_ptr()) }
        }

        #[inline(always)]
        fn u32x4_splat(self, value: u32) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64; bit-preserving cast to `i32`.
            unsafe { _mm_set1_epi32(value as i32) }
        }

        #[inline(always)]
        fn u32x4_add(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe { _mm_add_epi32(a, b) }
        }

        #[inline(always)]
        fn u32x4_sub(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe { _mm_sub_epi32(a, b) }
        }

        #[inline(always)]
        fn u32x4_xor(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe { _mm_xor_si128(a, b) }
        }

        #[inline(always)]
        fn u32x4_and(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe { _mm_and_si128(a, b) }
        }

        #[inline(always)]
        fn u32x4_or(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe { _mm_or_si128(a, b) }
        }

        #[inline(always)]
        fn u32x4_rotate_right<const N: u32>(self, value: __m128i) -> __m128i {
            let r = N & 31;
            if r == 0 {
                return value;
            }
            // SAFETY: SSE2 is guaranteed on x86-64; dynamic shift count in `1..=31`.
            unsafe {
                let sr = _mm_set_epi64x(0, i64::from(r));
                let sl = _mm_set_epi64x(0, i64::from(32 - r));
                _mm_or_si128(
                    core::arch::x86_64::_mm_srl_epi32(value, sr),
                    core::arch::x86_64::_mm_sll_epi32(value, sl),
                )
            }
        }

        #[inline(always)]
        fn u32x4_shuffle<const MASK: i32>(self, value: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe { _mm_shuffle_epi32::<MASK>(value) }
        }

        #[inline(always)]
        fn u32x4_align<const N: i32>(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: Token proves SSSE3 is available.
            unsafe { x86_u32x4_align::<N>(a, b) }
        }

        #[inline(always)]
        fn u32x4_blend<const MASK: i32>(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe { x86_u32x4_blend::<MASK>(a, b) }
        }

        #[inline(always)]
        fn u32x4_zip_lo(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe { _mm_unpacklo_epi32(a, b) }
        }

        #[inline(always)]
        fn u32x4_zip_hi(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe { _mm_unpackhi_epi32(a, b) }
        }

        #[inline(always)]
        fn u32x4_zip64_lo(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe { _mm_unpacklo_epi64(a, b) }
        }

        #[inline(always)]
        fn u32x4_zip64_hi(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe { _mm_unpackhi_epi64(a, b) }
        }

        #[inline(always)]
        fn u32x4_unzip_lo(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe {
                let ea = _mm_shuffle_epi32::<0b10_00_10_00>(a);
                let eb = _mm_shuffle_epi32::<0b10_00_10_00>(b);
                _mm_unpacklo_epi64(ea, eb)
            }
        }

        #[inline(always)]
        fn u32x4_unzip_hi(self, a: __m128i, b: __m128i) -> __m128i {
            // SAFETY: SSE2 is guaranteed on x86-64.
            unsafe {
                let oa = _mm_shuffle_epi32::<0b11_01_11_01>(a);
                let ob = _mm_shuffle_epi32::<0b11_01_11_01>(b);
                _mm_unpacklo_epi64(oa, ob)
            }
        }
    };
}

/// Shared 256-bit AVX2 `U8`/`U16`/`U32`/`U64` + scalar/U32x4 methods for
/// [`NativeX86V3`] and [`NativeX86V3C`].
macro_rules! impl_x86_avx2_common_simd {
    () => {
        type U8 = __m256i;
        const U8_LANES: usize = 32;

        type U16 = __m256i;
        const U16_LANES: usize = 16;

        type U32 = __m256i;
        const U32_LANES: usize = 8;

        type U64 = __m256i;
        const U64_LANES: usize = 4;

        type U32x4 = __m128i;
        type U8Table = __m256i;

        impl_x86_common_u32x4_and_scalar!();

        #[inline(always)]
        fn u8_load(self, input: &[u8]) -> __m256i {
            assert!(input.len() >= 32, "u8_load requires at least 32 bytes");
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(ptr: *const u8) -> __m256i {
                _mm256_loadu_si256(ptr.cast())
            }
            // SAFETY: Bounds checked above; token proves AVX2 is available.
            unsafe { inner(input.as_ptr()) }
        }

        #[inline(always)]
        fn u8_store(self, value: __m256i, output: &mut [u8]) {
            assert!(output.len() >= 32, "u8_store requires at least 32 bytes");
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(value: __m256i, ptr: *mut u8) {
                _mm256_storeu_si256(ptr.cast(), value);
            }
            // SAFETY: Bounds checked above; token proves AVX2 is available.
            unsafe { inner(value, output.as_mut_ptr()) }
        }

        #[inline(always)]
        fn u8_load_partial(self, input: &[u8]) -> __m256i {
            if input.len() >= 32 {
                return self.u8_load(input);
            }
            let mut buf = [0u8; 32];
            buf[..input.len()].copy_from_slice(input);
            self.u8_load(&buf)
        }

        #[inline(always)]
        fn u8_store_partial(self, value: __m256i, output: &mut [u8]) {
            if output.len() >= 32 {
                self.u8_store(value, output);
                return;
            }
            let mut buf = [0u8; 32];
            self.u8_store(value, &mut buf);
            output.copy_from_slice(&buf[..output.len()]);
        }

        #[inline(always)]
        fn u8_splat(self, value: u8) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: u8) -> __m256i {
                // Bit-preserving cast to `i8`.
                _mm256_set1_epi8(v as i8)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(value) }
        }

        #[inline(always)]
        fn u8_add(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_add_epi8(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_sub(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_sub_epi8(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_add_saturating(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_adds_epu8(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_sub_saturating(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_subs_epu8(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_and(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_and_si256(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_or(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_or_si256(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_xor(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_xor_si256(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_andnot(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_andnot_si256(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_min(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_min_epu8(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_max(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_max_epu8(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_eq(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_cmpeq_epi8(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_gt(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                let bias = _mm256_set1_epi8(i8::MIN);
                _mm256_cmpgt_epi8(_mm256_xor_si256(a, bias), _mm256_xor_si256(b, bias))
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_movemask(self, value: __m256i) -> u64 {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i) -> u64 {
                // Reinterpret the 32-bit bitmask as `u32` before zero-extending to `u64`.
                u64::from(_mm256_movemask_epi8(v) as u32)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(value) }
        }

        #[inline(always)]
        fn u8_any(self, value: __m256i) -> bool {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i) -> bool {
                let eq = _mm256_cmpeq_epi8(v, _mm256_setzero_si256());
                (_mm256_movemask_epi8(eq) as u32) != u32::MAX
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(value) }
        }

        #[inline(always)]
        fn u8_all(self, value: __m256i) -> bool {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i) -> bool {
                let eq = _mm256_cmpeq_epi8(v, _mm256_setzero_si256());
                _mm256_movemask_epi8(eq) == 0
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(value) }
        }

        #[inline(always)]
        fn u8_shl<const N: u32>(self, value: __m256i) -> __m256i {
            if N >= 8 {
                return self.u8_splat(0);
            }
            if N == 0 {
                return value;
            }
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i, shift: u32, mask: u8) -> __m256i {
                let s = _mm_set_epi64x(0, i64::from(shift));
                _mm256_and_si256(
                    core::arch::x86_64::_mm256_sll_epi16(v, s),
                    _mm256_set1_epi8(mask as i8),
                )
            }
            // SAFETY: `N` is in `1..=7`; token proves AVX2 is available.
            unsafe { inner(value, N, 0xFFu8 << N) }
        }

        #[inline(always)]
        fn u8_shr<const N: u32>(self, value: __m256i) -> __m256i {
            if N >= 8 {
                return self.u8_splat(0);
            }
            if N == 0 {
                return value;
            }
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i, shift: u32, mask: u8) -> __m256i {
                let s = _mm_set_epi64x(0, i64::from(shift));
                _mm256_and_si256(
                    core::arch::x86_64::_mm256_srl_epi16(v, s),
                    _mm256_set1_epi8(mask as i8),
                )
            }
            // SAFETY: `N` is in `1..=7`; token proves AVX2 is available.
            unsafe { inner(value, N, 0xFFu8 >> N) }
        }

        #[inline(always)]
        fn u8_table_load(self, table: &[u8; 16]) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(table: &[u8; 16]) -> __m256i {
                _mm256_broadcastsi128_si256(_mm_loadu_si128(table.as_ptr().cast()))
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(table) }
        }

        #[inline(always)]
        fn u8_table_lookup(self, table: __m256i, indices: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(table: __m256i, indices: __m256i) -> __m256i {
                _mm256_shuffle_epi8(table, indices)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(table, indices) }
        }

        #[inline(always)]
        fn u8_zip_lo(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                let a_lo = _mm256_permute4x64_epi64::<0b01_00_01_00>(a);
                let b_lo = _mm256_permute4x64_epi64::<0b01_00_01_00>(b);
                let lo = _mm256_unpacklo_epi8(a_lo, b_lo);
                let hi = _mm256_unpackhi_epi8(a_lo, b_lo);
                _mm256_permute2x128_si256::<0x20>(lo, hi)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_zip_hi(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                let a_hi = _mm256_permute4x64_epi64::<0b11_10_11_10>(a);
                let b_hi = _mm256_permute4x64_epi64::<0b11_10_11_10>(b);
                let lo = _mm256_unpacklo_epi8(a_hi, b_hi);
                let hi = _mm256_unpackhi_epi8(a_hi, b_hi);
                _mm256_permute2x128_si256::<0x20>(lo, hi)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_unzip_even(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                let mask = _mm256_broadcastsi128_si256(_mm_setr_epi8(
                    0, 2, 4, 6, 8, 10, 12, 14, -1, -1, -1, -1, -1, -1, -1, -1,
                ));
                let ea = _mm256_permute4x64_epi64::<0b10_00_10_00>(_mm256_shuffle_epi8(a, mask));
                let eb = _mm256_permute4x64_epi64::<0b10_00_10_00>(_mm256_shuffle_epi8(b, mask));
                _mm256_permute2x128_si256::<0x20>(ea, eb)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_unzip_odd(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                let mask = _mm256_broadcastsi128_si256(_mm_setr_epi8(
                    1, 3, 5, 7, 9, 11, 13, 15, -1, -1, -1, -1, -1, -1, -1, -1,
                ));
                let oa = _mm256_permute4x64_epi64::<0b10_00_10_00>(_mm256_shuffle_epi8(a, mask));
                let ob = _mm256_permute4x64_epi64::<0b10_00_10_00>(_mm256_shuffle_epi8(b, mask));
                _mm256_permute2x128_si256::<0x20>(oa, ob)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u8_xor_fold(self, value: __m256i) -> u8 {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i) -> u8 {
                let lo = _mm256_extracti128_si256::<0>(v);
                let hi = _mm256_extracti128_si256::<1>(v);
                let x = _mm_xor_si128(lo, hi);
                let w = (_mm_cvtsi128_si64(x) as u64) ^ (_mm_extract_epi64::<1>(x) as u64);
                let w = w ^ (w >> 32);
                let w = w ^ (w >> 16);
                let w = w ^ (w >> 8);
                // Low byte is the 8-bit XOR fold.
                w as u8
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(value) }
        }

        #[inline(always)]
        fn u16_load(self, input: &[u16]) -> __m256i {
            assert!(input.len() >= 16, "u16_load requires at least 16 elements");
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(ptr: *const u16) -> __m256i {
                _mm256_loadu_si256(ptr.cast())
            }
            // SAFETY: Bounds checked above; token proves AVX2 is available.
            unsafe { inner(input.as_ptr()) }
        }

        #[inline(always)]
        fn u16_store(self, value: __m256i, output: &mut [u16]) {
            assert!(
                output.len() >= 16,
                "u16_store requires at least 16 elements"
            );
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(value: __m256i, ptr: *mut u16) {
                _mm256_storeu_si256(ptr.cast(), value);
            }
            // SAFETY: Bounds checked above; token proves AVX2 is available.
            unsafe { inner(value, output.as_mut_ptr()) }
        }

        #[inline(always)]
        fn u16_splat(self, value: u16) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: u16) -> __m256i {
                _mm256_set1_epi16(v as i16)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(value) }
        }

        #[inline(always)]
        fn u16_add(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_add_epi16(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u16_sub(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_sub_epi16(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u16_mul(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_mullo_epi16(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u16_mul_high(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_mulhi_epu16(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u16_min(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_min_epu16(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u16_max(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_max_epu16(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u16_and(self, a: __m256i, b: __m256i) -> __m256i {
            self.u8_and(a, b)
        }

        #[inline(always)]
        fn u16_or(self, a: __m256i, b: __m256i) -> __m256i {
            self.u8_or(a, b)
        }

        #[inline(always)]
        fn u16_xor(self, a: __m256i, b: __m256i) -> __m256i {
            self.u8_xor(a, b)
        }

        #[inline(always)]
        fn u16_shl<const N: u32>(self, value: __m256i) -> __m256i {
            if N >= 16 {
                return self.u16_splat(0);
            }
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i, shift: u32) -> __m256i {
                core::arch::x86_64::_mm256_sll_epi16(v, _mm_set_epi64x(0, i64::from(shift)))
            }
            // SAFETY: `N < 16`; token proves AVX2 is available.
            unsafe { inner(value, N) }
        }

        #[inline(always)]
        fn u16_shr<const N: u32>(self, value: __m256i) -> __m256i {
            if N >= 16 {
                return self.u16_splat(0);
            }
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i, shift: u32) -> __m256i {
                core::arch::x86_64::_mm256_srl_epi16(v, _mm_set_epi64x(0, i64::from(shift)))
            }
            // SAFETY: `N < 16`; token proves AVX2 is available.
            unsafe { inner(value, N) }
        }

        #[inline(always)]
        fn u32_load(self, input: &[u32]) -> __m256i {
            assert!(input.len() >= 8, "u32_load requires at least 8 elements");
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(ptr: *const u32) -> __m256i {
                _mm256_loadu_si256(ptr.cast())
            }
            // SAFETY: Bounds checked above; token proves AVX2 is available.
            unsafe { inner(input.as_ptr()) }
        }

        #[inline(always)]
        fn u32_store(self, value: __m256i, output: &mut [u32]) {
            assert!(output.len() >= 8, "u32_store requires at least 8 elements");
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(value: __m256i, ptr: *mut u32) {
                _mm256_storeu_si256(ptr.cast(), value);
            }
            // SAFETY: Bounds checked above; token proves AVX2 is available.
            unsafe { inner(value, output.as_mut_ptr()) }
        }

        #[inline(always)]
        fn u32_load_le(self, input: &[u8]) -> __m256i {
            self.u8_load(input)
        }

        #[inline(always)]
        fn u32_store_le(self, value: __m256i, output: &mut [u8]) {
            self.u8_store(value, output);
        }

        #[inline(always)]
        fn u32_load_be(self, input: &[u8]) -> __m256i {
            let v = self.u8_load(input);
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i) -> __m256i {
                let mask = _mm256_broadcastsi128_si256(bswap32_mask_128());
                _mm256_shuffle_epi8(v, mask)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(v) }
        }

        #[inline(always)]
        fn u32_store_be(self, value: __m256i, output: &mut [u8]) {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i) -> __m256i {
                let mask = _mm256_broadcastsi128_si256(bswap32_mask_128());
                _mm256_shuffle_epi8(v, mask)
            }
            // SAFETY: Token proves AVX2 is available.
            let swapped = unsafe { inner(value) };
            self.u8_store(swapped, output);
        }

        #[inline(always)]
        fn u32_splat(self, value: u32) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: u32) -> __m256i {
                _mm256_set1_epi32(v as i32)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(value) }
        }

        #[inline(always)]
        fn u32_add(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_add_epi32(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u32_sub(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_sub_epi32(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u32_mul(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_mullo_epi32(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u32_mul_high(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                let even = _mm256_srli_epi64::<32>(_mm256_mul_epu32(a, b));
                let odd = _mm256_mul_epu32(_mm256_srli_epi64::<32>(a), _mm256_srli_epi64::<32>(b));
                core::arch::x86_64::_mm256_blend_epi32::<0b1010_1010>(even, odd)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u32_and(self, a: __m256i, b: __m256i) -> __m256i {
            self.u8_and(a, b)
        }

        #[inline(always)]
        fn u32_or(self, a: __m256i, b: __m256i) -> __m256i {
            self.u8_or(a, b)
        }

        #[inline(always)]
        fn u32_xor(self, a: __m256i, b: __m256i) -> __m256i {
            self.u8_xor(a, b)
        }

        #[inline(always)]
        fn u32_andnot(self, a: __m256i, b: __m256i) -> __m256i {
            self.u8_andnot(a, b)
        }

        #[inline(always)]
        fn u32_shl<const N: u32>(self, value: __m256i) -> __m256i {
            if N >= 32 {
                return self.u32_splat(0);
            }
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i, shift: u32) -> __m256i {
                core::arch::x86_64::_mm256_sll_epi32(v, _mm_set_epi64x(0, i64::from(shift)))
            }
            // SAFETY: `N < 32`; token proves AVX2 is available.
            unsafe { inner(value, N) }
        }

        #[inline(always)]
        fn u32_shr<const N: u32>(self, value: __m256i) -> __m256i {
            if N >= 32 {
                return self.u32_splat(0);
            }
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i, shift: u32) -> __m256i {
                core::arch::x86_64::_mm256_srl_epi32(v, _mm_set_epi64x(0, i64::from(shift)))
            }
            // SAFETY: `N < 32`; token proves AVX2 is available.
            unsafe { inner(value, N) }
        }

        #[inline(always)]
        fn u32_rotate_right<const N: u32>(self, value: __m256i) -> __m256i {
            let r = N & 31;
            if r == 0 {
                return value;
            }
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i, r: u32) -> __m256i {
                let sr = _mm_set_epi64x(0, i64::from(r));
                let sl = _mm_set_epi64x(0, i64::from(32 - r));
                _mm256_or_si256(
                    core::arch::x86_64::_mm256_srl_epi32(v, sr),
                    core::arch::x86_64::_mm256_sll_epi32(v, sl),
                )
            }
            // SAFETY: `r` is in `1..=31`; token proves AVX2 is available.
            unsafe { inner(value, r) }
        }

        #[inline(always)]
        fn u32_rotate_left<const N: u32>(self, value: __m256i) -> __m256i {
            let r = N & 31;
            if r == 0 {
                return value;
            }
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i, r: u32) -> __m256i {
                let sl = _mm_set_epi64x(0, i64::from(r));
                let sr = _mm_set_epi64x(0, i64::from(32 - r));
                _mm256_or_si256(
                    core::arch::x86_64::_mm256_sll_epi32(v, sl),
                    core::arch::x86_64::_mm256_srl_epi32(v, sr),
                )
            }
            // SAFETY: `r` is in `1..=31`; token proves AVX2 is available.
            unsafe { inner(value, r) }
        }

        #[inline(always)]
        fn u32_min(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_min_epu32(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u32_max(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_max_epu32(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u32_eq(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_cmpeq_epi32(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u32_select(self, mask: __m256i, when_true: __m256i, when_false: __m256i) -> __m256i {
            self.u32_or(
                self.u32_and(mask, when_true),
                self.u32_andnot(mask, when_false),
            )
        }

        #[inline(always)]
        fn u64_load(self, input: &[u64]) -> __m256i {
            assert!(input.len() >= 4, "u64_load requires at least 4 elements");
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(ptr: *const u64) -> __m256i {
                _mm256_loadu_si256(ptr.cast())
            }
            // SAFETY: Bounds checked above; token proves AVX2 is available.
            unsafe { inner(input.as_ptr()) }
        }

        #[inline(always)]
        fn u64_store(self, value: __m256i, output: &mut [u64]) {
            assert!(output.len() >= 4, "u64_store requires at least 4 elements");
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(value: __m256i, ptr: *mut u64) {
                _mm256_storeu_si256(ptr.cast(), value);
            }
            // SAFETY: Bounds checked above; token proves AVX2 is available.
            unsafe { inner(value, output.as_mut_ptr()) }
        }

        #[inline(always)]
        fn u64_load_le(self, input: &[u8]) -> __m256i {
            self.u8_load(input)
        }

        #[inline(always)]
        fn u64_store_le(self, value: __m256i, output: &mut [u8]) {
            self.u8_store(value, output);
        }

        #[inline(always)]
        fn u64_load_be(self, input: &[u8]) -> __m256i {
            let v = self.u8_load(input);
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i) -> __m256i {
                let m = _mm256_broadcastsi128_si256(_mm_setr_epi8(
                    7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8,
                ));
                _mm256_shuffle_epi8(v, m)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(v) }
        }

        #[inline(always)]
        fn u64_store_be(self, value: __m256i, output: &mut [u8]) {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i) -> __m256i {
                let m = _mm256_broadcastsi128_si256(_mm_setr_epi8(
                    7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8,
                ));
                _mm256_shuffle_epi8(v, m)
            }
            // SAFETY: Token proves AVX2 is available.
            let swapped = unsafe { inner(value) };
            self.u8_store(swapped, output);
        }

        #[inline(always)]
        fn u64_splat(self, value: u64) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: u64) -> __m256i {
                _mm256_set1_epi64x(v as i64)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(value) }
        }

        #[inline(always)]
        fn u64_add(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_add_epi64(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u64_sub(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_sub_epi64(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u64_mul_lo32(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_mul_epu32(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u64_and(self, a: __m256i, b: __m256i) -> __m256i {
            self.u8_and(a, b)
        }

        #[inline(always)]
        fn u64_or(self, a: __m256i, b: __m256i) -> __m256i {
            self.u8_or(a, b)
        }

        #[inline(always)]
        fn u64_xor(self, a: __m256i, b: __m256i) -> __m256i {
            self.u8_xor(a, b)
        }

        #[inline(always)]
        fn u64_andnot(self, a: __m256i, b: __m256i) -> __m256i {
            self.u8_andnot(a, b)
        }

        #[inline(always)]
        fn u64_shl<const N: u32>(self, value: __m256i) -> __m256i {
            if N >= 64 {
                return self.u64_splat(0);
            }
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i, shift: u32) -> __m256i {
                core::arch::x86_64::_mm256_sll_epi64(v, _mm_set_epi64x(0, i64::from(shift)))
            }
            // SAFETY: `N < 64`; token proves AVX2 is available.
            unsafe { inner(value, N) }
        }

        #[inline(always)]
        fn u64_shr<const N: u32>(self, value: __m256i) -> __m256i {
            if N >= 64 {
                return self.u64_splat(0);
            }
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i, shift: u32) -> __m256i {
                core::arch::x86_64::_mm256_srl_epi64(v, _mm_set_epi64x(0, i64::from(shift)))
            }
            // SAFETY: `N < 64`; token proves AVX2 is available.
            unsafe { inner(value, N) }
        }

        #[inline(always)]
        fn u64_rotate_right<const N: u32>(self, value: __m256i) -> __m256i {
            let r = N & 63;
            if r == 0 {
                return value;
            }
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i, r: u32) -> __m256i {
                let sr = _mm_set_epi64x(0, i64::from(r));
                let sl = _mm_set_epi64x(0, i64::from(64 - r));
                _mm256_or_si256(
                    core::arch::x86_64::_mm256_srl_epi64(v, sr),
                    core::arch::x86_64::_mm256_sll_epi64(v, sl),
                )
            }
            // SAFETY: `r` is in `1..=63`; token proves AVX2 is available.
            unsafe { inner(value, r) }
        }

        #[inline(always)]
        fn u64_rotate_left<const N: u32>(self, value: __m256i) -> __m256i {
            let r = N & 63;
            if r == 0 {
                return value;
            }
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i, r: u32) -> __m256i {
                let sl = _mm_set_epi64x(0, i64::from(r));
                let sr = _mm_set_epi64x(0, i64::from(64 - r));
                _mm256_or_si256(
                    core::arch::x86_64::_mm256_sll_epi64(v, sl),
                    core::arch::x86_64::_mm256_srl_epi64(v, sr),
                )
            }
            // SAFETY: `r` is in `1..=63`; token proves AVX2 is available.
            unsafe { inner(value, r) }
        }

        #[inline(always)]
        fn u64_eq(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_cmpeq_epi64(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u64_gt_signed(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                _mm256_cmpgt_epi64(a, b)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u64_lt(self, a: __m256i, b: __m256i) -> __m256i {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
                let bias = _mm256_set1_epi64x(i64::MIN);
                _mm256_cmpgt_epi64(_mm256_xor_si256(b, bias), _mm256_xor_si256(a, bias))
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(a, b) }
        }

        #[inline(always)]
        fn u64_sum(self, value: __m256i) -> u64 {
            #[target_feature(enable = "avx2")]
            #[inline]
            unsafe fn inner(v: __m256i) -> u64 {
                let lo = _mm256_extracti128_si256::<0>(v);
                let hi = _mm256_extracti128_si256::<1>(v);
                let sum = core::arch::x86_64::_mm_add_epi64(lo, hi);
                (_mm_cvtsi128_si64(sum) as u64).wrapping_add(_mm_extract_epi64::<1>(sum) as u64)
            }
            // SAFETY: Token proves AVX2 is available.
            unsafe { inner(value) }
        }

        #[inline(always)]
        fn u64_select(self, mask: __m256i, when_true: __m256i, when_false: __m256i) -> __m256i {
            self.u64_or(
                self.u64_and(mask, when_true),
                self.u64_andnot(mask, when_false),
            )
        }

        #[inline(always)]
        fn u8_to_u16(self, value: __m256i) -> __m256i {
            value
        }

        #[inline(always)]
        fn u16_to_u8(self, value: __m256i) -> __m256i {
            value
        }

        #[inline(always)]
        fn u8_to_u32(self, value: __m256i) -> __m256i {
            value
        }

        #[inline(always)]
        fn u32_to_u8(self, value: __m256i) -> __m256i {
            value
        }

        #[inline(always)]
        fn u8_to_u64(self, value: __m256i) -> __m256i {
            value
        }

        #[inline(always)]
        fn u64_to_u8(self, value: __m256i) -> __m256i {
            value
        }

        #[inline(always)]
        fn u32_to_u64(self, value: __m256i) -> __m256i {
            value
        }

        #[inline(always)]
        fn u64_to_u32(self, value: __m256i) -> __m256i {
            value
        }
    };
}

impl Simd for NativeX86V3 {
    impl_x86_avx2_common_simd!();

    // Two independent XMM registers avoid `vextracti128`/`vinserti128` port-5
    // bottlenecks around 128-bit `_mm_clmulepi64_si128` on CPUs without VPCLMULQDQ.
    type U128 = [__m128i; 2];
    const U128_LANES: usize = 2;

    #[inline(always)]
    fn execute<O: Operation<Self>>(self, operation: O) -> O::Output {
        // SAFETY: Token proves `avx2,ssse3,sse4.2,pclmulqdq` are available.
        unsafe { self.execute_v3(operation) }
    }

    #[inline(always)]
    fn u128_load(self, input: &[u128]) -> [__m128i; 2] {
        assert!(input.len() >= 2, "u128_load requires at least 2 elements");
        // SAFETY: Bounds checked above; SSE2 `_mm_loadu_si128` supports unaligned pointers.
        unsafe {
            let ptr = input.as_ptr().cast::<__m128i>();
            [_mm_loadu_si128(ptr), _mm_loadu_si128(ptr.add(1))]
        }
    }

    #[inline(always)]
    fn u128_store(self, value: [__m128i; 2], output: &mut [u128]) {
        assert!(output.len() >= 2, "u128_store requires at least 2 elements");
        // SAFETY: Bounds checked above.
        unsafe {
            let ptr = output.as_mut_ptr().cast::<__m128i>();
            _mm_storeu_si128(ptr, value[0]);
            _mm_storeu_si128(ptr.add(1), value[1]);
        }
    }

    #[inline(always)]
    fn u128_load_le(self, input: &[u8]) -> [__m128i; 2] {
        assert!(input.len() >= 32, "u128_load_le requires at least 32 bytes");
        // SAFETY: Bounds checked above; x86-64 is little-endian.
        unsafe {
            let ptr = input.as_ptr().cast::<__m128i>();
            [_mm_loadu_si128(ptr), _mm_loadu_si128(ptr.add(1))]
        }
    }

    #[inline(always)]
    fn u128_store_le(self, value: [__m128i; 2], output: &mut [u8]) {
        assert!(
            output.len() >= 32,
            "u128_store_le requires at least 32 bytes"
        );
        // SAFETY: Bounds checked above.
        unsafe {
            let ptr = output.as_mut_ptr().cast::<__m128i>();
            _mm_storeu_si128(ptr, value[0]);
            _mm_storeu_si128(ptr.add(1), value[1]);
        }
    }

    #[inline(always)]
    fn u128_splat(self, value: u128) -> [__m128i; 2] {
        // SAFETY: SSE2 is guaranteed on x86-64.
        let v = unsafe { _mm_set_epi64x((value >> 64) as i64, value as i64) };
        [v, v]
    }

    #[inline(always)]
    fn u128_zero(self) -> [__m128i; 2] {
        // SAFETY: SSE2 is guaranteed on x86-64.
        let z = unsafe { _mm_setzero_si128() };
        [z, z]
    }

    #[inline(always)]
    fn u128_xor(self, a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
        // SAFETY: SSE2 is guaranteed on x86-64.
        unsafe { [_mm_xor_si128(a[0], b[0]), _mm_xor_si128(a[1], b[1])] }
    }

    #[inline(always)]
    fn u128_clmul_lo_lo(self, a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
        #[target_feature(enable = "pclmulqdq")]
        #[inline]
        unsafe fn inner(a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
            [
                _mm_clmulepi64_si128::<0x00>(a[0], b[0]),
                _mm_clmulepi64_si128::<0x00>(a[1], b[1]),
            ]
        }
        // SAFETY: Token proves `pclmulqdq` is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_clmul_hi_hi(self, a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
        #[target_feature(enable = "pclmulqdq")]
        #[inline]
        unsafe fn inner(a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
            [
                _mm_clmulepi64_si128::<0x11>(a[0], b[0]),
                _mm_clmulepi64_si128::<0x11>(a[1], b[1]),
            ]
        }
        // SAFETY: Token proves `pclmulqdq` is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_clmul_lo_hi(self, a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
        #[target_feature(enable = "pclmulqdq")]
        #[inline]
        unsafe fn inner(a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
            [
                _mm_clmulepi64_si128::<0x10>(a[0], b[0]),
                _mm_clmulepi64_si128::<0x10>(a[1], b[1]),
            ]
        }
        // SAFETY: Token proves `pclmulqdq` is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_clmul_hi_lo(self, a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
        #[target_feature(enable = "pclmulqdq")]
        #[inline]
        unsafe fn inner(a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
            [
                _mm_clmulepi64_si128::<0x01>(a[0], b[0]),
                _mm_clmulepi64_si128::<0x01>(a[1], b[1]),
            ]
        }
        // SAFETY: Token proves `pclmulqdq` is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_swap64(self, value: [__m128i; 2]) -> [__m128i; 2] {
        // SAFETY: SSE2 is guaranteed on x86-64.
        unsafe {
            [
                _mm_shuffle_epi32::<0x4E>(value[0]),
                _mm_shuffle_epi32::<0x4E>(value[1]),
            ]
        }
    }

    #[inline(always)]
    fn u128_shl64(self, value: [__m128i; 2]) -> [__m128i; 2] {
        // SAFETY: SSE2 is guaranteed on x86-64.
        unsafe { [_mm_slli_si128::<8>(value[0]), _mm_slli_si128::<8>(value[1])] }
    }

    #[inline(always)]
    fn u128_shr64(self, value: [__m128i; 2]) -> [__m128i; 2] {
        // SAFETY: SSE2 is guaranteed on x86-64.
        unsafe { [_mm_srli_si128::<8>(value[0]), _mm_srli_si128::<8>(value[1])] }
    }

    #[inline(always)]
    fn u128_unpack_lo64(self, a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
        // SAFETY: SSE2 is guaranteed on x86-64.
        unsafe {
            [
                _mm_unpacklo_epi64(a[0], b[0]),
                _mm_unpacklo_epi64(a[1], b[1]),
            ]
        }
    }

    #[inline(always)]
    fn u128_unpack_hi64(self, a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
        // SAFETY: SSE2 is guaranteed on x86-64.
        unsafe {
            [
                _mm_unpackhi_epi64(a[0], b[0]),
                _mm_unpackhi_epi64(a[1], b[1]),
            ]
        }
    }

    #[inline(always)]
    fn u128_unzip_even(self, a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
        [a[0], b[0]]
    }

    #[inline(always)]
    fn u128_unzip_odd(self, a: [__m128i; 2], b: [__m128i; 2]) -> [__m128i; 2] {
        [a[1], b[1]]
    }

    #[inline(always)]
    fn u128_xor_fold(self, value: [__m128i; 2]) -> u128 {
        #[target_feature(enable = "sse4.2")]
        #[inline]
        unsafe fn inner(v: [__m128i; 2]) -> u128 {
            let x = _mm_xor_si128(v[0], v[1]);
            let lo = _mm_cvtsi128_si64(x) as u64;
            let hi = _mm_extract_epi64::<1>(x) as u64;
            u128::from(lo) | (u128::from(hi) << 64)
        }
        // SAFETY: Token proves `sse4.2` is available.
        unsafe { inner(value) }
    }
}

impl Simd for NativeX86V3C {
    impl_x86_avx2_common_simd!();

    type U128 = __m256i;
    const U128_LANES: usize = 2;

    #[inline(always)]
    fn execute<O: Operation<Self>>(self, operation: O) -> O::Output {
        // SAFETY: Token proves the full x86v3c feature bundle is available.
        unsafe { self.execute_v3c(operation) }
    }

    #[inline(always)]
    fn u128_load(self, input: &[u128]) -> __m256i {
        assert!(input.len() >= 2, "u128_load requires at least 2 elements");
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(ptr: *const u128) -> __m256i {
            _mm256_loadu_si256(ptr.cast())
        }
        // SAFETY: Bounds checked above; token proves AVX2 is available.
        unsafe { inner(input.as_ptr()) }
    }

    #[inline(always)]
    fn u128_store(self, value: __m256i, output: &mut [u128]) {
        assert!(output.len() >= 2, "u128_store requires at least 2 elements");
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(value: __m256i, ptr: *mut u128) {
            _mm256_storeu_si256(ptr.cast(), value);
        }
        // SAFETY: Bounds checked above; token proves AVX2 is available.
        unsafe { inner(value, output.as_mut_ptr()) }
    }

    #[inline(always)]
    fn u128_load_le(self, input: &[u8]) -> __m256i {
        self.u8_load(input)
    }

    #[inline(always)]
    fn u128_store_le(self, value: __m256i, output: &mut [u8]) {
        self.u8_store(value, output);
    }

    #[inline(always)]
    fn u128_splat(self, value: u128) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(value: u128) -> __m256i {
            let lane = _mm_set_epi64x((value >> 64) as i64, value as i64);
            _mm256_broadcastsi128_si256(lane)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u128_zero(self) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner() -> __m256i {
            _mm256_setzero_si256()
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner() }
    }

    #[inline(always)]
    fn u128_xor(self, a: __m256i, b: __m256i) -> __m256i {
        self.u8_xor(a, b)
    }

    #[inline(always)]
    fn u128_clmul_lo_lo(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2,vpclmulqdq")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_clmulepi64_epi128::<0x00>(a, b)
        }
        // SAFETY: Token proves AVX2 and VPCLMULQDQ are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_clmul_hi_hi(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2,vpclmulqdq")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_clmulepi64_epi128::<0x11>(a, b)
        }
        // SAFETY: Token proves AVX2 and VPCLMULQDQ are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_clmul_lo_hi(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2,vpclmulqdq")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_clmulepi64_epi128::<0x10>(a, b)
        }
        // SAFETY: Token proves AVX2 and VPCLMULQDQ are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_clmul_hi_lo(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2,vpclmulqdq")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_clmulepi64_epi128::<0x01>(a, b)
        }
        // SAFETY: Token proves AVX2 and VPCLMULQDQ are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_swap64(self, value: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(v: __m256i) -> __m256i {
            _mm256_shuffle_epi32::<0x4E>(v)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u128_shl64(self, value: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(v: __m256i) -> __m256i {
            _mm256_slli_si256::<8>(v)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u128_shr64(self, value: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(v: __m256i) -> __m256i {
            _mm256_srli_si256::<8>(v)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u128_unpack_lo64(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_unpacklo_epi64(a, b)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_unpack_hi64(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_unpackhi_epi64(a, b)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_unzip_even(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_permute2x128_si256::<0x20>(a, b)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_unzip_odd(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_permute2x128_si256::<0x31>(a, b)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_xor_fold(self, value: __m256i) -> u128 {
        #[target_feature(enable = "avx2,sse4.2")]
        #[inline]
        unsafe fn inner(v: __m256i) -> u128 {
            let x = _mm_xor_si128(_mm256_castsi256_si128(v), _mm256_extracti128_si256::<1>(v));
            let lo = _mm_cvtsi128_si64(x) as u64;
            let hi = _mm_extract_epi64::<1>(x) as u64;
            u128::from(lo) | (u128::from(hi) << 64)
        }
        // SAFETY: Token proves AVX2 and SSE4.2 are available.
        unsafe { inner(value) }
    }
}

impl X86V3C for NativeX86V3C {
    #[inline(always)]
    fn u8_gf_mul(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2,gfni")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_gf2p8mul_epi8(a, b)
        }
        // SAFETY: Token proves AVX2 (implying AVX) and GFNI are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_gf_affine<const IMM: i32>(self, x: __m256i, matrix: __m256i) -> __m256i {
        #[target_feature(enable = "avx2,gfni")]
        #[inline]
        unsafe fn inner<const B: i32>(x: __m256i, matrix: __m256i) -> __m256i {
            _mm256_gf2p8affine_epi64_epi8::<B>(x, matrix)
        }
        // SAFETY: Token proves AVX2 (implying AVX) and GFNI are available.
        unsafe { inner::<IMM>(x, matrix) }
    }

    #[inline(always)]
    fn u8_shuffle128(self, value: __m256i, indices: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(v: __m256i, idx: __m256i) -> __m256i {
            _mm256_shuffle_epi8(v, idx)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(value, indices) }
    }

    #[inline(always)]
    fn u8_unpack_lo128(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_unpacklo_epi8(a, b)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_unpack_hi128(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_unpackhi_epi8(a, b)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u16_unpack_lo128(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_unpacklo_epi16(a, b)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u16_unpack_hi128(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_unpackhi_epi16(a, b)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u32_unpack_lo128(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_unpacklo_epi32(a, b)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u32_unpack_hi128(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_unpackhi_epi32(a, b)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u64_unpack_lo128(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_unpacklo_epi64(a, b)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u64_unpack_hi128(self, a: __m256i, b: __m256i) -> __m256i {
        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn inner(a: __m256i, b: __m256i) -> __m256i {
            _mm256_unpackhi_epi64(a, b)
        }
        // SAFETY: Token proves AVX2 is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_to_u128(self, value: __m256i) -> __m256i {
        value
    }

    #[inline(always)]
    fn u128_to_u8(self, value: __m256i) -> __m256i {
        value
    }
}

impl Simd for NativeX86V4C {
    type U8 = __m512i;
    const U8_LANES: usize = 64;

    type U16 = __m512i;
    const U16_LANES: usize = 32;

    type U32 = __m512i;
    const U32_LANES: usize = 16;

    type U64 = __m512i;
    const U64_LANES: usize = 8;

    type U128 = __m512i;
    const U128_LANES: usize = 4;

    type U32x4 = __m128i;
    type U8Table = __m512i;

    #[inline(always)]
    fn execute<O: Operation<Self>>(self, operation: O) -> O::Output {
        // SAFETY: Token proves the full x86v4c feature bundle is available.
        unsafe { self.execute_v4c(operation) }
    }

    impl_x86_common_u32x4_and_scalar!();

    #[inline(always)]
    fn u8_load(self, input: &[u8]) -> __m512i {
        assert!(input.len() >= 64, "u8_load requires at least 64 bytes");
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(ptr: *const u8) -> __m512i {
            _mm512_loadu_si512(ptr.cast())
        }
        // SAFETY: Bounds checked above; token proves AVX-512F is available.
        unsafe { inner(input.as_ptr()) }
    }

    #[inline(always)]
    fn u8_store(self, value: __m512i, output: &mut [u8]) {
        assert!(output.len() >= 64, "u8_store requires at least 64 bytes");
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(value: __m512i, ptr: *mut u8) {
            _mm512_storeu_si512(ptr.cast(), value);
        }
        // SAFETY: Bounds checked above; token proves AVX-512F is available.
        unsafe { inner(value, output.as_mut_ptr()) }
    }

    #[inline(always)]
    fn u8_load_partial(self, input: &[u8]) -> __m512i {
        if input.len() >= 64 {
            return self.u8_load(input);
        }
        let mut buf = [0u8; 64];
        buf[..input.len()].copy_from_slice(input);
        self.u8_load(&buf)
    }

    #[inline(always)]
    fn u8_store_partial(self, value: __m512i, output: &mut [u8]) {
        if output.len() >= 64 {
            self.u8_store(value, output);
            return;
        }
        let mut buf = [0u8; 64];
        self.u8_store(value, &mut buf);
        output.copy_from_slice(&buf[..output.len()]);
    }

    #[inline(always)]
    fn u8_splat(self, value: u8) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(v: u8) -> __m512i {
            _mm512_set1_epi8(v as i8)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u8_add(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_add_epi8(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_sub(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_sub_epi8(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_add_saturating(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_adds_epu8(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_sub_saturating(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_subs_epu8(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_and(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_and_si512(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_or(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_or_si512(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_xor(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_xor_si512(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_andnot(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_andnot_si512(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_min(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_min_epu8(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_max(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_max_epu8(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_eq(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            let mask = _mm512_cmpeq_epi8_mask(a, b);
            _mm512_maskz_set1_epi8(mask, -1)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_gt(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            let mask = _mm512_cmpgt_epu8_mask(a, b);
            _mm512_maskz_set1_epi8(mask, -1)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_movemask(self, value: __m512i) -> u64 {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i) -> u64 {
            _mm512_movepi8_mask(v)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u8_any(self, value: __m512i) -> bool {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i) -> bool {
            _mm512_cmpeq_epi8_mask(v, _mm512_setzero_si512()) != u64::MAX
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u8_all(self, value: __m512i) -> bool {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i) -> bool {
            _mm512_cmpeq_epi8_mask(v, _mm512_setzero_si512()) == 0
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u8_shl<const N: u32>(self, value: __m512i) -> __m512i {
        if N >= 8 {
            return self.u8_splat(0);
        }
        if N == 0 {
            return value;
        }
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i, shift: u32, mask: u8) -> __m512i {
            let s = _mm_set_epi64x(0, i64::from(shift));
            _mm512_and_si512(
                core::arch::x86_64::_mm512_sll_epi16(v, s),
                _mm512_set1_epi8(mask as i8),
            )
        }
        // SAFETY: `N` is in `1..=7`; token proves AVX-512BW is available.
        unsafe { inner(value, N, 0xFFu8 << N) }
    }

    #[inline(always)]
    fn u8_shr<const N: u32>(self, value: __m512i) -> __m512i {
        if N >= 8 {
            return self.u8_splat(0);
        }
        if N == 0 {
            return value;
        }
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i, shift: u32, mask: u8) -> __m512i {
            let s = _mm_set_epi64x(0, i64::from(shift));
            _mm512_and_si512(
                core::arch::x86_64::_mm512_srl_epi16(v, s),
                _mm512_set1_epi8(mask as i8),
            )
        }
        // SAFETY: `N` is in `1..=7`; token proves AVX-512BW is available.
        unsafe { inner(value, N, 0xFFu8 >> N) }
    }

    #[inline(always)]
    fn u8_table_load(self, table: &[u8; 16]) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(table: &[u8; 16]) -> __m512i {
            _mm512_broadcast_i32x4(_mm_loadu_si128(table.as_ptr().cast()))
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(table) }
    }

    #[inline(always)]
    fn u8_table_lookup(self, table: __m512i, indices: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(table: __m512i, indices: __m512i) -> __m512i {
            _mm512_shuffle_epi8(table, indices)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(table, indices) }
    }

    #[inline(always)]
    fn u8_zip_lo(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f,avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            // Place low 4 qwords of `a` and `b` into the low 64-bit half of each 128-bit lane,
            // then interleave bytes within each 128-bit lane.
            let idx = _mm512_setr_epi64(0, 0, 1, 1, 2, 2, 3, 3);
            let ap = _mm512_permutexvar_epi64(idx, a);
            let bp = _mm512_permutexvar_epi64(idx, b);
            _mm512_unpacklo_epi8(ap, bp)
        }
        // SAFETY: Token proves AVX-512F and AVX-512BW are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_zip_hi(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f,avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            let idx = _mm512_setr_epi64(4, 4, 5, 5, 6, 6, 7, 7);
            let ap = _mm512_permutexvar_epi64(idx, a);
            let bp = _mm512_permutexvar_epi64(idx, b);
            _mm512_unpacklo_epi8(ap, bp)
        }
        // SAFETY: Token proves AVX-512F and AVX-512BW are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_unzip_even(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f,avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            let shuf = _mm512_broadcast_i32x4(_mm_setr_epi8(
                0, 2, 4, 6, 8, 10, 12, 14, -1, -1, -1, -1, -1, -1, -1, -1,
            ));
            let ea = _mm512_shuffle_epi8(a, shuf);
            let eb = _mm512_shuffle_epi8(b, shuf);
            let idx = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
            _mm512_permutex2var_epi64(ea, idx, eb)
        }
        // SAFETY: Token proves AVX-512F and AVX-512BW are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_unzip_odd(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f,avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            let shuf = _mm512_broadcast_i32x4(_mm_setr_epi8(
                1, 3, 5, 7, 9, 11, 13, 15, -1, -1, -1, -1, -1, -1, -1, -1,
            ));
            let oa = _mm512_shuffle_epi8(a, shuf);
            let ob = _mm512_shuffle_epi8(b, shuf);
            let idx = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
            _mm512_permutex2var_epi64(oa, idx, ob)
        }
        // SAFETY: Token proves AVX-512F and AVX-512BW are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_xor_fold(self, value: __m512i) -> u8 {
        #[target_feature(enable = "avx512f,avx2")]
        #[inline]
        unsafe fn inner(v: __m512i) -> u8 {
            let lo256 = _mm512_extracti64x4_epi64::<0>(v);
            let hi256 = _mm512_extracti64x4_epi64::<1>(v);
            let x256 = _mm256_xor_si256(lo256, hi256);
            let lo128 = _mm256_extracti128_si256::<0>(x256);
            let hi128 = _mm256_extracti128_si256::<1>(x256);
            let x128 = _mm_xor_si128(lo128, hi128);
            let w = (_mm_cvtsi128_si64(x128) as u64) ^ (_mm_extract_epi64::<1>(x128) as u64);
            let w = w ^ (w >> 32);
            let w = w ^ (w >> 16);
            let w = w ^ (w >> 8);
            w as u8
        }
        // SAFETY: Token proves AVX-512F and AVX2 are available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u16_load(self, input: &[u16]) -> __m512i {
        assert!(input.len() >= 32, "u16_load requires at least 32 elements");
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(ptr: *const u16) -> __m512i {
            _mm512_loadu_si512(ptr.cast())
        }
        // SAFETY: Bounds checked above; token proves AVX-512F is available.
        unsafe { inner(input.as_ptr()) }
    }

    #[inline(always)]
    fn u16_store(self, value: __m512i, output: &mut [u16]) {
        assert!(
            output.len() >= 32,
            "u16_store requires at least 32 elements"
        );
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(value: __m512i, ptr: *mut u16) {
            _mm512_storeu_si512(ptr.cast(), value);
        }
        // SAFETY: Bounds checked above; token proves AVX-512F is available.
        unsafe { inner(value, output.as_mut_ptr()) }
    }

    #[inline(always)]
    fn u16_splat(self, value: u16) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(v: u16) -> __m512i {
            _mm512_set1_epi16(v as i16)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u16_add(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_add_epi16(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u16_sub(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_sub_epi16(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u16_mul(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_mullo_epi16(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u16_mul_high(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_mulhi_epu16(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u16_min(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_min_epu16(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u16_max(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_max_epu16(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u16_and(self, a: __m512i, b: __m512i) -> __m512i {
        self.u8_and(a, b)
    }

    #[inline(always)]
    fn u16_or(self, a: __m512i, b: __m512i) -> __m512i {
        self.u8_or(a, b)
    }

    #[inline(always)]
    fn u16_xor(self, a: __m512i, b: __m512i) -> __m512i {
        self.u8_xor(a, b)
    }

    #[inline(always)]
    fn u16_shl<const N: u32>(self, value: __m512i) -> __m512i {
        if N >= 16 {
            return self.u16_splat(0);
        }
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i, shift: u32) -> __m512i {
            core::arch::x86_64::_mm512_sll_epi16(v, _mm_set_epi64x(0, i64::from(shift)))
        }
        // SAFETY: `N < 16`; token proves AVX-512BW is available.
        unsafe { inner(value, N) }
    }

    #[inline(always)]
    fn u16_shr<const N: u32>(self, value: __m512i) -> __m512i {
        if N >= 16 {
            return self.u16_splat(0);
        }
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i, shift: u32) -> __m512i {
            core::arch::x86_64::_mm512_srl_epi16(v, _mm_set_epi64x(0, i64::from(shift)))
        }
        // SAFETY: `N < 16`; token proves AVX-512BW is available.
        unsafe { inner(value, N) }
    }

    #[inline(always)]
    fn u32_load(self, input: &[u32]) -> __m512i {
        assert!(input.len() >= 16, "u32_load requires at least 16 elements");
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(ptr: *const u32) -> __m512i {
            _mm512_loadu_si512(ptr.cast())
        }
        // SAFETY: Bounds checked above; token proves AVX-512F is available.
        unsafe { inner(input.as_ptr()) }
    }

    #[inline(always)]
    fn u32_store(self, value: __m512i, output: &mut [u32]) {
        assert!(
            output.len() >= 16,
            "u32_store requires at least 16 elements"
        );
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(value: __m512i, ptr: *mut u32) {
            _mm512_storeu_si512(ptr.cast(), value);
        }
        // SAFETY: Bounds checked above; token proves AVX-512F is available.
        unsafe { inner(value, output.as_mut_ptr()) }
    }

    #[inline(always)]
    fn u32_load_le(self, input: &[u8]) -> __m512i {
        self.u8_load(input)
    }

    #[inline(always)]
    fn u32_store_le(self, value: __m512i, output: &mut [u8]) {
        self.u8_store(value, output);
    }

    #[inline(always)]
    fn u32_load_be(self, input: &[u8]) -> __m512i {
        let v = self.u8_load(input);
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i) -> __m512i {
            let mask = _mm512_broadcast_i32x4(bswap32_mask_128());
            _mm512_shuffle_epi8(v, mask)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(v) }
    }

    #[inline(always)]
    fn u32_store_be(self, value: __m512i, output: &mut [u8]) {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i) -> __m512i {
            let mask = _mm512_broadcast_i32x4(bswap32_mask_128());
            _mm512_shuffle_epi8(v, mask)
        }
        // SAFETY: Token proves AVX-512BW is available.
        let swapped = unsafe { inner(value) };
        self.u8_store(swapped, output);
    }

    #[inline(always)]
    fn u32_splat(self, value: u32) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(v: u32) -> __m512i {
            _mm512_set1_epi32(v as i32)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u32_add(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_add_epi32(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u32_sub(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_sub_epi32(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u32_mul(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_mullo_epi32(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u32_mul_high(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            let even = _mm512_srli_epi64::<32>(_mm512_mul_epu32(a, b));
            let odd = _mm512_mul_epu32(_mm512_srli_epi64::<32>(a), _mm512_srli_epi64::<32>(b));
            core::arch::x86_64::_mm512_mask_mov_epi32(even, 0xAAAA, odd)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u32_and(self, a: __m512i, b: __m512i) -> __m512i {
        self.u8_and(a, b)
    }

    #[inline(always)]
    fn u32_or(self, a: __m512i, b: __m512i) -> __m512i {
        self.u8_or(a, b)
    }

    #[inline(always)]
    fn u32_xor(self, a: __m512i, b: __m512i) -> __m512i {
        self.u8_xor(a, b)
    }

    #[inline(always)]
    fn u32_andnot(self, a: __m512i, b: __m512i) -> __m512i {
        self.u8_andnot(a, b)
    }

    #[inline(always)]
    fn u32_shl<const N: u32>(self, value: __m512i) -> __m512i {
        if N >= 32 {
            return self.u32_splat(0);
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(v: __m512i, shift: u32) -> __m512i {
            core::arch::x86_64::_mm512_sll_epi32(v, _mm_set_epi64x(0, i64::from(shift)))
        }
        // SAFETY: `N < 32`; token proves AVX-512F is available.
        unsafe { inner(value, N) }
    }

    #[inline(always)]
    fn u32_shr<const N: u32>(self, value: __m512i) -> __m512i {
        if N >= 32 {
            return self.u32_splat(0);
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(v: __m512i, shift: u32) -> __m512i {
            core::arch::x86_64::_mm512_srl_epi32(v, _mm_set_epi64x(0, i64::from(shift)))
        }
        // SAFETY: `N < 32`; token proves AVX-512F is available.
        unsafe { inner(value, N) }
    }

    #[inline(always)]
    fn u32_rotate_right<const N: u32>(self, value: __m512i) -> __m512i {
        macro_rules! dispatch_ror32 {
            ($($r:literal),* $(,)?) => {
                match N & 31 {
                    0 => value,
                    $(
                        $r => {
                            #[target_feature(enable = "avx512f")]
                            #[inline]
                            unsafe fn inner(v: __m512i) -> __m512i {
                                _mm512_ror_epi32::<$r>(v)
                            }
                            // SAFETY: Token proves AVX-512F is available.
                            unsafe { inner(value) }
                        }
                    )*
                    _ => unreachable!("N & 31 is always in 0..32"),
                }
            };
        }
        dispatch_ror32!(
            1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
            25, 26, 27, 28, 29, 30, 31
        )
    }

    #[inline(always)]
    fn u32_rotate_left<const N: u32>(self, value: __m512i) -> __m512i {
        macro_rules! dispatch_rol32 {
            ($($r:literal),* $(,)?) => {
                match N & 31 {
                    0 => value,
                    $(
                        $r => {
                            #[target_feature(enable = "avx512f")]
                            #[inline]
                            unsafe fn inner(v: __m512i) -> __m512i {
                                _mm512_rol_epi32::<$r>(v)
                            }
                            // SAFETY: Token proves AVX-512F is available.
                            unsafe { inner(value) }
                        }
                    )*
                    _ => unreachable!("N & 31 is always in 0..32"),
                }
            };
        }
        dispatch_rol32!(
            1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
            25, 26, 27, 28, 29, 30, 31
        )
    }

    #[inline(always)]
    fn u32_min(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_min_epu32(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u32_max(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_max_epu32(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u32_eq(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            let mask = _mm512_cmpeq_epi32_mask(a, b);
            _mm512_maskz_set1_epi32(mask, -1)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u32_select(self, mask: __m512i, when_true: __m512i, when_false: __m512i) -> __m512i {
        // `VPTERNLOGD` truth table 0xCA: `(a & b) | (!a & c)`.
        self.u32_ternary::<0xCA>(mask, when_true, when_false)
    }

    #[inline(always)]
    fn u64_load(self, input: &[u64]) -> __m512i {
        assert!(input.len() >= 8, "u64_load requires at least 8 elements");
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(ptr: *const u64) -> __m512i {
            _mm512_loadu_si512(ptr.cast())
        }
        // SAFETY: Bounds checked above; token proves AVX-512F is available.
        unsafe { inner(input.as_ptr()) }
    }

    #[inline(always)]
    fn u64_store(self, value: __m512i, output: &mut [u64]) {
        assert!(output.len() >= 8, "u64_store requires at least 8 elements");
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(value: __m512i, ptr: *mut u64) {
            _mm512_storeu_si512(ptr.cast(), value);
        }
        // SAFETY: Bounds checked above; token proves AVX-512F is available.
        unsafe { inner(value, output.as_mut_ptr()) }
    }

    #[inline(always)]
    fn u64_load_le(self, input: &[u8]) -> __m512i {
        self.u8_load(input)
    }

    #[inline(always)]
    fn u64_store_le(self, value: __m512i, output: &mut [u8]) {
        self.u8_store(value, output);
    }

    #[inline(always)]
    fn u64_load_be(self, input: &[u8]) -> __m512i {
        let v = self.u8_load(input);
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i) -> __m512i {
            let mask = _mm512_broadcast_i32x4(_mm_setr_epi8(
                7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8,
            ));
            _mm512_shuffle_epi8(v, mask)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(v) }
    }

    #[inline(always)]
    fn u64_store_be(self, value: __m512i, output: &mut [u8]) {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i) -> __m512i {
            let mask = _mm512_broadcast_i32x4(_mm_setr_epi8(
                7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8,
            ));
            _mm512_shuffle_epi8(v, mask)
        }
        // SAFETY: Token proves AVX-512BW is available.
        let swapped = unsafe { inner(value) };
        self.u8_store(swapped, output);
    }

    #[inline(always)]
    fn u64_splat(self, value: u64) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(v: u64) -> __m512i {
            _mm512_set1_epi64(v as i64)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u64_add(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_add_epi64(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u64_sub(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_sub_epi64(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u64_mul_lo32(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_mul_epu32(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u64_and(self, a: __m512i, b: __m512i) -> __m512i {
        self.u8_and(a, b)
    }

    #[inline(always)]
    fn u64_or(self, a: __m512i, b: __m512i) -> __m512i {
        self.u8_or(a, b)
    }

    #[inline(always)]
    fn u64_xor(self, a: __m512i, b: __m512i) -> __m512i {
        self.u8_xor(a, b)
    }

    #[inline(always)]
    fn u64_andnot(self, a: __m512i, b: __m512i) -> __m512i {
        self.u8_andnot(a, b)
    }

    #[inline(always)]
    fn u64_shl<const N: u32>(self, value: __m512i) -> __m512i {
        if N >= 64 {
            return self.u64_splat(0);
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(v: __m512i, shift: u32) -> __m512i {
            core::arch::x86_64::_mm512_sll_epi64(v, _mm_set_epi64x(0, i64::from(shift)))
        }
        // SAFETY: `N < 64`; token proves AVX-512F is available.
        unsafe { inner(value, N) }
    }

    #[inline(always)]
    fn u64_shr<const N: u32>(self, value: __m512i) -> __m512i {
        if N >= 64 {
            return self.u64_splat(0);
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(v: __m512i, shift: u32) -> __m512i {
            core::arch::x86_64::_mm512_srl_epi64(v, _mm_set_epi64x(0, i64::from(shift)))
        }
        // SAFETY: `N < 64`; token proves AVX-512F is available.
        unsafe { inner(value, N) }
    }

    #[inline(always)]
    fn u64_rotate_right<const N: u32>(self, value: __m512i) -> __m512i {
        macro_rules! dispatch_ror64 {
            ($($r:literal),* $(,)?) => {
                match N & 63 {
                    0 => value,
                    $(
                        $r => {
                            #[target_feature(enable = "avx512f")]
                            #[inline]
                            unsafe fn inner(v: __m512i) -> __m512i {
                                _mm512_ror_epi64::<$r>(v)
                            }
                            // SAFETY: Token proves AVX-512F is available.
                            unsafe { inner(value) }
                        }
                    )*
                    _ => unreachable!("N & 63 is always in 0..64"),
                }
            };
        }
        dispatch_ror64!(
            1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
            25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
            47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63
        )
    }

    #[inline(always)]
    fn u64_rotate_left<const N: u32>(self, value: __m512i) -> __m512i {
        macro_rules! dispatch_rol64 {
            ($($r:literal),* $(,)?) => {
                match N & 63 {
                    0 => value,
                    $(
                        $r => {
                            #[target_feature(enable = "avx512f")]
                            #[inline]
                            unsafe fn inner(v: __m512i) -> __m512i {
                                _mm512_rol_epi64::<$r>(v)
                            }
                            // SAFETY: Token proves AVX-512F is available.
                            unsafe { inner(value) }
                        }
                    )*
                    _ => unreachable!("N & 63 is always in 0..64"),
                }
            };
        }
        dispatch_rol64!(
            1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
            25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
            47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63
        )
    }

    #[inline(always)]
    fn u64_eor3(self, a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        self.u64_ternary::<0x96>(a, b, c)
    }

    #[inline(always)]
    fn u64_eq(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            let mask = _mm512_cmpeq_epi64_mask(a, b);
            _mm512_maskz_set1_epi64(mask, -1)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u64_gt_signed(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            let mask = _mm512_cmpgt_epi64_mask(a, b);
            _mm512_maskz_set1_epi64(mask, -1)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u64_lt(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            let mask = _mm512_cmplt_epu64_mask(a, b);
            _mm512_maskz_set1_epi64(mask, -1)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u64_sum(self, value: __m512i) -> u64 {
        #[target_feature(enable = "avx512f,avx2")]
        #[inline]
        unsafe fn inner(v: __m512i) -> u64 {
            let lo256 = _mm512_extracti64x4_epi64::<0>(v);
            let hi256 = _mm512_extracti64x4_epi64::<1>(v);
            let sum256 = _mm256_add_epi64(lo256, hi256);
            let lo = _mm256_extracti128_si256::<0>(sum256);
            let hi = _mm256_extracti128_si256::<1>(sum256);
            let sum = core::arch::x86_64::_mm_add_epi64(lo, hi);
            (_mm_cvtsi128_si64(sum) as u64).wrapping_add(_mm_extract_epi64::<1>(sum) as u64)
        }
        // SAFETY: Token proves AVX-512F and AVX2 are available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u64_select(self, mask: __m512i, when_true: __m512i, when_false: __m512i) -> __m512i {
        self.u64_ternary::<0xCA>(mask, when_true, when_false)
    }

    // -- U128 --

    #[inline(always)]
    fn u128_load(self, input: &[u128]) -> __m512i {
        assert!(input.len() >= 4, "u128_load requires at least 4 elements");
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(ptr: *const u128) -> __m512i {
            _mm512_loadu_si512(ptr.cast())
        }
        // SAFETY: Bounds checked above; token proves AVX-512F is available.
        unsafe { inner(input.as_ptr()) }
    }

    #[inline(always)]
    fn u128_store(self, value: __m512i, output: &mut [u128]) {
        assert!(output.len() >= 4, "u128_store requires at least 4 elements");
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(value: __m512i, ptr: *mut u128) {
            _mm512_storeu_si512(ptr.cast(), value);
        }
        // SAFETY: Bounds checked above; token proves AVX-512F is available.
        unsafe { inner(value, output.as_mut_ptr()) }
    }

    #[inline(always)]
    fn u128_load_le(self, input: &[u8]) -> __m512i {
        self.u8_load(input)
    }

    #[inline(always)]
    fn u128_store_le(self, value: __m512i, output: &mut [u8]) {
        self.u8_store(value, output);
    }

    #[inline(always)]
    fn u128_splat(self, value: u128) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(value: u128) -> __m512i {
            let lane = _mm_set_epi64x((value >> 64) as i64, value as i64);
            _mm512_broadcast_i32x4(lane)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u128_zero(self) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner() -> __m512i {
            _mm512_setzero_si512()
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner() }
    }

    #[inline(always)]
    fn u128_xor(self, a: __m512i, b: __m512i) -> __m512i {
        self.u8_xor(a, b)
    }

    #[inline(always)]
    fn u128_eor3(self, a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        self.u64_ternary::<0x96>(a, b, c)
    }

    #[inline(always)]
    fn u128_clmul_lo_lo(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f,vpclmulqdq")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_clmulepi64_epi128::<0x00>(a, b)
        }
        // SAFETY: Token proves AVX-512F and VPCLMULQDQ are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_clmul_hi_hi(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f,vpclmulqdq")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_clmulepi64_epi128::<0x11>(a, b)
        }
        // SAFETY: Token proves AVX-512F and VPCLMULQDQ are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_clmul_lo_hi(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f,vpclmulqdq")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_clmulepi64_epi128::<0x10>(a, b)
        }
        // SAFETY: Token proves AVX-512F and VPCLMULQDQ are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_clmul_hi_lo(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f,vpclmulqdq")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_clmulepi64_epi128::<0x01>(a, b)
        }
        // SAFETY: Token proves AVX-512F and VPCLMULQDQ are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_swap64(self, value: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(v: __m512i) -> __m512i {
            _mm512_shuffle_epi32::<_MM_PERM_BADC>(v)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u128_shl64(self, value: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i) -> __m512i {
            _mm512_bslli_epi128::<8>(v)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u128_shr64(self, value: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i) -> __m512i {
            _mm512_bsrli_epi128::<8>(v)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u128_unpack_lo64(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_unpacklo_epi64(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_unpack_hi64(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_unpackhi_epi64(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_unzip_even(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_shuffle_i64x2::<0x88>(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_unzip_odd(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_shuffle_i64x2::<0xDD>(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u128_xor_fold(self, value: __m512i) -> u128 {
        #[target_feature(enable = "avx512f,avx2,sse4.2")]
        #[inline]
        unsafe fn inner(v: __m512i) -> u128 {
            let lo256 = _mm512_extracti64x4_epi64::<0>(v);
            let hi256 = _mm512_extracti64x4_epi64::<1>(v);
            let x256 = _mm256_xor_si256(lo256, hi256);
            let x128 = _mm_xor_si128(
                _mm256_castsi256_si128(x256),
                _mm256_extracti128_si256::<1>(x256),
            );
            let lo = _mm_cvtsi128_si64(x128) as u64;
            let hi = _mm_extract_epi64::<1>(x128) as u64;
            u128::from(lo) | (u128::from(hi) << 64)
        }
        // SAFETY: Token proves AVX-512F, AVX2, and SSE4.2 are available.
        unsafe { inner(value) }
    }

    #[inline(always)]
    fn u8_to_u16(self, value: __m512i) -> __m512i {
        value
    }

    #[inline(always)]
    fn u16_to_u8(self, value: __m512i) -> __m512i {
        value
    }

    #[inline(always)]
    fn u8_to_u32(self, value: __m512i) -> __m512i {
        value
    }

    #[inline(always)]
    fn u32_to_u8(self, value: __m512i) -> __m512i {
        value
    }

    #[inline(always)]
    fn u8_to_u64(self, value: __m512i) -> __m512i {
        value
    }

    #[inline(always)]
    fn u64_to_u8(self, value: __m512i) -> __m512i {
        value
    }

    #[inline(always)]
    fn u32_to_u64(self, value: __m512i) -> __m512i {
        value
    }

    #[inline(always)]
    fn u64_to_u32(self, value: __m512i) -> __m512i {
        value
    }
}

impl X86V3C for NativeX86V4C {
    #[inline(always)]
    fn u8_gf_mul(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f,gfni")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_gf2p8mul_epi8(a, b)
        }
        // SAFETY: Token proves AVX-512F and GFNI are available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_gf_affine<const IMM: i32>(self, x: __m512i, matrix: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f,gfni")]
        #[inline]
        unsafe fn inner<const B: i32>(x: __m512i, matrix: __m512i) -> __m512i {
            _mm512_gf2p8affine_epi64_epi8::<B>(x, matrix)
        }
        // SAFETY: Token proves AVX-512F and GFNI are available.
        unsafe { inner::<IMM>(x, matrix) }
    }

    #[inline(always)]
    fn u8_shuffle128(self, value: __m512i, indices: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(v: __m512i, idx: __m512i) -> __m512i {
            _mm512_shuffle_epi8(v, idx)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(value, indices) }
    }

    #[inline(always)]
    fn u8_unpack_lo128(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_unpacklo_epi8(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_unpack_hi128(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_unpackhi_epi8(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u16_unpack_lo128(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_unpacklo_epi16(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u16_unpack_hi128(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512bw")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_unpackhi_epi16(a, b)
        }
        // SAFETY: Token proves AVX-512BW is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u32_unpack_lo128(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_unpacklo_epi32(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u32_unpack_hi128(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_unpackhi_epi32(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u64_unpack_lo128(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_unpacklo_epi64(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u64_unpack_hi128(self, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> __m512i {
            _mm512_unpackhi_epi64(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u8_to_u128(self, value: __m512i) -> __m512i {
        value
    }

    #[inline(always)]
    fn u128_to_u8(self, value: __m512i) -> __m512i {
        value
    }
}

impl X86V4C for NativeX86V4C {
    #[inline(always)]
    fn sha256_rounds2(self, a: __m128i, b: __m128i, k: __m128i) -> __m128i {
        #[target_feature(enable = "sha")]
        #[inline]
        unsafe fn inner(a: __m128i, b: __m128i, k: __m128i) -> __m128i {
            _mm_sha256rnds2_epu32(a, b, k)
        }
        // SAFETY: Token proves `sha` is available.
        unsafe { inner(a, b, k) }
    }

    #[inline(always)]
    fn sha256_msg1(self, a: __m128i, b: __m128i) -> __m128i {
        #[target_feature(enable = "sha")]
        #[inline]
        unsafe fn inner(a: __m128i, b: __m128i) -> __m128i {
            _mm_sha256msg1_epu32(a, b)
        }
        // SAFETY: Token proves `sha` is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn sha256_msg2(self, a: __m128i, b: __m128i) -> __m128i {
        #[target_feature(enable = "sha")]
        #[inline]
        unsafe fn inner(a: __m128i, b: __m128i) -> __m128i {
            _mm_sha256msg2_epu32(a, b)
        }
        // SAFETY: Token proves `sha` is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u32_ternary<const MASK: i32>(self, a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner<const M: i32>(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
            _mm512_ternarylogic_epi32::<M>(a, b, c)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner::<MASK>(a, b, c) }
    }

    #[inline(always)]
    fn u64_ternary<const MASK: i32>(self, a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner<const M: i32>(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
            _mm512_ternarylogic_epi64::<M>(a, b, c)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner::<MASK>(a, b, c) }
    }

    #[inline(always)]
    fn u64_madd52lo(self, acc: __m512i, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512ifma")]
        #[inline]
        unsafe fn inner(acc: __m512i, a: __m512i, b: __m512i) -> __m512i {
            _mm512_madd52lo_epu64(acc, a, b)
        }
        // SAFETY: Token proves AVX-512IFMA is available.
        unsafe { inner(acc, a, b) }
    }

    #[inline(always)]
    fn u64_madd52hi(self, acc: __m512i, a: __m512i, b: __m512i) -> __m512i {
        #[target_feature(enable = "avx512ifma")]
        #[inline]
        unsafe fn inner(acc: __m512i, a: __m512i, b: __m512i) -> __m512i {
            _mm512_madd52hi_epu64(acc, a, b)
        }
        // SAFETY: Token proves AVX-512IFMA is available.
        unsafe { inner(acc, a, b) }
    }

    #[inline(always)]
    fn u32_eq_mask(self, a: __m512i, b: __m512i) -> u16 {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> u16 {
            _mm512_cmpeq_epi32_mask(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn u64_eq_mask(self, a: __m512i, b: __m512i) -> u8 {
        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn inner(a: __m512i, b: __m512i) -> u8 {
            _mm512_cmpeq_epi64_mask(a, b)
        }
        // SAFETY: Token proves AVX-512F is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn aes_enc_round(self, state: __m512i, round_key: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f,vaes")]
        #[inline]
        unsafe fn inner(state: __m512i, rk: __m512i) -> __m512i {
            _mm512_aesenc_epi128(state, rk)
        }
        // SAFETY: Token proves AVX-512F and VAES are available.
        unsafe { inner(state, round_key) }
    }

    #[inline(always)]
    fn aes_enc_last(self, state: __m512i, round_key: __m512i) -> __m512i {
        #[target_feature(enable = "avx512f,vaes")]
        #[inline]
        unsafe fn inner(state: __m512i, rk: __m512i) -> __m512i {
            _mm512_aesenclast_epi128(state, rk)
        }
        // SAFETY: Token proves AVX-512F and VAES are available.
        unsafe { inner(state, round_key) }
    }

    #[inline(always)]
    fn u64_leading_zeros(self, value: __m512i) -> __m512i {
        #[target_feature(enable = "avx512cd")]
        #[inline]
        unsafe fn inner(v: __m512i) -> __m512i {
            _mm512_lzcnt_epi64(v)
        }
        // SAFETY: Token proves AVX-512CD is available.
        unsafe { inner(value) }
    }
}
