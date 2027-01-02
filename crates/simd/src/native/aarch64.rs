//! Native AArch64 SIMD backends: [`NativeNeon`] and [`NativeArmV9`].

use core::arch::aarch64::{
    __crc32cb, __crc32cd, __crc32ch, __crc32cw, uint8x16_t, uint16x8_t, uint32x4_t, uint64x2_t,
    vaddq_u8, vaddq_u16, vaddq_u32, vaddq_u64, vaddv_u8, vaeseq_u8, vaesmcq_u8, vandq_u8,
    vandq_u16, vandq_u32, vandq_u64, vbcaxq_u64, vbicq_u8, vbicq_u32, vbicq_u64, vbslq_u32,
    vbslq_u64, vceqq_u8, vceqq_u32, vceqq_u64, vcgtq_s64, vcgtq_u8, vcltq_u64, vdupq_n_s8,
    vdupq_n_s16, vdupq_n_s32, vdupq_n_s64, vdupq_n_u8, vdupq_n_u16, vdupq_n_u32, vdupq_n_u64,
    veor3q_u64, veorq_u8, veorq_u16, veorq_u32, veorq_u64, vextq_u32, vextq_u64, vget_high_u8,
    vget_low_u8, vget_low_u16, vget_low_u32, vgetq_lane_u64, vld1q_u8, vld1q_u16, vld1q_u32,
    vld1q_u64, vmaxq_u8, vmaxq_u16, vmaxq_u32, vmaxvq_u8, vminq_u8, vminq_u16, vminq_u32,
    vminvq_u8, vmlal_high_u16, vmlal_high_u32, vmlal_u16, vmlal_u32, vmovn_u64, vmull_high_p8,
    vmull_high_p64, vmull_high_u16, vmull_high_u32, vmull_p8, vmull_p64, vmull_u16, vmull_u32,
    vmulq_u16, vmulq_u32, vorrq_u8, vorrq_u16, vorrq_u32, vorrq_u64, vqaddq_u8, vqsubq_u8,
    vqtbl1q_u8, vreinterpret_p8_u8, vreinterpretq_p8_u8, vreinterpretq_p64_u64,
    vreinterpretq_s64_u64, vreinterpretq_u8_u16, vreinterpretq_u8_u32, vreinterpretq_u8_u64,
    vreinterpretq_u16_p16, vreinterpretq_u16_u8, vreinterpretq_u32_u8, vreinterpretq_u32_u64,
    vreinterpretq_u64_u8, vreinterpretq_u64_u32, vrev32q_u8, vrev64q_u8, vrev64q_u32,
    vsha256h2q_u32, vsha256hq_u32, vsha256su0q_u32, vsha256su1q_u32, vsha512h2q_u64, vsha512hq_u64,
    vsha512su0q_u64, vsha512su1q_u64, vshlq_n_u64, vshlq_u8, vshlq_u16, vshlq_u32, vshlq_u64,
    vshrn_high_n_u32, vshrn_high_n_u64, vshrn_n_u32, vshrn_n_u64, vshrq_n_u8, vsriq_n_u64,
    vst1q_u8, vst1q_u16, vst1q_u32, vst1q_u64, vsubq_u8, vsubq_u16, vsubq_u32, vsubq_u64,
    vtrn1q_u64, vtrn2q_u64, vuzp1q_u8, vuzp1q_u32, vuzp2q_u8, vuzp2q_u32, vxarq_u64, vzip1q_u8,
    vzip1q_u32, vzip1q_u64, vzip2q_u8, vzip2q_u32, vzip2q_u64,
};

use crate::{ArmV9, Neon, Operation, Simd};

/// Native AArch64 NEON + SHA-256 + AES/PMULL + CRC32 capability token.
#[derive(Clone, Copy, Debug)]
pub struct NativeNeon {
    _private: (),
}

/// Native AArch64 NEON + SHA-256 + AES/PMULL + CRC32 + SHA3 (`XAR`/`EOR3`)
/// capability token (Apple Silicon M1+ and AWS Graviton 3).
#[derive(Clone, Copy, Debug)]
pub struct NativeNeonSha3 {
    _private: (),
}

/// Native Armv9 (NEON + SHA2 + AES/PMULL + CRC32 + SHA3/SHA512 + SVE2)
/// capability token.
#[derive(Clone, Copy, Debug)]
pub struct NativeArmV9 {
    _private: (),
}

impl NativeNeon {
    /// Detects whether the current CPU supports NEON, SHA2, AES/PMULL, and CRC32.
    #[inline]
    pub fn new() -> Option<Self> {
        #[cfg(feature = "std")]
        let supported = std::arch::is_aarch64_feature_detected!("neon")
            && std::arch::is_aarch64_feature_detected!("sha2")
            && std::arch::is_aarch64_feature_detected!("aes")
            && std::arch::is_aarch64_feature_detected!("pmull")
            && std::arch::is_aarch64_feature_detected!("crc");

        #[cfg(not(feature = "std"))]
        let supported = cfg!(all(
            target_feature = "neon",
            target_feature = "sha2",
            target_feature = "aes",
            target_feature = "crc",
        ));

        supported.then_some(Self { _private: () })
    }

    #[inline]
    #[target_feature(enable = "neon,sha2,aes,crc")]
    unsafe fn execute_neon<O: Operation<Self>>(self, operation: O) -> O::Output {
        operation.neon(self)
    }
}

impl NativeNeonSha3 {
    /// Detects whether the current CPU supports NEON, SHA2, AES/PMULL, CRC32,
    /// and ARMv8.2 SHA3 (`XAR`/`EOR3`).
    #[inline]
    pub fn new() -> Option<Self> {
        #[cfg(feature = "std")]
        let supported = std::arch::is_aarch64_feature_detected!("neon")
            && std::arch::is_aarch64_feature_detected!("sha2")
            && std::arch::is_aarch64_feature_detected!("aes")
            && std::arch::is_aarch64_feature_detected!("pmull")
            && std::arch::is_aarch64_feature_detected!("crc")
            && std::arch::is_aarch64_feature_detected!("sha3");

        #[cfg(not(feature = "std"))]
        let supported = cfg!(all(
            target_feature = "neon",
            target_feature = "sha2",
            target_feature = "aes",
            target_feature = "crc",
            target_feature = "sha3",
        ));

        supported.then_some(Self { _private: () })
    }

    #[inline]
    #[target_feature(enable = "neon,sha2,aes,crc,sha3")]
    unsafe fn execute_neon_sha3<O: Operation<Self>>(self, operation: O) -> O::Output {
        operation.neon(self)
    }
}

impl NativeArmV9 {
    /// Detects whether the current CPU supports the Armv9 profile (NEON, SHA2,
    /// AES/PMULL, CRC32, SHA3/SHA512, SVE, and SVE2).
    #[inline]
    pub fn new() -> Option<Self> {
        #[cfg(feature = "std")]
        let supported = std::arch::is_aarch64_feature_detected!("neon")
            && std::arch::is_aarch64_feature_detected!("sha2")
            && std::arch::is_aarch64_feature_detected!("aes")
            && std::arch::is_aarch64_feature_detected!("pmull")
            && std::arch::is_aarch64_feature_detected!("crc")
            && std::arch::is_aarch64_feature_detected!("sha3")
            && std::arch::is_aarch64_feature_detected!("sve")
            && std::arch::is_aarch64_feature_detected!("sve2");

        #[cfg(not(feature = "std"))]
        let supported = cfg!(all(
            target_feature = "neon",
            target_feature = "sha2",
            target_feature = "aes",
            target_feature = "crc",
            target_feature = "sha3",
            target_feature = "sve",
            target_feature = "sve2",
        ));

        supported.then_some(Self { _private: () })
    }

    #[inline]
    #[target_feature(enable = "neon,sha2,aes,crc,sha3,sve,sve2")]
    unsafe fn execute_arm_v9<O: Operation<Self>>(self, operation: O) -> O::Output {
        operation.arm_v9(self)
    }
}

/// Builds a 16-byte `vqtbl1q_u8` shuffle table corresponding to a `u32x4_shuffle` mask.
#[inline(always)]
const fn shuffle_u32x4_bytes(mask: i32) -> [u8; 16] {
    // Each 2-bit selector is in 0..=3, so `lane * 4 + offset <= 15` fits in `u8`.
    let l0 = ((mask & 3) * 4) as u8;
    let l1 = (((mask >> 2) & 3) * 4) as u8;
    let l2 = (((mask >> 4) & 3) * 4) as u8;
    let l3 = (((mask >> 6) & 3) * 4) as u8;
    [
        l0,
        l0 + 1,
        l0 + 2,
        l0 + 3,
        l1,
        l1 + 1,
        l1 + 2,
        l1 + 3,
        l2,
        l2 + 1,
        l2 + 2,
        l2 + 3,
        l3,
        l3 + 1,
        l3 + 2,
        l3 + 3,
    ]
}

/// Builds a 4-lane `u32` selection mask for `u32x4_blend`.
#[inline(always)]
const fn blend_u32x4_mask(mask: i32) -> [u32; 4] {
    [
        if (mask & 1) != 0 { u32::MAX } else { 0 },
        if (mask & 2) != 0 { u32::MAX } else { 0 },
        if (mask & 4) != 0 { u32::MAX } else { 0 },
        if (mask & 8) != 0 { u32::MAX } else { 0 },
    ]
}

#[inline(always)]
unsafe fn neon_u64_rotate_right<const N: u32>(value: uint64x2_t) -> uint64x2_t {
    macro_rules! dispatch_ror64_neon {
        ($($r:literal => $l:literal),* $(,)?) => {
            match N & 63 {
                0 => value,
                32 => vreinterpretq_u64_u32(vrev64q_u32(vreinterpretq_u32_u64(value))),
                24 => {
                    const TBL: [u8; 16] = [
                        3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10,
                    ];
                    vreinterpretq_u64_u8(vqtbl1q_u8(
                        vreinterpretq_u8_u64(value),
                        vld1q_u8(TBL.as_ptr()),
                    ))
                }
                16 => {
                    const TBL: [u8; 16] = [
                        2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9,
                    ];
                    vreinterpretq_u64_u8(vqtbl1q_u8(
                        vreinterpretq_u8_u64(value),
                        vld1q_u8(TBL.as_ptr()),
                    ))
                }
                $(
                    $r => vsriq_n_u64::<$r>(vshlq_n_u64::<$l>(value), value),
                )*
                _ => unreachable!("N & 63 is always in 0..64"),
            }
        };
    }
    dispatch_ror64_neon!(
        1 => 63, 2 => 62, 3 => 61, 4 => 60, 5 => 59, 6 => 58, 7 => 57, 8 => 56,
        9 => 55, 10 => 54, 11 => 53, 12 => 52, 13 => 51, 14 => 50, 15 => 49,
        17 => 47, 18 => 46, 19 => 45, 20 => 44, 21 => 43, 22 => 42, 23 => 41,
        25 => 39, 26 => 38, 27 => 37, 28 => 36, 29 => 35, 30 => 34, 31 => 33,
        33 => 31, 34 => 30, 35 => 29, 36 => 28, 37 => 27, 38 => 26, 39 => 25,
        40 => 24, 41 => 23, 42 => 22, 43 => 21, 44 => 20, 45 => 19, 46 => 18,
        47 => 17, 48 => 16, 49 => 15, 50 => 14, 51 => 13, 52 => 12, 53 => 11,
        54 => 10, 55 => 9, 56 => 8, 57 => 7, 58 => 6, 59 => 5, 60 => 4,
        61 => 3, 62 => 2, 63 => 1
    )
}

#[inline(always)]
unsafe fn sha3_u64_xar<const N: u32>(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
    macro_rules! dispatch_xar64 {
        ($($r:literal),* $(,)?) => {
            match N & 63 {
                $(
                    $r => {
                        #[target_feature(enable = "sha3")]
                        #[inline]
                        unsafe fn inner(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                            vxarq_u64::<$r>(a, b)
                        }
                        inner(a, b)
                    }
                )*
                _ => unreachable!("N & 63 is always in 0..64"),
            }
        };
    }
    dispatch_xar64!(
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
        25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
        48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63
    )
}

#[inline(always)]
unsafe fn sha3_u64_eor3(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
    #[target_feature(enable = "sha3")]
    #[inline]
    unsafe fn inner(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
        veor3q_u64(a, b, c)
    }
    inner(a, b, c)
}

macro_rules! impl_aarch64_sha3_overrides {
    (no_sha3) => {};
    (with_sha3) => {
        #[inline(always)]
        fn u64_xor_rotate_right<const N: u32>(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
            // SAFETY: Token proves `sha3` is available.
            unsafe { sha3_u64_xar::<N>(a, b) }
        }

        #[inline(always)]
        fn u64_eor3(self, a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
            // SAFETY: Token proves `sha3` is available.
            unsafe { sha3_u64_eor3(a, b, c) }
        }

        #[inline(always)]
        fn u128_eor3(self, a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
            // SAFETY: Token proves `sha3` is available.
            unsafe { sha3_u64_eor3(a, b, c) }
        }
    };
}

macro_rules! impl_aarch64_simd_and_neon {
    ($token:ident, $trampoline:ident, $has_sha3:tt) => {
        impl Simd for $token {
            type U8 = uint8x16_t;
            const U8_LANES: usize = 16;

            type U16 = uint16x8_t;
            const U16_LANES: usize = 8;

            type U32 = uint32x4_t;
            const U32_LANES: usize = 4;

            type U64 = uint64x2_t;
            const U64_LANES: usize = 2;

            type U128 = uint64x2_t;
            const U128_LANES: usize = 1;

            type U32x4 = uint32x4_t;
            type U8Table = uint8x16_t;

            #[inline(always)]
            fn execute<O: Operation<Self>>(self, operation: O) -> O::Output {
                // SAFETY: Holding `self` proves runtime detection verified every
                // target feature enabled by `$trampoline`.
                unsafe { self.$trampoline(operation) }
            }

            #[inline(always)]
            fn clmul_u64(self, a: u64, b: u64) -> u128 {
                #[target_feature(enable = "aes")]
                #[inline]
                unsafe fn inner(a: u64, b: u64) -> u128 {
                    vmull_p64(a, b)
                }
                // SAFETY: Token proves `aes` (including PMULL) is available.
                unsafe { inner(a, b) }
            }

            #[inline(always)]
            fn crc32c_u8(self, crc: u32, byte: u8) -> u32 {
                #[target_feature(enable = "crc")]
                #[inline]
                unsafe fn inner(crc: u32, byte: u8) -> u32 {
                    __crc32cb(crc, byte)
                }
                // SAFETY: Token proves `crc` is available.
                unsafe { inner(crc, byte) }
            }

            #[inline(always)]
            fn crc32c_u16(self, crc: u32, word: u16) -> u32 {
                #[target_feature(enable = "crc")]
                #[inline]
                unsafe fn inner(crc: u32, word: u16) -> u32 {
                    __crc32ch(crc, word)
                }
                // SAFETY: Token proves `crc` is available.
                unsafe { inner(crc, word) }
            }

            #[inline(always)]
            fn crc32c_u32(self, crc: u32, word: u32) -> u32 {
                #[target_feature(enable = "crc")]
                #[inline]
                unsafe fn inner(crc: u32, word: u32) -> u32 {
                    __crc32cw(crc, word)
                }
                // SAFETY: Token proves `crc` is available.
                unsafe { inner(crc, word) }
            }

            #[inline(always)]
            fn crc32c_u64(self, crc: u32, word: u64) -> u32 {
                #[target_feature(enable = "crc")]
                #[inline]
                unsafe fn inner(crc: u32, word: u64) -> u32 {
                    __crc32cd(crc, word)
                }
                // SAFETY: Token proves `crc` is available.
                unsafe { inner(crc, word) }
            }

            // -- U32x4 --

            #[inline(always)]
            fn u32x4_load(self, input: &[u32]) -> uint32x4_t {
                assert!(input.len() >= 4, "u32x4_load requires at least 4 elements");
                // SAFETY: Bounds checked above; `vld1q_u32` allows unaligned loads.
                unsafe { vld1q_u32(input.as_ptr()) }
            }

            #[inline(always)]
            fn u32x4_store(self, value: uint32x4_t, output: &mut [u32]) {
                assert!(
                    output.len() >= 4,
                    "u32x4_store requires at least 4 elements"
                );
                // SAFETY: Bounds checked above; `vst1q_u32` allows unaligned stores.
                unsafe { vst1q_u32(output.as_mut_ptr(), value) }
            }

            #[inline(always)]
            fn u32x4_load_le(self, input: &[u8]) -> uint32x4_t {
                self.u8_to_u32(self.u8_load(input))
            }

            #[inline(always)]
            fn u32x4_store_le(self, value: uint32x4_t, output: &mut [u8]) {
                self.u8_store(self.u32_to_u8(value), output)
            }

            #[inline(always)]
            fn u32x4_load_be(self, input: &[u8]) -> uint32x4_t {
                let bytes = self.u8_load(input);
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vreinterpretq_u32_u8(vrev32q_u8(bytes)) }
            }

            #[inline(always)]
            fn u32x4_store_be(self, value: uint32x4_t, output: &mut [u8]) {
                // SAFETY: NEON is guaranteed on this backend.
                let swapped = unsafe { vrev32q_u8(vreinterpretq_u8_u32(value)) };
                self.u8_store(swapped, output);
            }

            #[inline(always)]
            fn u32x4_splat(self, value: u32) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vdupq_n_u32(value) }
            }

            #[inline(always)]
            fn u32x4_add(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vaddq_u32(a, b) }
            }

            #[inline(always)]
            fn u32x4_sub(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vsubq_u32(a, b) }
            }

            #[inline(always)]
            fn u32x4_xor(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { veorq_u32(a, b) }
            }

            #[inline(always)]
            fn u32x4_and(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vandq_u32(a, b) }
            }

            #[inline(always)]
            fn u32x4_or(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vorrq_u32(a, b) }
            }

            #[inline(always)]
            fn u32x4_rotate_right<const N: u32>(self, value: uint32x4_t) -> uint32x4_t {
                self.u32_rotate_right::<N>(value)
            }

            #[inline(always)]
            fn u32x4_shuffle<const MASK: i32>(self, value: uint32x4_t) -> uint32x4_t {
                let idx = shuffle_u32x4_bytes(MASK);
                // SAFETY: `idx` has 16 bytes; NEON is guaranteed on this backend.
                unsafe {
                    let tbl = vld1q_u8(idx.as_ptr());
                    vreinterpretq_u32_u8(vqtbl1q_u8(vreinterpretq_u8_u32(value), tbl))
                }
            }

            #[inline(always)]
            fn u32x4_align<const N: i32>(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend; every `vextq_u32` immediate is in 1..=3.
                unsafe {
                    match N & 3 {
                        0 => b,
                        1 => vextq_u32::<1>(b, a),
                        2 => vextq_u32::<2>(b, a),
                        _ => vextq_u32::<3>(b, a),
                    }
                }
            }

            #[inline(always)]
            fn u32x4_blend<const MASK: i32>(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                let raw = blend_u32x4_mask(MASK);
                // SAFETY: `raw` has 4 `u32`s; NEON is guaranteed on this backend.
                unsafe {
                    let m = vld1q_u32(raw.as_ptr());
                    vbslq_u32(m, b, a)
                }
            }

            #[inline(always)]
            fn u32x4_zip_lo(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vzip1q_u32(a, b) }
            }

            #[inline(always)]
            fn u32x4_zip_hi(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vzip2q_u32(a, b) }
            }

            #[inline(always)]
            fn u32x4_zip64_lo(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe {
                    vreinterpretq_u32_u64(vtrn1q_u64(
                        vreinterpretq_u64_u32(a),
                        vreinterpretq_u64_u32(b),
                    ))
                }
            }

            #[inline(always)]
            fn u32x4_zip64_hi(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe {
                    vreinterpretq_u32_u64(vtrn2q_u64(
                        vreinterpretq_u64_u32(a),
                        vreinterpretq_u64_u32(b),
                    ))
                }
            }

            #[inline(always)]
            fn u32x4_unzip_lo(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vuzp1q_u32(a, b) }
            }

            #[inline(always)]
            fn u32x4_unzip_hi(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vuzp2q_u32(a, b) }
            }

            // -- U8 --

            #[inline(always)]
            fn u8_load(self, input: &[u8]) -> uint8x16_t {
                assert!(input.len() >= 16, "u8_load requires at least 16 bytes");
                // SAFETY: Bounds checked above.
                unsafe { vld1q_u8(input.as_ptr()) }
            }

            #[inline(always)]
            fn u8_store(self, value: uint8x16_t, output: &mut [u8]) {
                assert!(output.len() >= 16, "u8_store requires at least 16 bytes");
                // SAFETY: Bounds checked above.
                unsafe { vst1q_u8(output.as_mut_ptr(), value) }
            }

            #[inline(always)]
            fn u8_load_partial(self, input: &[u8]) -> uint8x16_t {
                if input.len() >= 16 {
                    return self.u8_load(input);
                }
                let mut buf = [0u8; 16];
                buf[..input.len()].copy_from_slice(input);
                self.u8_load(&buf)
            }

            #[inline(always)]
            fn u8_store_partial(self, value: uint8x16_t, output: &mut [u8]) {
                if output.len() >= 16 {
                    self.u8_store(value, output);
                    return;
                }
                let mut buf = [0u8; 16];
                self.u8_store(value, &mut buf);
                output.copy_from_slice(&buf[..output.len()]);
            }

            #[inline(always)]
            fn u8_splat(self, value: u8) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vdupq_n_u8(value) }
            }

            #[inline(always)]
            fn u8_add(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vaddq_u8(a, b) }
            }

            #[inline(always)]
            fn u8_sub(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vsubq_u8(a, b) }
            }

            #[inline(always)]
            fn u8_add_saturating(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vqaddq_u8(a, b) }
            }

            #[inline(always)]
            fn u8_sub_saturating(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vqsubq_u8(a, b) }
            }

            #[inline(always)]
            fn u8_and(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vandq_u8(a, b) }
            }

            #[inline(always)]
            fn u8_or(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vorrq_u8(a, b) }
            }

            #[inline(always)]
            fn u8_xor(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { veorq_u8(a, b) }
            }

            #[inline(always)]
            fn u8_andnot(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON `vbicq_u8(x, y)` computes `x & !y`.
                unsafe { vbicq_u8(b, a) }
            }

            #[inline(always)]
            fn u8_min(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vminq_u8(a, b) }
            }

            #[inline(always)]
            fn u8_max(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vmaxq_u8(a, b) }
            }

            #[inline(always)]
            fn u8_eq(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vceqq_u8(a, b) }
            }

            #[inline(always)]
            fn u8_gt(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vcgtq_u8(a, b) }
            }

            #[inline(always)]
            fn u8_movemask(self, value: uint8x16_t) -> u64 {
                const WEIGHTS: [u8; 16] =
                    [1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128];
                // SAFETY: `WEIGHTS` has 16 bytes; NEON is guaranteed on this backend.
                unsafe {
                    let bits = vshrq_n_u8::<7>(value);
                    let weights = vld1q_u8(WEIGHTS.as_ptr());
                    let weighted = vandq_u8(vsubq_u8(vdupq_n_u8(0), bits), weights);
                    let lo = u64::from(vaddv_u8(vget_low_u8(weighted)));
                    let hi = u64::from(vaddv_u8(vget_high_u8(weighted)));
                    lo | (hi << 8)
                }
            }

            #[inline(always)]
            fn u8_any(self, value: uint8x16_t) -> bool {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vmaxvq_u8(value) != 0 }
            }

            #[inline(always)]
            fn u8_all(self, value: uint8x16_t) -> bool {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vminvq_u8(value) != 0 }
            }

            #[inline(always)]
            fn u8_shl<const N: u32>(self, value: uint8x16_t) -> uint8x16_t {
                if N >= 8 {
                    return self.u8_splat(0);
                }
                // SAFETY: `N < 8` fits in `i8`; positive shift count shifts left.
                unsafe { vshlq_u8(value, vdupq_n_s8(N as i8)) }
            }

            #[inline(always)]
            fn u8_shr<const N: u32>(self, value: uint8x16_t) -> uint8x16_t {
                if N >= 8 {
                    return self.u8_splat(0);
                }
                // SAFETY: `N < 8` fits in `i8`; negative shift count shifts right logically.
                unsafe { vshlq_u8(value, vdupq_n_s8(-(N as i8))) }
            }

            #[inline(always)]
            fn u8_table_load(self, table: &[u8; 16]) -> uint8x16_t {
                self.u8_load(table)
            }

            #[inline(always)]
            fn u8_table_lookup(self, table: uint8x16_t, indices: uint8x16_t) -> uint8x16_t {
                // Mask bits 4..6 so `0..128` wraps mod 16 and `>= 128` stays `>= 16` -> 0,
                // matching x86 `pshufb` semantics across all 256 byte values.
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vqtbl1q_u8(table, vandq_u8(indices, vdupq_n_u8(0x8F))) }
            }

            #[inline(always)]
            fn u8_zip_lo(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vzip1q_u8(a, b) }
            }

            #[inline(always)]
            fn u8_zip_hi(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vzip2q_u8(a, b) }
            }

            #[inline(always)]
            fn u8_unzip_even(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vuzp1q_u8(a, b) }
            }

            #[inline(always)]
            fn u8_unzip_odd(self, a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vuzp2q_u8(a, b) }
            }

            #[inline(always)]
            fn u8_xor_fold(self, value: uint8x16_t) -> u8 {
                // SAFETY: NEON is guaranteed on this backend.
                let (lo, hi) = unsafe {
                    let v = vreinterpretq_u64_u8(value);
                    (vgetq_lane_u64::<0>(v), vgetq_lane_u64::<1>(v))
                };
                let x = lo ^ hi;
                let x = x ^ (x >> 32);
                let x = x ^ (x >> 16);
                let x = x ^ (x >> 8);
                // Truncation to the low byte completes the 8-bit XOR fold.
                x as u8
            }

            // -- U16 --

            #[inline(always)]
            fn u16_load(self, input: &[u16]) -> uint16x8_t {
                assert!(input.len() >= 8, "u16_load requires at least 8 elements");
                // SAFETY: Bounds checked above.
                unsafe { vld1q_u16(input.as_ptr()) }
            }

            #[inline(always)]
            fn u16_store(self, value: uint16x8_t, output: &mut [u16]) {
                assert!(output.len() >= 8, "u16_store requires at least 8 elements");
                // SAFETY: Bounds checked above.
                unsafe { vst1q_u16(output.as_mut_ptr(), value) }
            }

            #[inline(always)]
            fn u16_splat(self, value: u16) -> uint16x8_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vdupq_n_u16(value) }
            }

            #[inline(always)]
            fn u16_add(self, a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vaddq_u16(a, b) }
            }

            #[inline(always)]
            fn u16_sub(self, a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vsubq_u16(a, b) }
            }

            #[inline(always)]
            fn u16_mul(self, a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vmulq_u16(a, b) }
            }

            #[inline(always)]
            fn u16_mul_high(self, a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe {
                    let lo = vmull_u16(vget_low_u16(a), vget_low_u16(b));
                    let hi = vmull_high_u16(a, b);
                    vshrn_high_n_u32::<16>(vshrn_n_u32::<16>(lo), hi)
                }
            }

            #[inline(always)]
            fn u16_min(self, a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vminq_u16(a, b) }
            }

            #[inline(always)]
            fn u16_max(self, a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vmaxq_u16(a, b) }
            }

            #[inline(always)]
            fn u16_and(self, a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vandq_u16(a, b) }
            }

            #[inline(always)]
            fn u16_or(self, a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vorrq_u16(a, b) }
            }

            #[inline(always)]
            fn u16_xor(self, a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { veorq_u16(a, b) }
            }

            #[inline(always)]
            fn u16_shl<const N: u32>(self, value: uint16x8_t) -> uint16x8_t {
                if N >= 16 {
                    return self.u16_splat(0);
                }
                // SAFETY: `N < 16` fits in `i16`.
                unsafe { vshlq_u16(value, vdupq_n_s16(N as i16)) }
            }

            #[inline(always)]
            fn u16_shr<const N: u32>(self, value: uint16x8_t) -> uint16x8_t {
                if N >= 16 {
                    return self.u16_splat(0);
                }
                // SAFETY: `N < 16` fits in `i16`.
                unsafe { vshlq_u16(value, vdupq_n_s16(-(N as i16))) }
            }

            // -- U32 --

            #[inline(always)]
            fn u32_load(self, input: &[u32]) -> uint32x4_t {
                self.u32x4_load(input)
            }

            #[inline(always)]
            fn u32_store(self, value: uint32x4_t, output: &mut [u32]) {
                self.u32x4_store(value, output)
            }

            #[inline(always)]
            fn u32_load_le(self, input: &[u8]) -> uint32x4_t {
                self.u32x4_load_le(input)
            }

            #[inline(always)]
            fn u32_store_le(self, value: uint32x4_t, output: &mut [u8]) {
                self.u32x4_store_le(value, output)
            }

            #[inline(always)]
            fn u32_load_be(self, input: &[u8]) -> uint32x4_t {
                self.u32x4_load_be(input)
            }

            #[inline(always)]
            fn u32_store_be(self, value: uint32x4_t, output: &mut [u8]) {
                self.u32x4_store_be(value, output)
            }

            #[inline(always)]
            fn u32_splat(self, value: u32) -> uint32x4_t {
                self.u32x4_splat(value)
            }

            #[inline(always)]
            fn u32_add(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                self.u32x4_add(a, b)
            }

            #[inline(always)]
            fn u32_sub(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                self.u32x4_sub(a, b)
            }

            #[inline(always)]
            fn u32_mul(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vmulq_u32(a, b) }
            }

            #[inline(always)]
            fn u32_mul_high(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe {
                    let lo = vmull_u32(vget_low_u32(a), vget_low_u32(b));
                    let hi = vmull_high_u32(a, b);
                    vshrn_high_n_u64::<32>(vshrn_n_u64::<32>(lo), hi)
                }
            }

            #[inline(always)]
            fn u32_and(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                self.u32x4_and(a, b)
            }

            #[inline(always)]
            fn u32_or(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                self.u32x4_or(a, b)
            }

            #[inline(always)]
            fn u32_xor(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                self.u32x4_xor(a, b)
            }

            #[inline(always)]
            fn u32_andnot(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON `vbicq_u32(b, a)` computes `b & !a`.
                unsafe { vbicq_u32(b, a) }
            }

            #[inline(always)]
            fn u32_shl<const N: u32>(self, value: uint32x4_t) -> uint32x4_t {
                if N >= 32 {
                    return self.u32_splat(0);
                }
                // SAFETY: `N < 32` fits in `i32`.
                unsafe { vshlq_u32(value, vdupq_n_s32(N as i32)) }
            }

            #[inline(always)]
            fn u32_shr<const N: u32>(self, value: uint32x4_t) -> uint32x4_t {
                if N >= 32 {
                    return self.u32_splat(0);
                }
                // SAFETY: `N < 32` fits in `i32`.
                unsafe { vshlq_u32(value, vdupq_n_s32(-(N as i32))) }
            }

            #[inline(always)]
            fn u32_rotate_right<const N: u32>(self, value: uint32x4_t) -> uint32x4_t {
                let r = N & 31;
                if r == 0 {
                    return value;
                }
                // SAFETY: `r` is in `1..=31`, so both `r` and `32 - r` fit in `i32`.
                unsafe {
                    let right = vshlq_u32(value, vdupq_n_s32(-(r as i32)));
                    let left = vshlq_u32(value, vdupq_n_s32((32 - r) as i32));
                    vorrq_u32(right, left)
                }
            }

            #[inline(always)]
            fn u32_rotate_left<const N: u32>(self, value: uint32x4_t) -> uint32x4_t {
                let r = N & 31;
                if r == 0 {
                    return value;
                }
                // SAFETY: `r` is in `1..=31`, so both `r` and `32 - r` fit in `i32`.
                unsafe {
                    let left = vshlq_u32(value, vdupq_n_s32(r as i32));
                    let right = vshlq_u32(value, vdupq_n_s32(-((32 - r) as i32)));
                    vorrq_u32(left, right)
                }
            }

            #[inline(always)]
            fn u32_min(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vminq_u32(a, b) }
            }

            #[inline(always)]
            fn u32_max(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vmaxq_u32(a, b) }
            }

            #[inline(always)]
            fn u32_eq(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vceqq_u32(a, b) }
            }

            #[inline(always)]
            fn u32_select(
                self,
                mask: uint32x4_t,
                when_true: uint32x4_t,
                when_false: uint32x4_t,
            ) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vbslq_u32(mask, when_true, when_false) }
            }

            // -- U64 --

            #[inline(always)]
            fn u64_load(self, input: &[u64]) -> uint64x2_t {
                assert!(input.len() >= 2, "u64_load requires at least 2 elements");
                // SAFETY: Bounds checked above.
                unsafe { vld1q_u64(input.as_ptr()) }
            }

            #[inline(always)]
            fn u64_store(self, value: uint64x2_t, output: &mut [u64]) {
                assert!(output.len() >= 2, "u64_store requires at least 2 elements");
                // SAFETY: Bounds checked above.
                unsafe { vst1q_u64(output.as_mut_ptr(), value) }
            }

            #[inline(always)]
            fn u64_load_le(self, input: &[u8]) -> uint64x2_t {
                self.u8_to_u64(self.u8_load(input))
            }

            #[inline(always)]
            fn u64_store_le(self, value: uint64x2_t, output: &mut [u8]) {
                self.u8_store(self.u64_to_u8(value), output)
            }

            #[inline(always)]
            fn u64_load_be(self, input: &[u8]) -> uint64x2_t {
                let bytes = self.u8_load(input);
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vreinterpretq_u64_u8(vrev64q_u8(bytes)) }
            }

            #[inline(always)]
            fn u64_store_be(self, value: uint64x2_t, output: &mut [u8]) {
                // SAFETY: NEON is guaranteed on this backend.
                let swapped = unsafe { vrev64q_u8(vreinterpretq_u8_u64(value)) };
                self.u8_store(swapped, output);
            }

            #[inline(always)]
            fn u64_splat(self, value: u64) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vdupq_n_u64(value) }
            }

            #[inline(always)]
            fn u64_add(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vaddq_u64(a, b) }
            }

            #[inline(always)]
            fn u64_sub(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vsubq_u64(a, b) }
            }

            #[inline(always)]
            fn u64_mul_lo32(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vmull_u32(vmovn_u64(a), vmovn_u64(b)) }
            }

            #[inline(always)]
            fn u64_and(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vandq_u64(a, b) }
            }

            #[inline(always)]
            fn u64_or(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vorrq_u64(a, b) }
            }

            #[inline(always)]
            fn u64_xor(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { veorq_u64(a, b) }
            }

            #[inline(always)]
            fn u64_andnot(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON `vbicq_u64(b, a)` computes `b & !a`.
                unsafe { vbicq_u64(b, a) }
            }

            #[inline(always)]
            fn u64_shl<const N: u32>(self, value: uint64x2_t) -> uint64x2_t {
                if N >= 64 {
                    return self.u64_splat(0);
                }
                // SAFETY: `N < 64` fits in `i64`.
                unsafe { vshlq_u64(value, vdupq_n_s64(i64::from(N))) }
            }

            #[inline(always)]
            fn u64_shr<const N: u32>(self, value: uint64x2_t) -> uint64x2_t {
                if N >= 64 {
                    return self.u64_splat(0);
                }
                // SAFETY: `N < 64` fits in `i64`.
                unsafe { vshlq_u64(value, vdupq_n_s64(-i64::from(N))) }
            }

            #[inline(always)]
            fn u64_rotate_right<const N: u32>(self, value: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { neon_u64_rotate_right::<N>(value) }
            }

            #[inline(always)]
            fn u64_rotate_left<const N: u32>(self, value: uint64x2_t) -> uint64x2_t {
                let r = N & 63;
                if r == 0 {
                    return value;
                }
                // SAFETY: `r` is in `1..=63`.
                unsafe {
                    let left = vshlq_u64(value, vdupq_n_s64(i64::from(r)));
                    let right = vshlq_u64(value, vdupq_n_s64(-i64::from(64 - r)));
                    vorrq_u64(left, right)
                }
            }

            impl_aarch64_sha3_overrides!($has_sha3);

            #[inline(always)]
            fn u64_eq(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vceqq_u64(a, b) }
            }

            #[inline(always)]
            fn u64_gt_signed(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vcgtq_s64(vreinterpretq_s64_u64(a), vreinterpretq_s64_u64(b)) }
            }

            #[inline(always)]
            fn u64_lt(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vcltq_u64(a, b) }
            }

            #[inline(always)]
            fn u64_sum(self, value: uint64x2_t) -> u64 {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vgetq_lane_u64::<0>(value).wrapping_add(vgetq_lane_u64::<1>(value)) }
            }

            #[inline(always)]
            fn u64_select(
                self,
                mask: uint64x2_t,
                when_true: uint64x2_t,
                when_false: uint64x2_t,
            ) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vbslq_u64(mask, when_true, when_false) }
            }

            // -- U128 --

            #[inline(always)]
            fn u128_load(self, input: &[u128]) -> uint64x2_t {
                assert!(!input.is_empty(), "u128_load requires at least 1 element");
                // SAFETY: Bounds checked above; `vld1q_u64` allows unaligned loads.
                unsafe { vld1q_u64(input.as_ptr().cast()) }
            }

            #[inline(always)]
            fn u128_store(self, value: uint64x2_t, output: &mut [u128]) {
                assert!(!output.is_empty(), "u128_store requires at least 1 element");
                // SAFETY: Bounds checked above; `vst1q_u64` allows unaligned stores.
                unsafe { vst1q_u64(output.as_mut_ptr().cast(), value) }
            }

            #[inline(always)]
            fn u128_load_le(self, input: &[u8]) -> uint64x2_t {
                self.u8_to_u64(self.u8_load(input))
            }

            #[inline(always)]
            fn u128_store_le(self, value: uint64x2_t, output: &mut [u8]) {
                self.u8_store(self.u64_to_u8(value), output);
            }

            #[inline(always)]
            fn u128_splat(self, value: u128) -> uint64x2_t {
                let raw = [value as u64, (value >> 64) as u64];
                // SAFETY: `raw` has 2 `u64` lanes; NEON is guaranteed on this backend.
                unsafe { vld1q_u64(raw.as_ptr()) }
            }

            #[inline(always)]
            fn u128_zero(self) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vdupq_n_u64(0) }
            }

            #[inline(always)]
            fn u128_xor(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { veorq_u64(a, b) }
            }

            #[inline(always)]
            fn u128_clmul_lo_lo(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                #[target_feature(enable = "aes")]
                #[inline]
                unsafe fn inner(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                    core::mem::transmute(vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b)))
                }
                // SAFETY: Token proves `aes` (including PMULL) is available.
                unsafe { inner(a, b) }
            }

            #[inline(always)]
            fn u128_clmul_hi_hi(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                #[target_feature(enable = "aes")]
                #[inline]
                unsafe fn inner(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                    core::mem::transmute(vmull_high_p64(
                        vreinterpretq_p64_u64(a),
                        vreinterpretq_p64_u64(b),
                    ))
                }
                // SAFETY: Token proves `aes` (including PMULL) is available.
                unsafe { inner(a, b) }
            }

            #[inline(always)]
            fn u128_clmul_lo_hi(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                #[target_feature(enable = "aes")]
                #[inline]
                unsafe fn inner(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                    let b_sw = vextq_u64::<1>(b, b);
                    core::mem::transmute(vmull_p64(
                        vgetq_lane_u64::<0>(a),
                        vgetq_lane_u64::<0>(b_sw),
                    ))
                }
                // SAFETY: Token proves `aes` (including PMULL) is available.
                unsafe { inner(a, b) }
            }

            #[inline(always)]
            fn u128_clmul_hi_lo(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                #[target_feature(enable = "aes")]
                #[inline]
                unsafe fn inner(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                    // Swap `b` rather than `a` so loop-invariant constants like
                    // the reduction polynomial hoist out of inner loops.
                    let b_sw = vextq_u64::<1>(b, b);
                    core::mem::transmute(vmull_high_p64(
                        vreinterpretq_p64_u64(a),
                        vreinterpretq_p64_u64(b_sw),
                    ))
                }
                // SAFETY: Token proves `aes` (including PMULL) is available.
                unsafe { inner(a, b) }
            }

            #[inline(always)]
            fn u128_swap64(self, value: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vextq_u64::<1>(value, value) }
            }

            #[inline(always)]
            fn u128_shl64(self, value: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vextq_u64::<1>(vdupq_n_u64(0), value) }
            }

            #[inline(always)]
            fn u128_shr64(self, value: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vextq_u64::<1>(value, vdupq_n_u64(0)) }
            }

            #[inline(always)]
            fn u128_unpack_lo64(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vzip1q_u64(a, b) }
            }

            #[inline(always)]
            fn u128_unpack_hi64(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vzip2q_u64(a, b) }
            }

            #[inline(always)]
            fn u128_unzip_even(self, a: uint64x2_t, _b: uint64x2_t) -> uint64x2_t {
                a
            }

            #[inline(always)]
            fn u128_unzip_odd(self, _a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                b
            }

            #[inline(always)]
            fn u128_xor_fold(self, value: uint64x2_t) -> u128 {
                // SAFETY: NEON is guaranteed on this backend.
                let (lo, hi) = unsafe { (vgetq_lane_u64::<0>(value), vgetq_lane_u64::<1>(value)) };
                u128::from(lo) | (u128::from(hi) << 64)
            }

            // -- Bitcasts --

            #[inline(always)]
            fn u8_to_u16(self, value: uint8x16_t) -> uint16x8_t {
                // SAFETY: NEON register reinterpretation is a no-op.
                unsafe { vreinterpretq_u16_u8(value) }
            }

            #[inline(always)]
            fn u16_to_u8(self, value: uint16x8_t) -> uint8x16_t {
                // SAFETY: NEON register reinterpretation is a no-op.
                unsafe { vreinterpretq_u8_u16(value) }
            }

            #[inline(always)]
            fn u8_to_u32(self, value: uint8x16_t) -> uint32x4_t {
                // SAFETY: NEON register reinterpretation is a no-op.
                unsafe { vreinterpretq_u32_u8(value) }
            }

            #[inline(always)]
            fn u32_to_u8(self, value: uint32x4_t) -> uint8x16_t {
                // SAFETY: NEON register reinterpretation is a no-op.
                unsafe { vreinterpretq_u8_u32(value) }
            }

            #[inline(always)]
            fn u8_to_u64(self, value: uint8x16_t) -> uint64x2_t {
                // SAFETY: NEON register reinterpretation is a no-op.
                unsafe { vreinterpretq_u64_u8(value) }
            }

            #[inline(always)]
            fn u64_to_u8(self, value: uint64x2_t) -> uint8x16_t {
                // SAFETY: NEON register reinterpretation is a no-op.
                unsafe { vreinterpretq_u8_u64(value) }
            }

            #[inline(always)]
            fn u32_to_u64(self, value: uint32x4_t) -> uint64x2_t {
                // SAFETY: NEON register reinterpretation is a no-op.
                unsafe { vreinterpretq_u64_u32(value) }
            }

            #[inline(always)]
            fn u64_to_u32(self, value: uint64x2_t) -> uint32x4_t {
                // SAFETY: NEON register reinterpretation is a no-op.
                unsafe { vreinterpretq_u32_u64(value) }
            }
        }

        impl Neon for $token {
            #[inline(always)]
            fn sha256_h(self, abcd: uint32x4_t, efgh: uint32x4_t, wk: uint32x4_t) -> uint32x4_t {
                #[target_feature(enable = "sha2")]
                #[inline]
                unsafe fn inner(abcd: uint32x4_t, efgh: uint32x4_t, wk: uint32x4_t) -> uint32x4_t {
                    vsha256hq_u32(abcd, efgh, wk)
                }
                // SAFETY: Token proves `sha2` is available.
                unsafe { inner(abcd, efgh, wk) }
            }

            #[inline(always)]
            fn sha256_h2(self, efgh: uint32x4_t, abcd: uint32x4_t, wk: uint32x4_t) -> uint32x4_t {
                #[target_feature(enable = "sha2")]
                #[inline]
                unsafe fn inner(efgh: uint32x4_t, abcd: uint32x4_t, wk: uint32x4_t) -> uint32x4_t {
                    vsha256h2q_u32(efgh, abcd, wk)
                }
                // SAFETY: Token proves `sha2` is available.
                unsafe { inner(efgh, abcd, wk) }
            }

            #[inline(always)]
            fn sha256_su0(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                #[target_feature(enable = "sha2")]
                #[inline]
                unsafe fn inner(a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                    vsha256su0q_u32(a, b)
                }
                // SAFETY: Token proves `sha2` is available.
                unsafe { inner(a, b) }
            }

            #[inline(always)]
            fn sha256_su1(self, a: uint32x4_t, b: uint32x4_t, c: uint32x4_t) -> uint32x4_t {
                #[target_feature(enable = "sha2")]
                #[inline]
                unsafe fn inner(a: uint32x4_t, b: uint32x4_t, c: uint32x4_t) -> uint32x4_t {
                    vsha256su1q_u32(a, b, c)
                }
                // SAFETY: Token proves `sha2` is available.
                unsafe { inner(a, b, c) }
            }

            #[inline(always)]
            fn u8_table(self, table: uint8x16_t) -> uint8x16_t {
                table
            }

            #[inline(always)]
            fn u8_clmul_lo(self, a: uint8x16_t, b: uint8x16_t) -> uint16x8_t {
                // SAFETY: NEON `vmull_p8` is part of baseline AArch64 NEON.
                unsafe {
                    vreinterpretq_u16_p16(vmull_p8(
                        vreinterpret_p8_u8(vget_low_u8(a)),
                        vreinterpret_p8_u8(vget_low_u8(b)),
                    ))
                }
            }

            #[inline(always)]
            fn u8_clmul_hi(self, a: uint8x16_t, b: uint8x16_t) -> uint16x8_t {
                // SAFETY: NEON `vmull_high_p8` is part of baseline AArch64 NEON.
                unsafe {
                    vreinterpretq_u16_p16(vmull_high_p8(
                        vreinterpretq_p8_u8(a),
                        vreinterpretq_p8_u8(b),
                    ))
                }
            }

            #[inline(always)]
            fn u16_widen_madd_lo(
                self,
                acc: uint32x4_t,
                a: uint16x8_t,
                b: uint16x8_t,
            ) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vmlal_u16(acc, vget_low_u16(a), vget_low_u16(b)) }
            }

            #[inline(always)]
            fn u16_widen_madd_hi(
                self,
                acc: uint32x4_t,
                a: uint16x8_t,
                b: uint16x8_t,
            ) -> uint32x4_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vmlal_high_u16(acc, a, b) }
            }

            #[inline(always)]
            fn u32_widen_madd_lo(
                self,
                acc: uint64x2_t,
                a: uint32x4_t,
                b: uint32x4_t,
            ) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vmlal_u32(acc, vget_low_u32(a), vget_low_u32(b)) }
            }

            #[inline(always)]
            fn u32_widen_madd_hi(
                self,
                acc: uint64x2_t,
                a: uint32x4_t,
                b: uint32x4_t,
            ) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vmlal_high_u32(acc, a, b) }
            }

            #[inline(always)]
            fn u64_ext(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                // SAFETY: NEON is guaranteed on this backend.
                unsafe { vextq_u64::<1>(a, b) }
            }

            #[inline(always)]
            fn aes_enc(self, state: uint8x16_t, round_key: uint8x16_t) -> uint8x16_t {
                #[target_feature(enable = "aes")]
                #[inline]
                unsafe fn inner(state: uint8x16_t, round_key: uint8x16_t) -> uint8x16_t {
                    vaeseq_u8(state, round_key)
                }
                // SAFETY: Token proves `aes` is available.
                unsafe { inner(state, round_key) }
            }

            #[inline(always)]
            fn aes_mix_columns(self, state: uint8x16_t) -> uint8x16_t {
                #[target_feature(enable = "aes")]
                #[inline]
                unsafe fn inner(state: uint8x16_t) -> uint8x16_t {
                    vaesmcq_u8(state)
                }
                // SAFETY: Token proves `aes` is available.
                unsafe { inner(state) }
            }
        }
    };
}

impl_aarch64_simd_and_neon!(NativeNeon, execute_neon, no_sha3);
impl_aarch64_simd_and_neon!(NativeNeonSha3, execute_neon_sha3, with_sha3);
impl_aarch64_simd_and_neon!(NativeArmV9, execute_arm_v9, with_sha3);

impl ArmV9 for NativeArmV9 {
    #[inline(always)]
    fn sha512_h(self, v: uint64x2_t, fg: uint64x2_t, de: uint64x2_t) -> uint64x2_t {
        #[target_feature(enable = "sha3")]
        #[inline]
        unsafe fn inner(v: uint64x2_t, fg: uint64x2_t, de: uint64x2_t) -> uint64x2_t {
            vsha512hq_u64(v, fg, de)
        }
        // SAFETY: Token proves `sha3` (including SHA-512) is available.
        unsafe { inner(v, fg, de) }
    }

    #[inline(always)]
    fn sha512_h2(self, t: uint64x2_t, cd: uint64x2_t, ab: uint64x2_t) -> uint64x2_t {
        #[target_feature(enable = "sha3")]
        #[inline]
        unsafe fn inner(t: uint64x2_t, cd: uint64x2_t, ab: uint64x2_t) -> uint64x2_t {
            vsha512h2q_u64(t, cd, ab)
        }
        // SAFETY: Token proves `sha3` (including SHA-512) is available.
        unsafe { inner(t, cd, ab) }
    }

    #[inline(always)]
    fn sha512_su0(self, a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        #[target_feature(enable = "sha3")]
        #[inline]
        unsafe fn inner(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
            vsha512su0q_u64(a, b)
        }
        // SAFETY: Token proves `sha3` (including SHA-512) is available.
        unsafe { inner(a, b) }
    }

    #[inline(always)]
    fn sha512_su1(self, a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
        #[target_feature(enable = "sha3")]
        #[inline]
        unsafe fn inner(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
            vsha512su1q_u64(a, b, c)
        }
        // SAFETY: Token proves `sha3` (including SHA-512) is available.
        unsafe { inner(a, b, c) }
    }

    #[inline(always)]
    fn u32_xor_rotate_right<const N: u32>(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
        macro_rules! dispatch_xar32 {
            ($($r:literal),* $(,)?) => {
                match N & 31 {
                    0 => self.u32_xor(a, b),
                    $(
                        $r => {
                            #[target_feature(enable = "sve2")]
                            #[inline]
                            unsafe fn inner(mut a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
                                // `v0`/`v1` alias the low 128 bits of SVE `z0`/`z1`.
                                core::arch::asm!(
                                    concat!("xar z0.s, z0.s, z1.s, #", stringify!($r)),
                                    inout("v0") a,
                                    in("v1") b,
                                    options(pure, nomem, nostack),
                                );
                                a
                            }
                            // SAFETY: Token proves `sve2` is available.
                            unsafe { inner(a, b) }
                        }
                    )*
                    _ => unreachable!("N & 31 is always in 0..32"),
                }
            };
        }
        dispatch_xar32!(
            1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
            25, 26, 27, 28, 29, 30, 31
        )
    }

    #[inline(always)]
    fn u32x4_xor_rotate_right<const N: u32>(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
        self.u32_xor_rotate_right::<N>(a, b)
    }

    #[inline(always)]
    fn u64_bcax(self, a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
        #[target_feature(enable = "sha3")]
        #[inline]
        unsafe fn inner(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
            vbcaxq_u64(a, b, c)
        }
        // SAFETY: Token proves `sha3` is available.
        unsafe { inner(a, b, c) }
    }

    #[inline(always)]
    fn u64_leading_zeros(self, value: uint64x2_t) -> uint64x2_t {
        // Compute leading zeros on both 64-bit lanes cleanly without relying on
        // unstable SVE predicate register constraints in `asm!`.
        let mut lanes = [0u64; 2];
        self.u64_store(value, &mut lanes);
        self.u64_load(&[
            u64::from(lanes[0].leading_zeros()),
            u64::from(lanes[1].leading_zeros()),
        ])
    }
}

/// Output tuple for [`test_hw_sha3_sha512_ops`].
#[cfg(all(test, feature = "std"))]
pub(crate) type HwSha3Sha512Outputs = (
    [u64; 2],
    [u64; 2],
    [u64; 2],
    [u64; 2],
    [u64; 2],
    [u64; 2],
    [u64; 2],
);

/// Hardware SHA-3 / SHA-512 differential test helper for AArch64 hosts (such as
/// Apple Silicon) that support `FEAT_SHA3` + `FEAT_SHA512` without SVE2.
#[cfg(all(test, feature = "std"))]
pub(crate) fn test_hw_sha3_sha512_ops(
    a: [u64; 2],
    b: [u64; 2],
    c: [u64; 2],
) -> Option<HwSha3Sha512Outputs> {
    if !std::arch::is_aarch64_feature_detected!("sha3") {
        return None;
    }

    #[target_feature(enable = "neon,sha3")]
    unsafe fn inner(a: [u64; 2], b: [u64; 2], c: [u64; 2]) -> HwSha3Sha512Outputs {
        let va = vld1q_u64(a.as_ptr());
        let vb = vld1q_u64(b.as_ptr());
        let vc = vld1q_u64(c.as_ptr());

        let mut out = [[0u64; 2]; 7];
        vst1q_u64(out[0].as_mut_ptr(), vsha512hq_u64(va, vb, vc));
        vst1q_u64(out[1].as_mut_ptr(), vsha512h2q_u64(va, vb, vc));
        vst1q_u64(out[2].as_mut_ptr(), vsha512su0q_u64(va, vb));
        vst1q_u64(out[3].as_mut_ptr(), vsha512su1q_u64(va, vb, vc));
        vst1q_u64(out[4].as_mut_ptr(), vxarq_u64::<17>(va, vb));
        vst1q_u64(out[5].as_mut_ptr(), vbcaxq_u64(va, vb, vc));
        vst1q_u64(out[6].as_mut_ptr(), veor3q_u64(va, vb, vc));
        (out[0], out[1], out[2], out[3], out[4], out[5], out[6])
    }

    // SAFETY: Runtime check verified `sha3` (which enables SHA3 + SHA512 in LLVM/AArch64).
    Some(unsafe { inner(a, b, c) })
}
