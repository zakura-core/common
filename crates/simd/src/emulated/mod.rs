//! Pure-Rust emulated SIMD backends.
//!
//! Every emulated backend uses plain arrays and integer arithmetic, contains
//! zero `unsafe` code, and runs on any target architecture so tests can verify
//! every lane count and specialized [`Operation`] branch
//! anywhere.

pub(crate) mod shared;

use crate::{ArmV9, Neon, Operation, Simd, X86V3C, X86V4C};

/// 64-bit emulated scalar fallback backend (`8 x u8`, `4 x u16`, `2 x u32`, `1 x u64`, `1 x u128`).
#[derive(Clone, Copy, Debug, Default)]
pub struct EmulatedScalar;

/// 256-bit emulated x86-64-v3 (AVX2) backend (`32 x u8`, `16 x u16`, `8 x u32`, `4 x u64`, `2 x u128`).
#[derive(Clone, Copy, Debug, Default)]
pub struct EmulatedX86V3;

/// 256-bit emulated x86-64-v3 + crypto (AVX2 + VPCLMULQDQ + GFNI) backend
/// (`32 x u8`, `16 x u16`, `8 x u32`, `4 x u64`, `2 x u128`).
#[derive(Clone, Copy, Debug, Default)]
pub struct EmulatedX86V3C;

/// 512-bit emulated x86-64-v4 + crypto backend (`64 x u8`, `32 x u16`, `16 x u32`, `8 x u64`, `4 x u128`).
#[derive(Clone, Copy, Debug, Default)]
pub struct EmulatedX86V4C;

/// 128-bit emulated AArch64 NEON + SHA2 + AES + CRC backend (`16 x u8`, `8 x u16`, `4 x u32`, `2 x u64`, `1 x u128`).
#[derive(Clone, Copy, Debug, Default)]
pub struct EmulatedNeon;

/// 128-bit emulated Armv9 (NEON + SHA3/SHA512 + SVE2) backend (`16 x u8`, `8 x u16`, `4 x u32`, `2 x u64`, `1 x u128`).
#[derive(Clone, Copy, Debug, Default)]
pub struct EmulatedArmV9;

#[inline(always)]
fn u128_from_raw(value: u128) -> [u64; 2] {
    [value as u64, (value >> 64) as u64]
}

#[inline(always)]
fn u128_to_raw(lane: [u64; 2]) -> u128 {
    u128::from(lane[0]) | (u128::from(lane[1]) << 64)
}

macro_rules! impl_emulated_simd {
    ($token:ident, $exec_fn:ident, $n8:literal, $n16:literal, $n32:literal, $n64:literal, $n128:literal) => {
        impl Simd for $token {
            type U8 = [u8; $n8];
            const U8_LANES: usize = $n8;

            type U16 = [u16; $n16];
            const U16_LANES: usize = $n16;

            type U32 = [u32; $n32];
            const U32_LANES: usize = $n32;

            type U64 = [u64; $n64];
            const U64_LANES: usize = $n64;

            type U128 = [[u64; 2]; $n128];
            const U128_LANES: usize = $n128;

            type U32x4 = [u32; 4];
            type U8Table = [u8; 16];

            #[inline(always)]
            fn execute<O: Operation<Self>>(self, operation: O) -> O::Output {
                operation.$exec_fn(self)
            }

            #[inline(always)]
            fn clmul_u64(self, a: u64, b: u64) -> u128 {
                shared::clmul_u64(a, b)
            }

            #[inline(always)]
            fn crc32c_u8(self, crc: u32, byte: u8) -> u32 {
                shared::crc32c_u8(crc, byte)
            }

            #[inline(always)]
            fn crc32c_u16(self, crc: u32, word: u16) -> u32 {
                shared::crc32c_u16(crc, word)
            }

            #[inline(always)]
            fn crc32c_u32(self, crc: u32, word: u32) -> u32 {
                shared::crc32c_u32(crc, word)
            }

            #[inline(always)]
            fn crc32c_u64(self, crc: u32, word: u64) -> u32 {
                shared::crc32c_u64(crc, word)
            }

            // -- U32x4 --

            #[inline(always)]
            fn u32x4_load(self, input: &[u32]) -> [u32; 4] {
                [input[0], input[1], input[2], input[3]]
            }

            #[inline(always)]
            fn u32x4_store(self, value: [u32; 4], output: &mut [u32]) {
                output[..4].copy_from_slice(&value);
            }

            #[inline(always)]
            fn u32x4_load_le(self, input: &[u8]) -> [u32; 4] {
                let b = &input[..16];
                [
                    u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
                    u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
                    u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
                    u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
                ]
            }

            #[inline(always)]
            fn u32x4_store_le(self, value: [u32; 4], output: &mut [u8]) {
                for (i, w) in value.into_iter().enumerate() {
                    output[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
                }
            }

            #[inline(always)]
            fn u32x4_load_be(self, input: &[u8]) -> [u32; 4] {
                let b = &input[..16];
                [
                    u32::from_be_bytes([b[0], b[1], b[2], b[3]]),
                    u32::from_be_bytes([b[4], b[5], b[6], b[7]]),
                    u32::from_be_bytes([b[8], b[9], b[10], b[11]]),
                    u32::from_be_bytes([b[12], b[13], b[14], b[15]]),
                ]
            }

            #[inline(always)]
            fn u32x4_store_be(self, value: [u32; 4], output: &mut [u8]) {
                for (i, w) in value.into_iter().enumerate() {
                    output[i * 4..i * 4 + 4].copy_from_slice(&w.to_be_bytes());
                }
            }

            #[inline(always)]
            fn u32x4_splat(self, value: u32) -> [u32; 4] {
                [value; 4]
            }

            #[inline(always)]
            fn u32x4_add(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                core::array::from_fn(|i| a[i].wrapping_add(b[i]))
            }

            #[inline(always)]
            fn u32x4_sub(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                core::array::from_fn(|i| a[i].wrapping_sub(b[i]))
            }

            #[inline(always)]
            fn u32x4_xor(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                core::array::from_fn(|i| a[i] ^ b[i])
            }

            #[inline(always)]
            fn u32x4_and(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                core::array::from_fn(|i| a[i] & b[i])
            }

            #[inline(always)]
            fn u32x4_or(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                core::array::from_fn(|i| a[i] | b[i])
            }

            #[inline(always)]
            fn u32x4_rotate_right<const N: u32>(self, value: [u32; 4]) -> [u32; 4] {
                core::array::from_fn(|i| value[i].rotate_right(N & 31))
            }

            #[inline(always)]
            fn u32x4_shuffle<const MASK: i32>(self, value: [u32; 4]) -> [u32; 4] {
                [
                    value[(MASK & 3) as usize],        // Masked to 0..=3.
                    value[((MASK >> 2) & 3) as usize], // Masked to 0..=3.
                    value[((MASK >> 4) & 3) as usize], // Masked to 0..=3.
                    value[((MASK >> 6) & 3) as usize], // Masked to 0..=3.
                ]
            }

            #[inline(always)]
            fn u32x4_align<const N: i32>(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                let concat = [b[0], b[1], b[2], b[3], a[0], a[1], a[2], a[3]];
                // Masked to 0..=3 so `offset + i <= 6 < 8`.
                let offset = (N & 3) as usize;
                [
                    concat[offset],
                    concat[offset + 1],
                    concat[offset + 2],
                    concat[offset + 3],
                ]
            }

            #[inline(always)]
            fn u32x4_blend<const MASK: i32>(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                core::array::from_fn(|i| if (MASK >> i) & 1 != 0 { b[i] } else { a[i] })
            }

            #[inline(always)]
            fn u32x4_zip_lo(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                [a[0], b[0], a[1], b[1]]
            }

            #[inline(always)]
            fn u32x4_zip_hi(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                [a[2], b[2], a[3], b[3]]
            }

            #[inline(always)]
            fn u32x4_zip64_lo(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                [a[0], a[1], b[0], b[1]]
            }

            #[inline(always)]
            fn u32x4_zip64_hi(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                [a[2], a[3], b[2], b[3]]
            }

            #[inline(always)]
            fn u32x4_unzip_lo(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                [a[0], a[2], b[0], b[2]]
            }

            #[inline(always)]
            fn u32x4_unzip_hi(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                [a[1], a[3], b[1], b[3]]
            }

            // -- U8 --

            #[inline(always)]
            fn u8_load(self, input: &[u8]) -> [u8; $n8] {
                let mut out = [0u8; $n8];
                out.copy_from_slice(&input[..$n8]);
                out
            }

            #[inline(always)]
            fn u8_store(self, value: [u8; $n8], output: &mut [u8]) {
                output[..$n8].copy_from_slice(&value);
            }

            #[inline(always)]
            fn u8_load_partial(self, input: &[u8]) -> [u8; $n8] {
                let mut out = [0u8; $n8];
                let len = input.len().min($n8);
                out[..len].copy_from_slice(&input[..len]);
                out
            }

            #[inline(always)]
            fn u8_store_partial(self, value: [u8; $n8], output: &mut [u8]) {
                let len = output.len().min($n8);
                output[..len].copy_from_slice(&value[..len]);
            }

            #[inline(always)]
            fn u8_splat(self, value: u8) -> [u8; $n8] {
                [value; $n8]
            }

            #[inline(always)]
            fn u8_add(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| a[i].wrapping_add(b[i]))
            }

            #[inline(always)]
            fn u8_sub(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| a[i].wrapping_sub(b[i]))
            }

            #[inline(always)]
            fn u8_add_saturating(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| a[i].saturating_add(b[i]))
            }

            #[inline(always)]
            fn u8_sub_saturating(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| a[i].saturating_sub(b[i]))
            }

            #[inline(always)]
            fn u8_and(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| a[i] & b[i])
            }

            #[inline(always)]
            fn u8_or(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| a[i] | b[i])
            }

            #[inline(always)]
            fn u8_xor(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| a[i] ^ b[i])
            }

            #[inline(always)]
            fn u8_andnot(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| (!a[i]) & b[i])
            }

            #[inline(always)]
            fn u8_min(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| a[i].min(b[i]))
            }

            #[inline(always)]
            fn u8_max(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| a[i].max(b[i]))
            }

            #[inline(always)]
            fn u8_eq(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| if a[i] == b[i] { 0xFF } else { 0 })
            }

            #[inline(always)]
            fn u8_gt(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| if a[i] > b[i] { 0xFF } else { 0 })
            }

            #[inline(always)]
            fn u8_movemask(self, value: [u8; $n8]) -> u64 {
                let mut mask = 0u64;
                for (i, b) in value.into_iter().enumerate() {
                    if b & 0x80 != 0 {
                        mask |= 1u64 << i;
                    }
                }
                mask
            }

            #[inline(always)]
            fn u8_any(self, value: [u8; $n8]) -> bool {
                value.into_iter().any(|b| b != 0)
            }

            #[inline(always)]
            fn u8_all(self, value: [u8; $n8]) -> bool {
                value.into_iter().all(|b| b != 0)
            }

            #[inline(always)]
            fn u8_shl<const N: u32>(self, value: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| if N >= 8 { 0 } else { value[i] << N })
            }

            #[inline(always)]
            fn u8_shr<const N: u32>(self, value: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| if N >= 8 { 0 } else { value[i] >> N })
            }

            #[inline(always)]
            fn u8_table_load(self, table: &[u8; 16]) -> [u8; 16] {
                *table
            }

            #[inline(always)]
            fn u8_table_lookup(self, table: [u8; 16], indices: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| {
                    let idx = indices[i];
                    if idx & 0x80 != 0 {
                        0
                    } else {
                        table[usize::from(idx & 0x0F)]
                    }
                })
            }

            #[inline(always)]
            fn u8_zip_lo(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| if i % 2 == 0 { a[i / 2] } else { b[i / 2] })
            }

            #[inline(always)]
            fn u8_zip_hi(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                let half = $n8 / 2;
                core::array::from_fn(|i| {
                    if i % 2 == 0 {
                        a[half + i / 2]
                    } else {
                        b[half + i / 2]
                    }
                })
            }

            #[inline(always)]
            fn u8_unzip_even(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                let half = $n8 / 2;
                core::array::from_fn(|i| {
                    if i < half {
                        a[i * 2]
                    } else {
                        b[(i - half) * 2]
                    }
                })
            }

            #[inline(always)]
            fn u8_unzip_odd(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                let half = $n8 / 2;
                core::array::from_fn(|i| {
                    if i < half {
                        a[i * 2 + 1]
                    } else {
                        b[(i - half) * 2 + 1]
                    }
                })
            }

            #[inline(always)]
            fn u8_xor_fold(self, value: [u8; $n8]) -> u8 {
                value.into_iter().fold(0u8, |acc, x| acc ^ x)
            }

            // -- U16 --

            #[inline(always)]
            fn u16_load(self, input: &[u16]) -> [u16; $n16] {
                let mut out = [0u16; $n16];
                out.copy_from_slice(&input[..$n16]);
                out
            }

            #[inline(always)]
            fn u16_store(self, value: [u16; $n16], output: &mut [u16]) {
                output[..$n16].copy_from_slice(&value);
            }

            #[inline(always)]
            fn u16_splat(self, value: u16) -> [u16; $n16] {
                [value; $n16]
            }

            #[inline(always)]
            fn u16_add(self, a: [u16; $n16], b: [u16; $n16]) -> [u16; $n16] {
                core::array::from_fn(|i| a[i].wrapping_add(b[i]))
            }

            #[inline(always)]
            fn u16_sub(self, a: [u16; $n16], b: [u16; $n16]) -> [u16; $n16] {
                core::array::from_fn(|i| a[i].wrapping_sub(b[i]))
            }

            #[inline(always)]
            fn u16_mul(self, a: [u16; $n16], b: [u16; $n16]) -> [u16; $n16] {
                core::array::from_fn(|i| a[i].wrapping_mul(b[i]))
            }

            #[inline(always)]
            fn u16_mul_high(self, a: [u16; $n16], b: [u16; $n16]) -> [u16; $n16] {
                core::array::from_fn(|i| {
                    // Upper 16 bits of a 32-bit product always fit in `u16`.
                    ((u32::from(a[i]) * u32::from(b[i])) >> 16) as u16
                })
            }

            #[inline(always)]
            fn u16_min(self, a: [u16; $n16], b: [u16; $n16]) -> [u16; $n16] {
                core::array::from_fn(|i| a[i].min(b[i]))
            }

            #[inline(always)]
            fn u16_max(self, a: [u16; $n16], b: [u16; $n16]) -> [u16; $n16] {
                core::array::from_fn(|i| a[i].max(b[i]))
            }

            #[inline(always)]
            fn u16_and(self, a: [u16; $n16], b: [u16; $n16]) -> [u16; $n16] {
                core::array::from_fn(|i| a[i] & b[i])
            }

            #[inline(always)]
            fn u16_or(self, a: [u16; $n16], b: [u16; $n16]) -> [u16; $n16] {
                core::array::from_fn(|i| a[i] | b[i])
            }

            #[inline(always)]
            fn u16_xor(self, a: [u16; $n16], b: [u16; $n16]) -> [u16; $n16] {
                core::array::from_fn(|i| a[i] ^ b[i])
            }

            #[inline(always)]
            fn u16_shl<const N: u32>(self, value: [u16; $n16]) -> [u16; $n16] {
                core::array::from_fn(|i| if N >= 16 { 0 } else { value[i] << N })
            }

            #[inline(always)]
            fn u16_shr<const N: u32>(self, value: [u16; $n16]) -> [u16; $n16] {
                core::array::from_fn(|i| if N >= 16 { 0 } else { value[i] >> N })
            }

            // -- U32 --

            #[inline(always)]
            fn u32_load(self, input: &[u32]) -> [u32; $n32] {
                let mut out = [0u32; $n32];
                out.copy_from_slice(&input[..$n32]);
                out
            }

            #[inline(always)]
            fn u32_store(self, value: [u32; $n32], output: &mut [u32]) {
                output[..$n32].copy_from_slice(&value);
            }

            #[inline(always)]
            fn u32_load_le(self, input: &[u8]) -> [u32; $n32] {
                core::array::from_fn(|i| {
                    let o = i * 4;
                    u32::from_le_bytes([input[o], input[o + 1], input[o + 2], input[o + 3]])
                })
            }

            #[inline(always)]
            fn u32_store_le(self, value: [u32; $n32], output: &mut [u8]) {
                for (i, w) in value.into_iter().enumerate() {
                    output[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
                }
            }

            #[inline(always)]
            fn u32_load_be(self, input: &[u8]) -> [u32; $n32] {
                core::array::from_fn(|i| {
                    let o = i * 4;
                    u32::from_be_bytes([input[o], input[o + 1], input[o + 2], input[o + 3]])
                })
            }

            #[inline(always)]
            fn u32_store_be(self, value: [u32; $n32], output: &mut [u8]) {
                for (i, w) in value.into_iter().enumerate() {
                    output[i * 4..i * 4 + 4].copy_from_slice(&w.to_be_bytes());
                }
            }

            #[inline(always)]
            fn u32_splat(self, value: u32) -> [u32; $n32] {
                [value; $n32]
            }

            #[inline(always)]
            fn u32_add(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| a[i].wrapping_add(b[i]))
            }

            #[inline(always)]
            fn u32_sub(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| a[i].wrapping_sub(b[i]))
            }

            #[inline(always)]
            fn u32_mul(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| a[i].wrapping_mul(b[i]))
            }

            #[inline(always)]
            fn u32_mul_high(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| {
                    // Upper 32 bits of a 64-bit product always fit in `u32`.
                    ((u64::from(a[i]) * u64::from(b[i])) >> 32) as u32
                })
            }

            #[inline(always)]
            fn u32_and(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| a[i] & b[i])
            }

            #[inline(always)]
            fn u32_or(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| a[i] | b[i])
            }

            #[inline(always)]
            fn u32_xor(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| a[i] ^ b[i])
            }

            #[inline(always)]
            fn u32_andnot(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| (!a[i]) & b[i])
            }

            #[inline(always)]
            fn u32_shl<const N: u32>(self, value: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| if N >= 32 { 0 } else { value[i] << N })
            }

            #[inline(always)]
            fn u32_shr<const N: u32>(self, value: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| if N >= 32 { 0 } else { value[i] >> N })
            }

            #[inline(always)]
            fn u32_rotate_right<const N: u32>(self, value: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| value[i].rotate_right(N & 31))
            }

            #[inline(always)]
            fn u32_rotate_left<const N: u32>(self, value: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| value[i].rotate_left(N & 31))
            }

            #[inline(always)]
            fn u32_min(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| a[i].min(b[i]))
            }

            #[inline(always)]
            fn u32_max(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| a[i].max(b[i]))
            }

            #[inline(always)]
            fn u32_eq(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                core::array::from_fn(|i| if a[i] == b[i] { u32::MAX } else { 0 })
            }

            #[inline(always)]
            fn u32_select(
                self,
                mask: [u32; $n32],
                when_true: [u32; $n32],
                when_false: [u32; $n32],
            ) -> [u32; $n32] {
                core::array::from_fn(|i| (mask[i] & when_true[i]) | (!mask[i] & when_false[i]))
            }

            // -- U64 --

            #[inline(always)]
            fn u64_load(self, input: &[u64]) -> [u64; $n64] {
                let mut out = [0u64; $n64];
                out.copy_from_slice(&input[..$n64]);
                out
            }

            #[inline(always)]
            fn u64_store(self, value: [u64; $n64], output: &mut [u64]) {
                output[..$n64].copy_from_slice(&value);
            }

            #[inline(always)]
            fn u64_load_le(self, input: &[u8]) -> [u64; $n64] {
                core::array::from_fn(|i| {
                    let o = i * 8;
                    u64::from_le_bytes([
                        input[o],
                        input[o + 1],
                        input[o + 2],
                        input[o + 3],
                        input[o + 4],
                        input[o + 5],
                        input[o + 6],
                        input[o + 7],
                    ])
                })
            }

            #[inline(always)]
            fn u64_store_le(self, value: [u64; $n64], output: &mut [u8]) {
                for (i, w) in value.into_iter().enumerate() {
                    output[i * 8..i * 8 + 8].copy_from_slice(&w.to_le_bytes());
                }
            }

            #[inline(always)]
            fn u64_load_be(self, input: &[u8]) -> [u64; $n64] {
                core::array::from_fn(|i| {
                    let o = i * 8;
                    u64::from_be_bytes([
                        input[o],
                        input[o + 1],
                        input[o + 2],
                        input[o + 3],
                        input[o + 4],
                        input[o + 5],
                        input[o + 6],
                        input[o + 7],
                    ])
                })
            }

            #[inline(always)]
            fn u64_store_be(self, value: [u64; $n64], output: &mut [u8]) {
                for (i, w) in value.into_iter().enumerate() {
                    output[i * 8..i * 8 + 8].copy_from_slice(&w.to_be_bytes());
                }
            }

            #[inline(always)]
            fn u64_splat(self, value: u64) -> [u64; $n64] {
                [value; $n64]
            }

            #[inline(always)]
            fn u64_add(self, a: [u64; $n64], b: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| a[i].wrapping_add(b[i]))
            }

            #[inline(always)]
            fn u64_sub(self, a: [u64; $n64], b: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| a[i].wrapping_sub(b[i]))
            }

            #[inline(always)]
            fn u64_mul_lo32(self, a: [u64; $n64], b: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| (a[i] & 0xFFFF_FFFF) * (b[i] & 0xFFFF_FFFF))
            }

            #[inline(always)]
            fn u64_and(self, a: [u64; $n64], b: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| a[i] & b[i])
            }

            #[inline(always)]
            fn u64_or(self, a: [u64; $n64], b: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| a[i] | b[i])
            }

            #[inline(always)]
            fn u64_xor(self, a: [u64; $n64], b: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| a[i] ^ b[i])
            }

            #[inline(always)]
            fn u64_andnot(self, a: [u64; $n64], b: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| (!a[i]) & b[i])
            }

            #[inline(always)]
            fn u64_shl<const N: u32>(self, value: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| if N >= 64 { 0 } else { value[i] << N })
            }

            #[inline(always)]
            fn u64_shr<const N: u32>(self, value: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| if N >= 64 { 0 } else { value[i] >> N })
            }

            #[inline(always)]
            fn u64_rotate_right<const N: u32>(self, value: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| value[i].rotate_right(N & 63))
            }

            #[inline(always)]
            fn u64_rotate_left<const N: u32>(self, value: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| value[i].rotate_left(N & 63))
            }

            #[inline(always)]
            fn u64_eq(self, a: [u64; $n64], b: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| if a[i] == b[i] { u64::MAX } else { 0 })
            }

            #[inline(always)]
            fn u64_gt_signed(self, a: [u64; $n64], b: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| {
                    // Bit-preserving cast to compare lanes as two's-complement `i64`.
                    if (a[i] as i64) > (b[i] as i64) {
                        u64::MAX
                    } else {
                        0
                    }
                })
            }

            #[inline(always)]
            fn u64_lt(self, a: [u64; $n64], b: [u64; $n64]) -> [u64; $n64] {
                core::array::from_fn(|i| if a[i] < b[i] { u64::MAX } else { 0 })
            }

            #[inline(always)]
            fn u64_sum(self, value: [u64; $n64]) -> u64 {
                value.into_iter().fold(0u64, u64::wrapping_add)
            }

            #[inline(always)]
            fn u64_select(
                self,
                mask: [u64; $n64],
                when_true: [u64; $n64],
                when_false: [u64; $n64],
            ) -> [u64; $n64] {
                core::array::from_fn(|i| (mask[i] & when_true[i]) | (!mask[i] & when_false[i]))
            }

            // -- U128 --

            #[inline(always)]
            fn u128_load(self, input: &[u128]) -> [[u64; 2]; $n128] {
                assert!(
                    input.len() >= $n128,
                    "u128_load requires at least {} elements",
                    $n128
                );
                core::array::from_fn(|i| u128_from_raw(input[i]))
            }

            #[inline(always)]
            fn u128_store(self, value: [[u64; 2]; $n128], output: &mut [u128]) {
                assert!(
                    output.len() >= $n128,
                    "u128_store requires at least {} elements",
                    $n128
                );
                for (i, lane) in value.into_iter().enumerate() {
                    output[i] = u128_to_raw(lane);
                }
            }

            #[inline(always)]
            fn u128_load_le(self, input: &[u8]) -> [[u64; 2]; $n128] {
                assert!(
                    input.len() >= $n128 * 16,
                    "u128_load_le requires at least {} bytes",
                    $n128 * 16
                );
                core::array::from_fn(|i| {
                    let o = i * 16;
                    let lo = u64::from_le_bytes([
                        input[o],
                        input[o + 1],
                        input[o + 2],
                        input[o + 3],
                        input[o + 4],
                        input[o + 5],
                        input[o + 6],
                        input[o + 7],
                    ]);
                    let hi = u64::from_le_bytes([
                        input[o + 8],
                        input[o + 9],
                        input[o + 10],
                        input[o + 11],
                        input[o + 12],
                        input[o + 13],
                        input[o + 14],
                        input[o + 15],
                    ]);
                    [lo, hi]
                })
            }

            #[inline(always)]
            fn u128_store_le(self, value: [[u64; 2]; $n128], output: &mut [u8]) {
                assert!(
                    output.len() >= $n128 * 16,
                    "u128_store_le requires at least {} bytes",
                    $n128 * 16
                );
                for (i, lane) in value.into_iter().enumerate() {
                    let o = i * 16;
                    output[o..o + 8].copy_from_slice(&lane[0].to_le_bytes());
                    output[o + 8..o + 16].copy_from_slice(&lane[1].to_le_bytes());
                }
            }

            #[inline(always)]
            fn u128_splat(self, value: u128) -> [[u64; 2]; $n128] {
                [u128_from_raw(value); $n128]
            }

            #[inline(always)]
            fn u128_zero(self) -> [[u64; 2]; $n128] {
                [[0u64; 2]; $n128]
            }

            #[inline(always)]
            fn u128_xor(self, a: [[u64; 2]; $n128], b: [[u64; 2]; $n128]) -> [[u64; 2]; $n128] {
                core::array::from_fn(|i| [a[i][0] ^ b[i][0], a[i][1] ^ b[i][1]])
            }

            #[inline(always)]
            fn u128_clmul_lo_lo(
                self,
                a: [[u64; 2]; $n128],
                b: [[u64; 2]; $n128],
            ) -> [[u64; 2]; $n128] {
                core::array::from_fn(|i| u128_from_raw(shared::clmul_u64(a[i][0], b[i][0])))
            }

            #[inline(always)]
            fn u128_clmul_hi_hi(
                self,
                a: [[u64; 2]; $n128],
                b: [[u64; 2]; $n128],
            ) -> [[u64; 2]; $n128] {
                core::array::from_fn(|i| u128_from_raw(shared::clmul_u64(a[i][1], b[i][1])))
            }

            #[inline(always)]
            fn u128_clmul_lo_hi(
                self,
                a: [[u64; 2]; $n128],
                b: [[u64; 2]; $n128],
            ) -> [[u64; 2]; $n128] {
                core::array::from_fn(|i| u128_from_raw(shared::clmul_u64(a[i][0], b[i][1])))
            }

            #[inline(always)]
            fn u128_clmul_hi_lo(
                self,
                a: [[u64; 2]; $n128],
                b: [[u64; 2]; $n128],
            ) -> [[u64; 2]; $n128] {
                core::array::from_fn(|i| u128_from_raw(shared::clmul_u64(a[i][1], b[i][0])))
            }

            #[inline(always)]
            fn u128_swap64(self, value: [[u64; 2]; $n128]) -> [[u64; 2]; $n128] {
                core::array::from_fn(|i| [value[i][1], value[i][0]])
            }

            #[inline(always)]
            fn u128_shl64(self, value: [[u64; 2]; $n128]) -> [[u64; 2]; $n128] {
                core::array::from_fn(|i| [0, value[i][0]])
            }

            #[inline(always)]
            fn u128_shr64(self, value: [[u64; 2]; $n128]) -> [[u64; 2]; $n128] {
                core::array::from_fn(|i| [value[i][1], 0])
            }

            #[inline(always)]
            fn u128_unpack_lo64(
                self,
                a: [[u64; 2]; $n128],
                b: [[u64; 2]; $n128],
            ) -> [[u64; 2]; $n128] {
                core::array::from_fn(|i| [a[i][0], b[i][0]])
            }

            #[inline(always)]
            fn u128_unpack_hi64(
                self,
                a: [[u64; 2]; $n128],
                b: [[u64; 2]; $n128],
            ) -> [[u64; 2]; $n128] {
                core::array::from_fn(|i| [a[i][1], b[i][1]])
            }

            #[inline(always)]
            fn u128_unzip_even(
                self,
                a: [[u64; 2]; $n128],
                b: [[u64; 2]; $n128],
            ) -> [[u64; 2]; $n128] {
                core::array::from_fn(|i| {
                    let idx = i * 2;
                    if idx < $n128 { a[idx] } else { b[idx - $n128] }
                })
            }

            #[inline(always)]
            fn u128_unzip_odd(
                self,
                a: [[u64; 2]; $n128],
                b: [[u64; 2]; $n128],
            ) -> [[u64; 2]; $n128] {
                core::array::from_fn(|i| {
                    let idx = i * 2 + 1;
                    if idx < $n128 { a[idx] } else { b[idx - $n128] }
                })
            }

            #[inline(always)]
            fn u128_xor_fold(self, value: [[u64; 2]; $n128]) -> u128 {
                let mut acc = [0u64; 2];
                for lane in value {
                    acc[0] ^= lane[0];
                    acc[1] ^= lane[1];
                }
                u128_to_raw(acc)
            }

            // -- Bitcasts --

            #[inline(always)]
            fn u8_to_u16(self, value: [u8; $n8]) -> [u16; $n16] {
                core::array::from_fn(|i| u16::from_le_bytes([value[i * 2], value[i * 2 + 1]]))
            }

            #[inline(always)]
            fn u16_to_u8(self, value: [u16; $n16]) -> [u8; $n8] {
                let mut out = [0u8; $n8];
                for (i, w) in value.into_iter().enumerate() {
                    out[i * 2..i * 2 + 2].copy_from_slice(&w.to_le_bytes());
                }
                out
            }

            #[inline(always)]
            fn u8_to_u32(self, value: [u8; $n8]) -> [u32; $n32] {
                self.u32_load_le(&value)
            }

            #[inline(always)]
            fn u32_to_u8(self, value: [u32; $n32]) -> [u8; $n8] {
                let mut out = [0u8; $n8];
                self.u32_store_le(value, &mut out);
                out
            }

            #[inline(always)]
            fn u8_to_u64(self, value: [u8; $n8]) -> [u64; $n64] {
                self.u64_load_le(&value)
            }

            #[inline(always)]
            fn u64_to_u8(self, value: [u64; $n64]) -> [u8; $n8] {
                let mut out = [0u8; $n8];
                self.u64_store_le(value, &mut out);
                out
            }

            #[inline(always)]
            fn u32_to_u64(self, value: [u32; $n32]) -> [u64; $n64] {
                core::array::from_fn(|i| {
                    u64::from(value[i * 2]) | (u64::from(value[i * 2 + 1]) << 32)
                })
            }

            #[inline(always)]
            fn u64_to_u32(self, value: [u64; $n64]) -> [u32; $n32] {
                let mut out = [0u32; $n32];
                for (i, w) in value.into_iter().enumerate() {
                    // Truncation to low/high 32-bit halves is the intended bitcast.
                    out[i * 2] = w as u32;
                    out[i * 2 + 1] = (w >> 32) as u32;
                }
                out
            }
        }
    };
}

impl_emulated_simd!(EmulatedScalar, portable, 8, 4, 2, 1, 1);
impl_emulated_simd!(EmulatedX86V3, portable, 32, 16, 8, 4, 2);
impl_emulated_simd!(EmulatedX86V3C, x86_v3c, 32, 16, 8, 4, 2);
impl_emulated_simd!(EmulatedX86V4C, x86_v4c, 64, 32, 16, 8, 4);
impl_emulated_simd!(EmulatedNeon, neon, 16, 8, 4, 2, 1);
impl_emulated_simd!(EmulatedArmV9, arm_v9, 16, 8, 4, 2, 1);

macro_rules! impl_emulated_x86_v3c {
    ($token:ident, $n8:literal, $n16:literal, $n32:literal, $n64:literal, $n128:literal) => {
        impl X86V3C for $token {
            #[inline(always)]
            fn u8_gf_mul(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                core::array::from_fn(|i| shared::gf2p8_mul(a[i], b[i]))
            }

            #[inline(always)]
            fn u8_gf_affine<const IMM: i32>(self, x: [u8; $n8], matrix: [u8; $n8]) -> [u8; $n8] {
                shared::gf2p8_affine_bytes(x, matrix, IMM)
            }

            #[inline(always)]
            fn u8_shuffle128(self, value: [u8; $n8], indices: [u8; $n8]) -> [u8; $n8] {
                let mut out = [0u8; $n8];
                for lane in 0..$n128 {
                    let base = lane * 16;
                    for i in 0..16 {
                        let idx = indices[base + i];
                        out[base + i] = if idx & 0x80 != 0 {
                            0
                        } else {
                            value[base + usize::from(idx & 0x0F)]
                        };
                    }
                }
                out
            }

            #[inline(always)]
            fn u8_unpack_lo128(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                let mut out = [0u8; $n8];
                for lane in 0..$n128 {
                    let base = lane * 16;
                    for i in 0..8 {
                        out[base + 2 * i] = a[base + i];
                        out[base + 2 * i + 1] = b[base + i];
                    }
                }
                out
            }

            #[inline(always)]
            fn u8_unpack_hi128(self, a: [u8; $n8], b: [u8; $n8]) -> [u8; $n8] {
                let mut out = [0u8; $n8];
                for lane in 0..$n128 {
                    let base = lane * 16;
                    for i in 0..8 {
                        out[base + 2 * i] = a[base + 8 + i];
                        out[base + 2 * i + 1] = b[base + 8 + i];
                    }
                }
                out
            }

            #[inline(always)]
            fn u16_unpack_lo128(self, a: [u16; $n16], b: [u16; $n16]) -> [u16; $n16] {
                let mut out = [0u16; $n16];
                for lane in 0..$n128 {
                    let base = lane * 8;
                    for i in 0..4 {
                        out[base + 2 * i] = a[base + i];
                        out[base + 2 * i + 1] = b[base + i];
                    }
                }
                out
            }

            #[inline(always)]
            fn u16_unpack_hi128(self, a: [u16; $n16], b: [u16; $n16]) -> [u16; $n16] {
                let mut out = [0u16; $n16];
                for lane in 0..$n128 {
                    let base = lane * 8;
                    for i in 0..4 {
                        out[base + 2 * i] = a[base + 4 + i];
                        out[base + 2 * i + 1] = b[base + 4 + i];
                    }
                }
                out
            }

            #[inline(always)]
            fn u32_unpack_lo128(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                let mut out = [0u32; $n32];
                for lane in 0..$n128 {
                    let base = lane * 4;
                    for i in 0..2 {
                        out[base + 2 * i] = a[base + i];
                        out[base + 2 * i + 1] = b[base + i];
                    }
                }
                out
            }

            #[inline(always)]
            fn u32_unpack_hi128(self, a: [u32; $n32], b: [u32; $n32]) -> [u32; $n32] {
                let mut out = [0u32; $n32];
                for lane in 0..$n128 {
                    let base = lane * 4;
                    for i in 0..2 {
                        out[base + 2 * i] = a[base + 2 + i];
                        out[base + 2 * i + 1] = b[base + 2 + i];
                    }
                }
                out
            }

            #[inline(always)]
            fn u64_unpack_lo128(self, a: [u64; $n64], b: [u64; $n64]) -> [u64; $n64] {
                let mut out = [0u64; $n64];
                for lane in 0..$n128 {
                    let base = lane * 2;
                    out[base] = a[base];
                    out[base + 1] = b[base];
                }
                out
            }

            #[inline(always)]
            fn u64_unpack_hi128(self, a: [u64; $n64], b: [u64; $n64]) -> [u64; $n64] {
                let mut out = [0u64; $n64];
                for lane in 0..$n128 {
                    let base = lane * 2;
                    out[base] = a[base + 1];
                    out[base + 1] = b[base + 1];
                }
                out
            }

            #[inline(always)]
            fn u8_to_u128(self, value: [u8; $n8]) -> [[u64; 2]; $n128] {
                self.u128_load_le(&value)
            }

            #[inline(always)]
            fn u128_to_u8(self, value: [[u64; 2]; $n128]) -> [u8; $n8] {
                let mut out = [0u8; $n8];
                self.u128_store_le(value, &mut out);
                out
            }
        }
    };
}

impl_emulated_x86_v3c!(EmulatedX86V3C, 32, 16, 8, 4, 2);
impl_emulated_x86_v3c!(EmulatedX86V4C, 64, 32, 16, 8, 4);

impl X86V4C for EmulatedX86V4C {
    #[inline(always)]
    fn sha256_rounds2(self, a: [u32; 4], b: [u32; 4], k: [u32; 4]) -> [u32; 4] {
        shared::sha256_rounds2(a, b, k)
    }

    #[inline(always)]
    fn sha256_msg1(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
        shared::sha256_msg1(a, b)
    }

    #[inline(always)]
    fn sha256_msg2(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
        shared::sha256_msg2(a, b)
    }

    #[inline(always)]
    fn u32_ternary<const MASK: i32>(self, a: [u32; 16], b: [u32; 16], c: [u32; 16]) -> [u32; 16] {
        core::array::from_fn(|i| shared::ternary_u32(MASK, a[i], b[i], c[i]))
    }

    #[inline(always)]
    fn u64_ternary<const MASK: i32>(self, a: [u64; 8], b: [u64; 8], c: [u64; 8]) -> [u64; 8] {
        core::array::from_fn(|i| shared::ternary_u64(MASK, a[i], b[i], c[i]))
    }

    #[inline(always)]
    fn u64_madd52lo(self, acc: [u64; 8], a: [u64; 8], b: [u64; 8]) -> [u64; 8] {
        core::array::from_fn(|i| shared::madd52lo(acc[i], a[i], b[i]))
    }

    #[inline(always)]
    fn u64_madd52hi(self, acc: [u64; 8], a: [u64; 8], b: [u64; 8]) -> [u64; 8] {
        core::array::from_fn(|i| shared::madd52hi(acc[i], a[i], b[i]))
    }

    #[inline(always)]
    fn u32_eq_mask(self, a: [u32; 16], b: [u32; 16]) -> u16 {
        let mut mask = 0u16;
        for i in 0..16 {
            if a[i] == b[i] {
                mask |= 1u16 << i;
            }
        }
        mask
    }

    #[inline(always)]
    fn u64_eq_mask(self, a: [u64; 8], b: [u64; 8]) -> u8 {
        let mut mask = 0u8;
        for i in 0..8 {
            if a[i] == b[i] {
                mask |= 1u8 << i;
            }
        }
        mask
    }

    #[inline(always)]
    fn aes_enc_round(self, state: [u8; 64], round_key: [u8; 64]) -> [u8; 64] {
        let mut out = [0u8; 64];
        for lane in 0..4 {
            let base = lane * 16;
            let mut s = [0u8; 16];
            let mut rk = [0u8; 16];
            s.copy_from_slice(&state[base..base + 16]);
            rk.copy_from_slice(&round_key[base..base + 16]);
            out[base..base + 16].copy_from_slice(&shared::aes_enc_x86_block(s, rk));
        }
        out
    }

    #[inline(always)]
    fn aes_enc_last(self, state: [u8; 64], round_key: [u8; 64]) -> [u8; 64] {
        let mut out = [0u8; 64];
        for lane in 0..4 {
            let base = lane * 16;
            let mut s = [0u8; 16];
            let mut rk = [0u8; 16];
            s.copy_from_slice(&state[base..base + 16]);
            rk.copy_from_slice(&round_key[base..base + 16]);
            out[base..base + 16].copy_from_slice(&shared::aes_enc_last_x86_block(s, rk));
        }
        out
    }

    #[inline(always)]
    fn u64_leading_zeros(self, value: [u64; 8]) -> [u64; 8] {
        core::array::from_fn(|i| u64::from(value[i].leading_zeros()))
    }
}

macro_rules! impl_emulated_neon {
    ($token:ident) => {
        impl Neon for $token {
            #[inline(always)]
            fn sha256_h(self, abcd: [u32; 4], efgh: [u32; 4], wk: [u32; 4]) -> [u32; 4] {
                shared::sha256_h(abcd, efgh, wk)
            }

            #[inline(always)]
            fn sha256_h2(self, efgh: [u32; 4], abcd: [u32; 4], wk: [u32; 4]) -> [u32; 4] {
                shared::sha256_h2(efgh, abcd, wk)
            }

            #[inline(always)]
            fn sha256_su0(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
                shared::sha256_su0(a, b)
            }

            #[inline(always)]
            fn sha256_su1(self, a: [u32; 4], b: [u32; 4], c: [u32; 4]) -> [u32; 4] {
                shared::sha256_su1(a, b, c)
            }

            #[inline(always)]
            fn u8_table(self, table: [u8; 16]) -> [u8; 16] {
                table
            }

            #[inline(always)]
            fn u8_clmul_lo(self, a: [u8; 16], b: [u8; 16]) -> [u16; 8] {
                core::array::from_fn(|i| shared::clmul_u8(a[i], b[i]))
            }

            #[inline(always)]
            fn u8_clmul_hi(self, a: [u8; 16], b: [u8; 16]) -> [u16; 8] {
                core::array::from_fn(|i| shared::clmul_u8(a[i + 8], b[i + 8]))
            }

            #[inline(always)]
            fn u16_widen_madd_lo(self, acc: [u32; 4], a: [u16; 8], b: [u16; 8]) -> [u32; 4] {
                core::array::from_fn(|i| acc[i].wrapping_add(u32::from(a[i]) * u32::from(b[i])))
            }

            #[inline(always)]
            fn u16_widen_madd_hi(self, acc: [u32; 4], a: [u16; 8], b: [u16; 8]) -> [u32; 4] {
                core::array::from_fn(|i| {
                    acc[i].wrapping_add(u32::from(a[i + 4]) * u32::from(b[i + 4]))
                })
            }

            #[inline(always)]
            fn u32_widen_madd_lo(self, acc: [u64; 2], a: [u32; 4], b: [u32; 4]) -> [u64; 2] {
                core::array::from_fn(|i| acc[i].wrapping_add(u64::from(a[i]) * u64::from(b[i])))
            }

            #[inline(always)]
            fn u32_widen_madd_hi(self, acc: [u64; 2], a: [u32; 4], b: [u32; 4]) -> [u64; 2] {
                core::array::from_fn(|i| {
                    acc[i].wrapping_add(u64::from(a[i + 2]) * u64::from(b[i + 2]))
                })
            }

            #[inline(always)]
            fn u64_ext(self, a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
                [a[1], b[0]]
            }

            #[inline(always)]
            fn aes_enc(self, state: [u8; 16], round_key: [u8; 16]) -> [u8; 16] {
                shared::aes_enc_arm_block(state, round_key)
            }

            #[inline(always)]
            fn aes_mix_columns(self, state: [u8; 16]) -> [u8; 16] {
                shared::aes_mix_columns_block(state)
            }
        }
    };
}

impl_emulated_neon!(EmulatedNeon);
impl_emulated_neon!(EmulatedArmV9);

impl ArmV9 for EmulatedArmV9 {
    #[inline(always)]
    fn sha512_h(self, v: [u64; 2], fg: [u64; 2], de: [u64; 2]) -> [u64; 2] {
        shared::sha512_h(v, fg, de)
    }

    #[inline(always)]
    fn sha512_h2(self, t: [u64; 2], cd: [u64; 2], ab: [u64; 2]) -> [u64; 2] {
        shared::sha512_h2(t, cd, ab)
    }

    #[inline(always)]
    fn sha512_su0(self, a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
        shared::sha512_su0(a, b)
    }

    #[inline(always)]
    fn sha512_su1(self, a: [u64; 2], b: [u64; 2], c: [u64; 2]) -> [u64; 2] {
        shared::sha512_su1(a, b, c)
    }

    #[inline(always)]
    fn u32_xor_rotate_right<const N: u32>(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
        core::array::from_fn(|i| (a[i] ^ b[i]).rotate_right(N & 31))
    }

    #[inline(always)]
    fn u32x4_xor_rotate_right<const N: u32>(self, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
        core::array::from_fn(|i| (a[i] ^ b[i]).rotate_right(N & 31))
    }

    #[inline(always)]
    fn u64_bcax(self, a: [u64; 2], b: [u64; 2], c: [u64; 2]) -> [u64; 2] {
        core::array::from_fn(|i| a[i] ^ (b[i] & !c[i]))
    }

    #[inline(always)]
    fn u64_leading_zeros(self, value: [u64; 2]) -> [u64; 2] {
        core::array::from_fn(|i| u64::from(value[i].leading_zeros()))
    }
}
