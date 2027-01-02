//! Portable and lane-local SIMD transpose helpers.

use crate::{Simd, X86V3C};

/// Transposes a 4x4 matrix of `u32` words held in four `S::U32x4` registers.
#[inline(always)]
pub fn transpose_4x4_u32<S: Simd>(
    simd: S,
    r0: S::U32x4,
    r1: S::U32x4,
    r2: S::U32x4,
    r3: S::U32x4,
) -> (S::U32x4, S::U32x4, S::U32x4, S::U32x4) {
    let t0 = simd.u32x4_zip_lo(r0, r1);
    let t1 = simd.u32x4_zip_hi(r0, r1);
    let t2 = simd.u32x4_zip_lo(r2, r3);
    let t3 = simd.u32x4_zip_hi(r2, r3);

    let c0 = simd.u32x4_zip64_lo(t0, t2);
    let c1 = simd.u32x4_zip64_hi(t0, t2);
    let c2 = simd.u32x4_zip64_lo(t1, t3);
    let c3 = simd.u32x4_zip64_hi(t1, t3);

    (c0, c1, c2, c3)
}

/// Independently transposes a 16x16 byte matrix inside every 128-bit lane of
/// sixteen `S::U8` registers (two parallel 16x16 transposes = 32x16 bytes on
/// `X86V3C`; four parallel 16x16 transposes = 64x16 bytes on `X86V4C`).
///
/// For each 128-bit lane `L` (`0..S::U128_LANES`) and coordinates `r, c in 0..16`,
/// `out[c][16*L + r] == rows[r][16*L + c]`.
#[inline(always)]
pub fn transpose_16x16_u8_in_lanes<S: X86V3C>(simd: S, rows: [S::U8; 16]) -> [S::U8; 16] {
    // Stage 1: 8-bit interleave across adjacent row pairs -> 2x1 byte pairs.
    let s1: [S::U16; 16] = [
        simd.u8_to_u16(simd.u8_unpack_lo128(rows[0], rows[1])),
        simd.u8_to_u16(simd.u8_unpack_hi128(rows[0], rows[1])),
        simd.u8_to_u16(simd.u8_unpack_lo128(rows[2], rows[3])),
        simd.u8_to_u16(simd.u8_unpack_hi128(rows[2], rows[3])),
        simd.u8_to_u16(simd.u8_unpack_lo128(rows[4], rows[5])),
        simd.u8_to_u16(simd.u8_unpack_hi128(rows[4], rows[5])),
        simd.u8_to_u16(simd.u8_unpack_lo128(rows[6], rows[7])),
        simd.u8_to_u16(simd.u8_unpack_hi128(rows[6], rows[7])),
        simd.u8_to_u16(simd.u8_unpack_lo128(rows[8], rows[9])),
        simd.u8_to_u16(simd.u8_unpack_hi128(rows[8], rows[9])),
        simd.u8_to_u16(simd.u8_unpack_lo128(rows[10], rows[11])),
        simd.u8_to_u16(simd.u8_unpack_hi128(rows[10], rows[11])),
        simd.u8_to_u16(simd.u8_unpack_lo128(rows[12], rows[13])),
        simd.u8_to_u16(simd.u8_unpack_hi128(rows[12], rows[13])),
        simd.u8_to_u16(simd.u8_unpack_lo128(rows[14], rows[15])),
        simd.u8_to_u16(simd.u8_unpack_hi128(rows[14], rows[15])),
    ];

    // Stage 2: 16-bit interleave -> 4x1 byte columns.
    let to_u32 = |v: S::U16| simd.u8_to_u32(simd.u16_to_u8(v));
    let s2: [S::U32; 16] = [
        to_u32(simd.u16_unpack_lo128(s1[0], s1[2])),
        to_u32(simd.u16_unpack_hi128(s1[0], s1[2])),
        to_u32(simd.u16_unpack_lo128(s1[1], s1[3])),
        to_u32(simd.u16_unpack_hi128(s1[1], s1[3])),
        to_u32(simd.u16_unpack_lo128(s1[4], s1[6])),
        to_u32(simd.u16_unpack_hi128(s1[4], s1[6])),
        to_u32(simd.u16_unpack_lo128(s1[5], s1[7])),
        to_u32(simd.u16_unpack_hi128(s1[5], s1[7])),
        to_u32(simd.u16_unpack_lo128(s1[8], s1[10])),
        to_u32(simd.u16_unpack_hi128(s1[8], s1[10])),
        to_u32(simd.u16_unpack_lo128(s1[9], s1[11])),
        to_u32(simd.u16_unpack_hi128(s1[9], s1[11])),
        to_u32(simd.u16_unpack_lo128(s1[12], s1[14])),
        to_u32(simd.u16_unpack_hi128(s1[12], s1[14])),
        to_u32(simd.u16_unpack_lo128(s1[13], s1[15])),
        to_u32(simd.u16_unpack_hi128(s1[13], s1[15])),
    ];

    // Stage 3: 32-bit interleave -> 8x1 byte columns.
    let s3: [S::U64; 16] = [
        simd.u32_to_u64(simd.u32_unpack_lo128(s2[0], s2[4])),
        simd.u32_to_u64(simd.u32_unpack_hi128(s2[0], s2[4])),
        simd.u32_to_u64(simd.u32_unpack_lo128(s2[1], s2[5])),
        simd.u32_to_u64(simd.u32_unpack_hi128(s2[1], s2[5])),
        simd.u32_to_u64(simd.u32_unpack_lo128(s2[2], s2[6])),
        simd.u32_to_u64(simd.u32_unpack_hi128(s2[2], s2[6])),
        simd.u32_to_u64(simd.u32_unpack_lo128(s2[3], s2[7])),
        simd.u32_to_u64(simd.u32_unpack_hi128(s2[3], s2[7])),
        simd.u32_to_u64(simd.u32_unpack_lo128(s2[8], s2[12])),
        simd.u32_to_u64(simd.u32_unpack_hi128(s2[8], s2[12])),
        simd.u32_to_u64(simd.u32_unpack_lo128(s2[9], s2[13])),
        simd.u32_to_u64(simd.u32_unpack_hi128(s2[9], s2[13])),
        simd.u32_to_u64(simd.u32_unpack_lo128(s2[10], s2[14])),
        simd.u32_to_u64(simd.u32_unpack_hi128(s2[10], s2[14])),
        simd.u32_to_u64(simd.u32_unpack_lo128(s2[11], s2[15])),
        simd.u32_to_u64(simd.u32_unpack_hi128(s2[11], s2[15])),
    ];

    // Stage 4: 64-bit interleave -> full 16x1 byte columns.
    [
        simd.u64_to_u8(simd.u64_unpack_lo128(s3[0], s3[8])),
        simd.u64_to_u8(simd.u64_unpack_hi128(s3[0], s3[8])),
        simd.u64_to_u8(simd.u64_unpack_lo128(s3[1], s3[9])),
        simd.u64_to_u8(simd.u64_unpack_hi128(s3[1], s3[9])),
        simd.u64_to_u8(simd.u64_unpack_lo128(s3[2], s3[10])),
        simd.u64_to_u8(simd.u64_unpack_hi128(s3[2], s3[10])),
        simd.u64_to_u8(simd.u64_unpack_lo128(s3[3], s3[11])),
        simd.u64_to_u8(simd.u64_unpack_hi128(s3[3], s3[11])),
        simd.u64_to_u8(simd.u64_unpack_lo128(s3[4], s3[12])),
        simd.u64_to_u8(simd.u64_unpack_hi128(s3[4], s3[12])),
        simd.u64_to_u8(simd.u64_unpack_lo128(s3[5], s3[13])),
        simd.u64_to_u8(simd.u64_unpack_hi128(s3[5], s3[13])),
        simd.u64_to_u8(simd.u64_unpack_lo128(s3[6], s3[14])),
        simd.u64_to_u8(simd.u64_unpack_hi128(s3[6], s3[14])),
        simd.u64_to_u8(simd.u64_unpack_lo128(s3[7], s3[15])),
        simd.u64_to_u8(simd.u64_unpack_hi128(s3[7], s3[15])),
    ]
}
