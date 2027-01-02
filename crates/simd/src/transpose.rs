//! Portable SIMD transpose helpers built strictly on [`Simd`].

use crate::Simd;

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
