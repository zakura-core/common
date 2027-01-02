//! Portable multi-way BLAKE2s and BLAKE2Xs kernels built on [`zakura_simd`].
//!
//! Each backend hashes `S::U32_LANES` independent messages in parallel:
//! - `EmulatedScalar`: 2-way
//! - `Neon` / `ArmV9`: 4-way (with 2x4 = 8-way interleaved compression for wide pipelines,
//!   `TBL` byte shuffles for 16/8-bit rotations on NEON, and single-instruction SVE2 `XAR`
//!   on Armv9 / Graviton 4)
//! - `X86V3` (AVX2): 8-way
//! - `X86V4C` (AVX-512): 16-way (with single-instruction `VPRORD` rotations and
//!   `VPTERNLOGD` feed-forward)

use blake2s_simd::{BLOCKBYTES, OUTBYTES, PERSONALBYTES};
use zakura_simd::{ArmV9, Neon, Operation, Simd, X86V4C, transpose::transpose_4x4_u32};

use crate::binary_field::F128;
use crate::suite::UNKNOWN_XOF_LENGTH;

type Digest = [u8; OUTBYTES];

const MAX_LANES: usize = 16;

// BLAKE2s IV and message schedule (RFC 7693, sections 2.6 and 2.7).
const IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];

const SIGMA: [[usize; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];

// Byte-shuffle indices for rotating each little-endian u32 lane right by 8 bits.
const ROT8_IDX: [u8; 16] = [1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12];

/// Backend-specialized XOR+rotate and 3-way XOR primitives for BLAKE2s.
trait MixOps<S: Simd>: Copy {
    fn xor_rot16(self, simd: S, a: S::U32, b: S::U32) -> S::U32;
    fn xor_rot12(self, simd: S, a: S::U32, b: S::U32) -> S::U32;
    fn xor_rot8(self, simd: S, a: S::U32, b: S::U32) -> S::U32;
    fn xor_rot7(self, simd: S, a: S::U32, b: S::U32) -> S::U32;
    fn xor3(self, simd: S, a: S::U32, b: S::U32, c: S::U32) -> S::U32;
}

#[derive(Clone, Copy)]
struct PortableMix;

impl<S: Simd> MixOps<S> for PortableMix {
    #[inline(always)]
    fn xor_rot16(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_rotate_right::<16>(simd.u32_xor(a, b))
    }

    #[inline(always)]
    fn xor_rot12(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_rotate_right::<12>(simd.u32_xor(a, b))
    }

    #[inline(always)]
    fn xor_rot8(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_rotate_right::<8>(simd.u32_xor(a, b))
    }

    #[inline(always)]
    fn xor_rot7(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_rotate_right::<7>(simd.u32_xor(a, b))
    }

    #[inline(always)]
    fn xor3(self, simd: S, a: S::U32, b: S::U32, c: S::U32) -> S::U32 {
        simd.u64_to_u32(simd.u64_eor3(simd.u32_to_u64(a), simd.u32_to_u64(b), simd.u32_to_u64(c)))
    }
}

#[derive(Clone, Copy)]
struct X86V4CMix;

impl<S: X86V4C> MixOps<S> for X86V4CMix {
    #[inline(always)]
    fn xor_rot16(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_rotate_right::<16>(simd.u32_xor(a, b))
    }

    #[inline(always)]
    fn xor_rot12(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_rotate_right::<12>(simd.u32_xor(a, b))
    }

    #[inline(always)]
    fn xor_rot8(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_rotate_right::<8>(simd.u32_xor(a, b))
    }

    #[inline(always)]
    fn xor_rot7(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_rotate_right::<7>(simd.u32_xor(a, b))
    }

    #[inline(always)]
    fn xor3(self, simd: S, a: S::U32, b: S::U32, c: S::U32) -> S::U32 {
        simd.u32_ternary::<0x96>(a, b, c)
    }
}

#[derive(Clone, Copy)]
struct NeonMix<S: Neon> {
    r8_idx: S::U8,
}

impl<S: Neon> NeonMix<S> {
    #[inline(always)]
    fn new(simd: S) -> Self {
        Self {
            r8_idx: simd.u8_load(&ROT8_IDX),
        }
    }
}

impl<S: Neon> MixOps<S> for NeonMix<S> {
    #[inline(always)]
    fn xor_rot16(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_rotate_right::<16>(simd.u32_xor(a, b))
    }

    #[inline(always)]
    fn xor_rot12(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_rotate_right::<12>(simd.u32_xor(a, b))
    }

    #[inline(always)]
    fn xor_rot8(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        let t = simd.u32_to_u8(simd.u32_xor(a, b));
        simd.u8_to_u32(simd.u8_table_lookup(simd.u8_table(t), self.r8_idx))
    }

    #[inline(always)]
    fn xor_rot7(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_rotate_right::<7>(simd.u32_xor(a, b))
    }

    #[inline(always)]
    fn xor3(self, simd: S, a: S::U32, b: S::U32, c: S::U32) -> S::U32 {
        simd.u64_to_u32(simd.u64_eor3(simd.u32_to_u64(a), simd.u32_to_u64(b), simd.u32_to_u64(c)))
    }
}

#[derive(Clone, Copy)]
struct ArmV9Mix;

impl<S: ArmV9> MixOps<S> for ArmV9Mix {
    #[inline(always)]
    fn xor_rot16(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_xor_rotate_right::<16>(a, b)
    }

    #[inline(always)]
    fn xor_rot12(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_xor_rotate_right::<12>(a, b)
    }

    #[inline(always)]
    fn xor_rot8(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_xor_rotate_right::<8>(a, b)
    }

    #[inline(always)]
    fn xor_rot7(self, simd: S, a: S::U32, b: S::U32) -> S::U32 {
        simd.u32_xor_rotate_right::<7>(a, b)
    }

    #[inline(always)]
    fn xor3(self, simd: S, a: S::U32, b: S::U32, c: S::U32) -> S::U32 {
        simd.u64_to_u32(simd.u64_eor3(simd.u32_to_u64(a), simd.u32_to_u64(b), simd.u32_to_u64(c)))
    }
}

#[inline(always)]
fn mix<S: Simd, M: MixOps<S>>(
    simd: S,
    ops: M,
    v: &mut [S::U32; 16],
    [a, b, c, d]: [usize; 4],
    x: S::U32,
    y: S::U32,
) {
    v[a] = simd.u32_add(simd.u32_add(v[a], x), v[b]);
    v[d] = ops.xor_rot16(simd, v[d], v[a]);
    v[c] = simd.u32_add(v[c], v[d]);
    v[b] = ops.xor_rot12(simd, v[b], v[c]);
    v[a] = simd.u32_add(simd.u32_add(v[a], y), v[b]);
    v[d] = ops.xor_rot8(simd, v[d], v[a]);
    v[c] = simd.u32_add(v[c], v[d]);
    v[b] = ops.xor_rot7(simd, v[b], v[c]);
}

#[inline(always)]
fn round<S: Simd, M: MixOps<S>>(
    simd: S,
    ops: M,
    v: &mut [S::U32; 16],
    m: &[S::U32; 16],
    s: [usize; 16],
) {
    mix(simd, ops, v, [0, 4, 8, 12], m[s[0]], m[s[1]]);
    mix(simd, ops, v, [1, 5, 9, 13], m[s[2]], m[s[3]]);
    mix(simd, ops, v, [2, 6, 10, 14], m[s[4]], m[s[5]]);
    mix(simd, ops, v, [3, 7, 11, 15], m[s[6]], m[s[7]]);
    mix(simd, ops, v, [0, 5, 10, 15], m[s[8]], m[s[9]]);
    mix(simd, ops, v, [1, 6, 11, 12], m[s[10]], m[s[11]]);
    mix(simd, ops, v, [2, 7, 8, 13], m[s[12]], m[s[13]]);
    mix(simd, ops, v, [3, 4, 9, 14], m[s[14]], m[s[15]]);
}

#[inline(always)]
fn compress<S: Simd, M: MixOps<S>>(
    simd: S,
    ops: M,
    h: &[S::U32; 8],
    m: &[S::U32; 16],
    bytes: u32,
    last: bool,
) -> [S::U32; 8] {
    let mut v = [
        h[0],
        h[1],
        h[2],
        h[3],
        h[4],
        h[5],
        h[6],
        h[7],
        simd.u32_splat(IV[0]),
        simd.u32_splat(IV[1]),
        simd.u32_splat(IV[2]),
        simd.u32_splat(IV[3]),
        simd.u32_splat(IV[4] ^ bytes),
        simd.u32_splat(IV[5]),
        simd.u32_splat(if last { !IV[6] } else { IV[6] }),
        simd.u32_splat(IV[7]),
    ];
    for sigma in SIGMA {
        round(simd, ops, &mut v, m, sigma);
    }
    core::array::from_fn(|i| ops.xor3(simd, h[i], v[i], v[i + 8]))
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn mix2<S: Simd, M: MixOps<S>>(
    simd: S,
    ops: M,
    v0: &mut [S::U32; 16],
    v1: &mut [S::U32; 16],
    [a, b, c, d]: [usize; 4],
    x0: S::U32,
    y0: S::U32,
    x1: S::U32,
    y1: S::U32,
) {
    v0[a] = simd.u32_add(simd.u32_add(v0[a], x0), v0[b]);
    v1[a] = simd.u32_add(simd.u32_add(v1[a], x1), v1[b]);
    v0[d] = ops.xor_rot16(simd, v0[d], v0[a]);
    v1[d] = ops.xor_rot16(simd, v1[d], v1[a]);
    v0[c] = simd.u32_add(v0[c], v0[d]);
    v1[c] = simd.u32_add(v1[c], v1[d]);
    v0[b] = ops.xor_rot12(simd, v0[b], v0[c]);
    v1[b] = ops.xor_rot12(simd, v1[b], v1[c]);
    v0[a] = simd.u32_add(simd.u32_add(v0[a], y0), v0[b]);
    v1[a] = simd.u32_add(simd.u32_add(v1[a], y1), v1[b]);
    v0[d] = ops.xor_rot8(simd, v0[d], v0[a]);
    v1[d] = ops.xor_rot8(simd, v1[d], v1[a]);
    v0[c] = simd.u32_add(v0[c], v0[d]);
    v1[c] = simd.u32_add(v1[c], v1[d]);
    v0[b] = ops.xor_rot7(simd, v0[b], v0[c]);
    v1[b] = ops.xor_rot7(simd, v1[b], v1[c]);
}

#[inline(always)]
fn round2<S: Simd, M: MixOps<S>>(
    simd: S,
    ops: M,
    v0: &mut [S::U32; 16],
    v1: &mut [S::U32; 16],
    m0: &[S::U32; 16],
    m1: &[S::U32; 16],
    s: [usize; 16],
) {
    mix2(
        simd,
        ops,
        v0,
        v1,
        [0, 4, 8, 12],
        m0[s[0]],
        m0[s[1]],
        m1[s[0]],
        m1[s[1]],
    );
    mix2(
        simd,
        ops,
        v0,
        v1,
        [1, 5, 9, 13],
        m0[s[2]],
        m0[s[3]],
        m1[s[2]],
        m1[s[3]],
    );
    mix2(
        simd,
        ops,
        v0,
        v1,
        [2, 6, 10, 14],
        m0[s[4]],
        m0[s[5]],
        m1[s[4]],
        m1[s[5]],
    );
    mix2(
        simd,
        ops,
        v0,
        v1,
        [3, 7, 11, 15],
        m0[s[6]],
        m0[s[7]],
        m1[s[6]],
        m1[s[7]],
    );
    mix2(
        simd,
        ops,
        v0,
        v1,
        [0, 5, 10, 15],
        m0[s[8]],
        m0[s[9]],
        m1[s[8]],
        m1[s[9]],
    );
    mix2(
        simd,
        ops,
        v0,
        v1,
        [1, 6, 11, 12],
        m0[s[10]],
        m0[s[11]],
        m1[s[10]],
        m1[s[11]],
    );
    mix2(
        simd,
        ops,
        v0,
        v1,
        [2, 7, 8, 13],
        m0[s[12]],
        m0[s[13]],
        m1[s[12]],
        m1[s[13]],
    );
    mix2(
        simd,
        ops,
        v0,
        v1,
        [3, 4, 9, 14],
        m0[s[14]],
        m0[s[15]],
        m1[s[14]],
        m1[s[15]],
    );
}

/// Compress two independent `S::U32_LANES`-way BLAKE2s states side by side.
/// Used on 4-lane NEON/ArmV9 targets to fill 32 vector registers and hide
/// instruction latency.
#[inline(always)]
fn compress2<S: Simd, M: MixOps<S>>(
    simd: S,
    ops: M,
    [h0, h1]: [&[S::U32; 8]; 2],
    [m0, m1]: [&[S::U32; 16]; 2],
    bytes: u32,
    last: bool,
) -> ([S::U32; 8], [S::U32; 8]) {
    let iv = IV.map(|w| simd.u32_splat(w));
    let c12 = simd.u32_splat(IV[4] ^ bytes);
    let c14 = simd.u32_splat(if last { !IV[6] } else { IV[6] });
    let mut v0 = [
        h0[0], h0[1], h0[2], h0[3], h0[4], h0[5], h0[6], h0[7], iv[0], iv[1], iv[2], iv[3], c12,
        iv[5], c14, iv[7],
    ];
    let mut v1 = [
        h1[0], h1[1], h1[2], h1[3], h1[4], h1[5], h1[6], h1[7], iv[0], iv[1], iv[2], iv[3], c12,
        iv[5], c14, iv[7],
    ];
    for sigma in SIGMA {
        round2(simd, ops, &mut v0, &mut v1, m0, m1, sigma);
    }
    let o0 = core::array::from_fn(|i| ops.xor3(simd, h0[i], v0[i], v0[i + 8]));
    let o1 = core::array::from_fn(|i| ops.xor3(simd, h1[i], v1[i], v1[i + 8]));
    (o0, o1)
}

/// Unrolled variant of [`compress2`] for single-block callers (`blake2xs` and
/// Merkle parents) so the `SIGMA` message indices are compile-time constants.
#[inline(always)]
fn compress2_unrolled<S: Simd, M: MixOps<S>>(
    simd: S,
    ops: M,
    [h0, h1]: [&[S::U32; 8]; 2],
    [m0, m1]: [&[S::U32; 16]; 2],
    bytes: u32,
    last: bool,
) -> ([S::U32; 8], [S::U32; 8]) {
    let iv = IV.map(|w| simd.u32_splat(w));
    let c12 = simd.u32_splat(IV[4] ^ bytes);
    let c14 = simd.u32_splat(if last { !IV[6] } else { IV[6] });
    let mut v0 = [
        h0[0], h0[1], h0[2], h0[3], h0[4], h0[5], h0[6], h0[7], iv[0], iv[1], iv[2], iv[3], c12,
        iv[5], c14, iv[7],
    ];
    let mut v1 = [
        h1[0], h1[1], h1[2], h1[3], h1[4], h1[5], h1[6], h1[7], iv[0], iv[1], iv[2], iv[3], c12,
        iv[5], c14, iv[7],
    ];
    round2(simd, ops, &mut v0, &mut v1, m0, m1, SIGMA[0]);
    round2(simd, ops, &mut v0, &mut v1, m0, m1, SIGMA[1]);
    round2(simd, ops, &mut v0, &mut v1, m0, m1, SIGMA[2]);
    round2(simd, ops, &mut v0, &mut v1, m0, m1, SIGMA[3]);
    round2(simd, ops, &mut v0, &mut v1, m0, m1, SIGMA[4]);
    round2(simd, ops, &mut v0, &mut v1, m0, m1, SIGMA[5]);
    round2(simd, ops, &mut v0, &mut v1, m0, m1, SIGMA[6]);
    round2(simd, ops, &mut v0, &mut v1, m0, m1, SIGMA[7]);
    round2(simd, ops, &mut v0, &mut v1, m0, m1, SIGMA[8]);
    round2(simd, ops, &mut v0, &mut v1, m0, m1, SIGMA[9]);
    let o0 = core::array::from_fn(|i| ops.xor3(simd, h0[i], v0[i], v0[i + 8]));
    let o1 = core::array::from_fn(|i| ops.xor3(simd, h1[i], v1[i], v1[i + 8]));
    (o0, o1)
}

#[inline(always)]
fn personalized_state<S: Simd>(simd: S, personal: &[u8; PERSONALBYTES]) -> [S::U32; 8] {
    let mut h = IV;
    h[0] ^= 0x0101_0020; // Unkeyed, sequential BLAKE2s-256.
    h[6] ^= u32::from_le_bytes(personal[..4].try_into().unwrap());
    h[7] ^= u32::from_le_bytes(personal[4..].try_into().unwrap());
    h.map(|w| simd.u32_splat(w))
}

/// Loads `4` message words (16 bytes) for each of `S::U32_LANES` messages and
/// transposes them into four `S::U32` word-major vectors.
#[inline(always)]
fn load_quad_transposed<S: Simd>(
    simd: S,
    mut load_lane: impl FnMut(usize) -> S::U32x4,
) -> [S::U32; 4] {
    let lanes = S::U32_LANES;
    debug_assert!(lanes <= MAX_LANES && lanes.is_power_of_two());
    if lanes >= 4 {
        let mut cols = [[0u32; MAX_LANES]; 4];
        let quads = lanes / 4;
        for q in 0..quads {
            let base = q * 4;
            let (c0, c1, c2, c3) = transpose_4x4_u32(
                simd,
                load_lane(base),
                load_lane(base + 1),
                load_lane(base + 2),
                load_lane(base + 3),
            );
            simd.u32x4_store(c0, &mut cols[0][base..base + 4]);
            simd.u32x4_store(c1, &mut cols[1][base..base + 4]);
            simd.u32x4_store(c2, &mut cols[2][base..base + 4]);
            simd.u32x4_store(c3, &mut cols[3][base..base + 4]);
        }
        [
            simd.u32_load(&cols[0][..lanes]),
            simd.u32_load(&cols[1][..lanes]),
            simd.u32_load(&cols[2][..lanes]),
            simd.u32_load(&cols[3][..lanes]),
        ]
    } else {
        let mut cols = [[0u32; 4]; 4];
        for lane in 0..lanes {
            let mut w = [0u32; 4];
            simd.u32x4_store(load_lane(lane), &mut w);
            for (col, &word) in cols.iter_mut().zip(&w) {
                col[lane] = word;
            }
        }
        [
            simd.u32_load(&cols[0][..lanes]),
            simd.u32_load(&cols[1][..lanes]),
            simd.u32_load(&cols[2][..lanes]),
            simd.u32_load(&cols[3][..lanes]),
        ]
    }
}

/// Loads a full 64-byte block (16 `u32` words) across `S::U32_LANES` messages.
#[inline(always)]
fn load_block_transposed<S: Simd>(
    simd: S,
    mut load_u32x4: impl FnMut(usize, usize) -> S::U32x4,
) -> [S::U32; 16] {
    let q0 = load_quad_transposed(simd, |lane| load_u32x4(lane, 0));
    let q1 = load_quad_transposed(simd, |lane| load_u32x4(lane, 1));
    let q2 = load_quad_transposed(simd, |lane| load_u32x4(lane, 2));
    let q3 = load_quad_transposed(simd, |lane| load_u32x4(lane, 3));
    [
        q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], q3[0],
        q3[1], q3[2], q3[3],
    ]
}

/// Transposes `[S::U32; 8]` word-major digest states and writes the first
/// `out.len()` (`<= S::U32_LANES`) 32-byte little-endian digests.
#[inline(always)]
fn store_digests_transposed<S: Simd>(simd: S, state: [S::U32; 8], out: &mut [Digest]) {
    let lanes = S::U32_LANES;
    let count = out.len();
    debug_assert!(count <= lanes && lanes <= MAX_LANES);
    let mut words = [[0u32; MAX_LANES]; 8];
    for w in 0..8 {
        simd.u32_store(state[w], &mut words[w][..lanes]);
    }
    let full_quads = count / 4;
    for q in 0..full_quads {
        let base = q * 4;
        let (d0, d1, d2, d3) = transpose_4x4_u32(
            simd,
            simd.u32x4_load(&words[0][base..base + 4]),
            simd.u32x4_load(&words[1][base..base + 4]),
            simd.u32x4_load(&words[2][base..base + 4]),
            simd.u32x4_load(&words[3][base..base + 4]),
        );
        simd.u32x4_store_le(d0, &mut out[base][0..16]);
        simd.u32x4_store_le(d1, &mut out[base + 1][0..16]);
        simd.u32x4_store_le(d2, &mut out[base + 2][0..16]);
        simd.u32x4_store_le(d3, &mut out[base + 3][0..16]);

        let (d4, d5, d6, d7) = transpose_4x4_u32(
            simd,
            simd.u32x4_load(&words[4][base..base + 4]),
            simd.u32x4_load(&words[5][base..base + 4]),
            simd.u32x4_load(&words[6][base..base + 4]),
            simd.u32x4_load(&words[7][base..base + 4]),
        );
        simd.u32x4_store_le(d4, &mut out[base][16..32]);
        simd.u32x4_store_le(d5, &mut out[base + 1][16..32]);
        simd.u32x4_store_le(d6, &mut out[base + 2][16..32]);
        simd.u32x4_store_le(d7, &mut out[base + 3][16..32]);
    }
    for (lane, digest) in out.iter_mut().enumerate().skip(full_quads * 4) {
        for (w, word_lanes) in words.iter().enumerate() {
            digest[4 * w..4 * w + 4].copy_from_slice(&word_lanes[lane].to_le_bytes());
        }
    }
}

// -----------------------------------------------------------------------------
// BLAKE2Xs XOF output blocks
// -----------------------------------------------------------------------------

#[inline(always)]
fn run_blake2xs_blocks<S: Simd, M: MixOps<S>>(
    simd: S,
    ops: M,
    root: &Digest,
    start_index: u32,
    out: &mut [Digest],
    interleave_pair: bool,
) {
    if out.is_empty() {
        return;
    }
    assert!(u64::from(start_index) + out.len() as u64 <= (1u64 << 32));
    let lanes = S::U32_LANES;
    debug_assert!(lanes <= MAX_LANES);

    let mut base_h = IV.map(|w| simd.u32_splat(w));
    base_h[0] = simd.u32_splat(IV[0] ^ OUTBYTES as u32);
    base_h[1] = simd.u32_splat(IV[1] ^ OUTBYTES as u32);
    base_h[3] = simd.u32_splat(IV[3] ^ u32::from(UNKNOWN_XOF_LENGTH) ^ ((OUTBYTES as u32) << 24));

    let mut message = [simd.u32_splat(0); 16];
    for (dst, src) in message.iter_mut().zip(root.as_chunks::<4>().0) {
        *dst = simd.u32_splat(u32::from_le_bytes(*src));
    }

    let mut done = 0usize;
    let total = out.len();

    if interleave_pair {
        let pair = 2 * lanes;
        while done + pair <= total {
            let idx = start_index.wrapping_add(done as u32);
            let mut idx0 = [0u32; MAX_LANES];
            let mut idx1 = [0u32; MAX_LANES];
            for lane in 0..lanes {
                idx0[lane] = IV[2] ^ idx.wrapping_add(lane as u32);
                idx1[lane] = IV[2] ^ idx.wrapping_add((lanes + lane) as u32);
            }
            let mut h0 = base_h;
            let mut h1 = base_h;
            h0[2] = simd.u32_load(&idx0[..lanes]);
            h1[2] = simd.u32_load(&idx1[..lanes]);
            let (o0, o1) = compress2(
                simd,
                ops,
                [&h0, &h1],
                [&message, &message],
                OUTBYTES as u32,
                true,
            );
            store_digests_transposed(simd, o0, &mut out[done..done + lanes]);
            store_digests_transposed(simd, o1, &mut out[done + lanes..done + pair]);
            done += pair;
        }
    }

    while done + lanes <= total {
        let idx = start_index.wrapping_add(done as u32);
        let mut idx_arr = [0u32; MAX_LANES];
        for (lane, slot) in idx_arr[..lanes].iter_mut().enumerate() {
            *slot = IV[2] ^ idx.wrapping_add(lane as u32);
        }
        let mut h = base_h;
        h[2] = simd.u32_load(&idx_arr[..lanes]);
        let o = compress(simd, ops, &h, &message, OUTBYTES as u32, true);
        store_digests_transposed(simd, o, &mut out[done..done + lanes]);
        done += lanes;
    }

    let rem = total - done;
    if rem > 0 {
        let idx = start_index.wrapping_add(done as u32);
        let mut idx_arr = [0u32; MAX_LANES];
        for (lane, slot) in idx_arr[..lanes].iter_mut().enumerate() {
            *slot = IV[2] ^ idx.wrapping_add(lane.min(rem - 1) as u32);
        }
        let mut h = base_h;
        h[2] = simd.u32_load(&idx_arr[..lanes]);
        let o = compress(simd, ops, &h, &message, OUTBYTES as u32, true);
        store_digests_transposed(simd, o, &mut out[done..total]);
    }
}

struct Blake2xsBlocksOp<'a> {
    root: &'a Digest,
    start_index: u32,
    out: &'a mut [Digest],
}

impl<S: Simd> Operation<S> for Blake2xsBlocksOp<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, simd: S) {
        run_blake2xs_blocks(
            simd,
            PortableMix,
            self.root,
            self.start_index,
            self.out,
            false,
        );
    }

    #[inline(always)]
    fn x86_v4c(self, simd: S)
    where
        S: X86V4C,
    {
        run_blake2xs_blocks(
            simd,
            X86V4CMix,
            self.root,
            self.start_index,
            self.out,
            false,
        );
    }

    #[inline(always)]
    fn neon(self, simd: S)
    where
        S: Neon,
    {
        let ops = NeonMix::new(simd);
        run_blake2xs_blocks(simd, ops, self.root, self.start_index, self.out, true);
    }

    #[inline(always)]
    fn arm_v9(self, simd: S)
    where
        S: ArmV9,
    {
        run_blake2xs_blocks(simd, ArmV9Mix, self.root, self.start_index, self.out, true);
    }
}

/// Expands `out.len()` consecutive 32-byte BLAKE2Xs output blocks starting at
/// `start_index`, runtime-dispatched to the fastest SIMD backend on this CPU.
pub(crate) fn blake2xs_blocks(root: &Digest, start_index: u32, out: &mut [Digest]) {
    zakura_simd::dispatch(Blake2xsBlocksOp {
        root,
        start_index,
        out,
    });
}

// -----------------------------------------------------------------------------
// Merkle parent hashing (single 64-byte block per parent)
// -----------------------------------------------------------------------------

#[inline(always)]
fn run_hash_one_block<S: Simd, M: MixOps<S>>(
    simd: S,
    ops: M,
    blocks: &[[u8; BLOCKBYTES]],
    personal: &[u8; PERSONALBYTES],
    out: &mut [Digest],
    interleave_pair: bool,
) {
    assert_eq!(blocks.len(), out.len());
    if out.is_empty() {
        return;
    }
    let lanes = S::U32_LANES;
    debug_assert!(lanes <= MAX_LANES);
    let init = personalized_state(simd, personal);

    let mut done = 0usize;
    let total = out.len();

    if interleave_pair {
        let pair = 2 * lanes;
        while done + pair <= total {
            let b0 = &blocks[done..done + lanes];
            let b1 = &blocks[done + lanes..done + pair];
            let m0 = load_block_transposed(simd, |lane, g| {
                simd.u32x4_load_le(&b0[lane][16 * g..16 * g + 16])
            });
            let m1 = load_block_transposed(simd, |lane, g| {
                simd.u32x4_load_le(&b1[lane][16 * g..16 * g + 16])
            });
            let (s0, s1) = compress2_unrolled(
                simd,
                ops,
                [&init, &init],
                [&m0, &m1],
                BLOCKBYTES as u32,
                true,
            );
            store_digests_transposed(simd, s0, &mut out[done..done + lanes]);
            store_digests_transposed(simd, s1, &mut out[done + lanes..done + pair]);
            done += pair;
        }
    }

    while done + lanes <= total {
        let batch = &blocks[done..done + lanes];
        let m = load_block_transposed(simd, |lane, g| {
            simd.u32x4_load_le(&batch[lane][16 * g..16 * g + 16])
        });
        let s = compress(simd, ops, &init, &m, BLOCKBYTES as u32, true);
        store_digests_transposed(simd, s, &mut out[done..done + lanes]);
        done += lanes;
    }

    let rem = total - done;
    if rem > 0 {
        let batch = &blocks[done..total];
        let m = load_block_transposed(simd, |lane, g| {
            let src = &batch[lane.min(rem - 1)];
            simd.u32x4_load_le(&src[16 * g..16 * g + 16])
        });
        let s = compress(simd, ops, &init, &m, BLOCKBYTES as u32, true);
        store_digests_transposed(simd, s, &mut out[done..total]);
    }
}

struct HashOneBlockOp<'a> {
    blocks: &'a [[u8; BLOCKBYTES]],
    personal: &'a [u8; PERSONALBYTES],
    out: &'a mut [Digest],
}

impl<S: Simd> Operation<S> for HashOneBlockOp<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, simd: S) {
        run_hash_one_block(
            simd,
            PortableMix,
            self.blocks,
            self.personal,
            self.out,
            false,
        );
    }

    #[inline(always)]
    fn x86_v4c(self, simd: S)
    where
        S: X86V4C,
    {
        run_hash_one_block(simd, X86V4CMix, self.blocks, self.personal, self.out, false);
    }

    #[inline(always)]
    fn neon(self, simd: S)
    where
        S: Neon,
    {
        let ops = NeonMix::new(simd);
        run_hash_one_block(simd, ops, self.blocks, self.personal, self.out, true);
    }

    #[inline(always)]
    fn arm_v9(self, simd: S)
    where
        S: ArmV9,
    {
        run_hash_one_block(simd, ArmV9Mix, self.blocks, self.personal, self.out, true);
    }
}

/// Hashes `blocks.len()` single-block (64-byte) personalized BLAKE2s messages
/// in parallel using runtime-dispatched SIMD.
pub(crate) fn hash_one_block_batch(
    blocks: &[[u8; BLOCKBYTES]],
    personal: &[u8; PERSONALBYTES],
    out: &mut [Digest],
) {
    zakura_simd::dispatch(HashOneBlockOp {
        blocks,
        personal,
        out,
    });
}

// -----------------------------------------------------------------------------
// Merkle leaf hashing (4, 8, or 16 F128 elements per row, optional 32B salt)
// -----------------------------------------------------------------------------

#[inline(always)]
fn load_field<S: Simd>(simd: S, value: F128) -> S::U32x4 {
    simd.u32x4_load_le(&value.to_bytes())
}

#[inline(always)]
fn run_hash_leaves<S: Simd, M: MixOps<S>, const LANES: usize>(
    simd: S,
    ops: M,
    rows: &[[F128; LANES]],
    salts: Option<&[Digest]>,
    personal: &[u8; PERSONALBYTES],
    out: &mut [Digest],
    interleave_pair: bool,
) {
    const { assert!(LANES >= 4 && LANES.is_multiple_of(4)) };
    assert_eq!(rows.len(), out.len());
    if let Some(salts) = salts {
        assert_eq!(salts.len(), out.len());
    }
    if out.is_empty() {
        return;
    }

    let vec_lanes = S::U32_LANES;
    debug_assert!(vec_lanes <= MAX_LANES);
    let row_blocks = LANES / 4;
    let row_bytes = LANES * size_of::<F128>();
    let init = personalized_state(simd, personal);
    let zero = simd.u32_splat(0);

    let mut done = 0usize;
    let total = out.len();

    match salts {
        None => {
            if interleave_pair {
                let pair = 2 * vec_lanes;
                while done + pair <= total {
                    let r0 = &rows[done..done + vec_lanes];
                    let r1 = &rows[done + vec_lanes..done + pair];
                    let mut s0 = init;
                    let mut s1 = init;
                    for b in 0..row_blocks {
                        let base_f = 4 * b;
                        let m0 = load_block_transposed(simd, |lane, g| {
                            load_field(simd, r0[lane][base_f + g])
                        });
                        let m1 = load_block_transposed(simd, |lane, g| {
                            load_field(simd, r1[lane][base_f + g])
                        });
                        let bytes = ((b + 1) * BLOCKBYTES) as u32;
                        (s0, s1) = compress2(
                            simd,
                            ops,
                            [&s0, &s1],
                            [&m0, &m1],
                            bytes,
                            b + 1 == row_blocks,
                        );
                    }
                    store_digests_transposed(simd, s0, &mut out[done..done + vec_lanes]);
                    store_digests_transposed(simd, s1, &mut out[done + vec_lanes..done + pair]);
                    done += pair;
                }
            }

            while done + vec_lanes <= total {
                let batch = &rows[done..done + vec_lanes];
                let mut s = init;
                for b in 0..row_blocks {
                    let base_f = 4 * b;
                    let m = load_block_transposed(simd, |lane, g| {
                        load_field(simd, batch[lane][base_f + g])
                    });
                    let bytes = ((b + 1) * BLOCKBYTES) as u32;
                    s = compress(simd, ops, &s, &m, bytes, b + 1 == row_blocks);
                }
                store_digests_transposed(simd, s, &mut out[done..done + vec_lanes]);
                done += vec_lanes;
            }

            let rem = total - done;
            if rem > 0 {
                let batch = &rows[done..total];
                let mut s = init;
                for b in 0..row_blocks {
                    let base_f = 4 * b;
                    let m = load_block_transposed(simd, |lane, g| {
                        load_field(simd, batch[lane.min(rem - 1)][base_f + g])
                    });
                    let bytes = ((b + 1) * BLOCKBYTES) as u32;
                    s = compress(simd, ops, &s, &m, bytes, b + 1 == row_blocks);
                }
                store_digests_transposed(simd, s, &mut out[done..total]);
            }
        }
        Some(salts) => {
            let total_bytes = (OUTBYTES + row_bytes) as u32;
            let mid_blocks = row_blocks - 1;

            if interleave_pair {
                let pair = 2 * vec_lanes;
                while done + pair <= total {
                    let r0 = &rows[done..done + vec_lanes];
                    let r1 = &rows[done + vec_lanes..done + pair];
                    let st0 = &salts[done..done + vec_lanes];
                    let st1 = &salts[done + vec_lanes..done + pair];

                    // Block 0: 32-byte salt followed by first 2 F128 elements.
                    let m0 = load_block_transposed(simd, |lane, g| match g {
                        0 => simd.u32x4_load_le(&st0[lane][0..16]),
                        1 => simd.u32x4_load_le(&st0[lane][16..32]),
                        2 => load_field(simd, r0[lane][0]),
                        _ => load_field(simd, r0[lane][1]),
                    });
                    let m1 = load_block_transposed(simd, |lane, g| match g {
                        0 => simd.u32x4_load_le(&st1[lane][0..16]),
                        1 => simd.u32x4_load_le(&st1[lane][16..32]),
                        2 => load_field(simd, r1[lane][0]),
                        _ => load_field(simd, r1[lane][1]),
                    });
                    let (mut s0, mut s1) = compress2(
                        simd,
                        ops,
                        [&init, &init],
                        [&m0, &m1],
                        BLOCKBYTES as u32,
                        false,
                    );

                    // Middle full blocks: row[2 + 4*b .. 6 + 4*b].
                    for b in 0..mid_blocks {
                        let base_f = 2 + 4 * b;
                        let m0 = load_block_transposed(simd, |lane, g| {
                            load_field(simd, r0[lane][base_f + g])
                        });
                        let m1 = load_block_transposed(simd, |lane, g| {
                            load_field(simd, r1[lane][base_f + g])
                        });
                        let bytes = ((b + 2) * BLOCKBYTES) as u32;
                        (s0, s1) = compress2(simd, ops, [&s0, &s1], [&m0, &m1], bytes, false);
                    }

                    // Final block: last 2 F128 elements followed by 32 zero bytes.
                    let q0_0 =
                        load_quad_transposed(simd, |lane| load_field(simd, r0[lane][LANES - 2]));
                    let q0_1 =
                        load_quad_transposed(simd, |lane| load_field(simd, r0[lane][LANES - 1]));
                    let m0 = [
                        q0_0[0], q0_0[1], q0_0[2], q0_0[3], q0_1[0], q0_1[1], q0_1[2], q0_1[3],
                        zero, zero, zero, zero, zero, zero, zero, zero,
                    ];
                    let q1_0 =
                        load_quad_transposed(simd, |lane| load_field(simd, r1[lane][LANES - 2]));
                    let q1_1 =
                        load_quad_transposed(simd, |lane| load_field(simd, r1[lane][LANES - 1]));
                    let m1 = [
                        q1_0[0], q1_0[1], q1_0[2], q1_0[3], q1_1[0], q1_1[1], q1_1[2], q1_1[3],
                        zero, zero, zero, zero, zero, zero, zero, zero,
                    ];
                    (s0, s1) = compress2(simd, ops, [&s0, &s1], [&m0, &m1], total_bytes, true);
                    store_digests_transposed(simd, s0, &mut out[done..done + vec_lanes]);
                    store_digests_transposed(simd, s1, &mut out[done + vec_lanes..done + pair]);
                    done += pair;
                }
            }

            while done + vec_lanes <= total {
                let batch = &rows[done..done + vec_lanes];
                let st = &salts[done..done + vec_lanes];

                let m = load_block_transposed(simd, |lane, g| match g {
                    0 => simd.u32x4_load_le(&st[lane][0..16]),
                    1 => simd.u32x4_load_le(&st[lane][16..32]),
                    2 => load_field(simd, batch[lane][0]),
                    _ => load_field(simd, batch[lane][1]),
                });
                let mut s = compress(simd, ops, &init, &m, BLOCKBYTES as u32, false);

                for b in 0..mid_blocks {
                    let base_f = 2 + 4 * b;
                    let m = load_block_transposed(simd, |lane, g| {
                        load_field(simd, batch[lane][base_f + g])
                    });
                    let bytes = ((b + 2) * BLOCKBYTES) as u32;
                    s = compress(simd, ops, &s, &m, bytes, false);
                }

                let q0 =
                    load_quad_transposed(simd, |lane| load_field(simd, batch[lane][LANES - 2]));
                let q1 =
                    load_quad_transposed(simd, |lane| load_field(simd, batch[lane][LANES - 1]));
                let m = [
                    q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], zero, zero, zero, zero,
                    zero, zero, zero, zero,
                ];
                s = compress(simd, ops, &s, &m, total_bytes, true);
                store_digests_transposed(simd, s, &mut out[done..done + vec_lanes]);
                done += vec_lanes;
            }

            let rem = total - done;
            if rem > 0 {
                let batch = &rows[done..total];
                let st = &salts[done..total];

                let m = load_block_transposed(simd, |lane, g| {
                    let idx = lane.min(rem - 1);
                    match g {
                        0 => simd.u32x4_load_le(&st[idx][0..16]),
                        1 => simd.u32x4_load_le(&st[idx][16..32]),
                        2 => load_field(simd, batch[idx][0]),
                        _ => load_field(simd, batch[idx][1]),
                    }
                });
                let mut s = compress(simd, ops, &init, &m, BLOCKBYTES as u32, false);

                for b in 0..mid_blocks {
                    let base_f = 2 + 4 * b;
                    let m = load_block_transposed(simd, |lane, g| {
                        load_field(simd, batch[lane.min(rem - 1)][base_f + g])
                    });
                    let bytes = ((b + 2) * BLOCKBYTES) as u32;
                    s = compress(simd, ops, &s, &m, bytes, false);
                }

                let q0 = load_quad_transposed(simd, |lane| {
                    load_field(simd, batch[lane.min(rem - 1)][LANES - 2])
                });
                let q1 = load_quad_transposed(simd, |lane| {
                    load_field(simd, batch[lane.min(rem - 1)][LANES - 1])
                });
                let m = [
                    q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], zero, zero, zero, zero,
                    zero, zero, zero, zero,
                ];
                s = compress(simd, ops, &s, &m, total_bytes, true);
                store_digests_transposed(simd, s, &mut out[done..total]);
            }
        }
    }
}

struct HashLeavesOp<'a, const LANES: usize> {
    rows: &'a [[F128; LANES]],
    salts: Option<&'a [Digest]>,
    personal: &'a [u8; PERSONALBYTES],
    out: &'a mut [Digest],
}

impl<S: Simd, const LANES: usize> Operation<S> for HashLeavesOp<'_, LANES> {
    type Output = ();

    #[inline(always)]
    fn portable(self, simd: S) {
        run_hash_leaves(
            simd,
            PortableMix,
            self.rows,
            self.salts,
            self.personal,
            self.out,
            false,
        );
    }

    #[inline(always)]
    fn x86_v4c(self, simd: S)
    where
        S: X86V4C,
    {
        run_hash_leaves(
            simd,
            X86V4CMix,
            self.rows,
            self.salts,
            self.personal,
            self.out,
            false,
        );
    }

    #[inline(always)]
    fn neon(self, simd: S)
    where
        S: Neon,
    {
        let ops = NeonMix::new(simd);
        run_hash_leaves(
            simd,
            ops,
            self.rows,
            self.salts,
            self.personal,
            self.out,
            true,
        );
    }

    #[inline(always)]
    fn arm_v9(self, simd: S)
    where
        S: ArmV9,
    {
        run_hash_leaves(
            simd,
            ArmV9Mix,
            self.rows,
            self.salts,
            self.personal,
            self.out,
            true,
        );
    }
}

/// Hashes `rows.len()` Merkle leaves (each of `LANES` `F128` elements, with an
/// optional 32-byte salt prefix) using runtime-dispatched multi-way BLAKE2s.
pub(crate) fn hash_leaves_batch<const LANES: usize>(
    rows: &[[F128; LANES]],
    salts: Option<&[Digest]>,
    personal: &[u8; PERSONALBYTES],
    out: &mut [Digest],
) {
    zakura_simd::dispatch(HashLeavesOp {
        rows,
        salts,
        personal,
        out,
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{vec, vec::Vec};

    fn scalar_blake2xs(root: &Digest, index: u32) -> Digest {
        let mut params = blake2s_simd::Params::new();
        params
            .fanout(0)
            .max_depth(0)
            .max_leaf_length(OUTBYTES as u32)
            .node_offset(((UNKNOWN_XOF_LENGTH as u64) << 32) | u64::from(index))
            .inner_hash_length(OUTBYTES);
        *params.hash(root).as_array()
    }

    #[test]
    fn blake2xs_portable_matches_scalar_and_all_backends() {
        let root: Digest = core::array::from_fn(|i| (i * 29 + 11) as u8);
        for count in [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33] {
            for start_index in [0u32, 1, 1023, u32::MAX - count.max(1) as u32 + 1] {
                if u64::from(start_index) + count as u64 > (1u64 << 32) {
                    continue;
                }
                let expected: Vec<Digest> = (0..count)
                    .map(|i| scalar_blake2xs(&root, start_index + i as u32))
                    .collect();

                zakura_simd::check_consistent(|| {
                    struct Op<'a> {
                        root: &'a Digest,
                        start_index: u32,
                        count: usize,
                    }
                    impl<S: Simd> Operation<S> for Op<'_> {
                        type Output = Vec<Digest>;
                        fn portable(self, simd: S) -> Vec<Digest> {
                            let mut out = vec![[0u8; OUTBYTES]; self.count];
                            Blake2xsBlocksOp {
                                root: self.root,
                                start_index: self.start_index,
                                out: &mut out,
                            }
                            .portable(simd);
                            out
                        }
                        fn x86_v4c(self, simd: S) -> Vec<Digest>
                        where
                            S: X86V4C,
                        {
                            let mut out = vec![[0u8; OUTBYTES]; self.count];
                            Blake2xsBlocksOp {
                                root: self.root,
                                start_index: self.start_index,
                                out: &mut out,
                            }
                            .x86_v4c(simd);
                            out
                        }
                        fn neon(self, simd: S) -> Vec<Digest>
                        where
                            S: Neon,
                        {
                            let mut out = vec![[0u8; OUTBYTES]; self.count];
                            Blake2xsBlocksOp {
                                root: self.root,
                                start_index: self.start_index,
                                out: &mut out,
                            }
                            .neon(simd);
                            out
                        }
                        fn arm_v9(self, simd: S) -> Vec<Digest>
                        where
                            S: ArmV9,
                        {
                            let mut out = vec![[0u8; OUTBYTES]; self.count];
                            Blake2xsBlocksOp {
                                root: self.root,
                                start_index: self.start_index,
                                out: &mut out,
                            }
                            .arm_v9(simd);
                            out
                        }
                    }
                    Op {
                        root: &root,
                        start_index,
                        count,
                    }
                });

                let mut dispatched = vec![[0u8; OUTBYTES]; count];
                blake2xs_blocks(&root, start_index, &mut dispatched);
                assert_eq!(dispatched, expected, "count={count}, start={start_index}");
            }
        }
    }

    #[test]
    fn hash_one_block_portable_matches_scalar_and_all_backends() {
        let personal = b"HinokiN1";
        let mut params = blake2s_simd::Params::new();
        params.personal(personal);
        for count in [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 33] {
            let blocks: Vec<[u8; BLOCKBYTES]> = (0..count)
                .map(|i| core::array::from_fn(|j| (i * 37 + j * 13 + 5) as u8))
                .collect();
            let expected: Vec<Digest> = blocks.iter().map(|b| *params.hash(b).as_array()).collect();

            zakura_simd::check_consistent(|| {
                struct Op<'a> {
                    blocks: &'a [[u8; BLOCKBYTES]],
                    personal: &'a [u8; PERSONALBYTES],
                }
                impl<S: Simd> Operation<S> for Op<'_> {
                    type Output = Vec<Digest>;
                    fn portable(self, simd: S) -> Vec<Digest> {
                        let mut out = vec![[0u8; OUTBYTES]; self.blocks.len()];
                        HashOneBlockOp {
                            blocks: self.blocks,
                            personal: self.personal,
                            out: &mut out,
                        }
                        .portable(simd);
                        out
                    }
                    fn x86_v4c(self, simd: S) -> Vec<Digest>
                    where
                        S: X86V4C,
                    {
                        let mut out = vec![[0u8; OUTBYTES]; self.blocks.len()];
                        HashOneBlockOp {
                            blocks: self.blocks,
                            personal: self.personal,
                            out: &mut out,
                        }
                        .x86_v4c(simd);
                        out
                    }
                    fn neon(self, simd: S) -> Vec<Digest>
                    where
                        S: Neon,
                    {
                        let mut out = vec![[0u8; OUTBYTES]; self.blocks.len()];
                        HashOneBlockOp {
                            blocks: self.blocks,
                            personal: self.personal,
                            out: &mut out,
                        }
                        .neon(simd);
                        out
                    }
                    fn arm_v9(self, simd: S) -> Vec<Digest>
                    where
                        S: ArmV9,
                    {
                        let mut out = vec![[0u8; OUTBYTES]; self.blocks.len()];
                        HashOneBlockOp {
                            blocks: self.blocks,
                            personal: self.personal,
                            out: &mut out,
                        }
                        .arm_v9(simd);
                        out
                    }
                }
                Op {
                    blocks: &blocks,
                    personal,
                }
            });

            let mut dispatched = vec![[0u8; OUTBYTES]; count];
            hash_one_block_batch(&blocks, personal, &mut dispatched);
            assert_eq!(dispatched, expected, "count={count}");
        }
    }

    fn check_leaves_for_lanes<const LANES: usize>() {
        let unsalted_personal = b"HinokiL1";
        let salted_personal = b"HinokiA1";
        let mut unsalted_params = blake2s_simd::Params::new();
        unsalted_params.personal(unsalted_personal);
        let mut salted_params = blake2s_simd::Params::new();
        salted_params.personal(salted_personal);

        for count in [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 33] {
            let rows: Vec<[F128; LANES]> = (0..count)
                .map(|r| {
                    core::array::from_fn(|l| {
                        F128::from_bits(
                            ((r * LANES + l) as u128 + 1)
                                .wrapping_mul(0x9e37_79b9_7f4a_7c15_6a09_e667_f3bc_c908),
                        )
                    })
                })
                .collect();
            let salts: Vec<Digest> = (0..count)
                .map(|r| core::array::from_fn(|j| (r * 41 + j * 7 + 3) as u8))
                .collect();

            for salted in [false, true] {
                let personal = if salted {
                    salted_personal
                } else {
                    unsalted_personal
                };
                let salt_opt = salted.then_some(salts.as_slice());
                let expected: Vec<Digest> = rows
                    .iter()
                    .enumerate()
                    .map(|(i, row)| {
                        let mut state = if salted {
                            let mut s = salted_params.to_state();
                            s.update(&salts[i]);
                            s
                        } else {
                            unsalted_params.to_state()
                        };
                        for f in row {
                            state.update(&f.to_bytes());
                        }
                        *state.finalize().as_array()
                    })
                    .collect();

                zakura_simd::check_consistent(|| {
                    struct Op<'a, const L: usize> {
                        rows: &'a [[F128; L]],
                        salts: Option<&'a [Digest]>,
                        personal: &'a [u8; PERSONALBYTES],
                    }
                    impl<S: Simd, const L: usize> Operation<S> for Op<'_, L> {
                        type Output = Vec<Digest>;
                        fn portable(self, simd: S) -> Vec<Digest> {
                            let mut out = vec![[0u8; OUTBYTES]; self.rows.len()];
                            HashLeavesOp {
                                rows: self.rows,
                                salts: self.salts,
                                personal: self.personal,
                                out: &mut out,
                            }
                            .portable(simd);
                            out
                        }
                        fn x86_v4c(self, simd: S) -> Vec<Digest>
                        where
                            S: X86V4C,
                        {
                            let mut out = vec![[0u8; OUTBYTES]; self.rows.len()];
                            HashLeavesOp {
                                rows: self.rows,
                                salts: self.salts,
                                personal: self.personal,
                                out: &mut out,
                            }
                            .x86_v4c(simd);
                            out
                        }
                        fn neon(self, simd: S) -> Vec<Digest>
                        where
                            S: Neon,
                        {
                            let mut out = vec![[0u8; OUTBYTES]; self.rows.len()];
                            HashLeavesOp {
                                rows: self.rows,
                                salts: self.salts,
                                personal: self.personal,
                                out: &mut out,
                            }
                            .neon(simd);
                            out
                        }
                        fn arm_v9(self, simd: S) -> Vec<Digest>
                        where
                            S: ArmV9,
                        {
                            let mut out = vec![[0u8; OUTBYTES]; self.rows.len()];
                            HashLeavesOp {
                                rows: self.rows,
                                salts: self.salts,
                                personal: self.personal,
                                out: &mut out,
                            }
                            .arm_v9(simd);
                            out
                        }
                    }
                    Op {
                        rows: &rows,
                        salts: salt_opt,
                        personal,
                    }
                });

                let mut dispatched = vec![[0u8; OUTBYTES]; count];
                hash_leaves_batch(&rows, salt_opt, personal, &mut dispatched);
                assert_eq!(
                    dispatched, expected,
                    "LANES={LANES}, count={count}, salted={salted}"
                );
            }
        }
    }

    #[test]
    fn hash_leaves_portable_matches_scalar_and_all_backends() {
        check_leaves_for_lanes::<4>();
        check_leaves_for_lanes::<8>();
        check_leaves_for_lanes::<16>();
    }

    #[cfg(all(
        feature = "std",
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little"
    ))]
    #[test]
    #[ignore = "manual release benchmark comparing portable zakura-simd BLAKE2s vs blake2s_neon"]
    fn bench_blake2s_portable_vs_neon() {
        use crate::transcript::blake2s_neon;
        use std::{hint::black_box, time::Instant};

        const ITERS: usize = 200;
        let root: Digest = core::array::from_fn(|i| (i * 19 + 7) as u8);

        // 1. BLAKE2Xs XOF (256 blocks = 8 KiB)
        let mut out_p = vec![[0u8; 32]; 256];
        let mut out_n = vec![[0u8; 32]; 256];
        for _ in 0..10 {
            blake2xs_blocks(black_box(&root), 0, &mut out_p);
        }
        let t0 = Instant::now();
        for _ in 0..ITERS {
            blake2xs_blocks(black_box(&root), 0, black_box(&mut out_p));
        }
        let dt_portable_xof = t0.elapsed();

        let t0 = Instant::now();
        for _ in 0..ITERS {
            for (i, chunk) in out_n.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                blake2s_neon::blake2xs_eight(black_box(&root), (i * 8) as u32, chunk);
            }
            black_box(&out_n);
        }
        let dt_neon_xof = t0.elapsed();
        assert_eq!(out_p, out_n);
        eprintln!(
            "BLAKE2Xs 256 blocks (8 KiB): portable={:.2} us  neon={:.2} us  ratio={:.3}x",
            dt_portable_xof.as_secs_f64() * 1e6 / ITERS as f64,
            dt_neon_xof.as_secs_f64() * 1e6 / ITERS as f64,
            dt_portable_xof.as_secs_f64() / dt_neon_xof.as_secs_f64(),
        );

        // 2. Merkle parents (256 parents = 512 children)
        let blocks: Vec<[u8; 64]> = (0..256)
            .map(|i| core::array::from_fn(|j| (i * 37 + j) as u8))
            .collect();
        let personal = b"HinokiN1";
        let t0 = Instant::now();
        for _ in 0..ITERS {
            hash_one_block_batch(black_box(&blocks), personal, black_box(&mut out_p));
        }
        let dt_portable_par = t0.elapsed();

        let t0 = Instant::now();
        for _ in 0..ITERS {
            for (b, o) in blocks
                .as_chunks::<8>()
                .0
                .iter()
                .zip(out_n.as_chunks_mut::<8>().0)
            {
                blake2s_neon::hash_one_block_8(black_box(b), personal, o);
            }
            black_box(&out_n);
        }
        let dt_neon_par = t0.elapsed();
        assert_eq!(out_p, out_n);
        eprintln!(
            "Merkle parents 256 nodes:    portable={:.2} us  neon={:.2} us  ratio={:.3}x",
            dt_portable_par.as_secs_f64() * 1e6 / ITERS as f64,
            dt_neon_par.as_secs_f64() * 1e6 / ITERS as f64,
            dt_portable_par.as_secs_f64() / dt_neon_par.as_secs_f64(),
        );

        // 3. Merkle leaves (256 rows x 16 lanes, salted and unsalted)
        let rows: Vec<[F128; 16]> = (0..256)
            .map(|r| core::array::from_fn(|l| F128::from_bits(((r * 16 + l) as u128 + 1) * 193)))
            .collect();
        let salts: Vec<Digest> = (0..256).map(|i| [i as u8; 32]).collect();

        let t0 = Instant::now();
        for _ in 0..ITERS {
            hash_leaves_batch(black_box(&rows), None, b"HinokiL1", black_box(&mut out_p));
        }
        let dt_portable_lu = t0.elapsed();

        let t0 = Instant::now();
        for _ in 0..ITERS {
            for (r, o) in rows
                .as_chunks::<8>()
                .0
                .iter()
                .zip(out_n.as_chunks_mut::<8>().0)
            {
                let input = r.each_ref().map(|row| F128::slice_bytes(row));
                blake2s_neon::hash_blocks_8(black_box(input), b"HinokiL1", o);
            }
            black_box(&out_n);
        }
        let dt_neon_lu = t0.elapsed();
        assert_eq!(out_p, out_n);
        eprintln!(
            "Merkle leaves 256x16 unsalt: portable={:.2} us  neon={:.2} us  ratio={:.3}x",
            dt_portable_lu.as_secs_f64() * 1e6 / ITERS as f64,
            dt_neon_lu.as_secs_f64() * 1e6 / ITERS as f64,
            dt_portable_lu.as_secs_f64() / dt_neon_lu.as_secs_f64(),
        );

        let t0 = Instant::now();
        for _ in 0..ITERS {
            hash_leaves_batch(
                black_box(&rows),
                Some(black_box(&salts)),
                b"HinokiA1",
                black_box(&mut out_p),
            );
        }
        let dt_portable_ls = t0.elapsed();

        let t0 = Instant::now();
        for _ in 0..ITERS {
            for ((r, s), o) in rows
                .as_chunks::<8>()
                .0
                .iter()
                .zip(salts.as_chunks::<8>().0)
                .zip(out_n.as_chunks_mut::<8>().0)
            {
                let input = r.each_ref().map(|row| F128::slice_bytes(row));
                blake2s_neon::hash_salted_blocks_8(black_box(s), black_box(input), b"HinokiA1", o);
            }
            black_box(&out_n);
        }
        let dt_neon_ls = t0.elapsed();
        assert_eq!(out_p, out_n);
        eprintln!(
            "Merkle leaves 256x16 salted: portable={:.2} us  neon={:.2} us  ratio={:.3}x",
            dt_portable_ls.as_secs_f64() * 1e6 / ITERS as f64,
            dt_neon_ls.as_secs_f64() * 1e6 / ITERS as f64,
            dt_portable_ls.as_secs_f64() / dt_neon_ls.as_secs_f64(),
        );
    }
}
