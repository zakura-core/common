//! Batched BLAKE2s hashing on AArch64 NEON.
//!
//! Each NEON vector holds the corresponding word of four independent messages.
//! Interleaving two or four independent 4-way states (8-way for Merkle/XOF
//! hashing, 16-way for PoW grinding) hides NEON add/rotate latency and fills
//! wide out-of-order SIMD pipelines.
//!
//! Every search returns the smallest valid nonce, as the scalar search does,
//! including the search that splits the nonces across workers.

#![allow(unsafe_code)]

use blake2s_simd::{BLOCKBYTES, OUTBYTES, PERSONALBYTES};
use core::arch::aarch64::{
    uint8x16_t, uint32x4_t, vaddq_u32, vandq_u32, vdupq_n_u32, veorq_u32, vgetq_lane_u32, vld1q_u8,
    vld1q_u32, vminq_u32, vminvq_u32, vqtbl1q_u8, vreinterpretq_u8_u32, vreinterpretq_u16_u32,
    vreinterpretq_u32_u8, vreinterpretq_u32_u16, vreinterpretq_u32_u64, vreinterpretq_u64_u32,
    vrev32q_u16, vshlq_n_u32, vsriq_n_u32, vst1q_u8, vtrn1q_u32, vtrn1q_u64, vtrn2q_u32,
    vtrn2q_u64,
};
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use super::{SUMCHECK_WORK_DOMAIN, WORK_DOMAIN};
use crate::multicore::prelude::*;
use crate::suite::{PERSONAL, UNKNOWN_XOF_LENGTH};

type Word = uint32x4_t;
type Digest = [u8; OUTBYTES];

pub(crate) const BATCH_SIZE: usize = 4;
pub(crate) const BATCH_SIZE_8: usize = 8;
const VECTOR_BYTES: usize = size_of::<Word>();

// Byte-shuffle mask for rotating each little-endian u32 lane right by 8 bits.
const ROT8_MASK: [u8; 16] = [1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12];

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

#[inline(always)]
fn splat(x: u32) -> Word {
    // SAFETY: the module requires the NEON target feature.
    unsafe { vdupq_n_u32(x) }
}

#[inline(always)]
fn rot8_mask() -> uint8x16_t {
    // SAFETY: the module requires NEON and ROT8_MASK has 16 bytes.
    unsafe { vld1q_u8(ROT8_MASK.as_ptr()) }
}

#[inline(always)]
fn rot16(t: Word) -> Word {
    // SAFETY: the module requires the NEON target feature.
    unsafe { vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(t))) }
}

#[inline(always)]
fn rot12(t: Word) -> Word {
    // SAFETY: the module requires the NEON target feature.
    unsafe { vsriq_n_u32::<12>(vshlq_n_u32::<20>(t), t) }
}

#[inline(always)]
fn rot8(t: Word, mask: uint8x16_t) -> Word {
    // SAFETY: the module requires the NEON target feature.
    unsafe { vreinterpretq_u32_u8(vqtbl1q_u8(vreinterpretq_u8_u32(t), mask)) }
}

#[inline(always)]
fn rot7(t: Word) -> Word {
    // SAFETY: the module requires the NEON target feature.
    unsafe { vsriq_n_u32::<7>(vshlq_n_u32::<25>(t), t) }
}

#[inline(always)]
fn lanes(x: Word) -> [u32; 4] {
    // SAFETY: NEON is enabled and each index is in 0..4.
    unsafe {
        [
            vgetq_lane_u32::<0>(x),
            vgetq_lane_u32::<1>(x),
            vgetq_lane_u32::<2>(x),
            vgetq_lane_u32::<3>(x),
        ]
    }
}

#[inline(always)]
fn mix(v: &mut [Word; 16], [a, b, c, d]: [usize; 4], x: Word, y: Word, r8: uint8x16_t) {
    // SAFETY: the module requires the NEON target feature.
    unsafe {
        v[a] = vaddq_u32(vaddq_u32(v[a], x), v[b]);
        v[d] = rot16(veorq_u32(v[d], v[a]));
        v[c] = vaddq_u32(v[c], v[d]);
        v[b] = rot12(veorq_u32(v[b], v[c]));
        v[a] = vaddq_u32(vaddq_u32(v[a], y), v[b]);
        v[d] = rot8(veorq_u32(v[d], v[a]), r8);
        v[c] = vaddq_u32(v[c], v[d]);
        v[b] = rot7(veorq_u32(v[b], v[c]));
    }
}

#[inline(always)]
fn round(v: &mut [Word; 16], m: &[Word; 16], s: [usize; 16], r8: uint8x16_t) {
    mix(v, [0, 4, 8, 12], m[s[0]], m[s[1]], r8);
    mix(v, [1, 5, 9, 13], m[s[2]], m[s[3]], r8);
    mix(v, [2, 6, 10, 14], m[s[4]], m[s[5]], r8);
    mix(v, [3, 7, 11, 15], m[s[6]], m[s[7]], r8);
    mix(v, [0, 5, 10, 15], m[s[8]], m[s[9]], r8);
    mix(v, [1, 6, 11, 12], m[s[10]], m[s[11]], r8);
    mix(v, [2, 7, 8, 13], m[s[12]], m[s[13]], r8);
    mix(v, [3, 4, 9, 14], m[s[14]], m[s[15]], r8);
}

#[inline(always)]
fn compress(h: &[Word; 8], m: &[Word; 16], bytes: u32, last: bool) -> [Word; 8] {
    let r8 = rot8_mask();
    let mut v = [splat(0); 16];
    v[..8].copy_from_slice(h);
    v[8..].copy_from_slice(&IV.map(splat));
    v[12] = splat(IV[4] ^ bytes);
    if last {
        v[14] = splat(!IV[6]);
    }
    // Keep the word indices constant across all ten rounds.
    round(&mut v, m, SIGMA[0], r8);
    round(&mut v, m, SIGMA[1], r8);
    round(&mut v, m, SIGMA[2], r8);
    round(&mut v, m, SIGMA[3], r8);
    round(&mut v, m, SIGMA[4], r8);
    round(&mut v, m, SIGMA[5], r8);
    round(&mut v, m, SIGMA[6], r8);
    round(&mut v, m, SIGMA[7], r8);
    round(&mut v, m, SIGMA[8], r8);
    round(&mut v, m, SIGMA[9], r8);
    // SAFETY: the module requires the NEON target feature.
    core::array::from_fn(|i| unsafe { veorq_u32(h[i], veorq_u32(v[i], v[i + 8])) })
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn mix2(
    v0: &mut [Word; 16],
    v1: &mut [Word; 16],
    [a, b, c, d]: [usize; 4],
    x0: Word,
    y0: Word,
    x1: Word,
    y1: Word,
    r8: uint8x16_t,
) {
    // SAFETY: the module requires the NEON target feature.
    unsafe {
        v0[a] = vaddq_u32(vaddq_u32(v0[a], x0), v0[b]);
        v1[a] = vaddq_u32(vaddq_u32(v1[a], x1), v1[b]);
        v0[d] = rot16(veorq_u32(v0[d], v0[a]));
        v1[d] = rot16(veorq_u32(v1[d], v1[a]));
        v0[c] = vaddq_u32(v0[c], v0[d]);
        v1[c] = vaddq_u32(v1[c], v1[d]);
        v0[b] = rot12(veorq_u32(v0[b], v0[c]));
        v1[b] = rot12(veorq_u32(v1[b], v1[c]));
        v0[a] = vaddq_u32(vaddq_u32(v0[a], y0), v0[b]);
        v1[a] = vaddq_u32(vaddq_u32(v1[a], y1), v1[b]);
        v0[d] = rot8(veorq_u32(v0[d], v0[a]), r8);
        v1[d] = rot8(veorq_u32(v1[d], v1[a]), r8);
        v0[c] = vaddq_u32(v0[c], v0[d]);
        v1[c] = vaddq_u32(v1[c], v1[d]);
        v0[b] = rot7(veorq_u32(v0[b], v0[c]));
        v1[b] = rot7(veorq_u32(v1[b], v1[c]));
    }
}

#[inline(always)]
fn round2(
    v0: &mut [Word; 16],
    v1: &mut [Word; 16],
    m0: &[Word; 16],
    m1: &[Word; 16],
    s: [usize; 16],
    r8: uint8x16_t,
) {
    mix2(
        v0,
        v1,
        [0, 4, 8, 12],
        m0[s[0]],
        m0[s[1]],
        m1[s[0]],
        m1[s[1]],
        r8,
    );
    mix2(
        v0,
        v1,
        [1, 5, 9, 13],
        m0[s[2]],
        m0[s[3]],
        m1[s[2]],
        m1[s[3]],
        r8,
    );
    mix2(
        v0,
        v1,
        [2, 6, 10, 14],
        m0[s[4]],
        m0[s[5]],
        m1[s[4]],
        m1[s[5]],
        r8,
    );
    mix2(
        v0,
        v1,
        [3, 7, 11, 15],
        m0[s[6]],
        m0[s[7]],
        m1[s[6]],
        m1[s[7]],
        r8,
    );
    mix2(
        v0,
        v1,
        [0, 5, 10, 15],
        m0[s[8]],
        m0[s[9]],
        m1[s[8]],
        m1[s[9]],
        r8,
    );
    mix2(
        v0,
        v1,
        [1, 6, 11, 12],
        m0[s[10]],
        m0[s[11]],
        m1[s[10]],
        m1[s[11]],
        r8,
    );
    mix2(
        v0,
        v1,
        [2, 7, 8, 13],
        m0[s[12]],
        m0[s[13]],
        m1[s[12]],
        m1[s[13]],
        r8,
    );
    mix2(
        v0,
        v1,
        [3, 4, 9, 14],
        m0[s[14]],
        m0[s[15]],
        m1[s[14]],
        m1[s[15]],
        r8,
    );
}

/// Compress two independent 4-way BLAKE2s states (8 hashes total) side by side.
#[inline(always)]
fn compress2(
    h0: &[Word; 8],
    h1: &[Word; 8],
    m0: &[Word; 16],
    m1: &[Word; 16],
    bytes: u32,
    last: bool,
) -> ([Word; 8], [Word; 8]) {
    let r8 = rot8_mask();
    let iv = IV.map(splat);
    let mut v0 = [splat(0); 16];
    let mut v1 = [splat(0); 16];
    v0[..8].copy_from_slice(h0);
    v1[..8].copy_from_slice(h1);
    v0[8..].copy_from_slice(&iv);
    v1[8..].copy_from_slice(&iv);
    let c12 = splat(IV[4] ^ bytes);
    v0[12] = c12;
    v1[12] = c12;
    if last {
        let c14 = splat(!IV[6]);
        v0[14] = c14;
        v1[14] = c14;
    }
    round2(&mut v0, &mut v1, m0, m1, SIGMA[0], r8);
    round2(&mut v0, &mut v1, m0, m1, SIGMA[1], r8);
    round2(&mut v0, &mut v1, m0, m1, SIGMA[2], r8);
    round2(&mut v0, &mut v1, m0, m1, SIGMA[3], r8);
    round2(&mut v0, &mut v1, m0, m1, SIGMA[4], r8);
    round2(&mut v0, &mut v1, m0, m1, SIGMA[5], r8);
    round2(&mut v0, &mut v1, m0, m1, SIGMA[6], r8);
    round2(&mut v0, &mut v1, m0, m1, SIGMA[7], r8);
    round2(&mut v0, &mut v1, m0, m1, SIGMA[8], r8);
    round2(&mut v0, &mut v1, m0, m1, SIGMA[9], r8);
    // SAFETY: the module requires the NEON target feature.
    let o0 = core::array::from_fn(|i| unsafe { veorq_u32(h0[i], veorq_u32(v0[i], v0[i + 8])) });
    // SAFETY: the module requires the NEON target feature.
    let o1 = core::array::from_fn(|i| unsafe { veorq_u32(h1[i], veorq_u32(v1[i], v1[i + 8])) });
    (o0, o1)
}

/// Compress two independent 4-way BLAKE2s states (8 hashes total) side by side
/// using a compact 10-round loop. For multi-block callers this keeps both
/// states tightly interleaved in the loop body (preventing the scheduler from
/// serializing `v0` before `v1`) and fits comfortably in L1i.
#[inline(always)]
fn compress2_loop(
    h0: &[Word; 8],
    h1: &[Word; 8],
    m0: &[Word; 16],
    m1: &[Word; 16],
    bytes: u32,
    last: bool,
) -> ([Word; 8], [Word; 8]) {
    let r8 = rot8_mask();
    let iv = IV.map(splat);
    let mut v0 = [splat(0); 16];
    let mut v1 = [splat(0); 16];
    v0[..8].copy_from_slice(h0);
    v1[..8].copy_from_slice(h1);
    v0[8..].copy_from_slice(&iv);
    v1[8..].copy_from_slice(&iv);
    let c12 = splat(IV[4] ^ bytes);
    v0[12] = c12;
    v1[12] = c12;
    if last {
        let c14 = splat(!IV[6]);
        v0[14] = c14;
        v1[14] = c14;
    }
    for &sigma in &SIGMA {
        round2(&mut v0, &mut v1, m0, m1, sigma, r8);
    }
    // SAFETY: the module requires the NEON target feature.
    let o0 = core::array::from_fn(|i| unsafe { veorq_u32(h0[i], veorq_u32(v0[i], v0[i + 8])) });
    // SAFETY: the module requires the NEON target feature.
    let o1 = core::array::from_fn(|i| unsafe { veorq_u32(h1[i], veorq_u32(v1[i], v1[i + 8])) });
    (o0, o1)
}

#[inline(always)]
fn mix4_opt(
    v: &mut [[Word; 16]; 4],
    [a, b, c, d]: [usize; 4],
    x: [Option<Word>; 4],
    y: [Option<Word>; 4],
    r8: uint8x16_t,
) {
    // SAFETY: the module requires the NEON target feature.
    unsafe {
        for (s, xk) in v.iter_mut().zip(x) {
            let mut va = s[a];
            if let Some(xk) = xk {
                va = vaddq_u32(va, xk);
            }
            s[a] = vaddq_u32(va, s[b]);
        }
        for s in v.iter_mut() {
            s[d] = rot16(veorq_u32(s[d], s[a]));
        }
        for s in v.iter_mut() {
            s[c] = vaddq_u32(s[c], s[d]);
        }
        for s in v.iter_mut() {
            s[b] = rot12(veorq_u32(s[b], s[c]));
        }
        for (s, yk) in v.iter_mut().zip(y) {
            let mut va = s[a];
            if let Some(yk) = yk {
                va = vaddq_u32(va, yk);
            }
            s[a] = vaddq_u32(va, s[b]);
        }
        for s in v.iter_mut() {
            s[d] = rot8(veorq_u32(s[d], s[a]), r8);
        }
        for s in v.iter_mut() {
            s[c] = vaddq_u32(s[c], s[d]);
        }
        for s in v.iter_mut() {
            s[b] = rot7(veorq_u32(s[b], s[c]));
        }
    }
}

fn personalized_state(personal: &[u8; PERSONALBYTES]) -> [Word; 8] {
    let mut h = IV;
    h[0] ^= 0x0101_0020; // Unkeyed, sequential BLAKE2s-256.
    h[6] ^= u32::from_le_bytes(personal[..4].try_into().unwrap());
    h[7] ^= u32::from_le_bytes(personal[4..].try_into().unwrap());
    h.map(splat)
}

// Transpose between the words of one message and one word across messages.
#[inline(always)]
fn transpose([a, b, c, d]: [Word; BATCH_SIZE]) -> [Word; BATCH_SIZE] {
    // SAFETY: The module requires NEON, and these operations only use registers.
    unsafe {
        let ab0 = vreinterpretq_u64_u32(vtrn1q_u32(a, b));
        let ab1 = vreinterpretq_u64_u32(vtrn2q_u32(a, b));
        let cd0 = vreinterpretq_u64_u32(vtrn1q_u32(c, d));
        let cd1 = vreinterpretq_u64_u32(vtrn2q_u32(c, d));
        [
            vreinterpretq_u32_u64(vtrn1q_u64(ab0, cd0)),
            vreinterpretq_u32_u64(vtrn1q_u64(ab1, cd1)),
            vreinterpretq_u32_u64(vtrn2q_u64(ab0, cd0)),
            vreinterpretq_u32_u64(vtrn2q_u64(ab1, cd1)),
        ]
    }
}

fn write_digests(words: [Word; 8], out: &mut [Digest; BATCH_SIZE]) {
    for (i, part) in words.as_chunks::<BATCH_SIZE>().0.iter().enumerate() {
        for (digest, word) in out.iter_mut().zip(transpose(*part)) {
            // SAFETY: NEON is available and the digest has VECTOR_BYTES writable bytes here.
            unsafe {
                vst1q_u8(
                    digest.as_mut_ptr().add(i * VECTOR_BYTES),
                    vreinterpretq_u8_u32(word),
                )
            };
        }
    }
}

/// Hash eight equal-length messages padded with zeros to a block boundary.
pub(crate) fn hash_padded_8<const PADDED: usize>(
    input: &[[u8; PADDED]; BATCH_SIZE_8],
    len: usize,
    personal: &[u8; PERSONALBYTES],
    out: &mut [Digest; BATCH_SIZE_8],
) {
    assert!(len > 0 && len <= u32::MAX as usize && PADDED == len.next_multiple_of(BLOCKBYTES));
    let init = personalized_state(personal);
    let mut s0 = init;
    let mut s1 = init;
    for block in 0..PADDED / BLOCKBYTES {
        let mut m0 = [splat(0); 16];
        let mut m1 = [splat(0); 16];
        for group in 0..4 {
            let offset = block * BLOCKBYTES + group * VECTOR_BYTES;
            let t0 = transpose(core::array::from_fn(|i| {
                // SAFETY: NEON is available and the padded block has VECTOR_BYTES readable bytes.
                unsafe { vreinterpretq_u32_u8(vld1q_u8(input[i].as_ptr().add(offset))) }
            }));
            let t1 = transpose(core::array::from_fn(|i| {
                // SAFETY: NEON is available and the padded block has VECTOR_BYTES readable bytes.
                unsafe { vreinterpretq_u32_u8(vld1q_u8(input[4 + i].as_ptr().add(offset))) }
            }));
            m0[4 * group..4 * group + 4].copy_from_slice(&t0);
            m1[4 * group..4 * group + 4].copy_from_slice(&t1);
        }
        let bytes = ((block + 1) * BLOCKBYTES).min(len);
        (s0, s1) = if PADDED == BLOCKBYTES {
            compress2(&s0, &s1, &m0, &m1, bytes as u32, bytes == len)
        } else {
            compress2_loop(&s0, &s1, &m0, &m1, bytes as u32, bytes == len)
        };
    }
    write_digests(s0, (&mut out[..4]).try_into().unwrap());
    write_digests(s1, (&mut out[4..]).try_into().unwrap());
}

/// Hash eight salted messages, each formed by a 32-byte salt followed by a
/// row whose byte length is a positive multiple of 64 bytes, directly from
/// where the salts and rows lie (no intermediate copy or zero-padding buffer).
pub(crate) fn hash_salted_blocks_8(
    salts: &[[u8; OUTBYTES]; BATCH_SIZE_8],
    rows: [&[u8]; BATCH_SIZE_8],
    personal: &[u8; PERSONALBYTES],
    out: &mut [Digest; BATCH_SIZE_8],
) {
    let row_len = rows[0].len();
    assert!(
        row_len > 0
            && row_len.is_multiple_of(BLOCKBYTES)
            && row_len <= (u32::MAX as usize) - OUTBYTES
    );
    assert!(rows.iter().all(|row| row.len() == row_len));
    let init = personalized_state(personal);
    let mut s0 = init;
    let mut s1 = init;
    let mut m0 = [splat(0); 16];
    let mut m1 = [splat(0); 16];
    // Block 0: 32-byte salt followed by the first 32 bytes of each row.
    for group in 0..2 {
        let offset = group * VECTOR_BYTES;
        let t0 = transpose(core::array::from_fn(|i| {
            // SAFETY: NEON is available and each salt has 32 bytes >= offset + 16.
            unsafe { vreinterpretq_u32_u8(vld1q_u8(salts[i].as_ptr().add(offset))) }
        }));
        let t1 = transpose(core::array::from_fn(|i| {
            // SAFETY: NEON is available and each salt has 32 bytes >= offset + 16.
            unsafe { vreinterpretq_u32_u8(vld1q_u8(salts[4 + i].as_ptr().add(offset))) }
        }));
        m0[4 * group..4 * group + 4].copy_from_slice(&t0);
        m1[4 * group..4 * group + 4].copy_from_slice(&t1);
    }
    for group in 0..2 {
        let offset = group * VECTOR_BYTES;
        let t0 = transpose(core::array::from_fn(|i| {
            // SAFETY: NEON is available and each row has `row_len >= 64` bytes >= offset + 16.
            unsafe { vreinterpretq_u32_u8(vld1q_u8(rows[i].as_ptr().add(offset))) }
        }));
        let t1 = transpose(core::array::from_fn(|i| {
            // SAFETY: NEON is available and each row has `row_len >= 64` bytes >= offset + 16.
            unsafe { vreinterpretq_u32_u8(vld1q_u8(rows[4 + i].as_ptr().add(offset))) }
        }));
        m0[8 + 4 * group..8 + 4 * group + 4].copy_from_slice(&t0);
        m1[8 + 4 * group..8 + 4 * group + 4].copy_from_slice(&t1);
    }
    (s0, s1) = compress2_loop(&s0, &s1, &m0, &m1, BLOCKBYTES as u32, false);
    // Middle full blocks: row bytes [32 + b * 64 .. 32 + (b + 1) * 64].
    let mid_blocks = row_len / BLOCKBYTES - 1;
    for b in 0..mid_blocks {
        let base = OUTBYTES + b * BLOCKBYTES;
        for group in 0..4 {
            let offset = base + group * VECTOR_BYTES;
            let t0 = transpose(core::array::from_fn(|i| {
                // SAFETY: NEON is available and `offset + 16 <= row_len - 32 < row_len`.
                unsafe { vreinterpretq_u32_u8(vld1q_u8(rows[i].as_ptr().add(offset))) }
            }));
            let t1 = transpose(core::array::from_fn(|i| {
                // SAFETY: NEON is available and `offset + 16 <= row_len - 32 < row_len`.
                unsafe { vreinterpretq_u32_u8(vld1q_u8(rows[4 + i].as_ptr().add(offset))) }
            }));
            m0[4 * group..4 * group + 4].copy_from_slice(&t0);
            m1[4 * group..4 * group + 4].copy_from_slice(&t1);
        }
        let bytes = ((b + 2) * BLOCKBYTES) as u32;
        (s0, s1) = compress2_loop(&s0, &s1, &m0, &m1, bytes, false);
    }
    // Final block: trailing 32 bytes of each row followed by 32 zero bytes.
    let tail_base = row_len - OUTBYTES;
    for group in 0..2 {
        let offset = tail_base + group * VECTOR_BYTES;
        let t0 = transpose(core::array::from_fn(|i| {
            // SAFETY: NEON is available and `offset + 16 <= row_len`.
            unsafe { vreinterpretq_u32_u8(vld1q_u8(rows[i].as_ptr().add(offset))) }
        }));
        let t1 = transpose(core::array::from_fn(|i| {
            // SAFETY: NEON is available and `offset + 16 <= row_len`.
            unsafe { vreinterpretq_u32_u8(vld1q_u8(rows[4 + i].as_ptr().add(offset))) }
        }));
        m0[4 * group..4 * group + 4].copy_from_slice(&t0);
        m1[4 * group..4 * group + 4].copy_from_slice(&t1);
    }
    let zero = splat(0);
    m0[8..].fill(zero);
    m1[8..].fill(zero);
    let total_bytes = (OUTBYTES + row_len) as u32;
    (s0, s1) = compress2_loop(&s0, &s1, &m0, &m1, total_bytes, true);
    write_digests(s0, (&mut out[..4]).try_into().unwrap());
    write_digests(s1, (&mut out[4..]).try_into().unwrap());
}

/// Hash four messages of one length, a positive number of whole blocks, from
/// where they lie.
pub(crate) fn hash_blocks(
    input: [&[u8]; BATCH_SIZE],
    personal: &[u8; PERSONALBYTES],
    out: &mut [Digest; BATCH_SIZE],
) {
    let len = input[0].len();
    assert!(len > 0 && len.is_multiple_of(BLOCKBYTES) && len <= u32::MAX as usize);
    assert!(input.iter().all(|message| message.len() == len));
    let mut state = personalized_state(personal);
    for block in 0..len / BLOCKBYTES {
        let mut message = [splat(0); 16];
        for (group, dest) in message
            .as_chunks_mut::<BATCH_SIZE>()
            .0
            .iter_mut()
            .enumerate()
        {
            let offset = block * BLOCKBYTES + group * VECTOR_BYTES;
            *dest = transpose(core::array::from_fn(|i| {
                // SAFETY: NEON is available, and each message has `len` bytes,
                // which is at least `offset + VECTOR_BYTES`.
                unsafe { vreinterpretq_u32_u8(vld1q_u8(input[i].as_ptr().add(offset))) }
            }));
        }
        let bytes = (block + 1) * BLOCKBYTES;
        state = compress(&state, &message, bytes as u32, bytes == len);
    }
    write_digests(state, out);
}

/// Hash eight messages of one length, a positive number of whole blocks, from
/// where they lie.
pub(crate) fn hash_blocks_8(
    input: [&[u8]; BATCH_SIZE_8],
    personal: &[u8; PERSONALBYTES],
    out: &mut [Digest; BATCH_SIZE_8],
) {
    let len = input[0].len();
    assert!(len > 0 && len.is_multiple_of(BLOCKBYTES) && len <= u32::MAX as usize);
    assert!(input.iter().all(|message| message.len() == len));
    let init = personalized_state(personal);
    let mut s0 = init;
    let mut s1 = init;
    for block in 0..len / BLOCKBYTES {
        let mut m0 = [splat(0); 16];
        let mut m1 = [splat(0); 16];
        for group in 0..4 {
            let offset = block * BLOCKBYTES + group * VECTOR_BYTES;
            let t0 = transpose(core::array::from_fn(|i| {
                // SAFETY: NEON is available, and each message has `len` bytes,
                // which is at least `offset + VECTOR_BYTES`.
                unsafe { vreinterpretq_u32_u8(vld1q_u8(input[i].as_ptr().add(offset))) }
            }));
            let t1 = transpose(core::array::from_fn(|i| {
                // SAFETY: NEON is available, and each message has `len` bytes,
                // which is at least `offset + VECTOR_BYTES`.
                unsafe { vreinterpretq_u32_u8(vld1q_u8(input[4 + i].as_ptr().add(offset))) }
            }));
            m0[4 * group..4 * group + 4].copy_from_slice(&t0);
            m1[4 * group..4 * group + 4].copy_from_slice(&t1);
        }
        let bytes = (block + 1) * BLOCKBYTES;
        (s0, s1) = compress2_loop(&s0, &s1, &m0, &m1, bytes as u32, bytes == len);
    }
    write_digests(s0, (&mut out[..4]).try_into().unwrap());
    write_digests(s1, (&mut out[4..]).try_into().unwrap());
}

/// Expand four consecutive BLAKE2Xs output blocks from the same root.
pub(crate) fn blake2xs_four(root: &Digest, index: u32, out: &mut [Digest; BATCH_SIZE]) {
    assert!(index <= u32::MAX - (BATCH_SIZE as u32 - 1));
    // In the parameter block the digest length and leaf length are both OUTBYTES.
    // The node offset contains the block index and the unknown XOF length.
    let mut h = IV.map(splat);
    h[0] = splat(IV[0] ^ OUTBYTES as u32);
    h[1] = splat(IV[1] ^ OUTBYTES as u32);
    let indices: [u32; BATCH_SIZE] = core::array::from_fn(|i| IV[2] ^ (index + i as u32));
    // SAFETY: NEON is available and indices contains four u32 values.
    h[2] = unsafe { vld1q_u32(indices.as_ptr()) };
    h[3] = splat(IV[3] ^ u32::from(UNKNOWN_XOF_LENGTH) ^ ((OUTBYTES as u32) << 24));
    let mut message = [splat(0); 16];
    for (dst, src) in message.iter_mut().zip(root.as_chunks::<4>().0) {
        *dst = splat(u32::from_le_bytes(*src));
    }
    write_digests(compress(&h, &message, OUTBYTES as u32, true), out);
}

/// Expand eight consecutive BLAKE2Xs output blocks from the same root.
pub(crate) fn blake2xs_eight(root: &Digest, index: u32, out: &mut [Digest; BATCH_SIZE_8]) {
    assert!(index <= u32::MAX - (BATCH_SIZE_8 as u32 - 1));
    let mut h0 = IV.map(splat);
    h0[0] = splat(IV[0] ^ OUTBYTES as u32);
    h0[1] = splat(IV[1] ^ OUTBYTES as u32);
    h0[3] = splat(IV[3] ^ u32::from(UNKNOWN_XOF_LENGTH) ^ ((OUTBYTES as u32) << 24));
    let mut h1 = h0;
    let idx0: [u32; 4] = core::array::from_fn(|i| IV[2] ^ (index + i as u32));
    let idx1: [u32; 4] = core::array::from_fn(|i| IV[2] ^ (index + 4 + i as u32));
    // SAFETY: NEON is available and idx0/idx1 each contain four u32 values.
    h0[2] = unsafe { vld1q_u32(idx0.as_ptr()) };
    // SAFETY: NEON is available and idx0/idx1 each contain four u32 values.
    h1[2] = unsafe { vld1q_u32(idx1.as_ptr()) };
    let mut message = [splat(0); 16];
    for (dst, src) in message.iter_mut().zip(root.as_chunks::<4>().0) {
        *dst = splat(u32::from_le_bytes(*src));
    }
    let (o0, o1) = compress2(&h0, &h1, &message, &message, OUTBYTES as u32, true);
    write_digests(o0, (&mut out[..4]).try_into().unwrap());
    write_digests(o1, (&mut out[4..]).try_into().unwrap());
}

// Each grinding step evaluates 16 consecutive nonces (four interleaved 4-way
// NEON states). 16 divides 256, so an aligned group of 16 never carries out of
// the lowest nonce byte and `u64::MAX - 15` is an exact aligned final group.
const SEARCH_BATCH: u64 = 16;
const LAST_GROUP: u64 = u64::MAX - (SEARCH_BATCH - 1);

/// Compute word 1 of the BLAKE2s digest for 16 consecutive opening nonces.
/// `pre_v` already holds Round 0 columns 0, 2, 3 and the first half of column 1.
/// Message words `m[6..16]` are identically zero and omitted; Round 9 computes
/// only the two diagonals feeding `v[1]` and `v[9]`.
#[inline(always)]
fn opening_word1_16(
    h1: Word,
    pre_v: &[Word; 16],
    m_shared: &[Word; 6],
    m3: [Word; 4],
) -> [Word; 4] {
    let r8 = rot8_mask();
    let mut v = [*pre_v; 4];
    let g = |i: usize| -> [Option<Word>; 4] {
        match i {
            3 => [Some(m3[0]), Some(m3[1]), Some(m3[2]), Some(m3[3])],
            0..=5 => [Some(m_shared[i]); 4],
            _ => [None; 4],
        }
    };
    // Finish Round 0 column 1 (second half, y = m[3]).
    // SAFETY: the module requires the NEON target feature.
    unsafe {
        for (s, m3k) in v.iter_mut().zip(m3) {
            s[1] = vaddq_u32(vaddq_u32(s[1], s[5]), m3k);
        }
        for s in v.iter_mut() {
            s[13] = rot8(veorq_u32(s[13], s[1]), r8);
        }
        for s in v.iter_mut() {
            s[9] = vaddq_u32(s[9], s[13]);
        }
        for s in v.iter_mut() {
            s[5] = rot7(veorq_u32(s[5], s[9]));
        }
    }
    // Round 0 diagonals: SIGMA[0][8..16] = 8..15 -> all zero.
    mix4_opt(&mut v, [0, 5, 10, 15], [None; 4], [None; 4], r8);
    mix4_opt(&mut v, [1, 6, 11, 12], [None; 4], [None; 4], r8);
    mix4_opt(&mut v, [2, 7, 8, 13], [None; 4], [None; 4], r8);
    mix4_opt(&mut v, [3, 4, 9, 14], [None; 4], [None; 4], r8);
    // Rounds 1..=8 unrolled at compile time so zero message words vanish.
    macro_rules! opening_round {
        ($r:expr) => {{
            const S: [usize; 16] = SIGMA[$r];
            mix4_opt(&mut v, [0, 4, 8, 12], g(S[0]), g(S[1]), r8);
            mix4_opt(&mut v, [1, 5, 9, 13], g(S[2]), g(S[3]), r8);
            mix4_opt(&mut v, [2, 6, 10, 14], g(S[4]), g(S[5]), r8);
            mix4_opt(&mut v, [3, 7, 11, 15], g(S[6]), g(S[7]), r8);
            mix4_opt(&mut v, [0, 5, 10, 15], g(S[8]), g(S[9]), r8);
            mix4_opt(&mut v, [1, 6, 11, 12], g(S[10]), g(S[11]), r8);
            mix4_opt(&mut v, [2, 7, 8, 13], g(S[12]), g(S[13]), r8);
            mix4_opt(&mut v, [3, 4, 9, 14], g(S[14]), g(S[15]), r8);
        }};
    }
    opening_round!(1);
    opening_round!(2);
    opening_round!(3);
    opening_round!(4);
    opening_round!(5);
    opening_round!(6);
    opening_round!(7);
    opening_round!(8);
    // Round 9 columns: SIGMA[9][0..8] = [10, 2, 8, 4, 7, 6, 1, 5].
    mix4_opt(&mut v, [0, 4, 8, 12], [None; 4], [Some(m_shared[2]); 4], r8);
    mix4_opt(&mut v, [1, 5, 9, 13], [None; 4], [Some(m_shared[4]); 4], r8);
    mix4_opt(&mut v, [2, 6, 10, 14], [None; 4], [None; 4], r8);
    mix4_opt(
        &mut v,
        [3, 7, 11, 15],
        [Some(m_shared[1]); 4],
        [Some(m_shared[5]); 4],
        r8,
    );
    // Round 9 diagonals: only G5 ([1,6,11,12], x=m[9]=0, y=m[14]=0) for v[1]
    // and G7 ([3,4,9,14], x=m[13]=0, y=m[0]) for v[9] feed word 1.
    // SAFETY: the module requires the NEON target feature.
    unsafe {
        for s in v.iter_mut() {
            s[1] = vaddq_u32(s[1], s[6]);
        }
        for s in v.iter_mut() {
            s[12] = rot16(veorq_u32(s[12], s[1]));
        }
        for s in v.iter_mut() {
            s[11] = vaddq_u32(s[11], s[12]);
        }
        for s in v.iter_mut() {
            s[6] = rot12(veorq_u32(s[6], s[11]));
        }
        for s in v.iter_mut() {
            s[1] = vaddq_u32(s[1], s[6]);
        }
        for s in v.iter_mut() {
            s[3] = vaddq_u32(s[3], s[4]);
        }
        for s in v.iter_mut() {
            s[14] = rot16(veorq_u32(s[14], s[3]));
        }
        for s in v.iter_mut() {
            s[9] = vaddq_u32(s[9], s[14]);
        }
        for s in v.iter_mut() {
            s[4] = rot12(veorq_u32(s[4], s[9]));
        }
        for s in v.iter_mut() {
            s[3] = vaddq_u32(vaddq_u32(s[3], s[4]), m_shared[0]);
        }
        for s in v.iter_mut() {
            s[14] = rot8(veorq_u32(s[14], s[3]), r8);
        }
        for s in v.iter_mut() {
            s[9] = vaddq_u32(s[9], s[14]);
        }
        core::array::from_fn(|k| veorq_u32(h1, veorq_u32(v[k][1], v[k][9])))
    }
}

/// Compute word 0 of the BLAKE2s digest for 16 consecutive sumcheck nonces.
/// `pre_v` already holds Round 0 columns 0, 2, 3. Message words `m[4..16]` are
/// identically zero and omitted; Round 9 computes only G4 and G6 for `v[0]` and `v[8]`.
#[inline(always)]
fn sumcheck_word0_16(
    h0: Word,
    pre_v: &[Word; 16],
    m0: Word,
    m1: Word,
    m2: [Word; 4],
    m3: Word,
) -> [Word; 4] {
    let r8 = rot8_mask();
    let mut v = [*pre_v; 4];
    let g = |i: usize| -> [Option<Word>; 4] {
        match i {
            0 => [Some(m0); 4],
            1 => [Some(m1); 4],
            2 => [Some(m2[0]), Some(m2[1]), Some(m2[2]), Some(m2[3])],
            3 => [Some(m3); 4],
            _ => [None; 4],
        }
    };
    // Round 0 column 1 (x = m[2], y = m[3]).
    mix4_opt(&mut v, [1, 5, 9, 13], g(2), g(3), r8);
    // Round 0 diagonals: SIGMA[0][8..16] = 8..15 -> all zero.
    mix4_opt(&mut v, [0, 5, 10, 15], [None; 4], [None; 4], r8);
    mix4_opt(&mut v, [1, 6, 11, 12], [None; 4], [None; 4], r8);
    mix4_opt(&mut v, [2, 7, 8, 13], [None; 4], [None; 4], r8);
    mix4_opt(&mut v, [3, 4, 9, 14], [None; 4], [None; 4], r8);
    macro_rules! sumcheck_round {
        ($r:expr) => {{
            const S: [usize; 16] = SIGMA[$r];
            mix4_opt(&mut v, [0, 4, 8, 12], g(S[0]), g(S[1]), r8);
            mix4_opt(&mut v, [1, 5, 9, 13], g(S[2]), g(S[3]), r8);
            mix4_opt(&mut v, [2, 6, 10, 14], g(S[4]), g(S[5]), r8);
            mix4_opt(&mut v, [3, 7, 11, 15], g(S[6]), g(S[7]), r8);
            mix4_opt(&mut v, [0, 5, 10, 15], g(S[8]), g(S[9]), r8);
            mix4_opt(&mut v, [1, 6, 11, 12], g(S[10]), g(S[11]), r8);
            mix4_opt(&mut v, [2, 7, 8, 13], g(S[12]), g(S[13]), r8);
            mix4_opt(&mut v, [3, 4, 9, 14], g(S[14]), g(S[15]), r8);
        }};
    }
    sumcheck_round!(1);
    sumcheck_round!(2);
    sumcheck_round!(3);
    sumcheck_round!(4);
    sumcheck_round!(5);
    sumcheck_round!(6);
    sumcheck_round!(7);
    sumcheck_round!(8);
    // Round 9 columns: SIGMA[9][0..8] = [10, 2, 8, 4, 7, 6, 1, 5].
    mix4_opt(&mut v, [0, 4, 8, 12], [None; 4], g(2), r8);
    mix4_opt(&mut v, [1, 5, 9, 13], [None; 4], [None; 4], r8);
    mix4_opt(&mut v, [2, 6, 10, 14], [None; 4], [None; 4], r8);
    mix4_opt(&mut v, [3, 7, 11, 15], [Some(m1); 4], [None; 4], r8);
    // Round 9 diagonals: only G4 ([0,5,10,15], x=0, y=0) for v[0]
    // and G6 ([2,7,8,13], x=m[3], y=0) for v[8] feed word 0.
    // SAFETY: the module requires the NEON target feature.
    unsafe {
        for s in v.iter_mut() {
            s[0] = vaddq_u32(s[0], s[5]);
        }
        for s in v.iter_mut() {
            s[15] = rot16(veorq_u32(s[15], s[0]));
        }
        for s in v.iter_mut() {
            s[10] = vaddq_u32(s[10], s[15]);
        }
        for s in v.iter_mut() {
            s[5] = rot12(veorq_u32(s[5], s[10]));
        }
        for s in v.iter_mut() {
            s[0] = vaddq_u32(s[0], s[5]);
        }
        for s in v.iter_mut() {
            s[2] = vaddq_u32(vaddq_u32(s[2], s[7]), m3);
        }
        for s in v.iter_mut() {
            s[13] = rot16(veorq_u32(s[13], s[2]));
        }
        for s in v.iter_mut() {
            s[8] = vaddq_u32(s[8], s[13]);
        }
        for s in v.iter_mut() {
            s[7] = rot12(veorq_u32(s[7], s[8]));
        }
        for s in v.iter_mut() {
            s[2] = vaddq_u32(s[2], s[7]);
        }
        for s in v.iter_mut() {
            s[13] = rot8(veorq_u32(s[13], s[2]), r8);
        }
        for s in v.iter_mut() {
            s[8] = vaddq_u32(s[8], s[13]);
        }
        core::array::from_fn(|k| veorq_u32(h0, veorq_u32(v[k][0], v[k][8])))
    }
}

#[inline(always)]
fn first_matching_lane(words: [Word; 4], high_mask: u32, mask_vec: Word) -> Option<u64> {
    // SAFETY: the module requires the NEON target feature.
    let min = unsafe {
        let m01 = vminq_u32(vandq_u32(words[0], mask_vec), vandq_u32(words[1], mask_vec));
        let m23 = vminq_u32(vandq_u32(words[2], mask_vec), vandq_u32(words[3], mask_vec));
        vminvq_u32(vminq_u32(m01, m23))
    };
    if min != 0 {
        return None;
    }
    for (k, word) in words.into_iter().enumerate() {
        for (lane, val) in lanes(word).into_iter().enumerate() {
            if (val & high_mask) == 0 {
                return Some((k * 4 + lane) as u64);
            }
        }
    }
    unreachable!("vminvq_u32 == 0 guarantees at least one matching lane")
}

// Where a work message places its nonce, and which hash word is checked.
#[derive(Clone, Copy)]
enum Layout {
    // 79 bytes precede the nonce. Leading zeros are counted in word 1.
    Opening,
    // 72 bytes precede the nonce. Leading zeros are counted in word 0.
    Sumcheck,
}

struct Work {
    state: [Word; 8],
    block: [Word; 16],
    base_v: [Word; 16],
    layout: Layout,
}

impl Work {
    /// The work that follows `parts`, which fill the first block and start
    /// the second. The nonce completes the message.
    fn after(parts: &[&[u8]], layout: Layout) -> Self {
        let mut bytes = [0u8; 128];
        let mut dst = &mut bytes[..];
        for part in parts {
            let (out, rest) = dst.split_at_mut(part.len());
            out.copy_from_slice(part);
            dst = rest;
        }
        let words: [Word; 32] = core::array::from_fn(|i| {
            splat(u32::from_le_bytes(
                bytes[4 * i..4 * i + 4].try_into().unwrap(),
            ))
        });
        let state = compress(
            &personalized_state(PERSONAL),
            words[..16].try_into().unwrap(),
            64,
            false,
        );
        let block: [Word; 16] = words[16..].try_into().unwrap();
        let r8 = rot8_mask();
        let mut base_v = [splat(0); 16];
        base_v[..8].copy_from_slice(&state);
        base_v[8..].copy_from_slice(&IV.map(splat));
        let msg_bytes = match layout {
            Layout::Opening => 87,
            Layout::Sumcheck => 80,
        };
        base_v[12] = splat(IV[4] ^ msg_bytes);
        base_v[14] = splat(!IV[6]);
        // Precompute the nonce-independent parts of Round 0's column step.
        mix(&mut base_v, [0, 4, 8, 12], block[0], block[1], r8);
        mix(&mut base_v, [3, 7, 11, 15], splat(0), splat(0), r8);
        match layout {
            Layout::Opening => {
                // First half of column 1 (x = m[2]) does not depend on the nonce.
                // SAFETY: the module requires the NEON target feature.
                unsafe {
                    base_v[1] = vaddq_u32(vaddq_u32(base_v[1], base_v[5]), block[2]);
                    base_v[13] = rot16(veorq_u32(base_v[13], base_v[1]));
                    base_v[9] = vaddq_u32(base_v[9], base_v[13]);
                    base_v[5] = rot12(veorq_u32(base_v[5], base_v[9]));
                }
            }
            Layout::Sumcheck => {
                // Column 2 (m[4]=0, m[5]=0) does not depend on the nonce.
                mix(&mut base_v, [2, 6, 10, 14], splat(0), splat(0), r8);
            }
        }
        Self {
            state,
            block,
            base_v,
            layout,
        }
    }

    fn new(digest: &[u8; 32], bits: u32) -> Self {
        // Same length-prefixed domain, digest and difficulty as work_seed.
        const PREFIX_LEN: usize = 8 + WORK_DOMAIN.len() + 32 + 4;
        const { assert!(PREFIX_LEN == 79) }; // batch() places the nonce at this offset.
        Self::after(
            &[
                &(WORK_DOMAIN.len() as u64).to_le_bytes(),
                WORK_DOMAIN.as_bytes(),
                digest,
                &bits.to_le_bytes(),
            ],
            Layout::Opening,
        )
    }

    fn sumcheck(seed: &[u8; 32]) -> Self {
        // Same length-prefixed domain and seed as the sumcheck work.
        const PREFIX_LEN: usize = 8 + SUMCHECK_WORK_DOMAIN.len() + 32;
        const { assert!(PREFIX_LEN == 72) }; // batch() places the nonce at this offset.
        Self::after(
            &[
                &(SUMCHECK_WORK_DOMAIN.len() as u64).to_le_bytes(),
                SUMCHECK_WORK_DOMAIN.as_bytes(),
                seed,
            ],
            Layout::Sumcheck,
        )
    }

    #[cfg(test)]
    fn batch(&self, base: u64) -> [Word; 8] {
        let mut m = self.block;
        debug_assert_eq!(base % 4, 0);
        // SAFETY: NEON is enabled and the slice has four u32 lanes.
        let offsets = unsafe { vld1q_u32([0u32, 1, 2, 3].as_ptr()) };
        // Aligned groups of four never carry out of the lowest nonce byte.
        // SAFETY: the module requires the NEON target feature.
        let nonces = unsafe { vaddq_u32(splat(base as u32), offsets) };
        match self.layout {
            Layout::Opening => {
                // The nonce starts at byte 15 of the last block, spanning words 3–5.
                // SAFETY: the module requires the NEON target feature.
                m[3] = unsafe { veorq_u32(m[3], vshlq_n_u32::<24>(nonces)) };
                m[4] = splat((base >> 8) as u32);
                m[5] = splat((base >> 40) as u32);
                compress(&self.state, &m, 87, true)
            }
            Layout::Sumcheck => {
                // The nonce fills words 2 and 3 of the last block.
                m[2] = nonces;
                m[3] = splat((base >> 32) as u32);
                compress(&self.state, &m, 80, true)
            }
        }
    }

    /// The first valid nonce in the groups of 16 from `start` through
    /// `last`, both multiples of 16. A search stops early once `bound`
    /// holds a nonce below the group it has reached.
    fn search(&self, start: u64, last: u64, bits: u32, bound: Option<&AtomicU64>) -> Option<u64> {
        assert!((1..=32).contains(&bits));
        debug_assert!(start <= last);
        debug_assert_eq!(start % SEARCH_BATCH, 0);
        debug_assert_eq!(last % SEARCH_BATCH, 0);
        let high_mask = !0u32 << (32 - bits);
        let mask_vec = splat(high_mask);
        // SAFETY: NEON is enabled and each array has four u32 lanes.
        let offs: [Word; 4] = unsafe {
            [
                vld1q_u32([0u32, 1, 2, 3].as_ptr()),
                vld1q_u32([4u32, 5, 6, 7].as_ptr()),
                vld1q_u32([8u32, 9, 10, 11].as_ptr()),
                vld1q_u32([12u32, 13, 14, 15].as_ptr()),
            ]
        };
        match self.layout {
            Layout::Opening => self.search_opening(start, last, high_mask, mask_vec, offs, bound),
            Layout::Sumcheck => self.search_sumcheck(start, last, high_mask, mask_vec, offs, bound),
        }
    }

    fn search_opening(
        &self,
        start: u64,
        last: u64,
        high_mask: u32,
        mask_vec: Word,
        offs: [Word; 4],
        bound: Option<&AtomicU64>,
    ) -> Option<u64> {
        let r8 = rot8_mask();
        let h1 = self.state[1];
        let base_m3 = self.block[3];
        let mut m_shared = [
            self.block[0],
            self.block[1],
            self.block[2],
            splat(0),
            splat(0),
            splat(0),
        ];
        let mut pre_v = self.base_v;
        // `base >> 8` is at most `(1 << 56) - 1`, so `u64::MAX` always forces initial setup.
        let mut cur_hi = u64::MAX;
        let mut base = start;
        loop {
            let hi = base >> 8;
            if hi != cur_hi {
                if let Some(best) = bound
                    && base >= best.load(Ordering::Relaxed)
                {
                    return None;
                }
                cur_hi = hi;
                let m4 = splat(hi as u32);
                let m5 = splat((hi >> 32) as u32);
                m_shared[4] = m4;
                m_shared[5] = m5;
                pre_v = self.base_v;
                mix(&mut pre_v, [2, 6, 10, 14], m4, m5, r8);
            }
            let lo = splat((base & 0xff) as u32);
            // SAFETY: the module requires the NEON target feature.
            let m3 = unsafe {
                core::array::from_fn(|k| {
                    veorq_u32(base_m3, vshlq_n_u32::<24>(vaddq_u32(lo, offs[k])))
                })
            };
            let words = opening_word1_16(h1, &pre_v, &m_shared, m3);
            if let Some(lane) = first_matching_lane(words, high_mask, mask_vec) {
                return Some(base + lane);
            }
            if base == last {
                return None;
            }
            base += SEARCH_BATCH;
        }
    }

    fn search_sumcheck(
        &self,
        start: u64,
        last: u64,
        high_mask: u32,
        mask_vec: Word,
        offs: [Word; 4],
        bound: Option<&AtomicU64>,
    ) -> Option<u64> {
        let h0 = self.state[0];
        let m0 = self.block[0];
        let m1 = self.block[1];
        let mut base = start;
        let mut group = 0u32;
        loop {
            if let Some(best) = bound
                && group.is_multiple_of(16)
                && base >= best.load(Ordering::Relaxed)
            {
                return None;
            }
            let lo = splat(base as u32);
            // SAFETY: the module requires the NEON target feature.
            let m2 = unsafe { core::array::from_fn(|k| vaddq_u32(lo, offs[k])) };
            let m3 = splat((base >> 32) as u32);
            let words = sumcheck_word0_16(h0, &self.base_v, m0, m1, m2, m3);
            if let Some(lane) = first_matching_lane(words, high_mask, mask_vec) {
                return Some(base + lane);
            }
            if base == last {
                return None;
            }
            base += SEARCH_BATCH;
            group = group.wrapping_add(1);
        }
    }

    /// Split the nonces across the workers in chunks, which the workers
    /// claim in order until one starts past the smallest valid nonce found.
    /// Every chunk below that nonce has then been claimed, and the worker
    /// that claimed it searches it to its end or to a smaller valid nonce.
    fn search_across_workers(&self, bits: u32, threads: usize, chunk_size: u64) -> Option<u64> {
        debug_assert!(chunk_size >= SEARCH_BATCH && chunk_size.is_multiple_of(SEARCH_BATCH));
        let best = AtomicU64::new(u64::MAX);
        let found = AtomicBool::new(false);
        let next = AtomicU64::new(0);
        (0..threads).into_par_iter().for_each(|_| {
            loop {
                let chunk = next.fetch_add(1, Ordering::Relaxed);
                let Some(start) = chunk.checked_mul(chunk_size) else {
                    return;
                };
                if found.load(Ordering::Relaxed) && start >= best.load(Ordering::Relaxed) {
                    return;
                }
                // The last chunk can run past the final group of 16.
                let last = start
                    .saturating_add(chunk_size - SEARCH_BATCH)
                    .min(LAST_GROUP);
                if let Some(nonce) = self.search(start, last, bits, Some(&best)) {
                    best.fetch_min(nonce, Ordering::Relaxed);
                    found.store(true, Ordering::Relaxed);
                }
            }
        });
        found
            .load(Ordering::Relaxed)
            .then(|| best.load(Ordering::Relaxed))
    }
}

// Smaller searches finish before the workers could share them.
const PARALLEL_BITS: u32 = 14;

fn parallel_chunk_size(bits: u32) -> u64 {
    match bits {
        ..=16 => 512,
        17..=18 => 1_024,
        _ => 2_048,
    }
}

pub(super) fn first_nonce(digest: &[u8; 32], bits: u32) -> Option<u64> {
    // For up to 32 leading zeros in the little-endian u64, only word 1 matters.
    debug_assert!((1..=32).contains(&bits));
    let work = Work::new(digest, bits);
    let threads = crate::multicore::current_num_threads();
    if bits >= PARALLEL_BITS && threads > 1 {
        return work.search_across_workers(bits, threads, parallel_chunk_size(bits));
    }
    work.search(0, LAST_GROUP, bits, None)
}

/// The first nonce for the sumcheck work of `proof::reductions::sumcheck::grind`.
pub(crate) fn first_sumcheck_nonce(seed: &[u8; 32], bits: u32) -> Option<u64> {
    debug_assert!((1..=32).contains(&bits));
    Work::sumcheck(seed).search(0, LAST_GROUP, bits, None)
}

#[cfg(test)]
mod tests {
    use super::super::Blake2sTranscript;
    use super::*;

    #[test]
    fn all_lanes_match_the_full_library_hash_across_nonce_carries() {
        for bits in [1, 8, 12, 18, 32] {
            let digest = core::array::from_fn(|i| i as u8);
            let seed = Blake2sTranscript::work_seed(&digest, bits);
            let work = Work::new(&digest, bits);
            for base in [
                0,
                4,
                16,
                240,
                252,
                256,
                (1 << 32) - 16,
                1 << 32,
                (1 << 40) - 16,
                1 << 40,
                u64::MAX - 15,
                u64::MAX - 3,
            ] {
                let hashes = work.batch(base).map(lanes);
                for lane in 0..4 {
                    let nonce = base + lane as u64;
                    let expected = seed.clone().update(&nonce.to_le_bytes()).finalize();
                    let actual = hashes.map(|word| word[lane].to_le_bytes());
                    assert_eq!(
                        actual.as_flattened(),
                        expected.as_bytes(),
                        "nonce {nonce}, bits {bits}"
                    );
                }
            }
            // Also verify specialized 16-way word 1 matches reference across carries.
            let r8 = rot8_mask();
            let offs: [Word; 4] = unsafe {
                [
                    vld1q_u32([0u32, 1, 2, 3].as_ptr()),
                    vld1q_u32([4u32, 5, 6, 7].as_ptr()),
                    vld1q_u32([8u32, 9, 10, 11].as_ptr()),
                    vld1q_u32([12u32, 13, 14, 15].as_ptr()),
                ]
            };
            for base in [
                0,
                16,
                240,
                256,
                (1 << 32) - 16,
                1 << 32,
                (1 << 40) - 16,
                1 << 40,
                LAST_GROUP,
            ] {
                let hi = base >> 8;
                let m4 = splat(hi as u32);
                let m5 = splat((hi >> 32) as u32);
                let mut pre_v = work.base_v;
                mix(&mut pre_v, [2, 6, 10, 14], m4, m5, r8);
                let m_shared = [
                    work.block[0],
                    work.block[1],
                    work.block[2],
                    splat(0),
                    m4,
                    m5,
                ];
                let lo = splat((base & 0xff) as u32);
                let m3 = unsafe {
                    core::array::from_fn(|k| {
                        veorq_u32(work.block[3], vshlq_n_u32::<24>(vaddq_u32(lo, offs[k])))
                    })
                };
                let words = opening_word1_16(work.state[1], &pre_v, &m_shared, m3);
                for (k, word) in words.into_iter().enumerate() {
                    for (lane, actual) in lanes(word).into_iter().enumerate() {
                        let nonce = base + (k * 4 + lane) as u64;
                        let expected_hash = seed.clone().update(&nonce.to_le_bytes()).finalize();
                        let expected =
                            u32::from_le_bytes(expected_hash.as_bytes()[4..8].try_into().unwrap());
                        assert_eq!(actual, expected, "opening16 nonce {nonce}, bits {bits}");
                    }
                }
            }
        }
    }

    #[test]
    fn batched_search_returns_the_first_valid_nonce() {
        for (digest, bits) in [
            ([0; 32], 1),
            ([4; 32], 4),
            ([1; 32], 8),
            ([2; 32], 9),
            ([0; 32], 12),
            ([0xff; 32], 13),
            ([11; 32], 14),
            ([3; 32], 15),
            ([42; 32], 16),
            ([7; 32], 17),
            ([42; 32], 18),
            ([99; 32], 18),
        ] {
            let seed = Blake2sTranscript::work_seed(&digest, bits);
            let expected = (0..=u64::MAX).find(|&n| Blake2sTranscript::valid_work(&seed, n, bits));
            assert_eq!(first_nonce(&digest, bits), expected);
            let work = Work::new(&digest, bits);
            assert_eq!(work.search(0, LAST_GROUP, bits, None), expected);
            // Search across workers whatever the bits and the thread count.
            for threads in [1, 2, 3, 8] {
                assert_eq!(
                    work.search_across_workers(bits, threads, parallel_chunk_size(bits)),
                    expected
                );
            }
        }
    }

    #[test]
    fn search_covers_its_last_group_and_no_more() {
        let digest = [5; 32];
        let bits = 12;
        let work = Work::new(&digest, bits);
        let first = work.search(0, LAST_GROUP, bits, None).unwrap();
        let group = first / SEARCH_BATCH * SEARCH_BATCH;
        assert_eq!(work.search(group, group, bits, None), Some(first));
        if group > 0 {
            assert_eq!(work.search(0, group - SEARCH_BATCH, bits, None), None);
        }
        // The final group of the nonce space ends the search without overflow.
        let seed = Blake2sTranscript::work_seed(&digest, bits);
        let expected =
            (LAST_GROUP..=u64::MAX).find(|&n| Blake2sTranscript::valid_work(&seed, n, bits));
        assert_eq!(work.search(LAST_GROUP, LAST_GROUP, bits, None), expected);
    }

    #[test]
    fn sumcheck_lanes_match_the_full_library_hash_across_nonce_carries() {
        let seed = core::array::from_fn(|i| (i * 17) as u8);
        let mut hasher = crate::suite::domain(SUMCHECK_WORK_DOMAIN);
        hasher.update(&seed);
        let work = Work::sumcheck(&seed);
        for base in [0, 4, 252, 256, (1 << 32) - 4, 1 << 32, u64::MAX - 3] {
            let hashes = work.batch(base).map(lanes);
            for lane in 0..4 {
                let nonce = base + lane as u64;
                let expected = hasher.clone().update(&nonce.to_le_bytes()).finalize();
                let actual = hashes.map(|word| word[lane].to_le_bytes());
                assert_eq!(actual.as_flattened(), expected.as_bytes(), "nonce {nonce}");
            }
        }
        let offs: [Word; 4] = unsafe {
            [
                vld1q_u32([0u32, 1, 2, 3].as_ptr()),
                vld1q_u32([4u32, 5, 6, 7].as_ptr()),
                vld1q_u32([8u32, 9, 10, 11].as_ptr()),
                vld1q_u32([12u32, 13, 14, 15].as_ptr()),
            ]
        };
        for base in [0, 16, 240, 256, (1 << 32) - 16, 1 << 32, LAST_GROUP] {
            let lo = splat(base as u32);
            let m2 = unsafe { core::array::from_fn(|k| vaddq_u32(lo, offs[k])) };
            let m3 = splat((base >> 32) as u32);
            let words = sumcheck_word0_16(
                work.state[0],
                &work.base_v,
                work.block[0],
                work.block[1],
                m2,
                m3,
            );
            for (k, word) in words.into_iter().enumerate() {
                for (lane, actual) in lanes(word).into_iter().enumerate() {
                    let nonce = base + (k * 4 + lane) as u64;
                    let expected_hash = hasher.clone().update(&nonce.to_le_bytes()).finalize();
                    let expected =
                        u32::from_le_bytes(expected_hash.as_bytes()[..4].try_into().unwrap());
                    assert_eq!(actual, expected, "sumcheck16 nonce {nonce}");
                }
            }
        }
    }

    #[test]
    fn sumcheck_search_returns_the_first_valid_nonce() {
        for seed in [
            [0u8; 32],
            [0x5a; 32],
            core::array::from_fn(|i| (i * 17) as u8),
        ] {
            let mut work = crate::suite::domain(SUMCHECK_WORK_DOMAIN);
            work.update(&seed);
            let expected = (0u64..).find(|&n| {
                let digest = work.clone().update(&n.to_le_bytes()).finalize();
                u32::from_le_bytes(digest.as_bytes()[..4].try_into().unwrap()).leading_zeros() >= 10
            });
            assert_eq!(first_sumcheck_nonce(&seed, 10), expected);
        }
    }

    #[test]
    fn salted_blocks_8_matches_reference() {
        let mut params = blake2s_simd::Params::new();
        params.personal(PERSONAL);
        let salts: [[u8; 32]; 8] =
            core::array::from_fn(|i| core::array::from_fn(|j| (i * 41 + j * 7 + 3) as u8));
        for row_len in [64usize, 128, 256] {
            let rows_owned: Vec<Vec<u8>> = (0..8)
                .map(|i| (0..row_len).map(|j| (i * 59 + j * 13 + 1) as u8).collect())
                .collect();
            let rows: [&[u8]; 8] = core::array::from_fn(|i| rows_owned[i].as_slice());
            let mut out = [[0u8; 32]; 8];
            hash_salted_blocks_8(&salts, rows, PERSONAL, &mut out);
            for i in 0..8 {
                let mut state = params.to_state();
                state.update(&salts[i]);
                state.update(rows[i]);
                assert_eq!(
                    out[i],
                    *state.finalize().as_array(),
                    "row_len={row_len}, i={i}"
                );
            }
        }
    }

    #[test]
    fn eight_way_hash_and_xof_match_reference() {
        let mut params = blake2s_simd::Params::new();
        params.personal(PERSONAL);
        // 1-block (64B) and 5-block (320B) padded messages
        let in64: [[u8; 64]; 8] =
            core::array::from_fn(|i| core::array::from_fn(|j| (i * 37 + j) as u8));
        let mut out64 = [[0u8; 32]; 8];
        hash_padded_8(&in64, 64, PERSONAL, &mut out64);
        for i in 0..8 {
            assert_eq!(out64[i], *params.hash(&in64[i]).as_array());
        }
        let mut in320 = [[0u8; 320]; 8];
        let len = 295;
        for (i, msg) in in320.iter_mut().enumerate() {
            for (j, b) in msg[..len].iter_mut().enumerate() {
                *b = (i * 53 + j * 3) as u8;
            }
        }
        let mut out320 = [[0u8; 32]; 8];
        hash_padded_8(&in320, len, PERSONAL, &mut out320);
        for i in 0..8 {
            assert_eq!(out320[i], *params.hash(&in320[i][..len]).as_array());
        }
        // Whole blocks
        let refs: [&[u8]; 8] = core::array::from_fn(|i| &in320[i][..]);
        let mut out_blocks = [[0u8; 32]; 8];
        hash_blocks_8(refs, PERSONAL, &mut out_blocks);
        for i in 0..8 {
            assert_eq!(out_blocks[i], *params.hash(&in320[i]).as_array());
        }
        // BLAKE2Xs 8-way vs 4-way
        let root: Digest = core::array::from_fn(|i| (i * 19 + 7) as u8);
        for index in [0u32, 1, 1023, u32::MAX - 7] {
            let mut o8 = [[0u8; 32]; 8];
            let mut o4_lo = [[0u8; 32]; 4];
            let mut o4_hi = [[0u8; 32]; 4];
            blake2xs_eight(&root, index, &mut o8);
            blake2xs_four(&root, index, &mut o4_lo);
            blake2xs_four(&root, index + 4, &mut o4_hi);
            assert_eq!(&o8[..4], &o4_lo[..]);
            assert_eq!(&o8[4..], &o4_hi[..]);
        }
    }
}
