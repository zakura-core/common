//! Four independent BLAKE3 hashes in one NEON compression.

#![allow(unsafe_code)]

use core::arch::aarch64::{
    uint32x4_t, vaddq_u32, vdupq_n_u32, veorq_u32, vgetq_lane_u32, vreinterpretq_u32_u64,
    vreinterpretq_u64_u32, vshlq_n_u32, vsriq_n_u32, vzip1q_u32, vzip1q_u64, vzip2q_u32,
    vzip2q_u64,
};

const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];
const CHUNK_START: u32 = 1;
const CHUNK_END: u32 = 2;
const ROOT: u32 = 8;
const DERIVE_KEY_CONTEXT: u32 = 32;
const DERIVE_KEY_MATERIAL: u32 = 64;
const SCHEDULE: [[usize; 16]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
];

#[inline(always)]
fn mix_half<const DL: i32, const DR: i32, const BL: i32, const BR: i32>(
    v: &mut [uint32x4_t; 16],
    [a, b, c, d]: [usize; 4],
    message: uint32x4_t,
) {
    // SAFETY: this module is compiled only with the NEON target feature.
    unsafe {
        v[a] = vaddq_u32(vaddq_u32(v[a], v[b]), message);
        let rotated_d = veorq_u32(v[d], v[a]);
        v[d] = vsriq_n_u32::<DR>(vshlq_n_u32::<DL>(rotated_d), rotated_d);
        v[c] = vaddq_u32(v[c], v[d]);
        let rotated_b = veorq_u32(v[b], v[c]);
        v[b] = vsriq_n_u32::<BR>(vshlq_n_u32::<BL>(rotated_b), rotated_b);
    }
}

#[inline(always)]
fn mix(v: &mut [uint32x4_t; 16], indices: [usize; 4], x: uint32x4_t, y: uint32x4_t) {
    mix_half::<16, 16, 20, 12>(v, indices, x);
    mix_half::<24, 8, 25, 7>(v, indices, y);
}

#[inline(always)]
fn mix_columns<const R: usize>(v: &mut [uint32x4_t; 16], m: &[uint32x4_t; 16]) {
    let s = SCHEDULE[R];
    mix(v, [0, 4, 8, 12], m[s[0]], m[s[1]]);
    mix(v, [1, 5, 9, 13], m[s[2]], m[s[3]]);
    mix(v, [2, 6, 10, 14], m[s[4]], m[s[5]]);
    mix(v, [3, 7, 11, 15], m[s[6]], m[s[7]]);
}

#[inline(always)]
fn round<const R: usize>(v: &mut [uint32x4_t; 16], m: &[uint32x4_t; 16]) {
    let s = SCHEDULE[R];
    mix_columns::<R>(v, m);
    mix(v, [0, 5, 10, 15], m[s[8]], m[s[9]]);
    mix(v, [1, 6, 11, 12], m[s[10]], m[s[11]]);
    mix(v, [2, 7, 8, 13], m[s[12]], m[s[13]]);
    mix(v, [3, 4, 9, 14], m[s[14]], m[s[15]]);
}

#[inline(always)]
fn remaining_rounds(state: &mut [uint32x4_t; 16], block: &[uint32x4_t; 16]) {
    round::<1>(state, block);
    round::<2>(state, block);
    round::<3>(state, block);
    round::<4>(state, block);
    round::<5>(state, block);
    round::<6>(state, block);
}

#[inline(always)]
fn initial_state(chaining: [uint32x4_t; 8], bytes: u32, flags: u32) -> [uint32x4_t; 16] {
    // SAFETY: the module is compiled only when NEON is enabled.
    unsafe {
        let mut state = [vdupq_n_u32(0); 16];
        state[..8].copy_from_slice(&chaining);
        for (dst, word) in state[8..12].iter_mut().zip(IV) {
            *dst = vdupq_n_u32(word);
        }
        state[14] = vdupq_n_u32(bytes);
        state[15] = vdupq_n_u32(flags);
        state
    }
}

#[inline(always)]
fn compress(
    chaining: [uint32x4_t; 8],
    block: &[uint32x4_t; 16],
    bytes: u32,
    flags: u32,
) -> [uint32x4_t; 8] {
    let mut state = initial_state(chaining, bytes, flags);
    round::<0>(&mut state, block);
    remaining_rounds(&mut state, block);
    // SAFETY: the module is compiled only when NEON is enabled.
    unsafe { std::array::from_fn(|i| veorq_u32(state[i], state[i + 8])) }
}

#[inline(always)]
fn transpose([a, b, c, d]: [uint32x4_t; 4]) -> [uint32x4_t; 4] {
    // SAFETY: the module is compiled only when NEON is enabled.
    unsafe {
        let ab_lo = vreinterpretq_u64_u32(vzip1q_u32(a, b));
        let ab_hi = vreinterpretq_u64_u32(vzip2q_u32(a, b));
        let cd_lo = vreinterpretq_u64_u32(vzip1q_u32(c, d));
        let cd_hi = vreinterpretq_u64_u32(vzip2q_u32(c, d));
        [
            vreinterpretq_u32_u64(vzip1q_u64(ab_lo, cd_lo)),
            vreinterpretq_u32_u64(vzip2q_u64(ab_lo, cd_lo)),
            vreinterpretq_u32_u64(vzip1q_u64(ab_hi, cd_hi)),
            vreinterpretq_u32_u64(vzip2q_u64(ab_hi, cd_hi)),
        ]
    }
}

pub(in crate::plonk::hinoki) struct DerivedKey([u32; 8]);

impl DerivedKey {
    /// Derive the chaining value for a context that fits in a single block.
    pub(in crate::plonk::hinoki) fn new(context: &str) -> Self {
        assert!(context.len() <= 64);
        let mut bytes = [0; 64];
        bytes[..context.len()].copy_from_slice(context.as_bytes());
        // SAFETY: the module is compiled only when NEON is enabled.
        unsafe {
            let block = std::array::from_fn(|i| {
                vdupq_n_u32(u32::from_le_bytes(
                    bytes[4 * i..4 * i + 4].try_into().unwrap(),
                ))
            });
            let cv = compress(
                IV.map(|word| vdupq_n_u32(word)),
                &block,
                context.len() as u32,
                CHUNK_START | CHUNK_END | ROOT | DERIVE_KEY_CONTEXT,
            );
            Self(cv.map(|word| vgetq_lane_u32::<0>(word)))
        }
    }

    /// Hash four equal-length inputs in derive-key mode. Each input consists
    /// of full 64-byte blocks in a single BLAKE3 chunk. `load` supplies the
    /// corresponding 16-byte word from each of the four inputs.
    pub(in crate::plonk::hinoki) fn hash_four(
        &self,
        blocks: usize,
        load: impl Fn(usize) -> [u128; 4],
    ) -> [[u8; 32]; 4] {
        self.hash_four_words(4 * blocks, load)
    }

    /// Each input consists of the same number of 16-byte words, up to one
    /// chunk. The final block is zero-padded and uses its actual byte length.
    pub(in crate::plonk::hinoki) fn hash_four_words(
        &self,
        words: usize,
        load: impl Fn(usize) -> [u128; 4],
    ) -> [[u8; 32]; 4] {
        assert!((1..=64).contains(&words));
        let blocks = words.div_ceil(4);
        // SAFETY: NEON is enabled. Each u128 and uint32x4_t contains the same
        // 16 bytes, and the target is little-endian.
        unsafe {
            let mut cv = self.0.map(|word| vdupq_n_u32(word));
            for i in 0..blocks {
                let used = (words - 4 * i).min(4);
                let lanes: [[uint32x4_t; 4]; 4] = std::array::from_fn(|j| {
                    if j < used {
                        transpose(std::mem::transmute::<[u128; 4], [uint32x4_t; 4]>(load(
                            4 * i + j,
                        )))
                    } else {
                        [vdupq_n_u32(0); 4]
                    }
                });
                let block = std::array::from_fn(|j| lanes[j / 4][j % 4]);
                let mut flags = DERIVE_KEY_MATERIAL;
                if i == 0 {
                    flags |= CHUNK_START;
                }
                if i + 1 == blocks {
                    flags |= CHUNK_END | ROOT;
                }
                cv = compress(cv, &block, (16 * used) as u32, flags);
            }
            let low = transpose(cv[..4].try_into().unwrap());
            let high = transpose(cv[4..].try_into().unwrap());
            std::array::from_fn(|i| {
                std::mem::transmute::<[uint32x4_t; 2], [u8; 32]>([low[i], high[i]])
            })
        }
    }
}
