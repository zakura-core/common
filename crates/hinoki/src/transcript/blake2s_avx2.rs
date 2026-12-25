//! Eight independent BLAKE2s hashes per batch for the fixed opening and
//! sumcheck work messages, on x86-64 CPUs that report AVX2 at runtime.
//!
//! This is the AVX2 counterpart to `blake2s_neon.rs`. It compresses the fixed
//! first block once, then hashes eight consecutive nonces per compression.
//! Every search returns the smallest valid nonce, as the scalar search does,
//! including the search that splits the nonces across workers.
//!
//! With `experimental-hash`, Hinoki also uses AVX2 to produce BLAKE2Xs
//! output blocks and hash Merkle nodes in batches of eight.

#![allow(unsafe_code)]

use core::arch::x86_64::{
    __m256i, _mm256_add_epi32, _mm256_and_si256, _mm256_cmpeq_epi32, _mm256_loadu_si256,
    _mm256_movemask_epi8, _mm256_or_si256, _mm256_permute2x128_si256, _mm256_set1_epi32,
    _mm256_setr_epi8, _mm256_setr_epi32, _mm256_setzero_si256, _mm256_shuffle_epi8,
    _mm256_slli_epi32, _mm256_srli_epi32, _mm256_storeu_si256, _mm256_unpackhi_epi32,
    _mm256_unpackhi_epi64, _mm256_unpacklo_epi32, _mm256_unpacklo_epi64, _mm256_xor_si256,
};
use std::sync::atomic::{AtomicU64, Ordering};

use super::{SUMCHECK_WORK_DOMAIN, WORK_DOMAIN};
use crate::multicore::prelude::*;
use crate::suite::PERSONAL;

type Word = __m256i;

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

/// Scalar single-block BLAKE2s compression used once to precompute block 0.
fn compress_scalar(h: &[u32; 8], m: &[u32; 16], bytes: u32, last: bool) -> [u32; 8] {
    let mut v = [0u32; 16];
    v[..8].copy_from_slice(h);
    v[8..].copy_from_slice(&IV);
    v[12] ^= bytes;
    if last {
        v[14] = !v[14];
    }
    let g = |v: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, x: u32, y: u32| {
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
        v[d] = (v[d] ^ v[a]).rotate_right(16);
        v[c] = v[c].wrapping_add(v[d]);
        v[b] = (v[b] ^ v[c]).rotate_right(12);
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
        v[d] = (v[d] ^ v[a]).rotate_right(8);
        v[c] = v[c].wrapping_add(v[d]);
        v[b] = (v[b] ^ v[c]).rotate_right(7);
    };
    for s in SIGMA {
        g(&mut v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
        g(&mut v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
        g(&mut v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
        g(&mut v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
        g(&mut v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
        g(&mut v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
        g(&mut v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
        g(&mut v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
    }
    core::array::from_fn(|i| h[i] ^ v[i] ^ v[i + 8])
}

#[inline(always)]
unsafe fn splat(x: u32) -> Word {
    unsafe { _mm256_set1_epi32(x as i32) }
}

#[inline(always)]
unsafe fn shuf_rot16() -> Word {
    unsafe {
        _mm256_setr_epi8(
            2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 2, 3, 0, 1, 6, 7, 4, 5, 10, 11,
            8, 9, 14, 15, 12, 13,
        )
    }
}

#[inline(always)]
unsafe fn shuf_rot8() -> Word {
    unsafe {
        _mm256_setr_epi8(
            1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 1, 2, 3, 0, 5, 6, 7, 4, 9, 10,
            11, 8, 13, 14, 15, 12,
        )
    }
}

#[inline(always)]
unsafe fn mix(v: &mut [Word; 16], [a, b, c, d]: [usize; 4], x: Word, y: Word, r16: Word, r8: Word) {
    unsafe {
        v[a] = _mm256_add_epi32(_mm256_add_epi32(v[a], v[b]), x);
        v[d] = _mm256_shuffle_epi8(_mm256_xor_si256(v[d], v[a]), r16);
        v[c] = _mm256_add_epi32(v[c], v[d]);
        let t = _mm256_xor_si256(v[b], v[c]);
        v[b] = _mm256_or_si256(_mm256_srli_epi32::<12>(t), _mm256_slli_epi32::<20>(t));

        v[a] = _mm256_add_epi32(_mm256_add_epi32(v[a], v[b]), y);
        v[d] = _mm256_shuffle_epi8(_mm256_xor_si256(v[d], v[a]), r8);
        v[c] = _mm256_add_epi32(v[c], v[d]);
        let t = _mm256_xor_si256(v[b], v[c]);
        v[b] = _mm256_or_si256(_mm256_srli_epi32::<7>(t), _mm256_slli_epi32::<25>(t));
    }
}

#[inline(always)]
unsafe fn round(v: &mut [Word; 16], m: &[Word; 16], s: [usize; 16], r16: Word, r8: Word) {
    unsafe {
        mix(v, [0, 4, 8, 12], m[s[0]], m[s[1]], r16, r8);
        mix(v, [1, 5, 9, 13], m[s[2]], m[s[3]], r16, r8);
        mix(v, [2, 6, 10, 14], m[s[4]], m[s[5]], r16, r8);
        mix(v, [3, 7, 11, 15], m[s[6]], m[s[7]], r16, r8);
        mix(v, [0, 5, 10, 15], m[s[8]], m[s[9]], r16, r8);
        mix(v, [1, 6, 11, 12], m[s[10]], m[s[11]], r16, r8);
        mix(v, [2, 7, 8, 13], m[s[12]], m[s[13]], r16, r8);
        mix(v, [3, 4, 9, 14], m[s[14]], m[s[15]], r16, r8);
    }
}

#[inline(always)]
unsafe fn compress_word(
    h: &[Word; 8],
    m: &[Word; 16],
    bytes: u32,
    r16: Word,
    r8: Word,
    out_word: usize,
) -> Word {
    unsafe {
        let mut v = [
            h[0],
            h[1],
            h[2],
            h[3],
            h[4],
            h[5],
            h[6],
            h[7],
            splat(IV[0]),
            splat(IV[1]),
            splat(IV[2]),
            splat(IV[3]),
            splat(IV[4] ^ bytes),
            splat(IV[5]),
            splat(!IV[6]),
            splat(IV[7]),
        ];
        round(&mut v, m, SIGMA[0], r16, r8);
        round(&mut v, m, SIGMA[1], r16, r8);
        round(&mut v, m, SIGMA[2], r16, r8);
        round(&mut v, m, SIGMA[3], r16, r8);
        round(&mut v, m, SIGMA[4], r16, r8);
        round(&mut v, m, SIGMA[5], r16, r8);
        round(&mut v, m, SIGMA[6], r16, r8);
        round(&mut v, m, SIGMA[7], r16, r8);
        round(&mut v, m, SIGMA[8], r16, r8);
        round(&mut v, m, SIGMA[9], r16, r8);
        _mm256_xor_si256(h[out_word], _mm256_xor_si256(v[out_word], v[out_word + 8]))
    }
}

/// Precomputed first-block state and second-block template for opening work.
/// Safe to share across threads (`Copy + Send + Sync`).
#[derive(Clone, Copy)]
struct OpeningWork {
    state: [u32; 8],
    block: [u32; 16],
}

impl OpeningWork {
    fn new(digest: &[u8; 32], bits: u32) -> Self {
        let mut h = IV;
        h[0] ^= 0x0101_0020;
        h[6] ^= u32::from_le_bytes(PERSONAL[..4].try_into().unwrap());
        h[7] ^= u32::from_le_bytes(PERSONAL[4..].try_into().unwrap());

        const PREFIX_LEN: usize = 8 + WORK_DOMAIN.len() + 32 + 4;
        const { assert!(PREFIX_LEN == 79) };
        let mut bytes = [0u8; 128];
        let mut dst = &mut bytes[..];
        for part in [
            &(WORK_DOMAIN.len() as u64).to_le_bytes()[..],
            WORK_DOMAIN.as_bytes(),
            digest,
            &bits.to_le_bytes(),
        ] {
            let (out, rest) = dst.split_at_mut(part.len());
            out.copy_from_slice(part);
            dst = rest;
        }
        let words: [u32; 32] = core::array::from_fn(|i| {
            u32::from_le_bytes(bytes[4 * i..4 * i + 4].try_into().unwrap())
        });
        let state = compress_scalar(&h, words[..16].try_into().unwrap(), 64, false);
        Self {
            state,
            block: words[16..].try_into().unwrap(),
        }
    }

    /// Search aligned range `[start, end)` (`start % 8 == 0`, `end % 8 == 0`),
    /// stopping early if `bound` drops below `base`.
    #[target_feature(enable = "avx2")]
    unsafe fn search_range(
        &self,
        start: u64,
        end: u64,
        bits: u32,
        bound: Option<&AtomicU64>,
    ) -> Option<u64> {
        debug_assert!((1..=32).contains(&bits));
        debug_assert_eq!(start % 8, 0);
        debug_assert_eq!(end % 8, 0);
        unsafe {
            let h: [Word; 8] = self.state.map(|x| splat(x));
            let mut m: [Word; 16] = self.block.map(|x| splat(x));
            let base_m3 = m[3];
            let offsets = _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);
            let r16 = shuf_rot16();
            let r8 = shuf_rot8();
            let high_mask = !((1u32 << (32 - bits)) - 1);
            let mask_vec = splat(high_mask);
            let zero_vec = _mm256_setzero_si256();

            let mut base = start;
            let mut iter = 0u32;
            while base < end {
                if let Some(best) = bound
                    && (iter & 63) == 0
                    && base >= best.load(Ordering::Relaxed)
                {
                    return None;
                }
                // Nonce starts at byte 15 of block 1; since base % 8 == 0,
                // (base & 0xff) + 0..7 never carries into byte 1 (m[4]).
                let nonces_lo = _mm256_add_epi32(splat(base as u32), offsets);
                m[3] = _mm256_xor_si256(base_m3, _mm256_slli_epi32::<24>(nonces_lo));
                m[4] = splat((base >> 8) as u32);
                m[5] = splat((base >> 40) as u32);

                let word1 = compress_word(&h, &m, 87, r16, r8, 1);
                let eq_zero = _mm256_cmpeq_epi32(_mm256_and_si256(word1, mask_vec), zero_vec);
                let hit_mask = _mm256_movemask_epi8(eq_zero) as u32;
                if hit_mask != 0 {
                    let lane = (hit_mask.trailing_zeros() / 4) as u64;
                    return Some(base + lane);
                }
                match base.checked_add(8) {
                    Some(next) => base = next,
                    None => break,
                }
                iter = iter.wrapping_add(1);
            }
            None
        }
    }
}

pub(crate) fn first_nonce(digest: &[u8; 32], bits: u32, parallel: bool) -> Option<u64> {
    if !is_x86_feature_detected!("avx2") || !(1..=32).contains(&bits) {
        return None;
    }
    let work = OpeningWork::new(digest, bits);
    if parallel && bits >= 17 {
        let threads = crate::multicore::current_num_threads();
        if threads > 1 {
            return first_nonce_parallel(&work, bits, threads);
        }
    }
    // SAFETY: `is_x86_feature_detected!("avx2")` checked above.
    // Search up to `u64::MAX - 7` aligned by 8, then check final 8 nonces if needed.
    unsafe {
        if let Some(n) = work.search_range(0, u64::MAX - 7, bits, None) {
            return Some(n);
        }
        // Final aligned group `[u64::MAX - 7 ..= u64::MAX]` (8 nonces)
        search_final_group(&work, u64::MAX - 7, bits)
    }
}

#[target_feature(enable = "avx2")]
unsafe fn search_final_group(work: &OpeningWork, base: u64, bits: u32) -> Option<u64> {
    unsafe {
        let h: [Word; 8] = work.state.map(|x| splat(x));
        let mut m: [Word; 16] = work.block.map(|x| splat(x));
        let offsets = _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);
        let nonces_lo = _mm256_add_epi32(splat(base as u32), offsets);
        m[3] = _mm256_xor_si256(m[3], _mm256_slli_epi32::<24>(nonces_lo));
        m[4] = splat((base >> 8) as u32);
        m[5] = splat((base >> 40) as u32);
        let word1 = compress_word(&h, &m, 87, shuf_rot16(), shuf_rot8(), 1);
        let high_mask = !((1u32 << (32 - bits)) - 1);
        let eq_zero = _mm256_cmpeq_epi32(
            _mm256_and_si256(word1, splat(high_mask)),
            _mm256_setzero_si256(),
        );
        let hit_mask = _mm256_movemask_epi8(eq_zero) as u32;
        if hit_mask != 0 {
            let lane = (hit_mask.trailing_zeros() / 4) as u64;
            return Some(base + lane);
        }
        None
    }
}

/// Deterministic multicore search over fixed-size aligned windows: always
/// returns the exact smallest valid nonce across all threads.
fn first_nonce_parallel(work: &OpeningWork, bits: u32, threads: usize) -> Option<u64> {
    // 4,096 nonces = 512 AVX2 batches (~12-18 us/chunk): coarse enough to hide
    // Rayon dispatch, fine enough to prevent tail overshoot.
    const CHUNK: u64 = 4_096;
    let chunks_per_window = (threads as u64).max(2) * 2;
    let window_size = chunks_per_window * CHUNK;
    let mut win_start = 0u64;

    loop {
        let best = AtomicU64::new(u64::MAX);
        let remaining = (u64::MAX - 7).saturating_sub(win_start);
        if remaining == 0 {
            // SAFETY: caller verified AVX2.
            return unsafe { search_final_group(work, u64::MAX - 7, bits) };
        }
        let this_window = remaining.min(window_size);
        let num_chunks = this_window.div_ceil(CHUNK);

        (0..num_chunks).into_par_iter().for_each(|c| {
            let start = win_start + c * CHUNK;
            if start >= best.load(Ordering::Relaxed) {
                return;
            }
            let end = (start + CHUNK).min(win_start + this_window);
            // SAFETY: caller verified AVX2.
            if let Some(found) = unsafe { work.search_range(start, end, bits, Some(&best)) } {
                best.fetch_min(found, Ordering::Relaxed);
            }
        });

        let found = best.load(Ordering::Relaxed);
        if found != u64::MAX {
            return Some(found);
        }
        win_start += this_window;
    }
}

/// The first nonce for the sumcheck work of `proof::reductions::sumcheck::grind`,
/// whose leading zeros are counted in word 0.
pub(crate) fn first_sumcheck_nonce(seed: &[u8; 32], bits: u32) -> Option<u64> {
    if !is_x86_feature_detected!("avx2") || !(1..=32).contains(&bits) {
        return None;
    }
    const PREFIX_LEN: usize = 8 + SUMCHECK_WORK_DOMAIN.len() + 32;
    const { assert!(PREFIX_LEN == 72) };

    let mut h = IV;
    h[0] ^= 0x0101_0020;
    h[6] ^= u32::from_le_bytes(PERSONAL[..4].try_into().unwrap());
    h[7] ^= u32::from_le_bytes(PERSONAL[4..].try_into().unwrap());

    let mut bytes = [0u8; 128];
    let mut dst = &mut bytes[..];
    for part in [
        &(SUMCHECK_WORK_DOMAIN.len() as u64).to_le_bytes()[..],
        SUMCHECK_WORK_DOMAIN.as_bytes(),
        seed,
    ] {
        let (out, rest) = dst.split_at_mut(part.len());
        out.copy_from_slice(part);
        dst = rest;
    }
    let words: [u32; 32] =
        core::array::from_fn(|i| u32::from_le_bytes(bytes[4 * i..4 * i + 4].try_into().unwrap()));
    let state = compress_scalar(&h, words[..16].try_into().unwrap(), 64, false);
    let block: [u32; 16] = words[16..].try_into().unwrap();
    // SAFETY: `is_x86_feature_detected!("avx2")` checked above.
    unsafe { search_sumcheck_avx2(&state, &block, bits) }
}

#[target_feature(enable = "avx2")]
unsafe fn search_sumcheck_avx2(state: &[u32; 8], block: &[u32; 16], bits: u32) -> Option<u64> {
    unsafe {
        let h: [Word; 8] = state.map(|x| splat(x));
        let mut m: [Word; 16] = block.map(|x| splat(x));
        let offsets = _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);
        let r16 = shuf_rot16();
        let r8 = shuf_rot8();
        let high_mask = !((1u32 << (32 - bits)) - 1);
        let mask_vec = splat(high_mask);
        let zero_vec = _mm256_setzero_si256();

        let mut base = 0u64;
        loop {
            // Prefix is 72 bytes (64 + 8), so the 8-byte LE nonce occupies
            // m[2] (low 32 bits) and m[3] (high 32 bits) cleanly aligned!
            // Because base % 8 == 0, (base as u32) + 0..7 never carries into m[3].
            m[2] = _mm256_add_epi32(splat(base as u32), offsets);
            m[3] = splat((base >> 32) as u32);

            let word0 = compress_word(&h, &m, 80, r16, r8, 0);
            let eq_zero = _mm256_cmpeq_epi32(_mm256_and_si256(word0, mask_vec), zero_vec);
            let hit_mask = _mm256_movemask_epi8(eq_zero) as u32;
            if hit_mask != 0 {
                let lane = (hit_mask.trailing_zeros() / 4) as u64;
                return Some(base + lane);
            }
            base = base.checked_add(8)?;
        }
    }
}

#[inline(always)]
unsafe fn transpose_8x8(r: [Word; 8]) -> [Word; 8] {
    unsafe {
        let t0 = _mm256_unpacklo_epi32(r[0], r[1]);
        let t1 = _mm256_unpackhi_epi32(r[0], r[1]);
        let t2 = _mm256_unpacklo_epi32(r[2], r[3]);
        let t3 = _mm256_unpackhi_epi32(r[2], r[3]);
        let t4 = _mm256_unpacklo_epi32(r[4], r[5]);
        let t5 = _mm256_unpackhi_epi32(r[4], r[5]);
        let t6 = _mm256_unpacklo_epi32(r[6], r[7]);
        let t7 = _mm256_unpackhi_epi32(r[6], r[7]);

        let u0 = _mm256_unpacklo_epi64(t0, t2);
        let u1 = _mm256_unpackhi_epi64(t0, t2);
        let u2 = _mm256_unpacklo_epi64(t1, t3);
        let u3 = _mm256_unpackhi_epi64(t1, t3);
        let u4 = _mm256_unpacklo_epi64(t4, t6);
        let u5 = _mm256_unpackhi_epi64(t4, t6);
        let u6 = _mm256_unpacklo_epi64(t5, t7);
        let u7 = _mm256_unpackhi_epi64(t5, t7);

        [
            _mm256_permute2x128_si256::<0x20>(u0, u4),
            _mm256_permute2x128_si256::<0x20>(u1, u5),
            _mm256_permute2x128_si256::<0x20>(u2, u6),
            _mm256_permute2x128_si256::<0x20>(u3, u7),
            _mm256_permute2x128_si256::<0x31>(u0, u4),
            _mm256_permute2x128_si256::<0x31>(u1, u5),
            _mm256_permute2x128_si256::<0x31>(u2, u6),
            _mm256_permute2x128_si256::<0x31>(u3, u7),
        ]
    }
}

/// Mix function specialized for 32-byte inputs (`m[8..16] == 0`), skipping
/// vector additions whenever a compile-time message index is `>= 8`.
#[inline(always)]
unsafe fn mix_half_zero(
    v: &mut [Word; 16],
    [a, b, c, d]: [usize; 4],
    m: &[Word; 8],
    xi: usize,
    yi: usize,
    r16: Word,
    r8: Word,
) {
    unsafe {
        let ab = _mm256_add_epi32(v[a], v[b]);
        v[a] = if xi < 8 {
            _mm256_add_epi32(ab, m[xi])
        } else {
            ab
        };
        v[d] = _mm256_shuffle_epi8(_mm256_xor_si256(v[d], v[a]), r16);
        v[c] = _mm256_add_epi32(v[c], v[d]);
        let t = _mm256_xor_si256(v[b], v[c]);
        v[b] = _mm256_or_si256(_mm256_srli_epi32::<12>(t), _mm256_slli_epi32::<20>(t));

        let ab = _mm256_add_epi32(v[a], v[b]);
        v[a] = if yi < 8 {
            _mm256_add_epi32(ab, m[yi])
        } else {
            ab
        };
        v[d] = _mm256_shuffle_epi8(_mm256_xor_si256(v[d], v[a]), r8);
        v[c] = _mm256_add_epi32(v[c], v[d]);
        let t = _mm256_xor_si256(v[b], v[c]);
        v[b] = _mm256_or_si256(_mm256_srli_epi32::<7>(t), _mm256_slli_epi32::<25>(t));
    }
}

#[inline(always)]
unsafe fn round_half_zero(v: &mut [Word; 16], m: &[Word; 8], s: [usize; 16], r16: Word, r8: Word) {
    unsafe {
        mix_half_zero(v, [0, 4, 8, 12], m, s[0], s[1], r16, r8);
        mix_half_zero(v, [1, 5, 9, 13], m, s[2], s[3], r16, r8);
        mix_half_zero(v, [2, 6, 10, 14], m, s[4], s[5], r16, r8);
        mix_half_zero(v, [3, 7, 11, 15], m, s[6], s[7], r16, r8);
        mix_half_zero(v, [0, 5, 10, 15], m, s[8], s[9], r16, r8);
        mix_half_zero(v, [1, 6, 11, 12], m, s[10], s[11], r16, r8);
        mix_half_zero(v, [2, 7, 8, 13], m, s[12], s[13], r16, r8);
        mix_half_zero(v, [3, 4, 9, 14], m, s[14], s[15], r16, r8);
    }
}

/// Fill full 256-byte (8 × 32-byte block) chunks of unknown-length BLAKE2Xs
/// output starting at `start_index`, using pure VEX-256 AVX2 (zero AVX-512).
///
/// Returns the number of bytes written (always a multiple of 256, or `0` if
/// AVX2 is unavailable or `out.len() < 256`).
pub(crate) fn blake2xs_fill_avx2(root: &[u8; 32], start_index: u32, out: &mut [u8]) -> usize {
    let chunks = out.len() / 256;
    if chunks == 0 || !is_x86_feature_detected!("avx2") {
        return 0;
    }
    debug_assert!(u64::from(start_index) + (chunks as u64) * 8 <= (1u64 << 32));
    // SAFETY: `is_x86_feature_detected!("avx2")` checked above.
    unsafe { blake2xs_fill_avx2_inner(root, start_index, &mut out[..chunks * 256]) };
    chunks * 256
}

/// Generate exactly 8 consecutive 32-byte BLAKE2Xs blocks starting at
/// `start_index`. Returns `false` if AVX2 is unavailable.
pub(crate) fn blake2xs_blocks_8(root: &[u8; 32], start_index: u32, out: &mut [u8; 256]) -> bool {
    if !is_x86_feature_detected!("avx2") {
        return false;
    }
    debug_assert!(start_index <= u32::MAX - 7);
    // SAFETY: `is_x86_feature_detected!("avx2")` checked above.
    unsafe { blake2xs_fill_avx2_inner(root, start_index, out) };
    true
}

#[target_feature(enable = "avx2")]
unsafe fn blake2xs_fill_avx2_inner(root: &[u8; 32], mut index: u32, out: &mut [u8]) {
    unsafe {
        // BLAKE2Xs unknown-length output block parameter words (RFC 7693 / BLAKE2X):
        //   p[0] = 0x0000_0020 (digest_len=32, key_len=0, fanout=0, depth=0)
        //   p[1] = 0x0000_0020 (leaf_length=32)
        //   p[2] = node_offset_lo = block index (varies per lane)
        //   p[3] = 0x2000_FFFF (node_offset_hi=0xFFFF, node_depth=0, inner_len=32)
        //   p[4..8] = 0
        let h0 = splat(IV[0] ^ 0x0000_0020);
        let h1 = splat(IV[1] ^ 0x0000_0020);
        let iv2 = splat(IV[2]);
        let h3 = splat(IV[3] ^ 0x2000_FFFF);
        let h4 = splat(IV[4]);
        let h5 = splat(IV[5]);
        let h6 = splat(IV[6]);
        let h7 = splat(IV[7]);

        let iv0 = splat(IV[0]);
        let iv1 = splat(IV[1]);
        let iv3 = splat(IV[3]);
        let v12_init = splat(IV[4] ^ 32);
        let v13_init = splat(IV[5]);
        let v14_init = splat(!IV[6]);
        let v15_init = splat(IV[7]);

        let m: [Word; 8] = core::array::from_fn(|i| {
            splat(u32::from_le_bytes(
                root[4 * i..4 * i + 4].try_into().unwrap(),
            ))
        });
        let offsets = _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);
        let r16 = shuf_rot16();
        let r8 = shuf_rot8();

        for chunk in out.as_chunks_mut::<256>().0 {
            let h2 = _mm256_xor_si256(iv2, _mm256_add_epi32(splat(index), offsets));
            let mut v = [
                h0, h1, h2, h3, h4, h5, h6, h7, iv0, iv1, iv2, iv3, v12_init, v13_init, v14_init,
                v15_init,
            ];

            round_half_zero(&mut v, &m, SIGMA[0], r16, r8);
            round_half_zero(&mut v, &m, SIGMA[1], r16, r8);
            round_half_zero(&mut v, &m, SIGMA[2], r16, r8);
            round_half_zero(&mut v, &m, SIGMA[3], r16, r8);
            round_half_zero(&mut v, &m, SIGMA[4], r16, r8);
            round_half_zero(&mut v, &m, SIGMA[5], r16, r8);
            round_half_zero(&mut v, &m, SIGMA[6], r16, r8);
            round_half_zero(&mut v, &m, SIGMA[7], r16, r8);
            round_half_zero(&mut v, &m, SIGMA[8], r16, r8);
            round_half_zero(&mut v, &m, SIGMA[9], r16, r8);

            let words = [
                _mm256_xor_si256(h0, _mm256_xor_si256(v[0], v[8])),
                _mm256_xor_si256(h1, _mm256_xor_si256(v[1], v[9])),
                _mm256_xor_si256(h2, _mm256_xor_si256(v[2], v[10])),
                _mm256_xor_si256(h3, _mm256_xor_si256(v[3], v[11])),
                _mm256_xor_si256(h4, _mm256_xor_si256(v[4], v[12])),
                _mm256_xor_si256(h5, _mm256_xor_si256(v[5], v[13])),
                _mm256_xor_si256(h6, _mm256_xor_si256(v[6], v[14])),
                _mm256_xor_si256(h7, _mm256_xor_si256(v[7], v[15])),
            ];
            let lanes = transpose_8x8(words);
            let ptr = chunk.as_mut_ptr();
            for (lane, vec) in lanes.into_iter().enumerate() {
                _mm256_storeu_si256(ptr.add(lane * 32) as *mut __m256i, vec);
            }
            index = index.wrapping_add(8);
        }
    }
}

/// Hash 8 Merkle node pairs (each 64 bytes = `left || right`) with the
/// `"HinokiN1"` personalization in a single pure VEX-256 AVX2 compression.
///
/// Returns `false` if AVX2 is unavailable.
#[allow(dead_code)]
pub(crate) fn hash_nodes_8(pairs: &[[u8; 64]; 8], out: &mut [[u8; 32]; 8]) -> bool {
    if !is_x86_feature_detected!("avx2") {
        return false;
    }
    // SAFETY: `is_x86_feature_detected!("avx2")` checked above.
    unsafe { hash_nodes_batch_avx2(pairs, out) };
    true
}

/// Hash full 8-pair chunks of Merkle nodes with `"HinokiN1"` personalization
/// using pure VEX-256 AVX2. Returns the number of nodes hashed (a multiple of 8,
/// or `0` if AVX2 is unavailable or fewer than 8 pairs are provided).
#[allow(dead_code)]
pub(crate) fn hash_nodes_batch(pairs: &[[u8; 64]], out: &mut [[u8; 32]]) -> usize {
    let n = pairs.len().min(out.len()) & !7;
    if n == 0 || !is_x86_feature_detected!("avx2") {
        return 0;
    }
    // SAFETY: `is_x86_feature_detected!("avx2")` checked above.
    unsafe { hash_nodes_batch_avx2(&pairs[..n], &mut out[..n]) };
    n
}

#[target_feature(enable = "avx2")]
unsafe fn hash_nodes_batch_avx2(pairs: &[[u8; 64]], out: &mut [[u8; 32]]) {
    const NODE_PERSONAL: &[u8; 8] = b"HinokiN1";
    unsafe {
        let p6 = u32::from_le_bytes(NODE_PERSONAL[..4].try_into().unwrap());
        let p7 = u32::from_le_bytes(NODE_PERSONAL[4..].try_into().unwrap());
        let h = [
            splat(IV[0] ^ 0x0101_0020),
            splat(IV[1]),
            splat(IV[2]),
            splat(IV[3]),
            splat(IV[4]),
            splat(IV[5]),
            splat(IV[6] ^ p6),
            splat(IV[7] ^ p7),
        ];
        let iv0 = splat(IV[0]);
        let iv1 = splat(IV[1]);
        let iv2 = splat(IV[2]);
        let iv3 = splat(IV[3]);
        let v12_init = splat(IV[4] ^ 64);
        let v13_init = splat(IV[5]);
        let v14_init = splat(!IV[6]);
        let v15_init = splat(IV[7]);
        let r16 = shuf_rot16();
        let r8 = shuf_rot8();

        for (in_chunk, out_chunk) in pairs
            .as_chunks::<8>()
            .0
            .iter()
            .zip(out.as_chunks_mut::<8>().0)
        {
            let lo_rows: [Word; 8] =
                core::array::from_fn(
                    |k| _mm256_loadu_si256(in_chunk[k].as_ptr() as *const __m256i),
                );
            let hi_rows: [Word; 8] = core::array::from_fn(|k| {
                _mm256_loadu_si256(in_chunk[k].as_ptr().add(32) as *const __m256i)
            });
            let m_lo = transpose_8x8(lo_rows);
            let m_hi = transpose_8x8(hi_rows);
            let m: [Word; 16] = [
                m_lo[0], m_lo[1], m_lo[2], m_lo[3], m_lo[4], m_lo[5], m_lo[6], m_lo[7], m_hi[0],
                m_hi[1], m_hi[2], m_hi[3], m_hi[4], m_hi[5], m_hi[6], m_hi[7],
            ];

            let mut v = [
                h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], iv0, iv1, iv2, iv3, v12_init,
                v13_init, v14_init, v15_init,
            ];
            round(&mut v, &m, SIGMA[0], r16, r8);
            round(&mut v, &m, SIGMA[1], r16, r8);
            round(&mut v, &m, SIGMA[2], r16, r8);
            round(&mut v, &m, SIGMA[3], r16, r8);
            round(&mut v, &m, SIGMA[4], r16, r8);
            round(&mut v, &m, SIGMA[5], r16, r8);
            round(&mut v, &m, SIGMA[6], r16, r8);
            round(&mut v, &m, SIGMA[7], r16, r8);
            round(&mut v, &m, SIGMA[8], r16, r8);
            round(&mut v, &m, SIGMA[9], r16, r8);

            let words: [Word; 8] =
                core::array::from_fn(|w| _mm256_xor_si256(h[w], _mm256_xor_si256(v[w], v[w + 8])));
            let lanes = transpose_8x8(words);
            for (dst, vec) in out_chunk.iter_mut().zip(lanes) {
                _mm256_storeu_si256(dst.as_mut_ptr() as *mut __m256i, vec);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::Blake2sTranscript;
    use super::*;

    #[target_feature(enable = "avx2")]
    unsafe fn batch_full(work: &OpeningWork, base: u64) -> [[u32; 8]; 8] {
        unsafe {
            let h: [Word; 8] = work.state.map(|x| splat(x));
            let mut m: [Word; 16] = work.block.map(|x| splat(x));
            let offsets = _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);
            let nonces_lo = _mm256_add_epi32(splat(base as u32), offsets);
            m[3] = _mm256_xor_si256(m[3], _mm256_slli_epi32::<24>(nonces_lo));
            m[4] = splat((base >> 8) as u32);
            m[5] = splat((base >> 40) as u32);
            let r16 = shuf_rot16();
            let r8 = shuf_rot8();
            let mut v = [
                h[0],
                h[1],
                h[2],
                h[3],
                h[4],
                h[5],
                h[6],
                h[7],
                splat(IV[0]),
                splat(IV[1]),
                splat(IV[2]),
                splat(IV[3]),
                splat(IV[4] ^ 87),
                splat(IV[5]),
                splat(!IV[6]),
                splat(IV[7]),
            ];
            for &sigma in &SIGMA {
                round(&mut v, &m, sigma, r16, r8);
            }
            core::array::from_fn(|w| {
                let vec = _mm256_xor_si256(h[w], _mm256_xor_si256(v[w], v[w + 8]));
                let mut lanes = [0u32; 8];
                core::arch::x86_64::_mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, vec);
                lanes
            })
        }
    }

    #[test]
    fn all_eight_avx2_lanes_match_library_across_nonce_carries() {
        if !is_x86_feature_detected!("avx2") {
            return;
        }
        for bits in [12, 13, 17, 18, 32] {
            let digest = core::array::from_fn(|i| i as u8);
            let seed = Blake2sTranscript::work_seed(&digest, bits);
            let work = OpeningWork::new(&digest, bits);
            for base in [
                0,
                8,
                248,
                256,
                (1u64 << 32) - 8,
                1u64 << 32,
                (1u64 << 40) - 8,
                1u64 << 40,
                u64::MAX - 7,
            ] {
                let hashes = unsafe { batch_full(&work, base) };
                #[allow(clippy::needless_range_loop)]
                for lane in 0..8 {
                    let nonce = base + lane as u64;
                    let expected = seed.clone().update(&nonce.to_le_bytes()).finalize();
                    let actual: [[u8; 4]; 8] =
                        core::array::from_fn(|w| hashes[w][lane].to_le_bytes());
                    assert_eq!(
                        actual.as_flattened(),
                        expected.as_bytes(),
                        "nonce {nonce}, bits {bits}"
                    );
                }
            }
        }
    }

    #[test]
    fn avx2_and_parallel_search_return_exact_first_valid_nonce() {
        if !is_x86_feature_detected!("avx2") {
            return;
        }
        for (digest, bits) in [
            ([0u8; 32], 12),
            ([0xff; 32], 13),
            ([42; 32], 16),
            ([7; 32], 17),
            ([99; 32], 18),
        ] {
            let seed = Blake2sTranscript::work_seed(&digest, bits);
            let expected = (0..=u64::MAX).find(|&n| Blake2sTranscript::valid_work(&seed, n, bits));
            assert_eq!(
                first_nonce(&digest, bits, false),
                expected,
                "serial avx2 bits={bits}"
            );
            assert_eq!(
                first_nonce(&digest, bits, true),
                expected,
                "parallel avx2 bits={bits}"
            );
        }
    }

    #[test]
    fn sumcheck_avx2_matches_scalar_first_nonce() {
        if !is_x86_feature_detected!("avx2") {
            return;
        }
        for seed in [
            [0u8; 32],
            [0x5a; 32],
            core::array::from_fn(|i| (i * 17) as u8),
        ] {
            let mut work = crate::suite::domain(SUMCHECK_WORK_DOMAIN);
            work.update(&seed);
            let expected = (0u64..).find(|&n| {
                let d = work.clone().update(&n.to_le_bytes()).finalize();
                u32::from_le_bytes(d.as_bytes()[..4].try_into().unwrap()).leading_zeros() >= 10
            });
            assert_eq!(first_sumcheck_nonce(&seed, 10), expected);
        }
    }

    #[test]
    fn blake2xs_avx2_matches_library_across_indices() {
        if !is_x86_feature_detected!("avx2") {
            return;
        }
        let root: [u8; 32] = core::array::from_fn(|i| (i * 37 + 11) as u8);
        let unknown = (u16::MAX as u64) << 32;
        for start_index in [0u32, 1, 7, 255, 65536, u32::MAX - 7] {
            let mut out = [0u8; 256];
            assert!(blake2xs_blocks_8(&root, start_index, &mut out));
            for lane in 0..8u32 {
                let expected = blake2s_simd::Params::new()
                    .fanout(0)
                    .max_depth(0)
                    .max_leaf_length(32)
                    .node_offset(unknown | u64::from(start_index + lane))
                    .inner_hash_length(32)
                    .hash(&root);
                assert_eq!(
                    &out[lane as usize * 32..(lane as usize + 1) * 32],
                    expected.as_bytes(),
                    "start={start_index} lane={lane}"
                );
            }
        }
        let mut big = vec![0u8; 256 * 5 + 17];
        let written = blake2xs_fill_avx2(&root, 13, &mut big);
        assert_eq!(written, 256 * 5);
        for lane in 0..40u32 {
            let expected = blake2s_simd::Params::new()
                .fanout(0)
                .max_depth(0)
                .max_leaf_length(32)
                .node_offset(unknown | u64::from(13 + lane))
                .inner_hash_length(32)
                .hash(&root);
            assert_eq!(
                &big[lane as usize * 32..(lane as usize + 1) * 32],
                expected.as_bytes(),
                "multi-chunk lane={lane}"
            );
        }
    }

    #[test]
    fn hash_nodes_8_matches_library() {
        if !is_x86_feature_detected!("avx2") {
            return;
        }
        let mut params = blake2s_simd::Params::new();
        params.personal(b"HinokiN1");
        let pairs: [[u8; 64]; 8] = core::array::from_fn(|k| {
            core::array::from_fn(|i| ((k * 73 + i * 19 + 5) & 0xff) as u8)
        });
        let mut out = [[0u8; 32]; 8];
        assert!(hash_nodes_8(&pairs, &mut out));
        for k in 0..8 {
            let expected = params.hash(&pairs[k]);
            assert_eq!(&out[k], expected.as_array(), "pair {k}");
        }
        let mut batch_pairs = Vec::new();
        batch_pairs.extend_from_slice(&pairs);
        batch_pairs.extend_from_slice(&pairs);
        batch_pairs.push(pairs[0]);
        let mut batch_out = vec![[0u8; 32]; batch_pairs.len()];
        assert_eq!(hash_nodes_batch(&batch_pairs, &mut batch_out), 16);
        for k in 0..16 {
            assert_eq!(batch_out[k], out[k % 8]);
        }
    }
}
