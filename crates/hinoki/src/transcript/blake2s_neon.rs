//! Four independent BLAKE2s hashes per NEON batch. Each vector holds the
//! corresponding word of four messages.
//!
//! Every search returns the smallest valid nonce, as the scalar search does,
//! including the search that splits the nonces across workers.

#![allow(unsafe_code)]

use blake2s_simd::{BLOCKBYTES, OUTBYTES, PERSONALBYTES};
use core::arch::aarch64::{
    uint32x4_t, vaddq_u32, vdupq_n_u32, veorq_u32, vgetq_lane_u32, vld1q_u8, vld1q_u32,
    vreinterpretq_u8_u32, vreinterpretq_u32_u8, vreinterpretq_u32_u64, vreinterpretq_u64_u32,
    vsetq_lane_u32, vshlq_n_u32, vsriq_n_u32, vst1q_u8, vtrn1q_u32, vtrn1q_u64, vtrn2q_u32,
    vtrn2q_u64,
};
use core::sync::atomic::{AtomicU64, Ordering};

use super::{SUMCHECK_WORK_DOMAIN, WORK_DOMAIN};
use crate::multicore::prelude::*;
use crate::suite::{PERSONAL, UNKNOWN_XOF_LENGTH};

type Word = uint32x4_t;
type Digest = [u8; OUTBYTES];

pub(crate) const BATCH_SIZE: usize = 4;
const VECTOR_BYTES: usize = size_of::<Word>();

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
fn mix(v: &mut [Word; 16], [a, b, c, d]: [usize; 4], x: Word, y: Word) {
    // SAFETY: the module requires the NEON target feature.
    unsafe {
        v[a] = vaddq_u32(vaddq_u32(v[a], v[b]), x);
        let t = veorq_u32(v[d], v[a]);
        v[d] = vsriq_n_u32::<16>(vshlq_n_u32::<16>(t), t);
        v[c] = vaddq_u32(v[c], v[d]);
        let t = veorq_u32(v[b], v[c]);
        v[b] = vsriq_n_u32::<12>(vshlq_n_u32::<20>(t), t);
        v[a] = vaddq_u32(vaddq_u32(v[a], v[b]), y);
        let t = veorq_u32(v[d], v[a]);
        v[d] = vsriq_n_u32::<8>(vshlq_n_u32::<24>(t), t);
        v[c] = vaddq_u32(v[c], v[d]);
        let t = veorq_u32(v[b], v[c]);
        v[b] = vsriq_n_u32::<7>(vshlq_n_u32::<25>(t), t);
    }
}

#[inline(always)]
fn round(v: &mut [Word; 16], m: &[Word; 16], s: [usize; 16]) {
    mix(v, [0, 4, 8, 12], m[s[0]], m[s[1]]);
    mix(v, [1, 5, 9, 13], m[s[2]], m[s[3]]);
    mix(v, [2, 6, 10, 14], m[s[4]], m[s[5]]);
    mix(v, [3, 7, 11, 15], m[s[6]], m[s[7]]);
    mix(v, [0, 5, 10, 15], m[s[8]], m[s[9]]);
    mix(v, [1, 6, 11, 12], m[s[10]], m[s[11]]);
    mix(v, [2, 7, 8, 13], m[s[12]], m[s[13]]);
    mix(v, [3, 4, 9, 14], m[s[14]], m[s[15]]);
}

#[inline(always)]
fn compress(h: &[Word; 8], m: &[Word; 16], bytes: u32, last: bool) -> [Word; 8] {
    let mut v = [splat(0); 16];
    v[..8].copy_from_slice(h);
    v[8..].copy_from_slice(&IV.map(splat));
    v[12] = splat(IV[4] ^ bytes);
    if last {
        v[14] = splat(!IV[6]);
    }
    // Keep the word indices constant across all ten rounds.
    round(&mut v, m, SIGMA[0]);
    round(&mut v, m, SIGMA[1]);
    round(&mut v, m, SIGMA[2]);
    round(&mut v, m, SIGMA[3]);
    round(&mut v, m, SIGMA[4]);
    round(&mut v, m, SIGMA[5]);
    round(&mut v, m, SIGMA[6]);
    round(&mut v, m, SIGMA[7]);
    round(&mut v, m, SIGMA[8]);
    round(&mut v, m, SIGMA[9]);
    // SAFETY: the module requires the NEON target feature.
    core::array::from_fn(|i| unsafe { veorq_u32(h[i], veorq_u32(v[i], v[i + 8])) })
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

/// Hash four equal-length messages padded with zeros to a block boundary.
pub(crate) fn hash_padded<const PADDED: usize>(
    input: &[[u8; PADDED]; BATCH_SIZE],
    len: usize,
    personal: &[u8; PERSONALBYTES],
    out: &mut [Digest; BATCH_SIZE],
) {
    assert!(len > 0 && PADDED == len.next_multiple_of(BLOCKBYTES));
    let mut state = personalized_state(personal);
    for block in 0..PADDED / BLOCKBYTES {
        let mut message = [splat(0); 16];
        for (group, dest) in message
            .as_chunks_mut::<BATCH_SIZE>()
            .0
            .iter_mut()
            .enumerate()
        {
            let offset = block * BLOCKBYTES + group * VECTOR_BYTES;
            *dest = transpose(core::array::from_fn(|i| {
                // SAFETY: NEON is available and the padded block has VECTOR_BYTES readable bytes.
                unsafe { vreinterpretq_u32_u8(vld1q_u8(input[i].as_ptr().add(offset))) }
            }));
        }
        let bytes = ((block + 1) * BLOCKBYTES).min(len);
        state = compress(&state, &message, bytes as u32, bytes == len);
    }
    write_digests(state, out);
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

/// Expand four consecutive BLAKE2Xs output blocks from the same root.
pub(crate) fn blake2xs_four(root: &Digest, index: u32, out: &mut [Digest; BATCH_SIZE]) {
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
        Self {
            state,
            block: words[16..].try_into().unwrap(),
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

    #[inline(always)]
    fn batch(&self, base: u64) -> [Word; 8] {
        let mut m = self.block;
        debug_assert_eq!(base % 4, 0);
        // SAFETY: NEON is enabled and each index is in 0..4.
        let offsets = unsafe {
            let offsets = vsetq_lane_u32::<1>(1, splat(0));
            let offsets = vsetq_lane_u32::<2>(2, offsets);
            vsetq_lane_u32::<3>(3, offsets)
        };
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

    /// The first valid nonce in the groups of four from `start` through
    /// `last`, both multiples of four. A search stops early once `bound`
    /// holds a nonce below the group it has reached.
    fn search(&self, start: u64, last: u64, bits: u32, bound: Option<&AtomicU64>) -> Option<u64> {
        debug_assert!((1..=32).contains(&bits));
        let word = match self.layout {
            Layout::Opening => 1,
            Layout::Sumcheck => 0,
        };
        let mut base = start;
        let mut group = 0u32;
        loop {
            if let Some(best) = bound
                && group.is_multiple_of(64)
                && base >= best.load(Ordering::Relaxed)
            {
                return None;
            }
            let hash = lanes(self.batch(base)[word]);
            if let Some(i) = hash.iter().position(|x| x.leading_zeros() >= bits) {
                return Some(base + i as u64);
            }
            if base == last {
                return None;
            }
            base += 4;
            group = group.wrapping_add(1);
        }
    }

    /// Split the nonces across the workers in chunks, which the workers
    /// claim in order until one starts past the smallest valid nonce found.
    /// Every chunk below that nonce has then been claimed, and the worker
    /// that claimed it searches it to its end or to a smaller valid nonce.
    fn search_across_workers(&self, bits: u32, threads: usize) -> Option<u64> {
        // A chunk of 4,096 nonces outlasts the cost of claiming it and bounds
        // what each worker searches past the first valid nonce.
        const CHUNK: u64 = 4_096;
        let best = AtomicU64::new(u64::MAX);
        let next = AtomicU64::new(0);
        (0..threads).into_par_iter().for_each(|_| {
            loop {
                let chunk = next.fetch_add(1, Ordering::Relaxed);
                let Some(start) = chunk.checked_mul(CHUNK) else {
                    return;
                };
                if start >= best.load(Ordering::Relaxed) {
                    return;
                }
                // The last chunk can run past the final group of four.
                let last = start.saturating_add(CHUNK - 4).min(LAST_GROUP);
                if let Some(found) = self.search(start, last, bits, Some(&best)) {
                    best.fetch_min(found, Ordering::Relaxed);
                }
            }
        });
        match best.load(Ordering::Relaxed) {
            u64::MAX => None,
            found => Some(found),
        }
    }
}

// The final aligned group of four nonces.
const LAST_GROUP: u64 = u64::MAX - 3;

// Smaller searches finish before the workers could share them.
const PARALLEL_BITS: u32 = 17;

pub(super) fn first_nonce(digest: &[u8; 32], bits: u32) -> Option<u64> {
    // For up to 32 leading zeros in the little-endian u64, only word 1 matters.
    debug_assert!((1..=32).contains(&bits));
    let work = Work::new(digest, bits);
    let threads = crate::multicore::current_num_threads();
    if bits >= PARALLEL_BITS && threads > 1 {
        return work.search_across_workers(bits, threads);
    }
    work.search(0, LAST_GROUP, bits, None)
}

/// The first nonce for the sumcheck work of `proof::reductions::sumcheck::grind`.
pub(crate) fn first_sumcheck_nonce(seed: &[u8; 32], bits: u32) -> Option<u64> {
    Work::sumcheck(seed).search(0, LAST_GROUP, bits, None)
}

#[cfg(test)]
mod tests {
    use super::super::Blake2sTranscript;
    use super::*;

    #[test]
    fn all_lanes_match_the_full_library_hash_across_nonce_carries() {
        for bits in [12, 18, 32] {
            let digest = core::array::from_fn(|i| i as u8);
            let seed = Blake2sTranscript::work_seed(&digest, bits);
            let work = Work::new(&digest, bits);
            for base in [
                0,
                4,
                252,
                256,
                (1 << 32) - 4,
                1 << 32,
                (1 << 40) - 4,
                1 << 40,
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
        }
    }

    #[test]
    fn batched_search_returns_the_first_valid_nonce() {
        for (digest, bits) in [
            ([0; 32], 12),
            ([0xff; 32], 13),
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
                assert_eq!(work.search_across_workers(bits, threads), expected);
            }
        }
    }

    #[test]
    fn search_covers_its_last_group_and_no_more() {
        let digest = [5; 32];
        let bits = 12;
        let work = Work::new(&digest, bits);
        let first = work.search(0, LAST_GROUP, bits, None).unwrap();
        let group = first / 4 * 4;
        assert_eq!(work.search(group, group, bits, None), Some(first));
        if group > 0 {
            assert_eq!(work.search(0, group - 4, bits, None), None);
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
}
