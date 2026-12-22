//! Four independent BLAKE2s hashes per batch for the fixed opening work message.
//! Each word holds four consecutive nonce lanes in a NEON register.

#![allow(unsafe_code)]

use core::arch::aarch64::{
    uint32x4_t, vaddq_u32, vdupq_n_u32, veorq_u32, vgetq_lane_u32, vsetq_lane_u32, vshlq_n_u32,
    vsriq_n_u32,
};

use super::WORK_DOMAIN;
use crate::plonk::hinoki::suite::PERSONAL;

type Word = uint32x4_t;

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

struct Work {
    state: [Word; 8],
    block: [Word; 16],
}

impl Work {
    fn new(digest: &[u8; 32], bits: u32) -> Self {
        // Sequential, unkeyed BLAKE2s-256 with the suite personalization.
        let mut h = IV;
        h[0] ^= 0x0101_0020;
        h[6] ^= u32::from_le_bytes(PERSONAL[..4].try_into().unwrap());
        h[7] ^= u32::from_le_bytes(PERSONAL[4..].try_into().unwrap());

        // Same length-prefixed domain, digest and difficulty as work_seed.
        const PREFIX_LEN: usize = 8 + WORK_DOMAIN.len() + 32 + 4;
        const { assert!(PREFIX_LEN == 79) }; // batch() places the nonce at this offset.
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
        let words: [Word; 32] = core::array::from_fn(|i| {
            splat(u32::from_le_bytes(
                bytes[4 * i..4 * i + 4].try_into().unwrap(),
            ))
        });
        let state = compress(&h.map(splat), words[..16].try_into().unwrap(), 64, false);
        Self {
            state,
            block: words[16..].try_into().unwrap(),
        }
    }

    #[inline(always)]
    fn batch(&self, base: u64) -> [Word; 8] {
        // The nonce starts at byte 15 of the last block, spanning words 3–5.
        let mut m = self.block;
        debug_assert_eq!(base % 4, 0);
        // Aligned groups of four never carry into the second nonce byte.
        // SAFETY: NEON is enabled and each index is in 0..4.
        unsafe {
            let offsets = vsetq_lane_u32::<1>(1, splat(0));
            let offsets = vsetq_lane_u32::<2>(2, offsets);
            let offsets = vsetq_lane_u32::<3>(3, offsets);
            let nonces = vaddq_u32(splat(base as u32), offsets);
            m[3] = veorq_u32(m[3], vshlq_n_u32::<24>(nonces));
        }
        m[4] = splat((base >> 8) as u32);
        m[5] = splat((base >> 40) as u32);
        compress(&self.state, &m, 87, true)
    }
}

pub(super) fn first_nonce(digest: &[u8; 32], bits: u32) -> Option<u64> {
    debug_assert!(bits <= 32);
    let work = Work::new(digest, bits);
    let mut base = 0;
    loop {
        // For up to 32 leading zeros in the little-endian u64, only word 1 matters.
        let hashes = work.batch(base);
        if let Some(i) = lanes(hashes[1])
            .iter()
            .position(|x| x.leading_zeros() >= bits)
        {
            return Some(base + i as u64);
        }
        base = base.checked_add(4)?;
    }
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
        for (digest, bits) in [([0; 32], 12), ([0xff; 32], 13), ([42; 32], 18)] {
            let seed = Blake2sTranscript::work_seed(&digest, bits);
            let expected = (0..=u64::MAX).find(|&n| Blake2sTranscript::valid_work(&seed, n, bits));
            assert_eq!(first_nonce(&digest, bits), expected);
        }
    }
}
