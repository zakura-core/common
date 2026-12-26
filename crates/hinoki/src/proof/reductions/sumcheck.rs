//! Shared sumcheck rounds, folding, and transcript operations.

use alloc::{vec, vec::Vec};
use core::ops::{Add, Mul, Sub};

use ff::{Field, FromUniformBytes, PrimeField};
use pasta_curves::pallas::Base as Fp;

use super::super::proof_encoding::take;
#[cfg(feature = "multicore")]
use crate::multicore::prelude::*;
use crate::{
    binary_field::{self, F128},
    multicore::TheBestReduce,
    transcript::Blake2sTranscript,
};

pub(in crate::proof) const WORK_BITS: u32 = 10;

pub(in crate::proof) fn arity(len: usize) -> usize {
    len.next_power_of_two().ilog2() as usize
}

pub(in crate::proof) fn sample(transcript: &mut Blake2sTranscript) -> Fp {
    let mut bytes = [0; 64];
    transcript.fill_sampling_bytes(&mut bytes);
    Fp::from_uniform_bytes(&bytes)
}

pub(in crate::proof) fn eq_table<S: SumcheckField>(point: &[S]) -> Vec<S> {
    eq_table_len(point, 1 << point.len())
}

/// Evaluate the first `limit` entries of `eq(point, ·)` without computing or
/// allocating unused high entries past `limit`.
pub(in crate::proof) fn eq_table_len<S: SumcheckField>(point: &[S], limit: usize) -> Vec<S> {
    if limit == 0 {
        return Vec::new();
    }
    let full = 1usize << point.len();
    let limit = limit.min(full);
    let used_bits = arity(limit);
    let tail_scale = point[used_bits..]
        .iter()
        .fold(S::SC_ONE, |acc, &x| acc * (S::SC_ONE - x));
    let mut table = vec![S::SC_ZERO; limit];
    table[0] = tail_scale;
    #[cfg(feature = "multicore")]
    let threads = crate::multicore::current_num_threads();
    #[cfg(feature = "multicore")]
    let parallel = used_bits >= 11 && cfg!(feature = "experimental-circuit") && threads > 1;
    for (i, &at) in point[..used_bits].iter().enumerate() {
        let half = 1 << i;
        let hi_len = (limit - half).min(half);
        let one_minus_at = S::SC_ONE - at;
        let (lo, hi) = table.split_at_mut(half);
        let hi = &mut hi[..hi_len];
        #[cfg(feature = "multicore")]
        if parallel && half >= 1024 {
            let chunk = half.div_ceil(threads * 2).max(256);
            lo[..hi_len]
                .par_chunks_mut(chunk)
                .zip(hi.par_chunks_mut(chunk))
                .for_each(|(lo, hi)| {
                    for (l, h) in lo.iter_mut().zip(hi) {
                        *h = *l * at;
                        *l = *l - *h;
                    }
                });
            if hi_len < half {
                lo[hi_len..half].par_chunks_mut(chunk).for_each(|lo| {
                    for l in lo {
                        *l = *l * one_minus_at;
                    }
                });
            }
            continue;
        }
        for (l, h) in lo[..hi_len].iter_mut().zip(hi) {
            *h = *l * at;
            *l = *l - *h;
        }
        for l in &mut lo[hi_len..half] {
            *l = *l * one_minus_at;
        }
    }
    table
}

pub(in crate::proof) fn sample_eq(transcript: &mut Blake2sTranscript, log: usize) -> (Vec<Fp>, Fp) {
    sample_eq_len(transcript, log, 1 << log)
}

pub(in crate::proof) fn sample_eq_len(
    transcript: &mut Blake2sTranscript,
    log: usize,
    limit: usize,
) -> (Vec<Fp>, Fp) {
    let point = (0..log).map(|_| sample(transcript)).collect::<Vec<_>>();
    let low = point.first().copied().unwrap_or(Fp::ZERO);
    (eq_table_len(&point, limit), low)
}

fn work(transcript: &mut Blake2sTranscript) -> blake2s_simd::State {
    let mut seed = [0; 32];
    transcript.fill_sampling_bytes(&mut seed);
    work_from(&seed)
}

fn work_from(seed: &[u8; 32]) -> blake2s_simd::State {
    let mut work = crate::suite::domain(crate::transcript::SUMCHECK_WORK_DOMAIN);
    work.update(seed);
    work
}

fn valid_work(work: &blake2s_simd::State, nonce: u64) -> bool {
    let digest = work.clone().update(&nonce.to_le_bytes()).finalize();
    u32::from_le_bytes(digest.as_bytes()[..4].try_into().unwrap()).leading_zeros() >= WORK_BITS
}

// The batched searches hash the same message as `work` and return the same
// first nonce. The AVX2 search declines when the CPU lacks AVX2.
#[cfg(all(feature = "std", target_arch = "x86_64", target_endian = "little"))]
fn first_nonce(seed: &[u8; 32]) -> Option<u64> {
    crate::transcript::blake2s_avx2::first_sumcheck_nonce(seed, WORK_BITS)
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
fn first_nonce(seed: &[u8; 32]) -> Option<u64> {
    crate::transcript::blake2s_neon::first_sumcheck_nonce(seed, WORK_BITS)
}

#[cfg(not(any(
    all(feature = "std", target_arch = "x86_64", target_endian = "little"),
    all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little"
    )
)))]
fn first_nonce(_: &[u8; 32]) -> Option<u64> {
    None
}

pub(in crate::proof) fn grind(transcript: &mut Blake2sTranscript) -> u64 {
    let mut seed = [0; 32];
    transcript.fill_sampling_bytes(&mut seed);
    let nonce = first_nonce(&seed).unwrap_or_else(|| {
        let work = work_from(&seed);
        (0..).find(|&n| valid_work(&work, n)).unwrap()
    });
    transcript.absorb_slice(&nonce.to_le_bytes());
    nonce
}

pub(in crate::proof) fn check_work(transcript: &mut Blake2sTranscript, nonce: u64) -> Option<()> {
    if !valid_work(&work(transcript), nonce) {
        return None;
    }
    transcript.absorb_slice(&nonce.to_le_bytes());
    Some(())
}

pub(in crate::proof) trait SumcheckField:
    Copy + Send + Sync + Eq + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self>
{
    const SC_ZERO: Self;
    const SC_ONE: Self;
    type Bytes: AsRef<[u8]>;

    fn encode(self) -> Self::Bytes;
    fn decode(bytes: &mut &[u8]) -> Option<Self>;
    fn challenge(transcript: &mut Blake2sTranscript) -> Self;

    fn dot_round_slice(left: &[Self], right: &[Self]) -> [Self; 2] {
        #[cfg(feature = "multicore")]
        if cfg!(feature = "experimental-circuit") {
            let mut c0 = Self::SC_ZERO;
            let mut c2 = Self::SC_ZERO;
            for (a, b) in left.chunks(2).zip(right.chunks(2)) {
                let a1 = a.get(1).copied().unwrap_or(Self::SC_ZERO);
                let b1 = b.get(1).copied().unwrap_or(Self::SC_ZERO);
                c0 = c0 + a[0] * b[0];
                c2 = c2 + (a1 - a[0]) * (b1 - b[0]);
            }
            return [c0, c2];
        }
        #[cfg(feature = "multicore")]
        let pairs = left.par_chunks(2).zip(right.par_chunks(2));
        #[cfg(not(feature = "multicore"))]
        let pairs = left.chunks(2).zip(right.chunks(2));
        pairs
            .map(|(a, b)| {
                let a1 = a.get(1).copied().unwrap_or(Self::SC_ZERO);
                let b1 = b.get(1).copied().unwrap_or(Self::SC_ZERO);
                [a[0] * b[0], (a1 - a[0]) * (b1 - b[0])]
            })
            .the_best_reduce(|| [Self::SC_ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
    }

    #[cfg(feature = "multicore")]
    fn fold_dot_chunk_into(
        l_in: &mut [Self],
        r_in: &mut [Self],
        l_out: &mut [Self],
        r_out: &mut [Self],
        at: Self,
    ) -> [Self; 2] {
        let mut c0 = Self::SC_ZERO;
        let mut c2 = Self::SC_ZERO;
        for i in 0..l_in.len() / 4 {
            let j = 4 * i;
            let a0 = l_in[j] + at * (l_in[j + 1] - l_in[j]);
            let a1 = l_in[j + 2] + at * (l_in[j + 3] - l_in[j + 2]);
            let b0 = r_in[j] + at * (r_in[j + 1] - r_in[j]);
            let b1 = r_in[j + 2] + at * (r_in[j + 3] - r_in[j + 2]);
            l_out[2 * i] = a0;
            l_out[2 * i + 1] = a1;
            r_out[2 * i] = b0;
            r_out[2 * i + 1] = b1;
            c0 = c0 + a0 * b0;
            c2 = c2 + (a1 - a0) * (b1 - b0);
        }
        [c0, c2]
    }

    fn fold_dot_round_slice(left: &mut Vec<Self>, right: &mut Vec<Self>, at: Self) -> [Self; 2] {
        let mut constant = Self::SC_ZERO;
        let mut quadratic = Self::SC_ZERO;
        let len = left.len();
        let next = len.div_ceil(2);
        let interpolate = |a: Self, b: Self| a + at * (b - a);
        for i in 0..len / 4 {
            let j = 4 * i;
            let a0 = interpolate(left[j], left[j + 1]);
            let a1 = interpolate(left[j + 2], left[j + 3]);
            let b0 = interpolate(right[j], right[j + 1]);
            let b1 = interpolate(right[j + 2], right[j + 3]);
            left[2 * i] = a0;
            left[2 * i + 1] = a1;
            right[2 * i] = b0;
            right[2 * i + 1] = b1;
            constant = constant + a0 * b0;
            quadratic = quadratic + (a1 - a0) * (b1 - b0);
        }
        let tail = len - len % 4;
        if tail < len {
            let a0 = interpolate(
                left[tail],
                left.get(tail + 1).copied().unwrap_or(Self::SC_ZERO),
            );
            let b0 = interpolate(
                right[tail],
                right.get(tail + 1).copied().unwrap_or(Self::SC_ZERO),
            );
            let mut a1 = Self::SC_ZERO;
            let mut b1 = Self::SC_ZERO;
            if tail + 2 < len {
                a1 = interpolate(left[tail + 2], Self::SC_ZERO);
                b1 = interpolate(right[tail + 2], Self::SC_ZERO);
                left[tail / 2 + 1] = a1;
                right[tail / 2 + 1] = b1;
            }
            left[tail / 2] = a0;
            right[tail / 2] = b0;
            constant = constant + a0 * b0;
            quadratic = quadratic + (a1 - a0) * (b1 - b0);
        }
        left.truncate(next);
        right.truncate(next);
        [constant, quadratic]
    }
}

impl SumcheckField for Fp {
    const SC_ZERO: Self = Self::ZERO;
    const SC_ONE: Self = Self::ONE;
    type Bytes = [u8; 32];

    fn encode(self) -> Self::Bytes {
        self.to_repr()
    }

    fn decode(bytes: &mut &[u8]) -> Option<Self> {
        Self::from_repr(take(bytes)?).into()
    }

    fn challenge(transcript: &mut Blake2sTranscript) -> Self {
        sample(transcript)
    }
}

impl SumcheckField for F128 {
    const SC_ZERO: Self = Self::ZERO;
    const SC_ONE: Self = Self::ONE;
    type Bytes = [u8; 16];

    fn encode(self) -> Self::Bytes {
        self.to_bytes()
    }

    fn decode(bytes: &mut &[u8]) -> Option<Self> {
        Some(Self::from_bytes(take(bytes)?))
    }

    fn challenge(transcript: &mut Blake2sTranscript) -> Self {
        let mut bytes = [0; 16];
        transcript.fill_sampling_bytes(&mut bytes);
        Self::from_bytes(bytes)
    }

    fn dot_round_slice(left: &[Self], right: &[Self]) -> [Self; 2] {
        if crate::binary_field::opt_f_enabled() {
            #[cfg(feature = "multicore")]
            if !cfg!(feature = "experimental-circuit")
                && crate::multicore::current_num_threads() > 1
                && left.len() >= 4096
            {
                const CHUNK: usize = 2048;
                return left
                    .par_chunks(CHUNK)
                    .zip(right.par_chunks(CHUNK))
                    .map(|(a, b)| binary_field::sumcheck_dot_round(a, b))
                    .the_best_reduce(|| [Self::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
            }
            return binary_field::sumcheck_dot_round(left, right);
        }
        #[cfg(feature = "multicore")]
        if cfg!(feature = "experimental-circuit") {
            let mut c0 = Self::ZERO;
            let mut c2 = Self::ZERO;
            for (a, b) in left.chunks(2).zip(right.chunks(2)) {
                let a1 = a.get(1).copied().unwrap_or(Self::ZERO);
                let b1 = b.get(1).copied().unwrap_or(Self::ZERO);
                c0 += a[0] * b[0];
                c2 += (a1 - a[0]) * (b1 - b[0]);
            }
            return [c0, c2];
        }
        #[cfg(feature = "multicore")]
        let pairs = left.par_chunks(2).zip(right.par_chunks(2));
        #[cfg(not(feature = "multicore"))]
        let pairs = left.chunks(2).zip(right.chunks(2));
        pairs
            .map(|(a, b)| {
                let a1 = a.get(1).copied().unwrap_or(Self::ZERO);
                let b1 = b.get(1).copied().unwrap_or(Self::ZERO);
                [a[0] * b[0], (a1 - a[0]) * (b1 - b[0])]
            })
            .the_best_reduce(|| [Self::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
    }

    #[cfg(feature = "multicore")]
    fn fold_dot_chunk_into(
        l_in: &mut [Self],
        r_in: &mut [Self],
        l_out: &mut [Self],
        r_out: &mut [Self],
        at: Self,
    ) -> [Self; 2] {
        if crate::binary_field::opt_f_enabled() {
            let res = binary_field::fold_sumcheck_dot_round(l_in, r_in, at);
            let out_len = l_out.len();
            l_out.copy_from_slice(&l_in[..out_len]);
            r_out.copy_from_slice(&r_in[..out_len]);
            return res;
        }
        let mut c0 = Self::ZERO;
        let mut c2 = Self::ZERO;
        for i in 0..l_in.len() / 4 {
            let j = 4 * i;
            let a0 = l_in[j] + at * (l_in[j + 1] - l_in[j]);
            let a1 = l_in[j + 2] + at * (l_in[j + 3] - l_in[j + 2]);
            let b0 = r_in[j] + at * (r_in[j + 1] - r_in[j]);
            let b1 = r_in[j + 2] + at * (r_in[j + 3] - r_in[j + 2]);
            l_out[2 * i] = a0;
            l_out[2 * i + 1] = a1;
            r_out[2 * i] = b0;
            r_out[2 * i + 1] = b1;
            c0 += a0 * b0;
            c2 += (a1 - a0) * (b1 - b0);
        }
        [c0, c2]
    }

    fn fold_dot_round_slice(left: &mut Vec<Self>, right: &mut Vec<Self>, at: Self) -> [Self; 2] {
        if crate::binary_field::opt_f_enabled() {
            let next = left.len().div_ceil(2);
            let res = binary_field::fold_sumcheck_dot_round(left, right, at);
            left.truncate(next);
            right.truncate(next);
            return res;
        }
        let mut constant = Self::ZERO;
        let mut quadratic = Self::ZERO;
        let len = left.len();
        let next = len.div_ceil(2);
        let interpolate = |a: Self, b: Self| a + at * (b - a);
        for i in 0..len / 4 {
            let j = 4 * i;
            let a0 = interpolate(left[j], left[j + 1]);
            let a1 = interpolate(left[j + 2], left[j + 3]);
            let b0 = interpolate(right[j], right[j + 1]);
            let b1 = interpolate(right[j + 2], right[j + 3]);
            left[2 * i] = a0;
            left[2 * i + 1] = a1;
            right[2 * i] = b0;
            right[2 * i + 1] = b1;
            constant += a0 * b0;
            quadratic += (a1 - a0) * (b1 - b0);
        }
        let tail = len - len % 4;
        if tail < len {
            let a0 = interpolate(
                left[tail],
                left.get(tail + 1).copied().unwrap_or(Self::ZERO),
            );
            let b0 = interpolate(
                right[tail],
                right.get(tail + 1).copied().unwrap_or(Self::ZERO),
            );
            let mut a1 = Self::ZERO;
            let mut b1 = Self::ZERO;
            if tail + 2 < len {
                a1 = interpolate(left[tail + 2], Self::ZERO);
                b1 = interpolate(right[tail + 2], Self::ZERO);
                left[tail / 2 + 1] = a1;
                right[tail / 2 + 1] = b1;
            }
            left[tail / 2] = a0;
            right[tail / 2] = b0;
            constant += a0 * b0;
            quadratic += (a1 - a0) * (b1 - b0);
        }
        left.truncate(next);
        right.truncate(next);
        [constant, quadratic]
    }
}

pub(in crate::proof) fn absorb<S: SumcheckField>(transcript: &mut Blake2sTranscript, value: S) {
    transcript.absorb_slice(value.encode().as_ref());
}

#[derive(Clone, Copy)]
pub(in crate::proof) struct Round<S = Fp> {
    pub(in crate::proof) coefficients: [S; 2],
    pub(in crate::proof) nonce: u64,
}

pub(in crate::proof) fn eval_round<S: SumcheckField>(claim: S, [c0, c2]: [S; 2], at: S) -> S {
    c0 + at * (claim - c0 - c0 + c2 * (at - S::SC_ONE))
}

pub(in crate::proof) fn prove_round<S: SumcheckField>(
    coefficients: [S; 2],
    transcript: &mut Blake2sTranscript,
) -> (Round<S>, S) {
    coefficients.iter().for_each(|&x| absorb(transcript, x));
    let nonce = grind(transcript);
    (
        Round {
            coefficients,
            nonce,
        },
        S::challenge(transcript),
    )
}

pub(in crate::proof) fn fold<S: SumcheckField>(values: Vec<S>, at: S) -> Vec<S> {
    #[cfg(feature = "multicore")]
    if !cfg!(feature = "experimental-circuit") {
        return values
            .par_chunks(2)
            .map(|pair| pair[0] + at * (pair.get(1).copied().unwrap_or(S::SC_ZERO) - pair[0]))
            .collect();
    }
    #[cfg(feature = "multicore")]
    if values.len() >= 4096 && crate::multicore::current_num_threads() > 1 {
        let chunk = (values.len().div_ceil(12).max(2048) + 1) & !1;
        return values
            .par_chunks(chunk)
            .flat_map_iter(|part| {
                part.chunks(2).map(move |pair| {
                    pair[0] + at * (pair.get(1).copied().unwrap_or(S::SC_ZERO) - pair[0])
                })
            })
            .collect();
    }
    values
        .chunks(2)
        .map(|pair| pair[0] + at * (pair.get(1).copied().unwrap_or(S::SC_ZERO) - pair[0]))
        .collect()
}

pub(in crate::proof) type Sumcheck<S = Fp> = (Vec<Round<S>>, Vec<S>, [S; 2]);

pub(in crate::proof) fn dot_round<S: SumcheckField>(left: &[S], right: &[S]) -> [S; 2] {
    #[cfg(feature = "multicore")]
    if cfg!(feature = "experimental-circuit") {
        if left.len() >= 4096 && crate::multicore::current_num_threads() > 1 {
            let chunk = (left.len().div_ceil(12).max(2048) + 1) & !1;
            return left
                .par_chunks(chunk)
                .zip(right.par_chunks(chunk))
                .map(|(a_chunk, b_chunk)| S::dot_round_slice(a_chunk, b_chunk))
                .the_best_reduce(|| [S::SC_ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
        }
        return S::dot_round_slice(left, right);
    }
    S::dot_round_slice(left, right)
}

/// Fold both tables in place and accumulate the next round from each
/// resulting pair while it is still in registers.
pub(in crate::proof) fn fold_dot_round<S: SumcheckField>(
    left: &mut Vec<S>,
    right: &mut Vec<S>,
    at: S,
) -> [S; 2] {
    S::fold_dot_round_slice(left, right, at)
}

/// Fused parallel fold-and-dot using reusable ping-pong buffers, falling back
/// to serial in-place folding below the multicore threshold.
pub(in crate::proof) fn par_fold_dot_round<S: SumcheckField>(
    left: &mut Vec<S>,
    right: &mut Vec<S>,
    next_left: &mut Vec<S>,
    next_right: &mut Vec<S>,
    at: S,
) -> [S; 2] {
    #[cfg(feature = "multicore")]
    if left.len() >= 4096 && crate::multicore::current_num_threads() > 1 {
        let len = left.len();
        let next = len.div_ceil(2);
        let full_groups = len / 4;
        let full_in = full_groups * 4;
        let full_out = full_groups * 2;
        let chunk_groups = full_groups.div_ceil(12).max(512);
        let chunk_in = chunk_groups * 4;
        let chunk_out = chunk_groups * 2;
        next_left.resize(next, S::SC_ZERO);
        next_right.resize(next, S::SC_ZERO);
        let [mut constant, mut quadratic] = left[..full_in]
            .par_chunks_mut(chunk_in)
            .zip(right[..full_in].par_chunks_mut(chunk_in))
            .zip(next_left[..full_out].par_chunks_mut(chunk_out))
            .zip(next_right[..full_out].par_chunks_mut(chunk_out))
            .map(|(((l_in, r_in), l_out), r_out)| {
                S::fold_dot_chunk_into(l_in, r_in, l_out, r_out, at)
            })
            .the_best_reduce(|| [S::SC_ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
        let interpolate = |a: S, b: S| a + at * (b - a);
        let tail = full_in;
        if tail < len {
            let a0 = interpolate(
                left[tail],
                left.get(tail + 1).copied().unwrap_or(S::SC_ZERO),
            );
            let b0 = interpolate(
                right[tail],
                right.get(tail + 1).copied().unwrap_or(S::SC_ZERO),
            );
            let mut a1 = S::SC_ZERO;
            let mut b1 = S::SC_ZERO;
            if tail + 2 < len {
                a1 = interpolate(left[tail + 2], S::SC_ZERO);
                b1 = interpolate(right[tail + 2], S::SC_ZERO);
                next_left[tail / 2 + 1] = a1;
                next_right[tail / 2 + 1] = b1;
            }
            next_left[tail / 2] = a0;
            next_right[tail / 2] = b0;
            constant = constant + a0 * b0;
            quadratic = quadratic + (a1 - a0) * (b1 - b0);
        }
        std::mem::swap(left, next_left);
        std::mem::swap(right, next_right);
        return [constant, quadratic];
    }
    let _ = (next_left, next_right);
    fold_dot_round(left, right, at)
}

pub(in crate::proof) fn prove_dot_with<S: SumcheckField>(
    mut left: Vec<S>,
    mut right: Vec<S>,
    mut claim: S,
    transcript: &mut Blake2sTranscript,
    mut message: impl FnMut(usize, [S; 2]) -> [S; 2],
) -> Result<Sumcheck<S>, &'static str> {
    let mut rounds = Vec::new();
    let mut point = Vec::new();
    let serial = crate::multicore::current_num_threads() == 1;
    let use_s2 = cfg!(feature = "experimental-circuit");
    let mut next_left = Vec::new();
    let mut next_right = Vec::new();
    let mut coefficients = dot_round(&left, &right);
    while left.len() > 1 {
        let (round, at) = prove_round(message(rounds.len(), coefficients), transcript);
        claim = eval_round(claim, coefficients, at);
        if use_s2 {
            coefficients =
                par_fold_dot_round(&mut left, &mut right, &mut next_left, &mut next_right, at);
        } else if serial {
            coefficients = fold_dot_round(&mut left, &mut right, at);
        } else {
            left = fold(left, at);
            right = fold(right, at);
            coefficients = dot_round(&left, &right);
        }
        rounds.push(round);
        point.push(at);
    }
    // An empty table is all zero, as the padding of each round already assumes.
    let terminal = [&left, &right].map(|table| table.first().copied().unwrap_or(S::SC_ZERO));
    if claim != terminal[0] * terminal[1] {
        return Err("batched constraints fail");
    }
    Ok((rounds, point, terminal))
}

pub(in crate::proof) fn replay<S: SumcheckField>(
    rounds: &[Round<S>],
    log: usize,
    mut claim: S,
    transcript: &mut Blake2sTranscript,
) -> Option<(S, Vec<S>)> {
    if rounds.len() != log {
        return None;
    }
    let mut point = Vec::with_capacity(log);
    for round in rounds {
        round
            .coefficients
            .iter()
            .for_each(|&c| absorb(transcript, c));
        check_work(transcript, round.nonce)?;
        let at = S::challenge(transcript);
        claim = eval_round(claim, round.coefficients, at);
        point.push(at);
    }
    Some((claim, point))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fused_fold_matches_separate_sumcheck_passes() {
        for len in 2..17 {
            let left: Vec<_> = (1..=len).map(|i| Fp::from(i * 43 + 17)).collect();
            let right: Vec<_> = (1..=len).map(|i| Fp::from(i * 331 + 73)).collect();
            let x = Fp::from(53);
            let (mut a, mut b) = (left.clone(), right.clone());
            let coefficients = fold_dot_round(&mut a, &mut b, x);
            assert_eq!(a, fold(left, x));
            assert_eq!(b, fold(right, x));
            assert_eq!(coefficients, dot_round(&a, &b));
        }
    }

    #[test]
    fn dot_sumcheck_accepts_only_a_zero_claim_for_empty_tables() {
        let prove = |claim| {
            let mut transcript = Blake2sTranscript::with_domain("empty dot sumcheck test");
            prove_dot_with(vec![], vec![], claim, &mut transcript, |_, message| message)
        };
        let (rounds, point, terminal) = prove(Fp::ZERO).unwrap();
        assert!(rounds.is_empty() && point.is_empty());
        assert_eq!(terminal, [Fp::ZERO; 2]);
        assert!(prove(Fp::ONE).is_err());
    }

    #[test]
    fn par_fold_dot_round_matches_serial_across_boundaries() {
        for len in [4096usize, 4097, 4098, 4099, 6144, 6147, 8192, 8195] {
            let left: Vec<_> = (1..=len as u64).map(|i| Fp::from(i * 43 + 17)).collect();
            let right: Vec<_> = (1..=len as u64).map(|i| Fp::from(i * 331 + 73)).collect();
            let x = Fp::from(53);
            let (mut a1, mut b1) = (left.clone(), right.clone());
            let expected = fold_dot_round(&mut a1, &mut b1, x);
            let (mut a2, mut b2) = (left, right);
            let (mut na, mut nb) = (Vec::new(), Vec::new());
            let got = par_fold_dot_round(&mut a2, &mut b2, &mut na, &mut nb, x);
            assert_eq!(got, expected, "len={len}");
            assert_eq!(a2, a1, "left len={len}");
            assert_eq!(b2, b1, "right len={len}");
        }
    }

    #[test]
    fn eq_table_len_matches_full_eq_table() {
        let point: Vec<Fp> = (0..13).map(|i| Fp::from((i * 97 + 19) as u64)).collect();
        let full = eq_table(&point);
        for limit in [
            0, 1, 2, 3, 4, 7, 8, 9, 1023, 1024, 1025, 4095, 4096, 5120, 8191, 8192,
        ] {
            let got = eq_table_len(&point, limit);
            assert_eq!(got, full[..limit], "limit={limit}");
        }
        assert_eq!(eq_table_len::<Fp>(&[], 0), Vec::<Fp>::new());
        assert_eq!(eq_table_len::<Fp>(&[], 1), vec![Fp::ONE]);
    }
}
