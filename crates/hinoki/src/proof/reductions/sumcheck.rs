//! Shared sumcheck rounds, folding, and transcript operations.

use alloc::{vec, vec::Vec};
use core::ops::{Add, Mul, Sub};

use ff::{Field, FromUniformBytes, PrimeField};
use pasta_curves::pallas::Base as Fp;

use super::super::proof_encoding::take;
#[cfg(feature = "verifier-fingerprint")]
use crate::fingerprint::capture;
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
    let mut table = vec![S::SC_ZERO; 1 << point.len()];
    table[0] = S::SC_ONE;
    for (i, &at) in point.iter().enumerate() {
        let half = 1 << i;
        let (lo, hi) = table[..2 * half].split_at_mut(half);
        for (l, h) in lo.iter_mut().zip(hi) {
            *h = *l * at;
            *l = *l - *h;
        }
    }
    table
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

// The batched searches hash the same message as `work_from` and return the same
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
    let nonce = transcript.time_nonce_search(|| {
        first_nonce(&seed).unwrap_or_else(|| {
            let work = work_from(&seed);
            (0..).find(|&n| valid_work(&work, n)).unwrap()
        })
    });
    transcript.absorb_slice(&nonce.to_le_bytes());
    nonce
}

pub(in crate::proof) fn check_work(transcript: &mut Blake2sTranscript, nonce: u64) -> Option<()> {
    #[cfg(feature = "verifier-fingerprint")]
    let _event = capture::circuit_work_begin();
    let mut seed = [0; 32];
    transcript.fill_sampling_bytes(&mut seed);
    let work = work_from(&seed);
    let accepted = valid_work(&work, nonce);
    #[cfg(feature = "verifier-fingerprint")]
    capture::circuit_work(
        transcript.capture_handle(),
        &seed,
        nonce,
        || {
            *work
                .clone()
                .update(&nonce.to_le_bytes())
                .finalize()
                .as_array()
        },
        accepted,
    );
    accepted.then(|| transcript.absorb_slice(&nonce.to_le_bytes()))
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
        scalar_dot_round(left, right)
    }

    fn fold_dot_round_slice(left: &mut Vec<Self>, right: &mut Vec<Self>, at: Self) -> [Self; 2] {
        scalar_fold_dot_round(left, right, at)
    }

    /// Fold a worker's share into separate buffers and evaluate its next round.
    fn fold_dot_chunk_into(
        left: &[Self],
        right: &[Self],
        folded_left: &mut [Self],
        folded_right: &mut [Self],
        at: Self,
    ) -> [Self; 2] {
        for (input, output) in [(left, &mut *folded_left), (right, &mut *folded_right)] {
            for (i, value) in output.iter_mut().enumerate() {
                let low = input[2 * i];
                let high = input.get(2 * i + 1).copied().unwrap_or(Self::SC_ZERO);
                *value = low + at * (high - low);
            }
        }
        Self::dot_sums(folded_left, folded_right)
    }

    fn fold_slice(values: Vec<Self>, at: Self) -> Vec<Self> {
        #[cfg(feature = "multicore")]
        let pairs = values.par_chunks(2);
        #[cfg(not(feature = "multicore"))]
        let pairs = values.chunks(2);
        pairs
            .map(|pair| pair[0] + at * (pair.get(1).copied().unwrap_or(Self::SC_ZERO) - pair[0]))
            .collect()
    }

    /// The two coefficients of a round over one worker's share of the tables.
    fn dot_sums(left: &[Self], right: &[Self]) -> [Self; 2] {
        let mut sums = [Self::SC_ZERO; 2];
        for (a, b) in left.chunks(2).zip(right.chunks(2)) {
            let a1 = a.get(1).copied().unwrap_or(Self::SC_ZERO);
            let b1 = b.get(1).copied().unwrap_or(Self::SC_ZERO);
            sums[0] = sums[0] + a[0] * b[0];
            sums[1] = sums[1] + (a1 - a[0]) * (b1 - b[0]);
        }
        sums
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

    fn fold_slice(values: Vec<Self>, at: Self) -> Vec<Self> {
        if let Some(upper) = at.upper_limbs() {
            #[cfg(feature = "multicore")]
            let pairs = values.par_chunks(2);
            #[cfg(not(feature = "multicore"))]
            let pairs = values.chunks(2);
            return pairs
                .map(|pair| {
                    pair[0]
                        + (pair.get(1).copied().unwrap_or(Self::ZERO) - pair[0])
                            .mul_upper_limbs(upper)
                })
                .collect();
        }
        #[cfg(feature = "multicore")]
        let pairs = values.par_chunks(2);
        #[cfg(not(feature = "multicore"))]
        let pairs = values.chunks(2);
        pairs
            .map(|pair| pair[0] + at * (pair.get(1).copied().unwrap_or(Self::ZERO) - pair[0]))
            .collect()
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
            if crate::multicore::current_num_threads() > 1 && left.len() >= 4096 {
                const CHUNK: usize = 2048;
                return left
                    .par_chunks(CHUNK)
                    .zip(right.par_chunks(CHUNK))
                    .map(|(a, b)| binary_field::sumcheck_dot_round(a, b))
                    .the_best_reduce(|| [Self::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
            }
            return binary_field::sumcheck_dot_round(left, right);
        }
        scalar_dot_round(left, right)
    }

    fn fold_dot_round_slice(left: &mut Vec<Self>, right: &mut Vec<Self>, at: Self) -> [Self; 2] {
        if crate::binary_field::opt_f_enabled() {
            let next = left.len().div_ceil(2);
            let res = binary_field::fold_sumcheck_dot_round(left, right, at);
            left.truncate(next);
            right.truncate(next);
            return res;
        }
        scalar_fold_dot_round(left, right, at)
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
    S::fold_slice(values, at)
}

pub(in crate::proof) type Sumcheck<S = Fp> = (Vec<Round<S>>, Vec<S>, [S; 2]);

pub(in crate::proof) fn dot_round<S: SumcheckField>(left: &[S], right: &[S]) -> [S; 2] {
    S::dot_round_slice(left, right)
}

fn scalar_dot_round<S: SumcheckField>(left: &[S], right: &[S]) -> [S; 2] {
    #[cfg(feature = "multicore")]
    let pairs = left.par_chunks(2).zip(right.par_chunks(2));
    #[cfg(not(feature = "multicore"))]
    let pairs = left.chunks(2).zip(right.chunks(2));
    pairs
        .map(|(a, b)| {
            let a1 = a.get(1).copied().unwrap_or(S::SC_ZERO);
            let b1 = b.get(1).copied().unwrap_or(S::SC_ZERO);
            [a[0] * b[0], (a1 - a[0]) * (b1 - b[0])]
        })
        .the_best_reduce(|| [S::SC_ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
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

fn scalar_fold_dot_round<S: SumcheckField>(left: &mut Vec<S>, right: &mut Vec<S>, at: S) -> [S; 2] {
    let mut constant = S::SC_ZERO;
    let mut quadratic = S::SC_ZERO;
    let len = left.len();
    let next = len.div_ceil(2);
    let interpolate = |a: S, b: S| a + at * (b - a);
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

/// The longest tables that a round of [`prove_dot_with`] folds on the
/// calling thread. Asking the workers costs more than such a round takes.
const SHORT_ROUND: usize = 1 << 12;

/// [`fold_dot_round`] on all workers. The folded tables go to `folded`
/// instead of the front of `left` and `right`, so that each worker writes
/// a part of them that no other reads.
fn fold_dot_round_into<S: SumcheckField>(
    left: &[S],
    right: &[S],
    folded: &mut [Vec<S>; 2],
    at: S,
) -> [S; 2] {
    // The folded values of a task. Even, so that a task holds whole pairs.
    const CHUNK: usize = 1024;
    let next = left.len().div_ceil(2);
    let [folded_left, folded_right] = folded;
    for table in [&mut *folded_left, &mut *folded_right] {
        table.truncate(next);
        table.resize(next, S::SC_ZERO);
    }
    let round = |(chunk, (a, b)): (usize, (&mut [S], &mut [S]))| {
        let start = 2 * chunk * CHUNK;
        let end = (start + 2 * a.len()).min(left.len());
        S::fold_dot_chunk_into(&left[start..end], &right[start..end], a, b, at)
    };
    #[cfg(feature = "multicore")]
    let chunks = folded_left
        .par_chunks_mut(CHUNK)
        .zip(folded_right.par_chunks_mut(CHUNK));
    #[cfg(not(feature = "multicore"))]
    let chunks = folded_left
        .chunks_mut(CHUNK)
        .zip(folded_right.chunks_mut(CHUNK));
    chunks
        .enumerate()
        .map(round)
        .the_best_reduce(|| [S::SC_ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
}

pub(in crate::proof) fn prove_dot_with<S: SumcheckField>(
    mut left: Vec<S>,
    mut right: Vec<S>,
    first: Option<[S; 2]>,
    mut claim: S,
    transcript: &mut Blake2sTranscript,
    mut message: impl FnMut(usize, [S; 2]) -> [S; 2],
) -> Result<Sumcheck<S>, &'static str> {
    let mut rounds = Vec::new();
    let mut point = Vec::new();
    let serial = crate::multicore::current_num_threads() == 1;
    // The tables that a round on all workers folds into. Each round swaps
    // them with the tables it read, which are long enough for the next.
    let mut folded = [Vec::new(), Vec::new()];
    let mut coefficients = first.unwrap_or_else(|| dot_round(&left, &right));
    while left.len() > 1 {
        let (round, at) = prove_round(message(rounds.len(), coefficients), transcript);
        claim = eval_round(claim, coefficients, at);
        if serial || left.len() <= SHORT_ROUND {
            coefficients = fold_dot_round(&mut left, &mut right, at);
        } else {
            coefficients = fold_dot_round_into(&left, &right, &mut folded, at);
            core::mem::swap(&mut left, &mut folded[0]);
            core::mem::swap(&mut right, &mut folded[1]);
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
            prove_dot_with(
                vec![],
                vec![],
                None,
                claim,
                &mut transcript,
                |_, message| message,
            )
        };
        let (rounds, point, terminal) = prove(Fp::ZERO).unwrap();
        assert!(rounds.is_empty() && point.is_empty());
        assert_eq!(terminal, [Fp::ZERO; 2]);
        assert!(prove(Fp::ONE).is_err());
    }
}
