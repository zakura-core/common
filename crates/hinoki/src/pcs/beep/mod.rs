//! The scalar BEEP opening, with two groups of folds and a dense
//! public basis for its packed inner-product claim.

use alloc::borrow::Cow;
use alloc::{collections::BTreeSet, vec, vec::Vec};
#[cfg(feature = "std")]
use std::time::{Duration, Instant};

#[cfg(feature = "std")]
use rand::{TryRng, rngs::SysRng};

use super::commitment::{self, Code, Hash, NovelBasis, Oracle, Seed};
#[cfg(feature = "multicore")]
use crate::multicore::{TheBestReduce, prelude::*};
use crate::{
    binary_field::{self, F128 as F, ProductSum, dot, equality_table, interpolate},
    transcript::Blake2sTranscript,
};

mod compact_mask;

const FIELD_BITS: usize = 128;
const TARGET: usize = 128;
// Without explicit slacks the agreement fraction is sqrt(rate) + 2^-8.
const JOHNSON_SLACK_LOG: u32 = 8;
const MIN_SLACK_LOG: u8 = 8;
const MAX_SLACK_LOG: u8 = 14;
const FIRST_FOLD_LOG: usize = 4;
// The transcript frame binds both the masked and compact profile flags.
const COMPACT_MASK_FLAGS: u8 = 0b1100_0000;
const BINDING_SAMPLES: usize = 2;
const BINDING_BYTES: usize = BINDING_SAMPLES * size_of::<F>();
pub(crate) struct Binding {
    pub(crate) mixer_seed: Seed,
    pub(crate) values: [u8; BINDING_BYTES],
}

impl Binding {
    pub(crate) fn absorb(&self, transcript: &mut Blake2sTranscript) {
        transcript.absorb_slice(&self.mixer_seed);
        transcript.absorb_slice(&self.values);
    }
}

#[derive(Clone, Copy, Debug)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct Level {
    lanes_log: usize,
    inverse_rate_log: usize,
}

#[derive(Clone, Copy, Debug)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Policy {
    packed_log: usize,
    levels: [Level; 2],
    query_work: usize,
    slack_logs: Option<[u8; 2]>,
    data_words: usize,
}

struct Security {
    positions: usize,
    list: usize,
    fold_work: usize,
    batch_work: usize,
    queries: usize,
    fold_sample_bits: usize,
}

fn ceil_log2(x: usize) -> usize {
    usize::BITS as usize - (x - 1).leading_zeros() as usize
}

impl Policy {
    /// Build the compact masking policy and check that its mask
    /// budget covers the number of disclosed linear functions.
    pub(crate) fn new(
        packed_log: usize,
        inverse_rate_logs: [usize; 2],
        query_work: usize,
        second_fold_log: usize,
        data_words: usize,
        slack_logs: Option<[u8; 2]>,
    ) -> Option<Self> {
        let packed_log =
            packed_log.max(ceil_log2(data_words.checked_add(compact_mask::PAD_WORDS)?));
        let [first, second] = inverse_rate_logs;
        if !(10..=18).contains(&packed_log)
            || !(4..=7).contains(&first)
            || !(5..=8).contains(&second)
            || !(3..=4).contains(&second_fold_log)
            || query_work > 24
            || slack_logs.is_some_and(|logs| {
                logs.iter()
                    .any(|log| !(MIN_SLACK_LOG..=MAX_SLACK_LOG).contains(log))
            })
        {
            return None;
        }
        let policy = Self {
            packed_log,
            levels: [
                Level {
                    lanes_log: FIRST_FOLD_LOG,
                    inverse_rate_log: first,
                },
                Level {
                    lanes_log: second_fold_log,
                    inverse_rate_log: second,
                },
            ],
            query_work,
            slack_logs,
            data_words,
        };
        let initial = policy.security(&policy.initial_params(), 0);
        let next = policy.security(&policy.params(1, packed_log - FIRST_FOLD_LOG), 1);
        if initial.binding_samples(packed_log) > BINDING_SAMPLES
            || initial.queries > initial.positions
            || next.queries > next.positions
        {
            return None;
        }
        let layout = policy.mask_layout();
        let hidden_pads_per_lane =
            compact_mask::PAD_WORDS - compact_mask::PAD_WORDS.div_ceil(layout.final_lanes);
        if data_words.div_ceil(layout.final_lanes) > hidden_pads_per_lane
            || policy.view_count() > compact_mask::PAD_WORDS
        {
            return None;
        }
        Some(policy)
    }

    pub(crate) fn packed_words(&self) -> usize {
        1 << self.packed_log
    }

    fn view_count(&self) -> usize {
        let mut log = self.packed_log;
        let mut views = BINDING_SAMPLES;
        for (level, geometry) in self.levels.iter().enumerate() {
            let params = self.params(level, log);
            let security = self.security(&params, level);
            for _ in 0..geometry.lanes_log {
                log -= 1;
                views += 2 * security.fold_samples(log) + 2;
            }
            let final_level = level + 1 == self.levels.len();
            views += security.queries * (params.lanes() - usize::from(final_level));
            views += if final_level {
                1 << log
            } else {
                self.security(&self.params(level + 1, log), level + 1)
                    .binding_samples(log)
            };
        }
        views
    }

    pub(crate) fn accepts_proof_len(&self, len: usize) -> bool {
        // The binding samples are in the proof header. Each fold sends a
        // fold and a batch nonce, each level a batch and a query nonce.
        // Each transition to a new level sends its root.
        let fields = self.view_count() - BINDING_SAMPLES;
        let levels = self.levels.len();
        let folds = self.packed_log - self.final_log();
        let mut fixed = fields * size_of::<F>()
            + 2 * (folds + levels) * size_of::<u64>()
            + (levels - 1) * size_of::<Hash>();
        // Each queried row carries a salt. Only the multiproof sibling
        // count depends on the transcript and is checked exactly in verify.
        let mut min = 0;
        let mut max = 0;
        let mut log = self.packed_log;
        for (level, geometry) in self.levels.iter().enumerate() {
            let security = self.security(&self.params(level, log), level);
            let (lo, hi) = commitment::sibling_bounds(security.queries, security.positions);
            fixed += security.queries * size_of::<Seed>();
            min += lo;
            max += hi;
            log -= geometry.lanes_log;
        }
        let Some(hashes) = len.checked_sub(fixed) else {
            return false;
        };
        if !hashes.is_multiple_of(size_of::<Hash>()) {
            return false;
        }

        (min..=max).contains(&(hashes / size_of::<Hash>()))
    }

    fn mask_layout(&self) -> compact_mask::Layout {
        compact_mask::Layout {
            words: 1 << self.packed_log,
            active: self.data_words,
            final_lanes: 1 << (self.packed_log - self.final_log()),
        }
    }

    pub(super) fn initial_params(&self) -> Code {
        self.params(0, self.packed_log)
    }

    pub(crate) fn final_log(&self) -> usize {
        self.packed_log
            - self
                .levels
                .iter()
                .map(|level| level.lanes_log)
                .sum::<usize>()
    }

    pub(super) fn prepare_message(&self, words: &[F]) -> Option<(Vec<F>, Seed)> {
        let seed = random_seed()?;
        Some((self.mask_layout().mask(words, &seed)?, seed))
    }

    pub(crate) fn frame(&self) -> [u8; 6] {
        let mut rates = self.levels.map(|level| level.inverse_rate_log as u8);
        if let Some(logs) = self.slack_logs {
            for (rate, log) in rates.iter_mut().zip(logs) {
                // Rate logs fit in the low nibble. The high nibble binds
                // the explicit Johnson slack and selects the finite bound.
                *rate |= (1 + log - MIN_SLACK_LOG) << 4;
            }
        }
        [
            self.packed_log as u8 | COMPACT_MASK_FLAGS,
            self.query_work as u8,
            self.levels[0].lanes_log as u8,
            rates[0],
            self.levels[1].lanes_log as u8,
            rates[1],
        ]
    }

    pub(crate) fn update_key_digest(&self, digest: &mut blake2s_simd::State) {
        digest.update(&self.frame());
        digest.update(&(TARGET as u64).to_le_bytes());
        digest.update(&(FIELD_BITS as u64).to_le_bytes());
        digest.update(&JOHNSON_SLACK_LOG.to_le_bytes());
        digest.update(&(BINDING_SAMPLES as u64).to_le_bytes());
        digest.update(&self.slack_logs.unwrap_or([JOHNSON_SLACK_LOG as u8; 2]));
    }

    fn bind_policy(&self, challenger: &mut Blake2sTranscript, root: Hash, seed: &Seed) {
        challenger.absorb_slice(&root);
        challenger.absorb_slice(&self.frame());
        challenger.absorb_slice(&(self.data_words as u64).to_le_bytes());
        challenger.absorb_slice(seed);
    }

    fn binding_points(&self, root: Hash, seed: &Seed) -> Vec<F> {
        let mut challenger = Blake2sTranscript::with_domain("Halo2 BEEP witness binding v1");
        self.bind_policy(&mut challenger, root, seed);
        challenger.fields(BINDING_SAMPLES)
    }

    fn binding_weights(&self, root: Hash, basis: &NovelBasis, seed: &Seed) -> Vec<Vec<F>> {
        self.binding_points(root, seed)
            .into_iter()
            .map(|z| {
                interleaved_evaluation_weights(basis, self.packed_log, self.levels[0].lanes_log, z)
            })
            .collect()
    }

    /// Openings must authenticate these samples. Absorb them before the
    /// first circuit challenge so that the circuit uses one list candidate.
    pub(super) fn bind(&self, root: Hash, message: &[F], mixer_seed: Seed) -> Binding {
        let basis = NovelBasis::cached_or_new(self.packed_log);
        if crate::binary_field::opt_f_enabled() {
            let lanes_log = self.levels[0].lanes_log;
            let lanes = 1 << lanes_log;
            let points = self.binding_points(root, &mixer_seed);
            let eval_one = |z: F| -> [u8; size_of::<F>()] {
                let mut lane_sums = vec![F::ZERO; lanes];
                let (outer, powers) =
                    interleaved_factors(&basis, self.packed_log, lanes_log, z, F::ONE);
                binary_field::evaluate_rows_kernel(message, &outer, lanes, &mut lane_sums);
                dot(&lane_sums, &powers).to_bytes()
            };
            let mut values = [0; BINDING_BYTES];
            if cfg!(feature = "experimental-circuit")
                && points.len() == 2
                && crate::multicore::current_num_threads() > 1
            {
                let (v0, v1) =
                    crate::multicore::join(|| eval_one(points[0]), || eval_one(points[1]));
                let chunks = values.as_chunks_mut().0;
                chunks[0] = v0;
                chunks[1] = v1;
                return Binding { mixer_seed, values };
            }
            for (dst, z) in values.as_chunks_mut().0.iter_mut().zip(points) {
                *dst = eval_one(z);
            }
            return Binding { mixer_seed, values };
        }
        let weights = self.binding_weights(root, &basis, &mixer_seed);
        let mut values = [0; BINDING_BYTES];
        for (dst, row) in values.as_chunks_mut().0.iter_mut().zip(weights) {
            *dst = dot(message, &row).to_bytes();
        }
        Binding { mixer_seed, values }
    }

    fn params(&self, level: usize, log: usize) -> Code {
        Code {
            message_log: log,
            lanes_log: self.levels[level].lanes_log,
            log_inv_rate: self.levels[level].inverse_rate_log,
        }
    }

    fn security(&self, params: &Code, level: usize) -> Security {
        let positions = params.positions();
        let (default_bad_positions, default_list) = default_johnson(positions, params.log_inv_rate);
        let (bad_positions, list) = self
            .slack_logs
            .map_or((default_bad_positions, default_list), |logs| {
                johnson(params, logs[level])
            });
        // Retain the conservative DEEP schedule when it covers the new
        // list. Each sample contributes at least FIELD_BITS - half_log bits.
        // The schedule adds the 2 log2(b + 1) that Theorem 4.6 subtracts, so
        // at its own threshold it asks for more bits than the theorem needs
        // and a fold can take an extra sample. An extra sample only lowers
        // the DEEP error. It costs two field elements.
        let default_sample_bits = TARGET
            + 3 * (FIELD_BITS + ceil_log2(default_list))
            + 2 * ceil_log2(default_bad_positions + 1);
        let fold_sample_bits = if self.slack_logs.is_some() {
            default_sample_bits.max(Security::minimum_fold_sample_bits(bad_positions, list))
        } else {
            default_sample_bits
        };
        let work = self.query_work;
        let queries = if self.slack_logs.is_some() {
            // Give each of the two query stages half of the target error
            // budget, using the bound for sampling without replacement.
            distinct_queries(positions, positions - bad_positions, TARGET + 1 - work)
        } else {
            independent_queries(positions, positions - bad_positions, TARGET - work) + 1
        };
        Security {
            positions,
            list,
            queries,
            fold_work: ceil_log2(bad_positions + 1 + 2 * list),
            batch_work: ceil_log2(list),
            fold_sample_bits,
        }
    }
}

/// The default threshold for rate r = 2^-l and slack s = 2^-8, in exact
/// integer arithmetic so that every platform derives the same parameters.
/// The agreement fraction is sqrt(r) + s. Returns the number of positions
/// outside it, floor((1 - sqrt(r) - s) n), and the list bound
/// ceil(1 / ((sqrt(r) + s)^2 - r)).
fn default_johnson(positions: usize, log_inv_rate: usize) -> (usize, usize) {
    let ceil_sqrt = |x: u128| {
        let root = x.isqrt();
        root + u128::from(root * root != x)
    };
    let slack = JOHNSON_SLACK_LOG;
    let rate = log_inv_rate as u32;
    let n = positions as u128;
    // Scale by 2^8, so that the irrational part is one square root.
    let root = ceil_sqrt((n * n) << (2 * slack - rate));
    let bad_positions = ((((1 << slack) - 1) * n) - root) >> slack;
    // With x = 2^9 sqrt(r), the bound is 2^16 / (x + 1), which equals
    // (2^16 x - 2^16) / (x^2 - 1) and has an integer denominator.
    let list = (ceil_sqrt(1 << (6 * slack + 2 - rate)) - (1 << (2 * slack)))
        .div_ceil((1 << (2 * slack + 2 - rate)) - 1);
    (bad_positions as usize, list as usize)
}

/// The least q for which q independent queries all land in an agreement
/// set with probability at most 2^-bits, so (agreement / positions)^q is
/// at most 2^-bits. The power is kept exactly.
fn independent_queries(positions: usize, agreement: usize, bits: usize) -> usize {
    // Outside this range the loop below would return a query count that
    // does not meet the security target. It depends only on parameters.
    assert!(
        positions.is_power_of_two() && (1..positions).contains(&agreement),
        "query bound needs a power-of-two domain and a proper agreement set"
    );
    let log = positions.ilog2() as usize;
    let mut power = vec![1u64];
    let mut queries = 0;
    loop {
        queries += 1;
        let mut carry = 0;
        for limb in &mut power {
            let product = u128::from(*limb) * agreement as u128 + carry;
            *limb = product as u64;
            carry = product >> u64::BITS;
        }
        if carry != 0 {
            power.push(carry as u64);
        }
        // Compare agreement^q with positions^q / 2^bits = 2^exponent.
        let Some(exponent) = (queries * log).checked_sub(bits) else {
            continue;
        };
        let top = power.len() - 1;
        let length = u64::BITS as usize * (top + 1) - power[top].leading_zeros() as usize;
        if length <= exponent || (length == exponent + 1 && agreement.is_power_of_two()) {
            return queries;
        }
    }
}

/// Bound the interleaved RS list at an integer agreement threshold. Two
/// distinct interleaved codewords agree at at most `dimension - 1` rows,
/// since they differ in at least one degree-bounded lane.
fn johnson(params: &Code, slack_log: u8) -> (usize, usize) {
    let positions = params.positions() as u128;
    let dimension = positions >> params.log_inv_rate;
    let square = positions * dimension;
    let root = square.isqrt();
    let agreement = root + u128::from(root * root != square) + positions.div_ceil(1 << slack_log);
    let overlap = dimension - 1;
    // Take an agreement set of size `agreement` per candidate. For L
    // candidates the incidence counts sum to L * agreement, and their
    // squares sum to at most L * agreement + L * (L - 1) * overlap.
    // Cauchy-Schwarz gives this upper bound on L.
    let list = positions * (agreement - overlap) / (agreement * agreement - positions * overlap);
    ((positions - agreement) as usize, list as usize)
}

/// Bound the chance that every distinct query lands in an agreement set.
/// The running upper bound is `mantissa / 2^(PRECISION + exponent)`.
fn distinct_queries(positions: usize, agreement: usize, required_bits: usize) -> usize {
    const PRECISION: u32 = u64::BITS;
    let unit = 1u128 << PRECISION;
    let mut mantissa = unit;
    let mut exponent = 0;
    for i in 0..agreement {
        // The next conditional probability is (agreement - i)/(positions - i).
        // Round upward before normalizing so the bound stays conservative.
        mantissa = (mantissa * (agreement - i) as u128).div_ceil((positions - i) as u128);
        let shift = PRECISION - mantissa.ilog2();
        mantissa <<= shift;
        exponent += shift as usize;
        if exponent > required_bits || (exponent == required_bits && mantissa == unit) {
            return i + 1;
        }
    }
    agreement + 1
}

pub(super) fn commit(params: Code, message: &[F]) -> Option<Oracle> {
    Some(params.commit_salted(message, random_seed()?))
}

#[cfg(all(test, feature = "device-key"))]
thread_local! {
    /// A key and counter that replace the system generator on this thread.
    static FIXED_RANDOMNESS: core::cell::Cell<Option<(Seed, u64)>> =
        const { core::cell::Cell::new(None) };
}

/// Runs `prove` with every seed this thread draws derived from `key` and a
/// counter, so a test can compare two provers byte for byte.
#[cfg(all(test, feature = "device-key"))]
pub(crate) fn with_fixed_randomness<T>(key: Seed, prove: impl FnOnce() -> T) -> T {
    FIXED_RANDOMNESS.with(|fixed| fixed.set(Some((key, 0))));
    let result = prove();
    FIXED_RANDOMNESS.with(|fixed| fixed.set(None));
    result
}

fn random_seed() -> Option<Seed> {
    #[cfg(all(test, feature = "device-key"))]
    if let Some((key, counter)) = FIXED_RANDOMNESS.with(|fixed| fixed.get()) {
        FIXED_RANDOMNESS.with(|fixed| fixed.set(Some((key, counter + 1))));
        let seed = blake3::Hasher::new_keyed(&key)
            .update(&counter.to_le_bytes())
            .finalize();
        return Some(*seed.as_bytes());
    }
    let mut seed = Seed::default();
    // A device's generator is the proof's only randomness: without it there
    // is no proof.
    #[cfg(feature = "device-prover")]
    if let Some(device) = crate::lowmem::device() {
        return (device.fill_random)(&mut seed).then(|| crate::lowmem::device_seed(&seed));
    }
    #[cfg(feature = "std")]
    {
        SysRng.try_fill_bytes(&mut seed).ok()?;
        Some(seed)
    }
    #[cfg(not(feature = "std"))]
    None
}

fn random_stream() -> Option<crate::suite::Reader> {
    Some(crate::suite::masks(&random_seed()?))
}

fn random_field(stream: &mut crate::suite::Reader) -> F {
    let mut bytes = [0; size_of::<F>()];
    stream.fill(&mut bytes);
    F::from_bytes(bytes)
}

pub(super) fn random_fields(count: usize) -> Option<Vec<F>> {
    let mut stream = random_stream()?;
    if crate::hash_opt::enabled() && count >= 8 {
        let mut out = Vec::with_capacity(count);
        let mut buf = [0u8; 256]; // 16 F128 elements = 8 BLAKE2Xs blocks per AVX2 batch
        let mut rem = count;
        while rem > 0 {
            let take = rem.min(16);
            let bytes = take * size_of::<F>();
            stream.fill(&mut buf[..bytes]);
            for chunk in buf[..bytes].as_chunks::<16>().0 {
                out.push(F::from_bytes(*chunk));
            }
            rem -= take;
        }
        return Some(out);
    }
    Some((0..count).map(|_| random_field(&mut stream)).collect())
}

/// Evaluate sum_l z^l P_l(z^lanes), where P_l is the code's lane polynomial.
/// The terms from distinct lanes have distinct degrees modulo the lane count,
/// so a nonzero message gives a nonzero polynomial of degree below 2^log.
// Each interleaved row is the outer product of a basis vector and
// consecutive powers of its evaluation point. Put the batching scalar
// in the short powers vector before expanding any lanes.
fn interleaved_factors(
    basis: &NovelBasis,
    log: usize,
    lanes_log: usize,
    z: F,
    scale: F,
) -> (Vec<F>, Vec<F>) {
    let lanes = 1 << lanes_log;
    let lane_point = if crate::binary_field::opt_f_enabled() {
        (0..lanes_log).fold(z, |value, _| value.square())
    } else {
        (0..lanes_log).fold(z, |value, _| value * value)
    };
    let mut powers = Vec::with_capacity(lanes);
    let mut power = scale;
    for _ in 0..lanes {
        powers.push(power);
        power *= z;
    }
    (basis.at(log - lanes_log, lane_point), powers)
}

fn interleaved_evaluation_weights(
    basis: &NovelBasis,
    log: usize,
    lanes_log: usize,
    z: F,
) -> Vec<F> {
    let (outer, powers) = interleaved_factors(basis, log, lanes_log, z, F::ONE);
    outer
        .into_iter()
        .flat_map(|weight| powers.iter().map(move |&power| weight * power))
        .collect()
}

fn batch_interleaved_factors(
    weights: &mut [F],
    gamma0: F,
    factors: &[(Vec<F>, Vec<F>)],
    lanes: usize,
) {
    #[cfg(feature = "multicore")]
    if weights.len() >= 4096
        && cfg!(feature = "experimental-circuit")
        && crate::multicore::current_num_threads() > 1
    {
        let use_f = crate::binary_field::opt_f_enabled();
        let total_rows = weights.len() / lanes;
        let rows_per_chunk = total_rows.div_ceil(24).max((1024 / lanes).max(1));
        let chunk_elems = rows_per_chunk * lanes;
        weights
            .par_chunks_mut(chunk_elems)
            .enumerate()
            .for_each(|(chunk_idx, big_chunk)| {
                let base_i = chunk_idx * rows_per_chunk;
                if use_f {
                    let row_count = big_chunk.len() / lanes;
                    let sub_factors: Vec<(&[F], &[F])> = factors
                        .iter()
                        .map(|(outer, powers)| {
                            (&outer[base_i..base_i + row_count], powers.as_slice())
                        })
                        .collect();
                    binary_field::batch_interleaved_slices_kernel(
                        big_chunk,
                        gamma0,
                        &sub_factors,
                        lanes,
                    );
                    return;
                }
                for (local_i, chunk) in big_chunk.chunks_exact_mut(lanes).enumerate() {
                    let i = base_i + local_i;
                    for (j, w) in chunk.iter_mut().enumerate() {
                        let mut sum = ProductSum::default();
                        sum.add(gamma0, *w);
                        for (outer, powers) in factors {
                            sum.add(outer[i], powers[j]);
                        }
                        *w = sum.sum();
                    }
                }
            });
        return;
    }
    if crate::binary_field::opt_f_enabled() {
        binary_field::batch_interleaved_kernel(weights, gamma0, factors, lanes);
        return;
    }
    for (i, chunk) in weights.chunks_exact_mut(lanes).enumerate() {
        for (j, w) in chunk.iter_mut().enumerate() {
            let mut sum = ProductSum::default();
            sum.add(gamma0, *w);
            for (outer, powers) in factors {
                sum.add(outer[i], powers[j]);
            }
            *w = sum.sum();
        }
    }
}

fn batch_interleaved(
    weights: &mut [F],
    gamma: &[F],
    points: &[F],
    basis: &NovelBasis,
    log: usize,
    lanes_log: usize,
) {
    assert_eq!(weights.len(), 1 << log);
    assert_eq!(gamma.len(), points.len() + 1);
    let factors: Vec<_> = points
        .iter()
        .zip(&gamma[1..])
        .map(|(&z, &scale)| interleaved_factors(basis, log, lanes_log, z, scale))
        .collect();
    batch_interleaved_factors(weights, gamma[0], &factors, 1 << lanes_log);
}

impl Security {
    fn minimum_fold_sample_bits(bad_positions: usize, list: usize) -> usize {
        // BEEP Theorem 4.6 bounds the DEEP error by
        // (|F| L)^3 * epsilon / (b+1)^2. Round the numerator's
        // logarithms up and the denominator's logarithm down.
        TARGET + 3 * (FIELD_BITS + ceil_log2(list)) - 2 * (bad_positions + 1).ilog2() as usize
    }

    fn fold_samples(&self, half_log: usize) -> usize {
        self.fold_sample_bits.div_ceil(FIELD_BITS - half_log)
    }

    fn binding_samples(&self, log: usize) -> usize {
        (TARGET + 2 * ceil_log2(self.list)).div_ceil(FIELD_BITS - log)
    }
}

enum Wire<'a> {
    Prove(Vec<u8>),
    Verify(&'a [u8]),
}

struct Transcript<'a> {
    challenger: Blake2sTranscript,
    wire: Wire<'a>,
    #[cfg(feature = "std")]
    grinding: Option<[Duration; 3]>,
}

enum Work {
    Fold,
    Batch,
    Query,
}

impl<'a> Transcript<'a> {
    fn new(wire: Wire<'a>) -> Self {
        Self {
            challenger: Blake2sTranscript::with_domain("Halo2 BEEP opening v1"),
            wire,
            #[cfg(feature = "std")]
            grinding: None,
        }
    }

    fn fixed<const N: usize>(
        &mut self,
        count: usize,
        produce: impl FnOnce() -> Vec<[u8; N]>,
    ) -> Option<Vec<[u8; N]>> {
        match &mut self.wire {
            Wire::Prove(bytes) => {
                let values = produce();
                assert_eq!(values.len(), count);
                for value in &values {
                    bytes.extend_from_slice(value);
                }
                Some(values)
            }
            Wire::Verify(bytes) => {
                let (prefix, rest) = bytes.split_at_checked(count.checked_mul(N)?)?;
                *bytes = rest;
                Some(prefix.as_chunks::<N>().0.to_vec())
            }
        }
    }

    fn fields(&mut self, len: usize, produce: impl FnOnce() -> Vec<F>) -> Option<Vec<F>> {
        if cfg!(feature = "experimental-circuit") {
            let values = match &mut self.wire {
                Wire::Prove(bytes) => {
                    let values = produce();
                    assert_eq!(values.len(), len);
                    bytes.reserve(len * size_of::<F>());
                    for value in &values {
                        bytes.extend_from_slice(&value.to_bytes());
                    }
                    values
                }
                Wire::Verify(bytes) => {
                    let (prefix, rest) =
                        bytes.split_at_checked(len.checked_mul(size_of::<F>())?)?;
                    *bytes = rest;
                    prefix
                        .as_chunks::<{ size_of::<F>() }>()
                        .0
                        .iter()
                        .copied()
                        .map(F::from_bytes)
                        .collect()
                }
            };
            self.challenger.absorb_fields(&values);
            return Some(values);
        }
        let bytes = self.fixed(len, || produce().into_iter().map(F::to_bytes).collect())?;
        let values: Vec<_> = bytes.iter().copied().map(F::from_bytes).collect();
        self.challenger.absorb_fields(&values);
        Some(values)
    }

    /// The revealed terminal polynomial fixes one linear combination of
    /// each queried row. Omit one lane with nonzero weight on the wire and
    /// absorb the full reconstructed row in both transcript directions.
    fn final_rows(
        &mut self,
        count: usize,
        fold_basis: &[F],
        produce: impl FnOnce() -> Vec<F>,
        mut expected: impl FnMut(usize) -> F,
    ) -> Option<Vec<F>> {
        let width = fold_basis.len();
        let omitted = fold_basis.iter().position(|&weight| weight != F::ZERO)?;
        let values = match &mut self.wire {
            Wire::Prove(bytes) => {
                let values = produce();
                for row in values.chunks_exact(width) {
                    for (lane, value) in row.iter().enumerate() {
                        if lane != omitted {
                            bytes.extend_from_slice(&value.to_bytes());
                        }
                    }
                }
                values
            }
            Wire::Verify(bytes) => {
                let (encoded, rest) =
                    bytes.split_at_checked(count * (width - 1) * size_of::<F>())?;
                *bytes = rest;
                let inverse = fold_basis[omitted].inverse();
                let mut fields = encoded.as_chunks().0.iter();
                let mut values = vec![F::ZERO; count * width];
                for (i, row) in values.chunks_exact_mut(width).enumerate() {
                    for (lane, value) in row.iter_mut().enumerate() {
                        if lane != omitted {
                            *value = F::from_bytes(*fields.next()?);
                        }
                    }
                    row[omitted] = (expected(i) + dot(row, fold_basis)) * inverse;
                }
                values
            }
        };
        self.challenger.absorb_fields(&values);
        Some(values)
    }

    fn framed_bytes<const N: usize>(
        &mut self,
        len: usize,
        produce: impl FnOnce() -> Vec<[u8; N]>,
    ) -> Option<Vec<[u8; N]>> {
        let hashes = self.fixed(len, produce)?;
        for root in &hashes {
            self.challenger.absorb_slice(root);
        }
        Some(hashes)
    }

    fn work(&mut self, bits: usize, phase: Work) -> Option<()> {
        match &mut self.wire {
            Wire::Prove(bytes) => {
                #[cfg(feature = "std")]
                let start = self.grinding.is_some().then(Instant::now);
                let nonce = self.challenger.grind(bits as u32);
                #[cfg(feature = "std")]
                if let (Some(start), Some(grinding)) = (start, &mut self.grinding) {
                    grinding[phase as usize] += start.elapsed();
                }
                bytes.extend_from_slice(&nonce.to_le_bytes());
                Some(())
            }
            Wire::Verify(bytes) => {
                let (prefix, rest) = bytes.split_at_checked(8)?;
                *bytes = rest;
                let nonce = u64::from_le_bytes(prefix.try_into().ok()?);
                self.challenger.check_work(nonce, bits as u32)
            }
        }
    }

    fn points(&mut self, count: usize) -> Vec<F> {
        self.challenger.fields(count)
    }

    fn positions(&mut self, count: usize, positions: usize) -> Vec<usize> {
        let mut indices = BTreeSet::new();
        while indices.len() < count {
            indices.insert(self.challenger.field().bits() as usize & (positions - 1));
        }
        indices.into_iter().collect()
    }
}

fn batch_weights(weights: &mut [F], gamma: &[F], rows: &[Vec<F>]) {
    let (&weight, coefficients) = gamma.split_first().unwrap();
    assert_eq!(coefficients.len(), rows.len());
    // A longer row would have its tail ignored. One length check per row.
    assert!(
        rows.iter().all(|row| row.len() == weights.len()),
        "batched rows differ in length from the weights"
    );
    #[cfg(feature = "multicore")]
    if weights.len() >= 4096
        && cfg!(feature = "experimental-circuit")
        && crate::multicore::current_num_threads() > 1
    {
        let use_f = crate::binary_field::opt_f_enabled();
        let chunk = weights.len().div_ceil(24).max(1024);
        weights
            .par_chunks_mut(chunk)
            .enumerate()
            .for_each(|(chunk_idx, part)| {
                let base = chunk_idx * chunk;
                if use_f {
                    let end = base + part.len();
                    let sub_rows: Vec<&[F]> = rows.iter().map(|row| &row[base..end]).collect();
                    binary_field::batch_weights_slices_kernel(part, gamma, &sub_rows);
                    return;
                }
                for (local, entry) in part.iter_mut().enumerate() {
                    let i = base + local;
                    let mut sum = ProductSum::default();
                    sum.add(weight, *entry);
                    for (&coefficient, row) in coefficients.iter().zip(rows) {
                        sum.add(coefficient, row[i]);
                    }
                    *entry = sum.sum();
                }
            });
        return;
    }
    if crate::binary_field::opt_f_enabled() {
        binary_field::batch_weights_kernel(weights, gamma, rows);
        return;
    }
    for (i, entry) in weights.iter_mut().enumerate() {
        let mut sum = ProductSum::default();
        sum.add(weight, *entry);
        for (&coefficient, row) in coefficients.iter().zip(rows) {
            sum.add(coefficient, row[i]);
        }
        *entry = sum.sum();
    }
}

fn bind_low(values: &mut Vec<F>, x: F) {
    #[cfg(feature = "multicore")]
    if values.len() >= 8192
        && cfg!(feature = "experimental-circuit")
        && crate::multicore::current_num_threads() > 1
    {
        let chunk = (values.len().div_ceil(24).max(2048) + 1) & !1;
        if crate::binary_field::opt_f_enabled() {
            values
                .par_chunks_mut(chunk)
                .for_each(|part| binary_field::bind_pairs_in_place(part, x));
            let total = values.len();
            let mut dst = 0usize;
            let mut src = 0usize;
            while src < total {
                let len = (total - src).min(chunk);
                let half = len / 2;
                if dst != src {
                    values.copy_within(src..src + half, dst);
                }
                dst += half;
                src += len;
            }
            values.truncate(total / 2);
            return;
        }
        let next: Vec<F> = values
            .par_chunks(chunk)
            .flat_map_iter(|part| {
                part.as_chunks::<2>()
                    .0
                    .iter()
                    .map(move |pair| interpolate(pair[0], pair[1], x))
            })
            .collect();
        *values = next;
        return;
    }
    if crate::binary_field::opt_f_enabled() {
        binary_field::bind_pairs_in_place(values, x);
        values.truncate(values.len() / 2);
        return;
    }
    for i in 0..values.len() / 2 {
        values[i] = interpolate(values[2 * i], values[2 * i + 1], x);
    }
    values.truncate(values.len() / 2);
}

fn bind_low_slice_into(src: &[F], dst: &mut [F], x: F) {
    debug_assert_eq!(src.len(), 2 * dst.len());
    if crate::binary_field::opt_f_enabled() {
        const HALF_STRIP: usize = 512; // 1024 F128 = 16 KiB in L1D
        let mut tmp = [F::ZERO; 2 * HALF_STRIP];
        let mut pos = 0;
        while pos < dst.len() {
            let take = (dst.len() - pos).min(HALF_STRIP);
            tmp[..2 * take].copy_from_slice(&src[2 * pos..2 * (pos + take)]);
            binary_field::bind_pairs_in_place(&mut tmp[..2 * take], x);
            dst[pos..pos + take].copy_from_slice(&tmp[..take]);
            pos += take;
        }
        return;
    }
    for (out, pair) in dst.iter_mut().zip(src.as_chunks::<2>().0) {
        *out = interpolate(pair[0], pair[1], x);
    }
}

fn bind_low_cow(values: &mut Cow<'_, [F]>, x: F) {
    match values {
        Cow::Owned(vec) => bind_low(vec, x),
        Cow::Borrowed(slice) => {
            let half = slice.len() / 2;
            let mut out = vec![F::ZERO; half];
            #[cfg(feature = "multicore")]
            if slice.len() >= 8192
                && cfg!(feature = "experimental-circuit")
                && crate::multicore::current_num_threads() > 1
            {
                let out_chunk = half.div_ceil(24).max(1024);
                out.par_chunks_mut(out_chunk)
                    .enumerate()
                    .for_each(|(chunk_idx, dst)| {
                        let base = chunk_idx * out_chunk;
                        bind_low_slice_into(&slice[2 * base..2 * (base + dst.len())], dst, x);
                    });
                *values = Cow::Owned(out);
                return;
            }
            bind_low_slice_into(slice, &mut out, x);
            *values = Cow::Owned(out);
        }
    }
}

struct Witness<'a> {
    message: Cow<'a, [F]>,
    initial: &'a Oracle,
    switched: Option<Oracle>,
}

impl Witness<'_> {
    fn oracle(&self) -> &Oracle {
        self.switched.as_ref().unwrap_or(self.initial)
    }
}

pub(super) struct PackedClaim<'a> {
    pub root: Hash,
    pub binding: &'a Binding,
    pub context: [u8; 32],
    pub weights: Vec<F>,
    pub target: F,
}

fn hash_opened_leaves(opened: &[F], salts: &[Seed], width: usize) -> Vec<Hash> {
    if crate::hash_opt::enabled() {
        return commitment::hash_salted_leaves_batch(opened, salts, width);
    }
    #[cfg(feature = "multicore")]
    if salts.len() >= 8
        && cfg!(feature = "experimental-circuit")
        && crate::multicore::current_num_threads() > 1
    {
        let min_len = salts.len().div_ceil(12).max(1);
        return opened
            .par_chunks_exact(width)
            .zip(salts)
            .with_min_len(min_len)
            .map(|(row, salt)| commitment::hash_salted_leaf(row, salt))
            .collect();
    }
    opened
        .chunks_exact(width)
        .zip(salts)
        .map(|(row, salt)| commitment::hash_salted_leaf(row, salt))
        .collect()
}

/// Absorb the virtual extended weight vector `[pads, zeros(gap), active_weights]`
/// into `challenger` without allocating or copying the full `2^packed_log` array.
fn absorb_extended_weights(
    challenger: &mut Blake2sTranscript,
    pads: &[F],
    zero_gap: usize,
    active_weights: &[F],
) {
    challenger.absorb_fields(pads);
    challenger.absorb_zero_fields(zero_gap);
    challenger.absorb_fields(active_weights);
}

#[derive(Clone, Copy)]
enum DeferredKind {
    Basis,
    Interleaved { lanes_log: usize },
}

#[derive(Clone, Copy)]
struct DeferredTerm {
    fold_depth: usize,
    scale_step: usize,
    kind: DeferredKind,
    point: F,
    coeff: F,
}

/// Symbolic recorder for the verifier's linear weight updates across all BEEP
/// folds and level transitions. Because the verifier never reads `weights`
/// between the initial transcript absorption and the final `dot(&weights, &message)`,
/// every scaling, `bind_low`, and rank-1 basis/interleaved addition can be folded
/// directly to length `2^final_log` at the end.
struct DeferredWeights {
    folds: Vec<F>,
    gamma0_steps: Vec<F>,
    terms: Vec<DeferredTerm>,
}

impl DeferredWeights {
    fn new() -> Self {
        Self {
            folds: Vec::with_capacity(8),
            gamma0_steps: Vec::with_capacity(12),
            terms: Vec::with_capacity(96),
        }
    }

    fn push_fold(&mut self, x: F) {
        self.folds.push(x);
    }

    fn begin_batch(&mut self, gamma0: F) -> usize {
        self.gamma0_steps.push(gamma0);
        self.gamma0_steps.len()
    }

    fn push_interleaved(
        &mut self,
        scale_step: usize,
        lanes_log: usize,
        points: &[F],
        coeffs: &[F],
    ) {
        let fold_depth = self.folds.len();
        for (&point, &coeff) in points.iter().zip(coeffs) {
            self.terms.push(DeferredTerm {
                fold_depth,
                scale_step,
                kind: DeferredKind::Interleaved { lanes_log },
                point,
                coeff,
            });
        }
    }

    fn push_basis(&mut self, scale_step: usize, points: &[F], coeffs: &[F]) {
        let fold_depth = self.folds.len();
        for (&point, &coeff) in points.iter().zip(coeffs) {
            self.terms.push(DeferredTerm {
                fold_depth,
                scale_step,
                kind: DeferredKind::Basis,
                point,
                coeff,
            });
        }
    }

    fn push_query_basis(&mut self, scale_step: usize, indices: &[usize], coeffs: &[F]) {
        let fold_depth = self.folds.len();
        for (&idx, &coeff) in indices.iter().zip(coeffs) {
            self.terms.push(DeferredTerm {
                fold_depth,
                scale_step,
                kind: DeferredKind::Basis,
                point: F::from_bits(idx as u128),
                coeff,
            });
        }
    }

    fn materialize(
        &self,
        pads: &[F],
        active_weights: &[F],
        packed_words: usize,
        final_log: usize,
        basis: &NovelBasis,
    ) -> Vec<F> {
        let final_len = 1usize << final_log;
        let stride = 1usize << self.folds.len();
        debug_assert_eq!(final_len * stride, packed_words);
        debug_assert_eq!(pads.len(), compact_mask::PAD_WORDS);
        debug_assert!(pads.len().is_multiple_of(stride));

        // Backward suffix products of gamma[0] handle gamma[0] == 0 with zero division.
        let mut suffix = vec![F::ONE; self.gamma0_steps.len() + 1];
        for s in (0..self.gamma0_steps.len()).rev() {
            suffix[s] = suffix[s + 1] * self.gamma0_steps[s];
        }

        let fold_initial = || -> Vec<F> {
            let mut acc = vec![F::ZERO; final_len];
            let init_scale = suffix[0];
            if init_scale == F::ZERO {
                return acc;
            }
            let mut eq = equality_table(&self.folds);
            if crate::binary_field::opt_f_enabled() {
                binary_field::mul_scalar_in_place(&mut eq, init_scale);
            } else {
                for v in &mut eq {
                    *v *= init_scale;
                }
            }
            let pad_blocks = pads.len() / stride;
            for (dst, block) in acc[..pad_blocks].iter_mut().zip(pads.chunks_exact(stride)) {
                *dst = dot(block, &eq);
            }

            let start = packed_words - active_weights.len();
            let first_active_block = start / stride;
            let start_off = start % stride;
            if start_off != 0 && !active_weights.is_empty() {
                let take = (stride - start_off).min(active_weights.len());
                acc[first_active_block] +=
                    dot(&active_weights[..take], &eq[start_off..start_off + take]);
            }
            let full_start_block = start.div_ceil(stride);
            let full_offset = full_start_block * stride - start;
            if full_offset < active_weights.len() {
                let full_slice = &active_weights[full_offset..];
                let dst_slice = &mut acc[full_start_block..];
                debug_assert_eq!(full_slice.len(), dst_slice.len() * stride);
                #[cfg(feature = "multicore")]
                if full_slice.len() >= 16_384 && crate::multicore::current_num_threads() > 1 {
                    let blocks_per_chunk = dst_slice.len().div_ceil(12).max(32);
                    dst_slice
                        .par_chunks_mut(blocks_per_chunk)
                        .zip(full_slice.par_chunks(blocks_per_chunk * stride))
                        .for_each(|(out, src)| {
                            for (d, blk) in out.iter_mut().zip(src.chunks_exact(stride)) {
                                *d += dot(blk, &eq);
                            }
                        });
                } else {
                    for (d, blk) in dst_slice.iter_mut().zip(full_slice.chunks_exact(stride)) {
                        *d += dot(blk, &eq);
                    }
                }
                #[cfg(not(feature = "multicore"))]
                for (d, blk) in dst_slice.iter_mut().zip(full_slice.chunks_exact(stride)) {
                    *d += dot(blk, &eq);
                }
            }
            acc
        };

        let use_f = crate::binary_field::opt_f_enabled();
        let accum_terms = |terms: &[DeferredTerm], out: &mut [F]| {
            let mut scratch = vec![F::ZERO; final_len];
            for term in terms {
                let mut scale = term.coeff * suffix[term.scale_step];
                if scale == F::ZERO {
                    continue;
                }
                let mut point = term.point;
                let mut rem = &self.folds[term.fold_depth..];
                if let DeferredKind::Interleaved { lanes_log } = term.kind {
                    let (lane_folds, rest) = rem.split_at(lanes_log);
                    for &r in lane_folds {
                        scale *= F::ONE + r * (F::ONE + point);
                        point = if use_f { point.square() } else { point * point };
                    }
                    rem = rest;
                }
                if scale == F::ZERO {
                    continue;
                }
                basis.fold_and_expand_into(point, scale, rem, final_log, &mut scratch);
                for (w, &v) in out.iter_mut().zip(&scratch) {
                    *w += v;
                }
            }
        };

        #[cfg(feature = "multicore")]
        if self.terms.len() >= 16 && crate::multicore::current_num_threads() > 1 {
            let term_chunks = crate::multicore::current_num_threads()
                .min(self.terms.len() / 8)
                .max(1);
            let chunk_size = self.terms.len().div_ceil(term_chunks);
            let (mut weights_final, term_accs) = crate::multicore::join(fold_initial, || {
                self.terms
                    .par_chunks(chunk_size)
                    .map(|chunk| {
                        let mut acc = vec![F::ZERO; final_len];
                        accum_terms(chunk, &mut acc);
                        acc
                    })
                    .collect::<Vec<_>>()
            });
            for acc in term_accs {
                for (w, v) in weights_final.iter_mut().zip(acc) {
                    *w += v;
                }
            }
            return weights_final;
        }

        let mut weights_final = fold_initial();
        accum_terms(&self.terms, &mut weights_final);
        weights_final
    }
}

fn verify_deferred(
    policy: &Policy,
    statement: PackedClaim<'_>,
    transcript: &mut Transcript<'_>,
) -> Option<()> {
    let PackedClaim {
        mut root,
        binding,
        context,
        weights,
        target,
    } = statement;
    let layout = policy.mask_layout();
    let pads = layout.extend_weights_pads(&weights, &binding.mixer_seed)?;
    let active_weights = &weights[..layout.active];
    let packed_words = policy.packed_words();
    let zero_gap = packed_words - active_weights.len() - compact_mask::PAD_WORDS;

    let basis = NovelBasis::cached_or_new(policy.packed_log);
    let mut log = policy.packed_log;
    let mut params = policy.params(0, log);
    let initial = policy.security(&params, 0);
    policy.bind_policy(&mut transcript.challenger, root, &binding.mixer_seed);
    transcript.challenger.absorb_slice(&binding.values);
    transcript.challenger.absorb_slice(&context);
    absorb_extended_weights(&mut transcript.challenger, &pads, zero_gap, active_weights);
    transcript.challenger.absorb_slice(&target.to_bytes());
    let pins = policy.binding_points(root, &binding.mixer_seed);
    let (encoded_pins, _) = binding.values.as_chunks();
    let pin_claims: Vec<_> = encoded_pins.iter().copied().map(F::from_bytes).collect();
    transcript.work(initial.batch_work, Work::Batch)?;
    let gamma = transcript.points(pins.len() + 1);
    let mut claim = gamma[0] * target + dot(&gamma[1..], &pin_claims);

    let mut deferred = DeferredWeights::new();
    let step = deferred.begin_batch(gamma[0]);
    deferred.push_interleaved(step, policy.levels[0].lanes_log, &pins, &gamma[1..]);

    for (level, geometry) in policy.levels.iter().enumerate() {
        let security = policy.security(&params, level);
        let mut fold_point = Vec::with_capacity(geometry.lanes_log);
        for fold in 0..geometry.lanes_log {
            log -= 1;
            let initial_fold = level == 0 && fold == 0;
            let points = transcript.points(security.fold_samples(log));
            let deep_evaluations = transcript.fields(2 * points.len(), || unreachable!())?;
            let polynomial = transcript.fields(2, || unreachable!())?;
            transcript.work(security.fold_work, Work::Fold)?;
            let x = transcript.challenger.field();
            if initial_fold && x == F::ZERO {
                return None;
            }
            fold_point.push(x);
            claim = polynomial[0] + x * (claim + (x + F::ONE) * polynomial[1]);
            deferred.push_fold(x);

            transcript.work(security.batch_work, Work::Batch)?;
            let gamma = transcript.points(points.len() + 1);
            claim *= gamma[0];
            for (pair, &coeff) in deep_evaluations.as_chunks::<2>().0.iter().zip(&gamma[1..]) {
                claim += coeff * interpolate(pair[0], pair[1], x);
            }
            let step = deferred.begin_batch(gamma[0]);
            if initial_fold {
                deferred.push_interleaved(step, geometry.lanes_log - 1, &points, &gamma[1..]);
            } else {
                deferred.push_basis(step, &points, &gamma[1..]);
            }
        }

        let (next, final_message) = if level + 1 == policy.levels.len() {
            let message = transcript.fields(1 << log, || unreachable!())?;
            let final_weights =
                deferred.materialize(&pads, active_weights, packed_words, log, &basis);
            if dot(&final_weights, &message) != claim {
                return None;
            }
            (None, Some(message))
        } else {
            let new_params = policy.params(level + 1, log);
            let new_security = policy.security(&new_params, level + 1);
            let new_root = transcript.framed_bytes(1, || unreachable!())?[0];
            let pin_points = transcript.points(new_security.binding_samples(log));
            let pin_claims = transcript.fields(pin_points.len(), || unreachable!())?;
            (
                Some((new_params, new_security, new_root, pin_points, pin_claims)),
                None,
            )
        };

        transcript.work(policy.query_work, Work::Query)?;
        let indices = transcript.positions(security.queries, security.positions);
        let width = params.lanes();
        let fold_basis = equality_table(&fold_point);
        let opened = if let Some(message) = &final_message {
            let mut basis_scratch = vec![F::ZERO; 1 << log];
            transcript.final_rows(
                security.queries,
                &fold_basis,
                || unreachable!(),
                |j| {
                    basis.scaled_at_into(
                        log,
                        F::from_bits(indices[j] as u128),
                        F::ONE,
                        &mut basis_scratch,
                    );
                    dot(message, &basis_scratch)
                },
            )?
        } else {
            transcript.fields(security.queries * width, || unreachable!())?
        };
        let hash_count = commitment::sibling_count(&indices, security.positions);
        let siblings = transcript.framed_bytes(hash_count, || unreachable!())?;
        let salts = transcript.framed_bytes(indices.len(), || unreachable!())?;
        let leaf_hashes = hash_opened_leaves(&opened, &salts, width);
        if !commitment::verify(root, security.positions, &indices, &leaf_hashes, &siblings) {
            return None;
        }
        if final_message.is_some() {
            // The reconstructed lanes already enforce the fold relation.
            return Some(());
        }
        let folded_queries: Vec<_> = opened
            .chunks_exact(width)
            .map(|row| dot(row, &fold_basis))
            .collect();
        let (new_params, new_security, new_root, pin_points, pin_claims) = next?;
        transcript.work(new_security.batch_work, Work::Batch)?;
        let gamma = transcript.points(1 + pin_claims.len() + indices.len());
        let (pin_coefficients, query_coefficients) = gamma[1..].split_at(pin_claims.len());
        claim = gamma[0] * claim
            + dot(pin_coefficients, &pin_claims)
            + dot(query_coefficients, &folded_queries);
        let step = deferred.begin_batch(gamma[0]);
        deferred.push_basis(step, &pin_points, pin_coefficients);
        deferred.push_query_basis(step, &indices, query_coefficients);
        params = new_params;
        root = new_root;
    }
    None
}

fn fused_deep_and_sumcheck(
    message: &[F],
    weights: &[F],
    fold_factors: &[(Vec<F>, Vec<F>)],
    row_lanes: usize,
) -> (Vec<F>, [F; 2]) {
    let outer_len = message.len() / row_lanes;
    let num_factors = fold_factors.len();
    debug_assert_eq!(message.len(), weights.len());
    debug_assert!(
        fold_factors
            .iter()
            .all(|(outer, _)| outer.len() == outer_len)
    );

    #[cfg(feature = "multicore")]
    let (total_lanes, total_poly) = if crate::multicore::current_num_threads() > 1 {
        let eval_chunk = |r0: usize, r1: usize| -> (Vec<Vec<F>>, [F; 2]) {
            let e0 = r0 * row_lanes;
            let e1 = r1 * row_lanes;
            let msg_chunk = &message[e0..e1];
            let w_chunk = &weights[e0..e1];
            let mut sums = Vec::with_capacity(num_factors);
            for (outer, _) in fold_factors {
                let mut lane_sums = vec![F::ZERO; row_lanes];
                binary_field::evaluate_rows_kernel(
                    msg_chunk,
                    &outer[r0..r1],
                    row_lanes,
                    &mut lane_sums,
                );
                sums.push(lane_sums);
            }
            let poly = binary_field::sumcheck_dot_round(msg_chunk, w_chunk);
            (sums, poly)
        };
        let chunk_rows = outer_len.div_ceil(24).max(32);
        let num_chunks = outer_len.div_ceil(chunk_rows);
        (0..num_chunks)
            .into_par_iter()
            .map(|c| {
                let r0 = c * chunk_rows;
                let r1 = (r0 + chunk_rows).min(outer_len);
                eval_chunk(r0, r1)
            })
            .reduce(
                || (vec![vec![F::ZERO; row_lanes]; num_factors], [F::ZERO; 2]),
                |(mut acc_l, acc_p), (l, p)| {
                    for (dst_f, src_f) in acc_l.iter_mut().zip(l) {
                        for (d, s) in dst_f.iter_mut().zip(src_f) {
                            *d += s;
                        }
                    }
                    (acc_l, [acc_p[0] + p[0], acc_p[1] + p[1]])
                },
            )
    } else {
        // Process in L2-hot strips so `message` is streamed from L3 once across all
        // `fold_factors` and `sumcheck_dot_round`.
        let strip_rows = (8192 / row_lanes).max(32).min(outer_len);
        let mut acc_l = vec![vec![F::ZERO; row_lanes]; num_factors];
        let mut tmp_l = vec![F::ZERO; row_lanes];
        let mut acc_p = [F::ZERO; 2];
        let mut r0 = 0;
        while r0 < outer_len {
            let r1 = (r0 + strip_rows).min(outer_len);
            let e0 = r0 * row_lanes;
            let e1 = r1 * row_lanes;
            let msg_chunk = &message[e0..e1];
            let w_chunk = &weights[e0..e1];
            for (dst, (outer, _)) in acc_l.iter_mut().zip(fold_factors) {
                binary_field::evaluate_rows_kernel(
                    msg_chunk,
                    &outer[r0..r1],
                    row_lanes,
                    &mut tmp_l,
                );
                for (d, &s) in dst.iter_mut().zip(&tmp_l) {
                    *d += s;
                }
            }
            let p = binary_field::sumcheck_dot_round(msg_chunk, w_chunk);
            acc_p[0] += p[0];
            acc_p[1] += p[1];
            r0 = r1;
        }
        (acc_l, acc_p)
    };
    #[cfg(not(feature = "multicore"))]
    let (total_lanes, total_poly) = {
        let strip_rows = (8192 / row_lanes).max(32).min(outer_len);
        let mut acc_l = vec![vec![F::ZERO; row_lanes]; num_factors];
        let mut tmp_l = vec![F::ZERO; row_lanes];
        let mut acc_p = [F::ZERO; 2];
        let mut r0 = 0;
        while r0 < outer_len {
            let r1 = (r0 + strip_rows).min(outer_len);
            let e0 = r0 * row_lanes;
            let e1 = r1 * row_lanes;
            let msg_chunk = &message[e0..e1];
            let w_chunk = &weights[e0..e1];
            for (dst, (outer, _)) in acc_l.iter_mut().zip(fold_factors) {
                binary_field::evaluate_rows_kernel(
                    msg_chunk,
                    &outer[r0..r1],
                    row_lanes,
                    &mut tmp_l,
                );
                for (d, &s) in dst.iter_mut().zip(&tmp_l) {
                    *d += s;
                }
            }
            let p = binary_field::sumcheck_dot_round(msg_chunk, w_chunk);
            acc_p[0] += p[0];
            acc_p[1] += p[1];
            r0 = r1;
        }
        (acc_l, acc_p)
    };

    let mut deep_evals = Vec::with_capacity(2 * num_factors);
    for (lane_sums, (_, powers)) in total_lanes.iter().zip(fold_factors) {
        let pair = binary_field::dot_interleaved_pairs(lane_sums.as_chunks::<2>().0, powers);
        deep_evals.extend_from_slice(&pair);
    }
    (deep_evals, total_poly)
}

fn prove_or_verify(
    policy: &Policy,
    statement: PackedClaim<'_>,
    transcript: &mut Transcript<'_>,
    mut witness: Option<Witness<'_>>,
) -> Option<()> {
    let PackedClaim {
        mut root,
        binding,
        context,
        mut weights,
        target,
    } = statement;
    let basis = NovelBasis::cached_or_new(policy.packed_log);
    let mut log = policy.packed_log;
    let mut params = policy.params(0, log);
    let initial = policy.security(&params, 0);

    let (pins, mut initial_pin_factors) =
        if cfg!(feature = "experimental-circuit") && witness.is_some() {
            let layout = policy.mask_layout();
            let pads = layout.extend_weights_pads(&weights, &binding.mixer_seed)?;
            let packed_words = 1usize << policy.packed_log;
            let active_weights = &weights[..layout.active];
            let zero_gap = packed_words - active_weights.len() - compact_mask::PAD_WORDS;
            let start = packed_words - active_weights.len();
            let lanes_log = policy.levels[0].lanes_log;
            // Overlap the serial 2 MiB BLAKE2s transcript absorption with allocating
            // and populating `extended_weights` and precomputing the binding factors.
            let ((), (extended, pins, pin_factors)) = crate::multicore::join(
                || {
                    policy.bind_policy(&mut transcript.challenger, root, &binding.mixer_seed);
                    transcript.challenger.absorb_slice(&binding.values);
                    transcript.challenger.absorb_slice(&context);
                    absorb_extended_weights(
                        &mut transcript.challenger,
                        &pads,
                        zero_gap,
                        active_weights,
                    );
                    transcript.challenger.absorb_slice(&target.to_bytes());
                },
                || {
                    let mut extended = vec![F::ZERO; packed_words];
                    extended[..compact_mask::PAD_WORDS].copy_from_slice(&pads);
                    extended[start..].copy_from_slice(active_weights);
                    let pins = policy.binding_points(root, &binding.mixer_seed);
                    let pin_factors: Vec<_> = pins
                        .iter()
                        .map(|&z| interleaved_factors(&basis, log, lanes_log, z, F::ONE))
                        .collect();
                    (extended, pins, pin_factors)
                },
            );
            weights = extended;
            (pins, Some(pin_factors))
        } else {
            weights = policy
                .mask_layout()
                .extend_weights(&weights, &binding.mixer_seed)?;
            if weights.len() != 1 << policy.packed_log {
                return None;
            }
            policy.bind_policy(&mut transcript.challenger, root, &binding.mixer_seed);
            transcript.challenger.absorb_slice(&binding.values);
            transcript.challenger.absorb_slice(&context);
            transcript.challenger.absorb_fields(&weights);
            transcript.challenger.absorb_slice(&target.to_bytes());
            (policy.binding_points(root, &binding.mixer_seed), None)
        };
    let (encoded_pins, _) = binding.values.as_chunks();
    let pin_claims: Vec<_> = encoded_pins.iter().copied().map(F::from_bytes).collect();
    transcript.work(initial.batch_work, Work::Batch)?;
    let gamma = transcript.points(pins.len() + 1);
    let mut claim = gamma[0] * target + dot(&gamma[1..], &pin_claims);
    if let Some(pin_factors) = &mut initial_pin_factors {
        for ((_, powers), &scale) in pin_factors.iter_mut().zip(&gamma[1..]) {
            for p in powers.iter_mut() {
                *p *= scale;
            }
        }
        batch_interleaved_factors(
            &mut weights,
            gamma[0],
            pin_factors,
            1 << policy.levels[0].lanes_log,
        );
    } else {
        batch_interleaved(
            &mut weights,
            &gamma,
            &pins,
            &basis,
            log,
            policy.levels[0].lanes_log,
        );
    }

    for (level, geometry) in policy.levels.iter().enumerate() {
        let security = policy.security(&params, level);
        let mut fold_point = Vec::with_capacity(geometry.lanes_log);
        for fold in 0..geometry.lanes_log {
            log -= 1;
            let initial_fold = level == 0 && fold == 0;
            let points = transcript.points(security.fold_samples(log));
            // Only the prover needs dense rows to produce the first
            // evaluations. The verifier reads the same number of fields.
            const FACTORED_BASIS_LANES_LOG: usize = 3;
            let factored_interleaved =
                initial_fold && (witness.is_none() || crate::binary_field::opt_f_enabled());
            let factored_basis = !initial_fold
                && witness.is_some()
                && cfg!(feature = "experimental-circuit")
                && crate::binary_field::opt_f_enabled()
                && log >= 10;
            let factored = factored_interleaved || factored_basis;
            let factored_lanes_log = if initial_fold {
                geometry.lanes_log - 1
            } else {
                FACTORED_BASIS_LANES_LOG
            };
            let mut fold_factors: Vec<(Vec<F>, Vec<F>)> = if factored && witness.is_some() {
                let build_factor = |z: F| {
                    if initial_fold {
                        interleaved_factors(&basis, log, factored_lanes_log, z, F::ONE)
                    } else {
                        basis.split_factors(log, factored_lanes_log, z, F::ONE)
                    }
                };
                #[cfg(feature = "multicore")]
                if log >= 13
                    && points.len() >= 2
                    && cfg!(feature = "experimental-circuit")
                    && crate::multicore::current_num_threads() > 1
                {
                    points.par_iter().copied().map(build_factor).collect()
                } else {
                    points.iter().copied().map(build_factor).collect()
                }
                #[cfg(not(feature = "multicore"))]
                points.iter().copied().map(build_factor).collect()
            } else {
                Vec::new()
            };
            let deep_weights: Vec<_> = if factored {
                Vec::new()
            } else {
                #[cfg(feature = "multicore")]
                if (1usize << log) >= 4096
                    && points.len() >= 2
                    && cfg!(feature = "experimental-circuit")
                    && crate::multicore::current_num_threads() > 1
                {
                    points
                        .par_iter()
                        .copied()
                        .map(|z| {
                            if initial_fold {
                                interleaved_evaluation_weights(
                                    &basis,
                                    log,
                                    geometry.lanes_log - 1,
                                    z,
                                )
                            } else {
                                basis.at(log, z)
                            }
                        })
                        .collect()
                } else {
                    points
                        .iter()
                        .copied()
                        .map(|z| {
                            if initial_fold {
                                interleaved_evaluation_weights(
                                    &basis,
                                    log,
                                    geometry.lanes_log - 1,
                                    z,
                                )
                            } else {
                                basis.at(log, z)
                            }
                        })
                        .collect()
                }
                #[cfg(not(feature = "multicore"))]
                points
                    .iter()
                    .copied()
                    .map(|z| {
                        if initial_fold {
                            interleaved_evaluation_weights(&basis, log, geometry.lanes_log - 1, z)
                        } else {
                            basis.at(log, z)
                        }
                    })
                    .collect()
            };
            let fused_eval = if factored
                && cfg!(feature = "experimental-circuit")
                && crate::binary_field::opt_f_enabled()
                && let Some(state) = &witness
            {
                let row_lanes = 1 << (factored_lanes_log + 1);
                let outer_len = state.message.len() / row_lanes;
                if outer_len >= 64 {
                    Some(fused_deep_and_sumcheck(
                        &state.message,
                        &weights,
                        &fold_factors,
                        row_lanes,
                    ))
                } else {
                    None
                }
            } else {
                None
            };
            let (fused_deep, fused_poly) = match fused_eval {
                Some((deep, poly)) => (Some(deep), Some(poly)),
                None => (None, None),
            };
            let deep_evaluations = transcript.fields(2 * points.len(), || {
                if let Some(deep) = fused_deep {
                    return deep;
                }
                let message = &witness.as_ref().unwrap().message;
                if factored {
                    let row_lanes = 1 << (factored_lanes_log + 1);
                    #[cfg(feature = "multicore")]
                    if fold_factors.len() >= 2
                        && cfg!(feature = "experimental-circuit")
                        && crate::multicore::current_num_threads() > 1
                    {
                        return fold_factors
                            .par_iter()
                            .flat_map_iter(|(outer, powers)| {
                                let mut lane_sums = vec![F::ZERO; row_lanes];
                                binary_field::evaluate_rows_kernel(
                                    message,
                                    outer,
                                    row_lanes,
                                    &mut lane_sums,
                                );
                                binary_field::dot_interleaved_pairs(
                                    lane_sums.as_chunks::<2>().0,
                                    powers,
                                )
                            })
                            .collect();
                    }
                    let mut lane_sums = vec![F::ZERO; row_lanes];
                    return fold_factors
                        .iter()
                        .flat_map(|(outer, powers)| {
                            binary_field::evaluate_rows_kernel(
                                message,
                                outer,
                                row_lanes,
                                &mut lane_sums,
                            );
                            binary_field::dot_interleaved_pairs(
                                lane_sums.as_chunks::<2>().0,
                                powers,
                            )
                        })
                        .collect();
                }
                let (pairs, _) = message.as_chunks::<2>();
                #[cfg(feature = "multicore")]
                if pairs.len() >= 4096
                    && cfg!(feature = "experimental-circuit")
                    && crate::multicore::current_num_threads() > 1
                {
                    let use_f = crate::binary_field::opt_f_enabled();
                    return deep_weights
                        .par_iter()
                        .flat_map_iter(|weights_at_point| {
                            if use_f {
                                return binary_field::dot_interleaved_pairs(
                                    pairs,
                                    weights_at_point,
                                );
                            }
                            let mut sums: [ProductSum; 2] = Default::default();
                            for (pair, &b) in pairs.iter().zip(weights_at_point) {
                                sums[0].add(pair[0], b);
                                sums[1].add(pair[1], b);
                            }
                            sums.map(ProductSum::sum)
                        })
                        .collect();
                }
                deep_weights
                    .iter()
                    .flat_map(|weights_at_point| {
                        if crate::binary_field::opt_f_enabled() {
                            return binary_field::dot_interleaved_pairs(pairs, weights_at_point);
                        }
                        let mut sums: [ProductSum; 2] = Default::default();
                        for (pair, &b) in pairs.iter().zip(weights_at_point) {
                            sums[0].add(pair[0], b);
                            sums[1].add(pair[1], b);
                        }
                        sums.map(ProductSum::sum)
                    })
                    .collect()
            })?;
            let polynomial = transcript.fields(2, || {
                if let Some(poly) = fused_poly {
                    return poly.to_vec();
                }
                let message = &witness.as_ref().unwrap().message;
                let (pairs, _) = message.as_chunks::<2>();
                let (w_pairs, _) = weights.as_chunks::<2>();
                #[cfg(feature = "multicore")]
                if pairs.len() >= 4096
                    && cfg!(feature = "experimental-circuit")
                    && crate::multicore::current_num_threads() > 1
                {
                    let use_f = crate::binary_field::opt_f_enabled();
                    let chunk = pairs.len().div_ceil(24).max(1024);
                    if use_f {
                        let elem_chunk = chunk * 2;
                        return message
                            .par_chunks(elem_chunk)
                            .zip(weights.par_chunks(elem_chunk))
                            .map(|(m_chunk, w_chunk)| {
                                binary_field::sumcheck_dot_round(m_chunk, w_chunk)
                            })
                            .the_best_reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
                            .to_vec();
                    }
                    return pairs
                        .par_chunks(chunk)
                        .zip(w_pairs.par_chunks(chunk))
                        .map(|(f_chunk, w_chunk)| {
                            let mut coefficients: [ProductSum; 2] = Default::default();
                            for (f, w) in f_chunk.iter().zip(w_chunk) {
                                coefficients[0].add(f[0], w[0]);
                                coefficients[1].add(f[1] + f[0], w[1] + w[0]);
                            }
                            coefficients.map(ProductSum::sum)
                        })
                        .the_best_reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
                        .to_vec();
                }
                if crate::binary_field::opt_f_enabled() {
                    return binary_field::sumcheck_dot_round(message, &weights).to_vec();
                }
                let mut coefficients: [ProductSum; 2] = Default::default();
                for (f, w) in pairs.iter().zip(w_pairs) {
                    coefficients[0].add(f[0], w[0]);
                    coefficients[1].add(f[1] + f[0], w[1] + w[0]);
                }
                coefficients.map(ProductSum::sum).to_vec()
            })?;
            transcript.work(security.fold_work, Work::Fold)?;
            let x = transcript.challenger.field();
            // At zero the first fold would keep the first word of each pair
            // and drop the second. Rejecting that challenge spares the
            // masking argument the case. It is safe: the verifier only
            // becomes stricter, and an honest prover draws zero with
            // probability 2^-128.
            if initial_fold && x == F::ZERO {
                return None;
            }
            fold_point.push(x);
            // The constant term and quadratic coefficient determine the
            // linear term through h(0) + h(1) = claim.
            claim = polynomial[0] + x * (claim + (x + F::ONE) * polynomial[1]);
            if cfg!(feature = "experimental-circuit") && witness.is_some() {
                crate::multicore::join(
                    || bind_low(&mut weights, x),
                    || {
                        if let Some(state) = &mut witness {
                            bind_low_cow(&mut state.message, x);
                        }
                    },
                );
            } else {
                bind_low(&mut weights, x);
                if let Some(state) = &mut witness {
                    bind_low_cow(&mut state.message, x);
                }
            }

            transcript.work(security.batch_work, Work::Batch)?;
            let gamma = transcript.points(points.len() + 1);
            claim *= gamma[0];
            for (pair, &coeff) in deep_evaluations.as_chunks::<2>().0.iter().zip(&gamma[1..]) {
                claim += coeff * interpolate(pair[0], pair[1], x);
            }
            if factored {
                if !fold_factors.is_empty() {
                    for ((_, inner), &scale) in fold_factors.iter_mut().zip(&gamma[1..]) {
                        for p in inner.iter_mut() {
                            *p *= scale;
                        }
                    }
                    batch_interleaved_factors(
                        &mut weights,
                        gamma[0],
                        &fold_factors,
                        1 << factored_lanes_log,
                    );
                } else {
                    batch_interleaved(
                        &mut weights,
                        &gamma,
                        &points,
                        &basis,
                        log,
                        geometry.lanes_log - 1,
                    );
                }
            } else {
                batch_weights(&mut weights, &gamma, &deep_weights);
            }
        }

        let (next, final_message) = if level + 1 == policy.levels.len() {
            let message = transcript.fields(1 << log, || {
                witness.as_ref().unwrap().message.as_ref().to_vec()
            })?;
            if dot(&weights, &message) != claim {
                return None;
            }
            (None, Some(message))
        } else {
            let new_params = policy.params(level + 1, log);
            let new_security = policy.security(&new_params, level + 1);
            let new_oracle = match &witness {
                Some(state) => Some(commit(new_params, &state.message)?),
                None => None,
            };
            let new_root =
                transcript.framed_bytes(1, || vec![new_oracle.as_ref().unwrap().root()])?[0];
            let pins: Vec<_> = transcript
                .points(new_security.binding_samples(log))
                .into_iter()
                .map(|z| basis.at(log, z))
                .collect();
            let pin_claims = transcript.fields(pins.len(), || {
                let message = &witness.as_ref().unwrap().message;
                pins.iter().map(|row| dot(message, row)).collect()
            })?;
            (
                Some((
                    new_params,
                    new_security,
                    new_root,
                    new_oracle,
                    pins,
                    pin_claims,
                )),
                None,
            )
        };

        transcript.work(policy.query_work, Work::Query)?;
        let indices = transcript.positions(security.queries, security.positions);
        let width = params.lanes();
        let fold_basis = equality_table(&fold_point);
        let query_values = || witness.as_ref().unwrap().oracle().rows(&indices);
        let opened = if let Some(message) = &final_message {
            let mut basis_scratch = vec![F::ZERO; 1 << log];
            transcript.final_rows(security.queries, &fold_basis, query_values, |j| {
                basis.scaled_at_into(
                    log,
                    F::from_bits(indices[j] as u128),
                    F::ONE,
                    &mut basis_scratch,
                );
                dot(message, &basis_scratch)
            })?
        } else {
            transcript.fields(security.queries * width, query_values)?
        };
        let hash_count = commitment::sibling_count(&indices, security.positions);
        let siblings = transcript.framed_bytes(hash_count, || {
            witness.as_ref().unwrap().oracle().open(&indices)
        })?;
        let salts = transcript.framed_bytes(indices.len(), || {
            witness.as_ref().unwrap().oracle().salts(&indices)
        })?;
        let leaf_hashes = hash_opened_leaves(&opened, &salts, width);
        if !commitment::verify(root, security.positions, &indices, &leaf_hashes, &siblings) {
            return None;
        }
        if final_message.is_some() && witness.is_none() {
            // The reconstructed lanes already enforce the fold relation.
            return Some(());
        }
        let folded_queries: Vec<_> = opened
            .chunks_exact(width)
            .map(|row| dot(row, &fold_basis))
            .collect();
        if let Some(message) = final_message {
            let mut basis_scratch = vec![F::ZERO; 1 << log];
            return indices
                .iter()
                .zip(folded_queries)
                .all(|(&i, expected)| {
                    basis.scaled_at_into(log, F::from_bits(i as u128), F::ONE, &mut basis_scratch);
                    dot(&message, &basis_scratch) == expected
                })
                .then_some(());
        }
        let (new_params, new_security, new_root, new_oracle, pins, pin_claims) = next?;
        transcript.work(new_security.batch_work, Work::Batch)?;
        let gamma = transcript.points(1 + pin_claims.len() + indices.len());
        let (pin_coefficients, query_coefficients) = gamma[1..].split_at(pin_claims.len());
        claim = gamma[0] * claim
            + dot(pin_coefficients, &pin_claims)
            + dot(query_coefficients, &folded_queries);
        batch_weights(&mut weights, &gamma[..1 + pins.len()], &pins);
        #[cfg(feature = "multicore")]
        let parallel_queries = cfg!(feature = "experimental-circuit")
            && indices.len() >= 8
            && (1usize << log) >= 1024
            && crate::multicore::current_num_threads() > 1;
        #[cfg(not(feature = "multicore"))]
        let parallel_queries = false;
        if parallel_queries {
            #[cfg(feature = "multicore")]
            {
                let len = 1usize << log;
                let num_chunks = crate::multicore::current_num_threads()
                    .min(indices.len() / 3)
                    .max(1);
                let chunk = indices.len().div_ceil(num_chunks);
                let use_f = crate::binary_field::opt_f_enabled();
                let partials: Vec<Vec<F>> = query_coefficients
                    .par_chunks(chunk)
                    .zip(indices.par_chunks(chunk))
                    .map(|(coeffs, idxs)| {
                        let mut acc = vec![F::ZERO; len];
                        if use_f {
                            let mut scratch = vec![F::ZERO; len];
                            for (&coeff, &i) in coeffs.iter().zip(idxs) {
                                basis.scaled_at_into(
                                    log,
                                    F::from_bits(i as u128),
                                    coeff,
                                    &mut scratch,
                                );
                                for (w, &v) in acc.iter_mut().zip(&scratch) {
                                    *w += v;
                                }
                            }
                        } else {
                            for (&coeff, &i) in coeffs.iter().zip(idxs) {
                                for (w, v) in acc.iter_mut().zip(basis.scaled_at(
                                    log,
                                    F::from_bits(i as u128),
                                    coeff,
                                )) {
                                    *w += v;
                                }
                            }
                        }
                        acc
                    })
                    .collect();
                for part in partials {
                    for (weight, value) in weights.iter_mut().zip(part) {
                        *weight += value;
                    }
                }
            }
        } else if crate::binary_field::opt_f_enabled() {
            let mut scratch = vec![F::ZERO; 1 << log];
            for (&coeff, i) in query_coefficients.iter().zip(indices) {
                basis.scaled_at_into(log, F::from_bits(i as u128), coeff, &mut scratch);
                for (weight, &value) in weights.iter_mut().zip(&scratch) {
                    *weight += value;
                }
            }
        } else {
            for (&coeff, i) in query_coefficients.iter().zip(indices) {
                for (weight, value) in
                    weights
                        .iter_mut()
                        .zip(basis.scaled_at(log, F::from_bits(i as u128), coeff))
                {
                    *weight += value;
                }
            }
        }
        params = new_params;
        root = new_root;
        if let Some(state) = &mut witness {
            state.switched = Some(new_oracle?);
        }
    }
    None
}

pub(super) fn prove(
    policy: &Policy,
    claim: PackedClaim<'_>,
    message: &[F],
    oracle: &Oracle,
) -> Option<Vec<u8>> {
    #[cfg(feature = "std")]
    let start = std::env::var_os("HALO2_BITZ_OPENING_TIMINGS")
        .is_some()
        .then(Instant::now);
    let witness = Witness {
        message: Cow::Borrowed(message),
        initial: oracle,
        switched: None,
    };
    let mut transcript = Transcript::new(Wire::Prove(Vec::new()));
    #[cfg(feature = "std")]
    {
        transcript.grinding = start.map(|_| [Duration::ZERO; 3]);
    }
    prove_or_verify(policy, claim, &mut transcript, Some(witness))?;
    #[cfg(feature = "std")]
    if let (Some(start), Some([fold, batch, query])) = (start, transcript.grinding) {
        eprintln!(
            "beep_opening total_ms={:.3} fold_grind_ms={:.3} batch_grind_ms={:.3} query_grind_ms={:.3}",
            start.elapsed().as_secs_f64() * 1e3,
            fold.as_secs_f64() * 1e3,
            batch.as_secs_f64() * 1e3,
            query.as_secs_f64() * 1e3,
        );
    }
    let Wire::Prove(proof) = transcript.wire else {
        unreachable!()
    };
    Some(proof)
}

pub(super) fn verify(policy: &Policy, claim: PackedClaim<'_>, proof: &[u8]) -> bool {
    let mut transcript = Transcript::new(Wire::Verify(proof));
    let ok = if cfg!(feature = "experimental-circuit") {
        verify_deferred(policy, claim, &mut transcript).is_some()
    } else {
        prove_or_verify(policy, claim, &mut transcript, None).is_some()
    };
    ok && matches!(transcript.wire, Wire::Verify([]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn factored_batch_matches_full_interleaved_rows() {
        let log = 9;
        let basis = NovelBasis::new(log);
        let points = [
            F::ZERO,
            F::ONE,
            F::from_bits(0xbeef),
            F::from_bits(u128::MAX),
        ];
        let gamma = [
            F::from_bits(77),
            F::ONE,
            F::ZERO,
            F::from_bits(404),
            F::from_bits(999),
        ];
        for lanes_log in [0, 3, 4] {
            for n in 1..=points.len() {
                let mut expected: Vec<_> = (0..1 << log).map(|i| F::from_bits(i as u128)).collect();
                let mut actual = expected.clone();
                let rows: Vec<_> = points[..n]
                    .iter()
                    .map(|&z| {
                        let base = (0..lanes_log).fold(z, |x, _| x * x);
                        let mut powers = vec![F::ONE];
                        for i in 1..1 << lanes_log {
                            powers.push(powers[i - 1] * z);
                        }
                        basis
                            .at(log - lanes_log, base)
                            .into_iter()
                            .flat_map(|x| powers.iter().map(move |&y| x * y))
                            .collect()
                    })
                    .collect();
                batch_weights(&mut expected, &gamma[..=n], &rows);
                batch_interleaved(
                    &mut actual,
                    &gamma[..=n],
                    &points[..n],
                    &basis,
                    log,
                    lanes_log,
                );
                assert_eq!(actual, expected);
            }
        }
    }

    #[test]
    #[should_panic(expected = "power-of-two domain")]
    fn query_bound_refuses_a_domain_that_is_not_a_power_of_two() {
        independent_queries(15, 8, 5);
    }

    #[test]
    #[should_panic(expected = "proper agreement set")]
    fn query_bound_refuses_full_agreement() {
        independent_queries(16, 16, 5);
    }

    #[test]
    #[should_panic(expected = "batched rows differ in length")]
    fn batch_weights_refuses_a_longer_row() {
        let mut weights = vec![F::ONE; 2];
        batch_weights(&mut weights, &[F::ONE, F::ONE], &[vec![F::ONE; 3]]);
    }

    // The verifier reaches `dot` and `batch_weights` only with lengths fixed
    // by the policy and the binding type. Claims of the wrong length and
    // short or garbage proofs must be rejected, not panic.
    #[test]
    fn verify_rejects_malformed_claims_and_proofs_without_panicking() {
        let policy = Policy::new(16, [6, 7], 18, 4, 33_427, None).unwrap();
        let binding = Binding {
            mixer_seed: [1; 32],
            values: [2; BINDING_BYTES],
        };
        let claim = |weights: Vec<F>| PackedClaim {
            root: [3; size_of::<Hash>()],
            binding: &binding,
            context: [4; 32],
            weights,
            target: F::ONE,
        };
        let words = policy.data_words;
        for len in [0, words - 1, words + 1] {
            assert!(!verify(&policy, claim(vec![F::ONE; len]), &[]));
        }
        for proof in [&[][..], &[0; 7], &[0; 4096], &[0xff; 4096]] {
            assert!(!verify(&policy, claim(vec![F::ONE; words]), proof));
        }
    }

    #[test]
    fn compact_recovery_geometry_matches_the_size_model() {
        let policy = Policy::new(16, [6, 7], 18, 4, 33_427, None).unwrap();
        let first = policy.initial_params();
        let second = policy.params(1, 12);
        assert_eq!(first.message_log, 16);
        assert_eq!(policy.final_log(), 8);
        assert_eq!(policy.security(&first, 0).queries, 39);
        assert_eq!(policy.security(&second, 1).queries, 34);
        assert_eq!(policy.view_count(), 1496);
    }

    #[test]
    fn smaller_compact_profile_counts_distinct_queries_and_mask_views() {
        let default = Policy::new(15, [6, 8], 18, 3, 30_000, None).unwrap();
        let smaller = Policy::new(15, [6, 8], 18, 3, 30_100, Some([14, 10])).unwrap();
        assert_eq!(default.frame(), [0xcf, 18, 4, 6, 3, 8]);
        assert_eq!(smaller.frame(), [0xcf, 18, 4, 0x76, 3, 0x38]);
        assert_eq!(smaller.packed_words(), default.packed_words());
        assert_eq!(smaller.final_log(), default.final_log());
        assert_eq!(default.view_count(), 1182);
        assert_eq!(smaller.view_count(), 1136);

        let first = smaller.security(&smaller.initial_params(), 0);
        let second = smaller.security(&smaller.params(1, 11), 1);
        assert_eq!((first.queries, second.queries), (37, 28));
        // The opening carries 1,134 fields, 18 nonces, one new root and
        // 65 salts. The two trees need 15..=434 and 12..=312 siblings.
        let fixed = 1_134 * 16 + 18 * 8 + size_of::<Hash>() + 65 * 32;
        let min = fixed + (15 + 12) * size_of::<Hash>();
        let max = fixed + (434 + 312) * size_of::<Hash>();
        assert!(smaller.accepts_proof_len(min));
        assert!(smaller.accepts_proof_len(max));
        for bad_len in [
            min - size_of::<Hash>(),
            min + 1,
            max - 1,
            max + size_of::<Hash>(),
        ] {
            assert!(!smaller.accepts_proof_len(bad_len));
        }
        assert_eq!((first.list, second.list), (4780, 430));
        assert_eq!((first.fold_work, second.fold_work), (17, 16));
        assert_eq!((first.batch_work, second.batch_work), (13, 9));
        assert_eq!(
            [14, 13, 12, 11].map(|log| first.fold_samples(log)),
            [6, 6, 5, 5]
        );
        assert_eq!([10, 9, 8].map(|log| second.fold_samples(log)), [5, 5, 5]);
        assert!(Policy::new(15, [6, 8], 18, 3, 30_000, Some([15, 10])).is_none());
    }

    #[test]
    fn default_threshold_and_query_count_are_exact() {
        // sqrt(1/64) + 1/256 is 33/256 of the positions.
        assert_eq!(default_johnson(1 << 17, 6), ((1 << 17) - (33 << 9), 1009));
        // An irrational square root rounds the agreement count up.
        assert_eq!(default_johnson(1 << 12, 5), (3355, 717));
        // A power-of-two fraction meets the target with equality.
        assert_eq!(independent_queries(16, 8, 5), 5);
        assert_eq!(independent_queries(16, 4, 5), 3);
        // 111 bits divided by the bits per query is 44.99993.
        assert_eq!(independent_queries(1 << 12, (1 << 12) - 3355, 111), 45);
    }

    #[test]
    fn distinct_query_bound_handles_exact_thresholds_and_exhaustion() {
        assert_eq!(distinct_queries(16, 8, 1), 1);
        assert_eq!(distinct_queries(16, 8, 2), 2);
        assert_eq!(distinct_queries(16, 1, 10), 2);
    }

    #[test]
    fn final_rows_reconstruct_the_same_transcript() {
        let weights = [F::ZERO, F::from_bits(11), F::from_bits(3), F::ONE];
        let values: Vec<_> = (1..=8).map(F::from_bits).collect();
        let expected = |i: usize| dot(&values[i * 4..(i + 1) * 4], &weights);
        let mut prover = Transcript::new(Wire::Prove(Vec::new()));
        assert_eq!(
            prover.final_rows(2, &weights, || values.clone(), expected),
            Some(values.clone())
        );
        let Wire::Prove(encoded) = prover.wire else {
            unreachable!()
        };
        assert_eq!(encoded.len(), 6 * size_of::<F>());
        let mut verifier = Transcript::new(Wire::Verify(&encoded));
        assert_eq!(
            verifier.final_rows(2, &weights, || unreachable!(), expected),
            Some(values.clone())
        );
        assert!(matches!(verifier.wire, Wire::Verify([])));
        assert_eq!(prover.challenger.field(), verifier.challenger.field());
        let mut truncated = Transcript::new(Wire::Verify(&encoded[..encoded.len() - 1]));
        assert!(
            truncated
                .final_rows(2, &weights, || unreachable!(), expected)
                .is_none()
        );
    }

    #[test]
    fn absorb_extended_weights_matches_dense_absorb_fields() {
        for (words, active, final_lanes) in [
            (8192, 6144, 128),  // zero_gap == 0
            (8192, 5761, 128),  // zero_gap == 383 (< 512)
            (16384, 5761, 128), // zero_gap == 8575 (> 4096)
        ] {
            let layout = compact_mask::Layout {
                active,
                words,
                final_lanes,
            };
            let seed = [0x5a; 32];
            let weights: Vec<F> = (0..active)
                .map(|i| F::from_bits(((i as u128) + 1).wrapping_mul(0x1234_5678_9abc)))
                .collect();
            let extended = layout.extend_weights(&weights, &seed).unwrap();
            let pads = layout.extend_weights_pads(&weights, &seed).unwrap();
            let zero_gap = words - active - compact_mask::PAD_WORDS;

            let mut expected = Blake2sTranscript::with_domain("test extended weights");
            expected.absorb_fields(&extended);

            let mut actual = Blake2sTranscript::with_domain("test extended weights");
            absorb_extended_weights(&mut actual, &pads, zero_gap, &weights);

            assert_eq!(actual.fields(4), expected.fields(4));
        }
    }

    #[test]
    fn deferred_weights_materialize_matches_eager_folding_and_edge_cases() {
        let mut rng = 0x1234_5678_9abc_def0_u128;
        let mut next_f = || {
            rng = rng.wrapping_mul(0x9e37_79b9_7f4a_7c15_6c62_272e_07bb_0142) ^ (rng >> 61) ^ 1;
            F::from_bits(rng)
        };

        for (packed_log, second_fold_log, data_words) in
            [(13, 3, 5761), (13, 4, 5500), (13, 3, 6144)]
        {
            let policy = Policy::new(
                packed_log,
                [6, 8],
                0,
                second_fold_log,
                data_words,
                Some([14, 10]),
            )
            .unwrap();
            let basis = NovelBasis::new(packed_log);
            let seed = [0x77; 32];
            let active_weights: Vec<F> = (0..data_words).map(|_| next_f()).collect();
            let layout = policy.mask_layout();
            let pads = layout.extend_weights_pads(&active_weights, &seed).unwrap();
            let initial_dense = layout.extend_weights(&active_weights, &seed).unwrap();

            // Test normal challenges plus zero gamma[0] at every step and x/z edge cases.
            let total_batches = 1 + FIRST_FOLD_LOG + 1 + second_fold_log;
            let zero_cases: Vec<Option<usize>> = std::iter::once(None)
                .chain((0..total_batches).map(Some))
                .collect();

            for &zero_batch in &zero_cases {
                let mut eager = initial_dense.clone();
                let mut deferred = DeferredWeights::new();
                let mut batch_idx = 0usize;
                let mut log = packed_log;

                // Initial binding pins.
                let init_pins = vec![F::ZERO, next_f()];
                let mut gamma = vec![next_f(), next_f(), next_f()];
                if zero_batch == Some(batch_idx) {
                    gamma[0] = F::ZERO;
                }
                batch_idx += 1;
                batch_interleaved(
                    &mut eager,
                    &gamma,
                    &init_pins,
                    &basis,
                    log,
                    policy.levels[0].lanes_log,
                );
                let step = deferred.begin_batch(gamma[0]);
                deferred.push_interleaved(
                    step,
                    policy.levels[0].lanes_log,
                    &init_pins,
                    &gamma[1..],
                );

                for (level, geometry) in policy.levels.iter().enumerate() {
                    for fold in 0..geometry.lanes_log {
                        log -= 1;
                        let initial_fold = level == 0 && fold == 0;
                        let points = vec![F::ZERO, F::ONE, next_f(), next_f()];
                        let x = match (level, fold) {
                            (0, 1) => F::ZERO,
                            (0, 2) => F::ONE,
                            _ => next_f(),
                        };
                        bind_low(&mut eager, x);
                        deferred.push_fold(x);

                        let mut gamma: Vec<F> = (0..=points.len()).map(|_| next_f()).collect();
                        if zero_batch == Some(batch_idx) {
                            gamma[0] = F::ZERO;
                        }
                        batch_idx += 1;
                        let step = deferred.begin_batch(gamma[0]);
                        if initial_fold {
                            batch_interleaved(
                                &mut eager,
                                &gamma,
                                &points,
                                &basis,
                                log,
                                geometry.lanes_log - 1,
                            );
                            deferred.push_interleaved(
                                step,
                                geometry.lanes_log - 1,
                                &points,
                                &gamma[1..],
                            );
                        } else {
                            let rows: Vec<_> = points.iter().map(|&z| basis.at(log, z)).collect();
                            batch_weights(&mut eager, &gamma, &rows);
                            deferred.push_basis(step, &points, &gamma[1..]);
                        }
                    }

                    if level + 1 < policy.levels.len() {
                        let pin_points = vec![next_f(), F::ONE];
                        let indices = vec![0usize, 1, 7, 19, 1024, 4095];
                        let mut gamma: Vec<F> = (0..1 + pin_points.len() + indices.len())
                            .map(|_| next_f())
                            .collect();
                        if zero_batch == Some(batch_idx) {
                            gamma[0] = F::ZERO;
                        }
                        batch_idx += 1;
                        let (pin_coeffs, query_coeffs) = gamma[1..].split_at(pin_points.len());
                        let pin_rows: Vec<_> =
                            pin_points.iter().map(|&z| basis.at(log, z)).collect();
                        batch_weights(&mut eager, &gamma[..1 + pin_points.len()], &pin_rows);
                        for (&coeff, &idx) in query_coeffs.iter().zip(&indices) {
                            for (w, v) in eager.iter_mut().zip(basis.scaled_at(
                                log,
                                F::from_bits(idx as u128),
                                coeff,
                            )) {
                                *w += v;
                            }
                        }
                        let step = deferred.begin_batch(gamma[0]);
                        deferred.push_basis(step, &pin_points, pin_coeffs);
                        deferred.push_query_basis(step, &indices, query_coeffs);
                    }
                }

                let actual = deferred.materialize(
                    &pads,
                    &active_weights,
                    policy.packed_words(),
                    log,
                    &basis,
                );
                assert_eq!(
                    actual, eager,
                    "mismatch for packed_log={packed_log} second_fold_log={second_fold_log} data_words={data_words} zero_batch={zero_batch:?}"
                );
            }
        }
    }

    #[test]
    fn deferred_verify_matches_eager_verify_end_to_end() {
        let policy = Policy::new(13, [5, 6], 4, 3, 5761, Some([10, 10])).unwrap();
        let data: Vec<F> = (0..policy.data_words)
            .map(|i| F::from_bits(((i as u128) + 7).wrapping_mul(0x55aa_1337_beef)))
            .collect();
        let weights: Vec<F> = (0..policy.data_words)
            .map(|i| F::from_bits(((i as u128) + 3).wrapping_mul(0x9911_cafe_babe)))
            .collect();
        let target = dot(&data, &weights);
        let (message, mixer_seed) = policy.prepare_message(&data).unwrap();
        let oracle = commit(policy.initial_params(), &message).unwrap();
        let root = oracle.root();
        let binding = policy.bind(root, &message, mixer_seed);
        let context = [0xab; 32];

        let make_claim = || PackedClaim {
            root,
            binding: &binding,
            context,
            weights: weights.clone(),
            target,
        };
        let proof = prove(&policy, make_claim(), &message, &oracle).unwrap();

        let mut eager_t = Transcript::new(Wire::Verify(&proof));
        assert!(prove_or_verify(&policy, make_claim(), &mut eager_t, None).is_some());
        assert!(matches!(eager_t.wire, Wire::Verify([])));

        let mut deferred_t = Transcript::new(Wire::Verify(&proof));
        assert!(verify_deferred(&policy, make_claim(), &mut deferred_t).is_some());
        assert!(matches!(deferred_t.wire, Wire::Verify([])));
        assert!(verify(&policy, make_claim(), &proof));

        // Tampering target or proof must fail both paths.
        let mut bad_claim = make_claim();
        bad_claim.target += F::ONE;
        let mut deferred_bad = Transcript::new(Wire::Verify(&proof));
        assert!(verify_deferred(&policy, bad_claim, &mut deferred_bad).is_none());

        let mut bad_proof = proof.clone();
        *bad_proof.last_mut().unwrap() ^= 1;
        assert!(!verify(&policy, make_claim(), &bad_proof));
        let mut trailing = proof;
        trailing.push(0);
        assert!(!verify(&policy, make_claim(), &trailing));
    }

    #[test]
    fn parallel_bind_low_and_batch_weights_match_scalar_reference() {
        let len = 16384usize;
        let x = F::from_bits(0x1357_9bdf_2468_ace0);
        let initial: Vec<F> = (0..len)
            .map(|i| F::from_bits(((i as u128) + 11).wrapping_mul(0xfeed_face)))
            .collect();

        let expected_bind: Vec<F> = (0..len / 2)
            .map(|i| interpolate(initial[2 * i], initial[2 * i + 1], x))
            .collect();
        let mut actual_bind = initial.clone();
        bind_low(&mut actual_bind, x);
        assert_eq!(actual_bind, expected_bind);

        let rows: Vec<Vec<F>> = (0..5)
            .map(|r| {
                (0..len)
                    .map(|i| F::from_bits(((i + r * 31) as u128 + 1).wrapping_mul(0x3333_7777)))
                    .collect()
            })
            .collect();
        let gamma: Vec<F> = (0..=rows.len())
            .map(|i| F::from_bits((i as u128 + 5).wrapping_mul(0xabcd_ef01)))
            .collect();
        let mut expected_batch = initial.clone();
        for (i, w) in expected_batch.iter_mut().enumerate() {
            let mut sum = gamma[0] * *w;
            for (&c, row) in gamma[1..].iter().zip(&rows) {
                sum += c * row[i];
            }
            *w = sum;
        }
        let mut actual_batch = initial;
        batch_weights(&mut actual_batch, &gamma, &rows);
        assert_eq!(actual_batch, expected_batch);
    }

    #[test]
    fn factored_prover_fold_matches_dense_basis() {
        let log = 10usize;
        let lanes_log = 3usize;
        let lanes = 1 << lanes_log;
        let row_lanes = 2 * lanes;
        let basis = NovelBasis::new(log);
        let message: Vec<F> = (0..1 << (log + 1))
            .map(|i| F::from_bits((i as u128 + 1).wrapping_mul(0x7171_3131)))
            .collect();
        let points = [
            F::ZERO,
            F::ONE,
            F::from_bits(0x1234_5678_9abc_def0),
            F::from_bits(u128::MAX),
        ];
        let gamma = [
            F::from_bits(0x9999),
            F::from_bits(0x1111),
            F::ZERO,
            F::ONE,
            F::from_bits(0xdead_beef),
        ];

        let dense_rows: Vec<Vec<F>> = points.iter().map(|&z| basis.at(log, z)).collect();
        let (pairs, _) = message.as_chunks::<2>();
        let expected_evals: Vec<F> = dense_rows
            .iter()
            .flat_map(|row| binary_field::dot_interleaved_pairs(pairs, row))
            .collect();

        let mut factors: Vec<(Vec<F>, Vec<F>)> = points
            .iter()
            .map(|&z| basis.split_factors(log, lanes_log, z, F::ONE))
            .collect();
        let mut lane_sums = vec![F::ZERO; row_lanes];
        let actual_evals: Vec<F> = factors
            .iter()
            .flat_map(|(outer, inner)| {
                binary_field::evaluate_rows_kernel(&message, outer, row_lanes, &mut lane_sums);
                binary_field::dot_interleaved_pairs(lane_sums.as_chunks::<2>().0, inner)
            })
            .collect();
        assert_eq!(actual_evals, expected_evals);

        let mut expected_weights: Vec<F> = (0..1 << log)
            .map(|i| F::from_bits((i as u128 + 5).wrapping_mul(0x4242)))
            .collect();
        let mut actual_weights = expected_weights.clone();
        batch_weights(&mut expected_weights, &gamma, &dense_rows);
        for ((_, inner), &scale) in factors.iter_mut().zip(&gamma[1..]) {
            for p in inner.iter_mut() {
                *p *= scale;
            }
        }
        batch_interleaved_factors(&mut actual_weights, gamma[0], &factors, lanes);
        assert_eq!(actual_weights, expected_weights);
    }

    #[test]
    fn fused_deep_and_sumcheck_and_bind_low_cow_match_reference() {
        for (log, lanes_log, initial_fold) in [(13, 3, true), (12, 3, false)] {
            let basis = NovelBasis::new(log);
            let row_lanes = 1 << (lanes_log + 1);
            let message: Vec<F> = (0..1 << (log + 1))
                .map(|i| F::from_bits(((i as u128) + 3).wrapping_mul(0x55aa_1337_beef)))
                .collect();
            let weights: Vec<F> = (0..1 << (log + 1))
                .map(|i| F::from_bits(((i as u128) + 7).wrapping_mul(0x9911_cafe_babe)))
                .collect();
            let points = [
                F::ZERO,
                F::ONE,
                F::from_bits(0x1234_5678_9abc_def0),
                F::from_bits(0xfedc_ba98_7654_3210),
                F::from_bits(u128::MAX),
            ];
            let factors: Vec<(Vec<F>, Vec<F>)> = points
                .iter()
                .map(|&z| {
                    if initial_fold {
                        interleaved_factors(&basis, log, lanes_log, z, F::ONE)
                    } else {
                        basis.split_factors(log, lanes_log, z, F::ONE)
                    }
                })
                .collect();

            let (actual_deep, actual_poly) =
                fused_deep_and_sumcheck(&message, &weights, &factors, row_lanes);

            let mut lane_sums = vec![F::ZERO; row_lanes];
            let expected_deep: Vec<F> = factors
                .iter()
                .flat_map(|(outer, powers)| {
                    binary_field::evaluate_rows_kernel(&message, outer, row_lanes, &mut lane_sums);
                    binary_field::dot_interleaved_pairs(lane_sums.as_chunks::<2>().0, powers)
                })
                .collect();
            let expected_poly = binary_field::sumcheck_dot_round(&message, &weights);

            assert_eq!(actual_deep, expected_deep);
            assert_eq!(actual_poly, expected_poly);

            let x = F::from_bits(0x3141_5926_5358_9793);
            let mut cow = Cow::Borrowed(message.as_slice());
            bind_low_cow(&mut cow, x);
            let cow_out = cow.into_owned();
            let mut owned = message;
            bind_low(&mut owned, x);
            assert_eq!(cow_out, owned);
        }
    }
}
