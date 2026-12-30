//! The scalar BEEP opening, with two groups of folds and a dense
//! public basis for its packed inner-product claim.

use alloc::{collections::BTreeSet, vec, vec::Vec};
#[cfg(feature = "std")]
use std::time::{Duration, Instant};

#[cfg(feature = "std")]
use rand::{TryRng, rngs::SysRng};

use super::{
    commitment::{self, Code, Hash, NovelBasis, Oracle, Seed},
    ring_switch::PackedWeights,
};
use crate::{
    binary_field::{self, F128 as F, ProductSum, dot, equality_table, interpolate},
    multicore::prelude::*,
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
const MAX_SECOND_FOLD_LOG: usize = 4;
// The transcript frame binds the compact mask and the trailing-zero layout.
const COMPACT_MASK_FLAGS: u8 = 0b1110_0000;
const BINDING_SAMPLES: usize = 2;
const BINDING_BYTES: usize = BINDING_SAMPLES * size_of::<F>();
const OPENING_DOMAIN: &str = "Halo2 BEEP opening v1";
pub(crate) struct Binding {
    /// Public seed for the pad indices and multipliers used to mask the witness.
    pub(crate) masking_seed: Seed,
    pub(crate) values: [u8; BINDING_BYTES],
}

impl Binding {
    pub(crate) fn absorb(&self, transcript: &mut Blake2sTranscript) {
        transcript.absorb_slice(&self.masking_seed);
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
    #[cfg(test)]
    agreement: usize,
    list: usize,
    fold_work: usize,
    batch_work: usize,
    queries: usize,
    fold_sample_bits: usize,
}

/// Whether the leaves of the tree at `level` carry a salt.
///
/// A multiproof publishes the leaf hashes of rows that stay closed. In the
/// first tree the compact mask alone hides those rows. The argument for that
/// doesn't cover the second tree, so its leaves carry salts.
const fn salted(level: usize) -> bool {
    level > 0
}

fn ceil_log2(x: usize) -> usize {
    usize::BITS as usize - (x - 1).leading_zeros() as usize
}

impl Policy {
    /// Build the compact masking policy and check that its mask budget
    /// covers the number of disclosed linear functions with a row to spare.
    ///
    /// The first tree's leaves carry no salt, so its multiproof also publishes
    /// unsalted hashes of rows that stay closed. The spare row keeps the
    /// disclosed values from accounting for every pad. See [`salted`].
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
            || !(3..=MAX_SECOND_FOLD_LOG).contains(&second_fold_log)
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
            || policy.view_count() + policy.closed_row_reserve() > compact_mask::PAD_WORDS
        {
            return None;
        }
        Some(policy)
    }

    /// The pads held back from the disclosed linear functions: as many as a
    /// row of the unsalted first tree has words.
    fn closed_row_reserve(&self) -> usize {
        1 << self.levels[0].lanes_log
    }

    pub(crate) fn packed_words(&self) -> usize {
        1 << self.packed_log
    }

    pub(crate) fn query_counts(&self) -> [usize; 2] {
        let mut log = self.packed_log;
        core::array::from_fn(|level| {
            let params = self.params(level, log);
            log -= params.lanes_log;
            self.security(&params, level).queries
        })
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
                self.final_message_words()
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
        // Each queried row of a salted tree carries its salt. Only the
        // multiproof sibling count depends on the transcript and is checked
        // exactly in verify.
        let mut min = 0;
        let mut max = 0;
        let mut log = self.packed_log;
        for (level, geometry) in self.levels.iter().enumerate() {
            let security = self.security(&self.params(level, log), level);
            let (lo, hi) = commitment::sibling_bounds(security.queries, security.positions);
            if salted(level) {
                fixed += security.queries * size_of::<Seed>();
            }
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

    fn final_message_words(&self) -> usize {
        let layout = self.mask_layout();
        layout.message_end() / layout.final_lanes
    }

    fn code_dimension(&self, params: &Code) -> usize {
        // Contiguous folds divide the zero suffix by the cumulative fold
        // factor. Each lane then reads coefficients from that shorter prefix.
        self.mask_layout().message_end()
            >> (self.packed_log - params.message_log + params.lanes_log)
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
        let masking_seed = random_seed()?;
        Some((self.mask_layout().mask(words, &masking_seed)?, masking_seed))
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
        // The occupied words fix each level's code dimension, and with it
        // the list bounds, work bits and query counts.
        digest.update(&(self.data_words as u64).to_le_bytes());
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
    pub(super) fn bind(&self, root: Hash, message: &[F], masking_seed: Seed) -> Binding {
        if crate::binary_field::opt_f_enabled() {
            let basis = NovelBasis::new(self.packed_log);
            let lanes_log = self.levels[0].lanes_log;
            let lanes = 1 << lanes_log;
            let points = self.binding_points(root, &masking_seed);
            let evaluate = |&z: &F| {
                let mut lane_sums = vec![F::ZERO; lanes];
                let (outer, powers) =
                    interleaved_factors(&basis, self.packed_log, lanes_log, z, F::ONE);
                binary_field::evaluate_rows_kernel(message, &outer, lanes, &mut lane_sums);
                dot(&lane_sums, &powers).to_bytes()
            };
            // Each sample reads the message and nothing of the other.
            let samples: Vec<_> = if beside(message.len()) {
                points.as_slice().into_par_iter().map(evaluate).collect()
            } else {
                points.iter().map(evaluate).collect()
            };
            let mut values = [0; BINDING_BYTES];
            values.as_chunks_mut().0.copy_from_slice(&samples);
            return Binding {
                masking_seed,
                values,
            };
        }
        let weights = self.binding_weights(root, &NovelBasis::new(self.packed_log), &masking_seed);
        let mut values = [0; BINDING_BYTES];
        for (dst, row) in values.as_chunks_mut().0.iter_mut().zip(weights) {
            *dst = dot(message, &row).to_bytes();
        }
        Binding {
            masking_seed,
            values,
        }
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
                johnson(positions, self.code_dimension(params), logs[level])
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
            #[cfg(test)]
            agreement: positions - bad_positions,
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
fn johnson(positions: usize, dimension: usize, slack_log: u8) -> (usize, usize) {
    let positions = positions as u128;
    let dimension = dimension as u128;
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

const QUERY_BOUND_PRECISION: u32 = u64::BITS;
const QUERY_BOUND_UNIT: u128 = 1 << QUERY_BOUND_PRECISION;

/// Yield an upper bound after each successive distinct query. Each
/// (mantissa, exponent) represents mantissa / (unit * 2^exponent).
/// The probability is zero once the number of queries exceeds agreement.
fn distinct_query_bounds(
    positions: usize,
    agreement: usize,
) -> impl Iterator<Item = (u128, usize)> {
    (0..agreement).scan((QUERY_BOUND_UNIT, 0), move |(mantissa, exponent), i| {
        // The next conditional probability is (agreement - i)/(positions - i).
        // Round upward before normalizing so the bound stays conservative.
        *mantissa = (*mantissa * (agreement - i) as u128).div_ceil((positions - i) as u128);
        let shift = QUERY_BOUND_PRECISION - mantissa.ilog2();
        *mantissa <<= shift;
        *exponent += shift as usize;
        Some((*mantissa, *exponent))
    })
}

/// The least positive query count whose bound is at most 2^-required_bits.
fn distinct_queries(positions: usize, agreement: usize, required_bits: usize) -> usize {
    distinct_query_bounds(positions, agreement)
        .position(|(mantissa, exponent)| {
            exponent > required_bits || (exponent == required_bits && mantissa == QUERY_BOUND_UNIT)
        })
        .map_or(agreement + 1, |index| index + 1)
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
    if crate::binary_field::opt_f_enabled() {
        // A run of whole rows reads its own stretch of each outer factor.
        const ROWS: usize = 1 << 9;
        let lanes = 1 << lanes_log;
        if beside(weights.len()) && weights.len() > ROWS * lanes {
            weights
                .par_chunks_mut(ROWS * lanes)
                .enumerate()
                .for_each(|(run, weights)| {
                    let first = run * ROWS;
                    let factors: Vec<_> = factors
                        .iter()
                        .map(|(outer, powers)| {
                            let outer = outer[first..first + weights.len() / lanes].to_vec();
                            (outer, powers.clone())
                        })
                        .collect();
                    binary_field::batch_interleaved_kernel(weights, gamma[0], &factors, lanes);
                });
            return;
        }
        binary_field::batch_interleaved_kernel(weights, gamma[0], &factors, lanes);
        return;
    }
    for (i, chunk) in weights.chunks_exact_mut(1 << lanes_log).enumerate() {
        for (j, w) in chunk.iter_mut().enumerate() {
            let mut sum = ProductSum::default();
            sum.add(gamma[0], *w);
            for (outer, powers) in &factors {
                sum.add(outer[i], powers[j]);
            }
            *w = sum.sum();
        }
    }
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
            challenger: Blake2sTranscript::with_domain(OPENING_DOMAIN),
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
        expected: impl Fn(usize) -> F,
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

/// Whether rows of `len` words, one for each sampled point, are worth
/// handing to the workers one at a time. Short rows cost less than that.
fn beside(len: usize) -> bool {
    const MIN_WORDS: usize = 1 << 12;
    len >= MIN_WORDS && crate::multicore::current_num_threads() > 1 && !crate::lowmem::active()
}

fn batch_weights(weights: &mut [F], gamma: &[F], rows: &[Vec<F>]) {
    let (&weight, coefficients) = gamma.split_first().unwrap();
    assert_eq!(coefficients.len(), rows.len());
    // A longer row would have its tail ignored. One length check per row.
    assert!(
        rows.iter().all(|row| row.len() == weights.len()),
        "batched rows differ in length from the weights"
    );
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

/// One structured row that the verifier has batched into its weights but
/// not expanded: `coefficient` times the evaluation row at `point`.
///
/// The row has `1 << log` entries when it is batched. Entry i is the
/// product of the row's tensor factors at the set bits of i. The factors
/// are z, z^2, ..., z^(2^(lanes_log - 1)) for the lanes of an interleaved
/// row, followed by the novel basis factors S_0, S_1, ... at
/// z^(2^lanes_log). An ordinary novel basis row has `lanes_log` zero.
struct DeferredRow {
    point: F,
    coefficient: F,
    /// The number of folds made before the row was batched. The row takes
    /// part in the later folds only.
    depth: usize,
    log: usize,
    lanes_log: usize,
}

/// The verifier's weights, with the rows it batches kept as tensor factors.
///
/// The verifier reads its weights once, in the terminal check. Batching
/// and folding are both linear, and folding the low bit of a row of tensor
/// factors takes one factor r out of it as the scalar (1 - x) + x r. So
/// only the statement's weights have to be folded as a vector.
///
/// Let w be the weights that batching every row densely would give after
/// the folds x_0, ..., x_(d-1), and write F_x for the fold at x. Then
///
///   w = scale * base + sum_i coefficient_i * F_(x_(d-1)) ... F_(x_(a_i)) B_i
///
/// where `base` is the statement's weights after the same d folds, B_i is
/// row i as it was batched and a_i is its depth. A batch multiplies
/// `scale` and every coefficient by its first coefficient and appends its
/// rows with their own coefficients. A fold binds `base` and records x.
/// Neither step divides, so zero coefficients, points and factors need no
/// special case.
///
/// The policy fixes how many rows are batched, so a proof cannot grow
/// this state.
struct DeferredWeights {
    base: Vec<F>,
    scale: F,
    folds: Vec<F>,
    rows: Vec<DeferredRow>,
}

impl DeferredWeights {
    fn new(base: Vec<F>) -> Self {
        Self {
            base,
            scale: F::ONE,
            folds: Vec::new(),
            rows: Vec::new(),
        }
    }

    /// Replace the weights w with gamma[0] * w + sum_i gamma[i + 1] * B_i,
    /// where B_i is the row with `1 << log` entries at `points[i]`.
    fn batch(&mut self, gamma: &[F], points: &[F], log: usize, lanes_log: usize) {
        assert_eq!(self.base.len(), 1 << log);
        assert!(lanes_log <= log);
        let (&scale, coefficients) = gamma.split_first().unwrap();
        assert_eq!(coefficients.len(), points.len());
        self.scale *= scale;
        for row in &mut self.rows {
            row.coefficient *= scale;
        }
        let depth = self.folds.len();
        self.rows.extend(
            points
                .iter()
                .zip(coefficients)
                .map(|(&point, &coefficient)| DeferredRow {
                    point,
                    coefficient,
                    depth,
                    log,
                    lanes_log,
                }),
        );
    }

    fn fold(&mut self, x: F) {
        bind_low(&mut self.base, x);
        self.folds.push(x);
    }

    /// The weights that dense batching would hold at this point.
    fn weights(&self, basis: &NovelBasis) -> Vec<F> {
        let mut weights = vec![F::ZERO; self.base.len()];
        binary_field::mul_scalar_into(&self.base, &mut weights, self.scale);
        let mut row_weights = vec![F::ZERO; weights.len()];
        for row in &self.rows {
            let folds = &self.folds[row.depth..];
            assert_eq!(weights.len(), 1 << (row.log - folds.len()));
            let lane_point = (0..row.lanes_log).fold(row.point, |z, _| z.square());
            let mut factors = core::iter::successors(Some(row.point), |z| Some(z.square()))
                .take(row.lanes_log)
                .chain(basis.factors(row.log - row.lanes_log, lane_point));
            // Each fold after the row was batched took its lowest factor.
            let mut coefficient = row.coefficient;
            for (&x, factor) in folds.iter().zip(&mut factors) {
                coefficient *= interpolate(F::ONE, factor, x);
            }
            row_weights[0] = coefficient;
            for (i, factor) in factors.enumerate() {
                let (lo, hi) = row_weights[..2 << i].split_at_mut(1 << i);
                binary_field::mul_scalar_into(lo, hi, factor);
            }
            for (weight, &value) in weights.iter_mut().zip(&row_weights) {
                *weight += value;
            }
        }
        weights
    }
}

#[cfg(test)]
thread_local! {
    /// Set to verify on this thread as other crates do, without the dense
    /// reference.
    static DEFERRED_ONLY: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// Whether the verifier also batches its rows densely, to compare the
/// result with the rows it defers. Only tests do.
fn dense_reference() -> bool {
    #[cfg(test)]
    return !DEFERRED_ONLY.with(|only| only.get());
    #[cfg(not(test))]
    false
}

struct Witness<'a> {
    message: Vec<F>,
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
    pub weights: PackedWeights,
    pub target: F,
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
        weights,
        target,
    } = statement;
    let basis = NovelBasis::new(policy.packed_log);
    let mut log = policy.packed_log;
    let mut params = policy.params(0, log);
    let initial = policy.security(&params, 0);
    policy.bind_policy(&mut transcript.challenger, root, &binding.masking_seed);
    transcript.challenger.absorb_slice(&binding.values);
    transcript.challenger.absorb_slice(&context);
    weights.absorb(&mut transcript.challenger);
    let weights = policy
        .mask_layout()
        .extend_weights(&weights.into_dense(), &binding.masking_seed)?;
    if weights.len() != 1 << policy.packed_log {
        return None;
    }
    transcript.challenger.absorb_slice(&target.to_bytes());
    // The transcript has absorbed the statement's weights. The prover
    // reads them in every sumcheck round, so it batches each row into them.
    // The verifier reads them in the terminal check only and defers the
    // rows until then. Tests can run both for the verifier and compare the
    // two at the terminal check. Outside tests the verifier has no dense
    // weights to read.
    let (mut dense, mut deferred) = if witness.is_some() {
        (Some(weights), None)
    } else {
        let reference = dense_reference().then(|| weights.clone());
        (reference, Some(DeferredWeights::new(weights)))
    };
    let pins = policy.binding_points(root, &binding.masking_seed);
    let (encoded_pins, _) = binding.values.as_chunks();
    let pin_claims: Vec<_> = encoded_pins.iter().copied().map(F::from_bytes).collect();
    transcript.work(initial.batch_work, Work::Batch)?;
    let gamma = transcript.points(pins.len() + 1);
    let mut claim = gamma[0] * target + dot(&gamma[1..], &pin_claims);
    if let Some(weights) = &mut dense {
        batch_interleaved(
            weights,
            &gamma,
            &pins,
            &basis,
            log,
            policy.levels[0].lanes_log,
        );
    }
    if let Some(deferred) = &mut deferred {
        deferred.batch(&gamma, &pins, log, policy.levels[0].lanes_log);
    }

    for (level, geometry) in policy.levels.iter().enumerate() {
        let security = policy.security(&params, level);
        let mut fold_point = Vec::with_capacity(geometry.lanes_log);
        for fold in 0..geometry.lanes_log {
            log -= 1;
            let initial_fold = level == 0 && fold == 0;
            let points = transcript.points(security.fold_samples(log));
            // The batched prover evaluates the first fold from the row
            // and lane factors. Both paths send the same evaluations.
            let factored =
                initial_fold && (witness.is_none() || crate::binary_field::opt_f_enabled());
            let deep_weights: Vec<_> = if factored || dense.is_none() {
                Vec::new()
            } else {
                let weights = |&z: &F| {
                    if initial_fold {
                        interleaved_evaluation_weights(&basis, log, geometry.lanes_log - 1, z)
                    } else {
                        basis.at(log, z)
                    }
                };
                // Each point has its own row of weights.
                if beside(1 << log) {
                    points.as_slice().into_par_iter().map(weights).collect()
                } else {
                    points.iter().map(weights).collect()
                }
            };
            let deep_evaluations = transcript.fields(2 * points.len(), || {
                let message = &witness.as_ref().unwrap().message;
                // The evaluations at one point read the message and nothing
                // of the other points.
                let beside = beside(message.len());
                if factored {
                    let row_lanes = 1 << geometry.lanes_log;
                    let evaluate = |&z: &F| {
                        let mut lane_sums = vec![F::ZERO; row_lanes];
                        let (outer, powers) =
                            interleaved_factors(&basis, log, geometry.lanes_log - 1, z, F::ONE);
                        binary_field::evaluate_rows_kernel(
                            message,
                            &outer,
                            row_lanes,
                            &mut lane_sums,
                        );
                        binary_field::dot_interleaved_pairs(lane_sums.as_chunks::<2>().0, &powers)
                    };
                    let pairs: Vec<[F; 2]> = if beside {
                        points.as_slice().into_par_iter().map(evaluate).collect()
                    } else {
                        points.iter().map(evaluate).collect()
                    };
                    return pairs.into_flattened();
                }
                let (pairs, _) = message.as_chunks::<2>();
                let evaluate = |weights_at_point: &Vec<F>| {
                    if crate::binary_field::opt_f_enabled() {
                        return binary_field::dot_interleaved_pairs(pairs, weights_at_point);
                    }
                    let mut sums: [ProductSum; 2] = Default::default();
                    for (pair, &b) in pairs.iter().zip(weights_at_point) {
                        sums[0].add(pair[0], b);
                        sums[1].add(pair[1], b);
                    }
                    sums.map(ProductSum::sum)
                };
                let pairs: Vec<[F; 2]> = if beside {
                    deep_weights
                        .as_slice()
                        .into_par_iter()
                        .map(evaluate)
                        .collect()
                } else {
                    deep_weights.iter().map(evaluate).collect()
                };
                pairs.into_flattened()
            })?;
            let polynomial = transcript.fields(2, || {
                let message = &witness.as_ref().unwrap().message;
                let weights = dense.as_ref().unwrap();
                if crate::binary_field::opt_f_enabled() {
                    return binary_field::sumcheck_dot_round(message, weights).to_vec();
                }
                let (pairs, _) = message.as_chunks::<2>();
                let mut coefficients: [ProductSum; 2] = Default::default();
                for (f, w) in pairs.iter().zip(weights.as_chunks::<2>().0) {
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
            if let Some(weights) = &mut dense {
                bind_low(weights, x);
            }
            if let Some(deferred) = &mut deferred {
                deferred.fold(x);
            }
            if let Some(state) = &mut witness {
                bind_low(&mut state.message, x);
            }

            transcript.work(security.batch_work, Work::Batch)?;
            let gamma = transcript.points(points.len() + 1);
            claim *= gamma[0];
            for (pair, &coeff) in deep_evaluations.as_chunks::<2>().0.iter().zip(&gamma[1..]) {
                claim += coeff * interpolate(pair[0], pair[1], x);
            }
            // The first fold took one lane factor from each row.
            let deep_lanes_log = if initial_fold {
                geometry.lanes_log - 1
            } else {
                0
            };
            if let Some(weights) = &mut dense {
                if factored {
                    batch_interleaved(weights, &gamma, &points, &basis, log, deep_lanes_log);
                } else {
                    batch_weights(weights, &gamma, &deep_weights);
                }
            }
            if let Some(deferred) = &mut deferred {
                deferred.batch(&gamma, &points, log, deep_lanes_log);
            }
        }

        let (next, final_message) = if level + 1 == policy.levels.len() {
            let used_words = policy.final_message_words();
            if let Some(state) = &witness
                && state.message[used_words..]
                    .iter()
                    .any(|&word| word != F::ZERO)
            {
                return None;
            }
            let mut message = transcript.fields(used_words, || {
                witness.as_ref().unwrap().message[..used_words].to_vec()
            })?;
            // The authenticated terminal polynomial is in the smaller RS
            // code by construction. Both sides supply the omitted zeros.
            message.resize(1 << log, F::ZERO);
            let weights = match &deferred {
                Some(deferred) => {
                    let terminal = deferred.weights(&basis);
                    if let Some(reference) = &dense {
                        assert_eq!(&terminal, reference, "deferred rows differ from dense");
                    }
                    terminal
                }
                None => dense.take()?,
            };
            if dot(&weights, &message) != claim {
                return None;
            }
            (None, Some(message))
        } else {
            let new_params = policy.params(level + 1, log);
            let new_security = policy.security(&new_params, level + 1);
            let new_oracle = match &witness {
                Some(state) => Some(new_params.commit(&state.message, Some(random_seed()?))),
                None => None,
            };
            let new_root =
                transcript.framed_bytes(1, || vec![new_oracle.as_ref().unwrap().root()])?[0];
            let pin_points = transcript.points(new_security.binding_samples(log));
            let pins: Vec<_> = if dense.is_some() {
                pin_points.iter().map(|&z| basis.at(log, z)).collect()
            } else {
                Vec::new()
            };
            let pin_claims = transcript.fields(pin_points.len(), || {
                let message = &witness.as_ref().unwrap().message;
                pins.iter().map(|row| dot(message, row)).collect()
            })?;
            (
                Some((
                    new_params,
                    new_security,
                    new_root,
                    new_oracle,
                    pin_points,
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
            transcript.final_rows(security.queries, &fold_basis, query_values, |j| {
                dot(message, &basis.at(log, F::from_bits(indices[j] as u128)))
            })?
        } else {
            transcript.fields(security.queries * width, query_values)?
        };
        let hash_count = commitment::sibling_count(&indices, security.positions);
        let siblings = transcript.framed_bytes(hash_count, || {
            witness.as_ref().unwrap().oracle().open(&indices)
        })?;
        let salts = if salted(level) {
            transcript.framed_bytes(indices.len(), || {
                witness.as_ref().unwrap().oracle().salts(&indices)
            })?
        } else {
            Vec::new()
        };
        let leaf_hashes: Vec<_> = opened
            .chunks_exact(width)
            .enumerate()
            .map(|(i, row)| commitment::hash_leaf(row, salts.get(i)))
            .collect();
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
            return indices
                .iter()
                .zip(folded_queries)
                .all(|(&i, expected)| {
                    dot(&message, &basis.at(log, F::from_bits(i as u128))) == expected
                })
                .then_some(());
        }
        let (new_params, new_security, new_root, new_oracle, mut pin_points, pins, pin_claims) =
            next?;
        transcript.work(new_security.batch_work, Work::Batch)?;
        let gamma = transcript.points(1 + pin_claims.len() + indices.len());
        let (pin_coefficients, query_coefficients) = gamma[1..].split_at(pin_claims.len());
        claim = gamma[0] * claim
            + dot(pin_coefficients, &pin_claims)
            + dot(query_coefficients, &folded_queries);
        if let Some(deferred) = &mut deferred {
            // One batch: the pins and the queried points share gamma[0].
            pin_points.extend(indices.iter().map(|&i| F::from_bits(i as u128)));
            deferred.batch(&gamma, &pin_points, log, 0);
        }
        if let Some(weights) = &mut dense {
            batch_weights(weights, &gamma[..1 + pins.len()], &pins);
            if crate::binary_field::opt_f_enabled() {
                // Add the rows of `queries` to `sum`.
                let add_rows = |sum: &mut [F], queries: &[(F, usize)]| {
                    let mut scratch = vec![F::ZERO; 1 << log];
                    for &(coeff, i) in queries {
                        basis.scaled_at_into(log, F::from_bits(i as u128), coeff, &mut scratch);
                        for (weight, &value) in sum.iter_mut().zip(&scratch) {
                            *weight += value;
                        }
                    }
                };
                let queries: Vec<_> = query_coefficients.iter().copied().zip(indices).collect();
                let workers = crate::multicore::current_num_threads();
                if beside(1 << log) && queries.len() >= 2 * workers {
                    // Each worker sums the rows of its share of the queries.
                    let sums: Vec<Vec<F>> = queries
                        .par_chunks(queries.len().div_ceil(workers))
                        .map(|queries| {
                            let mut sum = vec![F::ZERO; 1 << log];
                            add_rows(&mut sum, queries);
                            sum
                        })
                        .collect();
                    for sum in sums {
                        for (weight, value) in weights.iter_mut().zip(sum) {
                            *weight += value;
                        }
                    }
                } else {
                    add_rows(weights, &queries);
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
        message: message.to_vec(),
        initial: oracle,
        switched: None,
    };
    let mut transcript = Transcript::new(Wire::Prove(Vec::new()));
    #[cfg(feature = "std")]
    {
        transcript.grinding = start.map(|_| [Duration::ZERO; 3]);
        transcript
            .challenger
            .track_nonce_search(std::env::var_os("HALO2_FULL_BITZ_TRACE").is_some());
    }
    prove_or_verify(policy, claim, &mut transcript, Some(witness))?;
    #[cfg(feature = "std")]
    transcript.challenger.report_nonce_search("beep");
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
    prove_or_verify(policy, claim, &mut transcript, None).is_some()
        && matches!(transcript.wire, Wire::Verify([]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn factored_batch_matches_full_interleaved_rows() {
        // Short weights, and weights that the workers batch in runs of rows.
        for log in [9, 14] {
            factored_batch_matches_full_rows(log);
        }
    }

    fn factored_batch_matches_full_rows(log: usize) {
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

    /// A deterministic stream of field elements with many zeros and ones.
    struct Stream(u64);

    impl Stream {
        fn word(&mut self) -> u64 {
            // SplitMix64.
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }

        fn random(&mut self) -> F {
            F::from_bits(u128::from(self.word()) << 64 | u128::from(self.word()))
        }

        fn field(&mut self) -> F {
            match self.word() % 8 {
                0 => F::ZERO,
                1 => F::ONE,
                _ => self.random(),
            }
        }
    }

    /// Batch `count` rows with dense rows and with deferred rows and
    /// compare every entry of the two weight vectors.
    fn batch_both(
        (dense, deferred): (&mut Vec<F>, &mut DeferredWeights),
        basis: &NovelBasis,
        stream: &mut Stream,
        count: usize,
        lanes_log: usize,
    ) {
        let log = dense.len().ilog2() as usize;
        let gamma: Vec<_> = (0..=count).map(|_| stream.field()).collect();
        let mut points: Vec<_> = (0..count).map(|_| stream.field()).collect();
        if count > 1 && stream.word().is_multiple_of(4) {
            points[0] = points[1];
        }
        let rows: Vec<_> = points
            .iter()
            .map(|&z| interleaved_evaluation_weights(basis, log, lanes_log, z))
            .collect();
        batch_weights(dense, &gamma, &rows);
        deferred.batch(&gamma, &points, log, lanes_log);
        assert_eq!(&deferred.weights(basis), dense);
    }

    fn fold_both((dense, deferred): (&mut Vec<F>, &mut DeferredWeights), basis: &NovelBasis, x: F) {
        bind_low(dense, x);
        deferred.fold(x);
        assert_eq!(&deferred.weights(basis), dense);
    }

    #[test]
    fn deferred_rows_match_dense_batching_after_every_step() {
        // Each schedule batches interleaved rows, folds twice as many times
        // as the rows have lane factors, batches ordinary rows several times
        // at one depth, and folds down to a single weight. So rows are
        // folded fewer times than they have lanes, more times, as many
        // times as they have factors, and not at all.
        let mut stream = Stream(1);
        for log in [1, 2, 5, 8, 11] {
            let basis = NovelBasis::new(log);
            for lanes_log in 0..=log.min(4) {
                for trial in 0..4 {
                    let mut dense: Vec<_> = (0..1 << log).map(|_| stream.field()).collect();
                    let mut deferred = DeferredWeights::new(dense.clone());
                    assert_eq!(deferred.weights(&basis), dense);
                    let (dense, deferred) = (&mut dense, &mut deferred);
                    batch_both((dense, deferred), &basis, &mut stream, 2, lanes_log);
                    for fold in 0..log {
                        // Zero and one are the two ends of every fold.
                        let x = match (trial, fold % 3) {
                            (1, 0) => F::ZERO,
                            (2, 1) => F::ONE,
                            _ => stream.field(),
                        };
                        fold_both((dense, deferred), &basis, x);
                        let remaining = log - fold - 1;
                        let lanes = lanes_log.saturating_sub(fold + 1).min(remaining);
                        let count = 1 + stream.word() as usize % 3;
                        batch_both((dense, deferred), &basis, &mut stream, count, lanes);
                        if fold % 2 == 1 {
                            batch_both((dense, deferred), &basis, &mut stream, 3, 0);
                            batch_both((dense, deferred), &basis, &mut stream, 1, 0);
                        }
                    }
                    assert_eq!(dense.len(), 1);
                }
            }
        }
    }

    #[test]
    fn deferred_rows_keep_zero_and_one_coefficients_points_and_folds() {
        let log = 6;
        let basis = NovelBasis::new(log);
        let values = [
            F::ZERO,
            F::ONE,
            F::from_bits(0xbeef),
            F::from_bits(u128::MAX),
        ];
        let base: Vec<_> = (1..=1 << log).map(F::from_bits).collect();
        for lanes_log in [0, 2, 3] {
            for scale in values {
                for coefficient in values {
                    for point in values {
                        for x in values {
                            let mut dense = base.clone();
                            let mut deferred = DeferredWeights::new(base.clone());
                            let gamma = [scale, coefficient, F::from_bits(5)];
                            // The same point twice in one batch.
                            let points = [point, point];
                            let rows: Vec<_> = points
                                .iter()
                                .map(|&z| interleaved_evaluation_weights(&basis, log, lanes_log, z))
                                .collect();
                            batch_weights(&mut dense, &gamma, &rows);
                            deferred.batch(&gamma, &points, log, lanes_log);
                            for x in [x, F::from_bits(9), x, x] {
                                fold_both((&mut dense, &mut deferred), &basis, x);
                            }
                            // A second batch scales the first one's rows.
                            let rows = vec![basis.at(log - 4, point)];
                            batch_weights(&mut dense, &[scale, coefficient], &rows);
                            deferred.batch(&[scale, coefficient], &[point], log - 4, 0);
                            assert_eq!(deferred.weights(&basis), dense);
                            fold_both((&mut dense, &mut deferred), &basis, x);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn basis_factors_are_the_subspace_polynomials() {
        let log = 9;
        let basis = NovelBasis::new(log);
        for point in [
            F::ZERO,
            F::ONE,
            F::from_bits(0xbeef),
            F::from_bits(u128::MAX),
        ] {
            let factors: Vec<_> = basis.factors(log, point).collect();
            let row = basis.at(log, point);
            for (i, &entry) in row.iter().enumerate() {
                let product = (0..log)
                    .filter(|bit| i >> bit & 1 == 1)
                    .fold(F::ONE, |product, bit| product * factors[bit]);
                assert_eq!(entry, product);
            }
        }
    }

    struct Opening {
        binding: Binding,
        root: Hash,
        weights: PackedWeights,
        target: F,
        proof: Vec<u8>,
    }

    impl Opening {
        fn new(policy: Policy, stream: &mut Stream) -> Self {
            let words: Vec<_> = (0..policy.data_words).map(|_| stream.random()).collect();
            let weights = PackedWeights::for_test(policy.data_words, || stream.random());
            let (message, masking_seed) = policy.prepare_message(&words).unwrap();
            let oracle = policy.initial_params().commit(&message, None);
            let root = oracle.root();
            let binding = policy.bind(root, &message, masking_seed);
            let extended = policy
                .mask_layout()
                .extend_weights(&weights.clone().into_dense(), &masking_seed)
                .unwrap();
            let target = dot(&extended, &message);
            let mut opening = Self {
                binding,
                root,
                weights,
                target,
                proof: Vec::new(),
            };
            opening.proof = prove(&policy, opening.claim(), &message, &oracle).unwrap();
            opening
        }

        fn claim(&self) -> PackedClaim<'_> {
            PackedClaim {
                root: self.root,
                binding: &self.binding,
                context: [7; 32],
                weights: self.weights.clone(),
                target: self.target,
            }
        }
    }

    fn policies() -> [Policy; 3] {
        [
            Policy::new(13, [4, 7], 13, 3, 3_700, Some([12, 10])).unwrap(),
            Policy::new(15, [6, 8], 18, 3, 29_076, Some([14, 10])).unwrap(),
            Policy::new(16, [6, 7], 18, 4, 33_427, None).unwrap(),
        ]
    }

    // In a test build the verifier also batches every row densely and
    // asserts that the deferred rows give the same terminal weights, for
    // the valid opening and for each rejected one that reaches that check.
    #[test]
    fn openings_verify_and_changed_openings_are_rejected() {
        let mut stream = Stream(2);
        // The second pass verifies as other crates do.
        for (policy, deferred_only) in policies()
            .into_iter()
            .flat_map(|policy| [(policy, false), (policy, true)])
        {
            DEFERRED_ONLY.with(|only| only.set(deferred_only));
            let opening = Opening::new(policy, &mut stream);
            let proof = &opening.proof;
            assert!(policy.accepts_proof_len(proof.len()));
            assert!(verify(&policy, opening.claim(), proof));

            let mut claim = opening.claim();
            claim.target += F::ONE;
            assert!(!verify(&policy, claim, proof));
            let mut claim = opening.claim();
            claim.weights = PackedWeights::for_test(policy.data_words, || stream.random());
            assert!(!verify(&policy, claim, proof));
            let mut claim = opening.claim();
            claim.context[0] ^= 1;
            assert!(!verify(&policy, claim, proof));
            let mut claim = opening.claim();
            claim.root[0] ^= 1;
            assert!(!verify(&policy, claim, proof));

            assert!(!verify(&policy, opening.claim(), &proof[..proof.len() - 1]));
            let mut longer = proof.clone();
            longer.push(0);
            assert!(!verify(&policy, opening.claim(), &longer));
            // One changed bit anywhere, including the last fold's
            // evaluations, the final message and the last opened rows.
            let positions = (0..64)
                .map(|i| i * (proof.len() - 1) / 63)
                .chain((0..256).map(|_| stream.word() as usize % proof.len()));
            for position in positions {
                let mut changed = proof.clone();
                changed[position] ^= 1 << (position % 8);
                assert!(
                    !verify(&policy, opening.claim(), &changed),
                    "byte {position}"
                );
            }
        }
        DEFERRED_ONLY.with(|only| only.set(false));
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
            masking_seed: [1; 32],
            values: [2; BINDING_BYTES],
        };
        let claim = |words| PackedClaim {
            root: [3; size_of::<Hash>()],
            binding: &binding,
            context: [4; 32],
            weights: PackedWeights::for_test(words, || F::from_bits(3)),
            target: F::ONE,
        };
        let words = policy.data_words;
        for len in [0, words - 1, words + 1] {
            assert!(!verify(&policy, claim(len), &[]));
        }
        for proof in [&[][..], &[0; 7], &[0; 4096], &[0xff; 4096]] {
            assert!(!verify(&policy, claim(words), proof));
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
        assert_eq!(policy.view_count(), 1383);
    }

    #[test]
    fn smaller_compact_profile_counts_distinct_queries_and_mask_views() {
        let default = Policy::new(15, [6, 8], 18, 3, 28_976, None).unwrap();
        let smaller = Policy::new(15, [6, 8], 18, 3, 29_076, Some([14, 10])).unwrap();
        assert_eq!(default.frame(), [0xef, 18, 4, 6, 3, 8]);
        assert_eq!(smaller.frame(), [0xef, 18, 4, 0x76, 3, 0x38]);
        assert_eq!(smaller.packed_words(), default.packed_words());
        assert_eq!(smaller.final_log(), default.final_log());
        assert_eq!(default.view_count(), 1177);
        assert_eq!(smaller.view_count(), 1132);

        let first = smaller.security(&smaller.initial_params(), 0);
        let second = smaller.security(&smaller.params(1, 11), 1);
        assert_eq!((first.queries, second.queries), (37, 28));
        // The opening carries 1,130 fields, 18 nonces, one new root and the
        // second tree's 28 salts. The two trees need 15..=434 and 12..=312
        // siblings.
        let fixed = 1_130 * 16 + 18 * 8 + size_of::<Hash>() + 28 * 32;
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
        assert_eq!((first.list, second.list), (4581, 430));
        assert_eq!((first.fold_work, second.fold_work), (17, 16));
        assert_eq!((first.batch_work, second.batch_work), (13, 9));
        assert_eq!(
            [14, 13, 12, 11].map(|log| first.fold_samples(log)),
            [6, 6, 5, 5]
        );
        assert_eq!([10, 9, 8].map(|log| second.fold_samples(log)), [5, 5, 5]);
        assert!(Policy::new(15, [6, 8], 18, 3, 28_976, Some([15, 10])).is_none());
    }

    /// Express a query bound in units of 2^-bits / [`QUERY_BOUND_UNIT`].
    /// Round up, saturating above one full budget.
    fn query_budget_units(mantissa: u128, exponent: usize, bits: usize) -> u128 {
        let Some(shift) = exponent.checked_sub(bits) else {
            return QUERY_BOUND_UNIT + 1;
        };
        if shift >= u128::BITS as usize {
            return 1;
        }
        mantissa.div_ceil(1 << shift)
    }

    /// Keep the second level's count and find the least positive first
    /// count within the remaining modeled sampling budget.
    fn joint_first_level_queries(first: &Security, second: &Security, bits: usize) -> usize {
        let second_units = distinct_query_bounds(second.positions, second.agreement)
            .nth(second.queries - 1)
            .map_or(0, |(mantissa, exponent)| {
                query_budget_units(mantissa, exponent, bits)
            });
        let remaining = QUERY_BOUND_UNIT - second_units;
        distinct_query_bounds(first.positions, first.agreement)
            .position(|(mantissa, exponent)| {
                query_budget_units(mantissa, exponent, bits) <= remaining
            })
            .map_or(first.agreement + 1, |index| index + 1)
    }

    #[test]
    fn payment_query_budget_baselines() {
        let payment = |packed_log, words| {
            Policy::new(packed_log, [6, 8], 18, 4, words, Some([14, 10])).unwrap()
        };
        // Include the two payment sizes, both sides of each end of the
        // ranges of occupied words around them on which the current rule
        // and the joint budget agree or differ, and the packed-domain
        // transition.
        let geometries = [
            (16, 57_088, 16, [37, 28], 36),
            (16, 57_089, 16, [37, 28], 37),
            (16, 60_599, 16, [37, 28], 37),
            (16, 62_208, 16, [37, 28], 37),
            (16, 62_209, 16, [38, 28], 37),
            (16, 62_464, 16, [38, 28], 37),
            (16, 62_465, 17, [32, 25], 32),
            (17, 90_880, 17, [35, 27], 34),
            (17, 90_881, 17, [35, 27], 35),
            (17, 98_975, 17, [35, 27], 35),
            (17, 100_096, 17, [35, 27], 35),
            (17, 100_097, 17, [36, 27], 35),
            (17, 101_888, 17, [36, 27], 35),
            (17, 101_889, 17, [36, 27], 36),
        ];
        for (min_log, words, packed_log, queries, joint_first) in geometries {
            let policy = payment(min_log, words);
            let initial = policy.initial_params();
            let next = policy.params(1, initial.message_log - initial.lanes_log);
            let first = policy.security(&initial, 0);
            let second = policy.security(&next, 1);
            assert_eq!(initial.message_log, packed_log);
            assert_eq!([first.queries, second.queries], queries, "{words} words");
            assert_eq!(
                joint_first_level_queries(&first, &second, TARGET - policy.query_work),
                joint_first,
                "{words} words",
            );
        }
        for (min_log, words, views, min, max) in [
            (16, 60_599, 1367, 23_824, 47_984),
            (17, 98_975, 1472, 25_568, 50_592),
        ] {
            let policy = payment(min_log, words);
            assert_eq!(policy.view_count(), views);
            assert!(policy.accepts_proof_len(min));
            assert!(policy.accepts_proof_len(max));
            assert!(!policy.accepts_proof_len(min - size_of::<Hash>()));
            assert!(!policy.accepts_proof_len(max + size_of::<Hash>()));
        }
    }

    #[test]
    fn distinct_query_budget_rounds_up_at_exact_thresholds() {
        let positions = 16;
        let agreement = 8;
        let mut numerator = 1u128;
        let mut denominator = 1u128;
        for (i, (mantissa, exponent)) in distinct_query_bounds(positions, agreement).enumerate() {
            numerator *= (agreement - i) as u128;
            denominator *= (positions - i) as u128;
            let unit = QUERY_BOUND_UNIT << exponent;
            assert!(mantissa * denominator >= numerator * unit);
        }
        let (mantissa, exponent) = distinct_query_bounds(positions, agreement).next().unwrap();
        assert_eq!(query_budget_units(mantissa, exponent, 1), QUERY_BOUND_UNIT);
        assert!(query_budget_units(mantissa, exponent, 2) > QUERY_BOUND_UNIT);
        assert_eq!(
            query_budget_units(mantissa, exponent, 0),
            QUERY_BOUND_UNIT / 2
        );
    }

    #[test]
    fn mask_budget_bounds_the_disclosed_values() {
        // Each final-fold block adds a word to the final message. The first
        // schedule leaves one row of pads to spare. The second would disclose
        // one value more than the mask has pads.
        let schedule = |data_words| Policy::new(18, [4, 5], 0, 3, data_words, None);
        let spare = compact_mask::PAD_WORDS - schedule(193_152).unwrap().view_count();
        assert_eq!(spare, 1 << FIRST_FOLD_LOG);
        assert!(schedule(195_201).is_none());
    }

    #[test]
    fn mask_budget_holds_a_row_in_reserve() {
        let headroom = |policy: Policy| compact_mask::PAD_WORDS - policy.view_count();
        let schedule = |data_words| Policy::new(18, [4, 5], 0, 3, data_words, None);
        let accepted = schedule(193_152).unwrap();
        assert_eq!(accepted.closed_row_reserve(), 16);
        assert_eq!(headroom(accepted), 16);
        // One more final-fold block leaves fewer pads than a row has words.
        let disclosing = Policy {
            data_words: 193_280,
            ..accepted
        };
        assert_eq!(headroom(disclosing), 15);
        assert!(schedule(193_280).is_none());

        // The Recovery profile is tightest on a full domain of 2^17 words.
        // The key switch's Orchard key occupies 125,201 of them, and no other
        // key discloses more.
        let recovery = |data_words| Policy::new(17, [6, 8], 18, 3, data_words, Some([14, 10]));
        assert_eq!(headroom(recovery(128_000).unwrap()), 1146);
        assert_eq!(headroom(recovery(125_201).unwrap()), 1183);
        let authorization = Policy::new(13, [4, 7], 13, 3, 3_700, Some([12, 10])).unwrap();
        assert_eq!(headroom(authorization), 1843);
    }

    #[test]
    fn authorization_degree_bound_uses_complete_final_fold_blocks() {
        let policy = Policy::new(13, [4, 7], 13, 3, 3_700, Some([12, 10])).unwrap();
        assert_eq!(policy.final_message_words(), 53);
        for (level, (log, dimension, queries)) in
            [(13, 424, 54), (9, 53, 32)].into_iter().enumerate()
        {
            let params = policy.params(level, log);
            assert_eq!(policy.code_dimension(&params), dimension);
            let security = policy.security(&params, level);
            assert_eq!(security.queries, queries);
            assert_eq!(security.fold_work, 13);
            assert_eq!(params.positions(), 8_192);
        }
    }

    #[test]
    fn key_digest_binds_the_occupied_words() {
        // One more final-fold block keeps the frame and changes the schedule.
        let digest = |data_words| {
            let policy = Policy::new(13, [4, 7], 13, 3, data_words, Some([12, 10])).unwrap();
            let mut state = blake2s_simd::State::new();
            policy.update_key_digest(&mut state);
            (policy.frame(), *state.finalize().as_array())
        };
        let (frame, pinned) = digest(3_700);
        let (other_frame, other) = digest(3_713);
        assert_eq!(frame, other_frame);
        assert_ne!(pinned, other);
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

    /// Run a cheating prover that commits to `message` (possibly with a
    /// nonzero tail in `message[message_end..]`) and optionally injects a
    /// nonzero tail into the Level-1 message before committing `C_1`, while
    /// sending only the truncated `final_message[..used_words]` on the wire.
    fn cheating_prove(
        policy: &Policy,
        statement: PackedClaim<'_>,
        message: &[F],
        oracle: &Oracle,
        corrupt_level1_tail: bool,
    ) -> Vec<u8> {
        let PackedClaim {
            root,
            binding,
            context,
            weights,
            target,
        } = statement;
        let basis = NovelBasis::new(policy.packed_log);
        let mut log = policy.packed_log;
        let mut params = policy.params(0, log);
        let initial = policy.security(&params, 0);
        let mut transcript = Transcript::new(Wire::Prove(Vec::new()));
        let mut witness = Witness {
            message: message.to_vec(),
            initial: oracle,
            switched: None,
        };
        policy.bind_policy(&mut transcript.challenger, root, &binding.masking_seed);
        transcript.challenger.absorb_slice(&binding.values);
        transcript.challenger.absorb_slice(&context);
        weights.absorb(&mut transcript.challenger);
        let mut dense = policy
            .mask_layout()
            .extend_weights(&weights.into_dense(), &binding.masking_seed)
            .unwrap();
        transcript.challenger.absorb_slice(&target.to_bytes());
        let pins = policy.binding_points(root, &binding.masking_seed);
        let (encoded_pins, _) = binding.values.as_chunks();
        let pin_claims: Vec<_> = encoded_pins.iter().copied().map(F::from_bytes).collect();
        transcript.work(initial.batch_work, Work::Batch).unwrap();
        let gamma = transcript.points(pins.len() + 1);
        let mut claim = gamma[0] * target + dot(&gamma[1..], &pin_claims);
        batch_interleaved(
            &mut dense,
            &gamma,
            &pins,
            &basis,
            log,
            policy.levels[0].lanes_log,
        );

        for (level, geometry) in policy.levels.iter().enumerate() {
            let security = policy.security(&params, level);
            let mut fold_point = Vec::with_capacity(geometry.lanes_log);
            for fold in 0..geometry.lanes_log {
                log -= 1;
                let initial_fold = level == 0 && fold == 0;
                let points = transcript.points(security.fold_samples(log));
                let deep_weights: Vec<_> = points
                    .iter()
                    .copied()
                    .map(|z| {
                        if initial_fold {
                            interleaved_evaluation_weights(&basis, log, geometry.lanes_log - 1, z)
                        } else {
                            basis.at(log, z)
                        }
                    })
                    .collect();
                let deep_evaluations = transcript
                    .fields(2 * points.len(), || {
                        let (pairs, _) = witness.message.as_chunks::<2>();
                        deep_weights
                            .iter()
                            .flat_map(|w| {
                                let mut sums: [ProductSum; 2] = Default::default();
                                for (pair, &b) in pairs.iter().zip(w) {
                                    sums[0].add(pair[0], b);
                                    sums[1].add(pair[1], b);
                                }
                                sums.map(ProductSum::sum)
                            })
                            .collect()
                    })
                    .unwrap();
                let polynomial = transcript
                    .fields(2, || {
                        let (pairs, _) = witness.message.as_chunks::<2>();
                        let mut coefficients: [ProductSum; 2] = Default::default();
                        for (f, w) in pairs.iter().zip(dense.as_chunks::<2>().0) {
                            coefficients[0].add(f[0], w[0]);
                            coefficients[1].add(f[1] + f[0], w[1] + w[0]);
                        }
                        coefficients.map(ProductSum::sum).to_vec()
                    })
                    .unwrap();
                transcript.work(security.fold_work, Work::Fold).unwrap();
                let x = transcript.challenger.field();
                assert!(!(initial_fold && x == F::ZERO));
                fold_point.push(x);
                claim = polynomial[0] + x * (claim + (x + F::ONE) * polynomial[1]);
                bind_low(&mut dense, x);
                bind_low(&mut witness.message, x);
                transcript.work(security.batch_work, Work::Batch).unwrap();
                let gamma = transcript.points(points.len() + 1);
                claim *= gamma[0];
                for (pair, &coeff) in deep_evaluations.as_chunks::<2>().0.iter().zip(&gamma[1..]) {
                    claim += coeff * interpolate(pair[0], pair[1], x);
                }
                batch_weights(&mut dense, &gamma, &deep_weights);
            }

            let (next, final_message) = if level + 1 == policy.levels.len() {
                let used_words = policy.final_message_words();
                let mut msg = transcript
                    .fields(used_words, || witness.message[..used_words].to_vec())
                    .unwrap();
                msg.resize(1 << log, F::ZERO);
                (None, Some(msg))
            } else {
                let new_params = policy.params(level + 1, log);
                let new_security = policy.security(&new_params, level + 1);
                if corrupt_level1_tail {
                    let dim0 = policy.code_dimension(&params);
                    witness.message[dim0] += F::from_bits(0xdead_beef);
                }
                let new_oracle = new_params.commit(&witness.message, Some(random_seed().unwrap()));
                let new_root = transcript
                    .framed_bytes(1, || vec![new_oracle.root()])
                    .unwrap()[0];
                let pin_points = transcript.points(new_security.binding_samples(log));
                let pins: Vec<_> = pin_points.iter().map(|&z| basis.at(log, z)).collect();
                let pin_claims = transcript
                    .fields(pin_points.len(), || {
                        pins.iter().map(|row| dot(&witness.message, row)).collect()
                    })
                    .unwrap();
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

            transcript.work(policy.query_work, Work::Query).unwrap();
            let indices = transcript.positions(security.queries, security.positions);
            let width = params.lanes();
            let fold_basis = equality_table(&fold_point);
            let query_values = || witness.oracle().rows(&indices);
            let opened = if let Some(msg) = &final_message {
                transcript
                    .final_rows(security.queries, &fold_basis, query_values, |j| {
                        dot(msg, &basis.at(log, F::from_bits(indices[j] as u128)))
                    })
                    .unwrap()
            } else {
                transcript
                    .fields(security.queries * width, query_values)
                    .unwrap()
            };
            let hash_count = commitment::sibling_count(&indices, security.positions);
            let _siblings = transcript
                .framed_bytes(hash_count, || witness.oracle().open(&indices))
                .unwrap();
            if salted(level) {
                let _salts = transcript
                    .framed_bytes(indices.len(), || witness.oracle().salts(&indices))
                    .unwrap();
            }
            let folded_queries: Vec<_> = opened
                .chunks_exact(width)
                .map(|row| dot(row, &fold_basis))
                .collect();
            if final_message.is_some() {
                break;
            }
            let (new_params, new_security, new_root, new_oracle, pins, pin_claims) = next.unwrap();
            transcript
                .work(new_security.batch_work, Work::Batch)
                .unwrap();
            let gamma = transcript.points(1 + pin_claims.len() + indices.len());
            let (pin_coefficients, query_coefficients) = gamma[1..].split_at(pin_claims.len());
            claim = gamma[0] * claim
                + dot(pin_coefficients, &pin_claims)
                + dot(query_coefficients, &folded_queries);
            batch_weights(&mut dense, &gamma[..1 + pins.len()], &pins);
            for (&coeff, i) in query_coefficients.iter().zip(indices) {
                for (weight, value) in
                    dense
                        .iter_mut()
                        .zip(basis.scaled_at(log, F::from_bits(i as u128), coeff))
                {
                    *weight += value;
                }
            }
            params = new_params;
            let _ = new_root;
            witness.switched = Some(new_oracle);
        }
        let Wire::Prove(bytes) = transcript.wire else {
            unreachable!()
        };
        bytes
    }

    #[test]
    fn zero_tail_attack_level0_and_level1_nonzero_tails_are_rejected() {
        let mut stream = Stream(0x1082);
        let policy = Policy::new(13, [4, 7], 13, 3, 3_700, Some([12, 10])).unwrap();
        let layout = policy.mask_layout();
        let end = layout.message_end();
        assert!(end < policy.packed_words());

        let words: Vec<_> = (0..policy.data_words).map(|_| stream.random()).collect();
        let weights = PackedWeights::for_test(policy.data_words, || stream.random());
        let (mut message, masking_seed) = policy.prepare_message(&words).unwrap();
        assert!(message[end..].iter().all(|&w| w == F::ZERO));

        // Positive control: with a clean zero tail and no level-1 injection,
        // `cheating_prove` must produce a proof that `verify` accepts.
        let (clean_message, clean_seed) = policy.prepare_message(&words).unwrap();
        let clean_oracle = policy.initial_params().commit(&clean_message, None);
        let clean_root = clean_oracle.root();
        let clean_binding = policy.bind(clean_root, &clean_message, clean_seed);
        let clean_ext = layout
            .extend_weights(&weights.clone().into_dense(), &clean_seed)
            .unwrap();
        let clean_target = dot(&clean_ext, &clean_message);
        let clean_proof = cheating_prove(
            &policy,
            PackedClaim {
                root: clean_root,
                binding: &clean_binding,
                context: [9; 32],
                weights: weights.clone(),
                target: clean_target,
            },
            &clean_message,
            &clean_oracle,
            false,
        );
        assert!(policy.accepts_proof_len(clean_proof.len()));
        assert!(verify(
            &policy,
            PackedClaim {
                root: clean_root,
                binding: &clean_binding,
                context: [9; 32],
                weights: weights.clone(),
                target: clean_target,
            },
            &clean_proof
        ));

        // Attack 1: place nonzero values in the Level-0 padded tail and commit C_0.
        let extended = layout
            .extend_weights(&weights.clone().into_dense(), &masking_seed)
            .unwrap();
        let honest_target = dot(&extended, &message);
        message[end] = F::from_bits(0xcafe_babe);
        let bad_oracle = policy.initial_params().commit(&message, None);
        let bad_root = bad_oracle.root();
        let bad_binding = policy.bind(bad_root, &message, masking_seed);
        let claim = PackedClaim {
            root: bad_root,
            binding: &bad_binding,
            context: [9; 32],
            weights: weights.clone(),
            target: honest_target,
        };
        // The honest prover itself refuses a message with a nonzero tail.
        assert!(
            prove(
                &policy,
                PackedClaim {
                    root: bad_root,
                    binding: &bad_binding,
                    context: [9; 32],
                    weights: weights.clone(),
                    target: honest_target,
                },
                &message,
                &bad_oracle
            )
            .is_none()
        );
        // Even a cheating prover bypassing the prover-side check is rejected by verify.
        let forged = cheating_prove(&policy, claim, &message, &bad_oracle, false);
        assert!(policy.accepts_proof_len(forged.len()));
        assert!(!verify(
            &policy,
            PackedClaim {
                root: bad_root,
                binding: &bad_binding,
                context: [9; 32],
                weights: weights.clone(),
                target: honest_target,
            },
            &forged
        ));

        // Attack 2: honest C_0, inject nonzero tail into Level-1 message before C_1.
        let forged_l1 = cheating_prove(
            &policy,
            PackedClaim {
                root: clean_root,
                binding: &clean_binding,
                context: [9; 32],
                weights: weights.clone(),
                target: clean_target,
            },
            &clean_message,
            &clean_oracle,
            true,
        );
        assert!(policy.accepts_proof_len(forged_l1.len()));
        assert!(!verify(
            &policy,
            PackedClaim {
                root: clean_root,
                binding: &clean_binding,
                context: [9; 32],
                weights,
                target: clean_target,
            },
            &forged_l1
        ));
    }

    #[test]
    fn zero_tail_boundary_policies_are_consistent() {
        let mut exercised = alloc::collections::BTreeSet::new();
        let mut exercised_caps = alloc::collections::BTreeSet::new();
        let mut total_policies = 0usize;
        for second_fold_log in [3, 4] {
            let final_lanes = 1 << (FIRST_FOLD_LOG + second_fold_log);
            for packed_log in [12, 13, 15] {
                let max_data = (1 << packed_log) - compact_mask::PAD_WORDS;
                let max_fit = (compact_mask::PAD_WORDS
                    - compact_mask::PAD_WORDS.div_ceil(final_lanes))
                    * final_lanes;
                let cap = max_data.min(max_fit);
                let cases = [0, 1, final_lanes - 1, final_lanes, final_lanes + 1, cap];
                for data_words in cases {
                    for slack in [8u8, 10, 12, 14] {
                        let Some(policy) = Policy::new(
                            packed_log,
                            [4, 7],
                            13,
                            second_fold_log,
                            data_words,
                            Some([slack, slack]),
                        ) else {
                            continue;
                        };
                        exercised.insert((second_fold_log, packed_log));
                        if data_words == cap {
                            exercised_caps.insert((second_fold_log, packed_log));
                        }
                        total_policies += 1;
                        let layout = policy.mask_layout();
                        let end = layout.message_end();
                        assert!(end <= policy.packed_words());
                        assert_eq!(end % final_lanes, 0);
                        let p0 = policy.initial_params();
                        let p1 = policy.params(1, packed_log - FIRST_FOLD_LOG);
                        let d0 = policy.code_dimension(&p0);
                        let d1 = policy.code_dimension(&p1);
                        let df = policy.final_message_words();
                        assert_eq!(d1, df);
                        assert_eq!(d0, df << second_fold_log);
                        assert_eq!(d0 << FIRST_FOLD_LOG, end);
                        assert!(df >= 1);
                        assert!(df <= 1 << policy.final_log());
                        // `security` must never panic, overflow, or return zero queries.
                        let s0 = policy.security(&p0, 0);
                        let s1 = policy.security(&p1, 1);
                        assert!(s0.queries >= 1 && s0.queries <= s0.positions);
                        assert!(s1.queries >= 1 && s1.queries <= s1.positions);
                    }
                }
            }
        }
        // Pin coverage so a Policy::new regression cannot silently drop valid shapes.
        let expected: alloc::collections::BTreeSet<_> = [3, 4]
            .into_iter()
            .flat_map(|fold| [12, 13, 15].into_iter().map(move |packed| (fold, packed)))
            .collect();
        assert_eq!(exercised, expected);
        assert_eq!(exercised_caps, expected);
        assert_eq!(total_policies, 144);
    }

    #[test]
    fn zero_tail_cross_data_words_proof_is_rejected() {
        let mut stream = Stream(0x3700);
        let p_a = Policy::new(13, [4, 7], 13, 3, 3_700, Some([12, 10])).unwrap();
        let p_b = Policy::new(13, [4, 7], 13, 3, 3_713, Some([12, 10])).unwrap();
        assert_eq!(p_a.frame(), p_b.frame());
        assert_ne!(p_a.final_message_words(), p_b.final_message_words());

        let opening = Opening::new(p_a, &mut stream);
        assert!(verify(&p_a, opening.claim(), &opening.proof));
        assert_ne!(
            p_a.binding_points(opening.root, &opening.binding.masking_seed),
            p_b.binding_points(opening.root, &opening.binding.masking_seed)
        );
        // Even if the verifier receives weights sized for p_b.data_words,
        // `verify` must reject because `data_words` is bound in the transcript
        // and fixes the proof length and code dimension.
        let claim_b = PackedClaim {
            root: opening.root,
            binding: &opening.binding,
            context: [7; 32],
            weights: PackedWeights::for_test(p_b.data_words, || stream.random()),
            target: opening.target,
        };
        assert!(!p_b.accepts_proof_len(opening.proof.len()));
        assert!(!verify(&p_b, claim_b, &opening.proof));
    }

    #[test]
    fn zero_tail_novel_basis_enforces_exact_non_power_of_two_degree() {
        // Test the exact non-power-of-two authorization dimension: 53 words
        // inside a 64-word (2^6) domain, over 8192 evaluation points.
        let policy = Policy::new(13, [4, 7], 13, 3, 3_700, Some([12, 10])).unwrap();
        let k = policy.final_message_words();
        assert_eq!(k, 53);
        let log = policy.final_log();
        let basis = NovelBasis::new(log);
        let positions = policy
            .params(1, policy.packed_log - FIRST_FOLD_LOG)
            .positions();

        // A nonzero polynomial with support in 0..k has at most k - 1 roots.
        let mut coeffs = vec![F::ZERO; 1 << log];
        for (i, c) in coeffs[..k].iter_mut().enumerate() {
            *c = F::from_bits(1 + 97 * i as u128);
        }
        let zeros = (0..positions)
            .filter(|&i| dot(&coeffs, &basis.at(log, F::from_bits(i as u128))) == F::ZERO)
            .count();
        assert!(zeros < k, "degree-{k} bound violated: {zeros} zeros");

        // Adding a single nonzero tail coefficient at index k puts the word
        // strictly outside RS[D, k] — it agrees with the truncated prefix at
        // most at k - 1 points (here strictly zero where S_k doesn't vanish,
        // wait: specifically at most k points since X_k has degree k!).
        let mut with_tail = coeffs.clone();
        with_tail[k] = F::ONE;
        let agree_with_truncated = (0..positions)
            .filter(|&i| {
                let row = basis.at(log, F::from_bits(i as u128));
                dot(&with_tail, &row) == dot(&coeffs, &row)
            })
            .count();
        assert!(
            agree_with_truncated <= k,
            "tail coefficient vanished at {agree_with_truncated} > {k} points"
        );
    }
}
