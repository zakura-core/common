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

mod fixed_mask;
#[cfg(test)]
mod model;

const FIELD_BITS: usize = 128;
const TARGET: usize = 128;
// Without explicit slacks the agreement fraction is sqrt(rate) + 2^-8.
const JOHNSON_SLACK_LOG: u32 = 8;
const MIN_SLACK_LOG: u8 = 8;
const MAX_SLACK_LOG: u8 = 14;
const FIRST_FOLD_LOG: usize = 4;
// A raise is a few dozen rows a fold. This bound keeps it far below a tree.
const MAX_FOLD_RAISE: usize = 1 << 10;
const FOLD_RAISE_DOMAIN: &[u8] = b"Halo2 BEEP fold agreement raise v1";
const DKT26_DOMAIN: &[u8] = b"beep-dkt26-v1";
const MAX_SECOND_FOLD_LOG: usize = 4;
// The transcript frame binds the pad placement and the trailing-zero layout.
const COMPACT_MASK_FLAGS: u8 = 0b1110_0000;
const BINDING_SAMPLES: usize = 2;
const BINDING_BYTES: usize = BINDING_SAMPLES * size_of::<F>();
// Version 2 of these two domains is the opening with the fixed pad
// placement. Version 1 also absorbed the seed that selected each word's pad.
const BINDING_DOMAIN: &str = "Halo2 BEEP witness binding v2";
const OPENING_DOMAIN: &str = "Halo2 BEEP opening v2";

#[cfg(feature = "verifier-fingerprint")]
use crate::fingerprint::{LevelClaim, OpeningCapture, capture};
pub(crate) struct Binding {
    pub(crate) values: [u8; BINDING_BYTES],
}

impl Binding {
    pub(crate) fn absorb(&self, transcript: &mut Blake2sTranscript) {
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
    /// The least rows by which each fold of the first level raises the
    /// agreement it asks of its output. With explicit slacks every level
    /// already takes the largest raise that costs no query, so a value up to
    /// that one changes the key digest and the transcript and nothing else,
    /// and a larger one is refused.
    ///
    /// A stored device key has no place for it, and none is made with one.
    #[cfg_attr(any(feature = "device-key", feature = "device-prover"), serde(skip))]
    fold_raise: usize,
}

#[derive(Clone, Copy)]
struct Security {
    positions: usize,
    #[cfg(test)]
    agreement: usize,
    /// The agreement that the level's last fold asks of its output.
    final_agreement: usize,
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

fn ceil_log2_u128(x: u128) -> usize {
    u128::BITS as usize - (x - 1).leading_zeros() as usize
}

/// Quantitative Johnson-regime RS line-MCA exceptional count in every
/// characteristic (Dao, Kominers, Thaler, ePrint 2026/2056, Theorem 4.4 and
/// Corollary 6.6). The authors' build of 15 September 2026 numbers the same
/// statements Theorem 5.12 and Corollary 7.7.
///
/// For `D = dimension - 1` with `1 <= D <= n - 2` and agreement
/// `A > ceil(sqrt(D n))` (conservatively strengthening `A > sqrt(D n)`),
/// chooses integer `m >= 3` satisfying `2 m A >= (2 m + 1) sqrt(D n)` and
/// returns an exact integer upper bound on `B_cf + 1`, where
/// `B_cf < n^2 (2 m + 1)^3 / (3 D)` bounds the scalar line exceptional count
/// (which transfers unchanged to every interleaving width by Corollary 6.6)
/// and `+ 1` accounts for the endpoint `x = 1` in `(1 - x) f_0 + x f_1`.
fn dkt26_johnson_mca_exceptional_count(
    positions: usize,
    dimension: usize,
    agreement: usize,
) -> Option<u128> {
    if dimension < 2 || dimension >= positions || agreement > positions {
        return None;
    }
    let n = positions as u128;
    let d_deg = (dimension - 1) as u128;
    let a = agreement as u128;
    let dn = d_deg.checked_mul(n)?;
    let r0 = dn.isqrt();
    let r = r0 + u128::from(r0 * r0 != dn);
    let gap = a.checked_sub(r)?;
    if gap == 0 {
        return None;
    }
    let mut m = r.div_ceil(2 * gap).max(3);
    let satisfies = |cand: u128| -> bool {
        let lhs = cand
            .checked_mul(2)
            .and_then(|v| v.checked_mul(a))
            .and_then(|v| v.checked_mul(v));
        let rhs = (2 * cand + 1)
            .checked_mul(2 * cand + 1)
            .and_then(|v| v.checked_mul(dn));
        matches!((lhs, rhs), (Some(l), Some(r)) if l >= r)
    };
    while m > 3 && satisfies(m - 1) {
        m -= 1;
    }
    if !satisfies(m) {
        return None;
    }
    let two_m_plus_1 = 2 * m + 1;
    let cube = two_m_plus_1
        .checked_mul(two_m_plus_1)?
        .checked_mul(two_m_plus_1)?;
    let bcf = n.checked_mul(n)?.checked_mul(cube)?.div_ceil(3 * d_deg);
    bcf.checked_add(1)
}

impl Policy {
    /// Build the compact masking policy. Check that every copied pad has a
    /// home, and that the pads cover the number of disclosed linear
    /// functions with a row to spare.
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
        let packed_log = packed_log.max(ceil_log2(data_words.checked_add(fixed_mask::PAD_WORDS)?));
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
            fold_raise: 0,
        };
        // A level outside the range of the DKT26 count has no schedule.
        let schedule = [
            policy.try_security(&policy.initial_params(), 0)?,
            policy.try_security(&policy.params(1, packed_log - FIRST_FOLD_LOG), 1)?,
        ];
        let [initial, next] = &schedule;
        if initial.binding_samples(packed_log) > BINDING_SAMPLES
            || initial.queries > initial.positions
            || next.queries > next.positions
        {
            return None;
        }
        // Every copied pad needs a home, and the placement leaves the homes
        // without copies at zero, so the budget counts the pads it places.
        let layout = policy.mask_layout();
        if !layout.fits() || policy.views(&schedule) + policy.closed_row_reserve() > layout.pads() {
            return None;
        }
        Some(policy)
    }

    /// Have each fold of the first level ask at least `rows` more agreeing
    /// rows of its output than of its input.
    ///
    /// A fold whose input is far from the code then succeeds for few
    /// challenges: a challenge that succeeds needs `rows + 1` rows of its
    /// own to agree, so `successes * (rows + 1)` is at most the rows outside
    /// the agreement, plus one. The queries are counted at the agreement
    /// after the last fold, which is the level's largest.
    ///
    /// With explicit slacks [`Self::security`] already gives every level the
    /// largest raise that keeps its query count, so `rows` up to that raise
    /// leaves the schedule as it is and only enters the key digest and the
    /// transcript.
    ///
    /// A raise is refused where the policy has no finite list bound to
    /// start from, and where it would take more queries than one threshold
    /// does: the bound on the fold's work is argued at a fixed query count.
    pub(crate) fn with_fold_raise(self, rows: usize) -> Result<Self, &'static str> {
        if rows == 0 {
            return Ok(self);
        }
        if self.slack_logs.is_none() {
            return Err("a BEEP fold raise needs Johnson slacks");
        }
        if rows > MAX_FOLD_RAISE {
            return Err("BEEP fold raise is too large");
        }
        let params = self.initial_params();
        let raised = Self {
            fold_raise: rows,
            ..self
        };
        let plain = self.security(&params, 0);
        let security = raised.security(&params, 0);
        if security.final_agreement >= security.positions || security.queries != plain.queries {
            return Err("BEEP fold raise costs this key a query");
        }
        Ok(raised)
    }

    /// The rows a fold of the first level raises its agreement by.
    #[cfg(any(test, feature = "device-key"))]
    pub(crate) fn fold_raise(&self) -> usize {
        self.fold_raise
    }

    /// The schedule of each level, in opening order.
    fn schedule(&self) -> [Security; 2] {
        let mut log = self.packed_log;
        core::array::from_fn(|level| {
            let params = self.params(level, log);
            log -= params.lanes_log;
            self.security(&params, level)
        })
    }

    /// Proof-of-work bits of a fold at each level, in opening order.
    pub(crate) fn fold_work(&self) -> [usize; 2] {
        self.schedule().map(|level| level.fold_work)
    }

    /// The pads held back from the disclosed linear functions: as many as a
    /// row of the unsalted first tree has words.
    fn closed_row_reserve(&self) -> usize {
        1 << self.levels[0].lanes_log
    }

    #[cfg(feature = "verifier-fingerprint")]
    pub(crate) fn data_words(&self) -> usize {
        self.data_words
    }

    pub(crate) fn packed_words(&self) -> usize {
        1 << self.packed_log
    }

    pub(crate) fn query_counts(&self) -> [usize; 2] {
        self.schedule().map(|level| level.queries)
    }

    #[cfg(test)]
    fn view_count(&self) -> usize {
        self.views(&self.schedule())
    }

    /// The linear functions of the message that an opening with this
    /// schedule discloses.
    fn views(&self, schedule: &[Security; 2]) -> usize {
        let mut log = self.packed_log;
        let mut views = BINDING_SAMPLES;
        for (level, (geometry, security)) in self.levels.iter().zip(schedule).enumerate() {
            for _ in 0..geometry.lanes_log {
                log -= 1;
                views += 2 * security.fold_samples(log) + 2;
            }
            let final_level = level + 1 == self.levels.len();
            views += security.queries * ((1 << geometry.lanes_log) - usize::from(final_level));
            views += if final_level {
                self.final_message_words()
            } else {
                schedule[level + 1].binding_samples(log)
            };
        }
        views
    }

    pub(crate) fn accepts_proof_len(&self, len: usize) -> bool {
        // The binding samples are in the proof header. Each fold sends a
        // fold and a batch nonce, each level a batch and a query nonce.
        // Each transition to a new level sends its root.
        let schedule = self.schedule();
        let fields = self.views(&schedule) - BINDING_SAMPLES;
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
        for (level, security) in schedule.iter().enumerate() {
            let (lo, hi) = commitment::sibling_bounds(security.queries, security.positions);
            if salted(level) {
                fixed += security.queries * size_of::<Seed>();
            }
            min += lo;
            max += hi;
        }
        let Some(hashes) = len.checked_sub(fixed) else {
            return false;
        };
        if !hashes.is_multiple_of(size_of::<Hash>()) {
            return false;
        }

        (min..=max).contains(&(hashes / size_of::<Hash>()))
    }

    #[cfg(feature = "hinoki-trace")]
    pub(crate) fn trace_policy(&self) {
        use crate::trace::{numbers, record};
        let m = self.mask_layout();
        record("key/frame", &self.frame());
        numbers(
            "key/policy",
            &[
                m.active,
                m.words,
                m.final_lanes,
                m.message_end(),
                m.pads(),
                self.views(&self.schedule()),
            ],
        );
        m.trace_groups();
        let mut log = self.packed_log;
        for (i, l) in self.levels.iter().enumerate() {
            let s = self.security(&self.params(i, log), i);
            numbers(
                "key/policy",
                &[
                    s.positions,
                    s.queries,
                    s.fold_work,
                    s.batch_work,
                    s.binding_samples(log),
                ],
            );
            for _ in 0..l.lanes_log {
                log -= 1;
                numbers("key/policy", &[s.fold_samples(log)]);
            }
        }
    }
    fn mask_layout(&self) -> fixed_mask::Layout {
        fixed_mask::Layout {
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

    #[cfg(test)]
    pub(super) fn prepare_message(&self, words: &[F]) -> Option<Vec<F>> {
        self.mask_layout().mask(words)
    }

    pub(super) fn prepare_witness_message(
        &self,
        witness_words: &[u64],
        binary_masks: &[F],
    ) -> Option<Vec<F>> {
        self.mask_layout().mask_witness(witness_words, binary_masks)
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

    pub(crate) fn update_key_digest(&self, digest: &mut impl crate::digest_input::DigestInput) {
        digest.update(&self.frame());
        // The occupied words fix each level's code dimension, and with it
        // the list bounds, work bits and query counts.
        digest.update(&(self.data_words as u64).to_le_bytes());
        digest.update(&(TARGET as u64).to_le_bytes());
        digest.update(&(FIELD_BITS as u64).to_le_bytes());
        digest.update(&JOHNSON_SLACK_LOG.to_le_bytes());
        digest.update(&(BINDING_SAMPLES as u64).to_le_bytes());
        digest.update(&self.slack_logs.unwrap_or([JOHNSON_SLACK_LOG as u8; 2]));
        // A key without a raise keeps the digest it had before raises.
        if self.fold_raise != 0 {
            digest.update(FOLD_RAISE_DOMAIN);
            digest.update(&(self.fold_raise as u64).to_le_bytes());
        }
        if self.slack_logs.is_some() {
            digest.update(DKT26_DOMAIN);
        }
    }

    /// The frame and the occupied words fix the pad placement.
    fn bind_policy(&self, challenger: &mut Blake2sTranscript, root: Hash) {
        challenger.absorb_slice(&root);
        challenger.absorb_slice(&self.frame());
        challenger.absorb_slice(&(self.data_words as u64).to_le_bytes());
        if self.fold_raise != 0 {
            challenger.absorb_slice(FOLD_RAISE_DOMAIN);
            challenger.absorb_slice(&(self.fold_raise as u64).to_le_bytes());
        }
        if self.slack_logs.is_some() {
            challenger.absorb_slice(DKT26_DOMAIN);
        }
    }

    fn binding_points(&self, root: Hash) -> Vec<F> {
        let mut challenger = Blake2sTranscript::with_domain(BINDING_DOMAIN);
        self.bind_policy(&mut challenger, root);
        challenger.fields(BINDING_SAMPLES)
    }

    fn binding_weights(&self, root: Hash, basis: &NovelBasis) -> Vec<Vec<F>> {
        self.binding_points(root)
            .into_iter()
            .map(|z| {
                interleaved_evaluation_weights(basis, self.packed_log, self.levels[0].lanes_log, z)
            })
            .collect()
    }

    /// Openings must authenticate these samples. Absorb them before the
    /// first circuit challenge so that the circuit uses one list candidate.
    pub(super) fn bind(&self, root: Hash, message: &[F]) -> Binding {
        assert_eq!(message.len(), 1 << self.packed_log);
        let message_end = self.mask_layout().message_end();
        let active = if message[message_end..].iter().all(|&word| word == F::ZERO) {
            message_end
        } else {
            message.len()
        };
        if crate::binary_field::opt_f_enabled() {
            let basis = NovelBasis::new(self.packed_log);
            let lanes_log = self.levels[0].lanes_log;
            let lanes = 1 << lanes_log;
            let active_rows = active / lanes;
            let active_message = &message[..active_rows * lanes];
            let points = self.binding_points(root);
            let evaluate = |&z: &F| {
                let mut lane_sums = vec![F::ZERO; lanes];
                let (outer, powers) = interleaved_factors_prefix(
                    &basis,
                    self.packed_log,
                    lanes_log,
                    z,
                    F::ONE,
                    active_rows,
                );
                binary_field::evaluate_rows_kernel(active_message, &outer, lanes, &mut lane_sums);
                dot(&lane_sums, &powers).to_bytes()
            };
            // Each sample reads the message and nothing of the other.
            let samples: Vec<_> = if beside(active_message.len()) {
                points.as_slice().into_par_iter().map(evaluate).collect()
            } else {
                points.iter().map(evaluate).collect()
            };
            let mut values = [0; BINDING_BYTES];
            values.as_chunks_mut().0.copy_from_slice(&samples);
            return Binding { values };
        }
        let weights = self.binding_weights(root, &NovelBasis::new(self.packed_log));
        let mut values = [0; BINDING_BYTES];
        for (dst, row) in values.as_chunks_mut().0.iter_mut().zip(weights) {
            *dst = dot(&message[..active], &row[..active]).to_bytes();
        }
        Binding { values }
    }

    fn params(&self, level: usize, log: usize) -> Code {
        Code {
            message_log: log,
            lanes_log: self.levels[level].lanes_log,
            log_inv_rate: self.levels[level].inverse_rate_log,
        }
    }

    /// The schedule of a level of a policy that [`Self::new`] made.
    fn security(&self, params: &Code, level: usize) -> Security {
        self.try_security(params, level)
            .expect("Policy::new checks that both levels are in the DKT26 range")
    }

    /// The schedule of a level. Explicit slacks size the DEEP samples from
    /// the DKT26 count of exceptional fold challenges, so a level outside
    /// that theorem's range has no schedule.
    fn try_security(&self, params: &Code, level: usize) -> Option<Security> {
        let positions = params.positions();
        let work = self.query_work;
        if let Some(logs) = self.slack_logs {
            let dim = self.code_dimension(params);
            let (bad_positions, list) = johnson(positions, dim, logs[level]);
            let agreement = positions - bad_positions;
            let required_bits = TARGET + 1 - work;
            let base_queries = distinct_queries(positions, agreement, required_bits);

            // Spend unused query-step slack on a per-fold agreement loss `d`
            // without adding any spot-check queries. Because `distinct_queries`
            // is monotone non-decreasing in the agreement threshold, binary
            // search finds the exact maximum lossless `d`. If an explicit
            // first-level `fold_raise` exceeds the lossless budget, keep it so
            // `with_fold_raise` observes the extra query and rejects it.
            let max_possible_d = (positions - 1 - agreement) / params.lanes_log;
            let mut lo = 0usize;
            let mut hi = max_possible_d;
            while lo < hi {
                let mid = lo + (hi - lo).div_ceil(2);
                if distinct_queries(positions, agreement + params.lanes_log * mid, required_bits)
                    == base_queries
                {
                    lo = mid;
                } else {
                    hi = mid - 1;
                }
            }
            let explicit_raise = if level == 0 { self.fold_raise } else { 0 };
            let best_d = lo.max(explicit_raise);
            let final_agreement = agreement + params.lanes_log * best_d;
            let queries = if best_d == lo {
                base_queries
            } else {
                distinct_queries(positions, final_agreement.min(positions - 1), required_bits)
            };
            let sample_count = |sample_bits: usize| -> usize {
                (0..params.lanes_log)
                    .map(|f| sample_bits.div_ceil(FIELD_BITS - (params.message_log - 1 - f)))
                    .sum()
            };

            // BEEP Theorem 3.4 Part 2 (ePrint 2026/2930) + DKT26 Theorem 4.4 /
            // Corollary 6.6 (ePrint 2026/2056):
            //   Pr_z[|A_z| >= t + 2 L] <= ((B_cf + 1) * L)^3 * eps_evader / (t (t - 1) (t - N))
            // with `N = max(2, 1 + ceil((n - A) / (d + 1)))` and `t >= N + 1`.
            // Fold challenge grinding `fw` satisfies `t - 1 + 2 L <= 2^fw`.
            let n_line = (1 + bad_positions.div_ceil(best_d + 1)).max(2);
            let prod = dkt26_johnson_mca_exceptional_count(positions, dim, agreement)?
                .checked_mul(list as u128)?;
            let min_fw = ceil_log2(n_line + 2 * list);
            let bits_for_fw = |fw: usize| -> usize {
                let t = (1usize << fw) - 2 * list + 1;
                let denom = (t as u128) * ((t - 1) as u128) * ((t - n_line) as u128);
                (TARGET + 3 * ceil_log2_u128(prod)).saturating_sub(denom.ilog2() as usize)
            };
            let mut best_fw = min_fw;
            let mut best_bits = bits_for_fw(min_fw);
            // Allow +1 bit of fold work (up to 14 bits) only when it
            // strictly reduces total OOD samples across the level.
            if min_fw < 14 {
                let alt_fw = min_fw + 1;
                let alt_bits = bits_for_fw(alt_fw);
                if sample_count(alt_bits) < sample_count(best_bits) {
                    best_fw = alt_fw;
                    best_bits = alt_bits;
                }
            }
            return Some(Security {
                positions,
                #[cfg(test)]
                agreement,
                final_agreement,
                list,
                queries,
                fold_work: best_fw,
                // OOD claims are folded into the single running claim via gamma
                // rather than checked separately at the end, so batching still
                // union-bounds over the list of size `list`.
                batch_work: ceil_log2(list),
                fold_sample_bits: best_bits,
            });
        }
        let (default_bad_positions, default_list) = default_johnson(positions, params.log_inv_rate);
        let default_sample_bits = TARGET
            + 3 * (FIELD_BITS + ceil_log2(default_list))
            + 2 * ceil_log2(default_bad_positions + 1);
        let queries =
            independent_queries(positions, positions - default_bad_positions, TARGET - work) + 1;
        Some(Security {
            positions,
            #[cfg(test)]
            agreement: positions - default_bad_positions,
            final_agreement: positions - default_bad_positions,
            list: default_list,
            queries,
            fold_work: ceil_log2(default_bad_positions + 1 + 2 * default_list),
            batch_work: ceil_log2(default_list),
            fold_sample_bits: default_sample_bits,
        })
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
    #[cfg(feature = "hinoki-trace")]
    if let Some(seed) = crate::trace::seed() {
        return Some(seed);
    }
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

fn random_stream(_count: usize) -> Option<crate::suite::Reader> {
    #[cfg(feature = "hinoki-trace")]
    crate::trace::numbers("run/reads", &[_count]);
    Some(crate::suite::masks(&random_seed()?))
}

fn random_field(stream: &mut crate::suite::Reader) -> F {
    let mut bytes = [0; size_of::<F>()];
    stream.fill(&mut bytes);
    F::from_bytes(bytes)
}

pub(super) fn random_fields(count: usize) -> Option<Vec<F>> {
    let mut stream = random_stream(count)?;
    Some((0..count).map(|_| random_field(&mut stream)).collect())
}

fn fill_random_fields(out: &mut [F]) -> Option<()> {
    let mut stream = random_stream(out.len())?;
    for field in out {
        *field = random_field(&mut stream);
    }
    Some(())
}

/// Fill `out` with the leading `out.len()` entries of the scaled basis
/// at `point` with the given `weight`.
fn basis_prefix_into(basis: &NovelBasis, log: usize, point: F, weight: F, out: &mut [F]) {
    debug_assert!(out.len() <= 1 << log);
    tensor_prefix_into(basis.factors(log, point), weight, out);
}

fn tensor_prefix_into(factors: impl Iterator<Item = F>, weight: F, out: &mut [F]) {
    if out.is_empty() {
        return;
    }
    out[0] = weight;
    for (i, factor) in factors.enumerate() {
        let half = 1 << i;
        if half >= out.len() {
            break;
        }
        let hi_len = (out.len() - half).min(half);
        let (lo, hi) = out[..half + hi_len].split_at_mut(half);
        binary_field::mul_scalar_into(&lo[..hi_len], hi, factor);
    }
}

/// Evaluate sum_l z^l P_l(z^lanes), where P_l is the code's lane polynomial.
/// The terms from distinct lanes have distinct degrees modulo the lane count,
/// so a nonzero message gives a nonzero polynomial of degree below 2^log.
// Each interleaved row is the outer product of a basis vector and
// consecutive powers of its evaluation point. Put the batching scalar
// in the short powers vector before expanding any lanes.
fn interleaved_factors_prefix(
    basis: &NovelBasis,
    log: usize,
    lanes_log: usize,
    z: F,
    scale: F,
    rows: usize,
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
    let mut outer = vec![F::ZERO; rows];
    basis_prefix_into(basis, log - lanes_log, lane_point, F::ONE, &mut outer);
    (outer, powers)
}

fn interleaved_factors(
    basis: &NovelBasis,
    log: usize,
    lanes_log: usize,
    z: F,
    scale: F,
) -> (Vec<F>, Vec<F>) {
    interleaved_factors_prefix(basis, log, lanes_log, z, scale, 1 << (log - lanes_log))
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
    let lanes = 1 << lanes_log;
    assert!(weights.len() <= 1 << log && weights.len().is_multiple_of(lanes));
    assert_eq!(gamma.len(), points.len() + 1);
    let rows = weights.len() >> lanes_log;
    let factors: Vec<_> = points
        .iter()
        .zip(&gamma[1..])
        .map(|(&z, &scale)| interleaved_factors_prefix(basis, log, lanes_log, z, scale, rows))
        .collect();
    if crate::binary_field::opt_f_enabled() {
        // A run of whole rows reads its own stretch of each outer factor.
        const ROWS: usize = 1 << 9;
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
    for (i, chunk) in weights.chunks_exact_mut(lanes).enumerate() {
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

fn bind_and_batch_interleaved(
    weights: &mut [F],
    x: F,
    gamma: &[F],
    points: &[F],
    basis: &NovelBasis,
    log: usize,
    lanes_log: usize,
) {
    let lanes = 1 << lanes_log;
    let half = weights.len() / 2;
    assert!(weights.len().is_multiple_of(2 * lanes) && half <= 1 << log);
    assert_eq!(gamma.len(), points.len() + 1);
    if !binary_field::fused_bind_batch_enabled() {
        binary_field::bind_pairs_in_place(weights, x);
        batch_interleaved(&mut weights[..half], gamma, points, basis, log, lanes_log);
        return;
    }
    let rows = half >> lanes_log;
    let factors: Vec<_> = points
        .iter()
        .zip(&gamma[1..])
        .map(|(&z, &scale)| interleaved_factors_prefix(basis, log, lanes_log, z, scale, rows))
        .collect();
    let factor_refs: Vec<(&[F], &[F])> = factors
        .iter()
        .map(|(outer, powers)| (outer.as_slice(), powers.as_slice()))
        .collect();
    binary_field::bind_and_batch_interleaved(weights, x, gamma[0], &factor_refs, lanes);
}

impl Security {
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

impl Wire<'_> {
    fn fixed<const N: usize>(
        &mut self,
        count: usize,
        produce: impl FnOnce() -> Vec<[u8; N]>,
    ) -> Option<Vec<[u8; N]>> {
        match self {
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

    /// The revealed terminal polynomial fixes one linear combination of
    /// each queried row. Omit one lane with nonzero weight on the wire and
    /// reconstruct it on receipt before checking the Merkle opening.
    fn final_rows(
        &mut self,
        count: usize,
        fold_basis: &[F],
        produce: impl FnOnce() -> Vec<F>,
        expected: impl Fn(usize) -> F,
    ) -> Option<Vec<F>> {
        let width = fold_basis.len();
        let omitted = fold_basis.iter().position(|&weight| weight != F::ZERO)?;
        match self {
            Wire::Prove(bytes) => {
                let values = produce();
                for row in values.chunks_exact(width) {
                    for (lane, value) in row.iter().enumerate() {
                        if lane != omitted {
                            bytes.extend_from_slice(&value.to_bytes());
                        }
                    }
                }
                Some(values)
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
                Some(values)
            }
        }
    }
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

    fn fields(&mut self, len: usize, produce: impl FnOnce() -> Vec<F>) -> Option<Vec<F>> {
        let bytes = self
            .wire
            .fixed(len, || produce().into_iter().map(F::to_bytes).collect())?;
        self.challenger.absorb_slice(bytes.as_flattened());
        Some(bytes.into_iter().map(F::from_bytes).collect())
    }

    fn framed_bytes<const N: usize>(
        &mut self,
        len: usize,
        produce: impl FnOnce() -> Vec<[u8; N]>,
    ) -> Option<Vec<[u8; N]>> {
        let values = self.wire.fixed(len, produce)?;
        self.challenger.absorb_slice(values.as_flattened());
        Some(values)
    }

    fn work(&mut self, bits: usize, phase: Work) -> Option<()> {
        #[cfg(test)]
        model::step(|| model::Step::Work(bits));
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
    const MIN_WORDS: usize = 1 << 15;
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
/// only the occupied prefix of the statement's weights has to be folded as
/// a vector. It starts on a final-fold boundary, so each pair outside that
/// prefix remains zero.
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
        debug_assert!(self.base.len() <= 1 << log);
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
        debug_assert!(self.base.len().is_multiple_of(2));
        bind_low(&mut self.base, x);
        self.folds.push(x);
    }

    /// The prefix of the dense weights that multiplies the terminal message.
    fn weights(&self, basis: &NovelBasis) -> Vec<F> {
        let mut weights = vec![F::ZERO; self.base.len()];
        binary_field::mul_scalar_into(&self.base, &mut weights, self.scale);
        let mut row_weights = vec![F::ZERO; weights.len()];
        for row in &self.rows {
            let folds = &self.folds[row.depth..];
            debug_assert!(weights.len() <= 1 << (row.log - folds.len()));
            let lane_point = (0..row.lanes_log).fold(row.point, |z, _| z.square());
            let mut factors = core::iter::successors(Some(row.point), |z| Some(z.square()))
                .take(row.lanes_log)
                .chain(basis.factors(row.log - row.lanes_log, lane_point));
            // Each fold after the row was batched took its lowest factor.
            let mut coefficient = row.coefficient;
            for (&x, factor) in folds.iter().zip(&mut factors) {
                coefficient *= interpolate(F::ONE, factor, x);
            }
            tensor_prefix_into(factors, coefficient, &mut row_weights);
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
    #[cfg(feature = "verifier-fingerprint")]
    capture::claim(|claims| {
        claims.packed = Some(crate::fingerprint::PackedClaim {
            root,
            context,
            weights: weights
                .coefficients()
                .iter()
                .map(|weight| weight.to_bytes())
                .collect(),
            target: target.to_bytes(),
        })
    });
    let basis = NovelBasis::new(policy.packed_log);
    let mut log = policy.packed_log;
    let mut params = policy.params(0, log);
    let mut security = policy.security(&params, 0);
    policy.bind_policy(&mut transcript.challenger, root);
    transcript.challenger.absorb_slice(&binding.values);
    transcript.challenger.absorb_slice(&context);
    weights.absorb(&mut transcript.challenger);
    let mask_layout = policy.mask_layout();
    let message_end = mask_layout.message_end();
    let padded = witness.is_some() || dense_reference();
    #[cfg(feature = "hinoki-trace")]
    let padded = padded || crate::trace::enabled();
    let mut weights = if padded {
        mask_layout.extend_weights(&weights.into_dense())?
    } else {
        mask_layout.extend_weights_prefix(&weights.into_dense())?
    };
    if witness
        .as_ref()
        .is_some_and(|state| state.message.len() != mask_layout.words)
    {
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
        weights.truncate(message_end);
        (reference, Some(DeferredWeights::new(weights)))
    };
    // What a test of the model reads of the statement before its batch.
    #[cfg(test)]
    let tracing = model::tracing(witness.is_some());
    #[cfg(not(test))]
    let tracing = false;
    #[cfg(test)]
    let statement = tracing.then(|| dense.clone().unwrap());
    // Trailing zeros past `message_end` stay zero across every fold because
    // `message_end` is a multiple of `final_lanes`. When the message carries
    // that zero suffix, the prover only reads and updates the active prefix.
    let mut active_msg = witness.as_ref().map_or(1 << log, |state| {
        if state.message[message_end..]
            .iter()
            .all(|&word| word == F::ZERO)
        {
            message_end
        } else {
            state.message.len()
        }
    });
    let mut active_weights = if witness.is_some() && !tracing {
        active_msg
    } else {
        1 << log
    };
    let pins = policy.binding_points(root);
    // End the nested binding transcript. This empty event never enters the hash.
    #[cfg(feature = "hinoki-trace")]
    {
        crate::trace::record("run/events", &[4]);
        crate::trace::numbers("run/events", &[0]);
    }
    #[cfg(test)]
    model::step(|| model::Step::Binding(pins.clone()));
    let (encoded_pins, _) = binding.values.as_chunks();
    let pin_claims: Vec<_> = encoded_pins.iter().copied().map(F::from_bytes).collect();
    transcript.work(security.batch_work, Work::Batch)?;
    let gamma = transcript.points(pins.len() + 1);
    #[cfg(test)]
    model::step(|| model::Step::Weights(gamma.clone()));
    let mut claim = gamma[0] * target + dot(&gamma[1..], &pin_claims);
    if let Some(weights) = &mut dense {
        batch_interleaved(
            &mut weights[..active_weights],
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
    #[cfg(test)]
    if let Some(weights) = statement {
        model::record(model::Event::Initial(model::Initial {
            root,
            points: pins.clone(),
            values: pin_claims.clone(),
            gamma: gamma.clone(),
            target,
            weights,
            after: model::State {
                message: witness.as_ref().unwrap().message.clone(),
                weights: dense.clone().unwrap(),
                claim,
            },
        }));
    }

    let mut deep_rows: Vec<Vec<F>> = Vec::new();
    for (level, geometry) in policy.levels.iter().enumerate() {
        let mut fold_point = Vec::with_capacity(geometry.lanes_log);
        for fold in 0..geometry.lanes_log {
            // What a test of the model reads of the prover before a fold.
            #[cfg(test)]
            let before = tracing.then(|| model::State {
                message: witness.as_ref().unwrap().message.clone(),
                weights: dense.clone().unwrap(),
                claim,
            });
            log -= 1;
            let initial_fold = level == 0 && fold == 0;
            let points = transcript.points(security.fold_samples(log));
            #[cfg(test)]
            model::step(|| model::Step::Deep(points.clone()));
            // The batched prover evaluates the first fold from the row
            // and lane factors. Both paths send the same evaluations.
            let factored =
                initial_fold && (witness.is_none() || crate::binary_field::opt_f_enabled());
            let row_len = active_weights / 2;
            let deep_rows_built = !factored && dense.is_some();
            if deep_rows_built {
                deep_rows.resize_with(points.len(), Vec::new);
                for row in &mut deep_rows {
                    row.resize(row_len, F::ZERO);
                }
                let fill_row = |(&z, row): (&F, &mut Vec<F>)| {
                    if initial_fold {
                        let full =
                            interleaved_evaluation_weights(&basis, log, geometry.lanes_log - 1, z);
                        row.copy_from_slice(&full[..row_len]);
                    } else {
                        basis_prefix_into(&basis, log, z, F::ONE, row);
                    }
                };
                if beside(row_len) {
                    points
                        .as_slice()
                        .into_par_iter()
                        .zip(deep_rows.as_mut_slice().into_par_iter())
                        .for_each(fill_row);
                } else {
                    points.iter().zip(deep_rows.iter_mut()).for_each(fill_row);
                }
            }
            let (fused_deep, fused_poly) = if let (false, Some(state)) = (factored, &witness) {
                let message = &state.message[..active_msg];
                let weights = &dense.as_ref().unwrap()[..active_msg];
                let active_half = active_msg / 2;
                let rows: Vec<&[F]> = deep_rows.iter().map(|row| &row[..active_half]).collect();
                let mut pairs = vec![[F::ZERO; 2]; points.len()];
                let poly =
                    binary_field::deep_eval_and_sumcheck(message, weights, &rows, &mut pairs);
                (Some(pairs.into_flattened()), Some(poly))
            } else {
                (None, None)
            };
            let deep_evaluations = transcript.fields(2 * points.len(), || {
                if let Some(evals) = fused_deep {
                    return evals;
                }
                let message = &witness.as_ref().unwrap().message[..active_msg];
                let row_lanes = 1 << geometry.lanes_log;
                let active_rows = active_msg / row_lanes;
                let evaluate = |&z: &F| {
                    let mut lane_sums = vec![F::ZERO; row_lanes];
                    let (outer, powers) = interleaved_factors_prefix(
                        &basis,
                        log,
                        geometry.lanes_log - 1,
                        z,
                        F::ONE,
                        active_rows,
                    );
                    binary_field::evaluate_rows_kernel(message, &outer, row_lanes, &mut lane_sums);
                    binary_field::dot_interleaved_pairs(lane_sums.as_chunks::<2>().0, &powers)
                };
                let pairs: Vec<[F; 2]> = if beside(message.len()) {
                    points.as_slice().into_par_iter().map(evaluate).collect()
                } else {
                    points.iter().map(evaluate).collect()
                };
                pairs.into_flattened()
            })?;
            let polynomial = transcript.fields(2, || {
                if let Some(poly) = fused_poly {
                    return poly.to_vec();
                }
                let message = &witness.as_ref().unwrap().message[..active_msg];
                let weights = &dense.as_ref().unwrap()[..active_msg];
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
            #[cfg(test)]
            model::step(|| model::Step::Challenge(x));
            // At zero a fold keeps the first word of each pair and drops the
            // second. In the first group of folds that drops the last lane of
            // every row, which holds the independent pad of each home group.
            // The folded homes would then repeat pads that mask data words.
            // Rejecting the challenge is safe: the verifier only becomes
            // stricter, and an honest prover draws zero with probability
            // 2^-128 at each fold.
            if level == 0 && x == F::ZERO {
                return None;
            }
            fold_point.push(x);
            // The constant term and quadratic coefficient determine the
            // linear term through h(0) + h(1) = claim.
            claim = polynomial[0] + x * (claim + (x + F::ONE) * polynomial[1]);
            if let Some(deferred) = &mut deferred {
                deferred.fold(x);
            }
            if let Some(state) = &mut witness {
                binary_field::bind_pairs_in_place(&mut state.message[..active_msg], x);
            }

            transcript.work(security.batch_work, Work::Batch)?;
            let gamma = transcript.points(points.len() + 1);
            #[cfg(test)]
            model::step(|| model::Step::Weights(gamma.clone()));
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
                    bind_and_batch_interleaved(
                        &mut weights[..active_weights],
                        x,
                        &gamma,
                        &points,
                        &basis,
                        log,
                        deep_lanes_log,
                    );
                } else if binary_field::fused_bind_batch_enabled() {
                    let rows: Vec<&[F]> = deep_rows.iter().map(Vec::as_slice).collect();
                    binary_field::bind_and_batch_weights(
                        &mut weights[..active_weights],
                        x,
                        &gamma,
                        &rows,
                    );
                } else {
                    binary_field::bind_pairs_in_place(&mut weights[..active_weights], x);
                    batch_weights(&mut weights[..active_weights / 2], &gamma, &deep_rows);
                }
                weights.truncate(active_weights / 2);
            }
            if crate::lowmem::active() {
                deep_rows = Vec::new();
            }
            if let Some(deferred) = &mut deferred {
                deferred.batch(&gamma, &points, log, deep_lanes_log);
            }
            active_msg /= 2;
            active_weights /= 2;
            #[cfg(test)]
            if tracing && let Some(state) = &mut witness {
                state.message[active_msg..1 << log].fill(F::ZERO);
                state.message.truncate(1 << log);
            }
            #[cfg(test)]
            if let Some(before) = before {
                model::record(model::Event::Fold(model::Fold {
                    level,
                    fold,
                    points: points.clone(),
                    deep_evaluations: deep_evaluations.clone(),
                    polynomial: [polynomial[0], polynomial[1]],
                    x,
                    gamma: gamma.clone(),
                    before,
                    after: model::State {
                        message: witness.as_ref().unwrap().message.clone(),
                        weights: dense.clone().unwrap(),
                        claim,
                    },
                }));
            }
        }

        // Reclaim DEEP row scratch before Level-1 commitment or terminal check.
        deep_rows = Vec::new();
        if let Some(state) = &mut witness {
            state.message[active_msg..1 << log].fill(F::ZERO);
            state.message.truncate(1 << log);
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
            // A test of the last check has the prover send another message
            // than the one it holds. The prover takes its own back once it
            // is sent. Nothing here is on the verifier's path.
            #[cfg(test)]
            let held = match (&mut witness, &dense) {
                (Some(state), Some(weights)) => model::tamper(&mut state.message, weights),
                _ => None,
            };
            #[allow(unused_mut)] // The test model may restore its held message.
            let mut message = transcript.fields(used_words, || {
                witness.as_ref().unwrap().message[..used_words].to_vec()
            })?;
            #[cfg(test)]
            if let (Some(state), Some(held)) = (&mut witness, held) {
                message[..held.len()].copy_from_slice(&held);
                state.message[..held.len()].copy_from_slice(&held);
            }
            // The terminal check and queried evaluations use only the words
            // on the wire. The dense test model supplies its own zero suffix.
            let weights = match &deferred {
                Some(deferred) => {
                    let terminal = deferred.weights(&basis);
                    if let Some(reference) = &dense {
                        assert_eq!(
                            terminal,
                            reference[..used_words],
                            "deferred rows differ from dense"
                        );
                    }
                    terminal
                }
                None => dense.take()?,
            };
            if dot(&weights[..used_words], &message[..used_words]) != claim {
                #[cfg(test)]
                model::fail("claim");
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
            #[cfg(test)]
            model::step(|| model::Step::Pins(pin_points.clone()));
            let pins: Vec<_> = if dense.is_some() {
                pin_points
                    .iter()
                    .map(|&z| {
                        let mut row = vec![F::ZERO; active_weights];
                        basis_prefix_into(&basis, log, z, F::ONE, &mut row);
                        row
                    })
                    .collect()
            } else {
                Vec::new()
            };
            let pin_claims = transcript.fields(pin_points.len(), || {
                let message = &witness.as_ref().unwrap().message[..active_msg];
                pins.iter()
                    .map(|row| dot(message, &row[..active_msg]))
                    .collect()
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
        #[cfg(feature = "verifier-fingerprint")]
        capture::claim(|claims| {
            claims.levels.push(LevelClaim {
                root,
                fold_point: fold_point.iter().map(|x| x.to_bytes()).collect(),
                claim: claim.to_bytes(),
                positions: indices.clone(),
            })
        });
        #[cfg(test)]
        model::step(|| model::Step::Rows(indices.clone()));
        let width = params.lanes();
        let fold_basis = equality_table(&fold_point);
        let query_values = || witness.as_ref().unwrap().oracle().rows(&indices);
        let opened = if let Some(message) = &final_message {
            let expected: Vec<F> = if witness.is_none() {
                let mut scratch = vec![F::ZERO; message.len()];
                indices
                    .iter()
                    .map(|&idx| {
                        basis_prefix_into(
                            &basis,
                            log,
                            F::from_bits(idx as u128),
                            F::ONE,
                            &mut scratch,
                        );
                        dot(message, &scratch)
                    })
                    .collect()
            } else {
                Vec::new()
            };
            transcript
                .wire
                .final_rows(security.queries, &fold_basis, query_values, |j| expected[j])?
        } else {
            transcript.fields(security.queries * width, query_values)?
        };
        let hash_count = commitment::sibling_count(&indices, security.positions);
        let siblings = transcript.wire.fixed(hash_count, || {
            witness.as_ref().unwrap().oracle().open(&indices)
        })?;
        let has_salts = salted(level);
        let salts = if has_salts {
            transcript.wire.fixed(indices.len(), || {
                witness.as_ref().unwrap().oracle().salts(&indices)
            })?
        } else {
            Vec::new()
        };
        #[cfg(feature = "hinoki-trace")]
        if final_message.is_some() && crate::trace::enabled() {
            // The terminal Merkle opening is on the wire only. Record its
            // reconstructed rows and authentication data apart from absorbs.
            let rows: Vec<_> = opened.iter().map(|field| field.to_bytes()).collect();
            for bytes in [
                rows.as_flattened(),
                siblings.as_flattened(),
                salts.as_flattened(),
            ] {
                crate::trace::record("run/events", &[3]);
                crate::trace::numbers("run/events", &[bytes.len()]);
                crate::trace::record("run/events", bytes);
            }
        }
        // The authentication data stays out of the transcript at every
        // level. The opened rows are absorbed, and with the root and the
        // drawn positions they fix the siblings and salts that verify: a
        // second set for the same rows would be a collision. So no later
        // challenge can depend on them except through the rows, and a
        // prover gains nothing by choosing them late. Leaving them out
        // removes an absorb whose length depends on the drawn positions.
        let mut leaf_hashes = vec![[0; size_of::<Hash>()]; indices.len()];
        commitment::hash_leaves_into(
            &opened,
            has_salts.then_some(salts.as_slice()),
            width,
            &mut leaf_hashes,
        );
        #[cfg(feature = "verifier-fingerprint")]
        capture::opening_begin();
        let accepted =
            commitment::verify(root, security.positions, &indices, &leaf_hashes, &siblings);
        #[cfg(feature = "verifier-fingerprint")]
        capture::opening(|| OpeningCapture {
            root,
            leaves: security.positions,
            positions: indices.clone(),
            width,
            rows: opened.iter().map(|value| value.to_bytes()).collect(),
            salts: salts.clone(),
            leaf_hashes: leaf_hashes.clone(),
            siblings: siblings.clone(),
            node_hashes: Vec::new(),
            accepted,
        });
        if !accepted {
            #[cfg(test)]
            model::fail("rows");
            return None;
        }
        #[cfg(test)]
        if let Some(message) = &final_message {
            model::step(|| {
                let mut message = message.clone();
                message.resize(1 << log, F::ZERO);
                model::Step::Last {
                    message,
                    opened: opened.clone(),
                    table: fold_basis.clone(),
                }
            });
        }
        if final_message.is_some() && witness.is_none() {
            // The reconstructed lanes already enforce the fold relation.
            return Some(());
        }
        let folded_queries: Vec<_> = opened
            .chunks_exact(width)
            .map(|row| dot(row, &fold_basis))
            .collect();
        #[cfg(test)]
        if model::tracing(witness.is_some()) {
            model::record(model::Event::Queries(model::Queries {
                level,
                indices: indices.clone(),
                opened: opened.clone(),
                challenges: fold_point.clone(),
                folded: folded_queries.clone(),
                message: witness.as_ref().unwrap().message.clone(),
            }));
        }
        if let Some(message) = final_message {
            let mut scratch = vec![F::ZERO; message.len()];
            return indices
                .iter()
                .zip(folded_queries)
                .all(|(&i, expected)| {
                    basis_prefix_into(&basis, log, F::from_bits(i as u128), F::ONE, &mut scratch);
                    dot(&message, &scratch) == expected
                })
                .then_some(());
        }
        let (new_params, new_security, new_root, new_oracle, mut pin_points, pins, pin_claims) =
            next?;
        // What a test of the model reads of the prover before the batch of
        // the tree switch.
        #[cfg(test)]
        let before = model::tracing(witness.is_some()).then(|| model::State {
            message: witness.as_ref().unwrap().message.clone(),
            weights: dense.clone().unwrap(),
            claim,
        });
        transcript.work(new_security.batch_work, Work::Batch)?;
        let gamma = transcript.points(1 + pin_claims.len() + indices.len());
        #[cfg(test)]
        model::step(|| model::Step::Weights(gamma.clone()));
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
            let active_w = &mut weights[..active_weights];
            batch_weights(active_w, &gamma[..1 + pins.len()], &pins);
            if crate::binary_field::opt_f_enabled() {
                // Add the rows of `queries` to `sum`.
                let add_rows = |sum: &mut [F], queries: &[(F, usize)]| {
                    let mut scratch = vec![F::ZERO; sum.len()];
                    for &(coeff, i) in queries {
                        basis_prefix_into(
                            &basis,
                            log,
                            F::from_bits(i as u128),
                            coeff,
                            &mut scratch,
                        );
                        for (weight, &value) in sum.iter_mut().zip(&scratch) {
                            *weight += value;
                        }
                    }
                };
                let queries: Vec<_> = query_coefficients.iter().copied().zip(indices).collect();
                let workers = crate::multicore::current_num_threads();
                if beside(queries.len().saturating_mul(active_w.len()))
                    && queries.len() >= 2 * workers
                {
                    // Each worker sums the rows of its share of the queries.
                    let sums: Vec<Vec<F>> = queries
                        .par_chunks(queries.len().div_ceil(workers))
                        .map(|queries| {
                            let mut sum = vec![F::ZERO; active_w.len()];
                            add_rows(&mut sum, queries);
                            sum
                        })
                        .collect();
                    for sum in sums {
                        for (weight, value) in active_w.iter_mut().zip(sum) {
                            *weight += value;
                        }
                    }
                } else {
                    add_rows(active_w, &queries);
                }
            } else {
                let mut scratch = vec![F::ZERO; active_w.len()];
                for (&coeff, i) in query_coefficients.iter().zip(indices) {
                    basis_prefix_into(&basis, log, F::from_bits(i as u128), coeff, &mut scratch);
                    for (weight, &value) in active_w.iter_mut().zip(&scratch) {
                        *weight += value;
                    }
                }
            }
        }
        #[cfg(test)]
        if let Some(before) = before {
            let oracle = new_oracle.as_ref().unwrap();
            let sample = model::sample(new_params.positions(), model::SWITCH_ROWS);
            model::record(model::Event::Switch(model::Switch {
                level,
                root: new_root,
                rows: oracle.rows(&sample),
                siblings: oracle.open(&sample),
                salts: oracle.salts(&sample),
                sample,
                points: pin_points.clone(),
                pins: pins.clone(),
                values: pin_claims.clone(),
                gamma: gamma.clone(),
                before,
                after: model::State {
                    message: witness.as_ref().unwrap().message.clone(),
                    weights: dense.clone().unwrap(),
                    claim,
                },
            }));
        }
        params = new_params;
        security = new_security;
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
    message: Vec<F>,
    oracle: &Oracle,
) -> Option<Vec<u8>> {
    #[cfg(feature = "std")]
    let start = std::env::var_os("HALO2_BITZ_OPENING_TIMINGS")
        .is_some()
        .then(Instant::now);
    let witness = Witness {
        message,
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
        assert_eq!(deferred.weights(basis), dense[..deferred.base.len()]);
    }

    fn fold_both((dense, deferred): (&mut Vec<F>, &mut DeferredWeights), basis: &NovelBasis, x: F) {
        bind_low(dense, x);
        deferred.fold(x);
        assert_eq!(deferred.weights(basis), dense[..deferred.base.len()]);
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
    fn deferred_rows_fold_only_the_occupied_prefix() {
        let log = 8;
        let folds = 4;
        let occupied = 11 << folds;
        let basis = NovelBasis::new(log);
        let mut stream = Stream(71);
        let base: Vec<_> = (0..occupied).map(|_| stream.field()).collect();
        let mut dense = base.clone();
        dense.resize(1 << log, F::ZERO);
        let mut deferred = DeferredWeights::new(base);
        batch_both((&mut dense, &mut deferred), &basis, &mut stream, 2, folds);
        for depth in 1..=folds {
            fold_both((&mut dense, &mut deferred), &basis, stream.field());
            assert_eq!(deferred.base.len(), occupied >> depth);
            batch_both((&mut dense, &mut deferred), &basis, &mut stream, 2, 0);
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
            let message = policy.prepare_message(&words).unwrap();
            let oracle = policy.initial_params().commit(&message, None);
            let root = oracle.root();
            let binding = policy.bind(root, &message);
            let extended = policy
                .mask_layout()
                .extend_weights(&weights.clone().into_dense())
                .unwrap();
            let target = dot(&extended, &message);
            let mut opening = Self {
                binding,
                root,
                weights,
                target,
                proof: Vec::new(),
            };
            opening.proof = prove(&policy, opening.claim(), message, &oracle).unwrap();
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

    #[test]
    #[ignore = "manual release benchmark for BEEP verification"]
    fn benchmark_verifier_occupied_words() {
        use std::{hint::black_box, time::Instant};

        const PADDED_LOG: usize = 17;
        const SAMPLES: usize = 31;
        let mut stream = Stream(71);
        DEFERRED_ONLY.with(|only| only.set(true));
        for active in [48_000, 80_000, 110_000] {
            let policy = Policy::new(PADDED_LOG, [6, 8], 18, 4, active, Some([14, 10])).unwrap();
            assert_eq!(policy.packed_words(), 1 << PADDED_LOG);
            let opening = Opening::new(policy, &mut stream);
            assert!(verify(&policy, opening.claim(), &opening.proof));
            for sample in 0..SAMPLES {
                let start = Instant::now();
                let accepted = verify(&policy, black_box(opening.claim()), &opening.proof);
                let elapsed = start.elapsed();
                assert!(accepted);
                std::eprintln!(
                    "beep-verifier sample={sample} active={active} occupied={} padded={} ms={:.4}",
                    policy.mask_layout().message_end(),
                    policy.packed_words(),
                    elapsed.as_secs_f64() * 1e3,
                );
            }
        }
        DEFERRED_ONLY.with(|only| only.set(false));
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
        assert_eq!(smaller.view_count(), 1096);

        let first = smaller.security(&smaller.initial_params(), 0);
        let second = smaller.security(&smaller.params(1, 11), 1);
        assert_eq!((first.queries, second.queries), (37, 28));
        // The opening carries 1,094 fields, 18 nonces, one new root and the
        // second tree's 28 salts. The two trees need 15..=434 and 12..=312
        // siblings.
        let fixed = 1_094 * 16 + 18 * 8 + size_of::<Hash>() + 28 * 32;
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
        assert!(first.fold_work <= 14 && second.fold_work <= 13);
        assert_eq!((first.batch_work, second.batch_work), (13, 9));
        assert_eq!(
            [14, 13, 12, 11].map(|log| first.fold_samples(log)),
            [3, 3, 3, 3]
        );
        assert_eq!([10, 9, 8].map(|log| second.fold_samples(log)), [3, 2, 2]);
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
            // Verify final_agreement preserves exact distinct_queries at both levels.
            let required = TARGET + 1 - policy.query_work;
            assert_eq!(
                distinct_queries(first.positions, first.final_agreement, required),
                first.queries,
            );
            assert_eq!(
                distinct_queries(second.positions, second.final_agreement, required),
                second.queries,
            );
        }
        for (min_log, words, views, min, max) in [
            (16, 60_599, 1325, 23_152, 47_312),
            (17, 98_975, 1432, 24_928, 49_952),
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
        // Before block 88 each final-fold block of an 8-lane second fold adds
        // eight pads and one word of the final message. The first schedule
        // leaves more than a row of pads to spare. One block fewer leaves
        // less than a row.
        let headroom = |policy: Policy| policy.mask_layout().pads() - policy.view_count();
        let schedule = |data_words| Policy::new(13, [4, 5], 0, 3, data_words, None);
        let accepted = schedule(3_072).unwrap();
        assert_eq!(accepted.closed_row_reserve(), 16);
        assert_eq!(headroom(accepted), 21);
        let disclosing = Policy {
            data_words: 2_944,
            ..accepted
        };
        assert_eq!(headroom(disclosing), 14);
        assert!(schedule(2_944).is_none());

        // The pinned keys are far from the bound. The Recovery profile is
        // tightest on a full domain of 2^17 words. The key switch's Orchard
        // key occupies 125,201 of them, and no other key discloses more.
        let recovery = |data_words| Policy::new(17, [6, 8], 18, 3, data_words, Some([14, 10]));
        assert_eq!(headroom(recovery(128_000).unwrap()), 952);
        assert_eq!(headroom(recovery(125_201).unwrap()), 968);
        let authorization = Policy::new(13, [4, 7], 13, 3, 3_700, Some([12, 10])).unwrap();
        assert_eq!(headroom(authorization), 429);
        let payment = |log, words| Policy::new(log, [6, 8], 18, 4, words, Some([14, 10])).unwrap();
        assert_eq!(headroom(payment(16, 61_776)), 1448);
        assert_eq!(headroom(payment(17, 100_352)), 1471);
    }

    #[test]
    fn mask_budget_refuses_more_copied_pads_than_homes() {
        // From block 88 on each final-fold block takes one home. The homes
        // run out on a domain of 2^18 words, where every pad word is in use.
        for (second_fold_log, data_words) in [(3, 157_696), (4, 138_240)] {
            let schedule =
                |words| Policy::new(18, [6, 8], 18, second_fold_log, words, Some([14, 10]));
            let full = schedule(data_words).unwrap();
            assert_eq!(full.mask_layout().pads(), fixed_mask::PAD_WORDS);
            assert!(schedule(data_words + 1).is_none());
        }
    }

    #[test]
    fn authorization_degree_bound_uses_complete_final_fold_blocks() {
        let policy = Policy::new(13, [4, 7], 13, 3, 3_700, Some([12, 10])).unwrap();
        assert_eq!(policy.final_message_words(), 53);
        for (level, (log, dimension, queries, max_fold_work)) in
            [(13, 424, 54, 13), (9, 53, 32, 12)].into_iter().enumerate()
        {
            let params = policy.params(level, log);
            assert_eq!(policy.code_dimension(&params), dimension);
            let security = policy.security(&params, level);
            assert_eq!(security.queries, queries);
            assert!(
                security.fold_work <= max_fold_work,
                "level {level}: fold_work={} > {max_fold_work}",
                security.fold_work
            );
            assert_eq!(security.batch_work, ceil_log2(security.list));
            assert_eq!(params.positions(), 8_192);
        }
    }

    /// A raise of 64 rows a fold takes the first level's fold work of a
    /// five-note payment from 19 bits to 15 and keeps its 35 queries. The
    /// second level and a policy without a raise are as they were.
    #[test]
    fn a_fold_raise_lowers_the_first_level_fold_work_and_keeps_the_queries() {
        let payment = |words| Policy::new(17, [6, 8], 18, 4, words, Some([14, 10])).unwrap();
        // The size the bound was worked out for, the payment's size, and
        // sizes on both sides of the step from 35 queries to 36.
        for (words, queries, expected_work) in [
            (90_881, [35, 27], [14, 11]),
            (97_792, [35, 27], [14, 12]),
            (98_975, [35, 27], [15, 12]),
            (100_097, [36, 27], [14, 12]),
            (101_888, [36, 27], [14, 14]),
        ] {
            let plain = payment(words);
            assert_eq!(plain.fold_work(), expected_work, "{words} words");
            assert_eq!(plain.with_fold_raise(0).unwrap().fold_raise(), 0);
            let raised = plain.with_fold_raise(64).unwrap();
            assert_eq!(raised.fold_raise(), 64, "{words} words");
            assert_eq!(raised.fold_work(), expected_work, "{words} words");
            assert_eq!(raised.query_counts(), queries, "{words} words");
            assert_eq!(plain.query_counts(), queries, "{words} words");
            assert_eq!(raised.view_count(), plain.view_count());
        }

        // At 98,975 occupied words, the maximum lossless raise is 80 rows per
        // fold (>= 64), giving final_agreement = 57,886 + 4 * 80 = 58,206.
        let raised = payment(98_975).with_fold_raise(64).unwrap();
        let security = raised.security(&raised.initial_params(), 0);
        assert_eq!(security.agreement, 57_886);
        assert_eq!(security.final_agreement, 57_886 + 4 * 80);
        assert_eq!(security.list, 6_340);
        let n_line = 1 + (security.positions - security.agreement).div_ceil(81);
        assert!(n_line + 2 * security.list <= 1 << security.fold_work);
        // The queries meet the last fold's agreement, and one more raise step
        // would add a query.
        let bits = TARGET + 1 - raised.query_work;
        let (positions, last) = (security.positions, security.final_agreement);
        assert_eq!(distinct_queries(positions, last, bits), 35);
        assert_eq!(distinct_queries(positions, last + 4, bits), 36);
    }

    /// A raise that would cost a query is refused, and so is one with no
    /// finite list bound or beyond the limit.
    #[test]
    fn a_fold_raise_that_costs_a_query_is_refused() {
        let payment = |words| Policy::new(17, [6, 8], 18, 4, words, Some([14, 10])).unwrap();
        // These sizes are within 256 rows of agreement of the next query.
        for words in [99_500, 100_096] {
            assert_eq!(
                payment(words).with_fold_raise(64).err(),
                Some("BEEP fold raise costs this key a query"),
                "{words} words",
            );
        }
        // A smaller raise still fits the first of them.
        let small = payment(99_500).with_fold_raise(22).unwrap();
        assert_eq!((small.fold_raise(), small.fold_work()), (22, [15, 12]));

        assert!(payment(98_975).with_fold_raise(MAX_FOLD_RAISE + 1).is_err());
        let unslacked = Policy::new(16, [6, 7], 18, 4, 33_427, None).unwrap();
        assert_eq!(
            unslacked.with_fold_raise(64).err(),
            Some("a BEEP fold raise needs Johnson slacks"),
        );
        assert!(unslacked.with_fold_raise(0).is_ok());
    }

    /// A raise is part of the key digest and of the opening's transcript,
    /// and a policy without one keeps the digest it had.
    #[test]
    fn a_fold_raise_is_bound_by_the_key_digest_and_the_transcript() {
        let plain = Policy::new(17, [6, 8], 18, 4, 98_975, Some([14, 10])).unwrap();
        let digest = |policy: &Policy| {
            let mut state = blake2s_simd::State::new();
            policy.update_key_digest(&mut state);
            *state.finalize().as_array()
        };
        let challenge = |policy: &Policy| {
            let mut transcript = Blake2sTranscript::with_domain(OPENING_DOMAIN);
            policy.bind_policy(&mut transcript, [7; 32]);
            transcript.field()
        };
        let raised = plain.with_fold_raise(64).unwrap();
        let other = plain.with_fold_raise(80).unwrap();
        assert_eq!(raised.frame(), plain.frame());
        assert_eq!(digest(&plain.with_fold_raise(0).unwrap()), digest(&plain));
        assert_ne!(digest(&raised), digest(&plain));
        assert_ne!(digest(&raised), digest(&other));
        assert_ne!(challenge(&raised), challenge(&plain));
        assert_ne!(challenge(&raised), challenge(&other));
    }

    /// An opening made with a raise verifies with it and with no other
    /// policy, and one made without does not verify with it.
    #[test]
    fn an_opening_verifies_only_with_the_raise_it_was_made_with() {
        let mut stream = Stream(5);
        let plain = Policy::new(15, [6, 8], 18, 3, 29_076, Some([14, 10])).unwrap();
        let raised = plain.with_fold_raise(16).unwrap();
        assert_eq!(raised.fold_raise(), 16);
        assert!(raised.fold_work()[0] <= plain.fold_work()[0]);
        assert_eq!(raised.query_counts(), plain.query_counts());

        let opening = Opening::new(raised, &mut stream);
        assert!(raised.accepts_proof_len(opening.proof.len()));
        assert!(verify(&raised, opening.claim(), &opening.proof));
        assert!(!verify(&plain, opening.claim(), &opening.proof));
        let other = plain.with_fold_raise(8).unwrap();
        assert_eq!(other.fold_raise(), 8);
        assert!(!verify(&other, opening.claim(), &opening.proof));

        let opening = Opening::new(plain, &mut stream);
        assert!(verify(&plain, opening.claim(), &opening.proof));
        assert!(!verify(&raised, opening.claim(), &opening.proof));
    }

    #[test]
    fn dkt26_theorem_4_4_and_beep_theorem_3_4_part_2_hold_on_all_policies() {
        // Boundary rejections for Theorem 4.4 hypotheses (1 <= D <= n - 2, A <= n,
        // and conservative integer threshold A > ceil(sqrt(Dn))).
        assert!(dkt26_johnson_mca_exceptional_count(64, 0, 32).is_none());
        assert!(dkt26_johnson_mca_exceptional_count(64, 1, 32).is_none());
        assert!(dkt26_johnson_mca_exceptional_count(64, 64, 64).is_none());
        assert!(dkt26_johnson_mca_exceptional_count(64, 16, 65).is_none());
        assert!(dkt26_johnson_mca_exceptional_count(64, 16, 30).is_none());
        assert!(dkt26_johnson_mca_exceptional_count(64, 16, 31).is_none());

        let test_policies = [
            Policy::new(13, [4, 7], 13, 3, 3_700, Some([12, 10])).unwrap(),
            Policy::new(15, [6, 8], 18, 3, 29_076, Some([14, 10])).unwrap(),
            Policy::new(16, [6, 8], 18, 4, 60_599, Some([14, 10])).unwrap(),
            Policy::new(17, [6, 8], 18, 4, 98_975, Some([14, 10])).unwrap(),
        ];
        for policy in test_policies {
            let mut log = policy.packed_log;
            for level in 0..2 {
                let params = policy.params(level, log);
                let sec = policy.security(&params, level);
                let dim = policy.code_dimension(&params);
                let bad = sec.positions - sec.agreement;
                let d = (sec.final_agreement - sec.agreement) / params.lanes_log;
                assert!(sec.agreement >= dim);
                assert_eq!(sec.batch_work, ceil_log2(sec.list));
                assert_eq!(sec.final_agreement, sec.agreement + params.lanes_log * d);
                // Raised agreement preserves the exact distinct-query count.
                let required = TARGET + 1 - policy.query_work;
                assert_eq!(
                    distinct_queries(sec.positions, sec.final_agreement, required),
                    sec.queries
                );
                // Verify DKT26 Theorem 4.4 exceptional bound and BEEP Theorem 3.4 Part 2.
                let mca = dkt26_johnson_mca_exceptional_count(sec.positions, dim, sec.agreement)
                    .expect("DKT26 applies to all deployed policies");
                let n_line = (1 + bad.div_ceil(d + 1)).max(2);
                let t = (1usize << sec.fold_work) - 2 * sec.list + 1;
                assert!(t > n_line);
                // Fold round soundness: t - 1 + 2*list <= 2^fold_work.
                assert!(t - 1 + 2 * sec.list <= (1usize << sec.fold_work));
                // OOD sampling round soundness:
                // 2^TARGET * (mca * list)^3 / (t*(t-1)*(t-n_line)) <= 2^(u * (128 - half_log)).
                let prod = mca * sec.list as u128;
                let denom = (t as u128) * ((t - 1) as u128) * ((t - n_line) as u128);
                let required_sample_bits =
                    TARGET + 3 * ceil_log2_u128(prod) - denom.ilog2() as usize;
                for f in 0..params.lanes_log {
                    let half_log = log - 1 - f;
                    let u = sec.fold_samples(half_log);
                    assert!(u * (FIELD_BITS - half_log) >= required_sample_bits);
                }
                log -= params.lanes_log;
            }
        }
    }

    /// The product of `factors` as little-endian 64-bit limbs, for the
    /// integers of the bounds below that outgrow `u128`.
    fn product(factors: impl IntoIterator<Item = u128>) -> Vec<u64> {
        let mut product = vec![1u64];
        for factor in factors {
            let mut next = vec![0u64; product.len() + 2];
            for (i, &limb) in product.iter().enumerate() {
                let mut carry = 0u128;
                for (j, part) in [factor as u64, (factor >> 64) as u64]
                    .into_iter()
                    .enumerate()
                {
                    let sum = u128::from(next[i + j]) + u128::from(limb) * u128::from(part) + carry;
                    next[i + j] = sum as u64;
                    carry = sum >> 64;
                }
                next[i + 2] = carry as u64;
            }
            product = next;
        }
        product
    }

    /// Whether `a * 2^a_shift <= b * 2^b_shift`.
    fn at_most(a: &[u64], a_shift: usize, b: &[u64], b_shift: usize) -> bool {
        let shifted = |limbs: &[u64], shift: usize| {
            let mut out = vec![0u64; shift / 64 + limbs.len() + 1];
            for (i, &limb) in limbs.iter().enumerate() {
                let wide = u128::from(limb) << (shift % 64);
                out[shift / 64 + i] |= wide as u64;
                out[shift / 64 + i + 1] |= (wide >> 64) as u64;
            }
            out
        };
        let (a, b) = (shifted(a, a_shift), shifted(b, b_shift));
        let limb = |limbs: &[u64], i: usize| limbs.get(i).copied().unwrap_or(0);
        for i in (0..a.len().max(b.len())).rev() {
            if limb(&a, i) != limb(&b, i) {
                return limb(&a, i) < limb(&b, i);
            }
        }
        true
    }

    /// Check a level's schedule against the statements it is sized from,
    /// without the rounded logarithms of [`Policy::security`]: the Johnson
    /// list bound, the DKT26 count as its theorem gives it, the BEEP bound on
    /// each fold's DEEP samples and the bound on the queries.
    fn check_level_exactly(policy: &Policy, level: usize, log: usize) {
        let params = policy.params(level, log);
        let sec = policy.security(&params, level);
        let (n, agreement, list) = (
            sec.positions as u128,
            sec.agreement as u128,
            sec.list as u128,
        );
        // Lanes have degree at most D.
        let degree = policy.code_dimension(&params) as u128 - 1;
        let folds = params.lanes_log;
        let raise = ((sec.final_agreement - sec.agreement) / folds) as u128;
        assert_eq!(sec.final_agreement, sec.agreement + folds * raise as usize);
        assert!(sec.final_agreement < sec.positions);

        // Two codewords of the interleaved code agree on at most D rows, so
        // at most n (A - D) / (A^2 - n D) of them agree with a word on A rows.
        assert!(degree < agreement && agreement * agreement > n * degree);
        assert!(list >= n * (agreement - degree) / (agreement * agreement - n * degree));

        // The parameters of the DKT26 statement: the least m >= 3 with
        // 2 m A >= (2 m + 1) sqrt(D n), and with t = m + 1/2 the degrees
        // B = ceil(t sqrt(n / D)) - 1 and H = ceil(t^2 n / (3 D)) - 1.
        let m = (3u128..)
            .find(|m| (2 * m * agreement).pow(2) >= (2 * m + 1).pow(2) * degree * n)
            .unwrap();
        let scaled = (2 * m + 1).pow(2) * n;
        let mut above = (scaled / (4 * degree)).isqrt();
        while 4 * degree * above * above < scaled {
            above += 1;
        }
        let (b, h) = (above - 1, scaled.div_ceil(12 * degree) - 1);
        // Its count for a line, before the closed form that the schedule
        // uses: at most E = (2 B - 1) H + (n - D) (B + H psi) / (A - D)
        // + (n - D - 1) B challenges are exceptional, and E is below that form.
        let psi = 1 + (2 * degree - 1) * (2 * b - 1) + 2 * b.saturating_sub(2 * degree + 1);
        let scaled_count = ((2 * b - 1) * h + (n - degree - 1) * b) * (agreement - degree)
            + (n - degree) * (b + h * psi);
        let count =
            dkt26_johnson_mca_exceptional_count(sec.positions, degree as usize + 1, sec.agreement)
                .unwrap();
        assert!(scaled_count < count * (agreement - degree));

        // BEEP Theorem 3.4, second part, at fold j, whose output is asked
        // A + j s agreeing rows with the agreement loss s. A line holds at
        // most N = max(2, 1 + (n - A - j s) / (s + 1)) of the challenges, and
        // for t >= N + 1 more than t - 1 + 2 L challenges are bad for at most
        // (count L)^3 eps / (t (t - 1) (t - N)) of the samples.
        let t = (1u128 << sec.fold_work) - 2 * list + 1;
        assert!(t - 1 + 2 * list <= 1 << sec.fold_work);
        for fold in 1..=folds {
            let half_log = log - fold;
            let samples = sec.fold_samples(half_log);
            assert!(samples >= 1);
            let far = n - agreement - fold as u128 * raise;
            // (s + 1) (t - N), which is above s when t >= N + 1.
            let gap = ((t - 2) * (raise + 1)).min(((t - 1) * (raise + 1)).saturating_sub(far));
            assert!(t >= 3 && gap > raise, "level {level} fold {fold}");
            // The samples are zero on a nonzero message for at most
            // ((2^half_log - 1) / 2^128)^samples of the points.
            let evader = core::iter::repeat_n((1u128 << half_log) - 1, samples);
            let error = product(
                [count * list; 3]
                    .into_iter()
                    .chain(evader)
                    .chain([raise + 1]),
            );
            assert!(
                at_most(
                    &error,
                    TARGET,
                    &product([t, t - 1, gap]),
                    FIELD_BITS * samples
                ),
                "level {level} fold {fold}",
            );
        }

        // A codeword outside the folded word's list agrees with that word on
        // fewer rows than the last fold asks, A', so distinct rows all agree
        // with probability at most the product of (A' - 1 - i) / (n - i). The
        // raise is the largest that keeps the count of the queries.
        let bits = TARGET + 1 - policy.query_work;
        let most = sec.final_agreement as u128 - 1;
        let rows = 0..sec.queries as u128;
        assert!(at_most(
            &product(rows.clone().map(|i| most.saturating_sub(i))),
            bits,
            &product(rows.map(|i| n - i)),
            0,
        ));
        assert_eq!(
            distinct_queries(sec.positions, sec.agreement, bits),
            sec.queries
        );
        let next = sec.final_agreement + folds;
        assert!(next >= sec.positions || distinct_queries(sec.positions, next, bits) > sec.queries);
    }

    #[test]
    fn explicit_slack_schedules_meet_both_theorems_in_exact_arithmetic() {
        // The two helpers, on values that are checked by hand.
        assert!(at_most(&product([3, 5]), 2, &product([15]), 2));
        assert!(!at_most(
            &product([u128::MAX, 4]),
            0,
            &product([u128::MAX]),
            1
        ));
        assert!(at_most(&product([u128::MAX; 3]), 0, &product([1]), 384));

        let check = |policy: Policy| {
            check_level_exactly(&policy, 0, policy.packed_log);
            check_level_exactly(&policy, 1, policy.packed_log - FIRST_FOLD_LOG);
        };
        // The key switch authorization, the payments of 2 and of 5 notes and
        // the Recovery keys at the sizes of the tests above.
        for (packed_log, rates, work, second_fold, words, slacks) in [
            (13, [4, 7], 13, 3, 3_700, [12, 10]),
            (15, [6, 8], 18, 3, 29_076, [14, 10]),
            (16, [6, 8], 18, 4, 60_599, [14, 10]),
            (17, [6, 8], 18, 4, 97_792, [14, 10]),
            (17, [6, 8], 18, 4, 98_975, [14, 10]),
            (17, [6, 8], 18, 3, 125_201, [14, 10]),
            (17, [6, 8], 18, 3, 128_000, [14, 10]),
        ] {
            check(Policy::new(packed_log, rates, work, second_fold, words, Some(slacks)).unwrap());
        }
        // The corners of the ranges that `Policy::new` takes.
        let mut checked = 0;
        for packed_log in [12, 15, 18] {
            for rates in [[4, 5], [4, 8], [7, 5], [7, 8]] {
                for second_fold in [3, MAX_SECOND_FOLD_LOG] {
                    for slacks in [[8, 8], [14, 10], [14, 14]] {
                        for words in [1, 1 << (packed_log - 2), 1 << (packed_log - 1)] {
                            let policy = Policy::new(
                                packed_log,
                                rates,
                                18,
                                second_fold,
                                words,
                                Some(slacks),
                            );
                            if let Some(policy) = policy {
                                check(policy);
                                checked += 1;
                            }
                        }
                    }
                }
            }
        }
        assert!(checked >= 100, "{checked} policies");
    }

    #[test]
    fn a_level_outside_the_dkt26_range_has_no_schedule() {
        let made = Policy::new(13, [4, 7], 13, 3, 1, Some([12, 10])).unwrap();
        let log = made.packed_log - FIRST_FOLD_LOG;
        assert!(made.try_security(&made.params(1, log), 1).is_some());
        // `Policy::new` keeps at least 12 coefficients in a lane. A second
        // fold wider than it takes leaves one, and the count needs two.
        let wide = Policy {
            levels: [
                made.levels[0],
                Level {
                    lanes_log: 8,
                    ..made.levels[1]
                },
            ],
            ..made
        };
        let params = wide.params(1, log);
        assert_eq!(wide.code_dimension(&params), 1);
        assert!(wide.try_security(&params, 1).is_none());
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
    fn wire_vectors_use_one_frame_each() {
        let fields = [F::from_bits(5), F::from_bits(11)];
        let hashes = [[19; size_of::<Hash>()], [37; size_of::<Hash>()]];
        let field_bytes = fields.map(F::to_bytes);
        let mut reference = Blake2sTranscript::with_domain(OPENING_DOMAIN);
        reference.absorb_slice(field_bytes.as_flattened());
        reference.absorb_slice(hashes.as_flattened());
        reference.absorb_slice(&[]);
        let expected = reference.field();

        let mut prover = Transcript::new(Wire::Prove(Vec::new()));
        assert_eq!(
            prover.fields(fields.len(), || fields.to_vec()).unwrap(),
            fields
        );
        assert_eq!(
            prover
                .framed_bytes(hashes.len(), || hashes.to_vec())
                .unwrap(),
            hashes
        );
        assert!(prover.fields(0, Vec::new).unwrap().is_empty());
        assert_eq!(prover.challenger.field(), expected);
        let Wire::Prove(encoded) = prover.wire else {
            unreachable!()
        };
        assert_eq!(
            encoded,
            [field_bytes.as_flattened(), hashes.as_flattened()].concat()
        );

        let mut verifier = Transcript::new(Wire::Verify(&encoded));
        assert_eq!(
            verifier.fields(fields.len(), || unreachable!()).unwrap(),
            fields
        );
        assert_eq!(
            verifier
                .framed_bytes(hashes.len(), || unreachable!())
                .unwrap(),
            hashes
        );
        assert!(verifier.fields(0, || unreachable!()).unwrap().is_empty());
        assert!(matches!(verifier.wire, Wire::Verify([])));
        assert_eq!(verifier.challenger.field(), expected);
    }

    #[test]
    fn final_rows_round_trip_through_the_wire() {
        let weights = [F::ZERO, F::from_bits(11), F::from_bits(3), F::ONE];
        let values: Vec<_> = (1..=8).map(F::from_bits).collect();
        let expected = |i: usize| dot(&values[i * 4..(i + 1) * 4], &weights);
        let mut prover = Wire::Prove(Vec::new());
        assert_eq!(
            prover.final_rows(2, &weights, || values.clone(), expected),
            Some(values.clone())
        );
        let Wire::Prove(encoded) = prover else {
            unreachable!()
        };
        assert_eq!(encoded.len(), 6 * size_of::<F>());
        let mut verifier = Wire::Verify(&encoded);
        assert_eq!(
            verifier.final_rows(2, &weights, || unreachable!(), expected),
            Some(values.clone())
        );
        assert!(matches!(verifier, Wire::Verify([])));
        let mut truncated = Wire::Verify(&encoded[..encoded.len() - 1]);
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
        policy.bind_policy(&mut transcript.challenger, root);
        transcript.challenger.absorb_slice(&binding.values);
        transcript.challenger.absorb_slice(&context);
        weights.absorb(&mut transcript.challenger);
        let mut dense = policy
            .mask_layout()
            .extend_weights(&weights.into_dense())
            .unwrap();
        transcript.challenger.absorb_slice(&target.to_bytes());
        let pins = policy.binding_points(root);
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
                    .wire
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
                .wire
                .fixed(hash_count, || witness.oracle().open(&indices))
                .unwrap();
            if salted(level) {
                let _salts = transcript
                    .wire
                    .fixed(indices.len(), || witness.oracle().salts(&indices))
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
        let mut message = policy.prepare_message(&words).unwrap();
        assert!(message[end..].iter().all(|&w| w == F::ZERO));

        // Positive control: with a clean zero tail and no level-1 injection,
        // `cheating_prove` must produce a proof that `verify` accepts.
        let clean_message = policy.prepare_message(&words).unwrap();
        let clean_oracle = policy.initial_params().commit(&clean_message, None);
        let clean_root = clean_oracle.root();
        let clean_binding = policy.bind(clean_root, &clean_message);
        let clean_ext = layout
            .extend_weights(&weights.clone().into_dense())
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
            .extend_weights(&weights.clone().into_dense())
            .unwrap();
        let honest_target = dot(&extended, &message);
        message[end] = F::from_bits(0xcafe_babe);
        let bad_oracle = policy.initial_params().commit(&message, None);
        let bad_root = bad_oracle.root();
        let bad_binding = policy.bind(bad_root, &message);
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
                message.clone(),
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
        let inverse_rate_logs = [4, 7];
        let query_work = 13;
        for second_fold_log in [3, 4] {
            let final_lanes = 1 << (FIRST_FOLD_LOG + second_fold_log);
            for packed_log in [12, 13, 15] {
                let cap = (1 << packed_log) - fixed_mask::PAD_WORDS;
                let cases = [0, 1, final_lanes - 1, final_lanes, final_lanes + 1, cap];
                for data_words in cases {
                    for slack in [8u8, 10, 12, 14] {
                        let slack_logs = Some([slack, slack]);
                        let Some(policy) = Policy::new(
                            packed_log,
                            inverse_rate_logs,
                            query_work,
                            second_fold_log,
                            data_words,
                            slack_logs,
                        ) else {
                            let candidate = Policy {
                                packed_log,
                                levels: [
                                    Level {
                                        lanes_log: FIRST_FOLD_LOG,
                                        inverse_rate_log: inverse_rate_logs[0],
                                    },
                                    Level {
                                        lanes_log: second_fold_log,
                                        inverse_rate_log: inverse_rate_logs[1],
                                    },
                                ],
                                query_work,
                                slack_logs,
                                data_words,
                                fold_raise: 0,
                            };
                            let layout = candidate.mask_layout();
                            assert!(layout.fits());
                            assert!(
                                candidate.view_count() + candidate.closed_row_reserve()
                                    > layout.pads(),
                                "unexpected rejection for packed log {packed_log}, second fold log {second_fold_log}, data words {data_words}, slack log {slack}"
                            );
                            continue;
                        };
                        exercised.insert((second_fold_log, packed_log));
                        if data_words == cap {
                            exercised_caps.insert((second_fold_log, packed_log));
                        }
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
        // The 16-lane second fold exceeds the fixed pad budget on a full 2^12 domain.
        let mut expected_caps = expected;
        expected_caps.remove(&(4, 12));
        assert_eq!(exercised_caps, expected_caps);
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
            p_a.binding_points(opening.root),
            p_b.binding_points(opening.root)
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

    #[test]
    fn basis_prefix_matches_full_scaled_basis() {
        let log = 8;
        let basis = NovelBasis::new(log);
        let points = [
            F::ZERO,
            F::ONE,
            F::from_bits(0xbeef),
            F::from_bits(u128::MAX),
        ];
        let scales = [F::ZERO, F::ONE, F::from_bits(0x1234_5678_9abc_def1)];
        for &point in &points {
            for &scale in &scales {
                let full = basis.scaled_at(log, point, scale);
                for len in [0, 1, 2, 3, 4, 5, 15, 16, 17, 63, 128, 129, 200, 255, 256] {
                    let mut prefix = vec![F::ZERO; len];
                    basis_prefix_into(&basis, log, point, scale, &mut prefix);
                    assert_eq!(prefix.as_slice(), &full[..len], "len={len}");
                }
            }
        }
    }

    #[test]
    fn nonzero_suffix_fallback_matches_dense_binding_and_is_rejected_by_prove() {
        let mut stream = Stream(99);
        let policy = Policy::new(13, [4, 7], 13, 3, 3_700, Some([12, 10])).unwrap();
        let words: Vec<_> = (0..policy.data_words).map(|_| stream.random()).collect();
        let weights = PackedWeights::for_test(policy.data_words, || stream.random());
        let mut message = policy.prepare_message(&words).unwrap();
        let message_end = policy.mask_layout().message_end();
        assert!(message_end < message.len());
        // Corrupt the zero suffix past `message_end` to force the full-length fallback.
        message[message_end] = F::from_bits(0xdead_beef_cafe_babe_1234_5678_9abc_def0);
        *message.last_mut().unwrap() = F::from_bits(0x1357_9bdf_2468_ace0_fedc_ba98_7654_3210);

        let oracle = policy.initial_params().commit(&message, None);
        let root = oracle.root();
        let binding = policy.bind(root, &message);

        // Compare `Policy::bind` against dense `binding_weights` dot products.
        let dense_weights = policy.binding_weights(root, &NovelBasis::new(policy.packed_log));
        let mut expected = [0u8; BINDING_BYTES];
        for (dst, row) in expected.as_chunks_mut().0.iter_mut().zip(dense_weights) {
            *dst = dot(&message, &row).to_bytes();
        }
        assert_eq!(binding.values, expected);

        // `prove` must execute the full-length fallback without panicking and
        // reject the nonzero trailing words at the terminal check.
        let extended = policy
            .mask_layout()
            .extend_weights(&weights.clone().into_dense())
            .unwrap();
        let claim = PackedClaim {
            root,
            binding: &binding,
            context: [5; 32],
            weights,
            target: dot(&extended, &message),
        };
        assert!(prove(&policy, claim, message, &oracle).is_none());
    }
}
