//! Interleaved Reed–Solomon encoding on binary subspaces and BLAKE2s-256
//! multiproofs. A Merkle leaf contains all lanes at a single evaluation point.

use std::borrow::Cow;
use std::ops::Deref;
use std::sync::{LazyLock, OnceLock};

use crate::{
    binary_field::{self, F128 as F, ProductSum},
    multicore::prelude::*,
};

pub(crate) type Hash = [u8; blake2s_simd::OUTBYTES];
/// Salts and secret seeds retain their original width.
pub(super) type Seed = [u8; blake2s_simd::OUTBYTES];

#[derive(Clone, Copy)]
pub(super) struct Code {
    pub(super) message_log: usize,
    pub(super) lanes_log: usize,
    pub(super) log_inv_rate: usize,
}

impl Code {
    pub(super) fn positions(self) -> usize {
        1 << (self.message_log - self.lanes_log + self.log_inv_rate)
    }

    pub(super) fn lanes(self) -> usize {
        1 << self.lanes_log
    }

    #[cfg(test)]
    fn commit(self, message: &[F]) -> Oracle {
        assert_eq!(message.len(), 1 << self.message_log);
        let log = self.message_log - self.lanes_log;
        let basis = NovelBasis::new(log);
        let twiddles = basis.twiddles(log);
        let mut codeword = vec![F::ZERO; self.positions() * self.lanes()];
        let transform = |coset: usize, block: &mut [F]| {
            block.copy_from_slice(message);
            let offset = F::from_bits((coset * (message.len() / self.lanes())) as u128);
            basis.evaluate_coset(block, self.lanes(), offset, &twiddles);
        };
        #[cfg(feature = "multicore")]
        codeword
            .par_chunks_mut(message.len())
            .enumerate()
            .for_each(|(i, block)| transform(i, block));
        #[cfg(not(feature = "multicore"))]
        codeword
            .chunks_mut(message.len())
            .enumerate()
            .for_each(|(i, block)| transform(i, block));

        let leaves = hash_leaves(&codeword, self.lanes());
        Oracle::new(self, RowSource::Encoded(codeword), leaves)
    }

    /// Hash each coset as it is encoded. Keep the message and salt seed so
    /// sampled rows can be regenerated after the root is bound.
    pub(super) fn commit_salted(self, message: &[F], seed: Seed) -> Oracle {
        assert_eq!(message.len(), 1 << self.message_log);
        let log = self.message_log - self.lanes_log;
        if crate::lowmem::active() && log > 0 {
            return self.commit_salted_roots(message, seed);
        }
        let rows_per_coset = 1 << log;
        let cosets = self.positions() >> log;
        let basis = NovelBasis::cached_or_new(log);
        let twiddles = basis.twiddles_cached(log);
        let serial_leaves = cfg!(feature = "experimental-circuit")
            && cosets >= crate::multicore::current_num_threads();
        let mut leaves = vec![[0; size_of::<Hash>()]; self.positions()];
        let opt_h = crate::hash_opt::enabled();
        let base_stream = opt_h.then(|| crate::suite::salts(&seed));
        let scratch = || {
            (
                vec![F::ZERO; message.len()],
                vec![[0; size_of::<Seed>()]; rows_per_coset],
            )
        };
        let hash_coset = |(block, salts): &mut (Vec<F>, Vec<Seed>),
                          (coset, leaves): (usize, &mut [Hash])| {
            let first_row = coset * rows_per_coset;
            block.copy_from_slice(message);
            basis.evaluate_coset(
                block,
                self.lanes(),
                F::from_bits(first_row as u128),
                &twiddles,
            );

            let mut stream = base_stream
                .as_ref()
                .cloned()
                .unwrap_or_else(|| crate::suite::salts(&seed));
            stream.set_position((first_row * size_of::<Seed>()) as u64);
            stream.fill(salts.as_flattened_mut());
            if opt_h || serial_leaves {
                hash_salted_leaves_serial(block, salts, self.lanes(), leaves);
            } else {
                hash_salted_leaves(block, salts, self.lanes(), leaves);
            }
        };
        #[cfg(feature = "multicore")]
        leaves
            .par_chunks_mut(rows_per_coset)
            .enumerate()
            .for_each_init(scratch, hash_coset);
        #[cfg(not(feature = "multicore"))]
        {
            let mut scratch = scratch();
            for coset in leaves.chunks_mut(rows_per_coset).enumerate() {
                hash_coset(&mut scratch, coset);
            }
        }

        Oracle::new(
            self,
            RowSource::Salted {
                message: message.to_vec(),
                seed,
            },
            leaves,
        )
    }

    /// [`Self::commit_salted`] keeping only the tree above the coset roots.
    /// Queried cosets are encoded and hashed again when opened.
    fn commit_salted_roots(self, message: &[F], seed: Seed) -> Oracle {
        let log = self.message_log - self.lanes_log;
        let cosets = self.positions() >> log;
        let source = RowSource::Salted {
            message: message.to_vec(),
            seed,
        };
        let mut roots = Vec::with_capacity(cosets);
        if cfg!(feature = "experimental-circuit") {
            let basis = NovelBasis::cached_or_new(log);
            let twiddles = basis.twiddles_cached(log);
            let mut scratch = CosetScratch::new(1 << self.message_log, 1 << log);
            for coset in 0..cosets {
                coset_subtree_into(self, &source, coset, &basis, &twiddles, &mut scratch);
                roots.push(scratch.levels.last().unwrap()[0]);
            }
        } else {
            for coset in 0..cosets {
                let (_, levels) = coset_subtree(self, &source, coset);
                roots.push(levels.last().unwrap()[0]);
            }
        }
        let mut levels = vec![Vec::new(); log];
        levels.push(roots);
        while levels.last().unwrap().len() > 1 {
            levels.push(hash_parents(levels.last().unwrap()));
        }
        Oracle {
            code: self,
            source,
            levels,
            lower: log,
            opened: std::sync::Mutex::new(None),
        }
    }

    fn evaluate_rows(self, message: &[F], positions: &[usize]) -> Vec<F> {
        let lanes = self.lanes();
        let log = self.message_log - self.lanes_log;
        let basis = NovelBasis::cached_or_new(log);
        let use_f = crate::binary_field::opt_f_enabled();
        let evaluate = |position: usize,
                        log: usize,
                        coefficients: &[F],
                        output: &mut [F],
                        weights_scratch: &mut Vec<F>| {
            if use_f {
                let len = 1 << log;
                if weights_scratch.len() < len {
                    weights_scratch.resize(len, F::ZERO);
                }
                let w = &mut weights_scratch[..len];
                basis.scaled_at_into(log, F::from_bits(position as u128), F::ONE, w);
                binary_field::evaluate_rows_kernel(coefficients, w, lanes, output);
                return;
            }
            let weights = basis.at(log, F::from_bits(position as u128));
            let mut sums: Vec<_> = (0..lanes).map(|_| ProductSum::default()).collect();
            for (words, weight) in coefficients.chunks_exact(lanes).zip(weights) {
                for (sum, &word) in sums.iter_mut().zip(words) {
                    sum.add(word, weight);
                }
            }
            for (value, sum) in output.iter_mut().zip(sums) {
                *value = sum.sum();
            }
        };
        let mut ordered: Vec<_> = positions.iter().copied().zip(0..positions.len()).collect();
        ordered.sort_unstable();
        let mut values = vec![F::ZERO; positions.len() * lanes];
        #[cfg(feature = "multicore")]
        if cfg!(feature = "experimental-circuit")
            && positions.len() >= 4
            && crate::multicore::current_num_threads() > 1
        {
            let groups: Vec<&[(usize, usize)]> =
                ordered.chunk_by(|a, b| a.0 >> log == b.0 >> log).collect();
            let results: Vec<Vec<(usize, Vec<F>)>> = groups
                .into_par_iter()
                .map_init(
                    || (Vec::<F>::new(), Vec::<F>::new()),
                    |(weights_scratch, folded), queries| {
                        let mut out = Vec::with_capacity(queries.len());
                        if log == 0 || queries.len() == 1 {
                            for &(position, index) in queries {
                                let mut row = vec![F::ZERO; lanes];
                                evaluate(position, log, message, &mut row, weights_scratch);
                                out.push((index, row));
                            }
                            return out;
                        }
                        let half = 1 << (log - 1);
                        let mut upper_half = queries[0].0 & half != 0;
                        let at = basis.subspace(log - 1, F::from_bits(queries[0].0 as u128));
                        let (lo, hi) = message.split_at(message.len() / 2);
                        if use_f {
                            folded.resize(lo.len(), F::ZERO);
                            binary_field::mul_add_scalar_into(lo, hi, folded, at);
                        } else {
                            folded.clear();
                            folded.extend(lo.iter().zip(hi).map(|(&a, &b)| a + b * at));
                        }
                        for &(position, index) in queries {
                            if (position & half != 0) != upper_half {
                                for (value, &coefficient) in folded.iter_mut().zip(hi) {
                                    *value += coefficient;
                                }
                                upper_half = !upper_half;
                            }
                            let mut row = vec![F::ZERO; lanes];
                            evaluate(position, log - 1, folded, &mut row, weights_scratch);
                            out.push((index, row));
                        }
                        out
                    },
                )
                .collect();
            for group in results {
                for (index, row) in group {
                    values[index * lanes..][..lanes].copy_from_slice(&row);
                }
            }
            return values;
        }
        let mut weights_scratch = if use_f {
            vec![F::ZERO; 1 << log]
        } else {
            Vec::new()
        };
        let mut folded = Vec::new();
        for queries in ordered.chunk_by(|a, b| a.0 >> log == b.0 >> log) {
            if log == 0 || queries.len() == 1 {
                for &(position, index) in queries {
                    evaluate(
                        position,
                        log,
                        message,
                        &mut values[index * lanes..][..lanes],
                        &mut weights_scratch,
                    );
                }
                continue;
            }
            // The highest basis coordinate is constant on each half of
            // this coset. Share its contraction across the queried rows.
            let half = 1 << (log - 1);
            let mut upper_half = queries[0].0 & half != 0;
            let at = basis.subspace(log - 1, F::from_bits(queries[0].0 as u128));
            let (lo, hi) = message.split_at(message.len() / 2);
            if use_f {
                folded.resize(lo.len(), F::ZERO);
                binary_field::mul_add_scalar_into(lo, hi, &mut folded, at);
            } else {
                folded.clear();
                folded.extend(lo.iter().zip(hi).map(|(&a, &b)| a + b * at));
            }
            for &(position, index) in queries {
                if (position & half != 0) != upper_half {
                    for (value, &coefficient) in folded.iter_mut().zip(hi) {
                        *value += coefficient;
                    }
                    upper_half = !upper_half;
                }
                evaluate(
                    position,
                    log - 1,
                    &folded,
                    &mut values[index * lanes..][..lanes],
                    &mut weights_scratch,
                );
            }
        }
        values
    }
}

const MAX_CACHED_LOG: usize = 18;

fn build_basis_tables(log: usize) -> (Vec<F>, Vec<F>) {
    let mut normalizers = Vec::with_capacity(log);
    for i in 0..log {
        let mut value = F::from_bits(1 << i);
        for &norm in &normalizers {
            value *= value + norm;
        }
        normalizers.push(value);
    }
    let inverses = normalizers.iter().map(|v| v.inverse()).collect();
    (normalizers, inverses)
}

/// The normalized subspace polynomial S_i is zero on the span of
/// 1, X, ..., X^(i-1), and S_i(X^i) is one. The basis polynomial with index j
/// is the product of S_i over the set bits i of j.
pub(super) struct NovelBasis {
    normalizers: Cow<'static, [F]>,
    inverses: Cow<'static, [F]>,
}

static CACHED_BASIS: LazyLock<NovelBasis> = LazyLock::new(|| {
    let (normalizers, inverses) = build_basis_tables(MAX_CACHED_LOG);
    NovelBasis {
        normalizers: Cow::Owned(normalizers),
        inverses: Cow::Owned(inverses),
    }
});
static CACHED_TWIDDLES: [OnceLock<Vec<Vec<F>>>; MAX_CACHED_LOG + 1] =
    [const { OnceLock::new() }; MAX_CACHED_LOG + 1];

pub(super) enum BasisRef {
    Static(&'static NovelBasis),
    Owned(NovelBasis),
}

impl Deref for BasisRef {
    type Target = NovelBasis;

    fn deref(&self) -> &NovelBasis {
        match self {
            Self::Static(b) => b,
            Self::Owned(b) => b,
        }
    }
}

enum TwiddlesRef {
    Static(&'static [Vec<F>]),
    Owned(Vec<Vec<F>>),
}

impl Deref for TwiddlesRef {
    type Target = [Vec<F>];

    fn deref(&self) -> &[Vec<F>] {
        match self {
            Self::Static(t) => t,
            Self::Owned(t) => t,
        }
    }
}

impl NovelBasis {
    pub(super) fn cached_or_new(log: usize) -> BasisRef {
        if cfg!(feature = "experimental-circuit") && log <= MAX_CACHED_LOG {
            BasisRef::Static(&CACHED_BASIS)
        } else {
            BasisRef::Owned(Self::new(log))
        }
    }

    fn twiddles_cached(&self, log: usize) -> TwiddlesRef {
        if cfg!(feature = "experimental-circuit") && log <= MAX_CACHED_LOG {
            TwiddlesRef::Static(CACHED_TWIDDLES[log].get_or_init(|| CACHED_BASIS.twiddles(log)))
        } else {
            TwiddlesRef::Owned(self.twiddles(log))
        }
    }

    pub(super) fn new(log: usize) -> Self {
        if crate::binary_field::opt_f_enabled() && log <= MAX_CACHED_LOG {
            let cached = &*CACHED_BASIS;
            return Self {
                normalizers: Cow::Borrowed(&cached.normalizers[..log]),
                inverses: Cow::Borrowed(&cached.inverses[..log]),
            };
        }
        let (normalizers, inverses) = build_basis_tables(log);
        Self {
            normalizers: Cow::Owned(normalizers),
            inverses: Cow::Owned(inverses),
        }
    }

    pub(super) fn at(&self, log: usize, point: F) -> Vec<F> {
        self.scaled_at(log, point, F::ONE)
    }

    pub(super) fn scaled_at(&self, log: usize, point: F, weight: F) -> Vec<F> {
        if crate::binary_field::opt_f_enabled() {
            let mut output = vec![F::ZERO; 1 << log];
            self.scaled_at_into(log, point, weight, &mut output);
            return output;
        }
        let mut output = Vec::with_capacity(1 << log);
        output.push(weight);
        let mut value = point;
        for i in 0..log {
            let normalized = value * self.inverses[i];
            for j in 0..output.len() {
                output.push(output[j] * normalized);
            }
            value *= value + self.normalizers[i];
        }
        output
    }

    pub(super) fn scaled_at_into(&self, log: usize, point: F, weight: F, output: &mut [F]) {
        debug_assert_eq!(output.len(), 1 << log);
        output[0] = weight;
        let mut value = point;
        for i in 0..log {
            let half = 1 << i;
            let normalized = value * self.inverses[i];
            let (lo, hi) = output[..2 * half].split_at_mut(half);
            binary_field::mul_scalar_into(lo, hi, normalized);
            value *= value + self.normalizers[i];
        }
    }

    /// Fold the low `folds.len()` basis coordinates of
    /// `self.scaled_at(folds.len() + final_log, point, weight)` at `folds`
    /// and expand only the remaining `final_log` coordinates into `output`.
    pub(super) fn fold_and_expand_into(
        &self,
        point: F,
        weight: F,
        folds: &[F],
        final_log: usize,
        output: &mut [F],
    ) {
        debug_assert_eq!(output.len(), 1 << final_log);
        let mut value = point;
        let mut scale = weight;
        for (i, &r) in folds.iter().enumerate() {
            let normalized = value * self.inverses[i];
            scale *= F::ONE + r * (F::ONE + normalized);
            value *= value + self.normalizers[i];
        }
        if scale == F::ZERO {
            output.fill(F::ZERO);
            return;
        }
        output[0] = scale;
        let base = folds.len();
        for j in 0..final_log {
            let i = base + j;
            let half = 1 << j;
            let normalized = value * self.inverses[i];
            let (lo, hi) = output[..2 * half].split_at_mut(half);
            binary_field::mul_scalar_into(lo, hi, normalized);
            value *= value + self.normalizers[i];
        }
    }

    /// Factor `self.scaled_at(log, point, scale)` into `(outer, inner)` of
    /// lengths `1 << (log - lanes_log)` and `1 << lanes_log` such that
    /// `scaled_at[i * (1 << lanes_log) + j] == outer[i] * inner[j]`.
    pub(super) fn split_factors(
        &self,
        log: usize,
        lanes_log: usize,
        point: F,
        scale: F,
    ) -> (Vec<F>, Vec<F>) {
        debug_assert!(lanes_log < log);
        let mut inner = vec![F::ZERO; 1 << lanes_log];
        inner[0] = scale;
        let mut value = point;
        for i in 0..lanes_log {
            let half = 1 << i;
            let normalized = value * self.inverses[i];
            let (lo, hi) = inner[..2 * half].split_at_mut(half);
            binary_field::mul_scalar_into(lo, hi, normalized);
            value *= value + self.normalizers[i];
        }
        let outer_log = log - lanes_log;
        let mut outer = vec![F::ZERO; 1 << outer_log];
        outer[0] = F::ONE;
        for j in 0..outer_log {
            let i = lanes_log + j;
            let half = 1 << j;
            let normalized = value * self.inverses[i];
            let (lo, hi) = outer[..2 * half].split_at_mut(half);
            binary_field::mul_scalar_into(lo, hi, normalized);
            value *= value + self.normalizers[i];
        }
        (outer, inner)
    }

    fn subspace(&self, i: usize, mut point: F) -> F {
        for &norm in &self.normalizers[..i] {
            point *= point + norm;
        }
        point * self.inverses[i]
    }

    fn twiddles(&self, log: usize) -> Vec<Vec<F>> {
        (0..log)
            .map(|i| {
                let mut values = Vec::with_capacity(1 << (log - i - 1));
                values.push(F::ZERO);
                for bit in i + 1..log {
                    let delta = self.subspace(i, F::from_bits(1 << bit));
                    for j in 0..values.len() {
                        values.push(values[j] + delta);
                    }
                }
                values
            })
            .collect()
    }

    fn evaluate_coset(&self, values: &mut [F], lanes: usize, mut offset: F, twiddles: &[Vec<F>]) {
        let log = twiddles.len();
        if crate::binary_field::opt_f_enabled() && log <= 32 {
            let mut shifts = [F::ZERO; 32];
            for ((slot, &norm), &inv) in shifts
                .iter_mut()
                .zip(&self.normalizers[..log])
                .zip(&self.inverses[..log])
            {
                *slot = offset * inv;
                offset *= offset + norm;
            }
            binary_field::evaluate_coset_kernel(values, lanes, &shifts[..log], twiddles);
            return;
        }
        let shifts: Vec<_> = self.normalizers[..log]
            .iter()
            .zip(&self.inverses[..log])
            .map(|(&norm, &inverse)| {
                let shift = offset * inverse;
                offset *= offset + norm;
                shift
            })
            .collect();
        if crate::binary_field::opt_f_enabled() {
            binary_field::evaluate_coset_kernel(values, lanes, &shifts, twiddles);
            return;
        }

        // Combine consecutive butterflies so each four-lane group is read
        // once per two stages. The cosets share the twiddles by linearity.
        let mut stages = (0..twiddles.len()).rev();
        while let Some(i) = stages.next() {
            let block_width = lanes << (i + 1);
            if let Some(j) = stages.next() {
                let n = block_width / 4;
                for (k, block) in values.chunks_exact_mut(block_width).enumerate() {
                    let high = twiddles[i][k] + shifts[i];
                    let low_left = twiddles[j][2 * k] + shifts[j];
                    let low_right = twiddles[j][2 * k + 1] + shifts[j];
                    let (left, right) = block.split_at_mut(2 * n);
                    let (a, b) = left.split_at_mut(n);
                    let (c, d) = right.split_at_mut(n);
                    for k in 0..n {
                        let upper_a = a[k] + c[k] * high;
                        let upper_b = b[k] + d[k] * high;
                        let upper_c = upper_a + c[k];
                        let upper_d = upper_b + d[k];
                        a[k] = upper_a + upper_b * low_left;
                        b[k] = a[k] + upper_b;
                        c[k] = upper_c + upper_d * low_right;
                        d[k] = c[k] + upper_d;
                    }
                }
            } else {
                for (block, &twiddle) in values.chunks_exact_mut(block_width).zip(&twiddles[i]) {
                    let (low, high) = block.split_at_mut(block_width / 2);
                    let twiddle = twiddle + shifts[i];
                    for (a, b) in low.iter_mut().zip(high) {
                        *a += *b * twiddle;
                        *b += *a;
                    }
                }
            }
        }
    }
}

// Personalization occupies the parameter block, leaving exactly one block for both children.
const _: () = assert!(2 * size_of::<Hash>() == blake2s_simd::BLOCKBYTES);

fn tree_params(personal: &[u8; blake2s_simd::PERSONALBYTES]) -> blake2s_simd::Params {
    let mut params = blake2s_simd::Params::new();
    params.personal(personal);
    params
}

fn tree_domain(personal: &[u8; blake2s_simd::PERSONALBYTES]) -> blake2s_simd::State {
    tree_params(personal).to_state()
}

static NODE_PARAMS: LazyLock<blake2s_simd::Params> = LazyLock::new(|| tree_params(b"HinokiN1"));
static SALTED_LEAF_PARAMS: LazyLock<blake2s_simd::Params> =
    LazyLock::new(|| tree_params(b"HinokiA1"));
static NODE_HASHER: LazyLock<blake2s_simd::State> = LazyLock::new(|| tree_domain(b"HinokiN1"));
#[cfg(test)]
static LEAF_HASHER: LazyLock<blake2s_simd::State> = LazyLock::new(|| tree_domain(b"HinokiL1"));
static SALTED_LEAF_HASHER: LazyLock<blake2s_simd::State> =
    LazyLock::new(|| tree_domain(b"HinokiA1"));

const LEAF_BATCH_MIN: usize = 4;
const PARENT_BATCH_MIN: usize = 4;
#[cfg(feature = "multicore")]
const PARENT_PAR_MIN: usize = 1024;

#[cfg(test)]
fn hash_leaves(codeword: &[F], lanes: usize) -> Vec<Hash> {
    codeword.par_chunks_exact(lanes).map(hash_leaf).collect()
}

fn hash_salted_leaves_fixed<const LANES: usize, const BYTES: usize>(
    codeword: &[F],
    salts: &[Seed],
    leaves: &mut [Hash],
) {
    const { assert!(BYTES == size_of::<Seed>() + LANES * size_of::<F>()) };
    const B: usize = 8; // MAX_DEGREE on x86_64; stack-only staging (<= 2,304 B for LANES=16)
    let params = &*SALTED_LEAF_PARAMS;
    let mut bufs = [[0u8; BYTES]; B];
    let mut rows = codeword.as_chunks::<LANES>().0.iter();
    let mut salt_iter = salts.iter();

    if blake2s_simd::many::degree() > 1 && leaves.len() >= LEAF_BATCH_MIN {
        let (leaf_chunks, rem) = leaves.as_chunks_mut::<B>();
        for leaf_chunk in leaf_chunks {
            for buf in &mut bufs {
                buf[..32].copy_from_slice(salt_iter.next().unwrap());
                let row = rows.next().unwrap();
                for (dst, &val) in buf[32..].as_chunks_mut::<16>().0.iter_mut().zip(row) {
                    *dst = val.to_bytes();
                }
            }
            let mut jobs = bufs
                .each_ref()
                .map(|b| blake2s_simd::many::HashManyJob::new(params, b));
            blake2s_simd::many::hash_many(jobs.iter_mut());
            for (dst, job) in leaf_chunk.iter_mut().zip(&jobs) {
                *dst = *job.to_hash().as_array();
            }
        }
        let rem_len = rem.len();
        if rem_len >= LEAF_BATCH_MIN {
            for buf in &mut bufs[..rem_len] {
                buf[..32].copy_from_slice(salt_iter.next().unwrap());
                let row = rows.next().unwrap();
                for (dst, &val) in buf[32..].as_chunks_mut::<16>().0.iter_mut().zip(row) {
                    *dst = val.to_bytes();
                }
            }
            let mut jobs = bufs
                .each_ref()
                .map(|b| blake2s_simd::many::HashManyJob::new(params, b));
            blake2s_simd::many::hash_many(jobs[..rem_len].iter_mut());
            for (dst, job) in rem.iter_mut().zip(&jobs[..rem_len]) {
                *dst = *job.to_hash().as_array();
            }
        } else {
            for dst in rem {
                let buf = &mut bufs[0];
                buf[..32].copy_from_slice(salt_iter.next().unwrap());
                let row = rows.next().unwrap();
                for (d, &val) in buf[32..].as_chunks_mut::<16>().0.iter_mut().zip(row) {
                    *d = val.to_bytes();
                }
                *dst = *params.hash(buf).as_array();
            }
        }
        return;
    }

    for dst in leaves {
        let buf = &mut bufs[0];
        buf[..32].copy_from_slice(salt_iter.next().unwrap());
        let row = rows.next().unwrap();
        for (d, &val) in buf[32..].as_chunks_mut::<16>().0.iter_mut().zip(row) {
            *d = val.to_bytes();
        }
        *dst = *params.hash(buf).as_array();
    }
}

fn hash_salted_leaves_serial(codeword: &[F], salts: &[Seed], lanes: usize, leaves: &mut [Hash]) {
    debug_assert_eq!(codeword.len(), leaves.len() * lanes);
    debug_assert_eq!(salts.len(), leaves.len());
    if !crate::hash_opt::enabled() {
        for ((row, salt), leaf) in codeword.chunks_exact(lanes).zip(salts).zip(leaves) {
            *leaf = hash_salted_leaf(row, salt);
        }
        return;
    }
    match lanes {
        1 => hash_salted_leaves_fixed::<1, 48>(codeword, salts, leaves),
        2 => hash_salted_leaves_fixed::<2, 64>(codeword, salts, leaves),
        4 => hash_salted_leaves_fixed::<4, 96>(codeword, salts, leaves),
        8 => hash_salted_leaves_fixed::<8, 160>(codeword, salts, leaves),
        16 => hash_salted_leaves_fixed::<16, 288>(codeword, salts, leaves),
        _ => {
            for ((row, salt), leaf) in codeword.chunks_exact(lanes).zip(salts).zip(leaves) {
                *leaf = hash_salted_leaf(row, salt);
            }
        }
    }
}

/// Batched salted leaf hashing for opened rows in BEEP verification.
pub(super) fn hash_salted_leaves_batch(codeword: &[F], salts: &[Seed], lanes: usize) -> Vec<Hash> {
    if !crate::hash_opt::enabled()
        || blake2s_simd::many::degree() <= 1
        || salts.len() < LEAF_BATCH_MIN
    {
        return codeword
            .chunks_exact(lanes)
            .zip(salts)
            .map(|(row, salt)| hash_salted_leaf(row, salt))
            .collect();
    }
    let mut out = vec![[0u8; size_of::<Hash>()]; salts.len()];
    hash_salted_leaves_serial(codeword, salts, lanes, &mut out);
    out
}

fn hash_salted_leaves(codeword: &[F], salts: &[Seed], lanes: usize, leaves: &mut [Hash]) {
    if crate::hash_opt::enabled() {
        #[cfg(feature = "multicore")]
        {
            const PAR_CHUNK_ROWS: usize = 64;
            if leaves.len() >= 2 * PAR_CHUNK_ROWS {
                leaves
                    .par_chunks_mut(PAR_CHUNK_ROWS)
                    .zip(salts.par_chunks(PAR_CHUNK_ROWS))
                    .zip(codeword.par_chunks(PAR_CHUNK_ROWS * lanes))
                    .for_each(|((out, s), cw)| hash_salted_leaves_serial(cw, s, lanes, out));
                return;
            }
        }
        hash_salted_leaves_serial(codeword, salts, lanes, leaves);
        return;
    }
    codeword
        .par_chunks_exact(lanes)
        .zip(salts)
        .zip(leaves)
        .for_each(|((row, salt), leaf)| *leaf = hash_salted_leaf(row, salt));
}

fn hash_parents_slice(children: &[Hash], out: &mut [Hash]) {
    debug_assert_eq!(children.len(), 2 * out.len());
    const JOB_CHUNK: usize = 16; // 2 * MAX_DEGREE on stack (~1 KiB)
    let params = &*NODE_PARAMS;
    let flat = children.as_flattened();
    let all_pairs = flat.as_chunks::<{ 2 * size_of::<Hash>() }>().0;
    #[cfg(all(target_arch = "x86_64", target_endian = "little"))]
    let done = if out.len() >= 8 {
        crate::transcript::blake2s_avx2::hash_nodes_batch(all_pairs, out)
    } else {
        0
    };
    #[cfg(not(all(target_arch = "x86_64", target_endian = "little")))]
    let done = 0;
    let out = &mut out[done..];
    let rem_pairs = &all_pairs[done..];
    if out.is_empty() {
        return;
    }
    if blake2s_simd::many::degree() > 1 && out.len() >= PARENT_BATCH_MIN {
        let mut pairs = rem_pairs.iter();
        let (out_chunks, rem_out) = out.as_chunks_mut::<JOB_CHUNK>();
        for out_chunk in out_chunks {
            let mut jobs: [blake2s_simd::many::HashManyJob<'_>; JOB_CHUNK] =
                std::array::from_fn(|_| {
                    blake2s_simd::many::HashManyJob::new(params, pairs.next().unwrap())
                });
            blake2s_simd::many::hash_many(jobs.iter_mut());
            for (dst, job) in out_chunk.iter_mut().zip(&jobs) {
                *dst = *job.to_hash().as_array();
            }
        }
        let rem_len = rem_out.len();
        if rem_len >= PARENT_BATCH_MIN {
            let mut jobs: [blake2s_simd::many::HashManyJob<'_>; JOB_CHUNK] =
                std::array::from_fn(|i| {
                    let slice: &[u8] = if i < rem_len {
                        pairs.next().unwrap().as_slice()
                    } else {
                        &[]
                    };
                    blake2s_simd::many::HashManyJob::new(params, slice)
                });
            blake2s_simd::many::hash_many(jobs[..rem_len].iter_mut());
            for (dst, job) in rem_out.iter_mut().zip(&jobs[..rem_len]) {
                *dst = *job.to_hash().as_array();
            }
        } else {
            for (dst, pair) in rem_out.iter_mut().zip(pairs) {
                *dst = *params.hash(pair).as_array();
            }
        }
        return;
    }
    for (dst, pair) in out.iter_mut().zip(rem_pairs) {
        *dst = *params.hash(pair).as_array();
    }
}

fn hash_parents(children: &[Hash]) -> Vec<Hash> {
    if crate::hash_opt::enabled() {
        let count = children.len() / 2;
        let mut parents = vec![[0; size_of::<Hash>()]; count];
        #[cfg(feature = "multicore")]
        if count >= PARENT_PAR_MIN && crate::multicore::current_num_threads() > 1 {
            const CHUNK: usize = 256;
            parents
                .par_chunks_mut(CHUNK)
                .zip(children.par_chunks(2 * CHUNK))
                .for_each(|(out, ch)| hash_parents_slice(ch, out));
            return parents;
        }
        hash_parents_slice(children, &mut parents);
        return parents;
    }
    #[cfg(feature = "multicore")]
    if cfg!(feature = "experimental-circuit")
        && (children.len() < 512 || crate::multicore::current_num_threads() == 1)
    {
        return children
            .as_chunks::<2>()
            .0
            .iter()
            .map(|pair| hash_node(&pair[0], &pair[1]))
            .collect();
    }
    children
        .par_chunks_exact(2)
        .map(|pair| hash_node(&pair[0], &pair[1]))
        .collect()
}

fn hash_parents_into(children: &[Hash], parents: &mut [Hash]) {
    if crate::hash_opt::enabled() {
        #[cfg(feature = "multicore")]
        if parents.len() >= PARENT_PAR_MIN && crate::multicore::current_num_threads() > 1 {
            const CHUNK: usize = 256;
            parents
                .par_chunks_mut(CHUNK)
                .zip(children.par_chunks(2 * CHUNK))
                .for_each(|(out, ch)| hash_parents_slice(ch, out));
            return;
        }
        hash_parents_slice(children, parents);
        return;
    }
    #[cfg(feature = "multicore")]
    if !cfg!(feature = "experimental-circuit")
        || (children.len() >= 512 && crate::multicore::current_num_threads() > 1)
    {
        children
            .par_chunks_exact(2)
            .zip(parents.par_iter_mut())
            .for_each(|(pair, dst)| *dst = hash_node(&pair[0], &pair[1]));
        return;
    }
    children
        .as_chunks::<2>()
        .0
        .iter()
        .zip(parents.iter_mut())
        .for_each(|(pair, dst)| *dst = hash_node(&pair[0], &pair[1]));
}

fn hash_node(left: &Hash, right: &Hash) -> Hash {
    NODE_HASHER
        .clone()
        .update(left)
        .update(right)
        .finalize()
        .as_bytes()
        .try_into()
        .unwrap()
}

#[cfg(test)]
fn hash_leaf(row: &[F]) -> Hash {
    hash_row(LEAF_HASHER.clone(), row)
}

pub(super) fn hash_salted_leaf(row: &[F], salt: &Seed) -> Hash {
    let mut hash = SALTED_LEAF_HASHER.clone();
    hash.update(salt);
    hash_row(hash, row)
}

fn hash_row(mut hash: blake2s_simd::State, row: &[F]) -> Hash {
    let mut bytes = [0; 256];
    for fields in row.chunks(16) {
        for (&value, dst) in fields.iter().zip(bytes.as_chunks_mut().0) {
            *dst = value.to_bytes();
        }
        hash.update(&bytes[..16 * fields.len()]);
    }
    hash.finalize().as_bytes().try_into().unwrap()
}

enum RowSource {
    #[cfg(test)]
    Encoded(Vec<F>),
    Salted {
        message: Vec<F>,
        seed: Seed,
    },
}

pub(super) struct Oracle {
    code: Code,
    source: RowSource,
    levels: Vec<Vec<Hash>>,
    // Levels below this one are not stored. Openings encode their cosets again.
    lower: usize,
    // Siblings found while regenerating rows, for the following `open`.
    opened: std::sync::Mutex<Option<(Vec<usize>, Vec<Hash>)>>,
}

struct CosetScratch {
    block: Vec<F>,
    salts: Vec<Seed>,
    levels: Vec<Vec<Hash>>,
}

impl CosetScratch {
    fn new(message_len: usize, rows_per_coset: usize) -> Self {
        let mut levels = Vec::new();
        let mut n = rows_per_coset;
        loop {
            levels.push(vec![[0; size_of::<Hash>()]; n]);
            if n <= 1 {
                break;
            }
            n /= 2;
        }
        Self {
            block: vec![F::ZERO; message_len],
            salts: vec![[0; size_of::<Seed>()]; rows_per_coset],
            levels,
        }
    }
}

fn coset_subtree_into(
    code: Code,
    source: &RowSource,
    coset: usize,
    basis: &NovelBasis,
    twiddles: &[Vec<F>],
    scratch: &mut CosetScratch,
) {
    let (message, seed) = match source {
        RowSource::Salted { message, seed } => (message, seed),
        #[cfg(test)]
        RowSource::Encoded(_) => unreachable!("salted commitment"),
    };
    let log = code.message_log - code.lanes_log;
    let rows_per_coset = 1 << log;
    let first_row = coset * rows_per_coset;
    scratch.block.copy_from_slice(message);
    basis.evaluate_coset(
        &mut scratch.block,
        code.lanes(),
        F::from_bits(first_row as u128),
        twiddles,
    );
    let mut stream = crate::suite::salts(seed);
    stream.set_position((first_row * size_of::<Seed>()) as u64);
    stream.fill(scratch.salts.as_flattened_mut());
    hash_salted_leaves(
        &scratch.block,
        &scratch.salts,
        code.lanes(),
        &mut scratch.levels[0],
    );
    for level in 1..scratch.levels.len() {
        let (prev, next) = scratch.levels.split_at_mut(level);
        hash_parents_into(&prev[level - 1], &mut next[0]);
    }
}

/// Encode one coset of a salted commitment and hash its subtree, returning
/// the coset's rows and every tree level from its leaves to its root.
fn coset_subtree(code: Code, source: &RowSource, coset: usize) -> (Vec<F>, Vec<Vec<Hash>>) {
    let (message, seed) = match source {
        RowSource::Salted { message, seed } => (message, seed),
        #[cfg(test)]
        RowSource::Encoded(_) => unreachable!("salted commitment"),
    };
    let log = code.message_log - code.lanes_log;
    let rows_per_coset = 1 << log;
    let basis = NovelBasis::new(log);
    let twiddles = basis.twiddles(log);
    let first_row = coset * rows_per_coset;
    let mut block = message.clone();
    basis.evaluate_coset(
        &mut block,
        code.lanes(),
        F::from_bits(first_row as u128),
        &twiddles,
    );
    let mut salts = vec![[0; size_of::<Seed>()]; rows_per_coset];
    let mut stream = crate::suite::salts(seed);
    stream.set_position((first_row * size_of::<Seed>()) as u64);
    stream.fill(salts.as_flattened_mut());
    let mut leaves = vec![[0; size_of::<Hash>()]; rows_per_coset];
    hash_salted_leaves(&block, &salts, code.lanes(), &mut leaves);
    let mut levels = vec![leaves];
    while levels.last().unwrap().len() > 1 {
        levels.push(hash_parents(levels.last().unwrap()));
    }
    (block, levels)
}

impl Oracle {
    fn new(code: Code, source: RowSource, leaves: Vec<Hash>) -> Self {
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            levels.push(hash_parents(levels.last().unwrap()));
        }
        Self {
            code,
            source,
            levels,
            lower: 0,
            opened: std::sync::Mutex::new(None),
        }
    }

    /// Encode the cosets holding sorted distinct `positions` again, returning
    /// their rows and the multiproof siblings in `open` order.
    fn regenerate(&self, positions: &[usize]) -> (Vec<F>, Vec<Hash>) {
        let log = self.lower;
        let lanes = self.code.lanes();
        let mut needed = Vec::new();
        walk(
            positions,
            self.levels.len() - 1,
            |level, position, paired| {
                if !paired {
                    needed.push((level, position ^ 1));
                }
            },
        );
        let mut siblings: Vec<Hash> = needed
            .iter()
            .map(|&(level, position)| {
                if level >= log {
                    self.levels[level][position]
                } else {
                    [0; size_of::<Hash>()]
                }
            })
            .collect();
        let mut rows = vec![F::ZERO; positions.len() * lanes];
        let mut cosets: Vec<usize> = positions.iter().map(|&p| p >> log).collect();
        cosets.dedup();
        if cfg!(feature = "experimental-circuit") {
            let basis = NovelBasis::cached_or_new(log);
            let twiddles = basis.twiddles_cached(log);
            let mut scratch = CosetScratch::new(1 << self.code.message_log, 1 << log);
            for coset in cosets {
                coset_subtree_into(
                    self.code,
                    &self.source,
                    coset,
                    &basis,
                    &twiddles,
                    &mut scratch,
                );
                for (i, &position) in positions.iter().enumerate() {
                    if position >> log == coset {
                        let row = position & ((1 << log) - 1);
                        rows[i * lanes..][..lanes]
                            .copy_from_slice(&scratch.block[row * lanes..][..lanes]);
                    }
                }
                for (sibling, &(level, position)) in siblings.iter_mut().zip(&needed) {
                    if level < log && position >> (log - level) == coset {
                        *sibling = scratch.levels[level][position & ((1 << (log - level)) - 1)];
                    }
                }
            }
        } else {
            for coset in cosets {
                let (block, levels) = coset_subtree(self.code, &self.source, coset);
                for (i, &position) in positions.iter().enumerate() {
                    if position >> log == coset {
                        let row = position & ((1 << log) - 1);
                        rows[i * lanes..][..lanes].copy_from_slice(&block[row * lanes..][..lanes]);
                    }
                }
                for (sibling, &(level, position)) in siblings.iter_mut().zip(&needed) {
                    if level < log && position >> (log - level) == coset {
                        *sibling = levels[level][position & ((1 << (log - level)) - 1)];
                    }
                }
            }
        }
        (rows, siblings)
    }

    pub(super) fn rows(&self, positions: &[usize]) -> Vec<F> {
        if self.lower > 0 {
            let (rows, siblings) = self.regenerate(positions);
            *self.opened.lock().unwrap() = Some((positions.to_vec(), siblings));
            return rows;
        }
        match &self.source {
            #[cfg(test)]
            RowSource::Encoded(codeword) => {
                let lanes = self.code.lanes();
                positions
                    .iter()
                    .flat_map(|&position| {
                        codeword[position * lanes..(position + 1) * lanes]
                            .iter()
                            .copied()
                    })
                    .collect()
            }
            RowSource::Salted { message, .. } => self.code.evaluate_rows(message, positions),
        }
    }

    pub(super) fn salts(&self, positions: &[usize]) -> Vec<Seed> {
        let seed = match &self.source {
            RowSource::Salted { seed, .. } => seed,
            #[cfg(test)]
            RowSource::Encoded(_) => unreachable!("salted commitment"),
        };
        let mut stream = crate::suite::salts(seed);
        positions
            .iter()
            .map(|&position| {
                let mut salt = [0; size_of::<Seed>()];
                stream.set_position((position * size_of::<Seed>()) as u64);
                stream.fill(&mut salt);
                salt
            })
            .collect()
    }

    pub(super) fn root(&self) -> Hash {
        self.levels.last().unwrap()[0]
    }

    pub(super) fn open(&self, positions: &[usize]) -> Vec<Hash> {
        if self.lower > 0 {
            let cached = self.opened.lock().unwrap().take();
            return match cached {
                Some((opened, siblings)) if opened == positions => siblings,
                _ => self.regenerate(positions).1,
            };
        }
        let mut siblings = Vec::new();
        walk(
            positions,
            self.levels.len() - 1,
            |level, position, paired| {
                if !paired {
                    siblings.push(self.levels[level][position ^ 1]);
                }
            },
        );
        siblings
    }
}

/// Traverse sorted distinct positions from the leaves up. Each visited
/// sibling pair contributes one parent, with the left child first if both
/// children are present.
fn walk(positions: &[usize], height: usize, mut visit: impl FnMut(usize, usize, bool)) {
    let mut active = positions.to_vec();
    let mut parents = Vec::with_capacity(active.len());
    for level in 0..height {
        parents.clear();
        let mut i = 0;
        while let Some(&position) = active.get(i) {
            let paired = position & 1 == 0 && active.get(i + 1) == Some(&(position + 1));
            visit(level, position, paired);
            parents.push(position / 2);
            i += 1 + usize::from(paired);
        }
        std::mem::swap(&mut active, &mut parents);
    }
}

pub(super) fn sibling_count(positions: &[usize], leaves: usize) -> usize {
    let mut count = 0;
    walk(positions, leaves.ilog2() as usize, |_, _, paired| {
        count += usize::from(!paired);
    });
    count
}

/// Bounds for distinct queries before their positions are known. If
/// `A[i]` nodes at height `i` cover queries, the proof supplies
/// `2 * A[i+1] - A[i]` siblings there. Summing over heights gives
/// `2 + sum(A[1..height]) - queries` since the root count is one.
pub(super) fn sibling_bounds(queries: usize, leaves: usize) -> (usize, usize) {
    debug_assert!(leaves.is_power_of_two() && leaves > 1 && (1..=leaves).contains(&queries));
    let mut min = 2;
    let mut max = 2;
    for i in 1..leaves.ilog2() {
        // Each active node covers at most 2^i queries.
        min += queries.div_ceil(1 << i);
        max += queries.min(leaves >> i);
    }
    (min - queries, max - queries)
}

fn verify_batched(
    root: Hash,
    leaves: usize,
    positions: &[usize],
    hashes: &[Hash],
    siblings: &[Hash],
) -> bool {
    let height = leaves.ilog2() as usize;
    let mut cur_pos = positions.to_vec();
    let mut next_pos = Vec::with_capacity(positions.len());
    let mut cur_hashes = hashes.to_vec();
    let mut next_hashes = Vec::with_capacity(positions.len());
    let mut pairs = Vec::with_capacity(2 * positions.len());
    let mut sib_idx = 0usize;

    for _ in 0..height {
        next_pos.clear();
        pairs.clear();
        let mut i = 0;
        while i < cur_pos.len() {
            let pos = cur_pos[i];
            let hash = cur_hashes[i];
            let paired = pos & 1 == 0 && cur_pos.get(i + 1) == Some(&(pos + 1));
            let sibling = if paired {
                cur_hashes[i + 1]
            } else {
                let Some(&s) = siblings.get(sib_idx) else {
                    return false;
                };
                sib_idx += 1;
                s
            };
            if pos & 1 == 0 {
                pairs.push(hash);
                pairs.push(sibling);
            } else {
                pairs.push(sibling);
                pairs.push(hash);
            }
            next_pos.push(pos / 2);
            i += 1 + usize::from(paired);
        }
        next_hashes.resize(next_pos.len(), [0u8; size_of::<Hash>()]);
        hash_parents_slice(&pairs, &mut next_hashes);
        std::mem::swap(&mut cur_pos, &mut next_pos);
        std::mem::swap(&mut cur_hashes, &mut next_hashes);
    }
    sib_idx == siblings.len() && cur_hashes.first() == Some(&root)
}

pub(super) fn verify(
    root: Hash,
    leaves: usize,
    positions: &[usize],
    hashes: &[Hash],
    siblings: &[Hash],
) -> bool {
    if positions.is_empty()
        || positions.len() != hashes.len()
        || !leaves.is_power_of_two()
        || positions.last().is_some_and(|&pos| pos >= leaves)
        || !positions.windows(2).all(|w| w[0] < w[1])
    {
        return false;
    }
    if crate::hash_opt::enabled() {
        return verify_batched(root, leaves, positions, hashes, siblings);
    }
    if siblings.len() != sibling_count(positions, leaves) {
        return false;
    }
    let mut input: std::collections::VecDeque<_> = hashes.iter().copied().collect();
    let mut siblings = siblings.iter();
    walk(positions, leaves.ilog2() as usize, |_, position, paired| {
        let hash = input.pop_front().unwrap();
        let sibling = if paired {
            input.pop_front().unwrap()
        } else {
            *siblings.next().unwrap()
        };
        let parent = if position & 1 == 0 {
            hash_node(&hash, &sibling)
        } else {
            hash_node(&sibling, &hash)
        };
        input.push_back(parent);
    });
    input.front() == Some(&root)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary_field::dot;

    #[test]
    fn merkle_inputs_match_blake2s_256_vectors() {
        // hashlib.blake2s(bytes(range(64)), person=tag) for HinokiN1 and HinokiA1.
        let left: Hash = std::array::from_fn(|i| i as u8);
        let right: Hash = std::array::from_fn(|i| (left.len() + i) as u8);
        let expected = [
            85, 121, 215, 88, 248, 205, 31, 29, 248, 45, 239, 177, 237, 27, 108, 220, 208, 40, 241,
            34, 150, 58, 95, 245, 69, 115, 162, 1, 179, 254, 77, 136,
        ];
        assert_eq!(hash_node(&left, &right), expected);
        assert_ne!(hash_node(&right, &left), expected);
        let mut changed = right;
        *changed.last_mut().unwrap() ^= 1;
        assert_ne!(hash_node(&left, &changed), expected);
        let salt: Seed = std::array::from_fn(|i| i as u8);
        let row: [F; 2] = std::array::from_fn(|i| {
            F::from_bytes(std::array::from_fn(|j| {
                (salt.len() + i * size_of::<F>() + j) as u8
            }))
        });
        assert_eq!(
            hash_salted_leaf(&row, &salt),
            [
                231, 206, 191, 156, 40, 68, 126, 228, 152, 96, 44, 117, 80, 105, 234, 164, 159, 73,
                112, 149, 244, 49, 108, 187, 37, 56, 11, 69, 169, 223, 88, 81
            ]
        );
    }

    #[test]
    fn sibling_bounds_match_all_small_multiproofs() {
        for leaves in [2, 4, 8] {
            let mut bounds = vec![(usize::MAX, 0); leaves + 1];
            for mask in 1..(1usize << leaves) {
                let positions: Vec<_> = (0..leaves).filter(|i| mask >> i & 1 == 1).collect();
                let count = sibling_count(&positions, leaves);
                let (min, max) = &mut bounds[positions.len()];
                *min = (*min).min(count);
                *max = (*max).max(count);
            }
            for (queries, observed) in bounds.into_iter().enumerate().skip(1) {
                assert_eq!(sibling_bounds(queries, leaves), observed);
            }
        }
    }

    #[test]
    fn encoding_and_multiproofs() {
        let code = Code {
            message_log: 6,
            lanes_log: 2,
            log_inv_rate: 2,
        };
        let message: Vec<_> = (0..64).map(|i| F::from_bits(i * 193 + 71)).collect();
        let oracle = code.commit(&message);
        let all_positions: Vec<_> = (0..code.positions()).collect();
        let codeword = oracle.rows(&all_positions);
        let basis = NovelBasis::new(4);
        for position in 0..code.positions() {
            let weights = basis.at(4, F::from_bits(position as u128));
            for lane in 0..code.lanes() {
                let coefficients: Vec<_> = message
                    .iter()
                    .skip(lane)
                    .step_by(code.lanes())
                    .copied()
                    .collect();
                assert_eq!(
                    codeword[position * code.lanes() + lane],
                    dot(&coefficients, &weights)
                );
            }
        }
        let positions = [0, 1, 3, 5, 17, 18, 19, 63];
        let opened: Vec<_> = positions
            .iter()
            .map(|&pos| hash_leaf(&codeword[pos * 4..][..4]))
            .collect();
        let mut proof = oracle.open(&positions);
        assert!(verify(
            oracle.root(),
            code.positions(),
            &positions,
            &opened,
            &proof
        ));
        proof[0][0] ^= 1;
        assert!(!verify(
            oracle.root(),
            code.positions(),
            &positions,
            &opened,
            &proof
        ));
    }

    #[test]
    fn salted_streaming_matches_materialized_rows_and_leaves() {
        for lanes_log in 0..=4 {
            for rows_log in [0, 3] {
                let code = Code {
                    message_log: rows_log + lanes_log,
                    lanes_log,
                    log_inv_rate: 2,
                };
                let positions: Vec<_> = (0..code.positions()).collect();
                let message: Vec<_> = (0..1 << code.message_log)
                    .map(|i: u128| F::from_bits((i + 1) * 0x9912_ab43_dc67_8fc2_aa52_1829))
                    .collect();
                let encoded = code.commit(&message).rows(&positions);
                let seed = [0x49; 32];
                let mut stream = crate::suite::salts(&seed);
                let salts: Vec<_> = positions
                    .iter()
                    .map(|_| {
                        let mut salt = [0; size_of::<Seed>()];
                        stream.fill(&mut salt);
                        salt
                    })
                    .collect();
                let expected_leaves: Vec<_> = encoded
                    .chunks_exact(code.lanes())
                    .zip(&salts)
                    .map(|(row, salt)| hash_salted_leaf(row, salt))
                    .collect();

                let streamed = code.commit_salted(&message, seed);
                assert_eq!(streamed.levels[0], expected_leaves);
                assert_eq!(streamed.rows(&positions), encoded);
                let scattered = [1, 0, code.positions() - 1, 1, code.positions() / 2];
                let expected: Vec<_> = scattered
                    .iter()
                    .flat_map(|&position| &encoded[position * code.lanes()..][..code.lanes()])
                    .copied()
                    .collect();
                assert_eq!(streamed.rows(&scattered), expected);
                assert_eq!(streamed.salts(&positions), salts);

                let queried = [0, code.positions() / 2, code.positions() - 1];
                let leaves: Vec<_> = queried.iter().map(|&i| expected_leaves[i]).collect();
                assert!(verify(
                    streamed.root(),
                    code.positions(),
                    &queried,
                    &leaves,
                    &streamed.open(&queried),
                ));
            }
        }
    }

    #[test]
    fn batched_salted_leaves_and_parents_match_scalar_across_boundaries() {
        let boundaries = [1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 28, 31, 32, 33, 38, 65];
        let max_n = *boundaries.last().unwrap();
        let salts: Vec<Seed> = (0..max_n)
            .map(|i| std::array::from_fn(|j| (i * 17 + j * 13 + 5) as u8))
            .collect();
        for lanes in [1, 2, 4, 8, 16] {
            let codeword: Vec<F> = (0..max_n * lanes)
                .map(|i| F::from_bits(((i as u128) + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)))
                .collect();
            let expected: Vec<Hash> = codeword
                .chunks_exact(lanes)
                .zip(&salts)
                .map(|(row, salt)| hash_salted_leaf(row, salt))
                .collect();
            for &n in &boundaries {
                let mut out = vec![[0u8; 32]; n];
                hash_salted_leaves_serial(&codeword[..n * lanes], &salts[..n], lanes, &mut out);
                assert_eq!(out, expected[..n], "leaf mismatch lanes={lanes} n={n}");
                assert_eq!(
                    hash_salted_leaves_batch(&codeword[..n * lanes], &salts[..n], lanes),
                    expected[..n],
                    "opened leaf batch mismatch lanes={lanes} n={n}"
                );
            }
        }

        let children: Vec<Hash> = (0..2 * max_n)
            .map(|i| std::array::from_fn(|j| (i * 29 + j * 7 + 1) as u8))
            .collect();
        let expected_parents: Vec<Hash> = children
            .as_chunks::<2>()
            .0
            .iter()
            .map(|p| hash_node(&p[0], &p[1]))
            .collect();
        for &n in &boundaries {
            let mut out = vec![[0u8; 32]; n];
            hash_parents_slice(&children[..2 * n], &mut out);
            assert_eq!(out, expected_parents[..n], "parent mismatch n={n}");
        }
    }

    #[test]
    fn fold_and_expand_and_split_factors_match_dense_basis() {
        use crate::binary_field::interpolate;

        let basis = NovelBasis::new(10);
        let points = [
            F::ZERO,
            F::ONE,
            F::from_bits(0x1234_5678_9abc_def0),
            F::from_bits(u128::MAX),
        ];
        let scales = [F::ZERO, F::ONE, F::from_bits(0xdead_beef_cafe)];
        let folds = [
            F::ZERO,
            F::ONE,
            F::from_bits(0x7777_3333_1111),
            F::from_bits(0xfeed_face_babe),
            F::from_bits(0x5555_aaaa_9999),
        ];
        for &z in &points {
            for &scale in &scales {
                for fold_count in 0..=folds.len() {
                    let final_log = 10 - fold_count;
                    let mut expected = basis.scaled_at(10, z, scale);
                    for &r in &folds[..fold_count] {
                        for i in 0..expected.len() / 2 {
                            expected[i] = interpolate(expected[2 * i], expected[2 * i + 1], r);
                        }
                        expected.truncate(expected.len() / 2);
                    }
                    let mut actual = vec![F::ZERO; 1 << final_log];
                    basis.fold_and_expand_into(
                        z,
                        scale,
                        &folds[..fold_count],
                        final_log,
                        &mut actual,
                    );
                    assert_eq!(actual, expected);
                }
                for lanes_log in [1, 2, 3, 4] {
                    let expected = basis.scaled_at(10, z, scale);
                    let (outer, inner) = basis.split_factors(10, lanes_log, z, scale);
                    let actual: Vec<F> = outer
                        .iter()
                        .flat_map(|&o| inner.iter().map(move |&i| o * i))
                        .collect();
                    assert_eq!(actual, expected);
                }
            }
        }
    }

    #[test]
    fn batched_merkle_verify_matches_scalar_and_rejects_malformed() {
        let code = Code {
            message_log: 9,
            lanes_log: 2,
            log_inv_rate: 3,
        };
        let message: Vec<_> = (0..1 << code.message_log)
            .map(|i| F::from_bits((i as u128 + 3) * 0x1337_beef))
            .collect();
        let oracle = code.commit(&message);
        let leaves = code.positions();
        let query_sets: &[&[usize]] = &[
            &[0],
            &[leaves - 1],
            &[0, 1],
            &[0, 1, 2, 3, 7, 8, 19, 31, 64, 65, 127, 255, 511, leaves - 1],
        ];
        for &positions in query_sets {
            let hashes: Vec<_> = positions.iter().map(|&p| oracle.levels[0][p]).collect();
            let siblings = oracle.open(positions);
            assert!(verify_batched(
                oracle.root(),
                leaves,
                positions,
                &hashes,
                &siblings
            ));
            assert!(verify(oracle.root(), leaves, positions, &hashes, &siblings));
            // Truncated and oversized sibling lists must fail.
            if !siblings.is_empty() {
                assert!(!verify_batched(
                    oracle.root(),
                    leaves,
                    positions,
                    &hashes,
                    &siblings[..siblings.len() - 1],
                ));
                let mut bad = siblings.clone();
                bad[0][0] ^= 1;
                assert!(!verify_batched(
                    oracle.root(),
                    leaves,
                    positions,
                    &hashes,
                    &bad
                ));
            }
            let mut extra = siblings.clone();
            extra.push([0u8; 32]);
            assert!(!verify_batched(
                oracle.root(),
                leaves,
                positions,
                &hashes,
                &extra
            ));
            let mut bad_root = oracle.root();
            bad_root[0] ^= 1;
            assert!(!verify_batched(
                bad_root, leaves, positions, &hashes, &siblings
            ));
        }
        // Single-leaf degenerate tree (height == 0).
        let single_root = [0x42u8; 32];
        assert!(verify_batched(single_root, 1, &[0], &[single_root], &[]));
        assert!(!verify_batched(
            single_root,
            1,
            &[0],
            &[single_root],
            &[[0u8; 32]]
        ));
    }
}
