//! Interleaved Reed–Solomon encoding on binary subspaces and BLAKE2s-256
//! multiproofs. A Merkle leaf contains all lanes at a single evaluation point.
//!
//! BEEP can batch the hashes of opened rows before verification. On
//! little-endian AArch64, BLAKE2s batching requires the `neon` target feature,
//! and the fused coset FFT and tiled row evaluation require `aes` for PMULL.

use alloc::{vec, vec::Vec};
#[cfg(feature = "std")]
use std::sync::Mutex;

#[cfg(not(feature = "std"))]
use spin::Mutex;

use crate::{
    LazyLock,
    binary_field::{self, F128 as F, ProductSum, independent_products, low_limb_products},
    multicore::prelude::*,
};

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
mod neon_batch {
    pub(super) use crate::transcript::blake2s_neon::{
        BATCH_SIZE_8 as BATCH_SIZE, hash_blocks_8 as hash_whole_blocks,
        hash_one_block_8 as hash_one_block, hash_salted_blocks_8 as hash_salted_blocks,
    };
}

pub(crate) type Hash = [u8; blake2s_simd::OUTBYTES];
/// Salts and secret seeds retain their original width.
pub(super) type Seed = [u8; blake2s_simd::OUTBYTES];

/// Locks `mutex`, which no holder panics while holding.
#[cfg(feature = "std")]
fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex.lock().unwrap()
}

/// Locks `mutex`.
#[cfg(not(feature = "std"))]
fn lock<T>(mutex: &Mutex<T>) -> spin::MutexGuard<'_, T> {
    mutex.lock()
}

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
    fn commit_encoded(self, message: &[F]) -> Oracle {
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

        let mut leaves = vec![[0; size_of::<Hash>()]; self.positions()];
        hash_leaves(&codeword, None, self.lanes(), &mut leaves);
        Oracle::new(self, RowSource::Encoded(codeword), leaves)
    }

    /// Hash each coset as it is encoded. Keep the message and salt seed so
    /// sampled rows can be regenerated after the root is bound.
    ///
    /// Without a `salt_seed` the leaves carry no salt, so hiding the rows
    /// behind the published siblings is left to the random pads that the
    /// caller mixed into `message`.
    pub(super) fn commit(self, message: &[F], salt_seed: Option<Seed>) -> Oracle {
        assert_eq!(message.len(), 1 << self.message_log);
        let log = self.message_log - self.lanes_log;
        let active_len = active_prefix_len(message);
        if crate::lowmem::active() && log > 0 {
            return self.commit_roots(message, active_len, salt_seed);
        }
        let rows_per_coset = 1 << log;
        let cosets = self.positions() >> log;
        let basis = NovelBasis::new(log);
        let twiddles = basis.twiddles(log);
        // On AArch64 with PMULL, fusing the initial copy directly into the top
        // butterfly stage(s) avoids precomputing and streaming multi-MiB
        // TopStage product tables through L2/L1.
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "aes",
            target_endian = "little"
        ))]
        let top: Option<TopStage> = None;
        #[cfg(not(all(
            target_arch = "aarch64",
            target_feature = "aes",
            target_endian = "little"
        )))]
        let top = TopStage::new(&basis, message, log, self.log_inv_rate);
        // Pre-allocate the coset subtree levels so each coset encodes, hashes
        // its leaves, and builds its subtree while those hashes stay hot in cache.
        let mut levels: Vec<Vec<Hash>> = (0..=log)
            .map(|level| vec![[0; size_of::<Hash>()]; self.positions() >> level])
            .collect();
        let mut remaining: Vec<&mut [Hash]> = levels.iter_mut().map(Vec::as_mut_slice).collect();
        let jobs: Vec<(usize, Vec<&mut [Hash]>)> = (0..cosets)
            .map(|coset| {
                let slices = remaining
                    .iter_mut()
                    .enumerate()
                    .map(|(level, slice)| {
                        let len = rows_per_coset >> level;
                        let (head, tail) = core::mem::take(slice).split_at_mut(len);
                        *slice = tail;
                        head
                    })
                    .collect();
                (coset, slices)
            })
            .collect();
        drop(remaining);
        let inner_par = cosets == 1;
        let hash_coset =
            |block: &mut Vec<F>, (coset, mut coset_levels): (usize, Vec<&mut [Hash]>)| {
                let first_row = coset * rows_per_coset;
                let offset = F::from_bits(first_row as u128);
                if let Some(top) = &top {
                    top.evaluate_coset(&basis, message, coset, block, self.lanes(), &twiddles);
                } else {
                    basis.evaluate_coset_sparse(
                        message,
                        active_len,
                        block,
                        self.lanes(),
                        offset,
                        &twiddles,
                    );
                }
                let salts = salt_seed.map(|seed| row_salts(&seed, first_row, rows_per_coset));
                hash_leaves_with_mode(
                    block,
                    salts.as_deref(),
                    self.lanes(),
                    coset_levels[0],
                    inner_par,
                );
                for level in 0..log {
                    let (parents_slice, children_slice) = {
                        let (lo, hi) = coset_levels.split_at_mut(level + 1);
                        (&mut hi[0], &*lo[level])
                    };
                    hash_parents_into(children_slice, parents_slice, inner_par);
                }
            };
        #[cfg(feature = "multicore")]
        jobs.into_par_iter()
            .for_each_init(|| vec![F::ZERO; message.len()], hash_coset);
        #[cfg(not(feature = "multicore"))]
        {
            let mut block = vec![F::ZERO; message.len()];
            for job in jobs {
                hash_coset(&mut block, job);
            }
        }
        while levels.last().unwrap().len() > 1 {
            levels.push(hash_parents(levels.last().unwrap()));
        }

        Oracle {
            code: self,
            source: RowSource::Message {
                message: message.to_vec(),
                active_len,
                salt_seed,
                top,
            },
            levels,
            lower: 0,
            opened: Mutex::new(None),
        }
    }

    /// [`Self::commit`] keeping only the tree above the coset roots.
    /// Queried cosets are encoded and hashed again when opened.
    fn commit_roots(self, message: &[F], active_len: usize, salt_seed: Option<Seed>) -> Oracle {
        let log = self.message_log - self.lanes_log;
        let cosets = self.positions() >> log;
        let source = RowSource::Message {
            message: message.to_vec(),
            active_len,
            salt_seed,
            top: None,
        };
        let mut roots = Vec::with_capacity(cosets);
        for coset in 0..cosets {
            let (_, levels) = coset_subtree(self, &source, coset);
            roots.push(levels.last().unwrap()[0]);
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
            opened: Mutex::new(None),
        }
    }

    fn evaluate_rows(
        self,
        message: &[F],
        active_len: usize,
        positions: &[usize],
        top: Option<&TopStage>,
    ) -> Vec<F> {
        let lanes = self.lanes();
        if active_len == 0 || positions.is_empty() {
            return vec![F::ZERO; positions.len() * lanes];
        }
        let active_rows = active_len.div_ceil(lanes);
        let log = self.message_log - self.lanes_log;
        let basis = NovelBasis::new(log);
        // On AArch64 + PMULL without TopStage, evaluate all queried rows by
        // splitting `message` into `(lo, hi)` and tiling in 256-row strips:
        // - Computes half as many basis weights (`log - 1` instead of `log`).
        // - Streams `message` from L2 once per worker instead of once per query.
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "aes",
            target_endian = "little"
        ))]
        if top.is_none() && log > 0 {
            const STRIP_ROWS: usize = 256;
            let (lo, hi) = message.split_at(message.len() / 2);
            let rows_half = 1 << (log - 1);
            let lo_rows = active_rows.min(rows_half);
            let hi_rows = active_rows.saturating_sub(rows_half);
            // The first 2^k weights only use the lowest k basis coordinates.
            let weight_rows = lo_rows.next_power_of_two();
            let weight_log = weight_rows.ilog2() as usize;
            let eval_batch = |batch_pos: &[usize], batch_out: &mut [F]| {
                let q = batch_pos.len();
                let mut weights = vec![F::ZERO; q * weight_rows];
                for (qi, &pos) in batch_pos.iter().enumerate() {
                    let pt = F::from_bits(pos as u128);
                    basis.scaled_at_into(
                        weight_log,
                        pt,
                        F::ONE,
                        &mut weights[qi * weight_rows..(qi + 1) * weight_rows],
                    );
                }
                batch_out.fill(F::ZERO);
                let mut hi_out = vec![F::ZERO; if hi_rows == 0 { 0 } else { q * lanes }];
                for r_start in (0..lo_rows).step_by(STRIP_ROWS) {
                    let r_len = STRIP_ROWS.min(lo_rows - r_start);
                    let lo_strip = &lo[r_start * lanes..(r_start + r_len) * lanes];
                    for qi in 0..q {
                        let start = qi * weight_rows + r_start;
                        let w = &weights[start..start + r_len];
                        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
                        #[allow(unsafe_code)]
                        unsafe {
                            crate::binary_field_aarch64::evaluate_rows_xor(
                                lo_strip,
                                w,
                                lanes,
                                &mut batch_out[qi * lanes..(qi + 1) * lanes],
                            );
                        }
                    }
                    if r_start < hi_rows {
                        let hi_len = r_len.min(hi_rows - r_start);
                        let hi_strip = &hi[r_start * lanes..(r_start + hi_len) * lanes];
                        for qi in 0..q {
                            let start = qi * weight_rows + r_start;
                            let w = &weights[start..start + hi_len];
                            // SAFETY: this target guarantees NEON and PMULL.
                            #[allow(unsafe_code)]
                            unsafe {
                                crate::binary_field_aarch64::evaluate_rows_xor(
                                    hi_strip,
                                    w,
                                    lanes,
                                    &mut hi_out[qi * lanes..(qi + 1) * lanes],
                                );
                            }
                        }
                    }
                }
                let mut scaled = vec![F::ZERO; lanes];
                let rows = batch_out
                    .chunks_exact_mut(lanes)
                    .zip(hi_out.chunks_exact(lanes));
                for ((lo_row, hi_row), &pos) in rows.zip(batch_pos) {
                    let twiddle = basis.subspace(log - 1, F::from_bits(pos as u128));
                    binary_field::mul_scalar_into(hi_row, &mut scaled, twiddle);
                    for (dst, &s) in lo_row.iter_mut().zip(&scaled) {
                        *dst += s;
                    }
                }
            };
            let mut values = vec![F::ZERO; positions.len() * lanes];
            let workers = crate::multicore::current_num_threads();
            let parallel = cfg!(feature = "multicore")
                && workers > 1
                && positions.len() >= 4
                && positions.len().saturating_mul(message.len()) >= (1 << 18);
            if parallel {
                #[cfg(feature = "multicore")]
                {
                    let chunk_q = positions.len().div_ceil(workers).max(1);
                    positions
                        .par_chunks(chunk_q)
                        .zip(values.par_chunks_mut(chunk_q * lanes))
                        .for_each(|(p, o)| eval_batch(p, o));
                }
            } else {
                eval_batch(positions, &mut values);
            }
            return values;
        }
        let scratch = || {
            let weights = if crate::binary_field::opt_f_enabled() {
                vec![F::ZERO; 1 << log]
            } else {
                Vec::new()
            };
            (weights, Vec::new())
        };
        let evaluate = |position: usize,
                        log: usize,
                        coefficients: &[F],
                        active_rows: usize,
                        output: &mut [F],
                        scratch: &mut [F]| {
            if active_rows == 0 {
                output.fill(F::ZERO);
                return;
            }
            let active_coeffs = &coefficients[..active_rows * lanes];
            if crate::binary_field::opt_f_enabled() {
                let weights = &mut scratch[..1 << log];
                basis.scaled_at_into(log, F::from_bits(position as u128), F::ONE, weights);
                binary_field::evaluate_rows_kernel(
                    active_coeffs,
                    &weights[..active_rows],
                    lanes,
                    output,
                );
                return;
            }
            let weights = basis.at(log, F::from_bits(position as u128));
            let mut sums: Vec<_> = (0..lanes).map(|_| ProductSum::default()).collect();
            for (words, weight) in active_coeffs.chunks_exact(lanes).zip(weights) {
                for (sum, &word) in sums.iter_mut().zip(words) {
                    sum.add(word, weight);
                }
            }
            for (value, sum) in output.iter_mut().zip(sums) {
                *value = sum.sum();
            }
        };
        let evaluate_coset =
            |(weights, folded): &mut (Vec<F>, Vec<F>),
             (queries, output): (&[(usize, usize)], &mut [F])| {
                let rows = queries.iter().zip(output.chunks_exact_mut(lanes));
                if log == 0 || (queries.len() == 1 && top.is_none()) {
                    for (&(position, _), output) in rows {
                        evaluate(position, log, message, active_rows, output, weights);
                    }
                    return;
                }
                // The highest basis coordinate is constant on each half of
                // this coset. Share its contraction across the queried rows.
                let half = 1 << (log - 1);
                let (lo, hi) = message.split_at(message.len() / 2);
                let upper_active = active_len.saturating_sub(lo.len());
                let mut upper_half = false;
                if let Some(top) = top {
                    folded.resize(lo.len(), F::ZERO);
                    top.lower(lo, queries[0].0 >> log, folded);
                } else if upper_active == 0 {
                    folded.resize(lo.len(), F::ZERO);
                    folded.copy_from_slice(lo);
                } else {
                    upper_half = queries[0].0 & half != 0;
                    let at = basis.subspace(log - 1, F::from_bits(queries[0].0 as u128));
                    if binary_field::opt_f_enabled() {
                        folded.resize(lo.len(), F::ZERO);
                        binary_field::mul_add_scalar_into(
                            &lo[..upper_active],
                            &hi[..upper_active],
                            &mut folded[..upper_active],
                            at,
                        );
                        folded[upper_active..].copy_from_slice(&lo[upper_active..]);
                    } else {
                        folded.clear();
                        folded.extend(
                            lo[..upper_active]
                                .iter()
                                .zip(&hi[..upper_active])
                                .map(|(&a, &b)| a + b * at),
                        );
                        folded.extend_from_slice(&lo[upper_active..]);
                    }
                }
                for (&(position, _), output) in rows {
                    if (position & half != 0) != upper_half {
                        for (value, &coefficient) in
                            folded[..upper_active].iter_mut().zip(&hi[..upper_active])
                        {
                            *value += coefficient;
                        }
                        upper_half = !upper_half;
                    }
                    let folded_rows = active_prefix_len(folded).div_ceil(lanes);
                    evaluate(position, log - 1, folded, folded_rows, output, weights);
                }
            };

        // A coset owns its contraction and a disjoint range of output rows.
        let mut ordered: Vec<_> = positions.iter().copied().zip(0..positions.len()).collect();
        ordered.sort_unstable();
        let mut values = vec![F::ZERO; positions.len() * lanes];
        let mut remaining = values.as_mut_slice();
        let jobs: Vec<_> = ordered
            .chunk_by(|a, b| a.0 >> log == b.0 >> log)
            .map(|queries| {
                let (output, rest) =
                    core::mem::take(&mut remaining).split_at_mut(queries.len() * lanes);
                remaining = rest;
                (queries, output)
            })
            .collect();
        let parallel = cfg!(feature = "multicore")
            && crate::multicore::current_num_threads() > 1
            && jobs.len() > 1
            && positions.len().saturating_mul(message.len()) >= (1 << 16);
        if parallel {
            #[cfg(feature = "multicore")]
            jobs.into_par_iter().for_each_init(scratch, evaluate_coset);
        } else {
            let mut scratch = scratch();
            for job in jobs {
                evaluate_coset(&mut scratch, job);
            }
        }
        if positions.is_sorted() {
            return values;
        }
        let mut restored = vec![F::ZERO; values.len()];
        for (&(_, index), row) in ordered.iter().zip(values.chunks_exact(lanes)) {
            restored[index * lanes..][..lanes].copy_from_slice(row);
        }
        restored
    }
}

const MAX_CACHED_NOVEL_BASIS_LOG: usize = 32;

static CACHED_NOVEL_BASIS: LazyLock<(
    [F; MAX_CACHED_NOVEL_BASIS_LOG],
    [F; MAX_CACHED_NOVEL_BASIS_LOG],
)> = LazyLock::new(|| {
    let mut normalizers = [F::ZERO; MAX_CACHED_NOVEL_BASIS_LOG];
    let mut inverses = [F::ZERO; MAX_CACHED_NOVEL_BASIS_LOG];
    for i in 0..MAX_CACHED_NOVEL_BASIS_LOG {
        let mut value = F::from_bits(1 << i);
        for &norm in &normalizers[..i] {
            value *= value + norm;
        }
        normalizers[i] = value;
        inverses[i] = value.inverse();
    }
    (normalizers, inverses)
});

/// The normalized subspace polynomial S_i is zero on the span of
/// 1, X, ..., X^(i-1), and S_i(X^i) is one. The basis polynomial with index j
/// is the product of S_i over the set bits i of j.
pub(super) struct NovelBasis {
    normalizers: &'static [F],
    inverses: &'static [F],
}

impl NovelBasis {
    pub(super) fn new(log: usize) -> Self {
        assert!(log <= MAX_CACHED_NOVEL_BASIS_LOG);
        let (normalizers, inverses) = &*CACHED_NOVEL_BASIS;
        Self {
            normalizers: &normalizers[..log],
            inverses: &inverses[..log],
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

    /// The tensor factors of `at(log, point)`: S_0(point), ...,
    /// S_(log-1)(point). Entry j of that vector is the product of the
    /// factors at the set bits of j.
    pub(super) fn factors(&self, log: usize, point: F) -> impl Iterator<Item = F> + '_ {
        let mut value = point;
        self.inverses[..log]
            .iter()
            .zip(self.normalizers)
            .map(move |(&inverse, &norm)| {
                let factor = value * inverse;
                value *= value + norm;
                factor
            })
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

    /// Evaluate a message whose tail past `active_len` is identically zero.
    ///
    /// When `active_len <= lanes << k` for some `k < twiddles.len()`, every
    /// butterfly stage in `k..twiddles.len()` has a zero upper half, so its
    /// effect is simply replicating the `lanes << k` prefix across all
    /// `2^(twiddles.len() - k)` subblocks before running the lowest `k` stages
    /// (answering the open question on zero-padded upper halves in Diamond,
    /// ePrint 2025/1015, Sec. 4.2, for the LCH basis of Lin-Chung-Han, FOCS 2014).
    fn evaluate_coset_sparse(
        &self,
        message: &[F],
        active_len: usize,
        values: &mut [F],
        lanes: usize,
        offset: F,
        twiddles: &[Vec<F>],
    ) {
        if active_len == 0 {
            values.fill(F::ZERO);
            return;
        }
        let log = twiddles.len();
        let active_rows = active_len.div_ceil(lanes);
        let active_stages = active_rows.next_power_of_two().ilog2() as usize;
        if active_stages < log {
            let chunk_len = lanes << active_stages;
            let src = &message[..chunk_len];
            for chunk in values.chunks_exact_mut(chunk_len) {
                chunk.copy_from_slice(src);
            }
            self.evaluate_stages(values, lanes, offset, twiddles, active_stages);
        } else {
            self.evaluate_coset_from(message, values, lanes, offset, twiddles);
        }
    }

    fn evaluate_coset(&self, values: &mut [F], lanes: usize, offset: F, twiddles: &[Vec<F>]) {
        self.evaluate_stages(values, lanes, offset, twiddles, twiddles.len());
    }

    fn evaluate_coset_from(
        &self,
        src: &[F],
        dst: &mut [F],
        lanes: usize,
        offset: F,
        twiddles: &[Vec<F>],
    ) {
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "aes",
            target_endian = "little"
        ))]
        if self.normalizers.len() <= 32 {
            let mut offset = offset;
            let mut shifts = [F::ZERO; 32];
            let n = self.normalizers.len();
            for ((slot, &norm), &inv) in shifts
                .iter_mut()
                .zip(self.normalizers.iter())
                .zip(self.inverses)
            {
                *slot = offset * inv;
                offset *= offset + norm;
            }
            // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
            #[allow(unsafe_code)]
            unsafe {
                crate::binary_field_aarch64::evaluate_coset_from(
                    src,
                    dst,
                    lanes,
                    &shifts[..n],
                    twiddles,
                );
            }
            return;
        }
        dst.copy_from_slice(src);
        self.evaluate_coset(dst, lanes, offset, twiddles);
    }

    /// The butterflies of the lowest `stages` stages, after those above them.
    fn evaluate_stages(
        &self,
        values: &mut [F],
        lanes: usize,
        mut offset: F,
        twiddles: &[Vec<F>],
        stages: usize,
    ) {
        if crate::binary_field::opt_f_enabled() && self.normalizers.len() <= 32 {
            let mut shifts = [F::ZERO; 32];
            let n = self.normalizers.len();
            for ((slot, &norm), &inv) in shifts
                .iter_mut()
                .zip(self.normalizers.iter())
                .zip(self.inverses)
            {
                *slot = offset * inv;
                offset *= offset + norm;
            }
            binary_field::evaluate_coset_kernel(values, lanes, &shifts[..n], &twiddles[..stages]);
            return;
        }
        let shifts: Vec<_> = self
            .normalizers
            .iter()
            .zip(self.inverses)
            .map(|(&norm, &inverse)| {
                let shift = offset * inverse;
                offset *= offset + norm;
                shift
            })
            .collect();
        if crate::binary_field::opt_f_enabled() {
            binary_field::evaluate_coset_kernel(values, lanes, &shifts, &twiddles[..stages]);
            return;
        }

        // Combine consecutive butterflies so each four-lane group is read
        // once per two stages. The cosets share the twiddles by linearity.
        let mut stages = (0..stages).rev();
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
                    // The lowest stage's twiddles are the points themselves,
                    // which are short for the domains in use.
                    match low_left.low_limb().zip(low_right.low_limb()) {
                        Some((left, right)) => {
                            fused_butterflies(a, b, c, d, high, [Short(left), Short(right)])
                        }
                        None => fused_butterflies(a, b, c, d, high, [low_left, low_right]),
                    }
                }
            } else {
                for (block, &twiddle) in values.chunks_exact_mut(block_width).zip(&twiddles[i]) {
                    let (low, high) = block.split_at_mut(block_width / 2);
                    let twiddle = twiddle + shifts[i];
                    match twiddle.low_limb() {
                        Some(short) => butterflies(low, high, Short(short)),
                        None => butterflies(low, high, twiddle),
                    }
                }
            }
        }
    }
}

/// Length of the prefix ending at the last non-zero element.
fn active_prefix_len(values: &[F]) -> usize {
    values
        .iter()
        .rposition(|&value| value != F::ZERO)
        .map_or(0, |index| index + 1)
}

/// The highest butterfly stage of every coset of one message. That stage has
/// a single twiddle, which is linear over GF(2) in the offset of the coset, so
/// its products for a coset are sums of those for the bits of the coset's
/// index.
///
/// Only the upper half's prefix through its last non-zero coefficient is
/// multiplied and XORed (cf. Diamond, ePrint 2025/1015, Sec. 4.2). When the
/// active prefix fits in the lower half, [`NovelBasis::evaluate_coset_sparse`]
/// skips the zero top stages directly.
struct TopStage {
    /// Length of the non-zero prefix of the message's upper half.
    upper_active: usize,
    /// The active prefix of the upper half times the twiddle of each index bit.
    products: Vec<Vec<F>>,
}

impl TopStage {
    /// `None` for a code with too few cosets to share the products, with
    /// a single row in each, or whose upper half is identically zero.
    #[cfg_attr(
        all(
            target_arch = "aarch64",
            target_feature = "aes",
            target_endian = "little",
            not(test)
        ),
        allow(dead_code)
    )]
    fn new(basis: &NovelBasis, message: &[F], log: usize, cosets_log: usize) -> Option<Self> {
        if log == 0 || cosets_log < 2 {
            return None;
        }
        let half = message.len() / 2;
        let upper = &message[half..];
        let upper_active = active_prefix_len(upper);
        if upper_active == 0 {
            return None;
        }
        let upper = &upper[..upper_active];
        // One index bit's products are a slice times a scalar, which the
        // field's kernels batch. The bits go to the workers one each.
        let products = (0..cosets_log)
            .into_par_iter()
            .map(|bit| {
                let twiddle = basis.subspace(log - 1, F::from_bits(1 << (log + bit)));
                let mut products = vec![F::ZERO; upper_active];
                binary_field::mul_scalar_into(upper, &mut products, twiddle);
                products
            })
            .collect();
        Some(Self {
            upper_active,
            products,
        })
    }

    /// Elements that one step of a pass reads from each of its sources, so
    /// that it stays in the first-level cache.
    const STEP: usize = 256;

    /// Write the lower half of `coset` after the highest stage to `low`,
    /// given the `lower` half of the message.
    fn lower(&self, lower: &[F], coset: usize, low: &mut [F]) {
        for (step, low) in low.chunks_mut(Self::STEP).enumerate() {
            let start = step * Self::STEP;
            self.lower_step(&lower[start..start + low.len()], coset, start, low);
        }
    }

    #[inline]
    fn lower_step(&self, lower: &[F], coset: usize, start: usize, low: &mut [F]) {
        low.copy_from_slice(lower);
        let active_end = (start + low.len()).min(self.upper_active);
        if start >= active_end {
            return;
        }
        let active_len = active_end - start;
        for (bit, products) in self.products.iter().enumerate() {
            if coset >> bit & 1 != 0 {
                let products = &products[start..active_end];
                for (value, &product) in low[..active_len].iter_mut().zip(products) {
                    *value += product;
                }
            }
        }
    }

    /// Write the evaluations of `message` on `coset` to `block`.
    fn evaluate_coset(
        &self,
        basis: &NovelBasis,
        message: &[F],
        coset: usize,
        block: &mut [F],
        lanes: usize,
        twiddles: &[Vec<F>],
    ) {
        let log = twiddles.len();
        let offset = F::from_bits((coset << log) as u128);
        // The lower stages run two to a pass. An odd one out joins the pass
        // of the highest stage, so that no stage has a pass to itself.
        let below = if log >= 2 && log.is_multiple_of(2) {
            let shift = basis.subspace(log - 2, offset);
            let next = [twiddles[log - 2][0] + shift, twiddles[log - 2][1] + shift];
            self.evaluate_two(message, coset, block, next);
            log - 2
        } else {
            self.evaluate(message, coset, block);
            log - 1
        };
        basis.evaluate_stages(block, lanes, offset, twiddles, below);
    }

    /// Write `message` to `block` after the two highest stages of `coset`,
    /// given the twiddles of the two blocks of the second stage.
    fn evaluate_two(&self, message: &[F], coset: usize, block: &mut [F], [left, right]: [F; 2]) {
        let quarter = message.len() / 4;
        let (lower, upper) = message.split_at(2 * quarter);
        let (low, high) = block.split_at_mut(2 * quarter);
        let (a, b) = low.split_at_mut(quarter);
        let (c, d) = high.split_at_mut(quarter);
        let (upper_c, upper_d) = upper.split_at(quarter);
        let steps = a
            .chunks_mut(Self::STEP)
            .zip(b.chunks_mut(Self::STEP))
            .zip(c.chunks_mut(Self::STEP).zip(d.chunks_mut(Self::STEP)));
        for (step, ((a, b), (c, d))) in steps.enumerate() {
            let start = step * Self::STEP;
            let end = start + a.len();
            // The highest stage, of which `c` and `d` hold the upper halves.
            self.lower_step(&lower[start..end], coset, start, a);
            self.lower_step(
                &lower[quarter + start..quarter + end],
                coset,
                quarter + start,
                b,
            );
            let active_c = self.upper_active.saturating_sub(start).min(a.len());
            for (c, (&a, &upper)) in c[..active_c]
                .iter_mut()
                .zip(a[..active_c].iter().zip(&upper_c[start..start + active_c]))
            {
                *c = a + upper;
            }
            c[active_c..].copy_from_slice(&a[active_c..]);
            let active_d = self
                .upper_active
                .saturating_sub(quarter + start)
                .min(b.len());
            for (d, (&b, &upper)) in d[..active_d]
                .iter_mut()
                .zip(b[..active_d].iter().zip(&upper_d[start..start + active_d]))
            {
                *d = b + upper;
            }
            d[active_d..].copy_from_slice(&b[active_d..]);
            // The stage below it.
            let butterflies = |low: &mut [F], high: &mut [F], twiddle: F| {
                let (low_batches, low_tail) = low.as_chunks_mut::<FFT_BATCH>();
                let (high_batches, high_tail) = high.as_chunks_mut::<FFT_BATCH>();
                for (low, high) in low_batches.iter_mut().zip(high_batches) {
                    let scaled = independent_products(*high, [twiddle; FFT_BATCH]);
                    for ((low, high), product) in low.iter_mut().zip(high).zip(scaled) {
                        *low += product;
                        *high += *low;
                    }
                }
                for (low, high) in low_tail.iter_mut().zip(high_tail) {
                    *low += *high * twiddle;
                    *high += *low;
                }
            };
            butterflies(a, b, left);
            butterflies(c, d, right);
        }
    }

    /// Write `message` to `block` after the highest stage of `coset`.
    fn evaluate(&self, message: &[F], coset: usize, block: &mut [F]) {
        let (lower, upper) = message.split_at(message.len() / 2);
        let (low, high) = block.split_at_mut(lower.len());
        let steps = low.chunks_mut(Self::STEP).zip(high.chunks_mut(Self::STEP));
        for (step, (low, high)) in steps.enumerate() {
            let start = step * Self::STEP;
            let end = start + low.len();
            self.lower_step(&lower[start..end], coset, start, low);
            let active = self.upper_active.saturating_sub(start).min(low.len());
            for ((high, &low), &upper) in high[..active]
                .iter_mut()
                .zip(&low[..active])
                .zip(&upper[start..start + active])
            {
                *high = low + upper;
            }
            high[active..].copy_from_slice(&low[active..]);
        }
    }
}

/// Enable the batched FFT when the build target guarantees PMULL and EOR3.
const AARCH64_FFT_BATCHES: bool = cfg!(all(
    target_arch = "aarch64",
    target_feature = "aes",
    target_feature = "sha3",
    target_endian = "little"
));

const FFT_BATCH: usize = 4;

/// What a butterfly multiplies by.
trait Twiddle: Copy {
    fn products<const N: usize>(self, values: [F; N]) -> [F; N];
}

impl Twiddle for F {
    #[inline(always)]
    fn products<const N: usize>(self, values: [F; N]) -> [F; N] {
        independent_products(values, [self; N])
    }
}

/// A twiddle of degree below 64, which costs three carryless products in
/// place of a full multiplication.
#[derive(Clone, Copy)]
struct Short(u64);

impl Twiddle for Short {
    #[inline(always)]
    fn products<const N: usize>(self, values: [F; N]) -> [F; N] {
        low_limb_products(values, self.0)
    }
}

#[inline(always)]
fn butterflies<T: Twiddle>(low: &mut [F], high: &mut [F], twiddle: T) {
    let processed = if AARCH64_FFT_BATCHES {
        let (low, _) = low.as_chunks_mut::<FFT_BATCH>();
        let (high, _) = high.as_chunks_mut::<FFT_BATCH>();
        for (low, high) in low.iter_mut().zip(high) {
            let scaled = twiddle.products(*high);
            for ((a, b), product) in low.iter_mut().zip(high).zip(scaled) {
                *a += product;
                *b += *a;
            }
        }
        low.len() * FFT_BATCH
    } else {
        0
    };
    for (a, b) in low[processed..].iter_mut().zip(&mut high[processed..]) {
        let [product] = twiddle.products([*b]);
        *a += product;
        *b += *a;
    }
}

// Two fused stages of one group, which shares its three twiddles. Where the
// target batches, issue the independent PMULL products for each step before
// reducing them, then store both stages together.
#[inline(always)]
fn fused_butterflies<T: Twiddle>(
    a: &mut [F],
    b: &mut [F],
    c: &mut [F],
    d: &mut [F],
    high: F,
    [low_left, low_right]: [T; 2],
) {
    let processed = if AARCH64_FFT_BATCHES {
        let (a, _) = a.as_chunks_mut::<FFT_BATCH>();
        let (b, _) = b.as_chunks_mut::<FFT_BATCH>();
        let (c, _) = c.as_chunks_mut::<FFT_BATCH>();
        let (d, _) = d.as_chunks_mut::<FFT_BATCH>();
        for (((a, b), c), d) in a.iter_mut().zip(b).zip(c).zip(d) {
            let high_c = high.products(*c);
            let high_d = high.products(*d);
            let upper_a: [F; FFT_BATCH] = core::array::from_fn(|i| a[i] + high_c[i]);
            let upper_b: [F; FFT_BATCH] = core::array::from_fn(|i| b[i] + high_d[i]);
            let upper_c: [F; FFT_BATCH] = core::array::from_fn(|i| upper_a[i] + c[i]);
            let upper_d: [F; FFT_BATCH] = core::array::from_fn(|i| upper_b[i] + d[i]);
            let left = low_left.products(upper_b);
            let right = low_right.products(upper_d);
            for i in 0..FFT_BATCH {
                a[i] = upper_a[i] + left[i];
                b[i] = a[i] + upper_b[i];
                c[i] = upper_c[i] + right[i];
                d[i] = c[i] + upper_d[i];
            }
        }
        a.len() * FFT_BATCH
    } else {
        0
    };
    for k in processed..a.len() {
        let upper_a = a[k] + c[k] * high;
        let upper_b = b[k] + d[k] * high;
        let upper_c = upper_a + c[k];
        let upper_d = upper_b + d[k];
        let [left] = low_left.products([upper_b]);
        let [right] = low_right.products([upper_d]);
        a[k] = upper_a + left;
        b[k] = a[k] + upper_b;
        c[k] = upper_c + right;
        d[k] = c[k] + upper_d;
    }
}

// Personalization occupies the parameter block, leaving exactly one block for both children.
const _: () = assert!(2 * size_of::<Hash>() == blake2s_simd::BLOCKBYTES);

fn tree_domain(personal: &[u8; blake2s_simd::PERSONALBYTES]) -> blake2s_simd::State {
    blake2s_simd::Params::new().personal(personal).to_state()
}

const NODE_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiN1";
const LEAF_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiL1";
const SALTED_LEAF_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiA1";

static NODE_HASHER: LazyLock<blake2s_simd::State> = LazyLock::new(|| tree_domain(NODE_PERSONAL));
static LEAF_HASHER: LazyLock<blake2s_simd::State> = LazyLock::new(|| tree_domain(LEAF_PERSONAL));
static SALTED_LEAF_HASHER: LazyLock<blake2s_simd::State> =
    LazyLock::new(|| tree_domain(SALTED_LEAF_PERSONAL));

#[cfg(test)]
#[test]
fn shared_top_stage_matches_each_coset_transform() {
    let mut seed = 0x6a09_e667_f3bc_c908_u128;
    let mut next = || {
        seed = seed
            .wrapping_mul(0x2545_f491_4f6c_dd1d_0000_0001)
            .wrapping_add(0x9e37_79b9_7f4a_7c15);
        F::from_bits(seed ^ (seed >> 59))
    };
    // An odd and an even number of stages, one stage alone, and halves of
    // more than one step.
    for (log, lanes_log, cosets_log) in [
        (1, 0, 2),
        (3, 1, 3),
        (4, 2, 6),
        (5, 0, 2),
        (10, 0, 2),
        (9, 2, 3),
        (2, 0, 2),
        (12, 1, 2),
    ] {
        let lanes = 1 << lanes_log;
        let message: Vec<F> = (0..lanes << log).map(|_| next()).collect();
        let basis = NovelBasis::new(log);
        let twiddles = basis.twiddles(log);
        let top = TopStage::new(&basis, &message, log, cosets_log).unwrap();
        for coset in 0..1 << cosets_log {
            let offset = F::from_bits((coset << log) as u128);
            let mut expected = message.clone();
            basis.evaluate_coset(&mut expected, lanes, offset, &twiddles);
            let mut block = vec![F::ZERO; message.len()];
            top.evaluate_coset(&basis, &message, coset, &mut block, lanes, &twiddles);
            assert_eq!(block, expected, "coset {coset} of 2^{log} rows");
        }
    }
}

#[test]
fn sparse_commitment_and_row_evaluation_match_dense() {
    let mut seed = 0x1357_9bdf_2468_ace0_u128;
    let mut next = || {
        seed = seed
            .wrapping_mul(0x2545_f491_4f6c_dd1d_0000_0001)
            .wrapping_add(0x9e37_79b9_7f4a_7c15);
        F::from_bits(seed ^ (seed >> 59))
    };
    for (log, lanes_log, cosets_log) in [
        (0usize, 2usize, 1usize),
        (1, 1, 1),
        (4, 2, 0),
        (4, 2, 3),
        (9, 1, 2),
        (10, 1, 2),
    ] {
        let lanes: usize = 1 << lanes_log;
        let total = lanes << log;
        let quarter = total / 4;
        let half = total / 2;
        let basis = NovelBasis::new(log);
        let twiddles = basis.twiddles(log);
        let code = Code {
            message_log: log + lanes_log,
            lanes_log,
            log_inv_rate: cosets_log,
        };
        for active in [
            0,
            1,
            quarter.saturating_sub(1),
            quarter,
            quarter + 1,
            half.saturating_sub(1),
            half,
            half + 1,
            half + quarter,
            (half + quarter + 7).min(total),
            total,
        ] {
            let mut message = vec![F::ZERO; total];
            for slot in &mut message[..active] {
                *slot = next();
            }
            let active_len = active_prefix_len(&message);
            assert_eq!(active_len, active);
            let top = TopStage::new(&basis, &message, log, cosets_log);
            assert_eq!(top.is_some(), log > 0 && cosets_log >= 2 && active > half);
            for coset in 0..1 << cosets_log {
                let offset = F::from_bits((coset << log) as u128);
                let mut expected = message.clone();
                basis.evaluate_coset(&mut expected, lanes, offset, &twiddles);
                let mut block = vec![F::from_bits(0xdead_beef); total];
                if let Some(top) = &top {
                    top.evaluate_coset(&basis, &message, coset, &mut block, lanes, &twiddles);
                } else {
                    basis.evaluate_coset_sparse(
                        &message, active_len, &mut block, lanes, offset, &twiddles,
                    );
                }
                assert_eq!(block, expected, "log={log} active={active} coset={coset}");
            }
            let dense = code.commit_encoded(&message);
            let oracle = code.commit(&message, None);
            assert_eq!(
                oracle.root(),
                dense.root(),
                "root log={log} active={active}"
            );
            let positions: Vec<usize> = (0..(1 << (log + cosets_log)))
                .step_by(((1 << log) / 3).max(1))
                .take(16)
                .collect();
            let rows = dense.rows(&positions);
            let siblings = dense.open(&positions);
            assert_eq!(
                oracle.rows(&positions),
                rows,
                "rows log={log} active={active}"
            );
            assert_eq!(oracle.open(&positions), siblings);
            if log > 0 {
                let lowmem = code.commit_roots(&message, active_len, None);
                assert_eq!(
                    lowmem.root(),
                    dense.root(),
                    "lowmem root log={log} active={active}"
                );
                assert_eq!(
                    lowmem.rows(&positions),
                    rows,
                    "lowmem rows log={log} active={active}"
                );
                assert_eq!(lowmem.open(&positions), siblings);
            }
        }
    }
}

/// The salts of `count` rows from `first_row` on. Row `i` always reads the
/// same bytes of the seed's stream.
fn row_salts(seed: &Seed, first_row: usize, count: usize) -> Vec<Seed> {
    let mut salts = vec![[0; size_of::<Seed>()]; count];
    let mut stream = crate::suite::salts(seed);
    stream.set_position((first_row * size_of::<Seed>()) as u64);
    stream.fill(salts.as_flattened_mut());
    salts
}

/// Hash each row of `codeword`, with its salt if the tree has them.
fn hash_leaves(codeword: &[F], salts: Option<&[Seed]>, lanes: usize, leaves: &mut [Hash]) {
    hash_leaves_with_mode(codeword, salts, lanes, leaves, true);
}

/// Hash a small batch of rows (such as queried leaves during verification)
/// sequentially using SIMD batching without spawning worker threads.
pub(super) fn hash_leaves_into(
    codeword: &[F],
    salts: Option<&[Seed]>,
    lanes: usize,
    leaves: &mut [Hash],
) {
    hash_leaves_with_mode(codeword, salts, lanes, leaves, false);
}

fn hash_leaves_with_mode(
    codeword: &[F],
    salts: Option<&[Seed]>,
    lanes: usize,
    leaves: &mut [Hash],
    parallel: bool,
) {
    // On AArch64 NEON without Armv9 SVE2 (e.g., Apple Silicon, Graviton 2/3),
    // the hand-tuned 2x4-way `blake2s_neon` kernel uses 2-op `SHL+SRI` rotates
    // and outpaces generic NEON by ~12%; on Armv9 (SVE2 `XAR`) and all other
    // `std` targets (including plain x86-64 builds with runtime AVX2 / AVX-512),
    // dispatch the portable `zakura-simd` multi-way kernel automatically.
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little"
    ))]
    {
        #[cfg(feature = "std")]
        let use_portable = zakura_simd::native::NativeArmV9::new().is_some();
        #[cfg(not(feature = "std"))]
        let use_portable = false;

        if !use_portable && leaves.len() >= neon_batch::BATCH_SIZE {
            match lanes {
                4 => return hash_leaves_neon::<4>(codeword, salts, leaves, parallel),
                8 => return hash_leaves_neon::<8>(codeword, salts, leaves, parallel),
                16 => return hash_leaves_neon::<16>(codeword, salts, leaves, parallel),
                _ => (),
            }
        }
    }
    #[cfg(feature = "std")]
    if leaves.len() >= 2 {
        match lanes {
            4 => return hash_leaves_portable::<4>(codeword, salts, leaves, parallel),
            8 => return hash_leaves_portable::<8>(codeword, salts, leaves, parallel),
            16 => return hash_leaves_portable::<16>(codeword, salts, leaves, parallel),
            _ => (),
        }
    }
    if parallel && leaves.len() >= 256 && crate::multicore::current_num_threads() > 1 {
        codeword
            .par_chunks_exact(lanes)
            .zip(leaves)
            .enumerate()
            .for_each(|(i, (row, leaf))| *leaf = hash_leaf(row, salts.map(|salts| &salts[i])));
    } else {
        codeword
            .chunks_exact(lanes)
            .zip(leaves)
            .enumerate()
            .for_each(|(i, (row, leaf))| *leaf = hash_leaf(row, salts.map(|salts| &salts[i])));
    }
}

#[cfg(feature = "std")]
fn hash_leaves_portable<const LANES: usize>(
    codeword: &[F],
    salts: Option<&[Seed]>,
    leaves: &mut [Hash],
    parallel: bool,
) {
    const { assert!((LANES * size_of::<F>()).is_multiple_of(blake2s_simd::BLOCKBYTES)) };
    assert_eq!(codeword.len(), leaves.len() * LANES);
    if let Some(salts) = salts {
        assert_eq!(salts.len(), leaves.len());
    }
    let rows = codeword.as_chunks::<LANES>().0;
    let personal = if salts.is_some() {
        SALTED_LEAF_PERSONAL
    } else {
        LEAF_PERSONAL
    };
    const PAR_ROWS: usize = 256;
    if parallel && leaves.len() >= 2 * PAR_ROWS && crate::multicore::current_num_threads() > 1 {
        #[cfg(feature = "multicore")]
        leaves
            .par_chunks_mut(PAR_ROWS)
            .zip(rows.par_chunks(PAR_ROWS))
            .enumerate()
            .for_each(|(chunk, (out_chunk, row_chunk))| {
                let start = chunk * PAR_ROWS;
                let salt_chunk = salts.map(|s| &s[start..start + out_chunk.len()]);
                crate::transcript::blake2s_simd_portable::hash_leaves_batch(
                    row_chunk, salt_chunk, personal, out_chunk,
                );
            });
        #[cfg(not(feature = "multicore"))]
        crate::transcript::blake2s_simd_portable::hash_leaves_batch(rows, salts, personal, leaves);
    } else {
        crate::transcript::blake2s_simd_portable::hash_leaves_batch(rows, salts, personal, leaves);
    }
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
/// [`hash_leaves`] for rows that fill whole blocks on AArch64 NEON.
fn hash_leaves_neon<const LANES: usize>(
    codeword: &[F],
    salts: Option<&[Seed]>,
    leaves: &mut [Hash],
    parallel: bool,
) {
    const { assert!((LANES * size_of::<F>()).is_multiple_of(blake2s_simd::BLOCKBYTES)) };
    assert_eq!(codeword.len(), leaves.len() * LANES);
    if let Some(salts) = salts {
        assert_eq!(salts.len(), leaves.len());
    }
    let (rows, row_tail) = codeword
        .as_chunks::<LANES>()
        .0
        .as_chunks::<{ neon_batch::BATCH_SIZE }>();
    let (leaves, leaf_tail) = leaves.as_chunks_mut::<{ neon_batch::BATCH_SIZE }>();
    let tail_start = rows.len() * neon_batch::BATCH_SIZE;
    let hash_group = |(group, (out, rows)): (
        usize,
        (
            &mut [Hash; neon_batch::BATCH_SIZE],
            &[[F; LANES]; neon_batch::BATCH_SIZE],
        ),
    )| {
        let input = rows.each_ref().map(|row| F::slice_bytes(row));
        let Some(salts) = salts else {
            return neon_batch::hash_whole_blocks(input, LEAF_PERSONAL, out);
        };
        let start = group * neon_batch::BATCH_SIZE;
        let group_salts = &salts[start..start + neon_batch::BATCH_SIZE];
        neon_batch::hash_salted_blocks(
            group_salts.try_into().unwrap(),
            input,
            SALTED_LEAF_PERSONAL,
            out,
        );
    };
    const PAR_GROUPS: usize = 32;
    if parallel && leaves.len() >= 2 * PAR_GROUPS && crate::multicore::current_num_threads() > 1 {
        #[cfg(feature = "multicore")]
        leaves
            .par_chunks_mut(PAR_GROUPS)
            .zip(rows.par_chunks(PAR_GROUPS))
            .enumerate()
            .for_each(|(chunk, (outs, rows))| {
                let base = chunk * PAR_GROUPS;
                for (i, item) in outs.iter_mut().zip(rows).enumerate() {
                    hash_group((base + i, item));
                }
            });
        #[cfg(not(feature = "multicore"))]
        leaves.iter_mut().zip(rows).enumerate().for_each(hash_group);
    } else {
        leaves.iter_mut().zip(rows).enumerate().for_each(hash_group);
    }
    for (i, (leaf, row)) in leaf_tail.iter_mut().zip(row_tail).enumerate() {
        *leaf = hash_leaf(row, salts.map(|salts| &salts[tail_start + i]));
    }
}

fn hash_parents(children: &[Hash]) -> Vec<Hash> {
    let mut parents = vec![[0; size_of::<Hash>()]; children.len() / 2];
    hash_parents_into(children, &mut parents, true);
    parents
}

fn hash_parents_into(children: &[Hash], parents: &mut [Hash], parallel: bool) {
    debug_assert_eq!(parents.len(), children.len() / 2);
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little"
    ))]
    {
        #[cfg(feature = "std")]
        let use_portable = zakura_simd::native::NativeArmV9::new().is_some();
        #[cfg(not(feature = "std"))]
        let use_portable = false;

        if !use_portable && children.len() >= 2 * neon_batch::BATCH_SIZE {
            use blake2s_simd::BLOCKBYTES;

            let (parents_batch, parents_tail) =
                parents.as_chunks_mut::<{ neon_batch::BATCH_SIZE }>();
            let (children_batch, children_tail) =
                children.as_chunks::<{ 2 * neon_batch::BATCH_SIZE }>();
            let hash_group = |(out, children): (
                &mut [Hash; neon_batch::BATCH_SIZE],
                &[Hash; 2 * neon_batch::BATCH_SIZE],
            )| {
                let blocks = children.as_flattened().as_chunks::<BLOCKBYTES>().0;
                let input = blocks.try_into().unwrap();
                neon_batch::hash_one_block(input, NODE_PERSONAL, out);
            };
            const PAR_GROUPS: usize = 32;
            if parallel
                && parents_batch.len() >= 2 * PAR_GROUPS
                && crate::multicore::current_num_threads() > 1
            {
                #[cfg(feature = "multicore")]
                parents_batch
                    .par_chunks_mut(PAR_GROUPS)
                    .zip(children_batch.par_chunks(PAR_GROUPS))
                    .for_each(|(outs, kids)| {
                        outs.iter_mut().zip(kids).for_each(hash_group);
                    });
                #[cfg(not(feature = "multicore"))]
                parents_batch
                    .iter_mut()
                    .zip(children_batch)
                    .for_each(hash_group);
            } else {
                parents_batch
                    .iter_mut()
                    .zip(children_batch)
                    .for_each(hash_group);
            }
            for (parent, pair) in parents_tail
                .iter_mut()
                .zip(children_tail.as_chunks::<2>().0)
            {
                *parent = hash_node(&pair[0], &pair[1]);
            }
            return;
        }
    }
    #[cfg(feature = "std")]
    if parents.len() >= 2 {
        use blake2s_simd::BLOCKBYTES;

        let blocks = children.as_flattened().as_chunks::<BLOCKBYTES>().0;
        debug_assert_eq!(blocks.len(), parents.len());
        const PAR_NODES: usize = 256;
        if parallel && parents.len() >= 2 * PAR_NODES && crate::multicore::current_num_threads() > 1
        {
            #[cfg(feature = "multicore")]
            parents
                .par_chunks_mut(PAR_NODES)
                .zip(blocks.par_chunks(PAR_NODES))
                .for_each(|(out_chunk, block_chunk)| {
                    crate::transcript::blake2s_simd_portable::hash_one_block_batch(
                        block_chunk,
                        NODE_PERSONAL,
                        out_chunk,
                    );
                });
            #[cfg(not(feature = "multicore"))]
            crate::transcript::blake2s_simd_portable::hash_one_block_batch(
                blocks,
                NODE_PERSONAL,
                parents,
            );
        } else {
            crate::transcript::blake2s_simd_portable::hash_one_block_batch(
                blocks,
                NODE_PERSONAL,
                parents,
            );
        }
        return;
    }
    if parallel && parents.len() >= 512 && crate::multicore::current_num_threads() > 1 {
        #[cfg(feature = "multicore")]
        parents
            .par_chunks_mut(256)
            .zip(children.par_chunks(512))
            .for_each(|(outs, kids)| {
                for (parent, pair) in outs.iter_mut().zip(kids.as_chunks::<2>().0) {
                    *parent = hash_node(&pair[0], &pair[1]);
                }
            });
        #[cfg(not(feature = "multicore"))]
        for (parent, pair) in parents.iter_mut().zip(children.as_chunks::<2>().0) {
            *parent = hash_node(&pair[0], &pair[1]);
        }
    } else {
        for (parent, pair) in parents.iter_mut().zip(children.as_chunks::<2>().0) {
            *parent = hash_node(&pair[0], &pair[1]);
        }
    }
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

/// Hash one row, after its salt if it has one.
pub(super) fn hash_leaf(row: &[F], salt: Option<&Seed>) -> Hash {
    let mut hash = match salt {
        Some(salt) => {
            let mut hash = SALTED_LEAF_HASHER.clone();
            hash.update(salt);
            hash
        }
        None => LEAF_HASHER.clone(),
    };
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
    Message {
        message: Vec<F>,
        /// Length of the prefix ending at the last non-zero coefficient.
        active_len: usize,
        /// The seed of the row salts, if the leaves carry them.
        salt_seed: Option<Seed>,
        /// The products of the highest stage, if the commitment shared them.
        top: Option<TopStage>,
    },
}

pub(super) struct Oracle {
    code: Code,
    source: RowSource,
    levels: Vec<Vec<Hash>>,
    // Levels below this one are not stored. Openings encode their cosets again.
    lower: usize,
    // Siblings found while regenerating rows, for the following `open`.
    opened: Mutex<Option<(Vec<usize>, Vec<Hash>)>>,
}

/// Encode one coset of a commitment again and hash its subtree, returning
/// the coset's rows and every tree level from its leaves to its root.
fn coset_subtree(code: Code, source: &RowSource, coset: usize) -> (Vec<F>, Vec<Vec<Hash>>) {
    let (message, active_len, salt_seed) = match source {
        RowSource::Message {
            message,
            active_len,
            salt_seed,
            ..
        } => (message, *active_len, salt_seed),
        #[cfg(test)]
        RowSource::Encoded(_) => unreachable!("only `commit` drops tree levels"),
    };
    let log = code.message_log - code.lanes_log;
    let rows_per_coset = 1 << log;
    let basis = NovelBasis::new(log);
    let twiddles = basis.twiddles(log);
    let first_row = coset * rows_per_coset;
    let mut block = vec![F::ZERO; message.len()];
    basis.evaluate_coset_sparse(
        message,
        active_len,
        &mut block,
        code.lanes(),
        F::from_bits(first_row as u128),
        &twiddles,
    );
    let salts = salt_seed.map(|seed| row_salts(&seed, first_row, rows_per_coset));
    let mut leaves = vec![[0; size_of::<Hash>()]; rows_per_coset];
    hash_leaves(&block, salts.as_deref(), code.lanes(), &mut leaves);
    let mut levels = vec![leaves];
    while levels.last().unwrap().len() > 1 {
        levels.push(hash_parents(levels.last().unwrap()));
    }
    (block, levels)
}

impl Oracle {
    #[cfg(test)]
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
            opened: Mutex::new(None),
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
        (rows, siblings)
    }

    pub(super) fn rows(&self, positions: &[usize]) -> Vec<F> {
        if self.lower > 0 {
            let (rows, siblings) = self.regenerate(positions);
            *lock(&self.opened) = Some((positions.to_vec(), siblings));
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
            RowSource::Message {
                message,
                active_len,
                top,
                ..
            } => self
                .code
                .evaluate_rows(message, *active_len, positions, top.as_ref()),
        }
    }

    /// The salts of the rows at `positions`. The leaves must carry salts.
    pub(super) fn salts(&self, positions: &[usize]) -> Vec<Seed> {
        let seed = match &self.source {
            RowSource::Message { salt_seed, .. } => salt_seed.as_ref().expect("salted commitment"),
            #[cfg(test)]
            RowSource::Encoded(_) => unreachable!("salted commitment"),
        };
        positions
            .iter()
            .map(|&position| row_salts(seed, position, 1)[0])
            .collect()
    }

    pub(super) fn root(&self) -> Hash {
        self.levels.last().unwrap()[0]
    }

    pub(super) fn open(&self, positions: &[usize]) -> Vec<Hash> {
        if self.lower > 0 {
            let cached = lock(&self.opened).take();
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
    for level in 0..height {
        let mut i = 0;
        let mut parents = Vec::with_capacity(active.len());
        while let Some(&position) = active.get(i) {
            let paired = position & 1 == 0 && active.get(i + 1) == Some(&(position + 1));
            visit(level, position, paired);
            parents.push(position / 2);
            i += 1 + usize::from(paired);
        }
        active = parents;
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

pub(super) fn verify(
    root: Hash,
    leaves: usize,
    positions: &[usize],
    hashes: &[Hash],
    siblings: &[Hash],
) -> bool {
    if positions.is_empty()
        || !leaves.is_power_of_two()
        || positions.len() != hashes.len()
        || positions.last().is_some_and(|&pos| pos >= leaves)
        || !positions.windows(2).all(|w| w[0] < w[1])
    {
        return false;
    }
    let height = leaves.ilog2() as usize;
    let mut active = positions.to_vec();
    let mut current = hashes.to_vec();
    let mut next_active = Vec::with_capacity(active.len());
    let mut level_children = Vec::with_capacity(2 * active.len());
    let mut next_hashes = Vec::with_capacity(active.len());
    let mut siblings = siblings.iter();
    for _ in 0..height {
        next_active.clear();
        level_children.clear();
        let mut i = 0;
        while let Some(&position) = active.get(i) {
            let hash = current[i];
            let paired = position & 1 == 0 && active.get(i + 1) == Some(&(position + 1));
            let sibling = if paired {
                current[i + 1]
            } else if let Some(&sibling) = siblings.next() {
                sibling
            } else {
                return false;
            };
            if position & 1 == 0 {
                level_children.push(hash);
                level_children.push(sibling);
            } else {
                level_children.push(sibling);
                level_children.push(hash);
            }
            next_active.push(position / 2);
            i += 1 + usize::from(paired);
        }
        next_hashes.resize(next_active.len(), [0; size_of::<Hash>()]);
        hash_parents_into(&level_children, &mut next_hashes, false);
        // Record each complete level in verification order, including batched hashes.
        #[cfg(feature = "verifier-fingerprint")]
        for ([left, right], parent) in level_children.as_chunks::<2>().0.iter().zip(&next_hashes) {
            crate::fingerprint::capture::node_hash(left, right, parent);
        }
        core::mem::swap(&mut active, &mut next_active);
        core::mem::swap(&mut current, &mut next_hashes);
    }
    current.as_slice() == [root] && siblings.next().is_none()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary_field::dot;

    #[test]
    fn merkle_inputs_match_blake2s_256_vectors() {
        // hashlib.blake2s(bytes(range(64)), person=tag) for HinokiN1, HinokiL1 and HinokiA1.
        let left: Hash = core::array::from_fn(|i| i as u8);
        let right: Hash = core::array::from_fn(|i| (left.len() + i) as u8);
        let expected = [
            85, 121, 215, 88, 248, 205, 31, 29, 248, 45, 239, 177, 237, 27, 108, 220, 208, 40, 241,
            34, 150, 58, 95, 245, 69, 115, 162, 1, 179, 254, 77, 136,
        ];
        assert_eq!(hash_node(&left, &right), expected);
        assert_ne!(hash_node(&right, &left), expected);
        let mut changed = right;
        *changed.last_mut().unwrap() ^= 1;
        assert_ne!(hash_node(&left, &changed), expected);
        let row: [F; 4] = core::array::from_fn(|i| {
            F::from_bytes(core::array::from_fn(|j| (i * size_of::<F>() + j) as u8))
        });
        assert_eq!(
            hash_leaf(&row, None),
            [
                147, 34, 145, 178, 204, 133, 83, 79, 136, 65, 104, 148, 181, 226, 6, 226, 52, 26,
                208, 129, 142, 94, 151, 67, 176, 208, 37, 10, 153, 50, 2, 156
            ]
        );
        // The salt takes the place of the first two fields.
        assert_eq!(
            hash_leaf(&row[2..], Some(&left)),
            [
                231, 206, 191, 156, 40, 68, 126, 228, 152, 96, 44, 117, 80, 105, 234, 164, 159, 73,
                112, 149, 244, 49, 108, 187, 37, 56, 11, 69, 169, 223, 88, 81
            ]
        );
    }

    #[test]
    fn parent_batches_match_individual_hashes() {
        let children: [Hash; 65] =
            core::array::from_fn(|i| core::array::from_fn(|j| (i * 37 + j * 71 + i * j) as u8));
        for n in 0..=children.len() {
            let expected: Vec<_> = children[..n]
                .as_chunks::<2>()
                .0
                .iter()
                .map(|pair| hash_node(&pair[0], &pair[1]))
                .collect();
            assert_eq!(hash_parents(&children[..n]), expected);
        }
    }

    /// [`hash_leaves`] one row at a time.
    fn individual_leaves(codeword: &[F], salts: Option<&[Seed]>, lanes: usize) -> Vec<Hash> {
        let rows = codeword.chunks_exact(lanes).enumerate();
        rows.map(|(i, row)| hash_leaf(row, salts.map(|salts| &salts[i])))
            .collect()
    }

    #[test]
    fn leaf_batches_match_individual_hashes() {
        for lanes in [8, 16] {
            for count in 0..=17 {
                let codeword: Vec<_> = (0..count * lanes)
                    .map(|i| F::from_bits((i as u128 + 71) * 193))
                    .collect();
                let salts: Vec<_> = (0..count).map(|i| [i as u8; size_of::<Seed>()]).collect();
                for salts in [None, Some(&salts[..])] {
                    let mut actual = vec![[0; size_of::<Hash>()]; count];
                    hash_leaves(&codeword, salts, lanes, &mut actual);
                    assert_eq!(actual, individual_leaves(&codeword, salts, lanes));
                }
            }
        }
    }

    proptest::proptest! {
        #[test]
        fn merkle_levels_match_individual_hashes(
            lanes in proptest::sample::select(vec![4usize, 8, 16]),
            salted in proptest::arbitrary::any::<bool>(),
            rows in proptest::collection::vec(proptest::arbitrary::any::<([u128; 16], Seed)>(), 1..=65)
        ) {
            let mut fields = Vec::new();
            let mut salts = Vec::new();
            for (row, salt) in rows {
                fields.extend(row[..lanes].iter().copied().map(F::from_bits));
                salts.push(salt);
            }
            let mut actual = vec![[0; size_of::<Hash>()]; salts.len()];
            let salts = salted.then_some(&salts[..]);
            hash_leaves(&fields, salts, lanes, &mut actual);
            let mut expected = individual_leaves(&fields, salts, lanes);
            assert_eq!(actual, expected);
            while actual.len() > 1 {
                actual = hash_parents(&actual);
                expected = expected.as_chunks::<2>().0.iter()
                    .map(|[left, right]| hash_node(left, right))
                    .collect();
                assert_eq!(actual, expected);
            }
        }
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

    // Each stage of the expansion reads what the stage before it wrote.
    #[test]
    fn basis_rows_are_products_of_the_subspace_polynomials() {
        let log = 6;
        let basis = NovelBasis::new(log);
        let points = [
            F::ZERO,
            F::ONE,
            F::from_bits(0xbeef),
            F::from_bits(u128::MAX),
        ];
        for point in points {
            for log in 0..=log {
                let row = basis.at(log, point);
                assert_eq!(row.len(), 1 << log);
                for (j, &entry) in row.iter().enumerate() {
                    let product = (0..log)
                        .filter(|bit| j >> bit & 1 == 1)
                        .fold(F::ONE, |product, bit| product * basis.subspace(bit, point));
                    assert_eq!(entry, product, "log {log} entry {j} at {point:?}");
                }
            }
        }
    }

    #[test]
    fn cosets_match_direct_evaluation_for_odd_and_even_stage_counts() {
        for log in 1..=4 {
            let basis = NovelBasis::new(log);
            let twiddles = basis.twiddles(log);
            for lanes in [1, 2, 4, 8, 16] {
                let input: Vec<_> = (0..lanes << log)
                    .map(|i| {
                        F::from_bits((i as u128 + 1).wrapping_mul(0x9912_ab43_dc67_8fc2_aa52_1829))
                    })
                    .collect();
                // Cover short twiddles near the limb boundary and the
                // full-width fallback even in the lowest stage.
                let last_short = u128::from(u64::MAX) & !((1 << log) - 1);
                let wide = (1 << 127) | (3 << log);
                for offset in [0, 3 << log, last_short, wide].map(F::from_bits) {
                    let mut actual = input.clone();
                    basis.evaluate_coset(&mut actual, lanes, offset, &twiddles);
                    for (i, row) in actual.chunks_exact(lanes).enumerate() {
                        let weights = basis.at(log, offset + F::from_bits(i as u128));
                        for (lane, &value) in row.iter().enumerate() {
                            let expected = input[lane..]
                                .iter()
                                .step_by(lanes)
                                .zip(&weights)
                                .fold(F::ZERO, |sum, (&coefficient, &weight)| {
                                    sum + coefficient * weight
                                });
                            assert_eq!(value, expected);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn evaluate_coset_from_matches_reference_fft() {
        fn reference_coset_fft(
            basis: &NovelBasis,
            src: &[F],
            lanes: usize,
            offset: F,
            twiddles: &[Vec<F>],
        ) -> Vec<F> {
            let mut out = src.to_vec();
            let mut shift = offset;
            let mut shifts = Vec::with_capacity(twiddles.len());
            for (&norm, &inv) in basis.normalizers.iter().zip(basis.inverses) {
                shifts.push(shift * inv);
                shift *= shift + norm;
            }
            for i in (0..twiddles.len()).rev() {
                let block_words = lanes << (i + 1);
                let half = block_words / 2;
                for (k, block) in out.chunks_exact_mut(block_words).enumerate() {
                    let twiddle = twiddles[i][k] + shifts[i];
                    let (lo, hi) = block.split_at_mut(half);
                    for (l, h) in lo.iter_mut().zip(hi) {
                        *l += *h * twiddle;
                        *h += *l;
                    }
                }
            }
            out
        }

        let mut rng = 0x517c_c1b7_2722_0a95_9e37_79b9_7f4a_7c15u128;
        let mut next = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng = rng.wrapping_add(0x9e37_79b9_7f4a_7c15_6a09_e667_f3bc_c908);
            F::from_bits(rng)
        };

        // Small and medium domain sizes (log = 0..=8, odd and even) across all lane widths.
        for log in [0, 1, 2, 3, 4, 5, 6, 8] {
            let basis = NovelBasis::new(log);
            let twiddles = basis.twiddles(log);
            let last_short = u128::from(u64::MAX) & !((1u128 << log) - 1);
            let wide = (1u128 << 127) | (3u128 << log);
            let offsets = [
                F::ZERO,
                F::from_bits(1u128 << log),
                F::from_bits(3u128 << log),
                F::from_bits(last_short),
                F::from_bits(wide),
                next(),
                next(),
            ];
            let lane_list: &[usize] = if log <= 5 {
                &[1, 2, 4, 8, 16]
            } else {
                &[1, 4, 16]
            };
            for &lanes in lane_list {
                let n = lanes << log;
                let random_input: Vec<_> = (0..n).map(|_| next()).collect();
                let mut inputs = vec![random_input];
                if log <= 3 {
                    inputs.push(vec![F::ZERO; n]);
                    let mut impulse = vec![F::ZERO; n];
                    impulse[0] = F::ONE;
                    inputs.push(impulse);
                    let mut last_impulse = vec![F::ZERO; n];
                    last_impulse[n - 1] = F::from_bits(u128::MAX);
                    inputs.push(last_impulse);
                }
                for (case_idx, input) in inputs.iter().enumerate() {
                    for &offset in &offsets {
                        let expected = reference_coset_fft(&basis, input, lanes, offset, &twiddles);
                        let mut via_inplace = input.clone();
                        basis.evaluate_coset(&mut via_inplace, lanes, offset, &twiddles);
                        assert_eq!(
                            via_inplace, expected,
                            "evaluate_coset mismatch log={log} lanes={lanes} case={case_idx}"
                        );
                        // Pre-fill dst with non-zero sentinel to verify full overwrite.
                        let mut dst = vec![F::from_bits(0xdead_beef_cafe_babe_0123_4567); n];
                        basis.evaluate_coset_from(input, &mut dst, lanes, offset, &twiddles);
                        assert_eq!(
                            dst, expected,
                            "evaluate_coset_from mismatch log={log} lanes={lanes} case={case_idx} offset={offset:?}"
                        );
                        if log <= 4 && case_idx == 0 {
                            for (i, row) in dst.chunks_exact(lanes).enumerate() {
                                let weights = basis.at(log, offset + F::from_bits(i as u128));
                                for (lane, &value) in row.iter().enumerate() {
                                    let direct = input[lane..]
                                        .iter()
                                        .step_by(lanes)
                                        .zip(&weights)
                                        .fold(F::ZERO, |sum, (&c, &w)| sum + c * w);
                                    assert_eq!(value, direct);
                                }
                            }
                        }
                    }
                }
            }
        }

        // Large domain (log = 12, L1-blocked stages below the fused top two stages).
        let log = 12;
        let lanes = 4;
        let basis = NovelBasis::new(log);
        let twiddles = basis.twiddles(log);
        let input: Vec<_> = (0..lanes << log).map(|_| next()).collect();
        for offset in [
            F::ZERO,
            F::from_bits(5u128 << log),
            F::from_bits((1u128 << 127) | (7u128 << log)),
            next(),
        ] {
            let expected = reference_coset_fft(&basis, &input, lanes, offset, &twiddles);
            let mut dst = vec![F::from_bits(u128::MAX); input.len()];
            basis.evaluate_coset_from(&input, &mut dst, lanes, offset, &twiddles);
            assert_eq!(dst, expected, "large evaluate_coset_from offset={offset:?}");
        }
    }

    #[test]
    fn evaluate_rows_matches_materialized_across_multiple_strips() {
        // log = 10 -> rows_half = 512 > STRIP_ROWS (256), and 32 queries * 16384 = 524288 >= 1 << 18
        // exercises both multi-strip tiling and the parallel query threshold on AArch64.
        let code = Code {
            message_log: 14,
            lanes_log: 4,
            log_inv_rate: 2,
        };
        let message: Vec<_> = (0..1 << code.message_log)
            .map(|i: u128| F::from_bits((i + 1).wrapping_mul(0x9912_ab43_dc67_8fc2_aa52_1829)))
            .collect();
        let positions: Vec<usize> = (0..32).map(|i| (i * 127 + 13) % code.positions()).collect();
        let expected = code.commit_encoded(&message).rows(&positions);
        let oracle = code.commit(&message, None);
        assert_eq!(oracle.rows(&positions), expected);
    }

    #[test]
    fn encoding_and_multiproofs() {
        let code = Code {
            message_log: 6,
            lanes_log: 2,
            log_inv_rate: 2,
        };
        let message: Vec<_> = (0..64).map(|i| F::from_bits(i * 193 + 71)).collect();
        let oracle = code.commit_encoded(&message);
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
            .map(|&pos| hash_leaf(&codeword[pos * 4..][..4], None))
            .collect();
        let verifies = |siblings: &[Hash]| {
            verify(
                oracle.root(),
                code.positions(),
                &positions,
                &opened,
                siblings,
            )
        };
        let mut proof = oracle.open(&positions);
        assert!(verifies(&proof));
        assert!(!verifies(&proof[..proof.len() - 1]), "missing sibling");

        let mut extra = proof.clone();
        extra.push(proof[0]);
        assert!(!verifies(&extra), "extra sibling");

        proof[0][0] ^= 1;
        assert!(!verifies(&proof), "incorrect sibling");
    }

    #[cfg(feature = "multicore")]
    #[test]
    fn parallel_queries_keep_scattered_row_order() {
        let code = Code {
            message_log: 13,
            lanes_log: 4,
            log_inv_rate: 2,
        };
        let message: Vec<_> = (0..1 << code.message_log)
            .map(|i: u128| F::from_bits((i + 1).wrapping_mul(0x9912_ab43_dc67_8fc2_aa52_1829)))
            .collect();
        let positions = [513, 16, 130, 513, 65, 520, code.positions() - 1, 500, 0];
        let expected = code.commit_encoded(&message).rows(&positions);
        let streamed = code.commit(&message, None);
        let pool = maybe_rayon::ThreadPoolBuilder::new()
            .num_threads(4)
            .build()
            .unwrap();
        assert_eq!(pool.install(|| streamed.rows(&positions)), expected);
    }

    #[test]
    fn streaming_matches_materialized_rows_and_leaves() {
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
                let encoded = code.commit_encoded(&message).rows(&positions);
                let seed = [0x49; 32];
                let salts = row_salts(&seed, 0, code.positions());
                let salted = code.commit(&message, Some(seed));
                assert_eq!(
                    salted.levels[0],
                    individual_leaves(&encoded, Some(&salts), code.lanes())
                );
                assert_eq!(salted.salts(&positions), salts);
                assert_eq!(salted.rows(&positions), encoded);

                let expected_leaves = individual_leaves(&encoded, None, code.lanes());
                let streamed = code.commit(&message, None);
                assert_eq!(streamed.levels[0], expected_leaves);
                assert_eq!(streamed.rows(&positions), encoded);
                let scattered = [1, 0, code.positions() - 1, 1, code.positions() / 2];
                let expected: Vec<_> = scattered
                    .iter()
                    .flat_map(|&position| &encoded[position * code.lanes()..][..code.lanes()])
                    .copied()
                    .collect();
                assert_eq!(streamed.rows(&scattered), expected);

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
}
