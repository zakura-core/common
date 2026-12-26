//! Lane-aware witness masking for the compact BEEP profile.
//!
//! The public mixer adds a scaled pad to each data word. Its anchor holds
//! the same pad, so assigning a matching coefficient at the anchor preserves
//! the opening. The lane rule covers the tested Boolean fold schedules.
//! Joint hiding for the full Fiat–Shamir transcript remains an open argument.
//!
//! The mixer covers whole final-fold blocks. The final message sends one
//! combination of each block, and the row at the zero point opens the first
//! pad of every lane. A data word alone in its block would rest on a single
//! pad, so the words below the first data word in its block are mixed too.

use super::{F, Seed, random_fields};
#[cfg(feature = "multicore")]
use crate::multicore::prelude::*;
use alloc::{vec, vec::Vec};
#[cfg(feature = "std")]
use std::io::{BufReader, Read};
#[cfg(feature = "multicore")]
use std::sync::atomic::{AtomicUsize, Ordering};

pub(super) const PAD_WORDS: usize = 2048;

/// Reads the XOF without a buffer in builds without `std`, for the same bytes.
#[cfg(not(feature = "std"))]
struct BufReader(crate::suite::Reader);

#[cfg(not(feature = "std"))]
impl BufReader {
    /// Starts at the reader's position.
    fn new(stream: crate::suite::Reader) -> Self {
        Self(stream)
    }

    /// Fills `bytes`, which never fails.
    fn read_exact(&mut self, bytes: &mut [u8]) -> Result<(), core::convert::Infallible> {
        self.0.fill(bytes);
        Ok(())
    }
}

pub(super) struct Layout {
    pub(super) active: usize,
    pub(super) words: usize,
    pub(super) final_lanes: usize,
}

struct ZeroScale;

/// Exact floor-reciprocal for `u64 % d` (`1 <= d <= PAD_WORDS`).
///
/// For `d >= 2`, `m = floor(2^64 / d) <= 2^63` fits in `u64`, so
/// `q = floor(x * m / 2^64)` is either `floor(x / d)` or `floor(x / d) - 1`.
/// One branchless conditional subtraction yields the exact remainder without
/// executing hardware 64-bit `div`.
#[derive(Clone, Copy)]
struct RemDivisor {
    d: u64,
    m: u64,
}

impl RemDivisor {
    #[inline]
    fn new(d: usize) -> Self {
        let d = d as u64;
        let m = if d <= 1 {
            0
        } else {
            ((1u128 << 64) / u128::from(d)) as u64
        };
        Self { d, m }
    }

    #[inline(always)]
    fn rem(self, x: u64) -> usize {
        if self.d <= 1 {
            return 0;
        }
        let q = ((u128::from(x) * u128::from(self.m)) >> 64) as u64;
        let mut r = x - q * self.d;
        if r >= self.d {
            r -= self.d;
        }
        r as usize
    }
}

const ALL_PADS: [u16; PAD_WORDS] = {
    let mut pads = [0u16; PAD_WORDS];
    let mut i = 0;
    while i < PAD_WORDS {
        pads[i] = i as u16;
        i += 1;
    }
    pads
};

/// Build the initial list of pads outside `lane` (`0..PAD_WORDS`, `i % final_lanes != lane`)
/// via block copies from the static identity table.
fn fill_available(available: &mut [u16], final_lanes: usize, lane: usize) {
    let groups = PAD_WORDS / final_lanes;
    let right = final_lanes - 1 - lane;
    let mut dst = 0usize;
    for g in 0..groups {
        let base = g * final_lanes;
        if lane > 0 {
            available[dst..dst + lane].copy_from_slice(&ALL_PADS[base..base + lane]);
            dst += lane;
        }
        if right > 0 {
            available[dst..dst + right]
                .copy_from_slice(&ALL_PADS[base + lane + 1..base + final_lanes]);
            dst += right;
        }
    }
    debug_assert_eq!(dst, available.len());
}

fn precompute_divisors(available_len: usize, blocks_per_lane: usize) -> Vec<RemDivisor> {
    (0..blocks_per_lane)
        .map(|i| RemDivisor::new(available_len - i))
        .collect()
}

// 96 * 24 = 2,304 bytes = 9 * 256 bytes (exact 8-way AVX2 BLAKE2Xs chunk alignment),
// keeping stream, available table, multiply strips, and pad_acc inside 48 KiB L1D.
const MIX_STRIP: usize = 96;

struct LaneScratch {
    avail: Vec<u16>,
}

impl LaneScratch {
    fn new(available_len: usize) -> Self {
        Self {
            avail: vec![0u16; available_len],
        }
    }
}

impl Layout {
    /// Whether this layout supports the 4-lane cache-line grouped fast path.
    fn supports_fast_groups(&self) -> bool {
        self.final_lanes >= 4
            && self.final_lanes.is_power_of_two()
            && PAD_WORDS.is_multiple_of(self.final_lanes)
            && self.words.is_multiple_of(self.final_lanes)
    }

    /// Select distinct pads within each lane and exclude pads in that lane.
    /// Mixing starts at the block boundary at or below the first data word.
    fn visit(&self, seed: &Seed, mut mix: impl FnMut(usize, usize, F)) -> Option<()> {
        let start = self.words.checked_sub(self.active)?;
        let first_block = start - start % self.final_lanes;
        if first_block < PAD_WORDS {
            return None;
        }
        let mut hash = crate::suite::domain("Halo2 BEEP compact mixer v1");
        hash.update(seed);
        // Read the same byte stream in large chunks so the XOF can fill multiple
        // blocks at once. Keep any unused bytes across lanes and scale retries.
        let mut stream = BufReader::new(crate::suite::expand(&hash));
        let mut available = Vec::with_capacity(PAD_WORDS);
        for lane in 0..self.final_lanes {
            available.clear();
            available.extend((0..PAD_WORDS).filter(|i| i % self.final_lanes != lane));
            let first = first_block + lane;
            for (i, pos) in (first..self.words).step_by(self.final_lanes).enumerate() {
                let remaining = available.len().checked_sub(i).filter(|&n| n > 0)?;
                let mut bytes = [0; 8];
                stream.read_exact(&mut bytes).ok()?;
                let j = i + (u64::from_le_bytes(bytes) % remaining as u64) as usize;
                available.swap(i, j);
                let scale = loop {
                    let mut bytes = [0; size_of::<F>()];
                    stream.read_exact(&mut bytes).ok()?;
                    let scale = F::from_bytes(bytes);
                    if scale != F::ZERO {
                        break scale;
                    }
                };
                mix(pos, available[i], scale);
            }
        }
        Some(())
    }

    /// Process one 4-lane group (`lane_base..lane_base + 4`) for `mask`,
    /// one lane at a time over a contiguous BLAKE2Xs stream, returning
    /// `blocks_per_lane` rows of 4 adjacent output elements.
    #[cfg(feature = "multicore")]
    #[allow(clippy::too_many_arguments)]
    fn mask_group_4(
        &self,
        lane_base: usize,
        start: usize,
        first_block: usize,
        blocks_per_lane: usize,
        lane_bytes: usize,
        divisors: &[RemDivisor],
        base_stream: &crate::suite::Reader,
        data: &[F],
        pads: &[F],
        use_f: bool,
        scratch: &mut LaneScratch,
    ) -> Result<Vec<[F; 4]>, ZeroScale> {
        let mut stream = base_stream.clone();
        stream.set_position((lane_base * lane_bytes) as u64);

        let mut out = vec![[F::ZERO; 4]; blocks_per_lane];
        let mut raw_buf = [0u8; MIX_STRIP * 24];
        let mut word_buf = [F::ZERO; MIX_STRIP];
        let mut scale_buf = [F::ZERO; MIX_STRIP];
        let mut pad_val_buf = [F::ZERO; MIX_STRIP];
        let mut prod_buf = [F::ZERO; MIX_STRIP];

        #[allow(clippy::needless_range_loop)]
        for l in 0..4 {
            let lane = lane_base + l;
            fill_available(&mut scratch.avail, self.final_lanes, lane);
            let mut i = 0usize;
            if first_block + lane < start {
                stream.fill(&mut raw_buf[..24]);
                let idx = u64::from_le_bytes(raw_buf[..8].try_into().unwrap());
                let scale = F::from_bytes(raw_buf[8..24].try_into().unwrap());
                if scale == F::ZERO {
                    return Err(ZeroScale);
                }
                let j = divisors[0].rem(idx);
                scratch.avail.swap(0, j);
                let pad = usize::from(scratch.avail[0]);
                out[0][l] = scale * pads[pad];
                i = 1;
            }
            let mut w_idx = first_block + i * self.final_lanes + lane - start;
            while i < blocks_per_lane {
                let take = (blocks_per_lane - i).min(MIX_STRIP);
                stream.fill(&mut raw_buf[..take * 24]);
                if use_f {
                    for k in 0..take {
                        let entry = &raw_buf[k * 24..k * 24 + 24];
                        let idx = u64::from_le_bytes(entry[..8].try_into().unwrap());
                        let scale = F::from_bytes(entry[8..24].try_into().unwrap());
                        if scale == F::ZERO {
                            return Err(ZeroScale);
                        }
                        let step = i + k;
                        let j = step + divisors[step].rem(idx);
                        scratch.avail.swap(step, j);
                        let pad = usize::from(scratch.avail[step]);
                        word_buf[k] = data[w_idx];
                        w_idx += self.final_lanes;
                        scale_buf[k] = scale;
                        pad_val_buf[k] = pads[pad];
                    }
                    crate::binary_field::mul_slices(
                        &scale_buf[..take],
                        &pad_val_buf[..take],
                        &mut prod_buf[..take],
                    );
                    for k in 0..take {
                        out[i + k][l] = word_buf[k] + prod_buf[k];
                    }
                } else {
                    for k in 0..take {
                        let entry = &raw_buf[k * 24..k * 24 + 24];
                        let idx = u64::from_le_bytes(entry[..8].try_into().unwrap());
                        let scale = F::from_bytes(entry[8..24].try_into().unwrap());
                        if scale == F::ZERO {
                            return Err(ZeroScale);
                        }
                        let step = i + k;
                        let j = step + divisors[step].rem(idx);
                        scratch.avail.swap(step, j);
                        let pad = usize::from(scratch.avail[step]);
                        out[step][l] = data[w_idx] + scale * pads[pad];
                        w_idx += self.final_lanes;
                    }
                }
                i += take;
            }
        }
        Ok(out)
    }

    /// Single-threaded fast path for `mask`: writes directly into `rest`
    /// (`message[PAD_WORDS..]`) without allocating any intermediate group buffers.
    #[allow(clippy::too_many_arguments)]
    fn mask_serial_in_place(
        &self,
        start: usize,
        first_block: usize,
        blocks_per_lane: usize,
        divisors: &[RemDivisor],
        base_stream: &crate::suite::Reader,
        data: &[F],
        pads: &[F],
        rest: &mut [F],
        use_f: bool,
        scratch: &mut LaneScratch,
    ) -> Result<(), ZeroScale> {
        let mut stream = base_stream.clone();
        let mut raw_buf = [0u8; MIX_STRIP * 24];
        let mut word_buf = [F::ZERO; MIX_STRIP];
        let mut scale_buf = [F::ZERO; MIX_STRIP];
        let mut pad_val_buf = [F::ZERO; MIX_STRIP];
        let mut prod_buf = [F::ZERO; MIX_STRIP];

        for lane in 0..self.final_lanes {
            fill_available(&mut scratch.avail, self.final_lanes, lane);
            let mut i = 0usize;
            if first_block + lane < start {
                stream.fill(&mut raw_buf[..24]);
                let idx = u64::from_le_bytes(raw_buf[..8].try_into().unwrap());
                let scale = F::from_bytes(raw_buf[8..24].try_into().unwrap());
                if scale == F::ZERO {
                    return Err(ZeroScale);
                }
                let j = divisors[0].rem(idx);
                scratch.avail.swap(0, j);
                let pad = usize::from(scratch.avail[0]);
                rest[first_block + lane - PAD_WORDS] = scale * pads[pad];
                i = 1;
            }
            let mut w_idx = first_block + i * self.final_lanes + lane - start;
            let mut dst_pos = first_block + i * self.final_lanes + lane - PAD_WORDS;
            while i < blocks_per_lane {
                let take = (blocks_per_lane - i).min(MIX_STRIP);
                stream.fill(&mut raw_buf[..take * 24]);
                if use_f {
                    for k in 0..take {
                        let entry = &raw_buf[k * 24..k * 24 + 24];
                        let idx = u64::from_le_bytes(entry[..8].try_into().unwrap());
                        let scale = F::from_bytes(entry[8..24].try_into().unwrap());
                        if scale == F::ZERO {
                            return Err(ZeroScale);
                        }
                        let step = i + k;
                        let j = step + divisors[step].rem(idx);
                        scratch.avail.swap(step, j);
                        let pad = usize::from(scratch.avail[step]);
                        word_buf[k] = data[w_idx];
                        w_idx += self.final_lanes;
                        scale_buf[k] = scale;
                        pad_val_buf[k] = pads[pad];
                    }
                    crate::binary_field::mul_slices(
                        &scale_buf[..take],
                        &pad_val_buf[..take],
                        &mut prod_buf[..take],
                    );
                    for k in 0..take {
                        rest[dst_pos] = word_buf[k] + prod_buf[k];
                        dst_pos += self.final_lanes;
                    }
                } else {
                    for k in 0..take {
                        let entry = &raw_buf[k * 24..k * 24 + 24];
                        let idx = u64::from_le_bytes(entry[..8].try_into().unwrap());
                        let scale = F::from_bytes(entry[8..24].try_into().unwrap());
                        if scale == F::ZERO {
                            return Err(ZeroScale);
                        }
                        let step = i + k;
                        let j = step + divisors[step].rem(idx);
                        scratch.avail.swap(step, j);
                        let pad = usize::from(scratch.avail[step]);
                        rest[dst_pos] = data[w_idx] + scale * pads[pad];
                        w_idx += self.final_lanes;
                        dst_pos += self.final_lanes;
                    }
                }
                i += take;
            }
        }
        Ok(())
    }

    pub(super) fn mask(&self, words: &[F], seed: &Seed) -> Option<Vec<F>> {
        let (data, unused) = words.split_at_checked(self.active)?;
        if unused.iter().any(|&word| word != F::ZERO) {
            return None;
        }
        let mut message = random_fields(PAD_WORDS)?;
        message.resize(self.words, F::ZERO);
        let start = self.words - self.active;
        if cfg!(feature = "experimental-circuit") && self.supports_fast_groups() {
            let first_block = start - start % self.final_lanes;
            if first_block < PAD_WORDS {
                return None;
            }
            let blocks_per_lane = (self.words - first_block) / self.final_lanes;
            let available_len = PAD_WORDS - PAD_WORDS / self.final_lanes;
            if blocks_per_lane > available_len {
                return None;
            }
            if blocks_per_lane > 0 {
                let mut hash = crate::suite::domain("Halo2 BEEP compact mixer v1");
                hash.update(seed);
                let base_stream = crate::suite::expand(&hash);
                let divisors = precompute_divisors(available_len, blocks_per_lane);
                let use_f = crate::binary_field::opt_f_enabled();

                #[cfg(feature = "multicore")]
                if crate::multicore::current_num_threads() > 1 {
                    let lane_bytes = blocks_per_lane * (8 + size_of::<F>());
                    let num_groups = self.final_lanes / 4;
                    let num_workers = crate::multicore::current_num_threads().min(num_groups);
                    let next_group = AtomicUsize::new(0);
                    let pads = &message[..PAD_WORDS];
                    type GroupRows = (usize, Vec<[F; 4]>);
                    let worker_res: Result<Vec<Vec<GroupRows>>, ZeroScale> = (0..num_workers)
                        .into_par_iter()
                        .map(|_| {
                            let mut scratch = LaneScratch::new(available_len);
                            let mut local = Vec::new();
                            loop {
                                let g = next_group.fetch_add(1, Ordering::Relaxed);
                                if g >= num_groups {
                                    break;
                                }
                                let rows = self.mask_group_4(
                                    g * 4,
                                    start,
                                    first_block,
                                    blocks_per_lane,
                                    lane_bytes,
                                    &divisors,
                                    &base_stream,
                                    data,
                                    pads,
                                    use_f,
                                    &mut scratch,
                                )?;
                                local.push((g, rows));
                            }
                            Ok(local)
                        })
                        .collect();
                    if let Ok(parts) = worker_res {
                        let mut groups = vec![Vec::new(); num_groups];
                        for part in parts {
                            for (g, rows) in part {
                                groups[g] = rows;
                            }
                        }
                        let rows_per_chunk = blocks_per_lane.div_ceil(24).max(16);
                        let chunk_elems = rows_per_chunk * self.final_lanes;
                        message[first_block..]
                            .par_chunks_mut(chunk_elems)
                            .enumerate()
                            .for_each(|(chunk_idx, out_rows)| {
                                let row_base = chunk_idx * rows_per_chunk;
                                for (local_row, row_slice) in
                                    out_rows.chunks_exact_mut(self.final_lanes).enumerate()
                                {
                                    let row_i = row_base + local_row;
                                    for (g, group_rows) in groups.iter().enumerate() {
                                        row_slice[g * 4..g * 4 + 4]
                                            .copy_from_slice(&group_rows[row_i]);
                                    }
                                }
                            });
                        return Some(message);
                    }
                    // Fall through to exact serial visitor on the 2^-128 zero-scale case.
                } else {
                    let mut scratch = LaneScratch::new(available_len);
                    let (pads, rest) = message.split_at_mut(PAD_WORDS);
                    if self
                        .mask_serial_in_place(
                            start,
                            first_block,
                            blocks_per_lane,
                            &divisors,
                            &base_stream,
                            data,
                            pads,
                            rest,
                            use_f,
                            &mut scratch,
                        )
                        .is_ok()
                    {
                        return Some(message);
                    }
                    message[PAD_WORDS..].fill(F::ZERO);
                }
                #[cfg(not(feature = "multicore"))]
                {
                    let mut scratch = LaneScratch::new(available_len);
                    let (pads, rest) = message.split_at_mut(PAD_WORDS);
                    if self
                        .mask_serial_in_place(
                            start,
                            first_block,
                            blocks_per_lane,
                            &divisors,
                            &base_stream,
                            data,
                            pads,
                            rest,
                            use_f,
                            &mut scratch,
                        )
                        .is_ok()
                    {
                        return Some(message);
                    }
                    message[PAD_WORDS..].fill(F::ZERO);
                }
            } else {
                return Some(message);
            }
        }
        if crate::binary_field::opt_f_enabled() {
            const STRIP: usize = 64;
            let mut pos_buf = [0usize; STRIP];
            let mut scale_buf = [F::ZERO; STRIP];
            let mut pad_val_buf = [F::ZERO; STRIP];
            let mut prod_buf = [F::ZERO; STRIP];
            let mut n = 0usize;
            self.visit(seed, |pos, pad, scale| {
                pos_buf[n] = pos;
                scale_buf[n] = scale;
                pad_val_buf[n] = message[pad];
                n += 1;
                if n == STRIP {
                    crate::binary_field::mul_slices(&scale_buf, &pad_val_buf, &mut prod_buf);
                    for k in 0..STRIP {
                        let p = pos_buf[k];
                        let word = p.checked_sub(start).map_or(F::ZERO, |i| data[i]);
                        message[p] = word + prod_buf[k];
                    }
                    n = 0;
                }
            })?;
            if n > 0 {
                crate::binary_field::mul_slices(
                    &scale_buf[..n],
                    &pad_val_buf[..n],
                    &mut prod_buf[..n],
                );
                for k in 0..n {
                    let p = pos_buf[k];
                    let word = p.checked_sub(start).map_or(F::ZERO, |i| data[i]);
                    message[p] = word + prod_buf[k];
                }
            }
            return Some(message);
        }
        self.visit(seed, |pos, pad, scale| {
            // Words below `start` complete a block and hold no data.
            let word = pos.checked_sub(start).map_or(F::ZERO, |i| data[i]);
            message[pos] = word + scale * message[pad];
        })?;
        Some(message)
    }

    /// Accumulate one 4-lane group (`lane_base..lane_base + 4`) into `pad_acc`,
    /// processing one lane at a time over a contiguous BLAKE2Xs stream so the
    /// working set (`avail` + `pad_acc` + 2.3 KiB strip) stays inside 48 KiB L1D
    /// while all 4 lanes reuse the same 64-byte cache lines of `weights` in L2.
    #[allow(clippy::too_many_arguments)]
    fn extend_pads_group_4(
        &self,
        lane_base: usize,
        start: usize,
        first_block: usize,
        lane_bytes: usize,
        divisors: &[RemDivisor],
        base_stream: &crate::suite::Reader,
        weights: &[F],
        use_f: bool,
        scratch: &mut LaneScratch,
        pad_acc: &mut [F],
    ) -> Result<(), ZeroScale> {
        let blocks_per_lane = divisors.len();
        let mut stream = base_stream.clone();
        stream.set_position((lane_base * lane_bytes) as u64);

        let mut raw_buf = [0u8; MIX_STRIP * 24];
        let mut pad_buf = [0u16; MIX_STRIP];
        let mut scale_buf = [F::ZERO; MIX_STRIP];
        let mut w_buf = [F::ZERO; MIX_STRIP];
        let mut prod_buf = [F::ZERO; MIX_STRIP];

        #[allow(clippy::needless_range_loop)]
        for l in 0..4 {
            let lane = lane_base + l;
            fill_available(&mut scratch.avail, self.final_lanes, lane);
            let mut i = 0usize;
            if first_block + lane < start {
                stream.fill(&mut raw_buf[..24]);
                let idx = u64::from_le_bytes(raw_buf[..8].try_into().unwrap());
                let scale = F::from_bytes(raw_buf[8..24].try_into().unwrap());
                if scale == F::ZERO {
                    return Err(ZeroScale);
                }
                let j = divisors[0].rem(idx);
                scratch.avail.swap(0, j);
                i = 1;
            }
            let mut w_idx = first_block + i * self.final_lanes + lane - start;
            while i < blocks_per_lane {
                let take = (blocks_per_lane - i).min(MIX_STRIP);
                stream.fill(&mut raw_buf[..take * 24]);
                if use_f {
                    for k in 0..take {
                        let entry = &raw_buf[k * 24..k * 24 + 24];
                        let idx = u64::from_le_bytes(entry[..8].try_into().unwrap());
                        let scale = F::from_bytes(entry[8..24].try_into().unwrap());
                        if scale == F::ZERO {
                            return Err(ZeroScale);
                        }
                        let step = i + k;
                        let j = step + divisors[step].rem(idx);
                        scratch.avail.swap(step, j);
                        pad_buf[k] = scratch.avail[step];
                        scale_buf[k] = scale;
                        w_buf[k] = weights[w_idx];
                        w_idx += self.final_lanes;
                    }
                    crate::binary_field::mul_slices(
                        &scale_buf[..take],
                        &w_buf[..take],
                        &mut prod_buf[..take],
                    );
                    for m in 0..take {
                        pad_acc[usize::from(pad_buf[m])] += prod_buf[m];
                    }
                } else {
                    for k in 0..take {
                        let entry = &raw_buf[k * 24..k * 24 + 24];
                        let idx = u64::from_le_bytes(entry[..8].try_into().unwrap());
                        let scale = F::from_bytes(entry[8..24].try_into().unwrap());
                        if scale == F::ZERO {
                            return Err(ZeroScale);
                        }
                        let step = i + k;
                        let j = step + divisors[step].rem(idx);
                        scratch.avail.swap(step, j);
                        pad_acc[usize::from(scratch.avail[step])] += scale * weights[w_idx];
                        w_idx += self.final_lanes;
                    }
                }
                i += take;
            }
        }
        Ok(())
    }

    /// Compute only the `PAD_WORDS` pad coefficients induced by `weights`,
    /// avoiding the full `self.words` allocation and copy.
    ///
    /// The full extended weight vector is
    /// `[pads, zeros(start - PAD_WORDS), weights[..self.active]]`,
    /// where `start = self.words - self.active`.
    pub(super) fn extend_weights_pads(&self, weights: &[F], seed: &Seed) -> Option<Vec<F>> {
        let (weights, unused) = weights.split_at_checked(self.active)?;
        if unused.iter().any(|&weight| weight != F::ZERO) {
            return None;
        }
        let start = self.words.checked_sub(self.active)?;
        let first_block = start - start % self.final_lanes;
        if first_block < PAD_WORDS {
            return None;
        }
        if cfg!(feature = "experimental-circuit") && self.supports_fast_groups() {
            let blocks_per_lane = (self.words - first_block) / self.final_lanes;
            let available_len = PAD_WORDS - PAD_WORDS / self.final_lanes;
            if blocks_per_lane > available_len {
                return None;
            }
            if blocks_per_lane == 0 {
                return Some(vec![F::ZERO; PAD_WORDS]);
            }
            let mut hash = crate::suite::domain("Halo2 BEEP compact mixer v1");
            hash.update(seed);
            let base_stream = crate::suite::expand(&hash);
            let lane_bytes = blocks_per_lane * (8 + size_of::<F>());
            let divisors = precompute_divisors(available_len, blocks_per_lane);
            let num_groups = self.final_lanes / 4;
            let use_f = crate::binary_field::opt_f_enabled();

            #[cfg(feature = "multicore")]
            let fast_res: Result<Vec<F>, ZeroScale> = if crate::multicore::current_num_threads() > 1
            {
                let num_workers = crate::multicore::current_num_threads().min(num_groups);
                let next_group = AtomicUsize::new(0);
                let partials: Result<Vec<Vec<F>>, ZeroScale> = (0..num_workers)
                    .into_par_iter()
                    .map(|_| {
                        let mut pad_acc = vec![F::ZERO; PAD_WORDS];
                        let mut scratch = LaneScratch::new(available_len);
                        loop {
                            let g = next_group.fetch_add(1, Ordering::Relaxed);
                            if g >= num_groups {
                                break;
                            }
                            self.extend_pads_group_4(
                                g * 4,
                                start,
                                first_block,
                                lane_bytes,
                                &divisors,
                                &base_stream,
                                weights,
                                use_f,
                                &mut scratch,
                                &mut pad_acc,
                            )?;
                        }
                        Ok(pad_acc)
                    })
                    .collect();
                partials.map(|mut accs| {
                    let mut out = accs.pop().unwrap_or_else(|| vec![F::ZERO; PAD_WORDS]);
                    for part in accs {
                        for (dst, src) in out.iter_mut().zip(part) {
                            *dst += src;
                        }
                    }
                    out
                })
            } else {
                let mut pad_acc = vec![F::ZERO; PAD_WORDS];
                let mut scratch = LaneScratch::new(available_len);
                let mut err = Ok(());
                for g in 0..num_groups {
                    if let Err(e) = self.extend_pads_group_4(
                        g * 4,
                        start,
                        first_block,
                        lane_bytes,
                        &divisors,
                        &base_stream,
                        weights,
                        use_f,
                        &mut scratch,
                        &mut pad_acc,
                    ) {
                        err = Err(e);
                        break;
                    }
                }
                err.map(|()| pad_acc)
            };
            #[cfg(not(feature = "multicore"))]
            let fast_res: Result<Vec<F>, ZeroScale> = {
                let mut pad_acc = vec![F::ZERO; PAD_WORDS];
                let mut scratch = LaneScratch::new(available_len);
                let mut err = Ok(());
                for g in 0..num_groups {
                    if let Err(e) = self.extend_pads_group_4(
                        g * 4,
                        start,
                        first_block,
                        lane_bytes,
                        &divisors,
                        &base_stream,
                        weights,
                        use_f,
                        &mut scratch,
                        &mut pad_acc,
                    ) {
                        err = Err(e);
                        break;
                    }
                }
                err.map(|()| pad_acc)
            };

            match fast_res {
                Ok(pads) => return Some(pads),
                Err(ZeroScale) => {
                    // Fall through to exact serial visitor on the 2^-128 zero-scale case.
                }
            }
        }

        let mut pads = vec![F::ZERO; PAD_WORDS];
        if crate::binary_field::opt_f_enabled() {
            const STRIP: usize = 64;
            let mut pad_buf = [0usize; STRIP];
            let mut scale_buf = [F::ZERO; STRIP];
            let mut w_buf = [F::ZERO; STRIP];
            let mut prod_buf = [F::ZERO; STRIP];
            let mut n = 0usize;
            self.visit(seed, |pos, pad, scale| {
                if let Some(i) = pos.checked_sub(start) {
                    pad_buf[n] = pad;
                    scale_buf[n] = scale;
                    w_buf[n] = weights[i];
                    n += 1;
                    if n == STRIP {
                        crate::binary_field::mul_slices(&scale_buf, &w_buf, &mut prod_buf);
                        for k in 0..STRIP {
                            pads[pad_buf[k]] += prod_buf[k];
                        }
                        n = 0;
                    }
                }
            })?;
            if n > 0 {
                crate::binary_field::mul_slices(&scale_buf[..n], &w_buf[..n], &mut prod_buf[..n]);
                for k in 0..n {
                    pads[pad_buf[k]] += prod_buf[k];
                }
            }
            return Some(pads);
        }
        self.visit(seed, |pos, pad, scale| {
            if let Some(i) = pos.checked_sub(start) {
                pads[pad] += scale * weights[i];
            }
        })?;
        Some(pads)
    }

    pub(super) fn extend_weights(&self, weights: &[F], seed: &Seed) -> Option<Vec<F>> {
        let pads = self.extend_weights_pads(weights, seed)?;
        let start = self.words - self.active;
        let mut result = vec![F::ZERO; self.words];
        result[..PAD_WORDS].copy_from_slice(&pads);
        result[start..].copy_from_slice(&weights[..self.active]);
        Some(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary_field::dot;

    #[test]
    fn rem_divisor_matches_hardware_mod_for_all_pad_divisors() {
        let mut rng = 0x9e37_79b9_7f4a_7c15u64;
        let mut next_u64 = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        for d in 1..=PAD_WORDS {
            let div = RemDivisor::new(d);
            let d64 = d as u64;
            for x in [
                0u64,
                1,
                d64.saturating_sub(1),
                d64,
                d64 + 1,
                2 * d64 - 1,
                2 * d64,
                (1u64 << 32) - 1,
                1u64 << 32,
                (1u64 << 63) - 1,
                1u64 << 63,
                u64::MAX - d64,
                u64::MAX - 1,
                u64::MAX,
            ] {
                assert_eq!(div.rem(x), (x % d64) as usize, "d={d} x={x}");
            }
            for _ in 0..16 {
                let x = next_u64();
                assert_eq!(div.rem(x), (x % d64) as usize, "d={d} x={x}");
            }
        }
    }

    #[test]
    fn buffered_mixer_matches_the_unbuffered_stream() {
        let layout = Layout {
            active: 5761,
            words: 8192,
            final_lanes: 128,
        };
        let seed = [7; 32];
        let mut visits = Vec::new();
        layout
            .visit(&seed, |pos, pad, scale| visits.push((pos, pad, scale)))
            .unwrap();

        // Replay the original small reads independently of the buffered
        // visitor. Each lane ends partway through a buffer for this layout.
        let mut hash = crate::suite::domain("Halo2 BEEP compact mixer v1");
        hash.update(&seed);
        let mut stream = crate::suite::expand(&hash);
        let mut visits = visits.into_iter();
        let first_block = (layout.words - layout.active) / layout.final_lanes;
        for lane in 0..layout.final_lanes {
            let mut pads: Vec<_> = (0..PAD_WORDS)
                .filter(|i| i % layout.final_lanes != lane)
                .collect();
            for (i, block) in (first_block..layout.words / layout.final_lanes).enumerate() {
                let pos = block * layout.final_lanes + lane;
                let mut index = [0; 8];
                stream.fill(&mut index);
                let offset = u64::from_le_bytes(index) % (pads.len() - i) as u64;
                pads.swap(i, i + offset as usize);
                let mut bytes = [0; 16];
                stream.fill(&mut bytes);
                let scale = F::from_bytes(bytes);
                assert_ne!(scale, F::ZERO, "the fixed seed requires no retries");
                assert_eq!(visits.next(), Some((pos, pads[i], scale)), "word {pos}");
            }
        }
        assert_eq!(visits.next(), None);
    }

    #[test]
    fn reweights_the_opening_and_assigns_distinct_unrevealed_pads() {
        let layout = Layout {
            active: 5500,
            words: 8192,
            final_lanes: 256,
        };
        let seed = [42; 32];
        let mut seen = vec![vec![false; PAD_WORDS]; layout.final_lanes];
        layout
            .visit(&seed, |pos, pad, scale| {
                let lane = pos % layout.final_lanes;
                assert_ne!(pad % layout.final_lanes, lane);
                assert_ne!(scale, F::ZERO);
                assert!(!core::mem::replace(&mut seen[lane][pad], true));
            })
            .unwrap();
        let values: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(72 + 891 * i as u128))
            .collect();
        let weights: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(33 + 19 * i as u128))
            .collect();
        let message = layout.mask(&values, &seed).unwrap();
        let physical = layout.extend_weights(&weights, &seed).unwrap();
        assert_eq!(dot(&physical, &message), dot(&weights, &values));
    }

    #[test]
    fn mixes_every_word_of_the_first_occupied_block() {
        // The first data word is the last word of its block.
        let layout = Layout {
            active: 5761,
            words: 8192,
            final_lanes: 128,
        };
        let start = layout.words - layout.active;
        let first_block = start - start % layout.final_lanes;
        assert_eq!(start, first_block + layout.final_lanes - 1);
        assert!(first_block > PAD_WORDS);

        let seed = [7; 32];
        let mut mixed = vec![false; layout.words];
        layout
            .visit(&seed, |pos, _, _| {
                assert!(!core::mem::replace(&mut mixed[pos], true));
            })
            .unwrap();
        for (pos, &mixed) in mixed.iter().enumerate() {
            assert_eq!(mixed, pos >= first_block);
        }

        let values: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(5 + 77 * i as u128))
            .collect();
        let weights: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(9 + 31 * i as u128))
            .collect();
        let message = layout.mask(&values, &seed).unwrap();
        let physical = layout.extend_weights(&weights, &seed).unwrap();
        // The added words hold a scaled pad and carry no opening weight.
        layout
            .visit(&seed, |pos, pad, scale| {
                if pos < start {
                    assert_eq!(message[pos], scale * message[pad]);
                    assert_eq!(physical[pos], F::ZERO);
                }
            })
            .unwrap();
        assert!(
            message[PAD_WORDS..first_block]
                .iter()
                .all(|&word| word == F::ZERO)
        );
        assert_eq!(dot(&physical, &message), dot(&weights, &values));
    }

    #[test]
    fn parallel_extend_weights_matches_serial_visit() {
        for (active, words, final_lanes) in [
            (50, 8192, 128),      // single occupied block (`blocks_per_lane == 1`)
            (5761, 8192, 128),    // boundary: first data word is last lane of first_block
            (6144, 8192, 128),    // exact `first_block == PAD_WORDS`
            (5500, 8192, 256),    // wider lane group
            (32291, 65536, 128),  // 2-note recovery geometry
            (73026, 131072, 128), // 5-note recovery geometry
        ] {
            let layout = Layout {
                active,
                words,
                final_lanes,
            };
            let seed = [0x3c; 32];
            let weights: Vec<_> = (0..layout.active)
                .map(|i| F::from_bits(17 + 919 * i as u128))
                .collect();
            let actual = layout.extend_weights(&weights, &seed).unwrap();
            let pads = layout.extend_weights_pads(&weights, &seed).unwrap();
            let start = layout.words - layout.active;
            let mut expected = vec![F::ZERO; layout.words];
            expected[start..].copy_from_slice(&weights);
            layout
                .visit(&seed, |pos, pad, scale| {
                    if let Some(i) = pos.checked_sub(start) {
                        expected[pad] += scale * weights[i];
                    }
                })
                .unwrap();
            assert_eq!(actual, expected);
            assert_eq!(pads, expected[..PAD_WORDS]);
            // Also verify `mask` opening relation across all boundary geometries.
            let values: Vec<_> = (0..layout.active)
                .map(|i| F::from_bits(31 + 523 * i as u128))
                .collect();
            let masked = layout.mask(&values, &seed).unwrap();
            assert_eq!(dot(&actual, &masked), dot(&weights, &values));
        }
    }
}
