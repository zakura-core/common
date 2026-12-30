//! Integer column folds and their product encoding in the binary field.

use crate::LazyLock;
use alloc::{vec, vec::Vec};

use super::super::gkr::Images;
use super::super::{F, FOLD_LOG, Packed, Shape, SumClaimGf, equality_table};
use crate::binary_field::{ProductSum, independent_products};
use crate::fp64_field::Fq2;
use crate::multicore::{TheBestReduce, prelude::*};

pub(super) fn row_images<const N: usize>(powers: &Powers, weights: &[Vec<u128>; N]) -> [Vec<F>; N] {
    if crate::binary_field::opt_f_enabled() {
        return weights.each_ref().map(|rows| {
            let mut out = vec![F::ZERO; rows.len()];
            const CHUNK: usize = 256;
            #[cfg(feature = "multicore")]
            let iter = rows.par_chunks(CHUNK).zip(out.par_chunks_mut(CHUNK));
            #[cfg(not(feature = "multicore"))]
            let iter = rows.chunks(CHUNK).zip(out.chunks_mut(CHUNK));
            iter.for_each(|(src, dst)| {
                let mut exps = [0u64; CHUNK];
                for (e, &v) in exps.iter_mut().zip(src) {
                    *e = u64::try_from(v).expect("fp64 row exponent");
                }
                powers.word_images_batch(&exps[..src.len()], dst);
            });
            out
        });
    }
    weights.each_ref().map(|rows| {
        let mut out = vec![F::ZERO; rows.len()];
        let compute_chunk = |src: &[u128], dst: &mut [F]| {
            let (src_pairs, src_tail) = src.as_chunks::<2>();
            let (dst_pairs, dst_tail) = dst.as_chunks_mut::<2>();
            for (s, d) in src_pairs.iter().zip(dst_pairs) {
                let e0 = u64::try_from(s[0]).expect("fp64 row exponent");
                let e1 = u64::try_from(s[1]).expect("fp64 row exponent");
                *d = powers.word_image_pair(e0, e1);
            }
            for (&v, slot) in src_tail.iter().zip(dst_tail) {
                *slot = powers.word_image(u64::try_from(v).expect("fp64 row exponent"));
            }
        };
        const CHUNK: usize = 2048;
        if rows.len() >= 2 * CHUNK && crate::multicore::current_num_threads() > 1 {
            #[cfg(feature = "multicore")]
            rows.par_chunks(CHUNK)
                .zip(out.par_chunks_mut(CHUNK))
                .for_each(|(src, dst)| compute_chunk(src, dst));
            #[cfg(not(feature = "multicore"))]
            compute_chunk(rows, &mut out);
        } else {
            compute_chunk(rows, &mut out);
        }
        out
    })
}

/// [`integer_folds_prefix`] for row weights given as the two factors of
/// their equality table, without the weight tables.
pub(super) fn factored_folds(
    witness: &Packed,
    shape: Shape,
    (low, high): (&[Fq2], &[Fq2]),
    columns: usize,
) -> Vec<[u128; 2]> {
    let words = shape.rows() / 64;
    let split = low.len().trailing_zeros();
    let mut sums = vec![[0u128; 2]; columns];
    for row in 0..shape.rows() {
        let weight = (low[row & (low.len() - 1)] * high[row >> split]).coordinates();
        for (column, sum) in sums.iter_mut().enumerate() {
            if (witness.words[column * words + row / 64] >> (row % 64)) & 1 != 0 {
                sum[0] += weight[0];
                sum[1] += weight[1];
            }
        }
    }
    sums
}

/// One entry of [`row_images`] for row weights given as the two factors of
/// their equality table.
pub(super) fn factored_image(
    powers: &Powers,
    (low, high): (&[Fq2], &[Fq2]),
    fold: usize,
    row: usize,
) -> F {
    let split = low.len().trailing_zeros();
    let weight = (low[row & (low.len() - 1)] * high[row >> split]).coordinates();
    powers.word_image(u64::try_from(weight[fold]).expect("fp64 row exponent"))
}

/// The [`factored_image`]s of the first rows, kept for the GKR's repeated
/// passes over the rows. Later rows are recomputed on every read.
///
/// The images are kept as bits in buffers the build supplies, each holding a
/// run of rows with fold 0 then fold 1, so a device can lend memory it holds
/// for something else.
pub(super) struct ImageCache(Vec<Vec<u128>>);

impl ImageCache {
    /// Computes both folds' images for as many of the `rows` rows as the
    /// buffers from [`image_cache_buffers`] hold.
    pub(super) fn new(powers: &Powers, factors: (&[Fq2], &[Fq2]), rows: usize) -> Self {
        let mut buffers = image_cache_buffers(rows * 2 * size_of::<u128>());
        let mut row = 0;
        for buffer in &mut buffers {
            // What a lent buffer still holds would be read as images.
            buffer.clear();
            while row < rows && buffer.len() + 2 <= buffer.capacity() {
                buffer.extend([0, 1].map(|fold| factored_image(powers, factors, fold, row).bits()));
                row += 1;
            }
        }
        Self(buffers)
    }

    /// The image [`factored_image`] returns, from the cache if it holds the row.
    pub(super) fn image(
        &self,
        powers: &Powers,
        factors: (&[Fq2], &[Fq2]),
        fold: usize,
        row: usize,
    ) -> F {
        let mut index = 2 * row + fold;
        for buffer in &self.0 {
            match buffer.get(index) {
                Some(&bits) => return F::from_bits(bits),
                None => index -= buffer.len(),
            }
        }
        factored_image(powers, factors, fold, row)
    }
}

/// Empty buffers for [`ImageCache`], for up to `bytes` of images: on a
/// device as much as its heap has room for, and otherwise none, so the
/// prover's measure is its least memory.
fn image_cache_buffers(bytes: usize) -> Vec<Vec<u128>> {
    #[cfg(feature = "device-prover")]
    if let Some(device) = crate::lowmem::device() {
        return (device.image_cache_buffers)(bytes);
    }
    let _ = bytes;
    #[cfg(all(test, feature = "device-key"))]
    if let Some(capacities) = TEST_BUFFERS.with(core::cell::Cell::get) {
        return capacities.iter().map(|&n| Vec::with_capacity(n)).collect();
    }
    Vec::new()
}

#[cfg(all(test, feature = "device-key"))]
thread_local! {
    /// Capacities of the buffers [`image_cache_buffers`] lends on this thread.
    static TEST_BUFFERS: core::cell::Cell<Option<&'static [usize]>> =
        const { core::cell::Cell::new(None) };
}

/// Runs `prove` with [`image_cache_buffers`] lending empty buffers of these
/// capacities on this thread, as a device build lends its own.
#[cfg(all(test, feature = "device-key"))]
pub(crate) fn with_image_cache<T>(capacities: &'static [usize], prove: impl FnOnce() -> T) -> T {
    TEST_BUFFERS.with(|buffers| buffers.set(Some(capacities)));
    let result = prove();
    TEST_BUFFERS.with(|buffers| buffers.set(None));
    result
}

/// Split `point` into the low and high halves of its equality table, so
/// that entry `i` is `low[i & (low.len() - 1)] * high[i >> split]`.
pub(super) fn split_equality(point: &[F]) -> (Vec<F>, Vec<F>, usize) {
    let split = point.len().div_ceil(2);
    let (low, high) = point.split_at(split);
    (equality_table(low), equality_table(high), split)
}

pub(super) fn fold_claim_from_images(
    shape: Shape,
    images: Images<'_>,
    point: &[F],
    branch_weight: F,
    eq_rows: Option<Vec<F>>,
    target: F,
) -> Option<SumClaimGf<'static>> {
    // The terminal leaf is 1 + (g^u - 1) b. The same bit appears in both
    // folds, so the fold coordinates join the public row weights.
    let (column_point, rest) = point.split_at(shape.columns_log);
    let (fold_point, row_point) = rest.split_at(FOLD_LOG);
    let fold_weights: Vec<F> = equality_table(fold_point)
        .into_iter()
        .take(images.len())
        .map(|alpha| alpha * branch_weight)
        .collect();
    let mut rows = eq_rows.unwrap_or_else(|| equality_table(row_point));
    if rows.len() != shape.rows() {
        return None;
    }
    if let Images::Stored(stored) = images
        && stored.iter().any(|s| s.len() != shape.rows())
    {
        return None;
    }
    if crate::binary_field::opt_f_enabled()
        && let Images::Stored(stored) = images
        && stored.len() == 2
        && fold_weights.len() == 2
    {
        let alpha0 = fold_weights[0];
        let alpha1 = fold_weights[1];
        let alpha_sum = alpha0 + alpha1;
        let apply_chunk = |dst: &mut [F], img0: &[F], img1: &[F]| {
            const STEP: usize = 256;
            let mut tmp0 = [F::ZERO; STEP];
            let mut tmp1 = [F::ZERO; STEP];
            for ((d, i0), i1) in dst
                .chunks_mut(STEP)
                .zip(img0.chunks(STEP))
                .zip(img1.chunks(STEP))
            {
                let n = d.len();
                crate::binary_field::mul_scalar_into(i0, &mut tmp0[..n], alpha0);
                crate::binary_field::mul_add_scalar_into(&tmp0[..n], i1, &mut tmp1[..n], alpha1);
                for x in &mut tmp1[..n] {
                    *x += alpha_sum;
                }
                crate::binary_field::mul_assign_slice(d, &tmp1[..n]);
            }
        };
        #[cfg(feature = "multicore")]
        {
            const PAR_CHUNK: usize = 4096;
            if rows.len() >= 2 * PAR_CHUNK && crate::multicore::current_num_threads() > 1 {
                rows.par_chunks_mut(PAR_CHUNK)
                    .zip(stored[0].par_chunks(PAR_CHUNK))
                    .zip(stored[1].par_chunks(PAR_CHUNK))
                    .for_each(|((d, i0), i1)| apply_chunk(d, i0, i1));
            } else {
                apply_chunk(&mut rows, &stored[0], &stored[1]);
            }
        }
        #[cfg(not(feature = "multicore"))]
        apply_chunk(&mut rows, &stored[0], &stored[1]);
    } else {
        for (row, weight) in rows.iter_mut().enumerate() {
            let mut ps = ProductSum::default();
            for (fold, &alpha) in fold_weights.iter().enumerate() {
                ps.add(alpha, images.at(fold, row) + F::ONE);
            }
            *weight *= ps.sum();
        }
    }
    let cols = equality_table(column_point);
    SumClaimGf::new(shape, vec![(rows, cols)], target + F::ONE)
}

/// Fused verifier path: compute the scaled row claim directly from the integer
/// fold weights without allocating or materializing the full `row_images`
/// tables.
pub(super) fn fold_claim_from_weights(
    shape: Shape,
    powers: &Powers,
    weights: &[Vec<u128>; 2],
    point: &[F],
    branch_weight: F,
    eq_rows: Option<Vec<F>>,
    target: F,
) -> Option<SumClaimGf<'static>> {
    let (column_point, rest) = point.split_at(shape.columns_log);
    let (fold_point, row_point) = rest.split_at(FOLD_LOG);
    if weights[0].len() != shape.rows() || weights[1].len() != shape.rows() {
        return None;
    }
    let fold_weights = equality_table(fold_point);
    let alpha0 = fold_weights[0] * branch_weight;
    let alpha1 = fold_weights[1] * branch_weight;
    let alpha_sum = alpha0 + alpha1;
    let mut rows = eq_rows.unwrap_or_else(|| equality_table(row_point));
    if rows.len() != shape.rows() {
        return None;
    }
    if crate::binary_field::opt_f_enabled() {
        let apply_chunk = |dst: &mut [F], w0: &[u128], w1: &[u128]| {
            const STEP: usize = 256;
            let mut exps0 = [0u64; STEP];
            let mut exps1 = [0u64; STEP];
            let mut imgs0 = [F::ZERO; STEP];
            let mut imgs1 = [F::ZERO; STEP];
            for ((d, s0), s1) in dst
                .chunks_mut(STEP)
                .zip(w0.chunks(STEP))
                .zip(w1.chunks(STEP))
            {
                let n = d.len();
                for i in 0..n {
                    exps0[i] = u64::try_from(s0[i]).expect("fp64 row exponent");
                    exps1[i] = u64::try_from(s1[i]).expect("fp64 row exponent");
                }
                powers.word_images_batch(&exps0[..n], &mut imgs0[..n]);
                powers.word_images_batch(&exps1[..n], &mut imgs1[..n]);
                let mut i = 0;
                while i + 4 <= n {
                    let mut coeffs = [F::ZERO; 4];
                    for k in 0..4 {
                        let mut ps = ProductSum::default();
                        ps.add(alpha0, imgs0[i + k]);
                        ps.add(alpha1, imgs1[i + k]);
                        coeffs[k] = ps.sum() + alpha_sum;
                    }
                    let scaled = independent_products([d[i], d[i + 1], d[i + 2], d[i + 3]], coeffs);
                    d[i..i + 4].copy_from_slice(&scaled);
                    i += 4;
                }
                while i < n {
                    let mut ps = ProductSum::default();
                    ps.add(alpha0, imgs0[i]);
                    ps.add(alpha1, imgs1[i]);
                    d[i] *= ps.sum() + alpha_sum;
                    i += 1;
                }
            }
        };
        #[cfg(feature = "multicore")]
        if rows.len() >= 8192 && crate::multicore::current_num_threads() > 1 {
            const PAR_CHUNK: usize = 4096;
            rows.par_chunks_mut(PAR_CHUNK)
                .zip(weights[0].par_chunks(PAR_CHUNK))
                .zip(weights[1].par_chunks(PAR_CHUNK))
                .for_each(|((d, s0), s1)| apply_chunk(d, s0, s1));
        } else {
            apply_chunk(&mut rows, &weights[0], &weights[1]);
        }
        #[cfg(not(feature = "multicore"))]
        apply_chunk(&mut rows, &weights[0], &weights[1]);
    } else {
        for ((slot, &w0), &w1) in rows.iter_mut().zip(&weights[0]).zip(&weights[1]) {
            let e0 = u64::try_from(w0).expect("fp64 row exponent");
            let e1 = u64::try_from(w1).expect("fp64 row exponent");
            let [img0, img1] = powers.word_image_pair(e0, e1);
            let mut ps = ProductSum::default();
            ps.add(alpha0, img0);
            ps.add(alpha1, img1);
            *slot *= ps.sum() + alpha_sum;
        }
    }
    let cols = equality_table(column_point);
    SumClaimGf::new(shape, vec![(rows, cols)], target + F::ONE)
}

/// Sum the row exponents for each column, visiting the witness bits once for
/// all of the integer lifts.
pub(super) fn integer_folds_prefix<const N: usize>(
    witness: &Packed,
    shape: Shape,
    weights: &[Vec<u128>; N],
    columns: usize,
) -> Vec<[u128; N]> {
    let words = shape.rows() / 64;
    if columns >= 16 {
        const NIBBLE_BITS: usize = 4;
        const NIBBLES: usize = u64::BITS as usize / NIBBLE_BITS;
        const ENTRIES: usize = 1 << NIBBLE_BITS;
        // The words of a column that a task sums, for every column. One
        // worker takes them all in one task.
        let task_words = if crate::multicore::current_num_threads() == 1 {
            words.max(1)
        } else {
            64
        };
        let zero = || vec![[0; N]; columns];
        // The sixty-four rows of a word are the same for every column, so
        // their weights are summed once for each pattern of four rows.
        let sum_words = |task: usize| {
            let mut sums = zero();
            let mut tables = [[[0; N]; ENTRIES]; NIBBLES];
            for word in task * task_words..words.min((task + 1) * task_words) {
                for (nibble, table) in tables.iter_mut().enumerate() {
                    let first_row = word * u64::BITS as usize + nibble * NIBBLE_BITS;
                    for i in 0..NIBBLE_BITS {
                        let addend = weights.each_ref().map(|v| v[first_row + i]);
                        for mask in 0..1 << i {
                            table[mask | (1 << i)] =
                                core::array::from_fn(|fold| table[mask][fold] + addend[fold]);
                        }
                    }
                }
                for (column, sum) in sums.iter_mut().enumerate() {
                    let mut selected = witness.words[column * words + word];
                    for table in &tables {
                        let mask = selected as usize & (ENTRIES - 1);
                        for (sum, &addend) in sum.iter_mut().zip(&table[mask]) {
                            *sum += addend;
                        }
                        selected >>= NIBBLE_BITS;
                    }
                }
            }
            sums
        };
        return (0..words.div_ceil(task_words))
            .into_par_iter()
            .map(sum_words)
            .the_best_reduce(zero, |mut sums, other| {
                for (sum, addend) in sums.iter_mut().zip(other) {
                    for (sum, addend) in sum.iter_mut().zip(addend) {
                        *sum += addend;
                    }
                }
                sums
            });
    }
    (0..columns)
        .into_par_iter()
        .map(|column| {
            let mut sums = [0; N];
            for (word, &bits) in witness.words[column * words..][..words].iter().enumerate() {
                let offset = word * 64;
                let mut bits = bits;
                while bits != 0 {
                    let row = offset + bits.trailing_zeros() as usize;
                    for (sum, weights) in sums.iter_mut().zip(weights) {
                        *sum += weights[row];
                    }
                    bits &= bits - 1;
                }
            }
            sums
        })
        .collect()
}

const ROW_IMAGE_BITS: usize = u64::BITS as usize;
/// Table lookups per row image, joined by five products.
const ROW_POWER_WINDOWS: usize = 6;
/// The narrowest windows that cover a row exponent in `ROW_POWER_WINDOWS`
/// lookups, 11 bits, so the row tables take 172 KB.
const ROW_POWER_WINDOW: usize = ROW_IMAGE_BITS.div_ceil(ROW_POWER_WINDOWS);

/// Use wider windows for frequent row exponents and bytes for full-width
/// exponents. Build both tables directly on the heap, even on first use.
pub(super) struct Powers {
    rows: [Vec<F>; ROW_POWER_WINDOWS],
    bytes: [Vec<F>; size_of::<u128>()],
    pow2_pos: [F; 128],
    pow2_neg: [F; 128],
    neg_fp64_modulus: F,
}

pub(super) static POWERS: LazyLock<Powers> = LazyLock::new(|| {
    let rows = power_tables(ROW_IMAGE_BITS, ROW_POWER_WINDOW);
    let bytes = power_tables(u128::BITS as usize, u8::BITS as usize);
    let mut pos = F::from_bits(2);
    let mut neg = pos.inverse();
    let mut pow2_pos = [F::ZERO; 128];
    let mut pow2_neg = [F::ZERO; 128];
    for j in 0..128 {
        pow2_pos[j] = pos;
        pow2_neg[j] = neg;
        pos = pos.square();
        neg = neg.square();
    }
    let mut powers = Powers {
        rows,
        bytes,
        pow2_pos,
        pow2_neg,
        neg_fp64_modulus: F::ONE,
    };
    powers.neg_fp64_modulus = powers.at(u128::MAX - u128::from(crate::fp64_field::MODULUS));
    powers
});

fn power_tables<const N: usize>(bits: usize, window_bits: usize) -> [Vec<F>; N] {
    // X generates the multiplicative group of this polynomial field.
    // The test below checks all nine prime factors of its order.
    let mut base = F::from_bits(2);
    core::array::from_fn(|window| {
        let width = (bits - window * window_bits).min(window_bits);
        let mut value = F::ONE;
        let table = (0..1 << width)
            .map(|_| {
                let entry = value;
                value *= base;
                entry
            })
            .collect();
        base = value;
        table
    })
}

impl Powers {
    pub(super) fn word_image(&self, exponent: u64) -> F {
        let mask = (1 << ROW_POWER_WINDOW) - 1;
        let [a, b, c, d, e, f]: [F; ROW_POWER_WINDOWS] = core::array::from_fn(|i| {
            self.rows[i][((exponent >> (ROW_POWER_WINDOW * i)) & mask) as usize]
        });
        ((a * b) * (c * d)) * (e * f)
    }

    #[inline]
    pub(super) fn word_image_pair(&self, e0: u64, e1: u64) -> [F; 2] {
        let mask = (1 << ROW_POWER_WINDOW) - 1;
        let [a0, b0, c0, d0, g0, h0]: [F; ROW_POWER_WINDOWS] = core::array::from_fn(|i| {
            self.rows[i][((e0 >> (ROW_POWER_WINDOW * i)) & mask) as usize]
        });
        let [a1, b1, c1, d1, g1, h1]: [F; ROW_POWER_WINDOWS] = core::array::from_fn(|i| {
            self.rows[i][((e1 >> (ROW_POWER_WINDOW * i)) & mask) as usize]
        });
        let [ab0, cd0, gh0, ab1, cd1, gh1] =
            independent_products([a0, c0, g0, a1, c1, g1], [b0, d0, h0, b1, d1, h1]);
        let [abcd0, abcd1] = independent_products([ab0, ab1], [cd0, cd1]);
        independent_products([abcd0, abcd1], [gh0, gh1])
    }

    pub(super) fn word_images_batch(&self, exponents: &[u64], out: &mut [F]) {
        crate::binary_field::word_images_batch(&self.rows, exponents, out);
    }

    #[inline(always)]
    pub(super) fn pow2_pos(&self, bit: usize) -> F {
        self.pow2_pos[bit]
    }

    #[inline(always)]
    pub(super) fn pow2_neg(&self, bit: usize) -> F {
        self.pow2_neg[bit]
    }

    #[inline(always)]
    pub(super) fn neg_fp64_modulus(&self) -> F {
        self.neg_fp64_modulus
    }

    pub(super) fn at(&self, exponent: u128) -> F {
        exponent
            .to_le_bytes()
            .iter()
            .zip(&self.bytes)
            .rev()
            .skip_while(|(byte, _)| **byte == 0)
            .fold(F::ONE, |total, (&byte, table)| total * table[byte as usize])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integer_image_generator() {
        let generator = F::from_bits(2);
        let powers = &*POWERS;
        for prime in [3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721] {
            let x = u128::MAX / prime;
            assert_ne!(generator.pow(x), F::ONE);
            assert_eq!(powers.at(x), generator.pow(x));
        }
        for exponent in [0, 1, 1 << ROW_POWER_WINDOW, u64::MAX] {
            assert_eq!(powers.word_image(exponent), generator.pow(exponent.into()));
        }
        assert_eq!(
            powers.word_image_pair(1 << ROW_POWER_WINDOW, u64::MAX),
            [
                powers.word_image(1 << ROW_POWER_WINDOW),
                powers.word_image(u64::MAX)
            ]
        );
        assert_eq!(powers.at(0), F::ONE);
        assert_eq!(powers.at(u128::MAX), F::ONE);
        for j in 0..128 {
            assert_eq!(powers.pow2_pos(j), powers.at(1u128 << j));
            assert_eq!(powers.pow2_neg(j), powers.at(u128::MAX - (1u128 << j)));
        }
        assert_eq!(
            powers.neg_fp64_modulus(),
            powers.at(u128::MAX - u128::from(crate::fp64_field::MODULUS))
        );
    }

    #[test]
    fn fused_verifier_row_claim_matches_stored_images() {
        let shape = Shape::new(8, 2).unwrap();
        let powers = &*POWERS;
        let weights: [Vec<u128>; 2] = [
            (0..shape.rows())
                .map(|i| ((i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)) as u128)
                .collect(),
            (0..shape.rows())
                .map(|i| ((i as u64 + 2).wrapping_mul(0xbf58_476d_1ce4_e5b9)) as u128)
                .collect(),
        ];
        let point: Vec<_> = (0..shape.log_bits() + FOLD_LOG)
            .map(|i| F::from_bits((i as u128 + 3).wrapping_mul(0x94d0_49bb_1331_11eb)))
            .collect();
        let branch_weight = F::from_bits(0xdead_beef_cafe);
        let target = F::from_bits(0x1234_5678);
        let stored = row_images(powers, &weights);
        let from_images = fold_claim_from_images(
            shape,
            Images::Stored(&stored),
            &point,
            branch_weight,
            None,
            target,
        )
        .unwrap();
        let (_, row_point) = point.split_at(shape.columns_log + FOLD_LOG);
        let from_weights = fold_claim_from_weights(
            shape,
            powers,
            &weights,
            &point,
            branch_weight,
            Some(equality_table(row_point)),
            target,
        )
        .unwrap();
        assert_eq!(from_weights.terms, from_images.terms);
        assert_eq!(from_weights.target, from_images.target);
    }
}
