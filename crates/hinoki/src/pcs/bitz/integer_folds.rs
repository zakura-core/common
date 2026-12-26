//! Integer row folds and their product encoding in the binary field.

use crate::LazyLock;
use alloc::{vec, vec::Vec};

use super::super::gkr::Images;
use super::super::{F, FOLD_LOG, Packed, Shape, SumClaimGf, equality_table};
use crate::fp64_field::Fq2;
use crate::multicore::prelude::*;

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
        rows.into_par_iter()
            .map(|&value| powers.word_image(u64::try_from(value).expect("fp64 row exponent")))
            .collect()
    })
}

/// Fused verifier `row_images` + `row_claim` + `branches[0]` scaling: avoids
/// allocating the 2 MiB `stored` table, reuses the caller's `row_eq` table,
/// parallelizes across L1-hot chunks, and fuses both fold terms into one
/// VPCLMULQDQ reduction.
pub(super) fn fused_row_claim_with_rows(
    shape: Shape,
    powers: &Powers,
    weights: super::RowWeights<'_>,
    point: &[F],
    mut rows: Vec<F>,
    target: F,
    scale: F,
) -> Option<SumClaimGf<'static>> {
    let (column_point, rest) = point.split_at(shape.columns_log);
    let (fold_point, _) = rest.split_at(FOLD_LOG);
    let fold_weights = equality_table(fold_point);
    let alpha0 = fold_weights[0] * scale;
    let alpha1 = fold_weights[1] * scale;
    const CHUNK: usize = 256;
    let process_chunk = |base: usize, out_chunk: &mut [F]| {
        let len = out_chunk.len();
        let start = base * CHUNK;
        let mut img0 = [F::ZERO; CHUNK];
        let mut img1 = [F::ZERO; CHUNK];
        match weights {
            super::RowWeights::U128(w) => {
                let mut exps0 = [0u64; CHUNK];
                let mut exps1 = [0u64; CHUNK];
                for i in 0..len {
                    exps0[i] = u64::try_from(w[0][start + i]).expect("fp64 row exponent");
                    exps1[i] = u64::try_from(w[1][start + i]).expect("fp64 row exponent");
                }
                powers.word_images_batch(&exps0[..len], &mut img0[..len]);
                powers.word_images_batch(&exps1[..len], &mut img1[..len]);
            }
            super::RowWeights::U64(w) => {
                powers.word_images_batch(&w[0][start..start + len], &mut img0[..len]);
                powers.word_images_batch(&w[1][start..start + len], &mut img1[..len]);
            }
        }
        crate::binary_field::fused_row_scale(out_chunk, &img0[..len], &img1[..len], alpha0, alpha1);
    };
    #[cfg(feature = "multicore")]
    if cfg!(feature = "experimental-circuit")
        && rows.len() >= 1024
        && crate::multicore::current_num_threads() > 1
    {
        rows.par_chunks_mut(CHUNK)
            .enumerate()
            .for_each(|(base, out_chunk)| process_chunk(base, out_chunk));
    } else {
        for (base, out_chunk) in rows.chunks_mut(CHUNK).enumerate() {
            process_chunk(base, out_chunk);
        }
    }
    #[cfg(not(feature = "multicore"))]
    for (base, out_chunk) in rows.chunks_mut(CHUNK).enumerate() {
        process_chunk(base, out_chunk);
    }
    let cols = equality_table(column_point);
    SumClaimGf::new(shape, vec![(rows, cols)], target + F::ONE)
}

pub(super) fn row_images_u64<const N: usize>(
    powers: &Powers,
    weights: &[Vec<u64>; N],
) -> [Vec<F>; N] {
    if crate::binary_field::opt_f_enabled() {
        return weights.each_ref().map(|rows| {
            let mut out = vec![F::ZERO; rows.len()];
            const CHUNK: usize = 512;
            #[cfg(feature = "multicore")]
            let iter = rows.par_chunks(CHUNK).zip(out.par_chunks_mut(CHUNK));
            #[cfg(not(feature = "multicore"))]
            let iter = rows.chunks(CHUNK).zip(out.chunks_mut(CHUNK));
            iter.for_each(|(src, dst)| {
                powers.word_images_batch(src, dst);
            });
            out
        });
    }
    weights.each_ref().map(|rows| {
        rows.into_par_iter()
            .map(|&value| powers.word_image(value))
            .collect()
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

pub(super) fn row_claim(
    shape: Shape,
    images: Images<'_>,
    point: &[F],
    target: F,
) -> Option<SumClaimGf<'static>> {
    // The terminal leaf is 1 + (g^u - 1) b. The same bit appears in both
    // folds, so the fold coordinates join the public row weights.
    let (column_point, rest) = point.split_at(shape.columns_log);
    let (fold_point, row_point) = rest.split_at(FOLD_LOG);
    let fold_weights = equality_table(fold_point);
    let row_eq = equality_table(row_point);
    #[cfg(feature = "multicore")]
    let rows = if row_eq.len() >= 4096
        && cfg!(feature = "experimental-circuit")
        && crate::multicore::current_num_threads() > 1
    {
        let min_len = row_eq.len().div_ceil(12).max(2048);
        row_eq
            .into_par_iter()
            .enumerate()
            .with_min_len(min_len)
            .map(|(row, weight)| {
                let coefficient = fold_weights
                    .iter()
                    .enumerate()
                    .take(images.len())
                    .fold(F::ZERO, |sum, (fold, &alpha)| {
                        sum + alpha * (images.at(fold, row) + F::ONE)
                    });
                weight * coefficient
            })
            .collect()
    } else {
        row_eq
            .into_iter()
            .enumerate()
            .map(|(row, weight)| {
                let coefficient = fold_weights
                    .iter()
                    .enumerate()
                    .take(images.len())
                    .fold(F::ZERO, |sum, (fold, &alpha)| {
                        sum + alpha * (images.at(fold, row) + F::ONE)
                    });
                weight * coefficient
            })
            .collect()
    };
    #[cfg(not(feature = "multicore"))]
    let rows = row_eq
        .into_iter()
        .enumerate()
        .map(|(row, weight)| {
            let coefficient = fold_weights
                .iter()
                .enumerate()
                .take(images.len())
                .fold(F::ZERO, |sum, (fold, &alpha)| {
                    sum + alpha * (images.at(fold, row) + F::ONE)
                });
            weight * coefficient
        })
        .collect();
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
    #[cfg(feature = "multicore")]
    if columns >= 16
        && words >= 64
        && cfg!(feature = "experimental-circuit")
        && crate::multicore::current_num_threads() > 1
    {
        const NIBBLE_BITS: usize = 4;
        const NIBBLES: usize = u64::BITS as usize / NIBBLE_BITS;
        const ENTRIES: usize = 1 << NIBBLE_BITS;
        let word_chunk = words.div_ceil(12).max(32);
        return (0..words.div_ceil(word_chunk))
            .into_par_iter()
            .fold(
                || (vec![[0u128; N]; columns], [[[0u128; N]; ENTRIES]; NIBBLES]),
                |(mut sums, mut tables), chunk_idx| {
                    let start = chunk_idx * word_chunk;
                    let end = (start + word_chunk).min(words);
                    for word in start..end {
                        for (nibble, table) in tables.iter_mut().enumerate() {
                            table[0] = [0; N];
                            let first_row = word * u64::BITS as usize + nibble * NIBBLE_BITS;
                            for i in 0..NIBBLE_BITS {
                                let addend = weights.each_ref().map(|v| v[first_row + i]);
                                for mask in 0..1 << i {
                                    table[mask | (1 << i)] = std::array::from_fn(|fold| {
                                        table[mask][fold] + addend[fold]
                                    });
                                }
                            }
                        }
                        for (column, sum) in sums.iter_mut().enumerate() {
                            let mut selected = witness.words[column * words + word];
                            for table in &tables {
                                let mask = selected as usize & (ENTRIES - 1);
                                for (s, &addend) in sum.iter_mut().zip(&table[mask]) {
                                    *s += addend;
                                }
                                selected >>= NIBBLE_BITS;
                            }
                        }
                    }
                    (sums, tables)
                },
            )
            .map(|(sums, _)| sums)
            .reduce(
                || vec![[0u128; N]; columns],
                |mut a, b| {
                    for (x, y) in a.iter_mut().zip(b) {
                        for (xi, yi) in x.iter_mut().zip(y) {
                            *xi += yi;
                        }
                    }
                    a
                },
            );
    }
    if crate::multicore::current_num_threads() == 1 && columns >= 16 {
        const NIBBLE_BITS: usize = 4;
        const NIBBLES: usize = u64::BITS as usize / NIBBLE_BITS;
        const ENTRIES: usize = 1 << NIBBLE_BITS;
        let mut sums = vec![[0; N]; columns];
        let mut tables = [[[0; N]; ENTRIES]; NIBBLES];
        for word in 0..words {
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
        return sums;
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

pub(super) fn integer_folds_prefix_u64<const N: usize>(
    witness: &Packed,
    shape: Shape,
    weights: &[Vec<u64>; N],
    columns: usize,
) -> Vec<[u128; N]> {
    let words = shape.rows() / 64;
    #[cfg(feature = "multicore")]
    if columns >= 16
        && words >= 64
        && cfg!(feature = "experimental-circuit")
        && crate::multicore::current_num_threads() > 1
    {
        const NIBBLE_BITS: usize = 4;
        const NIBBLES: usize = u64::BITS as usize / NIBBLE_BITS;
        const ENTRIES: usize = 1 << NIBBLE_BITS;
        let word_chunk = words.div_ceil(12).max(32);
        return (0..words.div_ceil(word_chunk))
            .into_par_iter()
            .fold(
                || (vec![[0u128; N]; columns], [[[0u128; N]; ENTRIES]; NIBBLES]),
                |(mut sums, mut tables), chunk_idx| {
                    let start = chunk_idx * word_chunk;
                    let end = (start + word_chunk).min(words);
                    for word in start..end {
                        for (nibble, table) in tables.iter_mut().enumerate() {
                            table[0] = [0; N];
                            let first_row = word * u64::BITS as usize + nibble * NIBBLE_BITS;
                            for i in 0..NIBBLE_BITS {
                                let addend =
                                    weights.each_ref().map(|v| u128::from(v[first_row + i]));
                                for mask in 0..1 << i {
                                    table[mask | (1 << i)] = std::array::from_fn(|fold| {
                                        table[mask][fold] + addend[fold]
                                    });
                                }
                            }
                        }
                        for (column, sum) in sums.iter_mut().enumerate() {
                            let mut selected = witness.words[column * words + word];
                            for table in &tables {
                                let mask = selected as usize & (ENTRIES - 1);
                                for (s, &addend) in sum.iter_mut().zip(&table[mask]) {
                                    *s += addend;
                                }
                                selected >>= NIBBLE_BITS;
                            }
                        }
                    }
                    (sums, tables)
                },
            )
            .map(|(sums, _)| sums)
            .reduce(
                || vec![[0u128; N]; columns],
                |mut a, b| {
                    for (x, y) in a.iter_mut().zip(b) {
                        for (xi, yi) in x.iter_mut().zip(y) {
                            *xi += yi;
                        }
                    }
                    a
                },
            );
    }
    if crate::multicore::current_num_threads() == 1 && columns >= 16 {
        const NIBBLE_BITS: usize = 4;
        const NIBBLES: usize = u64::BITS as usize / NIBBLE_BITS;
        const ENTRIES: usize = 1 << NIBBLE_BITS;
        let mut sums = vec![[0; N]; columns];
        let mut tables = [[[0; N]; ENTRIES]; NIBBLES];
        for word in 0..words {
            for (nibble, table) in tables.iter_mut().enumerate() {
                let first_row = word * u64::BITS as usize + nibble * NIBBLE_BITS;
                for i in 0..NIBBLE_BITS {
                    let addend = weights.each_ref().map(|v| u128::from(v[first_row + i]));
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
        return sums;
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
                        *sum += u128::from(weights[row]);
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
    bit_pos: [F; 128],
    bit_neg: [F; 128],
}

pub(super) static POWERS: LazyLock<Powers> = LazyLock::new(|| {
    let rows = power_tables(ROW_IMAGE_BITS, ROW_POWER_WINDOW);
    let bytes = power_tables(u128::BITS as usize, u8::BITS as usize);
    let mut bit_pos = [F::ONE; 128];
    let mut cur = F::from_bits(2);
    for entry in &mut bit_pos {
        *entry = cur;
        cur = cur.square();
    }
    let bit_neg = core::array::from_fn(|j| {
        let exponent = u128::MAX - (1u128 << j);
        exponent
            .to_le_bytes()
            .iter()
            .zip(&bytes)
            .rev()
            .skip_while(|(byte, _)| **byte == 0)
            .fold(F::ONE, |total, (&byte, table)| total * table[byte as usize])
    });
    Powers {
        rows,
        bytes,
        bit_pos,
        bit_neg,
    }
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

    pub(super) fn word_images_batch(&self, exponents: &[u64], out: &mut [F]) {
        crate::binary_field::word_images_batch(&self.rows, exponents, out);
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

    /// Precomputed image of `+(1 << bit)` (`positive = true`) or `-(1 << bit)`
    /// (`positive = false`) for `bit < 128`.
    #[inline]
    pub(super) fn bit_image(&self, bit: usize, positive: bool) -> F {
        if positive {
            self.bit_pos[bit]
        } else {
            self.bit_neg[bit]
        }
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
        for j in 0..128 {
            assert_eq!(
                powers.bit_image(j, true),
                powers.at(1u128 << j),
                "pos j={j}"
            );
            assert_eq!(
                powers.bit_image(j, false),
                powers.at(u128::MAX - (1u128 << j)),
                "neg j={j}"
            );
        }
        assert_eq!(powers.at(0), F::ONE);
        assert_eq!(powers.at(u128::MAX), F::ONE);
    }
}
