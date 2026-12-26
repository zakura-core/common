//! Add the contiguous field elements of a selected witness-byte bucket.

#![allow(unsafe_code)]

use super::execute::Components;
use crate::binary_field::F128 as F;

pub(crate) const BYTE_LANES: usize = u8::BITS as usize;
pub(crate) const BYTE_PATTERNS: usize = 1 << BYTE_LANES;

/// The kernel choice for both parts of the packed projection.
#[derive(Clone, Copy)]
pub(crate) struct Buckets {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    avx512: bool,
}

impl Buckets {
    pub(crate) fn new(prefer_wide: bool) -> Self {
        #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
        let _ = prefer_wide;
        Self {
            #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
            avx512: prefer_wide
                && std::is_x86_feature_detected!("avx512f")
                && std::is_x86_feature_detected!("avx2"),
        }
    }

    #[inline]
    pub(crate) fn column(
        self,
        buckets: &mut [[F; BYTE_LANES]],
        words: &[u64],
        weights: &[[F; BYTE_LANES]],
    ) {
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        if self.avx512 {
            // SAFETY: the kernel choice checks both target features.
            return unsafe { avx512::column(buckets, words, weights) };
        }
        column(buckets, words, weights, |sums, weights| {
            for (sum, &weight) in sums.iter_mut().zip(weights) {
                *sum += weight;
            }
        });
    }

    #[inline]
    pub(super) fn shared<const N: usize>(
        self,
        buckets: &mut [[Components<N>; BYTE_PATTERNS]],
        first: usize,
        components: &[Components<N>],
        witness: &impl Fn(usize) -> u8,
    ) {
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        if self.avx512 {
            // SAFETY: the kernel choice checks both target features.
            return unsafe { avx512::shared(buckets, first, components, witness) };
        }
        shared(buckets, first, components, witness, |sum, component| {
            *sum += *component;
        });
    }
}

#[inline(always)]
fn column(
    buckets: &mut [[F; BYTE_LANES]],
    words: &[u64],
    weights: &[[F; BYTE_LANES]],
    add: impl Fn(&mut [F; BYTE_LANES], &[F; BYTE_LANES]),
) {
    let bytes = words.iter().flat_map(|word| word.to_le_bytes());
    for (byte, weights) in bytes.zip(weights) {
        add(&mut buckets[usize::from(byte)], weights);
    }
}

#[inline(always)]
fn shared<const N: usize>(
    buckets: &mut [[Components<N>; BYTE_PATTERNS]],
    first: usize,
    components: &[Components<N>],
    witness: &impl Fn(usize) -> u8,
    add: impl Fn(&mut Components<N>, &Components<N>),
) {
    let bytes = buckets.len();
    for (slot, component) in components.iter().enumerate() {
        let start = first + slot * bytes;
        for (i, bucket) in buckets.iter_mut().enumerate() {
            add(&mut bucket[usize::from(witness(start + i))], component);
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod avx512 {
    use core::arch::x86_64::{
        _mm256_loadu_si256, _mm256_storeu_si256, _mm256_xor_si256, _mm512_loadu_si512,
        _mm512_storeu_si512, _mm512_xor_si512,
    };

    use super::{BYTE_LANES, BYTE_PATTERNS, Components, F};

    // A field element wraps one u128, and every bit pattern is valid.
    const _: () = assert!(size_of::<F>() == size_of::<u128>());
    const ZMM_FIELDS: usize = size_of::<core::arch::x86_64::__m512i>() / size_of::<F>();
    const YMM_FIELDS: usize = size_of::<core::arch::x86_64::__m256i>() / size_of::<F>();

    #[target_feature(enable = "avx512f,avx2")]
    #[inline(never)]
    pub(super) unsafe fn column(
        buckets: &mut [[F; BYTE_LANES]],
        words: &[u64],
        weights: &[[F; BYTE_LANES]],
    ) {
        // SAFETY: this whole loop enables the features of `add`.
        super::column(buckets, words, weights, |out, input| unsafe {
            add(out, input);
        });
    }

    #[target_feature(enable = "avx512f,avx2")]
    #[inline(never)]
    pub(super) unsafe fn shared<const N: usize>(
        buckets: &mut [[Components<N>; BYTE_PATTERNS]],
        first: usize,
        components: &[Components<N>],
        witness: &impl Fn(usize) -> u8,
    ) {
        // SAFETY: this whole loop enables the features of `add`.
        super::shared(buckets, first, components, witness, |out, input| unsafe {
            add(&mut out.0, &input.0);
        });
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx2")]
    unsafe fn add<const N: usize>(out: &mut [F; N], input: &[F; N]) {
        let dst = out.as_mut_ptr();
        let src = input.as_ptr();
        let wide = N / ZMM_FIELDS * ZMM_FIELDS;
        for at in (0..wide).step_by(ZMM_FIELDS) {
            // SAFETY: each unaligned load covers four complete elements.
            unsafe {
                let dst = dst.add(at).cast();
                let src = src.add(at).cast();
                _mm512_storeu_si512(
                    dst,
                    _mm512_xor_si512(_mm512_loadu_si512(dst), _mm512_loadu_si512(src)),
                );
            }
        }
        if N - wide >= YMM_FIELDS {
            // SAFETY: at least two elements remain after the wide chunks.
            unsafe {
                let dst = dst.add(wide).cast();
                let src = src.add(wide).cast();
                _mm256_storeu_si256(
                    dst,
                    _mm256_xor_si256(_mm256_loadu_si256(dst), _mm256_loadu_si256(src)),
                );
            }
        }
        if !N.is_multiple_of(YMM_FIELDS) {
            out[N - 1] += input[N - 1];
        }
    }
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;

    fn weights<const N: usize>(i: usize) -> [F; N] {
        core::array::from_fn(|j| {
            F::from_bits((((i + j) as u128) << 72) ^ (((i + 1) * (j + 1)) as u128))
        })
    }

    #[test]
    fn wide_buckets_match_for_every_byte() {
        let wide = Buckets::new(true);
        if !wide.avx512 {
            return;
        }
        let portable = Buckets::new(false);
        let words: Vec<_> = (u8::MIN..=u8::MAX)
            .map(|byte| u64::from_le_bytes([byte; BYTE_LANES]))
            .collect();
        let components: Vec<_> = (0..words.len() * BYTE_LANES)
            .map(weights::<BYTE_LANES>)
            .collect();
        let mut expected = vec![[F::ZERO; BYTE_LANES]; BYTE_PATTERNS];
        let mut actual = expected.clone();
        portable.column(&mut expected, &words, &components);
        wide.column(&mut actual, &words, &components);
        assert_eq!(actual, expected);
        shared_buckets::<3>(portable, wide);
        shared_buckets::<7>(portable, wide);
    }

    fn shared_buckets<const N: usize>(portable: Buckets, wide: Buckets) {
        let components: Vec<_> = (0..BYTE_PATTERNS * 2)
            .map(|i| Components(weights::<N>(i)))
            .collect();
        let witness = |i: usize| (i / 2) as u8 ^ if i.is_multiple_of(2) { 0 } else { u8::MAX };
        let mut expected = vec![[Components([F::ZERO; N]); BYTE_PATTERNS]; 2];
        let mut actual = expected.clone();
        portable.shared(&mut expected, 0, &components, &witness);
        wide.shared(&mut actual, 0, &components, &witness);
        for (actual, expected) in actual.iter().flatten().zip(expected.iter().flatten()) {
            assert_eq!(actual.0, expected.0);
        }
    }
}
