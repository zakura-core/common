//! The fp64 field with modulus `2^64 - 59` and its quadratic extension.

use core::ops::{Add, Mul, Sub};

use super::transcript::Blake2sTranscript;

pub(crate) const MODULUS: u64 = u64::MAX - 58;
const RADIX_RESIDUE: u64 = MODULUS.wrapping_neg();

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Fq(u64);

impl Fq {
    pub(crate) const ZERO: Self = Self(0);
    pub(crate) const ONE: Self = Self(1);

    pub(crate) fn from_integer(value: u128) -> Self {
        // 2^64 is 59 modulo q.
        Self::reduce_folded(u128::from(value as u64) + u128::from(RADIX_RESIDUE) * (value >> 64))
    }

    /// The high part of an already folded product sum is at most 179.
    #[inline]
    fn reduce_folded(value: u128) -> Self {
        let (sum, carry) = (value as u64).overflowing_add((value >> 64) as u64 * RADIX_RESIDUE);
        Self(if carry || sum >= MODULUS {
            sum.wrapping_sub(MODULUS)
        } else {
            sum
        })
    }

    /// Reduce two unreduced products together, doubling the second for
    /// the real coordinate in the basis with u² = 2.
    #[inline]
    fn sum_products<const SHIFT: u32>(a: u128, b: u128) -> Self {
        let low = u128::from(a as u64) + (u128::from(b as u64) << SHIFT);
        let high = (a >> 64) + ((b >> 64) << SHIFT);
        Self::reduce_folded(low + u128::from(RADIX_RESIDUE) * high)
    }

    /// Multiply by `2^shift` modulo `MODULUS` for `shift <= 64`.
    #[inline]
    pub(crate) fn scale_pow2(self, shift: u32) -> Self {
        debug_assert!(shift <= u64::BITS);
        if shift == u64::BITS {
            return Self::from_integer(u128::from(self.0) * u128::from(RADIX_RESIDUE));
        }
        let shifted = u128::from(self.0) << shift;
        Self::reduce_folded(
            u128::from(shifted as u64) + u128::from(RADIX_RESIDUE) * (shifted >> 64),
        )
    }

    fn from_canonical(value: u64) -> Option<Self> {
        (value < MODULUS).then_some(Self(value))
    }
}

impl Add for Fq {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        let (sum, carry) = self.0.overflowing_add(rhs.0);
        Self(if carry || sum >= MODULUS {
            sum.wrapping_sub(MODULUS)
        } else {
            sum
        })
    }
}

impl Sub for Fq {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        let (difference, borrow) = self.0.overflowing_sub(rhs.0);
        Self(if borrow {
            difference.wrapping_add(MODULUS)
        } else {
            difference
        })
    }
}

impl Mul for Fq {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        Self::from_integer(u128::from(self.0) * u128::from(rhs.0))
    }
}

/// Coordinates in the basis \(1,u\), where \(u^2=2\).
///
/// The prime is 5 modulo 8, so 2 is a quadratic nonresidue.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Fq2([Fq; 2]);

impl Fq2 {
    pub(crate) const ZERO: Self = Self([Fq::ZERO; 2]);
    pub(crate) const ONE: Self = Self([Fq::ONE, Fq::ZERO]);

    pub(crate) fn from_coordinates(coordinates: [u128; 2]) -> Self {
        Self(coordinates.map(Fq::from_integer))
    }

    pub(crate) fn coordinates(self) -> [u128; 2] {
        self.0.map(|value| u128::from(value.0))
    }

    pub(crate) fn scale(self, by: u128) -> Self {
        let by = Fq::from_integer(by);
        Self(self.0.map(|coordinate| coordinate * by))
    }

    /// Multiply by `2^shift` for `shift <= 64`.
    #[inline]
    pub(crate) fn scale_pow2(self, shift: u32) -> Self {
        Self(self.0.map(|coordinate| coordinate.scale_pow2(shift)))
    }

    /// Reduce `[(lo0 + (hi0 << 32)), (lo1 + (hi1 << 32))]` directly from
    /// 64-bit lane sums produced by 32x32->64 widening multiply-accumulate.
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    #[inline]
    pub(crate) fn from_shifted_u64s(lo0: u64, hi0: u64, lo1: u64, hi1: u64) -> Self {
        Self([
            Fq::from_integer(u128::from(lo0) + (u128::from(hi0) << 32)),
            Fq::from_integer(u128::from(lo1) + (u128::from(hi1) << 32)),
        ])
    }

    pub(crate) fn double(self) -> Self {
        self + self
    }

    /// Add `value * 2^shift` to a sum that [`Self::from_coordinates`] reduces.
    /// The shift is below 64. Each term adds less than 2^70 to a coordinate.
    #[inline]
    pub(crate) fn add_shifted(sum: &mut [u128; 2], value: Self, shift: u32) {
        debug_assert!(shift < u64::BITS);
        for (sum, coordinate) in sum.iter_mut().zip(value.0) {
            let shifted = u128::from(coordinate.0) << shift;
            // 2^64 is 59 modulo q.
            *sum += u128::from(shifted as u64) + u128::from(RADIX_RESIDUE) * (shifted >> 64);
        }
    }

    pub(crate) fn to_bytes(self) -> [u8; 16] {
        let mut bytes = [0; 16];
        let (a, b) = bytes.split_at_mut(8);
        a.copy_from_slice(&self.0[0].0.to_le_bytes());
        b.copy_from_slice(&self.0[1].0.to_le_bytes());
        bytes
    }

    pub(crate) fn from_bytes(bytes: &[u8; 16]) -> Option<Self> {
        let coordinates = bytes.as_chunks::<8>().0;
        Some(Self([
            Fq::from_canonical(u64::from_le_bytes(coordinates[0]))?,
            Fq::from_canonical(u64::from_le_bytes(coordinates[1]))?,
        ]))
    }

    pub(crate) fn sample(transcript: &mut Blake2sTranscript) -> Self {
        loop {
            let mut candidate = [0; 16];
            transcript.fill_sampling_bytes(&mut candidate);
            if let Some(value) = Self::from_bytes(&candidate) {
                return value;
            }
        }
    }
}

impl From<Fq> for Fq2 {
    fn from(value: Fq) -> Self {
        Self([value, Fq::ZERO])
    }
}

impl Add for Fq2 {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        let [a, b] = self.0;
        let [c, d] = rhs.0;
        Self([a + c, b + d])
    }
}

impl Sub for Fq2 {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        let [a, b] = self.0;
        let [c, d] = rhs.0;
        Self([a - c, b - d])
    }
}

impl Mul for Fq2 {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        let [a, b] = self.0.map(|value| u128::from(value.0));
        let [c, d] = rhs.0.map(|value| u128::from(value.0));
        Self([
            Fq::sum_products::<1>(a * c, b * d),
            Fq::sum_products::<0>(a * d, b * c),
        ])
    }
}

/// A sum of products of [`Fq2`] elements that is reduced once.
///
/// Each coordinate keeps the low and the high halves of its products apart,
/// so a sum holds 2^60 products.
#[derive(Clone, Copy, Default)]
pub(crate) struct Fq2Products([[u128; 2]; 2]);

impl Fq2Products {
    #[inline]
    pub(crate) fn add(&mut self, a: Fq2, b: Fq2) {
        let [a, b] = [a, b].map(|value| value.0.map(|coordinate| u128::from(coordinate.0)));
        let [real, imaginary] = &mut self.0;
        // u² = 2, so the product of the second coordinates counts twice.
        for (product, times) in [(a[0] * b[0], 1), (a[1] * b[1], 2)] {
            real[0] += u128::from(product as u64) * times;
            real[1] += (product >> 64) * times;
        }
        for product in [a[0] * b[1], a[1] * b[0]] {
            imaginary[0] += u128::from(product as u64);
            imaginary[1] += product >> 64;
        }
    }

    /// Add `a` times the integer `by`.
    #[inline]
    pub(crate) fn add_scaled(&mut self, a: Fq2, by: u64) {
        for (sum, coordinate) in self.0.iter_mut().zip(a.0) {
            let product = u128::from(coordinate.0) * u128::from(by);
            sum[0] += u128::from(product as u64);
            sum[1] += product >> 64;
        }
    }

    /// Add a pair of integer coordinates before reducing the sum.
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        feature = "experimental-field",
        feature = "benchmark-aligned-fp64"
    ))]
    #[inline]
    pub(crate) fn add_unreduced(&mut self, coordinates: [u128; 2]) {
        for (sum, coordinate) in self.0.iter_mut().zip(coordinates) {
            sum[0] += u128::from(coordinate as u64);
            sum[1] += coordinate >> u64::BITS;
        }
    }

    #[inline]
    pub(crate) fn sum(self) -> Fq2 {
        Fq2(self.0.map(|[low, high]| {
            // The halves are below 2^124, and 2^64 is 59 modulo q.
            let high = Fq::from_integer(high);
            Fq::from_integer(low + u128::from(RADIX_RESIDUE) * u128::from(high.0))
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deferred_sums_match_reduced_arithmetic() {
        let edge = [0, 1, MODULUS / 2, MODULUS - 1];
        let mut values = Vec::new();
        for a in edge {
            for b in edge {
                values.push(Fq2([Fq(a), Fq(b)]));
            }
        }
        let mut products = Fq2Products::default();
        let mut expected = Fq2::ZERO;
        // Many of the largest products, so the halves grow past 64 bits.
        for round in 0..300 {
            for (i, &a) in values.iter().enumerate() {
                let b = values[(i * 7 + round) % values.len()];
                products.add(a, b);
                expected = expected + a * b;
            }
        }
        assert_eq!(products.sum(), expected);
        assert_eq!(Fq2Products::default().sum(), Fq2::ZERO);

        let mut scaled = Fq2Products::default();
        let mut expected = Fq2::ZERO;
        for round in 0..300u64 {
            for &a in &values {
                let by = [0, 1, round, u64::MAX][(round % 4) as usize];
                scaled.add_scaled(a, by);
                expected = expected + a.scale(u128::from(by));
            }
        }
        assert_eq!(scaled.sum(), expected);

        for shift in [0, 1, 31, 32, 63] {
            let mut sum = [0u128; 2];
            let mut expected = Fq2::ZERO;
            for _ in 0..40 {
                for &value in &values {
                    Fq2::add_shifted(&mut sum, value, shift);
                    expected = expected + value.scale(1 << shift);
                }
            }
            assert_eq!(Fq2::from_coordinates(sum), expected, "shift {shift}");
        }
    }

    #[test]
    fn base_field_matches_integer_modular_arithmetic() {
        let q = u128::from(MODULUS);
        let values = [0, 1, 2, q / 2, q - 2, q - 1];
        for a in values {
            for b in values {
                let lhs = Fq::from_integer(a);
                let rhs = Fq::from_integer(b);
                assert_eq!(u128::from((lhs + rhs).0), (a + b) % q);
                assert_eq!(u128::from((lhs - rhs).0), (a + q - b) % q);
                assert_eq!(u128::from((lhs * rhs).0), a * b % q);
            }
        }
        assert_eq!(u128::from(Fq::from_integer(u128::MAX).0), u128::MAX % q);
    }

    #[test]
    fn extension_uses_the_quadratic_basis_and_canonical_encoding() {
        let u = Fq2::from_coordinates([0, 1]);
        assert_eq!(u * u, Fq2::from_coordinates([2, 0]));
        // Euler's criterion certifies irreducibility of X^2 - 2.
        let mut base = Fq(2);
        let mut power = Fq::ONE;
        let mut exponent = (MODULUS - 1) / 2;
        while exponent != 0 {
            if exponent & 1 != 0 {
                power = power * base;
            }
            base = base * base;
            exponent >>= 1;
        }
        assert_eq!(power, Fq(MODULUS - 1));

        let value = Fq2::from_coordinates([3, 5]);
        assert_eq!(
            (value * Fq2::from_coordinates([7, 11])).coordinates(),
            [131, 68],
        );
        assert_eq!(Fq2::from_bytes(&value.to_bytes()), Some(value));
        for coordinate in [0, 8] {
            let mut invalid = value.to_bytes();
            invalid[coordinate..coordinate + 8].copy_from_slice(&MODULUS.to_le_bytes());
            assert_eq!(Fq2::from_bytes(&invalid), None);
        }
        let mut prover = Blake2sTranscript::with_domain("Halo2 fp64 field test");
        let mut verifier = Blake2sTranscript::with_domain("Halo2 fp64 field test");
        for _ in 0..32 {
            let sampled = Fq2::sample(&mut prover);
            assert_eq!(Fq2::sample(&mut verifier), sampled);
            assert_eq!(Fq2::from_bytes(&sampled.to_bytes()), Some(sampled));
        }
    }

    #[test]
    fn extension_product_matches_separate_coordinate_reductions() {
        let values = [Fq::ZERO, Fq::ONE, Fq(MODULUS / 2), Fq(MODULUS - 1)];
        for a in values {
            for b in values {
                for c in values {
                    for d in values {
                        let bd = b * d;
                        assert_eq!(
                            Fq2([a, b]) * Fq2([c, d]),
                            Fq2([a * c + bd + bd, a * d + b * c])
                        );
                    }
                }
            }
        }
    }
}
