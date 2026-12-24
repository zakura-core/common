//! The binary commitment field, in the polynomial basis modulo
//! X^128 + X^7 + X^2 + X + 1. Bit i is the coefficient of X^i.

use alloc::{vec, vec::Vec};
use core::ops::{Add, AddAssign, Mul, MulAssign, Sub};

#[cfg(all(
    target_arch = "x86_64",
    target_endian = "little",
    feature = "experimental-field"
))]
use crate::binary_field_x86 as x86;

#[inline]
pub(crate) const fn opt_f_enabled() -> bool {
    cfg!(feature = "experimental-field")
}

#[cfg(all(target_arch = "x86_64", feature = "experimental-field"))]
#[inline]
fn use_opt_pclmul128() -> bool {
    is_x86_feature_detected!("pclmulqdq")
}

#[cfg(all(target_arch = "x86_64", feature = "experimental-field"))]
#[inline]
fn use_opt_vpclmul256() -> bool {
    // The 256-bit kernels also call 128-bit helpers for tails and reduction.
    use_opt_pclmul128()
        && is_x86_feature_detected!("avx2")
        && is_x86_feature_detected!("vpclmulqdq")
}

#[cfg(all(target_arch = "x86_64", feature = "experimental-field"))]
#[inline]
fn use_opt_gfni() -> bool {
    is_x86_feature_detected!("avx2") && is_x86_feature_detected!("gfni")
}

#[cfg(all(target_arch = "x86_64", feature = "experimental-field"))]
#[inline]
fn use_opt_avx2() -> bool {
    is_x86_feature_detected!("avx2")
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct F128(u128);

impl F128 {
    pub(crate) const ZERO: Self = Self(0);
    pub(crate) const ONE: Self = Self(1);

    pub(crate) const fn from_bits(value: u128) -> Self {
        Self(value)
    }

    pub(crate) const fn bits(self) -> u128 {
        self.0
    }

    pub(crate) fn to_bytes(self) -> [u8; 16] {
        self.0.to_le_bytes()
    }

    pub(crate) fn from_bytes(bytes: [u8; 16]) -> Self {
        Self(u128::from_le_bytes(bytes))
    }

    #[inline(always)]
    #[allow(dead_code)]
    pub(crate) const fn mul_by_x(self) -> Self {
        let spill = self.0 >> 127;
        Self((self.0 << 1) ^ (spill * 0x87))
    }

    pub(crate) fn pow(self, mut exponent: u128) -> Self {
        let mut base = self;
        let mut product = Self::ONE;
        while exponent != 0 {
            if exponent & 1 != 0 {
                product *= base;
            }
            base = base.square();
            exponent >>= 1;
        }
        product
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    pub(crate) fn square(self) -> Self {
        #[cfg(all(
            target_arch = "x86_64",
            target_endian = "little",
            feature = "experimental-field"
        ))]
        if use_opt_pclmul128() {
            // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
            return Self(unsafe { x86::square_128(self.0) });
        }
        // Squaring a binary polynomial has no cross term.
        let low = self.0 as u64;
        let high = (self.0 >> 64) as u64;
        let low = carryless(low, low);
        let high = carryless(high, high);
        Self(reduce(low, high))
    }

    #[allow(unsafe_code)]
    pub(crate) fn inverse(self) -> Self {
        assert_ne!(self, Self::ZERO);
        #[cfg(all(
            target_arch = "x86_64",
            target_endian = "little",
            feature = "experimental-field"
        ))]
        if use_opt_pclmul128() {
            // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
            return Self(unsafe { x86::inverse_128(self.0) });
        }
        self.pow(u128::MAX - 1)
    }

    #[inline(always)]
    pub(crate) fn xor(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}

impl Add for F128 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        self.xor(rhs)
    }
}

impl AddAssign for F128 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = self.xor(rhs);
    }
}

impl Sub for F128 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self.xor(rhs)
    }
}

impl Mul for F128 {
    type Output = Self;
    #[inline(always)]
    #[allow(unsafe_code)]
    fn mul(self, rhs: Self) -> Self {
        #[cfg(all(
            target_arch = "x86_64",
            target_endian = "little",
            feature = "experimental-field"
        ))]
        if use_opt_pclmul128() {
            // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
            return Self(unsafe { x86::mul_128(self.0, rhs.0) });
        }
        Self(product(self.0, rhs.0))
    }
}

impl MulAssign for F128 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

#[cfg(not(all(
    target_arch = "aarch64",
    target_feature = "aes",
    target_feature = "sha3",
    target_endian = "little"
)))]
#[inline(always)]
fn product_parts(left: F128, right: F128) -> [u128; 3] {
    let a = left.0 as u64;
    let b = (left.0 >> 64) as u64;
    let c = right.0 as u64;
    let d = (right.0 >> 64) as u64;
    [carryless(a, c), carryless(a ^ b, c ^ d), carryless(b, d)]
}

#[cfg(not(all(
    target_arch = "aarch64",
    target_feature = "aes",
    target_feature = "sha3",
    target_endian = "little"
)))]
#[inline(always)]
fn reduce_product([low, middle, high]: [u128; 3]) -> u128 {
    let cross = middle ^ low ^ high;
    reduce(low ^ (cross << 64), high ^ (cross >> 64))
}

// Use both NEON limbs directly for carryless multiplication. In particular,
// PMULL2 reads the upper limbs without moving them through scalar registers.
#[cfg(all(
    target_arch = "aarch64",
    target_feature = "aes",
    target_feature = "sha3",
    target_endian = "little"
))]
#[inline(always)]
#[allow(unsafe_code)]
fn product_parts(left: F128, right: F128) -> [u128; 3] {
    use core::arch::aarch64::*;
    use core::mem::transmute;

    // SAFETY: The configured target has NEON and AES/PMULL. These vector
    // types and u128 have the same size and permit every bit pattern.
    unsafe {
        let a: uint64x2_t = transmute(left.0);
        let b: uint64x2_t = transmute(right.0);
        // Swapping one operand gives both cross products directly.
        // This trades one extra PMULL for fewer lane operations.
        let swapped = vextq_u64::<1>(b, b);
        let upper_product =
            |x, y| vmull_high_p64(vreinterpretq_p64_u64(x), vreinterpretq_p64_u64(y));
        [
            vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b)),
            vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(swapped))
                ^ upper_product(a, swapped),
            upper_product(a, b),
        ]
    }
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "aes",
    target_feature = "sha3",
    target_endian = "little"
))]
#[inline(always)]
#[allow(unsafe_code)]
fn reduce_product([low, middle, high]: [u128; 3]) -> u128 {
    use core::arch::aarch64::*;
    use core::mem::transmute;

    // SAFETY: The configured target has NEON, PMULL, and EOR3, and is
    // little-endian. All transmuted bits are valid.
    unsafe {
        let low: uint64x2_t = transmute(low);
        let middle: uint64x2_t = transmute(middle);
        let high: uint64x2_t = transmute(high);
        let zero = vdupq_n_u64(0);
        // In base t = X^64 the product is low + middle*t + high*t².
        // Substitute t² = 0x87 in the upper limb of high first. Its
        // contribution joins middle before folding the remaining t².
        let polynomial = vdupq_n_u64(0x87);
        let upper: uint64x2_t = transmute(vmull_high_p64(
            vreinterpretq_p64_u64(high),
            vreinterpretq_p64_u64(polynomial),
        ));
        let mid = veorq_u64(middle, upper);
        let spill = vgetq_lane_u64::<0>(high) ^ vgetq_lane_u64::<1>(mid);
        let lower: uint64x2_t = transmute(vmull_p64(spill, 0x87));
        transmute(veor3q_u64(low, lower, vextq_u64::<1>(zero, mid)))
    }
}

/// Expose independent carryless products before the dependent reductions.
#[inline(always)]
#[allow(unsafe_code)]
pub(crate) fn independent_products<const N: usize>(a: [F128; N], b: [F128; N]) -> [F128; N] {
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if N >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        return unsafe { x86::independent_products_256::<N>(a, b) };
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        return unsafe { x86::independent_products_128::<N>(a, b) };
    }
    let parts: [[u128; 3]; N] = core::array::from_fn(|i| product_parts(a[i], b[i]));
    parts.map(|p| F128(reduce_product(p)))
}

/// Accumulate the three parts from the active multiplication backend
/// and reduce once. Each backend combines the middle term differently.
#[derive(Default)]
pub(crate) struct ProductSum([u128; 3]);

impl ProductSum {
    /// Two products share one vector XOR into each of the three accumulators.
    #[inline]
    #[allow(unsafe_code)]
    pub(crate) fn add_pairs(&mut self, a: &[F128], b: &[F128]) {
        assert_eq!(a.len(), b.len());
        #[cfg(all(
            target_arch = "x86_64",
            target_endian = "little",
            feature = "experimental-field"
        ))]
        if a.len() >= 2 && use_opt_vpclmul256() {
            // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
            unsafe {
                x86::add_pairs_256(&mut self.0, a, b);
            }
            return;
        }
        #[cfg(all(
            target_arch = "x86_64",
            target_endian = "little",
            feature = "experimental-field"
        ))]
        if use_opt_pclmul128() {
            // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
            unsafe {
                x86::add_pairs_128(&mut self.0, a, b);
            }
            return;
        }
        let (left, tail_a) = a.as_chunks::<2>();
        let (right, tail_b) = b.as_chunks::<2>();
        for (x, y) in left.iter().zip(right) {
            let p = product_parts(x[0], y[0]);
            let q = product_parts(x[1], y[1]);
            for j in 0..3 {
                self.0[j] ^= p[j] ^ q[j];
            }
        }
        if !tail_a.is_empty() {
            self.add(tail_a[0], tail_b[0]);
        }
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    pub(crate) fn add(&mut self, left: F128, right: F128) {
        #[cfg(all(
            target_arch = "x86_64",
            target_endian = "little",
            feature = "experimental-field"
        ))]
        if use_opt_pclmul128() {
            // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
            unsafe {
                x86::add_one_128(&mut self.0, left.0, right.0);
            }
            return;
        }
        for (sum, product) in self.0.iter_mut().zip(product_parts(left, right)) {
            *sum ^= product;
        }
    }

    #[inline]
    #[allow(unsafe_code)]
    pub(crate) fn sum(self) -> F128 {
        #[cfg(all(
            target_arch = "x86_64",
            target_endian = "little",
            feature = "experimental-field"
        ))]
        if use_opt_pclmul128() {
            // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
            return F128(unsafe { x86::reduce_karatsuba_128(self.0) });
        }
        F128(reduce_product(self.0))
    }

    #[inline(always)]
    #[allow(dead_code)]
    pub(crate) fn raw_mut(&mut self) -> &mut [u128; 3] {
        &mut self.0
    }
}

/// Multiply the upper half by X^7 + X^2 + X + 1. Fold the spill
/// into the lower limb before its carryless multiply.
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
#[inline(always)]
fn reduce(low: u128, high: u128) -> u128 {
    let upper = carryless((high >> 64) as u64, 0x87);
    let lower = carryless(high as u64 ^ (upper >> 64) as u64, 0x87);
    low ^ lower ^ (upper << 64)
}

#[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
/// Reduce the upper half by substituting X^128 = X^7 + X^2 + X + 1
/// twice. The first substitution leaves at most seven high bits.
#[inline(always)]
fn reduce(low: u128, high: u128) -> u128 {
    let spill = (high >> 127) ^ (high >> 126) ^ (high >> 121);
    low ^ high
        ^ (high << 1)
        ^ (high << 2)
        ^ (high << 7)
        ^ spill
        ^ (spill << 1)
        ^ (spill << 2)
        ^ (spill << 7)
}

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
#[allow(unsafe_code)]
#[inline(always)]
fn carryless(a: u64, b: u64) -> u128 {
    // SAFETY: the aes target feature includes the AArch64 PMULL instruction.
    unsafe { core::arch::aarch64::vmull_p64(a, b) }
}

#[cfg(all(
    target_arch = "x86_64",
    any(feature = "runtime-pclmul", target_feature = "pclmulqdq")
))]
#[allow(unsafe_code)]
#[cfg_attr(target_feature = "pclmulqdq", inline(always))]
#[cfg_attr(
    not(target_feature = "pclmulqdq"),
    target_feature(enable = "pclmulqdq")
)]
fn carryless_x86(a: u64, b: u64) -> u128 {
    use core::arch::x86_64::{_mm_clmulepi64_si128, _mm_cvtsi64_si128};
    // SAFETY: x86_64 provides SSE2 and pclmulqdq is enabled above.
    unsafe {
        let product =
            _mm_clmulepi64_si128::<0>(_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64));
        core::mem::transmute::<_, u128>(product)
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
use carryless_x86 as carryless;

#[cfg(all(
    target_arch = "x86_64",
    feature = "runtime-pclmul",
    not(target_feature = "pclmulqdq")
))]
#[inline]
#[allow(unsafe_code)]
fn carryless(a: u64, b: u64) -> u128 {
    if is_x86_feature_detected!("pclmulqdq") {
        // SAFETY: The CPU supports PCLMULQDQ.
        unsafe { carryless_x86(a, b) }
    } else {
        carryless_portable(a, b)
    }
}

#[cfg(any(
    test,
    not(any(
        all(target_arch = "aarch64", target_feature = "aes"),
        all(target_arch = "x86_64", target_feature = "pclmulqdq"),
        all(target_arch = "arm", not(feature = "std"))
    ))
))]
#[inline]
fn carryless_portable(a: u64, b: u64) -> u128 {
    // Separate multiplication terms by four bits so the carry bits do
    // not affect the parity of a coefficient. Removing the first nibble
    // leaves at most 15 summands in any occupied position.
    let [a0, a1, a2, a3] = core::array::from_fn(|i| u128::from(a & (0x1111_1111_1111_1110 << i)));
    let [b0, b1, b2, b3] = core::array::from_fn(|i| u128::from(b & (0x1111_1111_1111_1111 << i)));
    const LANE: u128 = 0x1111_1111_1111_1111_1111_1111_1111_1111;
    let low = (0..4).fold(0, |product, i| {
        product ^ ((u128::from(b) << i) & 0u128.wrapping_sub(u128::from((a >> i) & 1)))
    });
    low ^ (((a0 * b0) ^ (a1 * b3) ^ (a2 * b2) ^ (a3 * b1)) & LANE)
        ^ (((a0 * b1) ^ (a1 * b0) ^ (a2 * b3) ^ (a3 * b2)) & (LANE << 1))
        ^ (((a0 * b2) ^ (a1 * b1) ^ (a2 * b0) ^ (a3 * b3)) & (LANE << 2))
        ^ (((a0 * b3) ^ (a1 * b2) ^ (a2 * b1) ^ (a3 * b0)) & (LANE << 3))
}

#[cfg(not(any(
    all(target_arch = "aarch64", target_feature = "aes"),
    all(
        target_arch = "x86_64",
        any(feature = "runtime-pclmul", target_feature = "pclmulqdq")
    ),
    all(target_arch = "arm", not(feature = "std"))
)))]
use carryless_portable as carryless;

/// The reduced product of two field elements' bits.
#[cfg(not(all(target_arch = "arm", not(feature = "std"))))]
#[inline(always)]
fn product(left: u128, right: u128) -> u128 {
    reduce_product(product_parts(F128(left), F128(right)))
}

/// The constant-time multiplies that a 32-bit Arm build without `std`, a
/// device's, links from its firmware, which can make them faster on its core
/// than [`carryless_portable`]. The firmware defines both symbols with these
/// C signatures.
#[cfg(all(target_arch = "arm", not(feature = "std")))]
#[allow(unsafe_code)]
mod device {
    // The firmware returns `u128` as Rust lowers it, in four registers on Arm.
    #[allow(improper_ctypes)]
    unsafe extern "C" {
        /// The carry-less product of `a` and `b`.
        fn halo2_hinoki_clmul64(a: u64, b: u64) -> u128;
        /// The product of `a` and `b` in this field, each in two 64-bit
        /// halves, low half first.
        fn halo2_hinoki_f128_mul(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64) -> u128;
    }

    /// The carry-less product of `a` and `b`, from the firmware.
    #[inline(always)]
    pub(super) fn carryless(a: u64, b: u64) -> u128 {
        // SAFETY: the firmware defines the symbol with this signature, and it
        // reads and writes no memory of ours.
        unsafe { halo2_hinoki_clmul64(a, b) }
    }

    /// The product of `a` and `b` in this field, from the firmware.
    #[inline(always)]
    pub(super) fn product(a: u128, b: u128) -> u128 {
        // SAFETY: as for `carryless`.
        unsafe { halo2_hinoki_f128_mul(a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64) }
    }
}

#[cfg(all(target_arch = "arm", not(feature = "std")))]
use device::{carryless, product};

pub(crate) fn dot(left: &[F128], right: &[F128]) -> F128 {
    // `zip` would silently ignore the tail of the longer side.
    assert_eq!(left.len(), right.len(), "dot product of unequal lengths");
    let mut sum = ProductSum::default();
    if opt_f_enabled() {
        sum.add_pairs(left, right);
        return sum.sum();
    }
    for (&a, &b) in left.iter().zip(right) {
        sum.add(a, b);
    }
    sum.sum()
}

pub(crate) fn interpolate(lo: F128, hi: F128, x: F128) -> F128 {
    lo + x * (hi + lo)
}

pub(crate) fn equality_table(point: &[F128]) -> Vec<F128> {
    #[cfg(feature = "multicore")]
    if point.len() >= 12
        && cfg!(feature = "experimental-circuit")
        && crate::multicore::current_num_threads() > 1
    {
        use crate::multicore::prelude::*;
        let use_f = opt_f_enabled();
        let mut weights = vec![F128::ZERO; 1 << point.len()];
        weights[0] = F128::ONE;
        for (round, &x) in point.iter().enumerate() {
            let half = 1 << round;
            let (lo, hi) = weights[..2 * half].split_at_mut(half);
            if half >= 2048 {
                let chunk = half.div_ceil(12).max(1024);
                lo.par_chunks_mut(chunk)
                    .zip(hi.par_chunks_mut(chunk))
                    .for_each(|(lo, hi)| {
                        if use_f {
                            mul_and_xor_scalar(lo, hi, x);
                        } else {
                            for (l, h) in lo.iter_mut().zip(hi) {
                                let prod = *l * x;
                                *l += prod;
                                *h = prod;
                            }
                        }
                    });
            } else if use_f {
                mul_and_xor_scalar(lo, hi, x);
            } else {
                for (l, h) in lo.iter_mut().zip(hi) {
                    let prod = *l * x;
                    *l += prod;
                    *h = prod;
                }
            }
        }
        return weights;
    }
    if opt_f_enabled() {
        let mut weights = vec![F128::ZERO; 1 << point.len()];
        weights[0] = F128::ONE;
        for (level, &x) in point.iter().enumerate() {
            let half = 1 << level;
            let (lo, hi) = weights[..2 * half].split_at_mut(half);
            mul_and_xor_scalar(lo, hi, x);
        }
        return weights;
    }
    let mut weights = Vec::with_capacity(1 << point.len());
    weights.push(F128::ONE);
    for &x in point {
        for i in 0..weights.len() {
            let hi = weights[i] * x;
            weights[i] += hi;
            weights.push(hi);
        }
    }
    weights
}

// ============================================================================
// Slice-level and loop-level SIMD dispatch helpers (hoisted CPU feature checks)
// ============================================================================

#[allow(dead_code, unsafe_code)]
pub(crate) fn mul_slices(a: &[F128], b: &[F128], out: &mut [F128]) {
    assert_eq!(a.len(), b.len());
    assert_eq!(a.len(), out.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if a.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::mul_slices_256(a, b, out);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::mul_slices_128(a, b, out);
        }
        return;
    }
    for ((&x, &y), o) in a.iter().zip(b).zip(out) {
        *o = x * y;
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn mul_assign_slice(a: &mut [F128], b: &[F128]) {
    assert_eq!(a.len(), b.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if a.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::mul_assign_slice_256(a, b);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::mul_assign_slice_128(a, b);
        }
        return;
    }
    for (x, &y) in a.iter_mut().zip(b) {
        *x *= y;
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn square_slice(src: &[F128], dst: &mut [F128]) {
    assert_eq!(src.len(), dst.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if src.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::square_slice_256(src, dst);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::square_slice_128(src, dst);
        }
        return;
    }
    for (&x, o) in src.iter().zip(dst) {
        *o = x.square();
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn mul_scalar_into(src: &[F128], dst: &mut [F128], scalar: F128) {
    assert_eq!(src.len(), dst.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if src.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::mul_scalar_into_256(src, dst, scalar);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::mul_scalar_into_128(src, dst, scalar);
        }
        return;
    }
    for (&x, o) in src.iter().zip(dst) {
        *o = x * scalar;
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn mul_scalar_in_place(data: &mut [F128], scalar: F128) {
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if data.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::mul_scalar_in_place_256(data, scalar);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::mul_scalar_in_place_128(data, scalar);
        }
        return;
    }
    for x in data {
        *x *= scalar;
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn mul_and_xor_scalar(lo: &mut [F128], hi: &mut [F128], scalar: F128) {
    assert_eq!(lo.len(), hi.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if lo.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::mul_and_xor_scalar_256(lo, hi, scalar);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::mul_and_xor_scalar_128(lo, hi, scalar);
        }
        return;
    }
    for (l, h) in lo.iter_mut().zip(hi) {
        let p = *l * scalar;
        *l += p;
        *h = p;
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn mul_add_scalar_into(lo: &[F128], hi: &[F128], out: &mut [F128], scalar: F128) {
    assert_eq!(lo.len(), hi.len());
    assert_eq!(lo.len(), out.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if lo.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::mul_add_scalar_into_256(lo, hi, out, scalar);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::mul_add_scalar_into_128(lo, hi, out, scalar);
        }
        return;
    }
    for ((&l, &h), o) in lo.iter().zip(hi).zip(out) {
        *o = l + h * scalar;
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn mul_add_scalar_in_place(dst: &mut [F128], src: &[F128], scalar: F128) {
    assert_eq!(dst.len(), src.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if dst.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::mul_add_scalar_in_place_256(dst, src, scalar);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::mul_add_scalar_in_place_128(dst, src, scalar);
        }
        return;
    }
    for (d, &s) in dst.iter_mut().zip(src) {
        *d += s * scalar;
    }
}

/// Fused row scaling for BitZ integer folds:
/// `out[i] *= (img0[i] + 1) * alpha0 + (img1[i] + 1) * alpha1`.
#[allow(dead_code, unsafe_code)]
pub(crate) fn fused_row_scale(
    out: &mut [F128],
    img0: &[F128],
    img1: &[F128],
    alpha0: F128,
    alpha1: F128,
) {
    assert_eq!(out.len(), img0.len());
    assert_eq!(out.len(), img1.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if out.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::fused_row_scale_256(out, img0, img1, alpha0, alpha1);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::fused_row_scale_128(out, img0, img1, alpha0, alpha1);
        }
        return;
    }
    let a01 = alpha0 + alpha1;
    for ((o, &i0), &i1) in out.iter_mut().zip(img0).zip(img1) {
        *o *= i0 * alpha0 + i1 * alpha1 + a01;
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn bind_pairs_in_place(values: &mut [F128], x: F128) {
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if values.len() >= 4 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::bind_pairs_256(values, x);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::bind_pairs_128(values, x);
        }
        return;
    }
    for i in 0..values.len() / 2 {
        values[i] = interpolate(values[2 * i], values[2 * i + 1], x);
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn bind_halves_in_place(lo: &mut [F128], hi: &[F128], x: F128) {
    assert_eq!(lo.len(), hi.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if lo.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::bind_halves_256(lo, hi, x);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::bind_halves_128(lo, hi, x);
        }
        return;
    }
    for (l, &h) in lo.iter_mut().zip(hi) {
        *l = interpolate(*l, h, x);
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn sumcheck_dot_round(a: &[F128], b: &[F128]) -> [F128; 2] {
    assert_eq!(a.len(), b.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if a.len() >= 4 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        return unsafe { x86::sumcheck_dot_round_256(a, b) };
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        return unsafe { x86::sumcheck_dot_round_128(a, b) };
    }
    let mut endpoint = ProductSum::default();
    let mut quadratic = ProductSum::default();
    for (ac, bc) in a.chunks(2).zip(b.chunks(2)) {
        let a1 = ac.get(1).copied().unwrap_or(F128::ZERO);
        let b1 = bc.get(1).copied().unwrap_or(F128::ZERO);
        endpoint.add(ac[0], bc[0]);
        quadratic.add(ac[0] + a1, bc[0] + b1);
    }
    [endpoint.sum(), quadratic.sum()]
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn fold_sumcheck_dot_round(
    left: &mut [F128],
    right: &mut [F128],
    at: F128,
) -> [F128; 2] {
    assert_eq!(left.len(), right.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if left.len() >= 8 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        return unsafe { x86::fold_sumcheck_dot_round_256(left, right, at) };
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        return unsafe { x86::fold_sumcheck_dot_round_128(left, right, at) };
    }
    let len = left.len();
    let mut constant = ProductSum::default();
    let mut quadratic = ProductSum::default();
    for i in 0..len / 4 {
        let j = 4 * i;
        let a0 = interpolate(left[j], left[j + 1], at);
        let a1 = interpolate(left[j + 2], left[j + 3], at);
        let b0 = interpolate(right[j], right[j + 1], at);
        let b1 = interpolate(right[j + 2], right[j + 3], at);
        left[2 * i] = a0;
        left[2 * i + 1] = a1;
        right[2 * i] = b0;
        right[2 * i + 1] = b1;
        constant.add(a0, b0);
        quadratic.add(a1 + a0, b1 + b0);
    }
    let tail = len - len % 4;
    if tail < len {
        let a0 = interpolate(
            left[tail],
            left.get(tail + 1).copied().unwrap_or(F128::ZERO),
            at,
        );
        let b0 = interpolate(
            right[tail],
            right.get(tail + 1).copied().unwrap_or(F128::ZERO),
            at,
        );
        let mut a1 = F128::ZERO;
        let mut b1 = F128::ZERO;
        if tail + 2 < len {
            a1 = interpolate(left[tail + 2], F128::ZERO, at);
            b1 = interpolate(right[tail + 2], F128::ZERO, at);
            left[tail / 2 + 1] = a1;
            right[tail / 2 + 1] = b1;
        }
        left[tail / 2] = a0;
        right[tail / 2] = b0;
        constant.add(a0, b0);
        quadratic.add(a1 + a0, b1 + b0);
    }
    [constant.sum(), quadratic.sum()]
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn dot_interleaved_pairs(pairs: &[[F128; 2]], weights: &[F128]) -> [F128; 2] {
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if pairs.len() >= 2 && weights.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        return unsafe { x86::dot_interleaved_pairs_256(pairs, weights) };
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        return unsafe { x86::dot_interleaved_pairs_128(pairs, weights) };
    }
    let mut sums: [ProductSum; 2] = Default::default();
    for (pair, &b) in pairs.iter().zip(weights) {
        sums[0].add(pair[0], b);
        sums[1].add(pair[1], b);
    }
    sums.map(ProductSum::sum)
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn batch_weights_kernel(weights: &mut [F128], gamma: &[F128], rows: &[Vec<F128>]) {
    assert_eq!(gamma.len(), rows.len() + 1);
    assert!(rows.iter().all(|row| row.len() == weights.len()));
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if weights.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::batch_weights_256(weights, gamma, rows);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::batch_weights_128(weights, gamma, rows);
        }
        return;
    }
    let (&weight, coefficients) = gamma.split_first().unwrap();
    for (i, entry) in weights.iter_mut().enumerate() {
        let mut sum = ProductSum::default();
        sum.add(weight, *entry);
        for (&coefficient, row) in coefficients.iter().zip(rows) {
            sum.add(coefficient, row[i]);
        }
        *entry = sum.sum();
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn batch_interleaved_kernel(
    weights: &mut [F128],
    gamma0: F128,
    factors: &[(Vec<F128>, Vec<F128>)],
    lanes: usize,
) {
    assert!(lanes > 0 && weights.len().is_multiple_of(lanes));
    assert!(
        factors
            .iter()
            .all(|(outer, powers)| outer.len() >= weights.len() / lanes && powers.len() >= lanes)
    );
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if lanes >= 2 && lanes.is_multiple_of(2) && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::batch_interleaved_256(weights, gamma0, factors, lanes);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::batch_interleaved_128(weights, gamma0, factors, lanes);
        }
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

#[allow(dead_code, unsafe_code)]
pub(crate) fn batch_weights_slices_kernel(weights: &mut [F128], gamma: &[F128], rows: &[&[F128]]) {
    assert_eq!(gamma.len(), rows.len() + 1);
    assert!(rows.iter().all(|row| row.len() == weights.len()));
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if weights.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::batch_weights_slices_256(weights, gamma, rows);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::batch_weights_slices_128(weights, gamma, rows);
        }
        return;
    }
    let (&weight, coefficients) = gamma.split_first().unwrap();
    for (i, entry) in weights.iter_mut().enumerate() {
        let mut sum = ProductSum::default();
        sum.add(weight, *entry);
        for (&coefficient, row) in coefficients.iter().zip(rows) {
            sum.add(coefficient, row[i]);
        }
        *entry = sum.sum();
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn batch_interleaved_slices_kernel(
    weights: &mut [F128],
    gamma0: F128,
    factors: &[(&[F128], &[F128])],
    lanes: usize,
) {
    assert!(lanes > 0 && weights.len().is_multiple_of(lanes));
    assert!(
        factors
            .iter()
            .all(|(outer, powers)| outer.len() >= weights.len() / lanes && powers.len() >= lanes)
    );
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if lanes >= 2 && lanes.is_multiple_of(2) && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::batch_interleaved_slices_256(weights, gamma0, factors, lanes);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::batch_interleaved_slices_128(weights, gamma0, factors, lanes);
        }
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

/// Apply a GF(2)-linear map represented by byte lookup tables (`<= 16` byte
/// groups) to `input`, writing into `out`.
///
/// Dispatches at runtime to VEX-256 GFNI (`avx2,gfni`, 2 KiB matrix, zero
/// AVX-512), then VEX-256 AVX2 `vpshufb` (8 KiB nibble tables, zero AVX-512),
/// then a portable L1-friendly split pass.
#[allow(unsafe_code)]
pub(crate) fn bit_linear_apply_into(tables: &[[F128; 256]], input: &[F128], out: &mut [F128]) {
    assert_eq!(input.len(), out.len());
    if input.is_empty() {
        return;
    }
    if tables.is_empty() {
        out.fill(F128::ZERO);
        return;
    }
    #[cfg(feature = "multicore")]
    let par = input.len() >= 4096 && crate::multicore::current_num_threads() > 1;

    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_gfni() {
        let plan = x86::BitLinearGfni::from_tables(tables);
        #[cfg(feature = "multicore")]
        if par {
            use crate::multicore::prelude::*;
            const TILE: usize = 2048;
            input
                .par_chunks(TILE)
                .zip(out.par_chunks_mut(TILE))
                .for_each(|(src, dst)| {
                    // SAFETY: `use_opt_gfni()` verified AVX2 + GFNI support.
                    unsafe { x86::bit_linear_apply_gfni(&plan, src, dst) };
                });
            return;
        }
        // SAFETY: `use_opt_gfni()` verified AVX2 + GFNI support.
        unsafe { x86::bit_linear_apply_gfni(&plan, input, out) };
        return;
    }

    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_avx2() {
        let plan = x86::BitLinearAvx2::from_tables(tables);
        #[cfg(feature = "multicore")]
        if par {
            use crate::multicore::prelude::*;
            const TILE: usize = 2048;
            input
                .par_chunks(TILE)
                .zip(out.par_chunks_mut(TILE))
                .for_each(|(src, dst)| {
                    // SAFETY: `use_opt_avx2()` verified AVX2 support.
                    unsafe { x86::bit_linear_apply_avx2(&plan, src, dst) };
                });
            return;
        }
        // SAFETY: `use_opt_avx2()` verified AVX2 support.
        unsafe { x86::bit_linear_apply_avx2(&plan, input, out) };
        return;
    }

    // Portable L1-friendly nibble-table fallback (8 KiB total tables).
    let groups = tables.len().min(16);
    let mut lo_nib = [[F128::ZERO; 16]; 16];
    let mut hi_nib = [[F128::ZERO; 16]; 16];
    for g in 0..groups {
        for nib in 0..16 {
            lo_nib[g][nib] = tables[g][nib];
            hi_nib[g][nib] = tables[g][nib << 4];
        }
    }
    let apply_chunk = |src: &[F128], dst: &mut [F128]| {
        for (&w, o) in src.iter().zip(dst.iter_mut()) {
            let bytes = w.to_bytes();
            let mut acc = F128::ZERO;
            for g in 0..groups {
                let b = bytes[g] as usize;
                acc += lo_nib[g][b & 0x0f] + hi_nib[g][b >> 4];
            }
            *o = acc;
        }
    };
    #[cfg(feature = "multicore")]
    if par {
        use crate::multicore::prelude::*;
        const TILE: usize = 2048;
        input
            .par_chunks(TILE)
            .zip(out.par_chunks_mut(TILE))
            .for_each(|(src, dst)| apply_chunk(src, dst));
        return;
    }
    apply_chunk(input, out);
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn gkr_eval_block(
    low: &[F128],
    a0: &[F128],
    a1: &[F128],
    b0: &[F128],
    b1: &[F128],
    send_one: bool,
) -> [F128; 2] {
    assert!(
        [a0.len(), a1.len(), b0.len(), b1.len()]
            .into_iter()
            .all(|len| len >= low.len())
    );
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if low.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        return unsafe { x86::gkr_eval_block_256(low, a0, a1, b0, b1, send_one) };
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        return unsafe { x86::gkr_eval_block_128(low, a0, a1, b0, b1, send_one) };
    }
    let mut endpoint = ProductSum::default();
    let mut quadratic = ProductSum::default();
    for (i, &w) in low.iter().enumerate() {
        let (a, b) = if send_one {
            (a1[i], b1[i])
        } else {
            (a0[i], b0[i])
        };
        endpoint.add(w, a * b);
        quadratic.add(w, (a0[i] + a1[i]) * (b0[i] + b1[i]));
    }
    [endpoint.sum(), quadratic.sum()]
}

#[allow(clippy::too_many_arguments, dead_code, unsafe_code)]
pub(crate) fn gkr_fold_round_block(
    low: &[F128],
    a0: &mut [F128],
    a1: &mut [F128],
    b0: &mut [F128],
    b1: &mut [F128],
    a2: &[F128],
    a3: &[F128],
    b2: &[F128],
    b3: &[F128],
    challenge: F128,
    send_one: bool,
) -> [F128; 2] {
    assert!(
        [
            a0.len(),
            a1.len(),
            b0.len(),
            b1.len(),
            a2.len(),
            a3.len(),
            b2.len(),
            b3.len()
        ]
        .into_iter()
        .all(|len| len >= low.len())
    );
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if low.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        return unsafe {
            x86::gkr_fold_round_block_256(low, a0, a1, b0, b1, a2, a3, b2, b3, challenge, send_one)
        };
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        return unsafe {
            x86::gkr_fold_round_block_128(low, a0, a1, b0, b1, a2, a3, b2, b3, challenge, send_one)
        };
    }
    let mut endpoint = ProductSum::default();
    let mut quadratic = ProductSum::default();
    for (i, &w) in low.iter().enumerate() {
        a0[i] = interpolate(a0[i], a2[i], challenge);
        a1[i] = interpolate(a1[i], a3[i], challenge);
        b0[i] = interpolate(b0[i], b2[i], challenge);
        b1[i] = interpolate(b1[i], b3[i], challenge);
        let (a, b) = if send_one {
            (a1[i], b1[i])
        } else {
            (a0[i], b0[i])
        };
        endpoint.add(w, a * b);
        quadratic.add(w, (a0[i] + a1[i]) * (b0[i] + b1[i]));
    }
    [endpoint.sum(), quadratic.sum()]
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn evaluate_coset_kernel(
    values: &mut [F128],
    lanes: usize,
    shifts: &[F128],
    twiddles: &[Vec<F128>],
) {
    assert!(lanes.is_power_of_two());
    assert!(shifts.len() >= twiddles.len());
    let mut width = lanes;
    for table in twiddles {
        width = width.checked_mul(2).expect("coset block width");
        assert!(table.len() >= values.len() / width);
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::evaluate_coset_256(values, lanes, shifts, twiddles);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::evaluate_coset_128(values, lanes, shifts, twiddles);
        }
        return;
    }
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

#[allow(dead_code, unsafe_code)]
pub(crate) fn evaluate_rows_kernel(
    coefficients: &[F128],
    weights: &[F128],
    lanes: usize,
    output: &mut [F128],
) {
    assert_eq!(output.len(), lanes);
    assert!(lanes > 0);
    assert_eq!(Some(coefficients.len()), weights.len().checked_mul(lanes));
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if lanes >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::evaluate_rows_256(coefficients, weights, lanes, output);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::evaluate_rows_128(coefficients, weights, lanes, output);
        }
        return;
    }
    let mut sums: Vec<_> = (0..lanes).map(|_| ProductSum::default()).collect();
    for (words, &weight) in coefficients.chunks_exact(lanes).zip(weights) {
        for (sum, &word) in sums.iter_mut().zip(words) {
            sum.add(word, weight);
        }
    }
    for (value, sum) in output.iter_mut().zip(sums) {
        *value = sum.sum();
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn word_images_batch(rows: &[Vec<F128>; 6], exponents: &[u64], out: &mut [F128]) {
    // Five 11-bit windows and the remaining nine bits cover a u64.
    assert!(rows[..5].iter().all(|row| row.len() >= 1 << 11));
    assert!(rows[5].len() >= 1 << 9);
    assert_eq!(exponents.len(), out.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if exponents.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::word_images_batch_256(rows, exponents, out);
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::word_images_batch_128(rows, exponents, out);
        }
        return;
    }
    const WINDOW: usize = 11;
    const MASK: u64 = (1 << WINDOW) - 1;
    for (dst, &exp) in out.iter_mut().zip(exponents) {
        let a = rows[0][(exp & MASK) as usize];
        let b = rows[1][((exp >> WINDOW) & MASK) as usize];
        let c = rows[2][((exp >> (2 * WINDOW)) & MASK) as usize];
        let d = rows[3][((exp >> (3 * WINDOW)) & MASK) as usize];
        let e = rows[4][((exp >> (4 * WINDOW)) & MASK) as usize];
        let f = rows[5][((exp >> (5 * WINDOW)) & MASK) as usize];
        *dst = ((a * b) * (c * d)) * (e * f);
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn ring_switch_packed_round(
    words: &[u64],
    weights: &[F128],
    lookup: &[F128; 256],
    width: usize,
) -> [F128; 2] {
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        return unsafe { x86::ring_switch_packed_round_256(words, weights, lookup, width) };
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        return unsafe { x86::ring_switch_packed_round_128(words, weights, lookup, width) };
    }
    let mut endpoint = ProductSum::default();
    let mut quadratic = ProductSum::default();
    for (&word, weights) in words
        .iter()
        .zip(weights.chunks_exact(u64::BITS as usize / width))
    {
        let mut bits = word;
        for pair in weights.as_chunks::<2>().0 {
            let a0 = lookup[usize::from(bits as u8)];
            let a1 = lookup[usize::from((bits >> width) as u8)];
            endpoint.add(a0, pair[0]);
            quadratic.add(a0 + a1, pair[0] + pair[1]);
            bits >>= 2 * width;
        }
    }
    [endpoint.sum(), quadratic.sum()]
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn ring_switch_bind_and_packed_round(
    words: &[u64],
    weights: &mut [F128],
    x: F128,
    lookup: &[F128; 256],
    width: usize,
) -> [F128; 2] {
    assert!(matches!(width, 1 | 2 | 4 | 8));
    assert!(words.len() <= weights.len() / (2 * (u64::BITS as usize / width)));
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        return unsafe {
            x86::ring_switch_bind_and_packed_round_256(words, weights, x, lookup, width)
        };
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        return unsafe {
            x86::ring_switch_bind_and_packed_round_128(words, weights, x, lookup, width)
        };
    }
    bind_pairs_in_place(weights, x);
    let half = weights.len() / 2;
    ring_switch_packed_round(words, &weights[..half], lookup, width)
}

#[allow(clippy::too_many_arguments, dead_code, unsafe_code)]
pub(crate) fn gkr_cross_sums_2fold(
    acc_left: &mut [ProductSum; 8],
    acc_right: &mut [ProductSum; 8],
    acc_cross: &mut [[ProductSum; 8]; 8],
    left0: &[F128; 8],
    right0: &[F128; 8],
    scale0: F128,
    left1: &[F128; 8],
    right1: &[F128; 8],
    scale1: F128,
    left_sums: &[F128; 8],
    right_sums: &[F128; 8],
    intersections: &[[F128; 8]; 8],
) {
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_vpclmul256() {
        // SAFETY: `ProductSum` is a transparent wrapper around `[u128; 3]`,
        // and `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            let l_raw: &mut [[u128; 3]; 8] = &mut *acc_left.as_mut_ptr().cast();
            let r_raw: &mut [[u128; 3]; 8] = &mut *acc_right.as_mut_ptr().cast();
            let c_raw: &mut [[[u128; 3]; 8]; 8] = &mut *acc_cross.as_mut_ptr().cast();
            x86::gkr_cross_sums_2fold_256(
                l_raw,
                r_raw,
                c_raw,
                left0,
                right0,
                scale0,
                left1,
                right1,
                scale1,
                left_sums,
                right_sums,
                intersections,
            );
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `ProductSum` is a transparent wrapper around `[u128; 3]`,
        // and `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            let l_raw: &mut [[u128; 3]; 8] = &mut *acc_left.as_mut_ptr().cast();
            let r_raw: &mut [[u128; 3]; 8] = &mut *acc_right.as_mut_ptr().cast();
            let c_raw: &mut [[[u128; 3]; 8]; 8] = &mut *acc_cross.as_mut_ptr().cast();
            x86::gkr_cross_sums_2fold_128(
                l_raw,
                r_raw,
                c_raw,
                left0,
                right0,
                scale0,
                left1,
                right1,
                scale1,
                left_sums,
                right_sums,
                intersections,
            );
        }
        return;
    }
    for i in 0..8 {
        acc_left[i].add(left0[i] + left1[i], left_sums[i]);
        acc_right[i].add(scale0 * right0[i] + scale1 * right1[i], right_sums[i]);
        for j in 0..8 {
            acc_cross[i][j].add(
                left0[i] * right0[j] + left1[i] * right1[j],
                intersections[i][j],
            );
        }
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn eval_blocks_product_strip(
    left_sum: &mut ProductSum,
    right_sum: &mut ProductSum,
    p_w: &[F128],
    g_w: &[F128],
    left_v: &[F128],
    right_v: &[F128],
) {
    assert_eq!(p_w.len(), g_w.len());
    assert_eq!(p_w.len(), left_v.len());
    assert_eq!(p_w.len(), right_v.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if p_w.len() >= 2 && use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        unsafe {
            x86::eval_blocks_product_strip_256(
                &mut left_sum.0,
                &mut right_sum.0,
                p_w,
                g_w,
                left_v,
                right_v,
            );
        }
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        unsafe {
            x86::eval_blocks_product_strip_128(
                &mut left_sum.0,
                &mut right_sum.0,
                p_w,
                g_w,
                left_v,
                right_v,
            );
        }
        return;
    }
    for i in 0..p_w.len() {
        left_sum.add(p_w[i], left_v[i]);
        right_sum.add(p_w[i] * g_w[i], right_v[i]);
    }
}

#[allow(dead_code, unsafe_code)]
pub(crate) fn triple_products_4(
    g_lo: [F128; 4],
    g_hi: F128,
    l_lo: [F128; 4],
    l_hi: F128,
) -> ([F128; 4], [F128; 4], [F128; 4]) {
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_vpclmul256() {
        // SAFETY: `use_opt_vpclmul256()` verified AVX2 + VPCLMULQDQ support.
        return unsafe { x86::triple_products_4_256(g_lo, g_hi, l_lo, l_hi) };
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    if use_opt_pclmul128() {
        // SAFETY: `use_opt_pclmul128()` verified PCLMULQDQ support.
        return unsafe { x86::triple_products_4_128(g_lo, g_hi, l_lo, l_hi) };
    }
    let gs = independent_products(g_lo, [g_hi; 4]);
    let ls = independent_products(l_lo, [l_hi; 4]);
    let rs = independent_products(gs, ls);
    (gs, ls, rs)
}

#[allow(dead_code)]
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[should_panic(expected = "dot product of unequal lengths")]
    fn dot_refuses_unequal_lengths() {
        dot(&[F128::ONE; 3], &[F128::ONE; 2]);
    }

    #[test]
    fn independent_lanes_and_paired_sums_match_reference() {
        let a = [F128::ZERO, F128::ONE, F128(u128::MAX), F128(1 << 127)];
        let b = [F128(37), F128(1 << 124), F128(77), F128(u128::MAX)];
        let expected: [F128; 4] = core::array::from_fn(|i| F128(reference_product(a[i].0, b[i].0)));
        assert_eq!(independent_products(a, b), expected);
        assert_eq!(
            independent_products([a[2], a[3]], [b[2], b[3]]),
            expected[2..]
        );
        for n in 0..=4 {
            let mut sum = ProductSum::default();
            sum.add(F128::ONE, F128(31));
            sum.add_pairs(&a[..n], &b[..n]);
            assert_eq!(
                sum.sum(),
                expected[..n].iter().copied().fold(F128(31), |x, y| x + y)
            );
        }
    }

    #[test]
    fn reduction_matches_each_high_monomial() {
        let mut expected = 0x87u128;
        for i in 0..128 {
            assert_eq!(reduce(0, 1u128 << i), expected);
            let spill = expected >> 127;
            expected = (expected << 1) ^ (spill * 0x87);
        }
    }

    #[test]
    fn binary_multiply_matches_polynomial_arithmetic() {
        fn reference(a: u64, b: u64) -> u128 {
            (0..64)
                .filter(|i| (a >> i) & 1 == 1)
                .fold(0, |product, i| product ^ (u128::from(b) << i))
        }
        for i in 0u64..128 {
            let a = i.wrapping_mul(0xcba8_439d_6212_04db);
            let b = !a.rotate_left(i as u32);
            assert_eq!(carryless(a, b), reference(a, b));
            assert_eq!(carryless_portable(a, b), reference(a, b));
            let x = F128::from_bits(u128::from(a) << 64 | u128::from(b));
            assert_eq!(x * x.inverse(), F128::ONE);
        }
        assert_eq!(
            carryless_portable(u64::MAX, u64::MAX),
            reference(u64::MAX, u64::MAX)
        );
        assert_eq!(
            F128::from_bits(1 << 127) * F128::from_bits(2),
            F128::from_bits(0x87)
        );
    }

    /// Shift-and-add multiplication with one conditional reduction per bit.
    fn reference_product(a: u128, b: u128) -> u128 {
        let mut product = 0;
        let mut shifted = a;
        for i in 0..128 {
            if (b >> i) & 1 != 0 {
                product ^= shifted;
            }
            let spill = shifted >> 127;
            shifted = (shifted << 1) ^ (spill * 0x87);
        }
        product
    }

    #[test]
    fn field_products_match_a_bitwise_reference() {
        // Products and squares can use different reductions. Check both
        // directly, including both folding steps.
        for i in 0..128 {
            let a = 1u128 << i;
            assert_eq!(F128(a).square().0, reference_product(a, a));
            assert_eq!(F128(a).mul_by_x().0, reference_product(a, 2));
            for j in 0..128 {
                let b = 1u128 << j;
                assert_eq!((F128(a) * F128(b)).0, reference_product(a, b));
            }
        }
        // A 128-bit linear congruential sequence spreads the remaining inputs.
        let mut state = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834u128;
        let mut next = || {
            state = state
                .wrapping_mul(0x2360_ed05_1fc6_5da4_4385_df64_9fcc_f645)
                .wrapping_add(0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f);
            state ^ (state >> 67)
        };
        let mut sum = ProductSum::default();
        let mut expected = 0;
        for i in 0..512 {
            let (a, b) = match i {
                0 => (u128::MAX, u128::MAX),
                1 => (u128::MAX, 1 << 127),
                _ => (next(), next()),
            };
            let product = reference_product(a, b);
            assert_eq!((F128(a) * F128(b)).0, product);
            assert_eq!(F128(a).square().0, reference_product(a, a));
            sum.add(F128(a), F128(b));
            expected ^= product;
        }
        assert_eq!(sum.sum().0, expected);
    }

    #[test]
    fn dot_and_slice_kernels_match_reference_across_boundary_lengths() {
        let mut state = 0x1234_5678_9abc_def0_fedc_ba98_7654_3211u128;
        let mut next = || {
            state = state
                .wrapping_mul(0x2360_ed05_1fc6_5da4_4385_df64_9fcc_f645)
                .wrapping_add(0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f);
            state ^ (state >> 67)
        };
        let corners: [u128; 8] = [
            0,
            1,
            2,
            1 << 63,
            1 << 64,
            1 << 127,
            u128::MAX,
            0x0123_4567_89ab_cdef_fedc_ba98_7654_3210,
        ];
        // Include limb boundaries before the 4,096 pseudorandom pairs.
        let a_all: Vec<F128> = (0..4104)
            .map(|i| F128(if i < 8 { corners[i] } else { next() }))
            .collect();
        let b_all: Vec<F128> = (0..4104)
            .map(|i| F128(if i < 8 { corners[7 - i] } else { next() }))
            .collect();
        let ref_prod: Vec<F128> = a_all
            .iter()
            .zip(&b_all)
            .map(|(x, y)| F128(reference_product(x.0, y.0)))
            .collect();

        let scalar = F128(next());
        let mut out = vec![F128::ZERO; 4104];
        mul_slices(&a_all, &b_all, &mut out);
        assert_eq!(out, ref_prod);

        for &len in &[
            0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 255, 256, 257, 2048,
            4104,
        ] {
            let expected_dot = ref_prod[..len]
                .iter()
                .copied()
                .fold(F128::ZERO, |x, y| x + y);
            assert_eq!(
                dot(&a_all[..len], &b_all[..len]),
                expected_dot,
                "dot len={len}"
            );

            let mut dst = vec![F128::ZERO; len];
            mul_scalar_into(&a_all[..len], &mut dst, scalar);
            for i in 0..len {
                assert_eq!(dst[i].0, reference_product(a_all[i].0, scalar.0));
            }
            let mut in_place = a_all[..len].to_vec();
            mul_scalar_in_place(&mut in_place, scalar);
            assert_eq!(in_place, dst);

            let mut lo = a_all[..len].to_vec();
            let mut hi = vec![F128::ZERO; len];
            mul_and_xor_scalar(&mut lo, &mut hi, scalar);
            for i in 0..len {
                assert_eq!(hi[i], dst[i]);
                assert_eq!(lo[i], a_all[i] + dst[i]);
            }

            let mut ma = vec![F128::ZERO; len];
            mul_add_scalar_into(&a_all[..len], &b_all[..len], &mut ma, scalar);
            for i in 0..len {
                assert_eq!(
                    ma[i].0,
                    a_all[i].0 ^ reference_product(b_all[i].0, scalar.0)
                );
            }

            // sumcheck_dot_round + fold_sumcheck_dot_round
            let expected_round = {
                let mut e = F128::ZERO;
                let mut q = F128::ZERO;
                for (ac, bc) in a_all[..len].chunks(2).zip(b_all[..len].chunks(2)) {
                    let a1 = ac.get(1).copied().unwrap_or(F128::ZERO);
                    let b1 = bc.get(1).copied().unwrap_or(F128::ZERO);
                    e += F128(reference_product(ac[0].0, bc[0].0));
                    q += F128(reference_product((ac[0] + a1).0, (bc[0] + b1).0));
                }
                [e, q]
            };
            assert_eq!(
                sumcheck_dot_round(&a_all[..len], &b_all[..len]),
                expected_round,
                "sumcheck_dot_round len={len}"
            );

            if len >= 2 {
                let mut fl = a_all[..len].to_vec();
                let mut fr = b_all[..len].to_vec();
                let got_fold = fold_sumcheck_dot_round(&mut fl, &mut fr, scalar);
                let next_len = len.div_ceil(2);
                let exp_l: Vec<F128> = a_all[..len]
                    .chunks(2)
                    .map(|c| interpolate(c[0], c.get(1).copied().unwrap_or(F128::ZERO), scalar))
                    .collect();
                let exp_r: Vec<F128> = b_all[..len]
                    .chunks(2)
                    .map(|c| interpolate(c[0], c.get(1).copied().unwrap_or(F128::ZERO), scalar))
                    .collect();
                assert_eq!(&fl[..next_len], exp_l.as_slice(), "fold left len={len}");
                assert_eq!(&fr[..next_len], exp_r.as_slice(), "fold right len={len}");
                assert_eq!(
                    got_fold,
                    sumcheck_dot_round(&exp_l, &exp_r),
                    "fold round len={len}"
                );
            }
        }
    }

    #[cfg(all(
        target_arch = "x86_64",
        target_endian = "little",
        feature = "experimental-field"
    ))]
    #[test]
    #[allow(unsafe_code)]
    fn x86_backends_match_portable_reference() {
        let mut state = 0xdead_beef_cafe_babe_0123_4567_89ab_cdefu128;
        let mut next = || {
            state = state
                .wrapping_mul(0x2360_ed05_1fc6_5da4_4385_df64_9fcc_f645)
                .wrapping_add(0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f);
            state ^ (state >> 67)
        };
        let a: Vec<F128> = (0..257).map(|_| F128(next())).collect();
        let b: Vec<F128> = (0..257).map(|_| F128(next())).collect();
        let ref_prod: Vec<F128> = a
            .iter()
            .zip(&b)
            .map(|(x, y)| F128(reference_product(x.0, y.0)))
            .collect();
        let ref_sq: Vec<F128> = a
            .iter()
            .map(|x| F128(reference_product(x.0, x.0)))
            .collect();

        if is_x86_feature_detected!("pclmulqdq") {
            // SAFETY: PCLMULQDQ verified above.
            unsafe {
                for i in 0..64 {
                    assert_eq!(x86::mul_128(a[i].0, b[i].0), ref_prod[i].0);
                    assert_eq!(x86::square_128(a[i].0), ref_sq[i].0);
                    if a[i] != F128::ZERO {
                        let inv = x86::inverse_128(a[i].0);
                        assert_eq!(reference_product(a[i].0, inv), 1);
                    }
                }
                for &len in &[0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 65, 257] {
                    let exp = ref_prod[..len]
                        .iter()
                        .copied()
                        .fold(F128::ZERO, |x, y| x + y)
                        .0;
                    let mut acc = [0u128; 3];
                    x86::add_pairs_128(&mut acc, &a[..len], &b[..len]);
                    assert_eq!(x86::reduce_karatsuba_128(acc), exp, "128 dot len={len}");
                }
            }
        }

        if use_opt_vpclmul256() {
            // SAFETY: AVX2 + VPCLMULQDQ verified above.
            unsafe {
                for &len in &[0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 65, 257] {
                    let exp = ref_prod[..len]
                        .iter()
                        .copied()
                        .fold(F128::ZERO, |x, y| x + y)
                        .0;
                    let mut acc = [0u128; 3];
                    x86::add_pairs_256(&mut acc, &a[..len], &b[..len]);
                    assert_eq!(x86::reduce_karatsuba_128(acc), exp, "256 dot len={len}");
                    let mut out256 = vec![F128::ZERO; len];
                    x86::mul_slices_256(&a[..len], &b[..len], &mut out256);
                    assert_eq!(out256, ref_prod[..len]);
                    x86::square_slice_256(&a[..len], &mut out256);
                    assert_eq!(out256, ref_sq[..len]);
                }
            }
        }
    }

    #[test]
    #[allow(unsafe_code)]
    fn new_slice_kernels_and_bit_linear_backends_match_reference() {
        let mut state = 0x55aa_1357_9bdf_2468_ace0_1122_3344_5566u128;
        let mut next = || {
            state = state
                .wrapping_mul(0x2360_ed05_1fc6_5da4_4385_df64_9fcc_f645)
                .wrapping_add(0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f);
            state ^ (state >> 67)
        };
        let a: Vec<F128> = (0..137).map(|_| F128(next())).collect();
        let b: Vec<F128> = (0..137).map(|_| F128(next())).collect();
        let c: Vec<F128> = (0..137).map(|_| F128(next())).collect();
        let alpha0 = F128(next());
        let alpha1 = F128(next());

        for len in [0usize, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 137] {
            let mut dst = a[..len].to_vec();
            mul_add_scalar_in_place(&mut dst, &b[..len], alpha0);
            for i in 0..len {
                assert_eq!(dst[i], a[i] + b[i] * alpha0, "mul_add_in_place len={len}");
            }

            let mut out = a[..len].to_vec();
            fused_row_scale(&mut out, &b[..len], &c[..len], alpha0, alpha1);
            for i in 0..len {
                let exp = a[i] * ((b[i] + F128::ONE) * alpha0 + (c[i] + F128::ONE) * alpha1);
                assert_eq!(out[i], exp, "fused_row_scale len={len}");
            }

            let gamma = [alpha0, alpha1, F128(next())];
            let mut w_slice = a[..len].to_vec();
            batch_weights_slices_kernel(&mut w_slice, &gamma, &[&b[..len], &c[..len]]);
            let mut w_vec = a[..len].to_vec();
            batch_weights_kernel(&mut w_vec, &gamma, &[b[..len].to_vec(), c[..len].to_vec()]);
            assert_eq!(w_slice, w_vec, "batch_weights_slices len={len}");
        }

        // batch_interleaved_slices_kernel
        for lanes in [1usize, 2, 4, 8, 16] {
            let rows = 13;
            let len = rows * lanes;
            let mut w_s: Vec<F128> = (0..len).map(|_| F128(next())).collect();
            let mut w_v = w_s.clone();
            let o0: Vec<F128> = (0..rows).map(|_| F128(next())).collect();
            let p0: Vec<F128> = (0..lanes).map(|_| F128(next())).collect();
            let o1: Vec<F128> = (0..rows).map(|_| F128(next())).collect();
            let p1: Vec<F128> = (0..lanes).map(|_| F128(next())).collect();
            batch_interleaved_slices_kernel(&mut w_s, alpha0, &[(&o0, &p0), (&o1, &p1)], lanes);
            batch_interleaved_kernel(&mut w_v, alpha0, &[(o0, p0), (o1, p1)], lanes);
            assert_eq!(w_s, w_v, "batch_interleaved_slices lanes={lanes}");
        }

        // BitLinearMap backends (GFNI, AVX2 vpshufb, portable) across bit counts & lengths.
        for nbits in [0usize, 1, 5, 8, 13, 64, 125, 128] {
            let coeffs: Vec<F128> = (0..nbits).map(|_| F128(next())).collect();
            let tables: Vec<[F128; 256]> = coeffs
                .chunks(8)
                .map(|bits| {
                    let mut table = [F128::ZERO; 256];
                    for (i, &bit) in bits.iter().enumerate() {
                        let n = 1 << i;
                        for j in 0..n {
                            table[j + n] = table[j] + bit;
                        }
                    }
                    for i in (1 << bits.len())..table.len() {
                        table[i] = table[i % (1 << bits.len())];
                    }
                    table
                })
                .collect();
            for len in [0usize, 1, 7, 8, 9, 15, 16, 17, 65] {
                let input = &a[..len];
                let expected: Vec<F128> = input
                    .iter()
                    .map(|w| {
                        w.to_bytes()
                            .iter()
                            .zip(&tables)
                            .fold(F128::ZERO, |s, (&byte, t)| s + t[byte as usize])
                    })
                    .collect();

                let mut out = vec![F128::ZERO; len];
                bit_linear_apply_into(&tables, input, &mut out);
                assert_eq!(out, expected, "dispatch nbits={nbits} len={len}");

                #[cfg(all(
                    target_arch = "x86_64",
                    target_endian = "little",
                    feature = "experimental-field"
                ))]
                {
                    if use_opt_gfni() {
                        let plan = x86::BitLinearGfni::from_tables(&tables);
                        let mut gfni_out = vec![F128::ZERO; len];
                        unsafe { x86::bit_linear_apply_gfni(&plan, input, &mut gfni_out) };
                        assert_eq!(gfni_out, expected, "gfni nbits={nbits} len={len}");
                    }
                    if use_opt_avx2() {
                        let plan = x86::BitLinearAvx2::from_tables(&tables);
                        let mut avx2_out = vec![F128::ZERO; len];
                        unsafe { x86::bit_linear_apply_avx2(&plan, input, &mut avx2_out) };
                        assert_eq!(avx2_out, expected, "avx2 nbits={nbits} len={len}");
                    }
                }
            }
        }
    }
}
