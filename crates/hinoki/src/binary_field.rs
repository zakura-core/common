//! The binary commitment field, in the polynomial basis modulo
//! X^128 + X^7 + X^2 + X + 1. Bit i is the coefficient of X^i.

use alloc::{vec, vec::Vec};
use core::ops::{Add, AddAssign, Mul, MulAssign, Sub};

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_feature = "aes",
    target_endian = "little"
))]
use crate::binary_field_aarch64 as aarch64;
#[cfg(any(
    test,
    all(target_arch = "x86_64", target_endian = "little", feature = "std"),
    all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    )
))]
use crate::binary_field_simd as simd;
#[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
use crate::binary_field_x86 as x86;

#[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
mod rt_x86 {
    use core::sync::atomic::{AtomicU8, Ordering};
    use std::sync::OnceLock;
    use zakura_simd::{
        Operation, Simd,
        native::{NativeX86V3, NativeX86V3C},
    };

    const TAG_UNINIT: u8 = 0;
    const TAG_SCALAR: u8 = 1;
    const TAG_PCLMUL: u8 = 2;
    const TAG_WIDE: u8 = 3;

    static TAG: AtomicU8 = AtomicU8::new(TAG_UNINIT);

    #[derive(Clone, Copy)]
    pub(super) enum Backend {
        V3C(NativeX86V3C),
        V3(NativeX86V3),
        Pclmul128,
        Scalar,
    }

    static BACKEND: OnceLock<Backend> = OnceLock::new();

    #[cold]
    fn init() -> Backend {
        let b = if let Some(t) = NativeX86V3C::new() {
            TAG.store(TAG_WIDE, Ordering::Relaxed);
            Backend::V3C(t)
        } else if let Some(t) = NativeX86V3::new() {
            TAG.store(TAG_WIDE, Ordering::Relaxed);
            Backend::V3(t)
        } else if std::arch::is_x86_feature_detected!("pclmulqdq") {
            TAG.store(TAG_PCLMUL, Ordering::Relaxed);
            Backend::Pclmul128
        } else {
            TAG.store(TAG_SCALAR, Ordering::Relaxed);
            Backend::Scalar
        };
        *BACKEND.get_or_init(|| b)
    }

    #[inline(always)]
    fn tag() -> u8 {
        let t = TAG.load(Ordering::Relaxed);
        if t != TAG_UNINIT {
            return t;
        }
        let _ = init();
        TAG.load(Ordering::Relaxed)
    }

    #[inline(always)]
    pub(super) fn backend() -> Backend {
        match BACKEND.get() {
            Some(&b) => b,
            None => init(),
        }
    }

    #[inline(always)]
    pub(super) fn has_pclmul() -> bool {
        if cfg!(target_feature = "pclmulqdq") {
            return true;
        }
        tag() >= TAG_PCLMUL
    }

    #[inline(always)]
    pub(super) fn has_wide_simd() -> bool {
        if cfg!(all(
            target_feature = "avx2",
            target_feature = "ssse3",
            target_feature = "sse4.2",
            target_feature = "bmi2",
            target_feature = "pclmulqdq"
        )) {
            return true;
        }
        tag() >= TAG_WIDE
    }

    #[inline(always)]
    pub(super) fn exec_simd<O, R>(op: O) -> Option<R>
    where
        O: Operation<NativeX86V3C, Output = R> + Operation<NativeX86V3, Output = R>,
    {
        match backend() {
            Backend::V3C(t) => Some(t.execute_portable(op)),
            Backend::V3(t) => Some(t.execute(op)),
            Backend::Pclmul128 | Backend::Scalar => None,
        }
    }
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little",
    feature = "std",
    not(target_feature = "aes")
))]
#[allow(unsafe_code)]
mod rt_aarch64 {
    use core::arch::aarch64::vmull_p64;
    use core::sync::atomic::{AtomicU8, Ordering};
    use std::sync::OnceLock;
    use zakura_simd::{
        Operation, Simd,
        native::{NativeArmV9, NativeNeon, NativeNeonSha3},
    };

    const TAG_UNINIT: u8 = 0;
    const TAG_SCALAR: u8 = 1;
    const TAG_NEON: u8 = 2;

    static TAG: AtomicU8 = AtomicU8::new(TAG_UNINIT);

    #[derive(Clone, Copy)]
    pub(super) enum Backend {
        ArmV9(NativeArmV9),
        NeonSha3(NativeNeonSha3),
        Neon(NativeNeon),
        Scalar,
    }

    static BACKEND: OnceLock<Backend> = OnceLock::new();

    #[cold]
    fn init() -> Backend {
        let b = if let Some(t) = NativeArmV9::new() {
            TAG.store(TAG_NEON, Ordering::Relaxed);
            Backend::ArmV9(t)
        } else if let Some(t) = NativeNeonSha3::new() {
            TAG.store(TAG_NEON, Ordering::Relaxed);
            Backend::NeonSha3(t)
        } else if let Some(t) = NativeNeon::new() {
            TAG.store(TAG_NEON, Ordering::Relaxed);
            Backend::Neon(t)
        } else {
            TAG.store(TAG_SCALAR, Ordering::Relaxed);
            Backend::Scalar
        };
        *BACKEND.get_or_init(|| b)
    }

    #[inline(always)]
    fn tag() -> u8 {
        let t = TAG.load(Ordering::Relaxed);
        if t != TAG_UNINIT {
            return t;
        }
        let _ = init();
        TAG.load(Ordering::Relaxed)
    }

    #[inline(always)]
    pub(super) fn has_simd() -> bool {
        tag() == TAG_NEON
    }

    #[inline(always)]
    pub(super) fn exec_simd<O, R>(op: O) -> Option<R>
    where
        O: Operation<NativeArmV9, Output = R>
            + Operation<NativeNeonSha3, Output = R>
            + Operation<NativeNeon, Output = R>,
    {
        let b = match BACKEND.get() {
            Some(&b) => b,
            None => init(),
        };
        match b {
            Backend::ArmV9(t) => Some(t.execute(op)),
            Backend::NeonSha3(t) => Some(t.execute(op)),
            Backend::Neon(t) => Some(t.execute(op)),
            Backend::Scalar => None,
        }
    }

    // Lean single-element runtime-dispatched PMULL helpers for hot scalar
    // calls (`F128::mul`, `F128::square`, `ProductSum::add`, `ProductSum::sum`)
    // that avoid `OnceLock` acquire barriers, 4-way dispatch switches, and
    // GPR->NEON round-trips on inputs already passed in general registers.

    #[target_feature(enable = "neon,aes")]
    pub(super) unsafe fn mul_128(a: u128, b: u128) -> u128 {
        let a0 = a as u64;
        let a1 = (a >> 64) as u64;
        let b0 = b as u64;
        let b1 = (b >> 64) as u64;
        let lo = vmull_p64(a0, b0);
        let hi = vmull_p64(a1, b1);
        let mid = vmull_p64(a0 ^ a1, b0 ^ b1);
        let cross = mid ^ lo ^ hi;
        let upper = vmull_p64((hi >> 64) as u64, 0x87);
        let m = cross ^ upper;
        let lower = vmull_p64(hi as u64 ^ (m >> 64) as u64, 0x87);
        lo ^ lower ^ (m << 64)
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) unsafe fn square_128(a: u128) -> u128 {
        let a0 = a as u64;
        let a1 = (a >> 64) as u64;
        let lo = vmull_p64(a0, a0);
        let hi = vmull_p64(a1, a1);
        let upper = vmull_p64((hi >> 64) as u64, 0x87);
        let lower = vmull_p64(hi as u64 ^ (upper >> 64) as u64, 0x87);
        lo ^ lower ^ (upper << 64)
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) unsafe fn add_product_kara(acc: &mut [u128; 3], a: u128, b: u128) {
        let a0 = a as u64;
        let a1 = (a >> 64) as u64;
        let b0 = b as u64;
        let b1 = (b >> 64) as u64;
        acc[0] ^= vmull_p64(a0, b0);
        acc[1] ^= vmull_p64(a0 ^ a1, b0 ^ b1);
        acc[2] ^= vmull_p64(a1, b1);
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) unsafe fn reduce_karatsuba_128(parts: [u128; 3]) -> u128 {
        let lo = parts[0];
        let hi = parts[2];
        let cross = parts[1] ^ lo ^ hi;
        let upper = vmull_p64((hi >> 64) as u64, 0x87);
        let m = cross ^ upper;
        let lower = vmull_p64(hi as u64 ^ (m >> 64) as u64, 0x87);
        lo ^ lower ^ (m << 64)
    }
}

#[inline(always)]
pub(crate) fn opt_f_enabled() -> bool {
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    {
        use_opt_aarch64()
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    {
        rt_aarch64::has_simd()
    }
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        rt_x86::has_pclmul()
    }
    #[cfg(not(any(
        all(target_arch = "x86_64", target_endian = "little", feature = "std"),
        all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        ),
        all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little",
            feature = "std",
            not(target_feature = "aes")
        )
    )))]
    {
        false
    }
}

#[inline(always)]
pub(crate) fn fused_bind_batch_enabled() -> bool {
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    {
        use_opt_aarch64()
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    {
        rt_aarch64::has_simd()
    }
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        rt_x86::has_wide_simd()
    }
    #[cfg(not(any(
        all(target_arch = "x86_64", target_endian = "little", feature = "std"),
        all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        ),
        all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little",
            feature = "std",
            not(target_feature = "aes")
        )
    )))]
    {
        false
    }
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_feature = "aes",
    target_endian = "little"
))]
#[inline(always)]
const fn use_opt_aarch64() -> bool {
    true
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct F128(u128);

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

    /// The bytes that [`Self::to_bytes`] gives for each of `fields` in turn,
    /// read from where the fields lie.
    #[cfg(any(
        all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little"
        ),
        all(target_arch = "x86_64", target_endian = "little", feature = "std")
    ))]
    #[allow(unsafe_code, dead_code)]
    pub(crate) fn slice_bytes(fields: &[Self]) -> &[u8] {
        // SAFETY: the type is a transparent `u128`, which has no padding and
        // whose bytes in memory are its little-endian encoding on these
        // targets. The length in bytes is that of the slice, and `u8` has no
        // alignment to keep.
        unsafe { core::slice::from_raw_parts(fields.as_ptr().cast(), size_of_val(fields)) }
    }

    #[inline(always)]
    #[allow(unsafe_code, dead_code)]
    pub(crate) fn slice_as_u128(fields: &[Self]) -> &[u128] {
        // SAFETY: `F128` is `#[repr(transparent)]` over `u128`.
        unsafe { core::slice::from_raw_parts(fields.as_ptr().cast(), fields.len()) }
    }

    #[inline(always)]
    #[allow(unsafe_code, dead_code)]
    pub(crate) fn slice_as_u128_mut(fields: &mut [Self]) -> &mut [u128] {
        // SAFETY: `F128` is `#[repr(transparent)]` over `u128`.
        unsafe { core::slice::from_raw_parts_mut(fields.as_mut_ptr().cast(), fields.len()) }
    }

    #[inline(always)]
    #[allow(unsafe_code, dead_code)]
    pub(crate) fn pairs_as_u128(pairs: &[[Self; 2]]) -> &[u128] {
        // SAFETY: `[F128; 2]` has the exact layout of two contiguous `u128`s.
        unsafe { core::slice::from_raw_parts(pairs.as_ptr().cast(), pairs.len() * 2) }
    }

    #[inline(always)]
    #[allow(unsafe_code, dead_code)]
    pub(crate) fn pairs_as_u128_mut(pairs: &mut [[Self; 2]]) -> &mut [[u128; 2]] {
        // SAFETY: `[F128; 2]` has the exact layout of `[u128; 2]`.
        unsafe { core::slice::from_raw_parts_mut(pairs.as_mut_ptr().cast(), pairs.len()) }
    }

    #[inline(always)]
    #[allow(unsafe_code, dead_code)]
    pub(crate) fn array8_as_u128(arr: &[Self; 8]) -> &[u128; 8] {
        // SAFETY: `F128` is `#[repr(transparent)]` over `u128`.
        unsafe { &*arr.as_ptr().cast::<[u128; 8]>() }
    }

    #[inline(always)]
    #[allow(unsafe_code, dead_code)]
    pub(crate) fn array8x8_as_u128(arr: &[[Self; 8]; 8]) -> &[[u128; 8]; 8] {
        // SAFETY: `F128` is `#[repr(transparent)]` over `u128`.
        unsafe { &*arr.as_ptr().cast::<[[u128; 8]; 8]>() }
    }

    #[inline(always)]
    #[allow(unsafe_code, dead_code)]
    pub(crate) fn lookup_as_u128(arr: &[Self; 256]) -> &[u128; 256] {
        // SAFETY: `F128` is `#[repr(transparent)]` over `u128`.
        unsafe { &*arr.as_ptr().cast::<[u128; 256]>() }
    }

    pub(crate) fn from_bytes(bytes: [u8; 16]) -> Self {
        Self(u128::from_le_bytes(bytes))
    }

    #[inline(always)]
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
        #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return Self(unsafe { x86::square_128(self.0) });
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        ))]
        if use_opt_aarch64() {
            // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
            return Self(unsafe { aarch64::square_128(self.0) });
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little",
            feature = "std",
            not(target_feature = "aes")
        ))]
        if rt_aarch64::has_simd() {
            // SAFETY: `rt_aarch64::has_simd()` verified NEON + AES/PMULL at runtime.
            return Self(unsafe { rt_aarch64::square_128(self.0) });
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
        #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return Self(unsafe { x86::inverse_128(self.0) });
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        ))]
        if use_opt_aarch64() {
            // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
            return Self(unsafe { aarch64::inverse_128(self.0) });
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little",
            feature = "std",
            not(target_feature = "aes")
        ))]
        if let Some(res) = rt_aarch64::exec_simd(simd::Inverse128 { a: self.0 }) {
            return Self(res);
        }
        self.pow(u128::MAX - 1)
    }

    /// The polynomial, when its degree is below 64.
    #[inline(always)]
    pub(super) fn low_limb(self) -> Option<u64> {
        (self.0 >> 64 == 0).then_some(self.0 as u64)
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
        #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return Self(unsafe { x86::mul_128(self.0, rhs.0) });
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        ))]
        if use_opt_aarch64() {
            // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
            return Self(unsafe { aarch64::mul_128(self.0, rhs.0) });
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little",
            feature = "std",
            not(target_feature = "aes")
        ))]
        if rt_aarch64::has_simd() {
            // SAFETY: `rt_aarch64::has_simd()` verified NEON + AES/PMULL at runtime.
            return Self(unsafe { rt_aarch64::mul_128(self.0, rhs.0) });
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

#[inline(always)]
fn product_parts(left: F128, right: F128) -> [u128; 3] {
    let a = left.0 as u64;
    let b = (left.0 >> 64) as u64;
    let c = right.0 as u64;
    let d = (right.0 >> 64) as u64;
    [carryless(a, c), carryless(a ^ b, c ^ d), carryless(b, d)]
}

#[inline(always)]
fn reduce_product([low, middle, high]: [u128; 3]) -> u128 {
    let cross = middle ^ low ^ high;
    reduce(low ^ (cross << 64), high ^ (cross >> 64))
}

/// Expose independent carryless products before the dependent reductions.
#[inline(always)]
#[allow(unsafe_code)]
pub(crate) fn independent_products<const N: usize>(a: [F128; N], b: [F128; N]) -> [F128; N] {
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if N >= 2
            && let Some(out) = rt_x86::exec_simd(simd::IndependentProducts {
                a: a.map(F128::bits),
                b: b.map(F128::bits),
            })
        {
            return out.map(F128::from_bits);
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return unsafe { x86::independent_products_128::<N>(a, b) };
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        return unsafe { aarch64::independent_products::<N>(a, b) };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if let Some(out) = rt_aarch64::exec_simd(simd::IndependentProducts {
        a: a.map(F128::bits),
        b: b.map(F128::bits),
    }) {
        return out.map(F128::from_bits);
    }
    let parts: [[u128; 3]; N] = core::array::from_fn(|i| product_parts(a[i], b[i]));
    parts.map(|p| F128(reduce_product(p)))
}

/// Products with a polynomial of degree below 64. The two limb products
/// overlap in one limb and spill one more, which a single fold reduces.
#[inline(always)]
#[allow(unsafe_code)]
pub(super) fn low_limb_products<const N: usize>(a: [F128; N], low: u64) -> [F128; N] {
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    if let Some(out) = rt_x86::exec_simd(simd::LowLimbProducts {
        a: a.map(F128::bits),
        low,
    }) {
        return out.map(F128::from_bits);
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        return unsafe { aarch64::low_limb_products::<N>(a, low) };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if let Some(out) = rt_aarch64::exec_simd(simd::LowLimbProducts {
        a: a.map(F128::bits),
        low,
    }) {
        return out.map(F128::from_bits);
    }
    a.map(|a| F128(low_limb_product(a.0, low)))
}

#[inline(always)]
fn low_limb_product(a: u128, low: u64) -> u128 {
    let lower = carryless(a as u64, low);
    let upper = carryless((a >> 64) as u64, low);
    // The spill has at most 63 bits, so its fold stays below X^128.
    lower ^ (upper << 64) ^ carryless((upper >> 64) as u64, 0x87)
}

/// Accumulate the three parts from the active multiplication backend
/// and reduce once. Each backend combines the middle term differently.
#[repr(transparent)]
#[derive(Default)]
pub(super) struct ProductSum([u128; 3]);

impl ProductSum {
    /// Two products share one vector XOR into each of the three accumulators.
    #[inline]
    #[allow(unsafe_code)]
    pub(crate) fn add_pairs(&mut self, a: &[F128], b: &[F128]) {
        assert_eq!(a.len(), b.len());
        #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
        {
            if a.len() >= 2
                && rt_x86::exec_simd(simd::AddPairs {
                    acc: &mut self.0,
                    a: F128::slice_as_u128(a),
                    b: F128::slice_as_u128(b),
                })
                .is_some()
            {
                return;
            }
            if rt_x86::has_pclmul() {
                // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
                unsafe {
                    x86::add_pairs_128(&mut self.0, a, b);
                }
                return;
            }
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        ))]
        if use_opt_aarch64() {
            // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
            unsafe {
                aarch64::add_pairs(&mut self.0, a, b);
            }
            return;
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little",
            feature = "std",
            not(target_feature = "aes")
        ))]
        if rt_aarch64::exec_simd(simd::AddPairs {
            acc: &mut self.0,
            a: F128::slice_as_u128(a),
            b: F128::slice_as_u128(b),
        })
        .is_some()
        {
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
        #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::add_product_128(&mut self.0, left, right);
            }
            return;
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        ))]
        if use_opt_aarch64() {
            // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
            unsafe {
                aarch64::add_product(&mut self.0, left, right);
            }
            return;
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little",
            feature = "std",
            not(target_feature = "aes")
        ))]
        if rt_aarch64::has_simd() {
            // SAFETY: `rt_aarch64::has_simd()` verified NEON + AES/PMULL at runtime.
            unsafe {
                rt_aarch64::add_product_kara(&mut self.0, left.0, right.0);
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
        #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return F128(unsafe { x86::reduce_karatsuba_128(self.0) });
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        ))]
        if use_opt_aarch64() {
            // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
            return F128(unsafe { aarch64::reduce_schoolbook_128(self.0) });
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little",
            feature = "std",
            not(target_feature = "aes")
        ))]
        if rt_aarch64::has_simd() {
            // SAFETY: `rt_aarch64::has_simd()` verified NEON + AES/PMULL at runtime.
            return F128(unsafe { rt_aarch64::reduce_karatsuba_128(self.0) });
        }
        F128(reduce_product(self.0))
    }

    #[inline(always)]
    #[cfg(any(
        all(target_arch = "x86_64", target_endian = "little", feature = "std"),
        all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        )
    ))]
    pub(crate) fn raw_mut(&mut self) -> &mut [u128; 3] {
        &mut self.0
    }

    #[inline(always)]
    #[allow(unsafe_code, dead_code)]
    fn array8_raw_mut(arr: &mut [Self; 8]) -> &mut [[u128; 3]; 8] {
        // SAFETY: `ProductSum` is `#[repr(transparent)]` over `[u128; 3]`.
        unsafe { &mut *arr.as_mut_ptr().cast::<[[u128; 3]; 8]>() }
    }

    #[inline(always)]
    #[allow(unsafe_code, dead_code)]
    fn array8x8_raw_mut(arr: &mut [[Self; 8]; 8]) -> &mut [[[u128; 3]; 8]; 8] {
        // SAFETY: `ProductSum` is `#[repr(transparent)]` over `[u128; 3]`.
        unsafe { &mut *arr.as_mut_ptr().cast::<[[[u128; 3]; 8]; 8]>() }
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

#[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
#[allow(unsafe_code)]
#[inline(always)]
fn carryless(a: u64, b: u64) -> u128 {
    use core::arch::x86_64::{_mm_clmulepi64_si128, _mm_cvtsi64_si128};
    // SAFETY: x86_64 provides SSE2 and pclmulqdq is enabled above.
    unsafe {
        let product =
            _mm_clmulepi64_si128::<0>(_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64));
        core::mem::transmute::<_, u128>(product)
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
    all(target_arch = "x86_64", target_feature = "pclmulqdq"),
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

pub(super) fn dot(left: &[F128], right: &[F128]) -> F128 {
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

// Select a batch kernel using the build target’s guaranteed CPU features.
//
// The kernels that write to a slice stay out of line. A caller such as
// `NovelBasis::scaled_at_into` passes one stage's output as the next
// stage's input. With the kernel inlined into that loop, the optimizer
// applied "`src` and `dst` do not alias", which holds within one call, to
// two different passes of the loop, and hoisted the next stage's load out
// of the loop, above this stage's store. Behind a call the fact covers one
// call only.

#[cfg(any(
    all(target_arch = "x86_64", target_endian = "little", feature = "std"),
    all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    )
))]
fn with_u128_rows<R>(rows: &[Vec<F128>], f: impl FnOnce(&[&[u128]]) -> R) -> R {
    if rows.len() <= 16 {
        let mut refs: [&[u128]; 16] = [&[]; 16];
        for (slot, row) in refs.iter_mut().zip(rows) {
            *slot = F128::slice_as_u128(row);
        }
        f(&refs[..rows.len()])
    } else {
        let refs: Vec<&[u128]> = rows.iter().map(|r| F128::slice_as_u128(r)).collect();
        f(&refs)
    }
}

#[cfg(any(
    all(target_arch = "x86_64", target_endian = "little", feature = "std"),
    all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    )
))]
fn with_u128_row_slices<R>(rows: &[&[F128]], f: impl FnOnce(&[&[u128]]) -> R) -> R {
    if rows.len() <= 16 {
        let mut refs: [&[u128]; 16] = [&[]; 16];
        for (slot, row) in refs.iter_mut().zip(rows) {
            *slot = F128::slice_as_u128(row);
        }
        f(&refs[..rows.len()])
    } else {
        let refs: Vec<&[u128]> = rows.iter().map(|r| F128::slice_as_u128(r)).collect();
        f(&refs)
    }
}

#[cfg(any(
    all(target_arch = "x86_64", target_endian = "little", feature = "std"),
    all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    )
))]
fn with_u128_twiddles<R>(twiddles: &[Vec<F128>], f: impl FnOnce(&[&[u128]]) -> R) -> R {
    if twiddles.len() <= 32 {
        let mut refs: [&[u128]; 32] = [&[]; 32];
        for (slot, row) in refs.iter_mut().zip(twiddles) {
            *slot = F128::slice_as_u128(row);
        }
        f(&refs[..twiddles.len()])
    } else {
        let refs: Vec<&[u128]> = twiddles.iter().map(|r| F128::slice_as_u128(r)).collect();
        f(&refs)
    }
}

#[cfg(any(
    all(target_arch = "x86_64", target_endian = "little", feature = "std"),
    all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    )
))]
fn with_u128_factors<R>(
    factors: &[(Vec<F128>, Vec<F128>)],
    f: impl FnOnce(&[(&[u128], &[u128])]) -> R,
) -> R {
    if factors.len() <= 16 {
        let mut refs: [(&[u128], &[u128]); 16] = [(&[], &[]); 16];
        for (slot, (outer, powers)) in refs.iter_mut().zip(factors) {
            *slot = (F128::slice_as_u128(outer), F128::slice_as_u128(powers));
        }
        f(&refs[..factors.len()])
    } else {
        let refs: Vec<(&[u128], &[u128])> = factors
            .iter()
            .map(|(outer, powers)| (F128::slice_as_u128(outer), F128::slice_as_u128(powers)))
            .collect();
        f(&refs)
    }
}

#[cfg(any(
    all(target_arch = "x86_64", target_endian = "little", feature = "std"),
    all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    )
))]
fn with_u128_factor_slices<R>(
    factors: &[(&[F128], &[F128])],
    f: impl FnOnce(&[(&[u128], &[u128])]) -> R,
) -> R {
    if factors.len() <= 16 {
        let mut refs: [(&[u128], &[u128]); 16] = [(&[], &[]); 16];
        for (slot, &(outer, powers)) in refs.iter_mut().zip(factors) {
            *slot = (F128::slice_as_u128(outer), F128::slice_as_u128(powers));
        }
        f(&refs[..factors.len()])
    } else {
        let refs: Vec<(&[u128], &[u128])> = factors
            .iter()
            .map(|&(outer, powers)| (F128::slice_as_u128(outer), F128::slice_as_u128(powers)))
            .collect();
        f(&refs)
    }
}

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn mul_slices(a: &[F128], b: &[F128], out: &mut [F128]) {
    assert_eq!(a.len(), b.len());
    assert_eq!(a.len(), out.len());
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if a.len() >= 2
            && rt_x86::exec_simd(simd::MulSlices {
                a: F128::slice_as_u128(a),
                b: F128::slice_as_u128(b),
                out: F128::slice_as_u128_mut(out),
            })
            .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::mul_slices_128(a, b, out);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::mul_slices(a, b, out);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::MulSlices {
        a: F128::slice_as_u128(a),
        b: F128::slice_as_u128(b),
        out: F128::slice_as_u128_mut(out),
    })
    .is_some()
    {
        return;
    }
    for ((&x, &y), o) in a.iter().zip(b).zip(out) {
        *o = x * y;
    }
}

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn mul_assign_slice(a: &mut [F128], b: &[F128]) {
    assert_eq!(a.len(), b.len());
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if a.len() >= 2
            && rt_x86::exec_simd(simd::MulAssignSlice {
                a: F128::slice_as_u128_mut(a),
                b: F128::slice_as_u128(b),
            })
            .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::mul_assign_slice_128(a, b);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::mul_assign_slice(a, b);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::MulAssignSlice {
        a: F128::slice_as_u128_mut(a),
        b: F128::slice_as_u128(b),
    })
    .is_some()
    {
        return;
    }
    for (x, &y) in a.iter_mut().zip(b) {
        *x *= y;
    }
}

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn square_slice(src: &[F128], dst: &mut [F128]) {
    assert_eq!(src.len(), dst.len());
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if src.len() >= 2
            && rt_x86::exec_simd(simd::SquareSlice {
                src: F128::slice_as_u128(src),
                dst: F128::slice_as_u128_mut(dst),
            })
            .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::square_slice_128(src, dst);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::square_slice(src, dst);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::SquareSlice {
        src: F128::slice_as_u128(src),
        dst: F128::slice_as_u128_mut(dst),
    })
    .is_some()
    {
        return;
    }
    for (&x, o) in src.iter().zip(dst) {
        *o = x.square();
    }
}

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn mul_scalar_into(src: &[F128], dst: &mut [F128], scalar: F128) {
    assert_eq!(src.len(), dst.len());
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if src.len() >= 2
            && rt_x86::exec_simd(simd::MulScalarInto {
                src: F128::slice_as_u128(src),
                dst: F128::slice_as_u128_mut(dst),
                scalar: scalar.0,
            })
            .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::mul_scalar_into_128(src, dst, scalar);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::mul_scalar_into(src, dst, scalar);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::MulScalarInto {
        src: F128::slice_as_u128(src),
        dst: F128::slice_as_u128_mut(dst),
        scalar: scalar.0,
    })
    .is_some()
    {
        return;
    }
    for (&x, o) in src.iter().zip(dst) {
        *o = x * scalar;
    }
}

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn mul_scalar_in_place(data: &mut [F128], scalar: F128) {
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if data.len() >= 2
            && rt_x86::exec_simd(simd::MulScalarInPlace {
                data: F128::slice_as_u128_mut(data),
                scalar: scalar.0,
            })
            .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::mul_scalar_in_place_128(data, scalar);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::mul_scalar_in_place(data, scalar);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::MulScalarInPlace {
        data: F128::slice_as_u128_mut(data),
        scalar: scalar.0,
    })
    .is_some()
    {
        return;
    }
    for x in data {
        *x *= scalar;
    }
}

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn mul_and_xor_scalar(lo: &mut [F128], hi: &mut [F128], scalar: F128) {
    assert_eq!(lo.len(), hi.len());
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if lo.len() >= 2
            && rt_x86::exec_simd(simd::MulAndXorScalar {
                lo: F128::slice_as_u128_mut(lo),
                hi: F128::slice_as_u128_mut(hi),
                scalar: scalar.0,
            })
            .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::mul_and_xor_scalar_128(lo, hi, scalar);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::mul_and_xor_scalar(lo, hi, scalar);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::MulAndXorScalar {
        lo: F128::slice_as_u128_mut(lo),
        hi: F128::slice_as_u128_mut(hi),
        scalar: scalar.0,
    })
    .is_some()
    {
        return;
    }
    for (l, h) in lo.iter_mut().zip(hi) {
        let p = *l * scalar;
        *l += p;
        *h = p;
    }
}

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn mul_add_scalar_into(lo: &[F128], hi: &[F128], out: &mut [F128], scalar: F128) {
    assert_eq!(lo.len(), hi.len());
    assert_eq!(lo.len(), out.len());
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if lo.len() >= 2
            && rt_x86::exec_simd(simd::MulAddScalarInto {
                lo: F128::slice_as_u128(lo),
                hi: F128::slice_as_u128(hi),
                out: F128::slice_as_u128_mut(out),
                scalar: scalar.0,
            })
            .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::mul_add_scalar_into_128(lo, hi, out, scalar);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::mul_add_scalar_into(lo, hi, out, scalar);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::MulAddScalarInto {
        lo: F128::slice_as_u128(lo),
        hi: F128::slice_as_u128(hi),
        out: F128::slice_as_u128_mut(out),
        scalar: scalar.0,
    })
    .is_some()
    {
        return;
    }
    for ((&l, &h), o) in lo.iter().zip(hi).zip(out) {
        *o = l + h * scalar;
    }
}

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn bind_pairs_in_place(values: &mut [F128], x: F128) {
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if values.len() >= 4
            && rt_x86::exec_simd(simd::BindPairsInPlace {
                values: F128::slice_as_u128_mut(values),
                x: x.0,
            })
            .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::bind_pairs_128(values, x);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::bind_pairs_in_place(values, x);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::BindPairsInPlace {
        values: F128::slice_as_u128_mut(values),
        x: x.0,
    })
    .is_some()
    {
        return;
    }
    for i in 0..values.len() / 2 {
        values[i] = interpolate(values[2 * i], values[2 * i + 1], x);
    }
}

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn bind_halves_in_place(lo: &mut [F128], hi: &[F128], x: F128) {
    assert_eq!(lo.len(), hi.len());
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if lo.len() >= 2
            && rt_x86::exec_simd(simd::BindHalvesInPlace {
                lo: F128::slice_as_u128_mut(lo),
                hi: F128::slice_as_u128(hi),
                x: x.0,
            })
            .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::bind_halves_128(lo, hi, x);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::bind_halves_in_place(lo, hi, x);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::BindHalvesInPlace {
        lo: F128::slice_as_u128_mut(lo),
        hi: F128::slice_as_u128(hi),
        x: x.0,
    })
    .is_some()
    {
        return;
    }
    for (l, &h) in lo.iter_mut().zip(hi) {
        *l = interpolate(*l, h, x);
    }
}

#[allow(unsafe_code)]
pub(crate) fn sumcheck_dot_round(a: &[F128], b: &[F128]) -> [F128; 2] {
    assert_eq!(a.len(), b.len());
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if a.len() >= 4
            && let Some(res) = rt_x86::exec_simd(simd::SumcheckDotRound {
                a: F128::slice_as_u128(a),
                b: F128::slice_as_u128(b),
            })
        {
            return res.map(F128::from_bits);
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return unsafe { x86::sumcheck_dot_round_128(a, b) };
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        return unsafe { aarch64::sumcheck_dot_round(a, b) };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if let Some(res) = rt_aarch64::exec_simd(simd::SumcheckDotRound {
        a: F128::slice_as_u128(a),
        b: F128::slice_as_u128(b),
    }) {
        return res.map(F128::from_bits);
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

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn fold_sumcheck_dot_round(
    left: &mut [F128],
    right: &mut [F128],
    at: F128,
) -> [F128; 2] {
    assert_eq!(left.len(), right.len());
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if left.len() >= 8
            && let Some(res) = rt_x86::exec_simd(simd::FoldSumcheckDotRound {
                left: F128::slice_as_u128_mut(left),
                right: F128::slice_as_u128_mut(right),
                at: at.0,
            })
        {
            return res.map(F128::from_bits);
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return unsafe { x86::fold_sumcheck_dot_round_128(left, right, at) };
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        return unsafe { aarch64::fold_sumcheck_dot_round(left, right, at) };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if let Some(res) = rt_aarch64::exec_simd(simd::FoldSumcheckDotRound {
        left: F128::slice_as_u128_mut(left),
        right: F128::slice_as_u128_mut(right),
        at: at.0,
    }) {
        return res.map(F128::from_bits);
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

#[allow(unsafe_code)]
pub(crate) fn dot_interleaved_pairs(pairs: &[[F128; 2]], weights: &[F128]) -> [F128; 2] {
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if pairs.len() >= 2
            && weights.len() >= 2
            && let Some(res) = rt_x86::exec_simd(simd::DotInterleavedPairs {
                pairs: F128::pairs_as_u128(pairs),
                weights: F128::slice_as_u128(weights),
            })
        {
            return res.map(F128::from_bits);
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return unsafe { x86::dot_interleaved_pairs_128(pairs, weights) };
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        return unsafe { aarch64::dot_interleaved_pairs(pairs, weights) };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if let Some(res) = rt_aarch64::exec_simd(simd::DotInterleavedPairs {
        pairs: F128::pairs_as_u128(pairs),
        weights: F128::slice_as_u128(weights),
    }) {
        return res.map(F128::from_bits);
    }
    let mut sums: [ProductSum; 2] = Default::default();
    for (pair, &b) in pairs.iter().zip(weights) {
        sums[0].add(pair[0], b);
        sums[1].add(pair[1], b);
    }
    sums.map(ProductSum::sum)
}

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn batch_weights_kernel(weights: &mut [F128], gamma: &[F128], rows: &[Vec<F128>]) {
    assert_eq!(gamma.len(), rows.len() + 1);
    assert!(rows.iter().all(|row| row.len() == weights.len()));
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if weights.len() >= 2 && rt_x86::has_wide_simd() {
            let ran = with_u128_rows(rows, |row_refs| {
                rt_x86::exec_simd(simd::BatchWeights {
                    weights: F128::slice_as_u128_mut(weights),
                    gamma: F128::slice_as_u128(gamma),
                    rows: row_refs,
                })
                .is_some()
            });
            if ran {
                return;
            }
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::batch_weights_128(weights, gamma, rows);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::batch_weights(weights, gamma, rows);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::has_simd() {
        with_u128_rows(rows, |row_refs| {
            rt_aarch64::exec_simd(simd::BatchWeights {
                weights: F128::slice_as_u128_mut(weights),
                gamma: F128::slice_as_u128(gamma),
                rows: row_refs,
            });
        });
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

#[inline(never)]
#[allow(unsafe_code)]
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
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if rt_x86::has_wide_simd() {
            let ran = with_u128_factors(factors, |factor_refs| {
                rt_x86::exec_simd(simd::BatchInterleaved {
                    weights: F128::slice_as_u128_mut(weights),
                    gamma0: gamma0.0,
                    factors: factor_refs,
                    lanes,
                })
                .is_some()
            });
            if ran {
                return;
            }
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::batch_interleaved_128(weights, gamma0, factors, lanes);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::batch_interleaved(weights, gamma0, factors, lanes);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::has_simd() {
        with_u128_factors(factors, |factor_refs| {
            rt_aarch64::exec_simd(simd::BatchInterleaved {
                weights: F128::slice_as_u128_mut(weights),
                gamma0: gamma0.0,
                factors: factor_refs,
                lanes,
            });
        });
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

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn bind_and_batch_weights(
    weights: &mut [F128],
    x: F128,
    gamma: &[F128],
    rows: &[&[F128]],
) {
    let half = weights.len() / 2;
    assert_eq!(gamma.len(), rows.len() + 1);
    assert!(rows.iter().all(|row| row.len() == half));
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if rt_x86::has_wide_simd() {
            let ran = with_u128_row_slices(rows, |row_refs| {
                rt_x86::exec_simd(simd::BindAndBatchWeights {
                    weights: F128::slice_as_u128_mut(weights),
                    x: x.0,
                    gamma: F128::slice_as_u128(gamma),
                    rows: row_refs,
                })
                .is_some()
            });
            if ran {
                return;
            }
        }
        if rt_x86::has_pclmul() {
            bind_pairs_in_place(weights, x);
            let owned_rows: Vec<Vec<F128>> = rows.iter().map(|row| row.to_vec()).collect();
            batch_weights_kernel(&mut weights[..half], gamma, &owned_rows);
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL,
        // and the assertions above validate `gamma.len()` and every row length.
        unsafe {
            aarch64::bind_and_batch_weights(weights, x, gamma, rows);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::has_simd() {
        with_u128_row_slices(rows, |row_refs| {
            rt_aarch64::exec_simd(simd::BindAndBatchWeights {
                weights: F128::slice_as_u128_mut(weights),
                x: x.0,
                gamma: F128::slice_as_u128(gamma),
                rows: row_refs,
            });
        });
        return;
    }
    let (&weight, coefficients) = gamma.split_first().unwrap();
    let c_odd = weight * x;
    let c_even = weight + c_odd;
    for i in 0..half {
        let mut sum = ProductSum::default();
        sum.add(c_even, weights[2 * i]);
        sum.add(c_odd, weights[2 * i + 1]);
        for (&coefficient, row) in coefficients.iter().zip(rows) {
            sum.add(coefficient, row[i]);
        }
        weights[i] = sum.sum();
    }
}

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn bind_and_batch_interleaved(
    weights: &mut [F128],
    x: F128,
    gamma0: F128,
    factors: &[(&[F128], &[F128])],
    lanes: usize,
) {
    let half = weights.len() / 2;
    assert!(lanes > 0 && weights.len().is_multiple_of(2 * lanes));
    assert!(
        factors
            .iter()
            .all(|(outer, powers)| outer.len() >= half / lanes && powers.len() >= lanes)
    );
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if rt_x86::has_wide_simd() {
            let ran = with_u128_factor_slices(factors, |factor_refs| {
                rt_x86::exec_simd(simd::BindAndBatchInterleaved {
                    weights: F128::slice_as_u128_mut(weights),
                    x: x.0,
                    gamma0: gamma0.0,
                    factors: factor_refs,
                    lanes,
                })
                .is_some()
            });
            if ran {
                return;
            }
        }
        if rt_x86::has_pclmul() {
            bind_pairs_in_place(weights, x);
            let owned_factors: Vec<(Vec<F128>, Vec<F128>)> = factors
                .iter()
                .map(|(outer, powers)| (outer.to_vec(), powers.to_vec()))
                .collect();
            batch_interleaved_kernel(&mut weights[..half], gamma0, &owned_factors, lanes);
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL,
        // and the assertions above validate `lanes`, `weights.len()`, and all factor lengths.
        unsafe {
            aarch64::bind_and_batch_interleaved(weights, x, gamma0, factors, lanes);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::has_simd() {
        with_u128_factor_slices(factors, |factor_refs| {
            rt_aarch64::exec_simd(simd::BindAndBatchInterleaved {
                weights: F128::slice_as_u128_mut(weights),
                x: x.0,
                gamma0: gamma0.0,
                factors: factor_refs,
                lanes,
            });
        });
        return;
    }
    let c_odd = gamma0 * x;
    let c_even = gamma0 + c_odd;
    let rows = half / lanes;
    for i in 0..rows {
        let row_base = i * lanes;
        for j in 0..lanes {
            let idx = row_base + j;
            let mut sum = ProductSum::default();
            sum.add(c_even, weights[2 * idx]);
            sum.add(c_odd, weights[2 * idx + 1]);
            for &(outer, powers) in factors {
                sum.add(outer[i], powers[j]);
            }
            weights[idx] = sum.sum();
        }
    }
}

#[allow(unsafe_code)]
pub(crate) fn deep_eval_and_sumcheck(
    message: &[F128],
    weights: &[F128],
    deep_rows: &[&[F128]],
    deep_out: &mut [[F128; 2]],
) -> [F128; 2] {
    assert_eq!(message.len(), weights.len());
    assert!(message.len().is_multiple_of(2));
    assert_eq!(deep_out.len(), deep_rows.len());
    let pairs_len = message.len() / 2;
    assert!(deep_rows.iter().all(|row| row.len() == pairs_len));
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    if rt_x86::has_wide_simd() {
        let res = with_u128_row_slices(deep_rows, |row_refs| {
            rt_x86::exec_simd(simd::DeepEvalAndSumcheck {
                message: F128::slice_as_u128(message),
                weights: F128::slice_as_u128(weights),
                deep_rows: row_refs,
                deep_out: F128::pairs_as_u128_mut(deep_out),
            })
        });
        if let Some(res) = res {
            return res.map(F128::from_bits);
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL,
        // and the assertions above validate all slice lengths.
        return unsafe { aarch64::deep_eval_and_sumcheck(message, weights, deep_rows, deep_out) };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::has_simd() {
        let res = with_u128_row_slices(deep_rows, |row_refs| {
            rt_aarch64::exec_simd(simd::DeepEvalAndSumcheck {
                message: F128::slice_as_u128(message),
                weights: F128::slice_as_u128(weights),
                deep_rows: row_refs,
                deep_out: F128::pairs_as_u128_mut(deep_out),
            })
        });
        if let Some(res) = res {
            return res.map(F128::from_bits);
        }
    }
    let (pairs, _) = message.as_chunks::<2>();
    for (dst, row) in deep_out.iter_mut().zip(deep_rows) {
        *dst = dot_interleaved_pairs(pairs, row);
    }
    sumcheck_dot_round(message, weights)
}

#[allow(unsafe_code)]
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
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if low.len() >= 2
            && let Some(res) = rt_x86::exec_simd(simd::GkrEvalBlock {
                low: F128::slice_as_u128(low),
                a0: F128::slice_as_u128(a0),
                a1: F128::slice_as_u128(a1),
                b0: F128::slice_as_u128(b0),
                b1: F128::slice_as_u128(b1),
                send_one,
            })
        {
            return res.map(F128::from_bits);
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return unsafe { x86::gkr_eval_block_128(low, a0, a1, b0, b1, send_one) };
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: The target guarantees little-endian AArch64 NEON + AES/PMULL.
        // Each input covers the prefix of length `low.len()`.
        return unsafe { aarch64::gkr_eval_block(low, a0, a1, b0, b1, send_one) };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if let Some(res) = rt_aarch64::exec_simd(simd::GkrEvalBlock {
        low: F128::slice_as_u128(low),
        a0: F128::slice_as_u128(a0),
        a1: F128::slice_as_u128(a1),
        b0: F128::slice_as_u128(b0),
        b1: F128::slice_as_u128(b1),
        send_one,
    }) {
        return res.map(F128::from_bits);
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

#[inline(never)]
#[allow(clippy::too_many_arguments, unsafe_code)]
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
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if low.len() >= 2
            && let Some(res) = rt_x86::exec_simd(simd::GkrFoldRoundBlock {
                low: F128::slice_as_u128(low),
                a0: F128::slice_as_u128_mut(a0),
                a1: F128::slice_as_u128_mut(a1),
                b0: F128::slice_as_u128_mut(b0),
                b1: F128::slice_as_u128_mut(b1),
                a2: F128::slice_as_u128(a2),
                a3: F128::slice_as_u128(a3),
                b2: F128::slice_as_u128(b2),
                b3: F128::slice_as_u128(b3),
                challenge: challenge.0,
                send_one,
            })
        {
            return res.map(F128::from_bits);
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return unsafe {
                x86::gkr_fold_round_block_128(
                    low, a0, a1, b0, b1, a2, a3, b2, b3, challenge, send_one,
                )
            };
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: The target guarantees little-endian AArch64 NEON + AES/PMULL.
        // Every input and output covers the prefix of length `low.len()`.
        return unsafe {
            aarch64::gkr_fold_round_block(low, a0, a1, b0, b1, a2, a3, b2, b3, challenge, send_one)
        };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if let Some(res) = rt_aarch64::exec_simd(simd::GkrFoldRoundBlock {
        low: F128::slice_as_u128(low),
        a0: F128::slice_as_u128_mut(a0),
        a1: F128::slice_as_u128_mut(a1),
        b0: F128::slice_as_u128_mut(b0),
        b1: F128::slice_as_u128_mut(b1),
        a2: F128::slice_as_u128(a2),
        a3: F128::slice_as_u128(a3),
        b2: F128::slice_as_u128(b2),
        b3: F128::slice_as_u128(b3),
        challenge: challenge.0,
        send_one,
    }) {
        return res.map(F128::from_bits);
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

#[inline(never)]
#[allow(unsafe_code)]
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
        assert!(values.len().is_multiple_of(width));
        assert!(table.len() >= values.len() / width);
    }
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if rt_x86::has_wide_simd() {
            let ran = with_u128_twiddles(twiddles, |tw_refs| {
                rt_x86::exec_simd(simd::EvaluateCoset {
                    values: F128::slice_as_u128_mut(values),
                    lanes,
                    shifts: F128::slice_as_u128(shifts),
                    twiddles: tw_refs,
                })
                .is_some()
            });
            if ran {
                return;
            }
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::evaluate_coset_128(values, lanes, shifts, twiddles);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: The target guarantees little-endian AArch64 NEON + AES/PMULL.
        // The checks above validate the lane count, shifts, block widths, and
        // twiddle table lengths for every stage.
        unsafe {
            aarch64::evaluate_coset(values, lanes, shifts, twiddles);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::has_simd() {
        with_u128_twiddles(twiddles, |tw_refs| {
            rt_aarch64::exec_simd(simd::EvaluateCoset {
                values: F128::slice_as_u128_mut(values),
                lanes,
                shifts: F128::slice_as_u128(shifts),
                twiddles: tw_refs,
            });
        });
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

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn evaluate_rows_kernel(
    coefficients: &[F128],
    weights: &[F128],
    lanes: usize,
    output: &mut [F128],
) {
    assert_eq!(output.len(), lanes);
    assert!(lanes > 0);
    assert_eq!(Some(coefficients.len()), weights.len().checked_mul(lanes));
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if lanes >= 2
            && rt_x86::exec_simd(simd::EvaluateRows {
                coefficients: F128::slice_as_u128(coefficients),
                weights: F128::slice_as_u128(weights),
                lanes,
                output: F128::slice_as_u128_mut(output),
            })
            .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::evaluate_rows_128(coefficients, weights, lanes, output);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::evaluate_rows(coefficients, weights, lanes, output);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::EvaluateRows {
        coefficients: F128::slice_as_u128(coefficients),
        weights: F128::slice_as_u128(weights),
        lanes,
        output: F128::slice_as_u128_mut(output),
    })
    .is_some()
    {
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

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn word_images_batch(rows: &[Vec<F128>; 6], exponents: &[u64], out: &mut [F128]) {
    // Five 11-bit windows and the remaining nine bits cover a u64.
    assert!(rows[..5].iter().all(|row| row.len() >= 1 << 11));
    assert!(rows[5].len() >= 1 << 9);
    assert_eq!(exponents.len(), out.len());
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if exponents.len() >= 2
            && rt_x86::exec_simd(simd::WordImagesBatch {
                rows: core::array::from_fn(|r| F128::slice_as_u128(&rows[r])),
                exponents,
                out: F128::slice_as_u128_mut(out),
            })
            .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::word_images_batch_128(rows, exponents, out);
            }
            return;
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::word_images_batch(rows, exponents, out);
        }
        return;
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::WordImagesBatch {
        rows: core::array::from_fn(|r| F128::slice_as_u128(&rows[r])),
        exponents,
        out: F128::slice_as_u128_mut(out),
    })
    .is_some()
    {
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

#[allow(unsafe_code)]
pub(crate) fn ring_switch_packed_round(
    words: &[u64],
    weights: &[F128],
    lookup: &[F128; 256],
    width: usize,
) -> [F128; 2] {
    assert!(matches!(width, 1 | 2 | 4 | 8));
    assert!(words.len() <= weights.len() / (64 / width));
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if let Some(res) = rt_x86::exec_simd(simd::RingSwitchPackedRound {
            words,
            weights: F128::slice_as_u128(weights),
            lookup: F128::lookup_as_u128(lookup),
            width,
        }) {
            return res.map(F128::from_bits);
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return unsafe { x86::ring_switch_packed_round_128(words, weights, lookup, width) };
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        return unsafe { aarch64::ring_switch_packed_round(words, weights, lookup, width) };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if let Some(res) = rt_aarch64::exec_simd(simd::RingSwitchPackedRound {
        words,
        weights: F128::slice_as_u128(weights),
        lookup: F128::lookup_as_u128(lookup),
        width,
    }) {
        return res.map(F128::from_bits);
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

#[inline(never)]
#[allow(unsafe_code)]
pub(crate) fn ring_switch_bind_and_packed_round(
    words: &[u64],
    weights: &mut [F128],
    x: F128,
    lookup: &[F128; 256],
    width: usize,
) -> [F128; 2] {
    assert!(matches!(width, 1 | 2 | 4 | 8));
    assert!(words.len() <= weights.len() / (2 * (u64::BITS as usize / width)));
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if let Some(res) = rt_x86::exec_simd(simd::RingSwitchBindAndPackedRound {
            words,
            weights: F128::slice_as_u128_mut(weights),
            x: x.0,
            lookup: F128::lookup_as_u128(lookup),
            width,
        }) {
            return res.map(F128::from_bits);
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return unsafe {
                x86::ring_switch_bind_and_packed_round_128(words, weights, x, lookup, width)
            };
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        return unsafe {
            aarch64::ring_switch_bind_and_packed_round(words, weights, x, lookup, width)
        };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if let Some(res) = rt_aarch64::exec_simd(simd::RingSwitchBindAndPackedRound {
        words,
        weights: F128::slice_as_u128_mut(weights),
        x: x.0,
        lookup: F128::lookup_as_u128(lookup),
        width,
    }) {
        return res.map(F128::from_bits);
    }
    bind_pairs_in_place(weights, x);
    let half = weights.len() / 2;
    ring_switch_packed_round(words, &weights[..half], lookup, width)
}

#[inline(never)]
#[allow(clippy::too_many_arguments, unsafe_code)]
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
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if rt_x86::exec_simd(simd::GkrCrossSums2Fold {
            acc_left: ProductSum::array8_raw_mut(acc_left),
            acc_right: ProductSum::array8_raw_mut(acc_right),
            acc_cross: ProductSum::array8x8_raw_mut(acc_cross),
            left0: F128::array8_as_u128(left0),
            right0: F128::array8_as_u128(right0),
            scale0: scale0.0,
            left1: F128::array8_as_u128(left1),
            right1: F128::array8_as_u128(right1),
            scale1: scale1.0,
            left_sums: F128::array8_as_u128(left_sums),
            right_sums: F128::array8_as_u128(right_sums),
            intersections: F128::array8x8_as_u128(intersections),
        })
        .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            unsafe {
                x86::gkr_cross_sums_2fold_128(
                    acc_left,
                    acc_right,
                    acc_cross,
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
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::gkr_cross_sums_2fold(
                acc_left,
                acc_right,
                acc_cross,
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
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::GkrCrossSums2Fold {
        acc_left: ProductSum::array8_raw_mut(acc_left),
        acc_right: ProductSum::array8_raw_mut(acc_right),
        acc_cross: ProductSum::array8x8_raw_mut(acc_cross),
        left0: F128::array8_as_u128(left0),
        right0: F128::array8_as_u128(right0),
        scale0: scale0.0,
        left1: F128::array8_as_u128(left1),
        right1: F128::array8_as_u128(right1),
        scale1: scale1.0,
        left_sums: F128::array8_as_u128(left_sums),
        right_sums: F128::array8_as_u128(right_sums),
        intersections: F128::array8x8_as_u128(intersections),
    })
    .is_some()
    {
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

#[allow(unsafe_code)]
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
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if p_w.len() >= 2
            && rt_x86::exec_simd(simd::EvalBlocksProductStrip {
                left_acc: &mut left_sum.0,
                right_acc: &mut right_sum.0,
                p_w: F128::slice_as_u128(p_w),
                g_w: F128::slice_as_u128(g_w),
                left_v: F128::slice_as_u128(left_v),
                right_v: F128::slice_as_u128(right_v),
            })
            .is_some()
        {
            return;
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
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
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        unsafe {
            aarch64::eval_blocks_product_strip(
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
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if rt_aarch64::exec_simd(simd::EvalBlocksProductStrip {
        left_acc: &mut left_sum.0,
        right_acc: &mut right_sum.0,
        p_w: F128::slice_as_u128(p_w),
        g_w: F128::slice_as_u128(g_w),
        left_v: F128::slice_as_u128(left_v),
        right_v: F128::slice_as_u128(right_v),
    })
    .is_some()
    {
        return;
    }
    for i in 0..p_w.len() {
        left_sum.add(p_w[i], left_v[i]);
        right_sum.add(p_w[i] * g_w[i], right_v[i]);
    }
}

#[allow(unsafe_code)]
pub(crate) fn triple_products_4(
    g_lo: [F128; 4],
    g_hi: F128,
    l_lo: [F128; 4],
    l_hi: F128,
) -> ([F128; 4], [F128; 4], [F128; 4]) {
    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
    {
        if let Some((gs, ls, rs)) = rt_x86::exec_simd(simd::TripleProducts4 {
            g_lo: g_lo.map(F128::bits),
            g_hi: g_hi.0,
            l_lo: l_lo.map(F128::bits),
            l_hi: l_hi.0,
        }) {
            return (
                gs.map(F128::from_bits),
                ls.map(F128::from_bits),
                rs.map(F128::from_bits),
            );
        }
        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
            return unsafe { x86::triple_products_4_128(g_lo, g_hi, l_lo, l_hi) };
        }
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    if use_opt_aarch64() {
        // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
        return unsafe { aarch64::triple_products_4(g_lo, g_hi, l_lo, l_hi) };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little",
        feature = "std",
        not(target_feature = "aes")
    ))]
    if let Some((gs, ls, rs)) = rt_aarch64::exec_simd(simd::TripleProducts4 {
        g_lo: g_lo.map(F128::bits),
        g_hi: g_hi.0,
        l_lo: l_lo.map(F128::bits),
        l_hi: l_hi.0,
    }) {
        return (
            gs.map(F128::from_bits),
            ls.map(F128::from_bits),
            rs.map(F128::from_bits),
        );
    }
    let gs = independent_products(g_lo, [g_hi; 4]);
    let ls = independent_products(l_lo, [l_hi; 4]);
    let rs = independent_products(gs, ls);
    (gs, ls, rs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn low_limb_products_match_full_products() {
        let mut state = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834_u128;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut values = vec![F128::ZERO, F128::ONE, F128(u128::MAX), F128(1 << 127)];
        values.extend((0..64).map(|_| F128(next())));
        let mut lows = vec![0, 1, 2, 0x87, 1 << 17, 1 << 63, u64::MAX];
        lows.extend((0..64).map(|_| next() as u64));
        for &low in &lows {
            let twiddle = F128(low as u128);
            assert_eq!(twiddle.low_limb(), Some(low));
            for &value in &values {
                assert_eq!(low_limb_products([value], low), [value * twiddle]);
            }
        }
        assert_eq!(F128(1 << 64).low_limb(), None);
    }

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
    fn carryless_matches_every_pair_of_basis_bits() {
        for i in 0..64 {
            for j in 0..64 {
                let expected = 1u128 << (i + j);
                assert_eq!(carryless(1 << i, 1 << j), expected);
                assert_eq!(carryless_portable(1 << i, 1 << j), expected);
            }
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

    fn reference_mul(a: F128, b: F128) -> F128 {
        F128(reference_product(a.bits(), b.bits()))
    }

    fn reference_fold(lo: F128, hi: F128, at: F128) -> F128 {
        lo + reference_mul(lo + hi, at)
    }

    fn reference_round(a: &[F128], b: &[F128]) -> [F128; 2] {
        let mut e = F128::ZERO;
        let mut q = F128::ZERO;
        for (ac, bc) in a.chunks(2).zip(b.chunks(2)) {
            let a1 = ac.get(1).copied().unwrap_or(F128::ZERO);
            let b1 = bc.get(1).copied().unwrap_or(F128::ZERO);
            e += reference_mul(ac[0], bc[0]);
            q += reference_mul(ac[0] + a1, bc[0] + b1);
        }
        [e, q]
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
            0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 255, 256, 257, 2047,
            2048, 2049, 4104,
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

            assert_eq!(
                sumcheck_dot_round(&a_all[..len], &b_all[..len]),
                reference_round(&a_all[..len], &b_all[..len]),
                "sumcheck_dot_round len={len}"
            );

            let mut out = vec![F128::ZERO; len];
            mul_slices(&a_all[..len], &b_all[..len], &mut out);
            assert_eq!(out, ref_prod[..len], "vector product len={len}");
            square_slice(&a_all[..len], &mut out);
            assert!(
                out.iter()
                    .zip(&a_all)
                    .all(|(&sq, &a)| sq == reference_mul(a, a))
            );

            for at in [F128::ZERO, F128::ONE, scalar] {
                let mut fl = a_all[..len].to_vec();
                let mut fr = b_all[..len].to_vec();
                let got_fold = fold_sumcheck_dot_round(&mut fl, &mut fr, at);
                let next_len = len.div_ceil(2);
                let fold = |values: &[F128]| {
                    values
                        .chunks(2)
                        .map(|c| reference_fold(c[0], c.get(1).copied().unwrap_or(F128::ZERO), at))
                        .collect::<Vec<_>>()
                };
                let exp_l = fold(&a_all[..len]);
                let exp_r = fold(&b_all[..len]);
                assert_eq!(&fl[..next_len], exp_l.as_slice(), "fold left len={len}");
                assert_eq!(&fr[..next_len], exp_r.as_slice(), "fold right len={len}");
                assert_eq!(
                    got_fold,
                    reference_round(&exp_l, &exp_r),
                    "fold round len={len}"
                );
            }
        }
    }

    #[test]
    fn fused_gkr_folding_matches_independent_products() {
        const STRIP: usize = 64;
        let lengths = (0..=17).chain([31, 32, 33, STRIP - 1, STRIP, STRIP + 1]);
        for (len, input_len) in lengths.flat_map(|len| [(len, len), (len, len + 1)]) {
            let values = |column| {
                (0..input_len)
                    .map(|i| {
                        F128(
                            0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834_u128
                                .rotate_left((i + column * 19) as u32)
                                ^ (i as u128 + 1),
                        )
                    })
                    .collect::<Vec<_>>()
            };
            let [low, a0, a1, b0, b1, a2, a3, b2, b3] = core::array::from_fn(values);
            let low = &low[..len];
            for at in [
                F128::ZERO,
                F128::ONE,
                F128(0x9e37_79b9_7f4a_7c15),
                F128(0xfedc_ba98_7654_3210_9e37_79b9_7f4a_7c15),
            ] {
                let fold = |lo: &[F128], hi: &[F128]| {
                    lo.iter()
                        .zip(hi)
                        .take(len)
                        .map(|(&l, &h)| reference_fold(l, h, at))
                        .chain(lo[len..].iter().copied())
                        .collect::<Vec<_>>()
                };
                let [x0, x1, y0, y1] = [
                    fold(&a0, &a2),
                    fold(&a1, &a3),
                    fold(&b0, &b2),
                    fold(&b1, &b3),
                ];
                for send_one in [false, true] {
                    let [mut a0, mut a1, mut b0, mut b1] =
                        [a0.clone(), a1.clone(), b0.clone(), b1.clone()];
                    let mut endpoint = F128::ZERO;
                    let mut quadratic = F128::ZERO;
                    for (i, &weight) in low.iter().enumerate() {
                        let (a, b) = if send_one {
                            (x1[i], y1[i])
                        } else {
                            (x0[i], y0[i])
                        };
                        endpoint += reference_mul(weight, reference_mul(a, b));
                        quadratic +=
                            reference_mul(weight, reference_mul(x0[i] + x1[i], y0[i] + y1[i]));
                    }
                    assert_eq!(
                        gkr_fold_round_block(
                            low, &mut a0, &mut a1, &mut b0, &mut b1, &a2, &a3, &b2, &b3, at,
                            send_one,
                        ),
                        [endpoint, quadratic],
                        "len={len}, input_len={input_len}, send_one={send_one}"
                    );
                    assert_eq!([&a0, &a1, &b0, &b1], [&x0, &x1, &y0, &y1]);
                    assert_eq!(
                        gkr_eval_block(low, &a0, &a1, &b0, &b1, send_one),
                        [endpoint, quadratic],
                        "len={len}, input_len={input_len}, send_one={send_one}"
                    );
                }
            }
        }
    }

    #[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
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

        if rt_x86::has_pclmul() {
            // SAFETY: `rt_x86::has_pclmul()` verified PCLMULQDQ at runtime.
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
    }

    #[test]
    fn simd_kernels_consistent_and_match_reference() {
        use zakura_simd::{Operation, Simd, check_consistent, check_dispatch, test_dispatch};

        let mut state = 0xfeed_face_dead_beef_0123_4567_89ab_cdefu128;
        let mut next = || {
            state = state
                .wrapping_mul(0x2360_ed05_1fc6_5da4_4385_df64_9fcc_f645)
                .wrapping_add(0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f);
            state ^ (state >> 67)
        };
        let corners: [u128; 8] = [0, 1, 2, 0x87, 1 << 63, 1 << 64, 1 << 127, u128::MAX];
        let a: Vec<u128> = (0..70)
            .map(|i| if i < 8 { corners[i] } else { next() })
            .collect();
        let b: Vec<u128> = (0..70)
            .map(|i| if i < 8 { corners[7 - i] } else { next() })
            .collect();
        let c: Vec<u128> = (0..70).map(|_| next()).collect();
        let d: Vec<u128> = (0..70).map(|_| next()).collect();
        let ref_prod: Vec<u128> = a
            .iter()
            .zip(&b)
            .map(|(&x, &y)| reference_product(x, y))
            .collect();
        let ref_sq: Vec<u128> = a.iter().map(|&x| reference_product(x, x)).collect();

        // Scalar ops: Mul128, Square128, Inverse128, AddProduct + ReduceKaratsuba
        for i in 0..16 {
            assert_eq!(
                check_dispatch(simd::Mul128 { a: a[i], b: b[i] }),
                ref_prod[i]
            );
            assert_eq!(check_dispatch(simd::Square128 { a: a[i] }), ref_sq[i]);
            if a[i] != 0 {
                let inv = check_dispatch(simd::Inverse128 { a: a[i] });
                assert_eq!(reference_product(a[i], inv), 1);
            }
        }

        // IndependentProducts & LowLimbProducts (1..=7 to hit all lane-width remainders)
        let a5: [u128; 5] = core::array::from_fn(|i| a[i]);
        let b5: [u128; 5] = core::array::from_fn(|i| b[i]);
        assert_eq!(
            check_dispatch(simd::IndependentProducts { a: a5, b: b5 }),
            ref_prod[..5]
        );
        let low_s = next() as u64;
        let exp_low5: [u128; 5] = core::array::from_fn(|i| reference_product(a5[i], low_s as u128));
        assert_eq!(
            check_dispatch(simd::LowLimbProducts { a: a5, low: low_s }),
            exp_low5
        );

        // TripleProducts4
        let g_lo: [u128; 4] = core::array::from_fn(|i| a[i]);
        let l_lo: [u128; 4] = core::array::from_fn(|i| b[i]);
        let full_s = next();
        let short_s = (next() as u64) as u128;
        let (gs, ls, rs) = check_dispatch(simd::TripleProducts4 {
            g_lo,
            g_hi: full_s,
            l_lo,
            l_hi: short_s,
        });
        for k in 0..4 {
            let eg = reference_product(g_lo[k], full_s);
            let el = reference_product(l_lo[k], short_s);
            assert_eq!(gs[k], eg);
            assert_eq!(ls[k], el);
            assert_eq!(rs[k], reference_product(eg, el));
        }

        // Bulk kernels across all lane boundaries (1, 2, 4)
        let lens = [0usize, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 33, 65];
        for &len in &lens {
            // AddPairs + AddProduct + ReduceKaratsuba
            let exp_dot = ref_prod[..len].iter().fold(0u128, |acc, &x| acc ^ x);
            struct DotCheck<'a>(&'a [u128], &'a [u128], u128, u128);
            impl<S: Simd> Operation<S> for DotCheck<'_> {
                type Output = u128;
                fn portable(self, s: S) -> u128 {
                    let mut acc = [0u128; 3];
                    simd::AddProduct {
                        acc: &mut acc,
                        a: self.2,
                        b: self.3,
                    }
                    .portable(s);
                    simd::AddPairs {
                        acc: &mut acc,
                        a: self.0,
                        b: self.1,
                    }
                    .portable(s);
                    simd::ReduceKaratsuba { parts: acc }.portable(s)
                }
            }
            check_consistent(|| DotCheck(&a[..len], &b[..len], 31, 17));
            assert_eq!(
                test_dispatch(DotCheck(&a[..len], &b[..len], 31, 17)),
                exp_dot ^ reference_product(31, 17),
                "AddPairs len={len}"
            );

            // MulSlices, MulAssignSlice, SquareSlice
            struct VecOutCheck<'a>(&'a [u128], &'a [u128], u8);
            impl<S: Simd> Operation<S> for VecOutCheck<'_> {
                type Output = Vec<u128>;
                fn portable(self, s: S) -> Vec<u128> {
                    match self.2 {
                        0 => {
                            let mut out = vec![0u128; self.0.len()];
                            simd::MulSlices {
                                a: self.0,
                                b: self.1,
                                out: &mut out,
                            }
                            .portable(s);
                            out
                        }
                        1 => {
                            let mut out = self.0.to_vec();
                            simd::MulAssignSlice {
                                a: &mut out,
                                b: self.1,
                            }
                            .portable(s);
                            out
                        }
                        _ => {
                            let mut out = vec![0u128; self.0.len()];
                            simd::SquareSlice {
                                src: self.0,
                                dst: &mut out,
                            }
                            .portable(s);
                            out
                        }
                    }
                }
            }
            check_consistent(|| VecOutCheck(&a[..len], &b[..len], 0));
            assert_eq!(
                test_dispatch(VecOutCheck(&a[..len], &b[..len], 0)),
                ref_prod[..len]
            );
            check_consistent(|| VecOutCheck(&a[..len], &b[..len], 1));
            assert_eq!(
                test_dispatch(VecOutCheck(&a[..len], &b[..len], 1)),
                ref_prod[..len]
            );
            check_consistent(|| VecOutCheck(&a[..len], &b[..len], 2));
            assert_eq!(
                test_dispatch(VecOutCheck(&a[..len], &b[..len], 2)),
                ref_sq[..len]
            );

            // Scalar kernels (both short and full scalars)
            for &sc in &[short_s, full_s] {
                let exp_sc: Vec<u128> =
                    a[..len].iter().map(|&x| reference_product(x, sc)).collect();
                struct ScalarCheck<'a>(&'a [u128], &'a [u128], u128, u8);
                impl<S: Simd> Operation<S> for ScalarCheck<'_> {
                    type Output = Vec<u128>;
                    fn portable(self, s: S) -> Vec<u128> {
                        match self.3 {
                            0 => {
                                let mut out = vec![0u128; self.0.len()];
                                simd::MulScalarInto {
                                    src: self.0,
                                    dst: &mut out,
                                    scalar: self.2,
                                }
                                .portable(s);
                                out
                            }
                            1 => {
                                let mut data = self.0.to_vec();
                                simd::MulScalarInPlace {
                                    data: &mut data,
                                    scalar: self.2,
                                }
                                .portable(s);
                                data
                            }
                            2 => {
                                let mut lo = self.0.to_vec();
                                let mut hi = vec![0u128; self.0.len()];
                                simd::MulAndXorScalar {
                                    lo: &mut lo,
                                    hi: &mut hi,
                                    scalar: self.2,
                                }
                                .portable(s);
                                lo.extend(hi);
                                lo
                            }
                            3 => {
                                let mut out = vec![0u128; self.0.len()];
                                simd::MulAddScalarInto {
                                    lo: self.0,
                                    hi: self.1,
                                    out: &mut out,
                                    scalar: self.2,
                                }
                                .portable(s);
                                out
                            }
                            4 => {
                                let mut v = self.0.to_vec();
                                simd::BindPairsInPlace {
                                    values: &mut v,
                                    x: self.2,
                                }
                                .portable(s);
                                v.truncate(self.0.len() / 2);
                                v
                            }
                            _ => {
                                let mut lo = self.0.to_vec();
                                simd::BindHalvesInPlace {
                                    lo: &mut lo,
                                    hi: self.1,
                                    x: self.2,
                                }
                                .portable(s);
                                lo
                            }
                        }
                    }
                }
                for kind in 0..6u8 {
                    check_consistent(|| ScalarCheck(&a[..len], &b[..len], sc, kind));
                }
                assert_eq!(
                    test_dispatch(ScalarCheck(&a[..len], &b[..len], sc, 0)),
                    exp_sc
                );
                assert_eq!(
                    test_dispatch(ScalarCheck(&a[..len], &b[..len], sc, 1)),
                    exp_sc
                );
                let mut exp_xor: Vec<u128> =
                    a[..len].iter().zip(&exp_sc).map(|(&x, &p)| x ^ p).collect();
                exp_xor.extend(&exp_sc);
                assert_eq!(
                    test_dispatch(ScalarCheck(&a[..len], &b[..len], sc, 2)),
                    exp_xor
                );
                let exp_madd: Vec<u128> = (0..len)
                    .map(|i| a[i] ^ reference_product(b[i], sc))
                    .collect();
                assert_eq!(
                    test_dispatch(ScalarCheck(&a[..len], &b[..len], sc, 3)),
                    exp_madd
                );
                let exp_bp: Vec<u128> = (0..len / 2)
                    .map(|i| a[2 * i] ^ reference_product(a[2 * i] ^ a[2 * i + 1], sc))
                    .collect();
                assert_eq!(
                    test_dispatch(ScalarCheck(&a[..len], &b[..len], sc, 4)),
                    exp_bp
                );
                let exp_bh: Vec<u128> = (0..len)
                    .map(|i| a[i] ^ reference_product(a[i] ^ b[i], sc))
                    .collect();
                assert_eq!(
                    test_dispatch(ScalarCheck(&a[..len], &b[..len], sc, 5)),
                    exp_bh
                );
            }

            // SumcheckDotRound & FoldSumcheckDotRound
            check_consistent(|| simd::SumcheckDotRound {
                a: &a[..len],
                b: &b[..len],
            });
            let exp_sc = reference_round(
                &a[..len].iter().copied().map(F128).collect::<Vec<_>>(),
                &b[..len].iter().copied().map(F128).collect::<Vec<_>>(),
            );
            assert_eq!(
                test_dispatch(simd::SumcheckDotRound {
                    a: &a[..len],
                    b: &b[..len],
                }),
                exp_sc.map(F128::bits)
            );

            struct FoldScCheck<'a>(&'a [u128], &'a [u128], u128);
            impl<S: Simd> Operation<S> for FoldScCheck<'_> {
                type Output = (Vec<u128>, Vec<u128>, [u128; 2]);
                fn portable(self, s: S) -> Self::Output {
                    let mut l = self.0.to_vec();
                    let mut r = self.1.to_vec();
                    let res = simd::FoldSumcheckDotRound {
                        left: &mut l,
                        right: &mut r,
                        at: self.2,
                    }
                    .portable(s);
                    let half = self.0.len().div_ceil(2);
                    l.truncate(half);
                    r.truncate(half);
                    (l, r, res)
                }
            }
            check_consistent(|| FoldScCheck(&a[..len], &b[..len], full_s));

            // DotInterleavedPairs
            let flat_pairs: Vec<u128> = (0..len).flat_map(|i| [a[i], c[i]]).collect();
            check_consistent(|| simd::DotInterleavedPairs {
                pairs: &flat_pairs,
                weights: &b[..len],
            });

            // GkrEvalBlock & GkrFoldRoundBlock
            for send_one in [false, true] {
                check_consistent(|| simd::GkrEvalBlock {
                    low: &a[..len],
                    a0: &b[..len],
                    a1: &c[..len],
                    b0: &d[..len],
                    b1: &a[..len],
                    send_one,
                });
                struct GkrFoldCheck<'a>(&'a [u128], &'a [u128], &'a [u128], &'a [u128], u128, bool);
                impl<S: Simd> Operation<S> for GkrFoldCheck<'_> {
                    type Output = (Vec<u128>, [u128; 2]);
                    fn portable(self, s: S) -> Self::Output {
                        let mut a0 = self.1.to_vec();
                        let mut a1 = self.2.to_vec();
                        let mut b0 = self.3.to_vec();
                        let mut b1 = self.0.to_vec();
                        let res = simd::GkrFoldRoundBlock {
                            low: self.0,
                            a0: &mut a0,
                            a1: &mut a1,
                            b0: &mut b0,
                            b1: &mut b1,
                            a2: self.2,
                            a3: self.3,
                            b2: self.0,
                            b3: self.1,
                            challenge: self.4,
                            send_one: self.5,
                        }
                        .portable(s);
                        a0.extend(a1);
                        a0.extend(b0);
                        a0.extend(b1);
                        (a0, res)
                    }
                }
                check_consistent(|| {
                    GkrFoldCheck(&a[..len], &b[..len], &c[..len], &d[..len], full_s, send_one)
                });
            }

            // EvalBlocksProductStrip
            struct StripCheck<'a>(&'a [u128], &'a [u128], &'a [u128], &'a [u128]);
            impl<S: Simd> Operation<S> for StripCheck<'_> {
                type Output = [u128; 2];
                fn portable(self, s: S) -> [u128; 2] {
                    let mut l = [0u128; 3];
                    let mut r = [0u128; 3];
                    simd::EvalBlocksProductStrip {
                        left_acc: &mut l,
                        right_acc: &mut r,
                        p_w: self.0,
                        g_w: self.1,
                        left_v: self.2,
                        right_v: self.3,
                    }
                    .portable(s);
                    [
                        simd::ReduceKaratsuba { parts: l }.portable(s),
                        simd::ReduceKaratsuba { parts: r }.portable(s),
                    ]
                }
            }
            check_consistent(|| StripCheck(&a[..len], &b[..len], &c[..len], &d[..len]));
        }

        // BatchWeights & BindAndBatchWeights
        let gamma = [next(), next(), next(), next()];
        let row_slices: [&[u128]; 3] = [&b[..17], &c[..17], &d[..17]];
        struct BatchCheck<'a>(&'a [u128], &'a [u128], &'a [&'a [u128]]);
        impl<S: Simd> Operation<S> for BatchCheck<'_> {
            type Output = Vec<u128>;
            fn portable(self, s: S) -> Vec<u128> {
                let mut w = self.0.to_vec();
                simd::BatchWeights {
                    weights: &mut w,
                    gamma: self.1,
                    rows: self.2,
                }
                .portable(s);
                w
            }
        }
        check_consistent(|| BatchCheck(&a[..17], &gamma, &row_slices));

        struct BindBatchCheck<'a>(&'a [u128], u128, &'a [u128], &'a [&'a [u128]]);
        impl<S: Simd> Operation<S> for BindBatchCheck<'_> {
            type Output = Vec<u128>;
            fn portable(self, s: S) -> Vec<u128> {
                let mut w = self.0.to_vec();
                simd::BindAndBatchWeights {
                    weights: &mut w,
                    x: self.1,
                    gamma: self.2,
                    rows: self.3,
                }
                .portable(s);
                w.truncate(self.0.len() / 2);
                w
            }
        }
        check_consistent(|| BindBatchCheck(&a[..34], full_s, &gamma, &row_slices));

        // BatchInterleaved & BindAndBatchInterleaved
        for &lanes in &[1usize, 3, 4, 7, 8] {
            let chunks = 3;
            let n = chunks * lanes;
            let f0_o = &b[..chunks];
            let f0_p = &c[..lanes];
            let f1_o = &d[..chunks];
            let f1_p = &a[..lanes];
            let facs = [(f0_o, f0_p), (f1_o, f1_p)];
            struct InterCheck<'a>(&'a [u128], u128, &'a [(&'a [u128], &'a [u128])], usize);
            impl<S: Simd> Operation<S> for InterCheck<'_> {
                type Output = Vec<u128>;
                fn portable(self, s: S) -> Vec<u128> {
                    let mut w = self.0.to_vec();
                    simd::BatchInterleaved {
                        weights: &mut w,
                        gamma0: self.1,
                        factors: self.2,
                        lanes: self.3,
                    }
                    .portable(s);
                    w
                }
            }
            check_consistent(|| InterCheck(&a[..n], full_s, &facs, lanes));

            struct BindInterCheck<'a>(
                &'a [u128],
                u128,
                u128,
                &'a [(&'a [u128], &'a [u128])],
                usize,
            );
            impl<S: Simd> Operation<S> for BindInterCheck<'_> {
                type Output = Vec<u128>;
                fn portable(self, s: S) -> Vec<u128> {
                    let mut w = self.0.to_vec();
                    simd::BindAndBatchInterleaved {
                        weights: &mut w,
                        x: self.1,
                        gamma0: self.2,
                        factors: self.3,
                        lanes: self.4,
                    }
                    .portable(s);
                    w.truncate(self.0.len() / 2);
                    w
                }
            }
            check_consistent(|| BindInterCheck(&a[..2 * n], short_s, full_s, &facs, lanes));
        }

        // DeepEvalAndSumcheck (0, 2, 5 rows)
        for &nrows in &[0usize, 2, 5] {
            let pairs = 17;
            let dr_vecs: Vec<Vec<u128>> = (0..nrows)
                .map(|_| (0..pairs).map(|_| next()).collect())
                .collect();
            let dr_refs: Vec<&[u128]> = dr_vecs.iter().map(Vec::as_slice).collect();
            struct DeepCheck<'a>(&'a [u128], &'a [u128], &'a [&'a [u128]]);
            impl<S: Simd> Operation<S> for DeepCheck<'_> {
                type Output = (Vec<[u128; 2]>, [u128; 2]);
                fn portable(self, s: S) -> Self::Output {
                    let mut out = vec![[0u128; 2]; self.2.len()];
                    let sc = simd::DeepEvalAndSumcheck {
                        message: self.0,
                        weights: self.1,
                        deep_rows: self.2,
                        deep_out: &mut out,
                    }
                    .portable(s);
                    (out, sc)
                }
            }
            check_consistent(|| DeepCheck(&a[..2 * pairs], &b[..2 * pairs], &dr_refs));
        }

        // EvaluateCoset & EvaluateRows
        let shifts = [short_s, full_s, short_s];
        let t0: Vec<u128> = (0..4).map(|_| next()).collect();
        let t1: Vec<u128> = (0..2).map(|_| next()).collect();
        let t2: Vec<u128> = vec![next()];
        let tws: [&[u128]; 3] = [&t0, &t1, &t2];
        struct CosetCheck<'a>(&'a [u128], usize, &'a [u128], &'a [&'a [u128]]);
        impl<S: Simd> Operation<S> for CosetCheck<'_> {
            type Output = Vec<u128>;
            fn portable(self, s: S) -> Vec<u128> {
                let mut v = self.0.to_vec();
                simd::EvaluateCoset {
                    values: &mut v,
                    lanes: self.1,
                    shifts: self.2,
                    twiddles: self.3,
                }
                .portable(s);
                v
            }
        }
        check_consistent(|| CosetCheck(&a[..32], 4, &shifts, &tws));

        for &lanes in &[1usize, 3, 4, 9] {
            let nrows = 5;
            let coeffs: Vec<u128> = (0..nrows * lanes).map(|_| next()).collect();
            struct RowsCheck<'a>(&'a [u128], &'a [u128], usize);
            impl<S: Simd> Operation<S> for RowsCheck<'_> {
                type Output = Vec<u128>;
                fn portable(self, s: S) -> Vec<u128> {
                    let mut out = vec![0u128; self.2];
                    simd::EvaluateRows {
                        coefficients: self.0,
                        weights: self.1,
                        lanes: self.2,
                        output: &mut out,
                    }
                    .portable(s);
                    out
                }
            }
            check_consistent(|| RowsCheck(&coeffs, &b[..nrows], lanes));
        }

        // WordImagesBatch
        let wrows: [Vec<u128>; 6] = core::array::from_fn(|r| {
            let sz = if r < 5 { 1 << 11 } else { 1 << 9 };
            (0..sz).map(|_| next()).collect()
        });
        let wrow_refs: [&[u128]; 6] = core::array::from_fn(|r| wrows[r].as_slice());
        let exps: Vec<u64> = (0..11).map(|_| next() as u64).collect();
        struct WordImgCheck<'a>([&'a [u128]; 6], &'a [u64]);
        impl<S: Simd> Operation<S> for WordImgCheck<'_> {
            type Output = Vec<u128>;
            fn portable(self, s: S) -> Vec<u128> {
                let mut out = vec![0u128; self.1.len()];
                simd::WordImagesBatch {
                    rows: self.0,
                    exponents: self.1,
                    out: &mut out,
                }
                .portable(s);
                out
            }
        }
        check_consistent(|| WordImgCheck(wrow_refs, &exps));

        // RingSwitchPackedRound & RingSwitchBindAndPackedRound
        let lookup: [u128; 256] = core::array::from_fn(|_| next());
        for &width in &[1usize, 2, 4, 8] {
            let per_word = 64 / width;
            let words = [next() as u64, next() as u64];
            let weights: Vec<u128> = (0..2 * per_word).map(|_| next()).collect();
            check_consistent(|| simd::RingSwitchPackedRound {
                words: &words,
                weights: &weights,
                lookup: &lookup,
                width,
            });
            for extra in [0usize, 1, 7] {
                let init_w: Vec<u128> = (0..4 * per_word + extra).map(|_| next()).collect();
                struct RsBindCheck<'a>(&'a [u64], &'a [u128], u128, &'a [u128; 256], usize);
                impl<S: Simd> Operation<S> for RsBindCheck<'_> {
                    type Output = (Vec<u128>, [u128; 2]);
                    fn portable(self, s: S) -> Self::Output {
                        let mut w = self.1.to_vec();
                        let res = simd::RingSwitchBindAndPackedRound {
                            words: self.0,
                            weights: &mut w,
                            x: self.2,
                            lookup: self.3,
                            width: self.4,
                        }
                        .portable(s);
                        w.truncate(self.1.len() / 2);
                        (w, res)
                    }
                }
                check_consistent(|| RsBindCheck(&words, &init_w, full_s, &lookup, width));
            }
        }

        // GkrCrossSums2Fold
        let left0: [u128; 8] = core::array::from_fn(|_| next());
        let right0: [u128; 8] = core::array::from_fn(|_| next());
        let left1: [u128; 8] = core::array::from_fn(|_| next());
        let right1: [u128; 8] = core::array::from_fn(|_| next());
        let left_sums: [u128; 8] = core::array::from_fn(|_| next());
        let right_sums: [u128; 8] = core::array::from_fn(|_| next());
        let intersections: [[u128; 8]; 8] =
            core::array::from_fn(|_| core::array::from_fn(|_| next()));
        struct CrossCheck<'a> {
            left0: &'a [u128; 8],
            right0: &'a [u128; 8],
            scale0: u128,
            left1: &'a [u128; 8],
            right1: &'a [u128; 8],
            scale1: u128,
            left_sums: &'a [u128; 8],
            right_sums: &'a [u128; 8],
            intersections: &'a [[u128; 8]; 8],
        }
        impl<S: Simd> Operation<S> for CrossCheck<'_> {
            type Output = ([u128; 8], [u128; 8], [[u128; 8]; 8]);
            fn portable(self, s: S) -> Self::Output {
                let mut acc_l = [[0u128; 3]; 8];
                let mut acc_r = [[0u128; 3]; 8];
                let mut acc_c = [[[0u128; 3]; 8]; 8];
                simd::GkrCrossSums2Fold {
                    acc_left: &mut acc_l,
                    acc_right: &mut acc_r,
                    acc_cross: &mut acc_c,
                    left0: self.left0,
                    right0: self.right0,
                    scale0: self.scale0,
                    left1: self.left1,
                    right1: self.right1,
                    scale1: self.scale1,
                    left_sums: self.left_sums,
                    right_sums: self.right_sums,
                    intersections: self.intersections,
                }
                .portable(s);
                let rl = acc_l.map(|parts| simd::ReduceKaratsuba { parts }.portable(s));
                let rr = acc_r.map(|parts| simd::ReduceKaratsuba { parts }.portable(s));
                let rc =
                    acc_c.map(|row| row.map(|parts| simd::ReduceKaratsuba { parts }.portable(s)));
                (rl, rr, rc)
            }
        }
        check_consistent(|| CrossCheck {
            left0: &left0,
            right0: &right0,
            scale0: full_s,
            left1: &left1,
            right1: &right1,
            scale1: short_s,
            left_sums: &left_sums,
            right_sums: &right_sums,
            intersections: &intersections,
        });
    }

    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_feature = "aes",
        target_endian = "little"
    ))]
    #[test]
    fn aarch64_kernels_match_portable_reference() {
        assert!(opt_f_enabled());
        let mut state = 0xdead_beef_cafe_babe_0123_4567_89ab_cdefu128;
        let mut next = || {
            state = state
                .wrapping_mul(0x2360_ed05_1fc6_5da4_4385_df64_9fcc_f645)
                .wrapping_add(0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f);
            state ^ (state >> 67)
        };
        let corners: [u128; 8] = [0, 1, 2, 0x87, 1 << 63, 1 << 64, 1 << 127, u128::MAX];
        let edge_lens: &[usize] = &[0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 65, 257];
        let a: Vec<F128> = (0..260)
            .map(|i| F128(if i < 8 { corners[i] } else { next() }))
            .collect();
        let b: Vec<F128> = (0..260)
            .map(|i| F128(if i < 8 { corners[7 - i] } else { next() }))
            .collect();
        let c: Vec<F128> = (0..260).map(|_| F128(next())).collect();
        let d: Vec<F128> = (0..260).map(|_| F128(next())).collect();
        let ref_prod: Vec<F128> = a
            .iter()
            .zip(&b)
            .map(|(&x, &y)| reference_mul(x, y))
            .collect();
        let ref_sq: Vec<F128> = a.iter().map(|&x| reference_mul(x, x)).collect();

        // Scalar ops: mul, square, inverse
        for i in 0..64 {
            assert_eq!(a[i] * b[i], ref_prod[i], "mul i={i}");
            assert_eq!(a[i].square(), ref_sq[i], "square i={i}");
            if a[i] != F128::ZERO {
                let inv = a[i].inverse();
                assert_eq!(reference_mul(a[i], inv), F128::ONE, "inverse i={i}");
            }
        }

        // independent_products & low_limb_products
        let a5: [F128; 5] = core::array::from_fn(|i| a[i]);
        let b5: [F128; 5] = core::array::from_fn(|i| b[i]);
        assert_eq!(independent_products(a5, b5), ref_prod[..5]);
        let low_s = next() as u64;
        let exp_low5: [F128; 5] =
            core::array::from_fn(|i| reference_mul(a5[i], F128(low_s as u128)));
        assert_eq!(low_limb_products(a5, low_s), exp_low5);

        let full_scalar = F128(next());
        let short_scalar = F128((next() as u64) as u128);
        let scalars = [F128::ZERO, F128::ONE, short_scalar, full_scalar];

        for &len in edge_lens {
            // add_pairs / dot
            let exp_dot = ref_prod[..len]
                .iter()
                .copied()
                .fold(F128::ZERO, |x, y| x + y);
            let mut ps = ProductSum::default();
            ps.add(F128(31), F128(17));
            ps.add_pairs(&a[..len], &b[..len]);
            assert_eq!(
                ps.sum(),
                exp_dot + reference_mul(F128(31), F128(17)),
                "add_pairs len={len}"
            );

            // mul_slices, mul_assign_slice, square_slice
            let mut out = vec![F128::ZERO; len];
            mul_slices(&a[..len], &b[..len], &mut out);
            assert_eq!(out, ref_prod[..len], "mul_slices len={len}");
            let mut assign = a[..len].to_vec();
            mul_assign_slice(&mut assign, &b[..len]);
            assert_eq!(assign, ref_prod[..len], "mul_assign_slice len={len}");
            square_slice(&a[..len], &mut out);
            assert_eq!(out, ref_sq[..len], "square_slice len={len}");

            // scalar kernels (including short scalar fast paths)
            for &s in &scalars {
                let exp_s: Vec<F128> = a[..len].iter().map(|&x| reference_mul(x, s)).collect();
                mul_scalar_into(&a[..len], &mut out, s);
                assert_eq!(out, exp_s, "mul_scalar_into len={len}");
                let mut ip = a[..len].to_vec();
                mul_scalar_in_place(&mut ip, s);
                assert_eq!(ip, exp_s, "mul_scalar_in_place len={len}");

                let mut lo = a[..len].to_vec();
                let mut hi = vec![F128::ZERO; len];
                mul_and_xor_scalar(&mut lo, &mut hi, s);
                for i in 0..len {
                    assert_eq!(hi[i], exp_s[i], "mul_and_xor hi len={len} i={i}");
                    assert_eq!(lo[i], a[i] + exp_s[i], "mul_and_xor lo len={len} i={i}");
                }

                mul_add_scalar_into(&a[..len], &b[..len], &mut out, s);
                for i in 0..len {
                    assert_eq!(
                        out[i],
                        a[i] + reference_mul(b[i], s),
                        "mul_add_scalar_into len={len} i={i}"
                    );
                }

                // bind_pairs_in_place
                let mut bp = a[..len].to_vec();
                bind_pairs_in_place(&mut bp, s);
                for i in 0..len / 2 {
                    assert_eq!(
                        bp[i],
                        reference_fold(a[2 * i], a[2 * i + 1], s),
                        "bind_pairs len={len} i={i}"
                    );
                }

                // bind_halves_in_place
                let mut bh = a[..len].to_vec();
                bind_halves_in_place(&mut bh, &b[..len], s);
                for i in 0..len {
                    assert_eq!(
                        bh[i],
                        reference_fold(a[i], b[i], s),
                        "bind_halves len={len} i={i}"
                    );
                }
            }

            // sumcheck_dot_round & fold_sumcheck_dot_round
            assert_eq!(
                sumcheck_dot_round(&a[..len], &b[..len]),
                reference_round(&a[..len], &b[..len]),
                "sumcheck_dot_round len={len}"
            );
            let mut fl = a[..len].to_vec();
            let mut fr = b[..len].to_vec();
            let got = fold_sumcheck_dot_round(&mut fl, &mut fr, full_scalar);
            let exp_l: Vec<F128> = a[..len]
                .chunks(2)
                .map(|ch| {
                    reference_fold(ch[0], ch.get(1).copied().unwrap_or(F128::ZERO), full_scalar)
                })
                .collect();
            let exp_r: Vec<F128> = b[..len]
                .chunks(2)
                .map(|ch| {
                    reference_fold(ch[0], ch.get(1).copied().unwrap_or(F128::ZERO), full_scalar)
                })
                .collect();
            assert_eq!(&fl[..len.div_ceil(2)], exp_l.as_slice());
            assert_eq!(&fr[..len.div_ceil(2)], exp_r.as_slice());
            assert_eq!(got, reference_round(&exp_l, &exp_r));

            // dot_interleaved_pairs (including unequal slice lengths)
            let pairs: Vec<[F128; 2]> = (0..len).map(|i| [a[i], c[i]]).collect();
            let mut exp_ip = [F128::ZERO; 2];
            for (p, &w) in pairs.iter().zip(&b[..len]) {
                exp_ip[0] += reference_mul(p[0], w);
                exp_ip[1] += reference_mul(p[1], w);
            }
            assert_eq!(
                dot_interleaved_pairs(&pairs, &b[..len]),
                exp_ip,
                "dot_interleaved_pairs len={len}"
            );
            if len > 0 {
                let mut exp_short = [F128::ZERO; 2];
                for (p, &w) in pairs.iter().zip(&b[..len - 1]) {
                    exp_short[0] += reference_mul(p[0], w);
                    exp_short[1] += reference_mul(p[1], w);
                }
                assert_eq!(dot_interleaved_pairs(&pairs, &b[..len - 1]), exp_short);
            }

            // gkr_eval_block
            for send_one in [false, true] {
                let mut exp_e = F128::ZERO;
                let mut exp_q = F128::ZERO;
                for i in 0..len {
                    let (va, vb) = if send_one { (b[i], d[i]) } else { (a[i], c[i]) };
                    exp_e += reference_mul(a[len - 1 - i], reference_mul(va, vb));
                    exp_q += reference_mul(a[len - 1 - i], reference_mul(a[i] + b[i], c[i] + d[i]));
                }
                let low: Vec<F128> = (0..len).map(|i| a[len - 1 - i]).collect();
                assert_eq!(
                    gkr_eval_block(&low, &a[..len], &b[..len], &c[..len], &d[..len], send_one),
                    [exp_e, exp_q],
                    "gkr_eval_block len={len} send_one={send_one}"
                );
            }

            // eval_blocks_product_strip
            let mut lsum = ProductSum::default();
            let mut rsum = ProductSum::default();
            eval_blocks_product_strip(
                &mut lsum,
                &mut rsum,
                &a[..len],
                &b[..len],
                &c[..len],
                &d[..len],
            );
            let mut exp_l = F128::ZERO;
            let mut exp_r = F128::ZERO;
            for i in 0..len {
                exp_l += reference_mul(a[i], c[i]);
                exp_r += reference_mul(reference_mul(a[i], b[i]), d[i]);
            }
            assert_eq!(
                lsum.sum(),
                exp_l,
                "eval_blocks_product_strip left len={len}"
            );
            assert_eq!(
                rsum.sum(),
                exp_r,
                "eval_blocks_product_strip right len={len}"
            );
        }

        // batch_weights_kernel (tests <= 16 and > 16 rows)
        for &nrows in &[0usize, 1, 3, 16, 17, 20] {
            let gamma: Vec<F128> = (0..=nrows).map(|_| F128(next())).collect();
            for &len in &[0usize, 1, 2, 3, 4, 5, 7, 17, 65] {
                let rows: Vec<Vec<F128>> = (0..nrows)
                    .map(|_| (0..len).map(|_| F128(next())).collect())
                    .collect();
                let mut w = a[..len].to_vec();
                let mut expected = w.clone();
                for i in 0..len {
                    let mut s = reference_mul(gamma[0], expected[i]);
                    for r in 0..nrows {
                        s += reference_mul(gamma[1 + r], rows[r][i]);
                    }
                    expected[i] = s;
                }
                batch_weights_kernel(&mut w, &gamma, &rows);
                assert_eq!(w, expected, "batch_weights nrows={nrows} len={len}");
            }
        }

        // batch_interleaved_kernel
        for &lanes in &[1usize, 2, 3, 4, 5, 7, 8, 9, 16] {
            let chunks = 5;
            let nfactors = 4;
            let gamma0 = F128(next());
            let factors: Vec<(Vec<F128>, Vec<F128>)> = (0..nfactors)
                .map(|_| {
                    (
                        (0..chunks).map(|_| F128(next())).collect(),
                        (0..lanes).map(|_| F128(next())).collect(),
                    )
                })
                .collect();
            let mut w: Vec<F128> = (0..chunks * lanes).map(|_| F128(next())).collect();
            let mut expected = w.clone();
            for i in 0..chunks {
                for j in 0..lanes {
                    let idx = i * lanes + j;
                    let mut s = reference_mul(gamma0, expected[idx]);
                    for (outer, powers) in &factors {
                        s += reference_mul(outer[i], powers[j]);
                    }
                    expected[idx] = s;
                }
            }
            batch_interleaved_kernel(&mut w, gamma0, &factors, lanes);
            assert_eq!(w, expected, "batch_interleaved lanes={lanes}");
        }

        // evaluate_coset_kernel (small + L1-blocked + all short/full twiddle combos + empty + odd/even stages)
        for &(lanes, stages, short_mode) in &[
            (1, 0, 0),
            (1, 1, 0),
            (1, 1, 1), // exercises coset_one_stage_inner::<false>
            (1, 2, 0), // short high, short low
            (1, 2, 1), // full high, full low
            (1, 2, 2), // short high, full low (coset_two_stage_inner::<true, false>)
            (1, 2, 3), // full high, short low (coset_two_stage_inner::<false, true>)
            (2, 3, 1), // full one-stage at stage 0
            (4, 4, 0),
            (4, 5, 0),
            (4, 12, 0),
        ] {
            let n = lanes << stages;
            let init: Vec<F128> = (0..n).map(|_| F128(next())).collect();
            let mut make_val = |i: usize| -> F128 {
                let short = match short_mode {
                    0 => i < 2,
                    1 => false,
                    2 => i == stages - 1,
                    _ => i + 1 < stages,
                };
                F128(if short {
                    (next() as u32) as u128
                } else {
                    next()
                })
            };
            let shifts: Vec<F128> = (0..stages).map(&mut make_val).collect();
            let twiddles: Vec<Vec<F128>> = (0..stages)
                .map(|i| {
                    let cnt = 1usize << (stages - 1 - i);
                    (0..cnt).map(|_| make_val(i)).collect()
                })
                .collect();
            let mut got = init.clone();
            let mut expected = init.clone();
            for i in (0..stages).rev() {
                let bw = lanes << (i + 1);
                let half = bw / 2;
                for (k, block) in expected.chunks_exact_mut(bw).enumerate() {
                    let tw = twiddles[i][k] + shifts[i];
                    let (lo, hi) = block.split_at_mut(half);
                    for (l, h) in lo.iter_mut().zip(hi) {
                        *l += reference_mul(*h, tw);
                        *h += *l;
                    }
                }
            }
            evaluate_coset_kernel(&mut got, lanes, &shifts, &twiddles);
            assert_eq!(
                got, expected,
                "evaluate_coset lanes={lanes} stages={stages}"
            );
            #[cfg(all(
                target_arch = "aarch64",
                target_feature = "aes",
                target_endian = "little"
            ))]
            {
                let mut dst = vec![F128(0xdead_beef_cafe_babe_0123_4567_89ab_cdef); n];
                // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
                #[allow(unsafe_code)]
                unsafe {
                    aarch64::evaluate_coset_from(&init, &mut dst, lanes, &shifts, &twiddles);
                }
                assert_eq!(
                    dst, expected,
                    "evaluate_coset_from lanes={lanes} stages={stages} short_mode={short_mode}"
                );
            }
        }

        // Dedicated edge-case & randomized coverage for AArch64 fused evaluate_coset_from
        // (covers all SHORT_HIGH/SHORT_LOW const-generic branches, asymmetric ll/lr,
        // unrolled + scalar tail loops, zero/impulse/MAX inputs, and dirty dst buffers).
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "aes",
            target_endian = "little"
        ))]
        {
            let scalar_coset_fft = |src: &[F128],
                                    lanes: usize,
                                    shifts: &[F128],
                                    twiddles: &[Vec<F128>]|
             -> Vec<F128> {
                let mut out = src.to_vec();
                for i in (0..twiddles.len()).rev() {
                    let bw = lanes << (i + 1);
                    let half = bw / 2;
                    for (k, block) in out.chunks_exact_mut(bw).enumerate() {
                        let tw = twiddles[i][k] + shifts[i];
                        let (lo, hi) = block.split_at_mut(half);
                        for (l, h) in lo.iter_mut().zip(hi) {
                            *l += reference_mul(*h, tw);
                            *h += *l;
                        }
                    }
                }
                out
            };

            let cases: &[(usize, usize, u8)] = &[
                (1, 0, 0),
                (4, 0, 0),
                (1, 1, 0), // 1-stage tail (half=1), short
                (1, 1, 1), // 1-stage tail (half=1), wide
                (2, 1, 0), // 1-stage tail (half=2), short
                (2, 1, 1), // 1-stage tail (half=2), wide
                (4, 1, 0), // 1-stage 4-way loop (half=4), short
                (4, 1, 1), // 1-stage 4-way loop (half=4), wide
                (1, 2, 0), // 2-stage tail (n=1), <true, true>
                (1, 2, 1), // 2-stage tail (n=1), <false, false>
                (1, 2, 2), // 2-stage tail (n=1), <true, false>
                (1, 2, 3), // 2-stage tail (n=1), <false, true>
                (1, 2, 4), // 2-stage tail (n=1), short high, ll short & lr wide
                (1, 2, 5), // 2-stage tail (n=1), wide high, ll wide & lr short
                (2, 2, 0), // 2-stage 2-way loop (n=2), <true, true>
                (2, 2, 2), // 2-stage 2-way loop (n=2), <true, false>
                (2, 2, 3), // 2-stage 2-way loop (n=2), <false, true>
                (2, 2, 1), // 2-stage 2-way loop (n=2), <false, false>
                (1, 3, 0), // odd 3-stage, short top
                (1, 3, 1), // odd 3-stage, wide top
                (8, 3, 1),
                (16, 4, 2),
                (16, 5, 3),
                (4, 6, 4),
                (8, 8, 5),
                (4, 12, 0),
            ];
            for &(lanes, stages, mode) in cases {
                let n = lanes << stages;
                let mut shifts = vec![F128::ZERO; stages];
                let mut twiddles: Vec<Vec<F128>> = (0..stages)
                    .map(|i| vec![F128::ZERO; 1usize << (stages - 1 - i)])
                    .collect();
                for i in 0..stages {
                    let top_i = i + 1 == stages;
                    let second_i = i + 2 == stages;
                    let mut make = |short: bool| {
                        if short {
                            F128((next() as u64) as u128)
                        } else {
                            F128(next() | (1u128 << 64))
                        }
                    };
                    match mode {
                        0 => {
                            shifts[i] = make(true);
                            for t in &mut twiddles[i] {
                                *t = make(true);
                            }
                        }
                        1 => {
                            shifts[i] = make(false);
                            for t in &mut twiddles[i] {
                                *t = make(false);
                            }
                        }
                        2 => {
                            shifts[i] = make(top_i);
                            for t in &mut twiddles[i] {
                                *t = make(top_i);
                            }
                        }
                        3 => {
                            shifts[i] = make(!top_i);
                            for t in &mut twiddles[i] {
                                *t = make(!top_i);
                            }
                        }
                        4 => {
                            // short high, ll short, lr wide
                            shifts[i] = make(true);
                            for (idx, t) in twiddles[i].iter_mut().enumerate() {
                                *t = make(!(second_i && idx == 1));
                            }
                        }
                        _ => {
                            // wide high, ll wide, lr short
                            shifts[i] = make(!top_i);
                            for (idx, t) in twiddles[i].iter_mut().enumerate() {
                                *t = make(!(top_i || (second_i && idx == 0)));
                            }
                        }
                    }
                }

                // Random input, plus edge-case inputs (zeros, single impulse, all-MAX) for small domains.
                let mut inputs = vec![(0..n).map(|_| F128(next())).collect::<Vec<_>>()];
                if n <= 64 {
                    inputs.push(vec![F128::ZERO; n]);
                    let mut impulse = vec![F128::ZERO; n];
                    impulse[n - 1] = F128::ONE;
                    inputs.push(impulse);
                    inputs.push(vec![F128(u128::MAX); n]);
                }
                for (case_idx, src) in inputs.iter().enumerate() {
                    let expected = scalar_coset_fft(src, lanes, &shifts, &twiddles);
                    let mut dst = vec![F128(0xa5a5_5a5a_dead_beef_1357_2468_face_feed); n];
                    // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
                    #[allow(unsafe_code)]
                    unsafe {
                        aarch64::evaluate_coset_from(src, &mut dst, lanes, &shifts, &twiddles);
                    }
                    assert_eq!(
                        dst, expected,
                        "aarch64::evaluate_coset_from lanes={lanes} stages={stages} mode={mode} case={case_idx}"
                    );
                }
            }
        }

        // word_images_batch
        let rows: [Vec<F128>; 6] = core::array::from_fn(|r| {
            let sz = if r < 5 { 1 << 11 } else { 1 << 9 };
            (0..sz).map(|_| F128(next())).collect()
        });
        let mut exps: Vec<u64> = (0..260).map(|_| next() as u64).collect();
        exps[0] = 0;
        exps[1] = u64::MAX;
        exps[2] = (1u64 << 55) - 1;
        exps[3] = 1u64 << 55;
        for &len in edge_lens {
            let mut out = vec![F128::ZERO; len];
            word_images_batch(&rows, &exps[..len], &mut out);
            const W: usize = 11;
            const M: u64 = (1 << W) - 1;
            for i in 0..len {
                let e = exps[i];
                let expected = reference_mul(
                    reference_mul(
                        reference_mul(rows[0][(e & M) as usize], rows[1][((e >> W) & M) as usize]),
                        reference_mul(
                            rows[2][((e >> (2 * W)) & M) as usize],
                            rows[3][((e >> (3 * W)) & M) as usize],
                        ),
                    ),
                    reference_mul(
                        rows[4][((e >> (4 * W)) & M) as usize],
                        rows[5][((e >> (5 * W)) & M) as usize],
                    ),
                );
                assert_eq!(out[i], expected, "word_images_batch len={len} i={i}");
            }
        }

        // ring_switch_packed_round & ring_switch_bind_and_packed_round
        let lookup: [F128; 256] = core::array::from_fn(|_| F128(next()));
        for &width in &[1usize, 2, 4, 8] {
            let per_word = 64 / width;
            for &nwords in &[0usize, 1, 2, 3] {
                let words: Vec<u64> = (0..nwords).map(|_| next() as u64).collect();
                let wlen = nwords * per_word;
                let weights: Vec<F128> = (0..wlen).map(|_| F128(next())).collect();
                let mut exp_e = F128::ZERO;
                let mut exp_q = F128::ZERO;
                for (&word, wchunk) in words.iter().zip(weights.chunks_exact(per_word)) {
                    let mut bits = word;
                    for pair in wchunk.chunks_exact(2) {
                        let a0 = lookup[usize::from(bits as u8)];
                        let a1 = lookup[usize::from((bits >> width) as u8)];
                        exp_e += reference_mul(a0, pair[0]);
                        exp_q += reference_mul(a0 + a1, pair[0] + pair[1]);
                        bits >>= 2 * width;
                    }
                }
                assert_eq!(
                    ring_switch_packed_round(&words, &weights, &lookup, width),
                    [exp_e, exp_q],
                    "ring_switch_packed_round width={width} nwords={nwords}"
                );

                // Test bind_and_packed_round with exact, extra-even, and odd weight lengths against scalar reference.
                for extra in [0usize, 1, 6, 7] {
                    let total_w = 2 * wlen + extra;
                    let init_w: Vec<F128> = (0..total_w).map(|_| F128(next())).collect();
                    let mut got_w = init_w.clone();
                    let got_res = ring_switch_bind_and_packed_round(
                        &words,
                        &mut got_w,
                        full_scalar,
                        &lookup,
                        width,
                    );
                    let mut ref_w = init_w;
                    for i in 0..total_w / 2 {
                        ref_w[i] = reference_fold(ref_w[2 * i], ref_w[2 * i + 1], full_scalar);
                    }
                    let mut ref_e = F128::ZERO;
                    let mut ref_q = F128::ZERO;
                    for (&word, wchunk) in words.iter().zip(ref_w[..wlen].chunks_exact(per_word)) {
                        let mut bits = word;
                        for pair in wchunk.chunks_exact(2) {
                            let a0 = lookup[usize::from(bits as u8)];
                            let a1 = lookup[usize::from((bits >> width) as u8)];
                            ref_e += reference_mul(a0, pair[0]);
                            ref_q += reference_mul(a0 + a1, pair[0] + pair[1]);
                            bits >>= 2 * width;
                        }
                    }
                    assert_eq!(got_res, [ref_e, ref_q]);
                    assert_eq!(&got_w[..total_w / 2], &ref_w[..total_w / 2]);
                }
            }
        }

        // gkr_cross_sums_2fold
        let mut acc_left: [ProductSum; 8] = Default::default();
        let mut acc_right: [ProductSum; 8] = Default::default();
        let mut acc_cross: [[ProductSum; 8]; 8] = Default::default();
        let mut exp_left = [F128::ZERO; 8];
        let mut exp_right = [F128::ZERO; 8];
        let mut exp_cross = [[F128::ZERO; 8]; 8];
        for _ in 0..3 {
            let left0: [F128; 8] = core::array::from_fn(|_| F128(next()));
            let right0: [F128; 8] = core::array::from_fn(|_| F128(next()));
            let scale0 = F128(next());
            let left1: [F128; 8] = core::array::from_fn(|_| F128(next()));
            let right1: [F128; 8] = core::array::from_fn(|_| F128(next()));
            let scale1 = F128(next());
            let left_sums: [F128; 8] = core::array::from_fn(|_| F128(next()));
            let right_sums: [F128; 8] = core::array::from_fn(|_| F128(next()));
            let intersections: [[F128; 8]; 8] =
                core::array::from_fn(|_| core::array::from_fn(|_| F128(next())));
            gkr_cross_sums_2fold(
                &mut acc_left,
                &mut acc_right,
                &mut acc_cross,
                &left0,
                &right0,
                scale0,
                &left1,
                &right1,
                scale1,
                &left_sums,
                &right_sums,
                &intersections,
            );
            for i in 0..8 {
                exp_left[i] += reference_mul(left0[i] + left1[i], left_sums[i]);
                exp_right[i] += reference_mul(
                    reference_mul(scale0, right0[i]) + reference_mul(scale1, right1[i]),
                    right_sums[i],
                );
                for j in 0..8 {
                    exp_cross[i][j] += reference_mul(
                        reference_mul(left0[i], right0[j]) + reference_mul(left1[i], right1[j]),
                        intersections[i][j],
                    );
                }
            }
        }
        for (got, exp) in acc_left.into_iter().zip(exp_left) {
            assert_eq!(got.sum(), exp);
        }
        for (got, exp) in acc_right.into_iter().zip(exp_right) {
            assert_eq!(got.sum(), exp);
        }
        for (got_row, exp_row) in acc_cross.into_iter().zip(exp_cross) {
            for (got, exp) in got_row.into_iter().zip(exp_row) {
                assert_eq!(got.sum(), exp);
            }
        }

        // triple_products_4
        let g_lo: [F128; 4] = core::array::from_fn(|i| a[i]);
        let l_lo: [F128; 4] = core::array::from_fn(|i| b[i]);
        let (gs, ls, rs) = triple_products_4(g_lo, full_scalar, l_lo, short_scalar);
        for k in 0..4 {
            let eg = reference_mul(g_lo[k], full_scalar);
            let el = reference_mul(l_lo[k], short_scalar);
            let er = reference_mul(eg, el);
            assert_eq!(gs[k], eg);
            assert_eq!(ls[k], el);
            assert_eq!(rs[k], er);
        }

        // bind_and_batch_weights (tests 0..20 rows and edge lengths including odd/empty)
        for &nrows in &[0usize, 1, 2, 3, 4, 16, 17, 20] {
            let gamma: Vec<F128> = (0..=nrows).map(|_| F128(next())).collect();
            for &len in &[0usize, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 18, 34, 130] {
                let half = len / 2;
                let row_vecs: Vec<Vec<F128>> = (0..nrows)
                    .map(|_| (0..half).map(|_| F128(next())).collect())
                    .collect();
                let row_refs: Vec<&[F128]> = row_vecs.iter().map(Vec::as_slice).collect();
                let init: Vec<F128> = (0..len).map(|_| F128(next())).collect();
                for &x in &scalars {
                    let mut got = init.clone();
                    bind_and_batch_weights(&mut got, x, &gamma, &row_refs);
                    for i in 0..half {
                        let folded = reference_fold(init[2 * i], init[2 * i + 1], x);
                        let mut expected = reference_mul(gamma[0], folded);
                        for r in 0..nrows {
                            expected += reference_mul(gamma[1 + r], row_vecs[r][i]);
                        }
                        assert_eq!(
                            got[i], expected,
                            "bind_and_batch_weights nrows={nrows} len={len} i={i}"
                        );
                    }
                }
            }
        }

        // bind_and_batch_interleaved (tests lane counts, row counts, factor counts)
        for &lanes in &[1usize, 2, 3, 4, 5, 7, 8, 9, 16] {
            for &nfactors in &[0usize, 1, 2, 3, 5] {
                for &chunks in &[0usize, 1, 2, 5] {
                    let half = chunks * lanes;
                    let len = 2 * half;
                    let factor_vecs: Vec<(Vec<F128>, Vec<F128>)> = (0..nfactors)
                        .map(|_| {
                            (
                                (0..chunks).map(|_| F128(next())).collect(),
                                (0..lanes).map(|_| F128(next())).collect(),
                            )
                        })
                        .collect();
                    let factor_refs: Vec<(&[F128], &[F128])> = factor_vecs
                        .iter()
                        .map(|(o, p)| (o.as_slice(), p.as_slice()))
                        .collect();
                    let init: Vec<F128> = (0..len).map(|_| F128(next())).collect();
                    let gamma0 = F128(next());
                    for &x in &[F128::ZERO, F128::ONE, full_scalar] {
                        let mut got = init.clone();
                        bind_and_batch_interleaved(&mut got, x, gamma0, &factor_refs, lanes);
                        for i in 0..chunks {
                            for j in 0..lanes {
                                let idx = i * lanes + j;
                                let folded = reference_fold(init[2 * idx], init[2 * idx + 1], x);
                                let mut expected = reference_mul(gamma0, folded);
                                for (outer, powers) in &factor_vecs {
                                    expected += reference_mul(outer[i], powers[j]);
                                }
                                assert_eq!(
                                    got[idx], expected,
                                    "bind_and_batch_interleaved lanes={lanes} nf={nfactors} c={chunks} idx={idx}"
                                );
                            }
                        }
                    }
                }
            }
        }

        // deep_eval_and_sumcheck (tests 0, 1, 2, 3, 4 DEEP rows across even lengths including 0, 2, 4, 6, 10, 66)
        for &nrows in &[0usize, 1, 2, 3, 4] {
            for &pairs in &[0usize, 1, 2, 3, 4, 5, 7, 17, 33] {
                let len = 2 * pairs;
                let msg: Vec<F128> = (0..len).map(|_| F128(next())).collect();
                let w: Vec<F128> = (0..len).map(|_| F128(next())).collect();
                let row_vecs: Vec<Vec<F128>> = (0..nrows)
                    .map(|_| (0..pairs).map(|_| F128(next())).collect())
                    .collect();
                let row_refs: Vec<&[F128]> = row_vecs.iter().map(Vec::as_slice).collect();
                let mut got_deep = vec![[F128::ZERO; 2]; nrows];
                let got_sc = deep_eval_and_sumcheck(&msg, &w, &row_refs, &mut got_deep);
                assert_eq!(
                    got_sc,
                    reference_round(&msg, &w),
                    "deep_eval_and_sumcheck sc nrows={nrows} pairs={pairs}"
                );
                for r in 0..nrows {
                    let mut exp = [F128::ZERO; 2];
                    for p in 0..pairs {
                        exp[0] += reference_mul(msg[2 * p], row_vecs[r][p]);
                        exp[1] += reference_mul(msg[2 * p + 1], row_vecs[r][p]);
                    }
                    assert_eq!(
                        got_deep[r], exp,
                        "deep_eval_and_sumcheck deep nrows={nrows} pairs={pairs} r={r}"
                    );
                }
            }
        }
    }

    proptest::proptest! {
        #[test]
        fn fused_beep_kernels_match_reference(
            pairs in 0usize..35,
            lanes in 1usize..10,
            x_bits in proptest::num::u128::ANY,
            g0_bits in proptest::num::u128::ANY,
            g1_bits in proptest::num::u128::ANY,
            g2_bits in proptest::num::u128::ANY,
            g3_bits in proptest::num::u128::ANY,
            seed in proptest::num::u64::ANY,
        ) {
            let mut st = u128::from(seed) ^ 0x9e37_79b9_7f4a_7c15_1234_5678_9abc_def1;
            let mut next_f = || {
                st = st.wrapping_mul(0x2545_f491_4f6c_dd1d_0000_0001).wrapping_add(1);
                F128(st ^ (st >> 59))
            };
            let len = 2 * pairs;
            let msg: Vec<F128> = (0..len).map(|_| next_f()).collect();
            let weights: Vec<F128> = (0..len).map(|_| next_f()).collect();
            let rows: [Vec<F128>; 3] = core::array::from_fn(|_| (0..pairs).map(|_| next_f()).collect());
            let row_refs = [rows[0].as_slice(), rows[1].as_slice(), rows[2].as_slice()];

            let mut deep_out = [[F128::ZERO; 2]; 3];
            let sc = deep_eval_and_sumcheck(&msg, &weights, &row_refs, &mut deep_out);
            let mut exp_c0 = F128::ZERO;
            let mut exp_c2 = F128::ZERO;
            let mut exp_deep = [[F128::ZERO; 2]; 3];
            for p in 0..pairs {
                let m0 = msg[2 * p];
                let m1 = msg[2 * p + 1];
                let w0 = weights[2 * p];
                let w1 = weights[2 * p + 1];
                exp_c0 += F128(reference_product(m0.0, w0.0));
                exp_c2 += F128(reference_product((m0 + m1).0, (w0 + w1).0));
                for r in 0..3 {
                    exp_deep[r][0] += F128(reference_product(m0.0, rows[r][p].0));
                    exp_deep[r][1] += F128(reference_product(m1.0, rows[r][p].0));
                }
            }
            proptest::prop_assert_eq!(sc, [exp_c0, exp_c2]);
            proptest::prop_assert_eq!(deep_out, exp_deep);

            let x = F128(x_bits);
            let gamma = [F128(g0_bits), F128(g1_bits), F128(g2_bits), F128(g3_bits)];
            let mut got_w = weights.clone();
            bind_and_batch_weights(&mut got_w, x, &gamma, &row_refs);
            for p in 0..pairs {
                let folded = weights[2 * p] + F128(reference_product((weights[2 * p] + weights[2 * p + 1]).0, x.0));
                let mut exp = F128(reference_product(gamma[0].0, folded.0));
                for r in 0..3 {
                    exp += F128(reference_product(gamma[1 + r].0, rows[r][p].0));
                }
                proptest::prop_assert_eq!(got_w[p], exp);
            }

            // Exercise `bind_and_batch_interleaved` across arbitrary lane counts and chunk counts.
            let chunks = pairs / lanes;
            let inter_half = chunks * lanes;
            let inter_init: Vec<F128> = (0..2 * inter_half).map(|_| next_f()).collect();
            let factors: [(Vec<F128>, Vec<F128>); 3] = core::array::from_fn(|_| {
                (
                    (0..chunks).map(|_| next_f()).collect(),
                    (0..lanes).map(|_| next_f()).collect(),
                )
            });
            let factor_refs: [(&[F128], &[F128]); 3] =
                core::array::from_fn(|k| (factors[k].0.as_slice(), factors[k].1.as_slice()));
            let mut got_inter = inter_init.clone();
            bind_and_batch_interleaved(&mut got_inter, x, gamma[0], &factor_refs, lanes);
            for i in 0..chunks {
                for j in 0..lanes {
                    let idx = i * lanes + j;
                    let folded = inter_init[2 * idx]
                        + F128(reference_product((inter_init[2 * idx] + inter_init[2 * idx + 1]).0, x.0));
                    let mut exp = F128(reference_product(gamma[0].0, folded.0));
                    for (outer, powers) in &factors {
                        exp += F128(reference_product(outer[i].0, powers[j].0));
                    }
                    proptest::prop_assert_eq!(got_inter[idx], exp);
                }
            }
        }
    }

    #[test]
    fn evaluate_coset_all_stage_counts_match_reference() {
        let mut st = 0x55aa_1234_9876_fedc_0123_4567_89ab_cdef_u128;
        let mut next_f = || {
            st = st
                .wrapping_mul(0x2545_f491_4f6c_dd1d_0000_0001)
                .wrapping_add(1);
            F128(st ^ (st >> 59))
        };
        // Cover every 3-/2-/1-stage decomposition (1..=9), both L1-blocked and
        // outer (> 4096 elems) passes, and both short (< 2^64) and full twiddles.
        for &(stages, lanes, short_bot) in &[
            (1usize, 1usize, false),
            (2, 4, true),
            (3, 4, true),
            (3, 4, false),
            (4, 2, false),
            (5, 2, true),
            (6, 2, false),
            (7, 64, true),  // 8192 elems -> triggers outer 3-stage + L1 2+2
            (8, 32, false), // 8192 elems -> triggers outer 3-stage + L1 3+2
            (9, 16, true),  // 8192 elems -> triggers outer 3-stage + L1 3+3
        ] {
            let n = lanes << stages;
            let mut input: Vec<F128> = (0..n).map(|_| next_f()).collect();
            // Inject extreme bit patterns in the first elements.
            for (slot, &edge) in input.iter_mut().zip(&[
                0u128,
                1,
                1 << 63,
                1 << 64,
                1 << 127,
                u128::MAX,
                0x87,
                u128::MAX ^ 1,
            ]) {
                *slot = F128(edge);
            }
            let shifts: Vec<F128> = (0..stages)
                .map(|i| {
                    let v = next_f();
                    if short_bot && i == 0 {
                        F128(v.0 & u64::MAX as u128)
                    } else {
                        v
                    }
                })
                .collect();
            let twiddles: Vec<Vec<F128>> = (0..stages)
                .map(|i| {
                    (0..(1 << (stages - 1 - i)))
                        .map(|_| {
                            let v = next_f();
                            if short_bot && i == 0 {
                                F128(v.0 & u64::MAX as u128)
                            } else {
                                v
                            }
                        })
                        .collect()
                })
                .collect();

            let mut expected = input.clone();
            for i in (0..stages).rev() {
                let block_width = lanes << (i + 1);
                let half = block_width / 2;
                for (block, &tw) in expected.chunks_exact_mut(block_width).zip(&twiddles[i]) {
                    let t = tw + shifts[i];
                    let (lo, hi) = block.split_at_mut(half);
                    for (a, b) in lo.iter_mut().zip(hi.iter_mut()) {
                        *a = F128(a.0 ^ reference_product(b.0, t.0));
                        *b = F128(b.0 ^ a.0);
                    }
                }
            }

            let mut actual = input;
            evaluate_coset_kernel(&mut actual, lanes, &shifts, &twiddles);
            assert_eq!(
                actual, expected,
                "evaluate_coset mismatch for stages={stages} lanes={lanes} short_bot={short_bot}"
            );
        }
    }

    proptest::proptest! {
        #[test]
        fn batched_rows_match_bitwise_products(
            row in proptest::collection::vec(proptest::num::u128::ANY, 0..65),
            lane_count in 1usize..18,
            scalar in proptest::num::u128::ANY,
        ) {
            let weights = row.iter().copied().map(F128).collect::<Vec<_>>();
            let coefficients = row.iter().flat_map(|&x| {
                (0..lane_count).map(move |j| F128(x.rotate_left(j as u32) ^ scalar))
            }).collect::<Vec<_>>();
            let mut lanes = vec![F128::ZERO; lane_count];
            evaluate_rows_kernel(&coefficients, &weights, lane_count, &mut lanes);
            for (lane, value) in lanes.into_iter().enumerate() {
                let expected = row.iter().enumerate().fold(0, |sum, (i, &x)| {
                    sum ^ reference_product(x, coefficients[lane_count * i + lane].0)
                });
                proptest::prop_assert_eq!(value.0, expected);
            }
            #[cfg(all(
                target_arch = "aarch64",
                target_feature = "aes",
                target_endian = "little"
            ))]
            {
                let initial: Vec<F128> = (0..lane_count)
                    .map(|j| F128(scalar.rotate_left((j * 7) as u32) ^ 0x55aa_1234_9876_fedc))
                    .collect();
                let mut acc = initial.clone();
                // SAFETY: target guarantees little-endian AArch64 NEON + AES/PMULL.
                #[allow(unsafe_code)]
                unsafe {
                    aarch64::evaluate_rows_xor(&coefficients, &weights, lane_count, &mut acc);
                }
                for (lane, value) in acc.into_iter().enumerate() {
                    let expected = row.iter().enumerate().fold(initial[lane].0, |sum, (i, &x)| {
                        sum ^ reference_product(x, coefficients[lane_count * i + lane].0)
                    });
                    proptest::prop_assert_eq!(value.0, expected);
                }
            }
        }
    }
}
