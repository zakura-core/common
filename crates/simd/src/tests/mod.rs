//! Comprehensive differential and cross-backend consistency tests for
//! `zakura-simd`.

mod sha256_demo;

use alloc::{format, vec::Vec};
use proptest::prelude::*;

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
use crate::Neon;
use crate::{
    ArmV9, EmulatedArmV9, EmulatedNeon, EmulatedScalar, EmulatedX86V3, EmulatedX86V3C,
    EmulatedX86V4C, Operation, Simd, X86V3C, X86V4C, check_consistent, check_dispatch, dispatch,
    test_dispatch,
    transpose::{transpose_4x4_u32, transpose_16x16_u8_in_lanes},
};

// -----------------------------------------------------------------------------
// 1. Specialized Operation examples tested across all 5 emulated + native paths
// -----------------------------------------------------------------------------

/// Leaf operation specializing XOR-then-rotate-right on Armv9 (SVE2 `XAR`).
#[inline(always)]
fn xor_rotate7<S: Simd>(a: S::U32, b: S::U32) -> impl Operation<S, Output = S::U32> {
    struct XorRotate7<S: Simd>(S::U32, S::U32);

    impl<S: Simd> Operation<S> for XorRotate7<S> {
        type Output = S::U32;

        #[inline(always)]
        fn portable(self, simd: S) -> S::U32 {
            simd.u32_rotate_right::<7>(simd.u32_xor(self.0, self.1))
        }

        #[inline(always)]
        fn arm_v9(self, simd: S) -> S::U32
        where
            S: ArmV9,
        {
            simd.u32_xor_rotate_right::<7>(self.0, self.1)
        }
    }

    XorRotate7(a, b)
}

#[inline(always)]
fn mix_step<S: Simd>(simd: S, state: S::U32, key: S::U32) -> S::U32 {
    let mixed = simd.execute(xor_rotate7::<S>(state, key));
    simd.u32_add(mixed, simd.u32_splat(0x9E37_79B9))
}

#[derive(Clone, Copy)]
struct MixWords<'a> {
    input: &'a [u32],
    key: u32,
}

impl<S: Simd> Operation<S> for MixWords<'_> {
    type Output = Vec<u32>;

    #[inline(always)]
    fn portable(self, simd: S) -> Vec<u32> {
        let mut out = self.input.to_vec();
        let key = simd.u32_splat(self.key);
        let full = out.len() / S::U32_LANES * S::U32_LANES;
        for chunk in out[..full].chunks_exact_mut(S::U32_LANES) {
            let v = mix_step(simd, simd.u32_load(chunk), key);
            simd.u32_store(v, chunk);
        }
        for word in &mut out[full..] {
            *word = (*word ^ self.key).rotate_right(7).wrapping_add(0x9E37_79B9);
        }
        out
    }
}

/// GF(2^8) scalar-multiply across a byte slice:
/// - `x86_v3c` (inherited by `x86_v4c`) uses single-instruction GFNI (`VGF2P8MULB`)
///   at 32 bytes/op on `X86V3C` and 64 bytes/op on `X86V4C`.
/// - `portable` uses 4-bit split-nibble table lookups (`u8_table_lookup`).
#[derive(Clone, Copy)]
struct GfMulByConst<'a> {
    input: &'a [u8],
    factor: u8,
}

fn gf_mul_tables(factor: u8) -> ([u8; 16], [u8; 16]) {
    let mut lo = [0u8; 16];
    let mut hi = [0u8; 16];
    for nibble in 0u8..16 {
        lo[usize::from(nibble)] = crate::emulated::shared::gf2p8_mul(nibble, factor);
        hi[usize::from(nibble)] = crate::emulated::shared::gf2p8_mul(nibble << 4, factor);
    }
    (lo, hi)
}

#[inline(always)]
fn gf_mul_vec<S: Simd>(
    v: S::U8,
    factor: u8,
    lo_tbl: S::U8Table,
    hi_tbl: S::U8Table,
) -> impl Operation<S, Output = S::U8> {
    struct GfMulVec<S: Simd> {
        v: S::U8,
        factor: u8,
        lo_tbl: S::U8Table,
        hi_tbl: S::U8Table,
    }

    impl<S: Simd> Operation<S> for GfMulVec<S> {
        type Output = S::U8;

        #[inline(always)]
        fn portable(self, simd: S) -> S::U8 {
            let mask = simd.u8_splat(0x0F);
            let lo_nibbles = simd.u8_and(self.v, mask);
            let hi_nibbles = simd.u8_and(simd.u8_shr::<4>(self.v), mask);
            simd.u8_xor(
                simd.u8_table_lookup(self.lo_tbl, lo_nibbles),
                simd.u8_table_lookup(self.hi_tbl, hi_nibbles),
            )
        }

        #[inline(always)]
        fn x86_v3c(self, simd: S) -> S::U8
        where
            S: X86V3C,
        {
            simd.u8_gf_mul(self.v, simd.u8_splat(self.factor))
        }
    }

    GfMulVec {
        v,
        factor,
        lo_tbl,
        hi_tbl,
    }
}

impl<S: Simd> Operation<S> for GfMulByConst<'_> {
    type Output = Vec<u8>;

    #[inline(always)]
    fn portable(self, simd: S) -> Vec<u8> {
        let (lo_raw, hi_raw) = gf_mul_tables(self.factor);
        let lo_tbl = simd.u8_table_load(&lo_raw);
        let hi_tbl = simd.u8_table_load(&hi_raw);

        let mut out = self.input.to_vec();
        let full = out.len() / S::U8_LANES * S::U8_LANES;
        for chunk in out[..full].chunks_exact_mut(S::U8_LANES) {
            let v = simd.u8_load(chunk);
            let prod = simd.execute(gf_mul_vec::<S>(v, self.factor, lo_tbl, hi_tbl));
            simd.u8_store(prod, chunk);
        }
        for b in &mut out[full..] {
            *b = crate::emulated::shared::gf2p8_mul(*b, self.factor);
        }
        out
    }
}

/// 52-bit limb multiply-accumulate demonstrating `X86V4C` IFMA specialization
/// vs portable `u64_mul_lo32` / scalar arithmetic.
#[derive(Clone, Copy)]
struct Madd52Slices<'a> {
    acc: &'a [u64],
    a: &'a [u64],
    b: &'a [u64],
}

#[inline(always)]
fn madd52_step<S: Simd>(
    acc: S::U64,
    a: S::U64,
    b: S::U64,
) -> impl Operation<S, Output = (S::U64, S::U64)> {
    struct Step<S: Simd>(S::U64, S::U64, S::U64);

    impl<S: Simd> Operation<S> for Step<S> {
        type Output = (S::U64, S::U64);

        #[inline(always)]
        fn portable(self, simd: S) -> (S::U64, S::U64) {
            let mut acc_buf = [0u64; 8];
            let mut a_buf = [0u64; 8];
            let mut b_buf = [0u64; 8];
            simd.u64_store(self.0, &mut acc_buf[..S::U64_LANES]);
            simd.u64_store(self.1, &mut a_buf[..S::U64_LANES]);
            simd.u64_store(self.2, &mut b_buf[..S::U64_LANES]);
            let mut lo = [0u64; 8];
            let mut hi = [0u64; 8];
            for i in 0..S::U64_LANES {
                lo[i] = crate::emulated::shared::madd52lo(acc_buf[i], a_buf[i], b_buf[i]);
                hi[i] = crate::emulated::shared::madd52hi(acc_buf[i], a_buf[i], b_buf[i]);
            }
            (
                simd.u64_load(&lo[..S::U64_LANES]),
                simd.u64_load(&hi[..S::U64_LANES]),
            )
        }

        #[inline(always)]
        fn x86_v4c(self, simd: S) -> (S::U64, S::U64)
        where
            S: X86V4C,
        {
            (
                simd.u64_madd52lo(self.0, self.1, self.2),
                simd.u64_madd52hi(self.0, self.1, self.2),
            )
        }
    }

    Step(acc, a, b)
}

impl<S: Simd> Operation<S> for Madd52Slices<'_> {
    type Output = (Vec<u64>, Vec<u64>);

    #[inline(always)]
    fn portable(self, simd: S) -> (Vec<u64>, Vec<u64>) {
        let len = self.acc.len();
        let mut lo_out = alloc::vec![0u64; len];
        let mut hi_out = alloc::vec![0u64; len];
        let full = len / S::U64_LANES * S::U64_LANES;
        for i in (0..full).step_by(S::U64_LANES) {
            let (lo, hi) = simd.execute(madd52_step::<S>(
                simd.u64_load(&self.acc[i..]),
                simd.u64_load(&self.a[i..]),
                simd.u64_load(&self.b[i..]),
            ));
            simd.u64_store(lo, &mut lo_out[i..]);
            simd.u64_store(hi, &mut hi_out[i..]);
        }
        for i in full..len {
            lo_out[i] = crate::emulated::shared::madd52lo(self.acc[i], self.a[i], self.b[i]);
            hi_out[i] = crate::emulated::shared::madd52hi(self.acc[i], self.a[i], self.b[i]);
        }
        (lo_out, hi_out)
    }
}

/// Three-way XOR + BCAX operation specializing for both `X86V4C` (`VPTERNLOGQ`)
/// and `ArmV9` (`EOR3` + `BCAX`).
#[derive(Clone, Copy)]
struct KeccakChiMix<'a> {
    a: &'a [u64],
    b: &'a [u64],
    c: &'a [u64],
}

#[inline(always)]
fn keccak_leaf<S: Simd>(a: S::U64, b: S::U64, c: S::U64) -> impl Operation<S, Output = S::U64> {
    struct Leaf<S: Simd>(S::U64, S::U64, S::U64);

    impl<S: Simd> Operation<S> for Leaf<S> {
        type Output = S::U64;

        #[inline(always)]
        fn portable(self, simd: S) -> S::U64 {
            let eor3 = simd.u64_xor(simd.u64_xor(self.0, self.1), self.2);
            simd.u64_xor(eor3, simd.u64_andnot(self.2, self.1))
        }

        #[inline(always)]
        fn x86_v4c(self, simd: S) -> S::U64
        where
            S: X86V4C,
        {
            // `a ^ b ^ c` is truth table 0x96; `x ^ (b & !c)` is truth table 0xB4.
            let eor3 = simd.u64_ternary::<0x96>(self.0, self.1, self.2);
            simd.u64_ternary::<0xB4>(eor3, self.1, self.2)
        }

        #[inline(always)]
        fn arm_v9(self, simd: S) -> S::U64
        where
            S: ArmV9,
        {
            let eor3 = simd.u64_eor3(self.0, self.1, self.2);
            simd.u64_bcax(eor3, self.1, self.2)
        }
    }

    Leaf(a, b, c)
}

impl<S: Simd> Operation<S> for KeccakChiMix<'_> {
    type Output = Vec<u64>;

    #[inline(always)]
    fn portable(self, simd: S) -> Vec<u64> {
        let len = self.a.len();
        let mut out = alloc::vec![0u64; len];
        let full = len / S::U64_LANES * S::U64_LANES;
        for i in (0..full).step_by(S::U64_LANES) {
            let v = simd.execute(keccak_leaf::<S>(
                simd.u64_load(&self.a[i..]),
                simd.u64_load(&self.b[i..]),
                simd.u64_load(&self.c[i..]),
            ));
            simd.u64_store(v, &mut out[i..]);
        }
        for (i, slot) in out.iter_mut().enumerate().skip(full) {
            let eor3 = self.a[i] ^ self.b[i] ^ self.c[i];
            *slot = eor3 ^ (self.b[i] & !self.c[i]);
        }
        out
    }
}

#[derive(Clone, Copy)]
struct TransposeOp([[u32; 4]; 4]);

impl<S: Simd> Operation<S> for TransposeOp {
    type Output = [[u32; 4]; 4];

    #[inline(always)]
    fn portable(self, simd: S) -> [[u32; 4]; 4] {
        let r0 = simd.u32x4_load(&self.0[0]);
        let r1 = simd.u32x4_load(&self.0[1]);
        let r2 = simd.u32x4_load(&self.0[2]);
        let r3 = simd.u32x4_load(&self.0[3]);
        let (c0, c1, c2, c3) = transpose_4x4_u32(simd, r0, r1, r2, r3);
        let mut out = [[0u32; 4]; 4];
        simd.u32x4_store(c0, &mut out[0]);
        simd.u32x4_store(c1, &mut out[1]);
        simd.u32x4_store(c2, &mut out[2]);
        simd.u32x4_store(c3, &mut out[3]);
        out
    }
}

/// Scalar reference multiplication in `GF(2^128) = GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`.
fn ref_gf2_128_mul(mut a: u128, mut b: u128) -> u128 {
    let mut acc = 0u128;
    for _ in 0..128 {
        if b & 1 != 0 {
            acc ^= a;
        }
        let carry = a >> 127;
        a <<= 1;
        if carry != 0 {
            a ^= 0x87;
        }
        b >>= 1;
    }
    acc
}

/// Vectorized shifted-scalar R/F multiplication + deinterleaved bind_pairs +
/// horizontal XOR fold over `GF(2^128)`, exercising every `U128` primitive.
#[derive(Clone, Copy)]
struct Gf128BindAndDot<'a> {
    pairs: &'a [u128],
    weights: &'a [u128],
    scalar: u128,
}

impl<S: Simd> Operation<S> for Gf128BindAndDot<'_> {
    type Output = (Vec<u128>, u128);

    #[inline(always)]
    fn portable(self, simd: S) -> (Vec<u128>, u128) {
        let half = self.pairs.len() / 2;
        let poly = simd.u128_splat(0x87);
        let b = simd.u128_splat(self.scalar);
        // Tarsha Kurdi & Möller shifted-scalar R/F precomputation:
        // c = X^64 * b mod (X^128 + 0x87) = (b0 * X^64) ^ (b1 * 0x87)
        let t = simd.u128_clmul_hi_lo(b, poly);
        let c = simd.u128_xor(simd.u128_shl64(b), t);
        let bc0 = simd.u128_unpack_lo64(b, c);
        let bc1 = simd.u128_unpack_hi64(b, c);

        let mut bound = alloc::vec![0u128; half];
        let step = S::U128_LANES;
        let full = half / step * step;
        let mut i = 0;
        while i < full {
            let p0 = simd.u128_load(&self.pairs[2 * i..]);
            let p1 = simd.u128_load(&self.pairs[2 * i + step..]);
            let lo = simd.u128_unzip_even(p0, p1);
            let hi = simd.u128_unzip_odd(p0, p1);
            let diff = simd.u128_xor(lo, hi);
            let l = simd.u128_xor(
                simd.u128_clmul_lo_lo(diff, bc0),
                simd.u128_clmul_hi_hi(diff, bc0),
            );
            let h = simd.u128_xor(
                simd.u128_clmul_lo_lo(diff, bc1),
                simd.u128_clmul_hi_hi(diff, bc1),
            );
            let red = simd.u128_clmul_hi_lo(h, poly);
            let prod = simd.u128_eor3(l, red, simd.u128_shl64(h));
            simd.u128_store(simd.u128_xor(lo, prod), &mut bound[i..]);
            i += step;
        }
        while i < half {
            let lo = self.pairs[2 * i];
            let hi = self.pairs[2 * i + 1];
            bound[i] = lo ^ ref_gf2_128_mul(lo ^ hi, self.scalar);
            i += 1;
        }

        // Dot product of `bound` with `weights[..half]` using schoolbook
        // deferred reduction and `u128_xor_fold`.
        let mut acc_lo = simd.u128_zero();
        let mut acc_cross = simd.u128_zero();
        let mut acc_hi = simd.u128_zero();
        let mut j = 0;
        while j < full {
            let va = simd.u128_load(&bound[j..]);
            let vb = simd.u128_load(&self.weights[j..]);
            acc_lo = simd.u128_xor(acc_lo, simd.u128_clmul_lo_lo(va, vb));
            acc_hi = simd.u128_xor(acc_hi, simd.u128_clmul_hi_hi(va, vb));
            acc_cross = simd.u128_eor3(
                acc_cross,
                simd.u128_clmul_lo_hi(va, vb),
                simd.u128_clmul_hi_lo(va, vb),
            );
            j += step;
        }
        // Reduce the folded schoolbook accumulator once via 2-CLMUL reduction.
        let upper = simd.u128_clmul_hi_lo(acc_hi, poly);
        let mid = simd.u128_xor(acc_cross, upper);
        let spill = simd.u128_xor(acc_hi, simd.u128_shr64(mid));
        let lower = simd.u128_clmul_lo_lo(spill, poly);
        let reduced = simd.u128_eor3(acc_lo, lower, simd.u128_shl64(mid));
        let mut dot = simd.u128_xor_fold(reduced);
        while j < half {
            dot ^= ref_gf2_128_mul(bound[j], self.weights[j]);
            j += 1;
        }

        (bound, dot)
    }
}

/// Builds the 64-bit GFNI affine matrix representing byte-wise `GF(2^8)`
/// multiplication by `factor` modulo `0x11B`.
fn gf2p8_mul_affine_matrix(factor: u8) -> u64 {
    let mut rows = [0u8; 8];
    for input_bit in 0..8usize {
        let col = crate::emulated::shared::gf2p8_mul(1u8 << input_bit, factor);
        for output_bit in 0..8usize {
            if (col >> output_bit) & 1 != 0 {
                rows[7 - output_bit] |= 1u8 << input_bit;
            }
        }
    }
    u64::from_le_bytes(rows)
}

/// Byte-wise GF(2) affine transform (`VGF2P8AFFINEQB` on `X86V3C`/`X86V4C`
/// vs portable pure-Rust fallback).
#[derive(Clone, Copy)]
struct GfAffineSlice<'a, const IMM: i32> {
    input: &'a [u8],
    matrix: u64,
}

impl<S: Simd, const IMM: i32> Operation<S> for GfAffineSlice<'_, IMM> {
    type Output = Vec<u8>;

    #[inline(always)]
    fn portable(self, _simd: S) -> Vec<u8> {
        let mq = self.matrix.to_le_bytes();
        self.input
            .iter()
            .map(|&b| crate::emulated::shared::gf2p8_affine_byte(mq, b, IMM))
            .collect()
    }

    #[inline(always)]
    fn x86_v3c(self, simd: S) -> Vec<u8>
    where
        S: X86V3C,
    {
        let mut out = self.input.to_vec();
        let mat_vec = simd.u64_to_u8(simd.u64_splat(self.matrix));
        let full = out.len() / S::U8_LANES * S::U8_LANES;
        for chunk in out[..full].chunks_exact_mut(S::U8_LANES) {
            let v = simd.u8_load(chunk);
            simd.u8_store(simd.u8_gf_affine::<IMM>(v, mat_vec), chunk);
        }
        let mq = self.matrix.to_le_bytes();
        for b in &mut out[full..] {
            *b = crate::emulated::shared::gf2p8_affine_byte(mq, *b, IMM);
        }
        out
    }
}

/// Applies a 16x16 byte transpose inside every 128-bit lane across 16 rows
/// (64 elements total = four 16x16 blocks, exercising 2x16x16 on `X86V3C`
/// and 4x16x16 on `X86V4C`).
#[derive(Clone, Copy)]
struct Transpose16x16BlocksOp<'a>(&'a [[u8; 64]; 16]);

impl<S: Simd> Operation<S> for Transpose16x16BlocksOp<'_> {
    type Output = [[u8; 64]; 16];

    #[inline(always)]
    fn portable(self, _simd: S) -> [[u8; 64]; 16] {
        let mut out = [[0u8; 64]; 16];
        for lane in 0..4 {
            let base = lane * 16;
            for r in 0..16 {
                for (c, out_row) in out.iter_mut().enumerate() {
                    out_row[base + r] = self.0[r][base + c];
                }
            }
        }
        out
    }

    #[inline(always)]
    fn x86_v3c(self, simd: S) -> [[u8; 64]; 16]
    where
        S: X86V3C,
    {
        let mut out = [[0u8; 64]; 16];
        let stride = S::U8_LANES;
        let mut offset = 0;
        while offset < 64 {
            let rows: [S::U8; 16] = core::array::from_fn(|r| simd.u8_load(&self.0[r][offset..]));
            let cols = transpose_16x16_u8_in_lanes(simd, rows);
            for c in 0..16 {
                simd.u8_store(cols[c], &mut out[c][offset..]);
            }
            offset += stride;
        }
        out
    }
}

proptest! {
    #[test]
    fn mix_words_consistent_and_matches_reference(
        input in prop::collection::vec(any::<u32>(), 0..96),
        key in any::<u32>(),
    ) {
        let got = check_dispatch(MixWords { input: &input, key });
        let expected: Vec<u32> = input
            .iter()
            .map(|&w| (w ^ key).rotate_right(7).wrapping_add(0x9E37_79B9))
            .collect();
        prop_assert_eq!(got, expected);
    }

    #[test]
    fn gf_mul_consistent_and_matches_reference(
        input in prop::collection::vec(any::<u8>(), 0..160),
        factor in any::<u8>(),
    ) {
        let got = check_dispatch(GfMulByConst { input: &input, factor });
        let expected: Vec<u8> = input
            .iter()
            .map(|&b| crate::emulated::shared::gf2p8_mul(b, factor))
            .collect();
        prop_assert_eq!(got, expected);
    }

    #[test]
    fn madd52_consistent_across_all_backends(
        len in 0usize..32,
        acc in prop::collection::vec(any::<u64>(), 32),
        a in prop::collection::vec(any::<u64>(), 32),
        b in prop::collection::vec(any::<u64>(), 32),
    ) {
        let op = Madd52Slices {
            acc: &acc[..len],
            a: &a[..len],
            b: &b[..len],
        };
        let (lo, hi) = check_dispatch(op);
        for i in 0..len {
            prop_assert_eq!(lo[i], crate::emulated::shared::madd52lo(acc[i], a[i], b[i]));
            prop_assert_eq!(hi[i], crate::emulated::shared::madd52hi(acc[i], a[i], b[i]));
        }
    }

    #[test]
    fn keccak_chi_mix_consistent_across_all_backends(
        len in 0usize..32,
        a in prop::collection::vec(any::<u64>(), 32),
        b in prop::collection::vec(any::<u64>(), 32),
        c in prop::collection::vec(any::<u64>(), 32),
    ) {
        let op = KeccakChiMix {
            a: &a[..len],
            b: &b[..len],
            c: &c[..len],
        };
        let got = check_dispatch(op);
        for i in 0..len {
            prop_assert_eq!(got[i], (a[i] ^ b[i] ^ c[i]) ^ (b[i] & !c[i]));
        }
    }

    #[test]
    fn transpose_4x4_matches_reference(matrix in any::<[[u32; 4]; 4]>()) {
        let got = check_dispatch(TransposeOp(matrix));
        for r in 0..4 {
            for c in 0..4 {
                prop_assert_eq!(got[c][r], matrix[r][c]);
            }
        }
    }

    #[test]
    fn gf128_bind_and_dot_consistent_and_matches_reference(
        half in 0usize..24,
        pairs in prop::collection::vec(any::<u128>(), 48),
        weights in prop::collection::vec(any::<u128>(), 24),
        scalar in any::<u128>(),
    ) {
        let op = Gf128BindAndDot {
            pairs: &pairs[..half * 2],
            weights: &weights[..half],
            scalar,
        };
        let (bound, dot) = check_dispatch(op);
        let expected_bound: Vec<u128> = (0..half)
            .map(|i| {
                let lo = pairs[2 * i];
                let hi = pairs[2 * i + 1];
                lo ^ ref_gf2_128_mul(lo ^ hi, scalar)
            })
            .collect();
        let expected_dot = expected_bound
            .iter()
            .zip(&weights[..half])
            .fold(0u128, |acc, (&a, &w)| acc ^ ref_gf2_128_mul(a, w));
        prop_assert_eq!(bound, expected_bound);
        prop_assert_eq!(dot, expected_dot);
    }

    #[test]
    fn gf_affine_consistent_and_matches_gf_mul(
        input in prop::collection::vec(any::<u8>(), 0..140),
        factor in any::<u8>(),
        matrix in any::<u64>(),
    ) {
        let mul_mat = gf2p8_mul_affine_matrix(factor);
        let got_mul = check_dispatch(GfAffineSlice::<0> {
            input: &input,
            matrix: mul_mat,
        });
        let expected_mul: Vec<u8> = input
            .iter()
            .map(|&b| crate::emulated::shared::gf2p8_mul(b, factor))
            .collect();
        prop_assert_eq!(got_mul, expected_mul);

        let got_aff = check_dispatch(GfAffineSlice::<0x63> {
            input: &input,
            matrix,
        });
        let mq = matrix.to_le_bytes();
        let expected_aff: Vec<u8> = input
            .iter()
            .map(|&b| crate::emulated::shared::gf2p8_affine_byte(mq, b, 0x63))
            .collect();
        prop_assert_eq!(got_aff, expected_aff);
    }

    #[test]
    fn transpose_16x16_in_lanes_consistent_and_matches_reference(
        rows in prop::collection::vec(prop::collection::vec(any::<u8>(), 64), 16),
    ) {
        let matrix: [[u8; 64]; 16] = core::array::from_fn(|r| {
            let mut row = [0u8; 64];
            row.copy_from_slice(&rows[r]);
            row
        });
        let got = check_dispatch(Transpose16x16BlocksOp(&matrix));
        for lane in 0..4 {
            let base = lane * 16;
            for r in 0..16 {
                for c in 0..16 {
                    prop_assert_eq!(got[c][base + r], matrix[r][base + c]);
                }
            }
        }
    }
}

#[test]
fn gf_affine_known_matrices() {
    let all_bytes: Vec<u8> = (0u8..=255).collect();

    // Identity matrix: 0x0102_0408_1020_4080 with IMM = 0 -> x, with IMM = 0x5A -> x ^ 0x5A.
    const IDENTITY: u64 = 0x0102_0408_1020_4080;
    let id_out = check_dispatch(GfAffineSlice::<0> {
        input: &all_bytes,
        matrix: IDENTITY,
    });
    assert_eq!(id_out, all_bytes);

    let xor_out = check_dispatch(GfAffineSlice::<0x5A> {
        input: &all_bytes,
        matrix: IDENTITY,
    });
    let expected_xor: Vec<u8> = all_bytes.iter().map(|&b| b ^ 0x5A).collect();
    assert_eq!(xor_out, expected_xor);

    // Bit-reversal matrix: 0x8040_2010_0804_0201 with IMM = 0 -> b.reverse_bits().
    const BIT_REVERSE: u64 = 0x8040_2010_0804_0201;
    let rev_out = check_dispatch(GfAffineSlice::<0> {
        input: &all_bytes,
        matrix: BIT_REVERSE,
    });
    let expected_rev: Vec<u8> = all_bytes.iter().map(|&b| b.reverse_bits()).collect();
    assert_eq!(rev_out, expected_rev);

    // FIPS-197 AES affine step: matrix 0xF1E3_C78F_1F3E_7CF8 with IMM = 0x63.
    const AES_AFFINE: u64 = 0xF1E3_C78F_1F3E_7CF8;
    let aes_out = check_dispatch(GfAffineSlice::<0x63> {
        input: &all_bytes,
        matrix: AES_AFFINE,
    });
    let expected_aes: Vec<u8> = all_bytes
        .iter()
        .map(|&x| {
            x ^ x.rotate_left(1) ^ x.rotate_left(2) ^ x.rotate_left(3) ^ x.rotate_left(4) ^ 0x63
        })
        .collect();
    assert_eq!(aes_out, expected_aes);

    // Per-quadword distinct matrices on both EmulatedX86V3C (4 qwords) and EmulatedX86V4C (8 qwords).
    let mats_4 = [
        IDENTITY,
        BIT_REVERSE,
        AES_AFFINE,
        gf2p8_mul_affine_matrix(0x03),
    ];
    let mut x32 = [0u8; 32];
    for (i, b) in x32.iter_mut().enumerate() {
        *b = (i as u8).wrapping_mul(37).wrapping_add(11);
    }
    let m32 = EmulatedX86V3C.u64_to_u8(EmulatedX86V3C.u64_load(&mats_4));
    let out32 = EmulatedX86V3C.u8_gf_affine::<0x00>(x32, m32);
    for q in 0..4 {
        let mq = mats_4[q].to_le_bytes();
        for k in 0..8 {
            assert_eq!(
                out32[q * 8 + k],
                crate::emulated::shared::gf2p8_affine_byte(mq, x32[q * 8 + k], 0)
            );
        }
    }

    let mats_8 = [
        IDENTITY,
        BIT_REVERSE,
        AES_AFFINE,
        gf2p8_mul_affine_matrix(0x03),
        gf2p8_mul_affine_matrix(0x57),
        gf2p8_mul_affine_matrix(0x83),
        0x0000_0000_0000_0000,
        0xFFFF_FFFF_FFFF_FFFF,
    ];
    let mut x64 = [0u8; 64];
    for (i, b) in x64.iter_mut().enumerate() {
        *b = (i as u8).wrapping_mul(29).wrapping_add(5);
    }
    let m64 = EmulatedX86V4C.u64_to_u8(EmulatedX86V4C.u64_load(&mats_8));
    let out64 = EmulatedX86V4C.u8_gf_affine::<0xA5>(x64, m64);
    for q in 0..8 {
        let mq = mats_8[q].to_le_bytes();
        for k in 0..8 {
            assert_eq!(
                out64[q * 8 + k],
                crate::emulated::shared::gf2p8_affine_byte(mq, x64[q * 8 + k], 0xA5)
            );
        }
    }
}

#[test]
fn closure_operation_executes_via_token() {
    let sum = EmulatedScalar.execute(|s: EmulatedScalar| {
        let v = s.u32_add(s.u32_splat(10), s.u32_splat(32));
        let mut out = [0u32; 2];
        s.u32_store(v, &mut out);
        out[0]
    });
    assert_eq!(sum, 42);
}

#[test]
fn lane_width_invariants_hold_on_all_emulated_backends() {
    fn assert_invariants<S: Simd>(expected_u128_lanes: usize) {
        assert_eq!(S::U8_LANES, S::U16_LANES * 2);
        assert_eq!(S::U8_LANES, S::U32_LANES * 4);
        assert_eq!(S::U8_LANES, S::U64_LANES * 8);
        assert_eq!(S::U128_LANES, expected_u128_lanes);
    }

    assert_invariants::<EmulatedScalar>(1);
    assert_invariants::<EmulatedX86V3>(2);
    assert_invariants::<EmulatedX86V3C>(2);
    assert_invariants::<EmulatedX86V4C>(4);
    assert_invariants::<EmulatedNeon>(1);
    assert_invariants::<EmulatedArmV9>(1);
}

// -----------------------------------------------------------------------------
// 2. Native-vs-Emulated differential fuzzing for every Simd & profile primitive
// -----------------------------------------------------------------------------

struct DiffInputs<'a> {
    bytes_a: &'a [u8],
    bytes_b: &'a [u8],
    bytes_c: &'a [u8],
    table: &'a [u8; 16],
    partial_len: usize,
    scalar_u64_a: u64,
    scalar_u64_b: u64,
    crc_init: u32,
}

/// Exercises every portable `Simd` operation on a backend of lane width `N8`
/// and compares it bit-for-bit against an emulated backend of the same width.
fn assert_simd_backends_agree<A, B>(native: A, emulated: B, inputs: &DiffInputs<'_>)
where
    A: Simd,
    B: Simd,
{
    let DiffInputs {
        bytes_a,
        bytes_b,
        bytes_c,
        table,
        partial_len,
        scalar_u64_a,
        scalar_u64_b,
        crc_init,
    } = *inputs;
    assert_eq!(A::U8_LANES, B::U8_LANES);
    assert_eq!(A::U128_LANES, B::U128_LANES);
    let n8 = A::U8_LANES;
    let n16 = A::U16_LANES;
    let n32 = A::U32_LANES;
    let n64 = A::U64_LANES;
    let n128 = A::U128_LANES;

    // Scalar clmul & CRC32C
    assert_eq!(
        native.clmul_u64(scalar_u64_a, scalar_u64_b),
        emulated.clmul_u64(scalar_u64_a, scalar_u64_b),
        "clmul_u64"
    );
    assert_eq!(
        native.clmul_u32(scalar_u64_a as u32, scalar_u64_b as u32),
        emulated.clmul_u32(scalar_u64_a as u32, scalar_u64_b as u32),
        "clmul_u32"
    );
    assert_eq!(
        native.crc32c_u8(crc_init, bytes_a[0]),
        emulated.crc32c_u8(crc_init, bytes_a[0]),
        "crc32c_u8"
    );
    let w16 = u16::from_le_bytes([bytes_a[0], bytes_a[1]]);
    let w32 = u32::from_le_bytes([bytes_a[0], bytes_a[1], bytes_a[2], bytes_a[3]]);
    assert_eq!(
        native.crc32c_u16(crc_init, w16),
        emulated.crc32c_u16(crc_init, w16),
        "crc32c_u16"
    );
    assert_eq!(
        native.crc32c_u32(crc_init, w32),
        emulated.crc32c_u32(crc_init, w32),
        "crc32c_u32"
    );
    assert_eq!(
        native.crc32c_u64(crc_init, scalar_u64_a),
        emulated.crc32c_u64(crc_init, scalar_u64_a),
        "crc32c_u64"
    );

    // U32x4 ops
    macro_rules! check_u32x4 {
        ($name:expr, |$s:ident, $va:ident, $vb:ident| $body:expr) => {{
            let mut oa = [0u32; 4];
            let mut ob = [0u32; 4];
            let res_a = native.execute(|$s: A| {
                let $va = $s.u32x4_load_le(bytes_a);
                let $vb = $s.u32x4_load_le(bytes_b);
                $body
            });
            let res_b = emulated.execute(|$s: B| {
                let $va = $s.u32x4_load_le(bytes_a);
                let $vb = $s.u32x4_load_le(bytes_b);
                $body
            });
            native.u32x4_store(res_a, &mut oa);
            emulated.u32x4_store(res_b, &mut ob);
            assert_eq!(oa, ob, "u32x4 {}", $name);
        }};
    }
    check_u32x4!("add", |s, a, b| s.u32x4_add(a, b));
    check_u32x4!("sub", |s, a, b| s.u32x4_sub(a, b));
    check_u32x4!("xor", |s, a, b| s.u32x4_xor(a, b));
    check_u32x4!("and", |s, a, b| s.u32x4_and(a, b));
    check_u32x4!("or", |s, a, b| s.u32x4_or(a, b));
    check_u32x4!("ror0", |s, a, _b| s.u32x4_rotate_right::<0>(a));
    check_u32x4!("ror7", |s, a, _b| s.u32x4_rotate_right::<7>(a));
    check_u32x4!("ror16", |s, a, _b| s.u32x4_rotate_right::<16>(a));
    check_u32x4!("shuffle_ee", |s, a, _b| s.u32x4_shuffle::<0xEE>(a));
    check_u32x4!("shuffle_1b", |s, a, _b| s.u32x4_shuffle::<0x1B>(a));
    check_u32x4!("align_0", |s, a, b| s.u32x4_align::<0>(a, b));
    check_u32x4!("align_1", |s, a, b| s.u32x4_align::<1>(a, b));
    check_u32x4!("align_2", |s, a, b| s.u32x4_align::<2>(a, b));
    check_u32x4!("align_3", |s, a, b| s.u32x4_align::<3>(a, b));
    check_u32x4!("blend_0xa", |s, a, b| s.u32x4_blend::<0b1010>(a, b));
    check_u32x4!("zip_lo", |s, a, b| s.u32x4_zip_lo(a, b));
    check_u32x4!("zip_hi", |s, a, b| s.u32x4_zip_hi(a, b));
    check_u32x4!("zip64_lo", |s, a, b| s.u32x4_zip64_lo(a, b));
    check_u32x4!("zip64_hi", |s, a, b| s.u32x4_zip64_hi(a, b));
    check_u32x4!("unzip_lo", |s, a, b| s.u32x4_unzip_lo(a, b));
    check_u32x4!("unzip_hi", |s, a, b| s.u32x4_unzip_hi(a, b));

    // Big-endian u32x4 load/store round-trip
    {
        let mut out_a = [0u8; 16];
        let mut out_b = [0u8; 16];
        native.u32x4_store_be(native.u32x4_load_be(bytes_a), &mut out_a);
        emulated.u32x4_store_be(emulated.u32x4_load_be(bytes_a), &mut out_b);
        assert_eq!(out_a, out_b, "u32x4_load_be/store_be");
        assert_eq!(&out_a[..], &bytes_a[..16]);
    }

    // U8 ops
    macro_rules! check_u8 {
        ($name:expr, |$s:ident, $va:ident, $vb:ident| $body:expr) => {{
            let mut oa = alloc::vec![0u8; n8];
            let mut ob = alloc::vec![0u8; n8];
            let ra = native.execute(|$s: A| {
                let $va = $s.u8_load(bytes_a);
                let $vb = $s.u8_load(bytes_b);
                $body
            });
            let rb = emulated.execute(|$s: B| {
                let $va = $s.u8_load(bytes_a);
                let $vb = $s.u8_load(bytes_b);
                $body
            });
            native.u8_store(ra, &mut oa);
            emulated.u8_store(rb, &mut ob);
            assert_eq!(oa, ob, "u8 {}", $name);
        }};
    }
    check_u8!("add", |s, a, b| s.u8_add(a, b));
    check_u8!("sub", |s, a, b| s.u8_sub(a, b));
    check_u8!("add_sat", |s, a, b| s.u8_add_saturating(a, b));
    check_u8!("sub_sat", |s, a, b| s.u8_sub_saturating(a, b));
    check_u8!("and", |s, a, b| s.u8_and(a, b));
    check_u8!("or", |s, a, b| s.u8_or(a, b));
    check_u8!("xor", |s, a, b| s.u8_xor(a, b));
    check_u8!("andnot", |s, a, b| s.u8_andnot(a, b));
    check_u8!("min", |s, a, b| s.u8_min(a, b));
    check_u8!("max", |s, a, b| s.u8_max(a, b));
    check_u8!("eq", |s, a, b| s.u8_eq(a, b));
    check_u8!("gt", |s, a, b| s.u8_gt(a, b));
    check_u8!("shl0", |s, a, _b| s.u8_shl::<0>(a));
    check_u8!("shl3", |s, a, _b| s.u8_shl::<3>(a));
    check_u8!("shl8", |s, a, _b| s.u8_shl::<8>(a));
    check_u8!("shr0", |s, a, _b| s.u8_shr::<0>(a));
    check_u8!("shr5", |s, a, _b| s.u8_shr::<5>(a));
    check_u8!("shr9", |s, a, _b| s.u8_shr::<9>(a));
    check_u8!("table_lookup", |s, a, _b| {
        let t = s.u8_table_load(table);
        s.u8_table_lookup(t, a)
    });
    check_u8!("zip_lo", |s, a, b| s.u8_zip_lo(a, b));
    check_u8!("zip_hi", |s, a, b| s.u8_zip_hi(a, b));
    check_u8!("unzip_even", |s, a, b| s.u8_unzip_even(a, b));
    check_u8!("unzip_odd", |s, a, b| s.u8_unzip_odd(a, b));

    // Partial load/store, movemask, any, all, xor_fold
    {
        let plen = partial_len % (n8 + 1);
        let mut oa = alloc::vec![0xAAu8; plen];
        let mut ob = alloc::vec![0xAAu8; plen];
        let va = native.u8_load_partial(&bytes_a[..plen]);
        let vb = emulated.u8_load_partial(&bytes_a[..plen]);
        native.u8_store_partial(va, &mut oa);
        emulated.u8_store_partial(vb, &mut ob);
        assert_eq!(oa, ob, "u8 partial load/store");
        assert_eq!(
            native.u8_movemask(native.u8_load(bytes_a)),
            emulated.u8_movemask(emulated.u8_load(bytes_a)),
            "u8_movemask"
        );
        assert_eq!(native.u8_any(va), emulated.u8_any(vb), "u8_any");
        assert_eq!(native.u8_all(va), emulated.u8_all(vb), "u8_all");
        assert_eq!(
            native.u8_xor_fold(native.u8_load(bytes_a)),
            emulated.u8_xor_fold(emulated.u8_load(bytes_a)),
            "u8_xor_fold"
        );
    }

    // U16 ops
    macro_rules! check_u16 {
        ($name:expr, |$s:ident, $va:ident, $vb:ident| $body:expr) => {{
            let mut oa = alloc::vec![0u16; n16];
            let mut ob = alloc::vec![0u16; n16];
            let ra = native.execute(|$s: A| {
                let $va = $s.u8_to_u16($s.u8_load(bytes_a));
                let $vb = $s.u8_to_u16($s.u8_load(bytes_b));
                $body
            });
            let rb = emulated.execute(|$s: B| {
                let $va = $s.u8_to_u16($s.u8_load(bytes_a));
                let $vb = $s.u8_to_u16($s.u8_load(bytes_b));
                $body
            });
            native.u16_store(ra, &mut oa);
            emulated.u16_store(rb, &mut ob);
            assert_eq!(oa, ob, "u16 {}", $name);
        }};
    }
    check_u16!("add", |s, a, b| s.u16_add(a, b));
    check_u16!("sub", |s, a, b| s.u16_sub(a, b));
    check_u16!("mul", |s, a, b| s.u16_mul(a, b));
    check_u16!("mul_high", |s, a, b| s.u16_mul_high(a, b));
    check_u16!("min", |s, a, b| s.u16_min(a, b));
    check_u16!("max", |s, a, b| s.u16_max(a, b));
    check_u16!("shl5", |s, a, _b| s.u16_shl::<5>(a));
    check_u16!("shr9", |s, a, _b| s.u16_shr::<9>(a));
    check_u16!("shl16", |s, a, _b| s.u16_shl::<16>(a));

    // U32 ops
    macro_rules! check_u32 {
        ($name:expr, |$s:ident, $va:ident, $vb:ident, $vc:ident| $body:expr) => {{
            let mut oa = alloc::vec![0u32; n32];
            let mut ob = alloc::vec![0u32; n32];
            let ra = native.execute(|$s: A| {
                let $va = $s.u32_load_le(bytes_a);
                let $vb = $s.u32_load_le(bytes_b);
                let $vc = $s.u32_load_le(bytes_c);
                $body
            });
            let rb = emulated.execute(|$s: B| {
                let $va = $s.u32_load_le(bytes_a);
                let $vb = $s.u32_load_le(bytes_b);
                let $vc = $s.u32_load_le(bytes_c);
                $body
            });
            native.u32_store(ra, &mut oa);
            emulated.u32_store(rb, &mut ob);
            assert_eq!(oa, ob, "u32 {}", $name);
        }};
    }
    check_u32!("add", |s, a, b, _c| s.u32_add(a, b));
    check_u32!("sub", |s, a, b, _c| s.u32_sub(a, b));
    check_u32!("mul", |s, a, b, _c| s.u32_mul(a, b));
    check_u32!("mul_high", |s, a, b, _c| s.u32_mul_high(a, b));
    check_u32!("andnot", |s, a, b, _c| s.u32_andnot(a, b));
    check_u32!("shl11", |s, a, _b, _c| s.u32_shl::<11>(a));
    check_u32!("shr19", |s, a, _b, _c| s.u32_shr::<19>(a));
    check_u32!("ror13", |s, a, _b, _c| s.u32_rotate_right::<13>(a));
    check_u32!("rol7", |s, a, _b, _c| s.u32_rotate_left::<7>(a));
    check_u32!("min", |s, a, b, _c| s.u32_min(a, b));
    check_u32!("max", |s, a, b, _c| s.u32_max(a, b));
    check_u32!("eq", |s, a, b, _c| s.u32_eq(a, b));
    check_u32!("select", |s, a, b, c| s.u32_select(a, b, c));

    // U64 ops
    macro_rules! check_u64 {
        ($name:expr, |$s:ident, $va:ident, $vb:ident, $vc:ident| $body:expr) => {{
            let mut oa = alloc::vec![0u64; n64];
            let mut ob = alloc::vec![0u64; n64];
            let ra = native.execute(|$s: A| {
                let $va = $s.u64_load_le(bytes_a);
                let $vb = $s.u64_load_le(bytes_b);
                let $vc = $s.u64_load_le(bytes_c);
                $body
            });
            let rb = emulated.execute(|$s: B| {
                let $va = $s.u64_load_le(bytes_a);
                let $vb = $s.u64_load_le(bytes_b);
                let $vc = $s.u64_load_le(bytes_c);
                $body
            });
            native.u64_store(ra, &mut oa);
            emulated.u64_store(rb, &mut ob);
            assert_eq!(oa, ob, "u64 {}", $name);
        }};
    }
    check_u64!("add", |s, a, b, _c| s.u64_add(a, b));
    check_u64!("sub", |s, a, b, _c| s.u64_sub(a, b));
    check_u64!("mul_lo32", |s, a, b, _c| s.u64_mul_lo32(a, b));
    check_u64!("andnot", |s, a, b, _c| s.u64_andnot(a, b));
    check_u64!("shl17", |s, a, _b, _c| s.u64_shl::<17>(a));
    check_u64!("shr29", |s, a, _b, _c| s.u64_shr::<29>(a));
    check_u64!("ror23", |s, a, _b, _c| s.u64_rotate_right::<23>(a));
    check_u64!("rol11", |s, a, _b, _c| s.u64_rotate_left::<11>(a));
    check_u64!("xor_ror32", |s, a, b, _c| s
        .u64_xor_rotate_right::<32>(a, b));
    check_u64!("xor_ror24", |s, a, b, _c| s
        .u64_xor_rotate_right::<24>(a, b));
    check_u64!("xor_ror16", |s, a, b, _c| s
        .u64_xor_rotate_right::<16>(a, b));
    check_u64!("xor_ror63", |s, a, b, _c| s
        .u64_xor_rotate_right::<63>(a, b));
    check_u64!("eor3", |s, a, b, c| s.u64_eor3(a, b, c));
    check_u64!("eq", |s, a, b, _c| s.u64_eq(a, b));
    check_u64!("gt_signed", |s, a, b, _c| s.u64_gt_signed(a, b));
    check_u64!("lt", |s, a, b, _c| s.u64_lt(a, b));
    check_u64!("select", |s, a, b, c| s.u64_select(a, b, c));
    check_u64!("be_roundtrip", |s, _a, _b, _c| s.u64_load_be(bytes_a));
    check_u64!("bitcast_u32", |s, a, _b, _c| s.u32_to_u64(s.u64_to_u32(a)));
    assert_eq!(
        native.u64_sum(native.u64_load_le(bytes_a)),
        emulated.u64_sum(emulated.u64_load_le(bytes_a)),
        "u64_sum"
    );

    // U128 ops
    if bytes_a.len() >= n128 * 16 {
        let u128_a: Vec<u128> = (0..n128)
            .map(|i| {
                let mut b = [0u8; 16];
                b.copy_from_slice(&bytes_a[i * 16..i * 16 + 16]);
                u128::from_le_bytes(b)
            })
            .collect();
        let u128_b: Vec<u128> = (0..n128)
            .map(|i| {
                let mut b = [0u8; 16];
                b.copy_from_slice(&bytes_b[i * 16..i * 16 + 16]);
                u128::from_le_bytes(b)
            })
            .collect();
        let u128_c: Vec<u128> = (0..n128)
            .map(|i| {
                let mut b = [0u8; 16];
                b.copy_from_slice(&bytes_c[i * 16..i * 16 + 16]);
                u128::from_le_bytes(b)
            })
            .collect();

        macro_rules! check_u128 {
            ($name:expr, |$s:ident, $va:ident, $vb:ident, $vc:ident| $body:expr) => {{
                let mut oa = alloc::vec![0u128; n128];
                let mut ob = alloc::vec![0u128; n128];
                let ra = native.execute(|$s: A| {
                    let $va = $s.u128_load(&u128_a);
                    let $vb = $s.u128_load(&u128_b);
                    let $vc = $s.u128_load(&u128_c);
                    $body
                });
                let rb = emulated.execute(|$s: B| {
                    let $va = $s.u128_load(&u128_a);
                    let $vb = $s.u128_load(&u128_b);
                    let $vc = $s.u128_load(&u128_c);
                    $body
                });
                native.u128_store(ra, &mut oa);
                emulated.u128_store(rb, &mut ob);
                assert_eq!(oa, ob, "u128 {}", $name);
            }};
        }
        check_u128!("splat", |s, _a, _b, _c| s.u128_splat(u128_a[0]));
        check_u128!("zero", |s, _a, _b, _c| s.u128_zero());
        check_u128!("xor", |s, a, b, _c| s.u128_xor(a, b));
        check_u128!("eor3", |s, a, b, c| s.u128_eor3(a, b, c));
        check_u128!("clmul_lo_lo", |s, a, b, _c| s.u128_clmul_lo_lo(a, b));
        check_u128!("clmul_hi_hi", |s, a, b, _c| s.u128_clmul_hi_hi(a, b));
        check_u128!("clmul_lo_hi", |s, a, b, _c| s.u128_clmul_lo_hi(a, b));
        check_u128!("clmul_hi_lo", |s, a, b, _c| s.u128_clmul_hi_lo(a, b));
        check_u128!("swap64", |s, a, _b, _c| s.u128_swap64(a));
        check_u128!("shl64", |s, a, _b, _c| s.u128_shl64(a));
        check_u128!("shr64", |s, a, _b, _c| s.u128_shr64(a));
        check_u128!("unpack_lo64", |s, a, b, _c| s.u128_unpack_lo64(a, b));
        check_u128!("unpack_hi64", |s, a, b, _c| s.u128_unpack_hi64(a, b));
        check_u128!("unzip_even", |s, a, b, _c| s.u128_unzip_even(a, b));
        check_u128!("unzip_odd", |s, a, b, _c| s.u128_unzip_odd(a, b));

        let mut le_a = alloc::vec![0u8; n128 * 16];
        let mut le_b = alloc::vec![0u8; n128 * 16];
        native.u128_store_le(native.u128_load_le(bytes_a), &mut le_a);
        emulated.u128_store_le(emulated.u128_load_le(bytes_a), &mut le_b);
        assert_eq!(le_a, le_b, "u128_load_le/store_le");
        assert_eq!(
            native.u128_xor_fold(native.u128_load(&u128_a)),
            emulated.u128_xor_fold(emulated.u128_load(&u128_a)),
            "u128_xor_fold"
        );
    }
}

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
proptest! {
    #[test]
    fn native_neon_matches_emulated_neon(
        a in any::<[u8; 16]>(),
        b in any::<[u8; 16]>(),
        c in any::<[u8; 16]>(),
        table in any::<[u8; 16]>(),
        partial_len in 0usize..32,
        sa in any::<u64>(),
        sb in any::<u64>(),
        crc in any::<u32>(),
    ) {
        if let Some(native) = crate::native::NativeNeon::new() {
            let emu = EmulatedNeon;
            assert_simd_backends_agree(
                native,
                emu,
                &DiffInputs {
                    bytes_a: &a,
                    bytes_b: &b,
                    bytes_c: &c,
                    table: &table,
                    partial_len,
                    scalar_u64_a: sa,
                    scalar_u64_b: sb,
                    crc_init: crc,
                },
            );

            // Differential fuzzing of every `Neon` profile instruction.
            let mut n32 = [0u32; 4];
            let mut e32 = [0u32; 4];

            let na = native.u32x4_load_le(&a);
            let nb = native.u32x4_load_le(&b);
            let nc = native.u32x4_load_le(&c);
            let ea = emu.u32x4_load_le(&a);
            let eb = emu.u32x4_load_le(&b);
            let ec = emu.u32x4_load_le(&c);

            native.u32x4_store(native.sha256_h(na, nb, nc), &mut n32);
            emu.u32x4_store(emu.sha256_h(ea, eb, ec), &mut e32);
            prop_assert_eq!(n32, e32, "sha256_h");

            native.u32x4_store(native.sha256_h2(na, nb, nc), &mut n32);
            emu.u32x4_store(emu.sha256_h2(ea, eb, ec), &mut e32);
            prop_assert_eq!(n32, e32, "sha256_h2");

            native.u32x4_store(native.sha256_su0(na, nb), &mut n32);
            emu.u32x4_store(emu.sha256_su0(ea, eb), &mut e32);
            prop_assert_eq!(n32, e32, "sha256_su0");

            native.u32x4_store(native.sha256_su1(na, nb, nc), &mut n32);
            emu.u32x4_store(emu.sha256_su1(ea, eb, ec), &mut e32);
            prop_assert_eq!(n32, e32, "sha256_su1");

            // CLMUL bytes
            let mut n16 = [0u16; 8];
            let mut e16 = [0u16; 8];
            native.u16_store(native.u8_clmul_lo(native.u8_load(&a), native.u8_load(&b)), &mut n16);
            emu.u16_store(emu.u8_clmul_lo(emu.u8_load(&a), emu.u8_load(&b)), &mut e16);
            prop_assert_eq!(n16, e16, "u8_clmul_lo");

            native.u16_store(native.u8_clmul_hi(native.u8_load(&a), native.u8_load(&b)), &mut n16);
            emu.u16_store(emu.u8_clmul_hi(emu.u8_load(&a), emu.u8_load(&b)), &mut e16);
            prop_assert_eq!(n16, e16, "u8_clmul_hi");

            // Widening multiply-adds
            native.u32_store(
                native.u16_widen_madd_lo(
                    na,
                    native.u8_to_u16(native.u8_load(&b)),
                    native.u8_to_u16(native.u8_load(&c)),
                ),
                &mut n32,
            );
            emu.u32_store(
                emu.u16_widen_madd_lo(
                    ea,
                    emu.u8_to_u16(emu.u8_load(&b)),
                    emu.u8_to_u16(emu.u8_load(&c)),
                ),
                &mut e32,
            );
            prop_assert_eq!(n32, e32, "u16_widen_madd_lo");

            native.u32_store(
                native.u16_widen_madd_hi(
                    na,
                    native.u8_to_u16(native.u8_load(&b)),
                    native.u8_to_u16(native.u8_load(&c)),
                ),
                &mut n32,
            );
            emu.u32_store(
                emu.u16_widen_madd_hi(
                    ea,
                    emu.u8_to_u16(emu.u8_load(&b)),
                    emu.u8_to_u16(emu.u8_load(&c)),
                ),
                &mut e32,
            );
            prop_assert_eq!(n32, e32, "u16_widen_madd_hi");

            let mut n64 = [0u64; 2];
            let mut e64 = [0u64; 2];
            native.u64_store(native.u32_widen_madd_lo(native.u64_load_le(&a), nb, nc), &mut n64);
            emu.u64_store(emu.u32_widen_madd_lo(emu.u64_load_le(&a), eb, ec), &mut e64);
            prop_assert_eq!(n64, e64, "u32_widen_madd_lo");

            native.u64_store(native.u32_widen_madd_hi(native.u64_load_le(&a), nb, nc), &mut n64);
            emu.u64_store(emu.u32_widen_madd_hi(emu.u64_load_le(&a), eb, ec), &mut e64);
            prop_assert_eq!(n64, e64, "u32_widen_madd_hi");

            native.u64_store(native.u64_ext(native.u64_load_le(&a), native.u64_load_le(&b)), &mut n64);
            emu.u64_store(emu.u64_ext(emu.u64_load_le(&a), emu.u64_load_le(&b)), &mut e64);
            prop_assert_eq!(n64, e64, "u64_ext");

            // AES instructions
            let mut n8 = [0u8; 16];
            let mut e8 = [0u8; 16];
            native.u8_store(native.aes_enc(native.u8_load(&a), native.u8_load(&b)), &mut n8);
            emu.u8_store(emu.aes_enc(emu.u8_load(&a), emu.u8_load(&b)), &mut e8);
            prop_assert_eq!(n8, e8, "aes_enc");

            native.u8_store(native.aes_mix_columns(native.u8_load(&a)), &mut n8);
            emu.u8_store(emu.aes_mix_columns(emu.u8_load(&a)), &mut e8);
            prop_assert_eq!(n8, e8, "aes_mix_columns");
        }
    }

    #[cfg(feature = "std")]
    #[test]
    fn native_aarch64_sha3_sha512_matches_emulated_armv9(
        a in any::<[u64; 2]>(),
        b in any::<[u64; 2]>(),
        c in any::<[u64; 2]>(),
    ) {
        if let Some((h, h2, su0, su1, xar17, bcax, eor3)) =
            crate::native::test_hw_sha3_sha512_ops(a, b, c)
        {
            let emu = EmulatedArmV9;
            prop_assert_eq!(h, emu.sha512_h(a, b, c), "sha512_h");
            prop_assert_eq!(h2, emu.sha512_h2(a, b, c), "sha512_h2");
            prop_assert_eq!(su0, emu.sha512_su0(a, b), "sha512_su0");
            prop_assert_eq!(su1, emu.sha512_su1(a, b, c), "sha512_su1");
            prop_assert_eq!(xar17, emu.u64_xor_rotate_right::<17>(a, b), "u64_xor_rotate_right");
            prop_assert_eq!(bcax, emu.u64_bcax(a, b, c), "u64_bcax");
            prop_assert_eq!(eor3, emu.u64_eor3(a, b, c), "u64_eor3");
        }
    }

    #[test]
    fn native_neon_sha3_and_armv9_match_emulated(
        a in any::<[u8; 16]>(),
        b in any::<[u8; 16]>(),
        c in any::<[u8; 16]>(),
        table in any::<[u8; 16]>(),
        partial_len in 0usize..32,
        sa in any::<u64>(),
        sb in any::<u64>(),
        crc in any::<u32>(),
    ) {
        let inputs = DiffInputs {
            bytes_a: &a,
            bytes_b: &b,
            bytes_c: &c,
            table: &table,
            partial_len,
            scalar_u64_a: sa,
            scalar_u64_b: sb,
            crc_init: crc,
        };
        if let Some(native) = crate::native::NativeNeonSha3::new() {
            assert_simd_backends_agree(native, EmulatedNeon, &inputs);
        }
        if let Some(native) = crate::native::NativeArmV9::new() {
            let emu = EmulatedArmV9;
            assert_simd_backends_agree(native, emu, &inputs);

            let mut n64 = [0u64; 2];
            let mut e64 = [0u64; 2];
            let na64 = native.u64_load_le(&a);
            let nb64 = native.u64_load_le(&b);
            let nc64 = native.u64_load_le(&c);
            let ea64 = emu.u64_load_le(&a);
            let eb64 = emu.u64_load_le(&b);
            let ec64 = emu.u64_load_le(&c);

            native.u64_store(native.sha512_h(na64, nb64, nc64), &mut n64);
            emu.u64_store(emu.sha512_h(ea64, eb64, ec64), &mut e64);
            prop_assert_eq!(n64, e64, "armv9 sha512_h");

            native.u64_store(native.sha512_h2(na64, nb64, nc64), &mut n64);
            emu.u64_store(emu.sha512_h2(ea64, eb64, ec64), &mut e64);
            prop_assert_eq!(n64, e64, "armv9 sha512_h2");

            native.u64_store(native.sha512_su0(na64, nb64), &mut n64);
            emu.u64_store(emu.sha512_su0(ea64, eb64), &mut e64);
            prop_assert_eq!(n64, e64, "armv9 sha512_su0");

            native.u64_store(native.sha512_su1(na64, nb64, nc64), &mut n64);
            emu.u64_store(emu.sha512_su1(ea64, eb64, ec64), &mut e64);
            prop_assert_eq!(n64, e64, "armv9 sha512_su1");

            native.u64_store(native.u64_bcax(na64, nb64, nc64), &mut n64);
            emu.u64_store(emu.u64_bcax(ea64, eb64, ec64), &mut e64);
            prop_assert_eq!(n64, e64, "armv9 u64_bcax");

            native.u64_store(native.u64_leading_zeros(na64), &mut n64);
            emu.u64_store(emu.u64_leading_zeros(ea64), &mut e64);
            prop_assert_eq!(n64, e64, "armv9 u64_leading_zeros");

            let mut n32 = [0u32; 4];
            let mut e32 = [0u32; 4];
            native.u32_store(
                native.u32_xor_rotate_right::<13>(native.u32_load_le(&a), native.u32_load_le(&b)),
                &mut n32,
            );
            emu.u32_store(
                emu.u32_xor_rotate_right::<13>(emu.u32_load_le(&a), emu.u32_load_le(&b)),
                &mut e32,
            );
            prop_assert_eq!(n32, e32, "armv9 u32_xor_rotate_right");

            native.u32x4_store(
                native.u32x4_xor_rotate_right::<7>(
                    native.u32x4_load_le(&a),
                    native.u32x4_load_le(&b),
                ),
                &mut n32,
            );
            emu.u32x4_store(
                emu.u32x4_xor_rotate_right::<7>(emu.u32x4_load_le(&a), emu.u32x4_load_le(&b)),
                &mut e32,
            );
            prop_assert_eq!(n32, e32, "armv9 u32x4_xor_rotate_right");
        }
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
proptest! {
    #[test]
    fn native_x86_matches_emulated(
        a in any::<[u8; 64]>(),
        b in any::<[u8; 64]>(),
        c in any::<[u8; 64]>(),
        table in any::<[u8; 16]>(),
        partial_len in 0usize..80,
        sa in any::<u64>(),
        sb in any::<u64>(),
        crc in any::<u32>(),
    ) {
        if let Some(native) = crate::native::NativeX86V3::new() {
            assert_simd_backends_agree(
                native,
                EmulatedX86V3,
                &DiffInputs {
                    bytes_a: &a[..32],
                    bytes_b: &b[..32],
                    bytes_c: &c[..32],
                    table: &table,
                    partial_len,
                    scalar_u64_a: sa,
                    scalar_u64_b: sb,
                    crc_init: crc,
                },
            );
        }
        if let Some(native) = crate::native::NativeX86V3C::new() {
            let emu = EmulatedX86V3C;
            assert_simd_backends_agree(
                native,
                emu,
                &DiffInputs {
                    bytes_a: &a[..32],
                    bytes_b: &b[..32],
                    bytes_c: &c[..32],
                    table: &table,
                    partial_len,
                    scalar_u64_a: sa,
                    scalar_u64_b: sb,
                    crc_init: crc,
                },
            );

            let mut n8 = [0u8; 32];
            let mut e8 = [0u8; 32];
            native.u8_store(
                native.u8_gf_mul(native.u8_load(&a[..32]), native.u8_load(&b[..32])),
                &mut n8,
            );
            emu.u8_store(
                emu.u8_gf_mul(emu.u8_load(&a[..32]), emu.u8_load(&b[..32])),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "x86_v3c u8_gf_mul");

            native.u8_store(
                native.u8_gf_affine::<0x63>(native.u8_load(&a[..32]), native.u8_load(&b[..32])),
                &mut n8,
            );
            emu.u8_store(
                emu.u8_gf_affine::<0x63>(emu.u8_load(&a[..32]), emu.u8_load(&b[..32])),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "x86_v3c u8_gf_affine");

            native.u8_store(
                native.u8_shuffle128(native.u8_load(&a[..32]), native.u8_load(&b[..32])),
                &mut n8,
            );
            emu.u8_store(
                emu.u8_shuffle128(emu.u8_load(&a[..32]), emu.u8_load(&b[..32])),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "x86_v3c u8_shuffle128");

            native.u8_store(
                native.u128_to_u8(native.u8_to_u128(native.u8_load(&a[..32]))),
                &mut n8,
            );
            emu.u8_store(
                emu.u128_to_u8(emu.u8_to_u128(emu.u8_load(&a[..32]))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "x86_v3c u8/u128 bitcast");

            let na8 = native.u8_load(&a[..32]);
            let nb8 = native.u8_load(&b[..32]);
            let ea8 = emu.u8_load(&a[..32]);
            let eb8 = emu.u8_load(&b[..32]);
            native.u8_store(native.u8_unpack_lo128(na8, nb8), &mut n8);
            emu.u8_store(emu.u8_unpack_lo128(ea8, eb8), &mut e8);
            prop_assert_eq!(n8, e8, "x86_v3c u8_unpack_lo128");
            native.u8_store(native.u8_unpack_hi128(na8, nb8), &mut n8);
            emu.u8_store(emu.u8_unpack_hi128(ea8, eb8), &mut e8);
            prop_assert_eq!(n8, e8, "x86_v3c u8_unpack_hi128");
            native.u8_store(
                native.u16_to_u8(native.u16_unpack_lo128(native.u8_to_u16(na8), native.u8_to_u16(nb8))),
                &mut n8,
            );
            emu.u8_store(
                emu.u16_to_u8(emu.u16_unpack_lo128(emu.u8_to_u16(ea8), emu.u8_to_u16(eb8))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "x86_v3c u16_unpack_lo128");
            native.u8_store(
                native.u16_to_u8(native.u16_unpack_hi128(native.u8_to_u16(na8), native.u8_to_u16(nb8))),
                &mut n8,
            );
            emu.u8_store(
                emu.u16_to_u8(emu.u16_unpack_hi128(emu.u8_to_u16(ea8), emu.u8_to_u16(eb8))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "x86_v3c u16_unpack_hi128");
            native.u8_store(
                native.u32_to_u8(native.u32_unpack_lo128(native.u8_to_u32(na8), native.u8_to_u32(nb8))),
                &mut n8,
            );
            emu.u8_store(
                emu.u32_to_u8(emu.u32_unpack_lo128(emu.u8_to_u32(ea8), emu.u8_to_u32(eb8))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "x86_v3c u32_unpack_lo128");
            native.u8_store(
                native.u32_to_u8(native.u32_unpack_hi128(native.u8_to_u32(na8), native.u8_to_u32(nb8))),
                &mut n8,
            );
            emu.u8_store(
                emu.u32_to_u8(emu.u32_unpack_hi128(emu.u8_to_u32(ea8), emu.u8_to_u32(eb8))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "x86_v3c u32_unpack_hi128");
            native.u8_store(
                native.u64_to_u8(native.u64_unpack_lo128(native.u8_to_u64(na8), native.u8_to_u64(nb8))),
                &mut n8,
            );
            emu.u8_store(
                emu.u64_to_u8(emu.u64_unpack_lo128(emu.u8_to_u64(ea8), emu.u8_to_u64(eb8))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "x86_v3c u64_unpack_lo128");
            native.u8_store(
                native.u64_to_u8(native.u64_unpack_hi128(native.u8_to_u64(na8), native.u8_to_u64(nb8))),
                &mut n8,
            );
            emu.u8_store(
                emu.u64_to_u8(emu.u64_unpack_hi128(emu.u8_to_u64(ea8), emu.u8_to_u64(eb8))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "x86_v3c u64_unpack_hi128");
        }
        if let Some(native) = crate::native::NativeX86V4C::new() {
            let emu = EmulatedX86V4C;
            assert_simd_backends_agree(
                native,
                emu,
                &DiffInputs {
                    bytes_a: &a,
                    bytes_b: &b,
                    bytes_c: &c,
                    table: &table,
                    partial_len,
                    scalar_u64_a: sa,
                    scalar_u64_b: sb,
                    crc_init: crc,
                },
            );

            let mut n8 = [0u8; 64];
            let mut e8 = [0u8; 64];
            native.u8_store(native.u8_gf_mul(native.u8_load(&a), native.u8_load(&b)), &mut n8);
            emu.u8_store(emu.u8_gf_mul(emu.u8_load(&a), emu.u8_load(&b)), &mut e8);
            prop_assert_eq!(n8, e8, "u8_gf_mul");

            native.u8_store(
                native.u8_gf_affine::<0x63>(native.u8_load(&a), native.u8_load(&b)),
                &mut n8,
            );
            emu.u8_store(
                emu.u8_gf_affine::<0x63>(emu.u8_load(&a), emu.u8_load(&b)),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "u8_gf_affine");

            native.u8_store(
                native.u128_to_u8(native.u8_to_u128(native.u8_load(&a))),
                &mut n8,
            );
            emu.u8_store(emu.u128_to_u8(emu.u8_to_u128(emu.u8_load(&a))), &mut e8);
            prop_assert_eq!(n8, e8, "u8/u128 bitcast");

            let na8 = native.u8_load(&a);
            let nb8 = native.u8_load(&b);
            let ea8 = emu.u8_load(&a);
            let eb8 = emu.u8_load(&b);
            native.u8_store(native.u8_unpack_lo128(na8, nb8), &mut n8);
            emu.u8_store(emu.u8_unpack_lo128(ea8, eb8), &mut e8);
            prop_assert_eq!(n8, e8, "u8_unpack_lo128");
            native.u8_store(native.u8_unpack_hi128(na8, nb8), &mut n8);
            emu.u8_store(emu.u8_unpack_hi128(ea8, eb8), &mut e8);
            prop_assert_eq!(n8, e8, "u8_unpack_hi128");
            native.u8_store(
                native.u16_to_u8(native.u16_unpack_lo128(native.u8_to_u16(na8), native.u8_to_u16(nb8))),
                &mut n8,
            );
            emu.u8_store(
                emu.u16_to_u8(emu.u16_unpack_lo128(emu.u8_to_u16(ea8), emu.u8_to_u16(eb8))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "u16_unpack_lo128");
            native.u8_store(
                native.u16_to_u8(native.u16_unpack_hi128(native.u8_to_u16(na8), native.u8_to_u16(nb8))),
                &mut n8,
            );
            emu.u8_store(
                emu.u16_to_u8(emu.u16_unpack_hi128(emu.u8_to_u16(ea8), emu.u8_to_u16(eb8))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "u16_unpack_hi128");
            native.u8_store(
                native.u32_to_u8(native.u32_unpack_lo128(native.u8_to_u32(na8), native.u8_to_u32(nb8))),
                &mut n8,
            );
            emu.u8_store(
                emu.u32_to_u8(emu.u32_unpack_lo128(emu.u8_to_u32(ea8), emu.u8_to_u32(eb8))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "u32_unpack_lo128");
            native.u8_store(
                native.u32_to_u8(native.u32_unpack_hi128(native.u8_to_u32(na8), native.u8_to_u32(nb8))),
                &mut n8,
            );
            emu.u8_store(
                emu.u32_to_u8(emu.u32_unpack_hi128(emu.u8_to_u32(ea8), emu.u8_to_u32(eb8))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "u32_unpack_hi128");
            native.u8_store(
                native.u64_to_u8(native.u64_unpack_lo128(native.u8_to_u64(na8), native.u8_to_u64(nb8))),
                &mut n8,
            );
            emu.u8_store(
                emu.u64_to_u8(emu.u64_unpack_lo128(emu.u8_to_u64(ea8), emu.u8_to_u64(eb8))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "u64_unpack_lo128");
            native.u8_store(
                native.u64_to_u8(native.u64_unpack_hi128(native.u8_to_u64(na8), native.u8_to_u64(nb8))),
                &mut n8,
            );
            emu.u8_store(
                emu.u64_to_u8(emu.u64_unpack_hi128(emu.u8_to_u64(ea8), emu.u8_to_u64(eb8))),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "u64_unpack_hi128");

            native.u8_store(native.aes_enc_round(native.u8_load(&a), native.u8_load(&b)), &mut n8);
            emu.u8_store(emu.aes_enc_round(emu.u8_load(&a), emu.u8_load(&b)), &mut e8);
            prop_assert_eq!(n8, e8, "aes_enc_round");

            native.u8_store(native.aes_enc_last(native.u8_load(&a), native.u8_load(&b)), &mut n8);
            emu.u8_store(emu.aes_enc_last(emu.u8_load(&a), emu.u8_load(&b)), &mut e8);
            prop_assert_eq!(n8, e8, "aes_enc_last");

            let mut n64 = [0u64; 8];
            let mut e64 = [0u64; 8];
            native.u64_store(
                native.u64_madd52lo(native.u64_load_le(&a), native.u64_load_le(&b), native.u64_load_le(&c)),
                &mut n64,
            );
            emu.u64_store(
                emu.u64_madd52lo(emu.u64_load_le(&a), emu.u64_load_le(&b), emu.u64_load_le(&c)),
                &mut e64,
            );
            prop_assert_eq!(n64, e64, "u64_madd52lo");

            native.u64_store(
                native.u64_madd52hi(native.u64_load_le(&a), native.u64_load_le(&b), native.u64_load_le(&c)),
                &mut n64,
            );
            emu.u64_store(
                emu.u64_madd52hi(emu.u64_load_le(&a), emu.u64_load_le(&b), emu.u64_load_le(&c)),
                &mut e64,
            );
            prop_assert_eq!(n64, e64, "u64_madd52hi");

            native.u64_store(native.u64_leading_zeros(native.u64_load_le(&a)), &mut n64);
            emu.u64_store(emu.u64_leading_zeros(emu.u64_load_le(&a)), &mut e64);
            prop_assert_eq!(n64, e64, "u64_leading_zeros");

            // Complete X86V4C profile coverage (SHA-256, VPTERNLOG, masks, VPSHUFB)
            let mut n32x4 = [0u32; 4];
            let mut e32x4 = [0u32; 4];
            let na4 = native.u32x4_load_le(&a[..16]);
            let nb4 = native.u32x4_load_le(&b[..16]);
            let nc4 = native.u32x4_load_le(&c[..16]);
            let ea4 = emu.u32x4_load_le(&a[..16]);
            let eb4 = emu.u32x4_load_le(&b[..16]);
            let ec4 = emu.u32x4_load_le(&c[..16]);
            native.u32x4_store(native.sha256_rounds2(na4, nb4, nc4), &mut n32x4);
            emu.u32x4_store(emu.sha256_rounds2(ea4, eb4, ec4), &mut e32x4);
            prop_assert_eq!(n32x4, e32x4, "sha256_rounds2");

            native.u32x4_store(native.sha256_msg1(na4, nb4), &mut n32x4);
            emu.u32x4_store(emu.sha256_msg1(ea4, eb4), &mut e32x4);
            prop_assert_eq!(n32x4, e32x4, "sha256_msg1");

            native.u32x4_store(native.sha256_msg2(na4, nb4), &mut n32x4);
            emu.u32x4_store(emu.sha256_msg2(ea4, eb4), &mut e32x4);
            prop_assert_eq!(n32x4, e32x4, "sha256_msg2");

            let mut n32 = [0u32; 16];
            let mut e32 = [0u32; 16];
            native.u32_store(
                native.u32_ternary::<0x96>(
                    native.u32_load_le(&a),
                    native.u32_load_le(&b),
                    native.u32_load_le(&c),
                ),
                &mut n32,
            );
            emu.u32_store(
                emu.u32_ternary::<0x96>(
                    emu.u32_load_le(&a),
                    emu.u32_load_le(&b),
                    emu.u32_load_le(&c),
                ),
                &mut e32,
            );
            prop_assert_eq!(n32, e32, "u32_ternary");

            native.u64_store(
                native.u64_ternary::<0xB4>(
                    native.u64_load_le(&a),
                    native.u64_load_le(&b),
                    native.u64_load_le(&c),
                ),
                &mut n64,
            );
            emu.u64_store(
                emu.u64_ternary::<0xB4>(
                    emu.u64_load_le(&a),
                    emu.u64_load_le(&b),
                    emu.u64_load_le(&c),
                ),
                &mut e64,
            );
            prop_assert_eq!(n64, e64, "u64_ternary");

            prop_assert_eq!(
                native.u32_eq_mask(native.u32_load_le(&a), native.u32_load_le(&b)),
                emu.u32_eq_mask(emu.u32_load_le(&a), emu.u32_load_le(&b)),
                "u32_eq_mask"
            );
            prop_assert_eq!(
                native.u64_eq_mask(native.u64_load_le(&a), native.u64_load_le(&b)),
                emu.u64_eq_mask(emu.u64_load_le(&a), emu.u64_load_le(&b)),
                "u64_eq_mask"
            );

            native.u8_store(
                native.u8_shuffle128(native.u8_load(&a), native.u8_load(&b)),
                &mut n8,
            );
            emu.u8_store(
                emu.u8_shuffle128(emu.u8_load(&a), emu.u8_load(&b)),
                &mut e8,
            );
            prop_assert_eq!(n8, e8, "u8_shuffle128");
        }
    }
}

#[cfg(feature = "std")]
#[test]
fn required_hardware_token_is_available() {
    let Ok(required) = std::env::var("ZAKURA_SIMD_REQUIRE_TOKEN") else {
        return;
    };
    match required.as_str() {
        "x86_v3" => {
            #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
            assert!(
                crate::native::NativeX86V3::new().is_some(),
                "ZAKURA_SIMD_REQUIRE_TOKEN=x86_v3 but NativeX86V3::new() returned None"
            );
            #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
            panic!("ZAKURA_SIMD_REQUIRE_TOKEN=x86_v3 on non-x86_64 target");
        }
        "x86_v3c" => {
            #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
            assert!(
                crate::native::NativeX86V3C::new().is_some(),
                "ZAKURA_SIMD_REQUIRE_TOKEN=x86_v3c but NativeX86V3C::new() returned None"
            );
            #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
            panic!("ZAKURA_SIMD_REQUIRE_TOKEN=x86_v3c on non-x86_64 target");
        }
        "x86_v4c" => {
            #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
            assert!(
                crate::native::NativeX86V4C::new().is_some(),
                "ZAKURA_SIMD_REQUIRE_TOKEN=x86_v4c but NativeX86V4C::new() returned None"
            );
            #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
            panic!("ZAKURA_SIMD_REQUIRE_TOKEN=x86_v4c on non-x86_64 target");
        }
        "neon" => {
            #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
            assert!(
                crate::native::NativeNeon::new().is_some(),
                "ZAKURA_SIMD_REQUIRE_TOKEN=neon but NativeNeon::new() returned None"
            );
            #[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
            panic!("ZAKURA_SIMD_REQUIRE_TOKEN=neon on non-aarch64 target");
        }
        "neon_sha3" => {
            #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
            assert!(
                crate::native::NativeNeonSha3::new().is_some(),
                "ZAKURA_SIMD_REQUIRE_TOKEN=neon_sha3 but NativeNeonSha3::new() returned None"
            );
            #[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
            panic!("ZAKURA_SIMD_REQUIRE_TOKEN=neon_sha3 on non-aarch64 target");
        }
        "arm_v9" => {
            #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
            assert!(
                crate::native::NativeArmV9::new().is_some(),
                "ZAKURA_SIMD_REQUIRE_TOKEN=arm_v9 but NativeArmV9::new() returned None"
            );
            #[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
            panic!("ZAKURA_SIMD_REQUIRE_TOKEN=arm_v9 on non-aarch64 target");
        }
        other => panic!("unknown ZAKURA_SIMD_REQUIRE_TOKEN={other:?}"),
    }
}

#[test]
fn check_consistent_and_dispatch_smoke() {
    #[derive(Clone, Copy)]
    struct Smoke;
    impl<S: Simd> Operation<S> for Smoke {
        type Output = u32;
        fn portable(self, simd: S) -> u32 {
            simd.crc32c_u64(0x1234_5678, 0xDEAD_BEEF_CAFE_BABE)
        }
    }
    check_consistent(|| Smoke);
    assert_eq!(dispatch(Smoke), test_dispatch(Smoke));
}
