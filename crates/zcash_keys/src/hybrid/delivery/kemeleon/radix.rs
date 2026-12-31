// Experimental fixed-point radix conversion. All limbs are little-endian.
use super::{
    BLOCK_LEN, COMPACT_LEN, COMPACT_VECTOR_LEN, DU, ENCODED_LEN, N, Q, RAW_LEN, RAW_VECTOR_LEN,
    bits, compress,
};

struct Split {
    power: &'static [u64],
    quarter: &'static [u64],
}

mod tables;
use tables::{RECIP256, RECIP1024, SPLITS};

// Only compute the requested limb window with two extra low limbs.
// Omitted low products have total weight < 188^2 / 2^64 ulps.
// One extra unit on upward rounding covers their contribution.
fn product(a: &[u64], b: &[u64], out: &mut [u64], start: usize) {
    for (i, &x) in a.iter().enumerate() {
        let lo = start.saturating_sub(i + 2);
        let end = b.len().min(out.len() - i);
        if lo >= end {
            continue;
        }
        let mut c = 0u64;
        for (dst, &y) in out[i + lo..i + end].iter_mut().zip(&b[lo..end]) {
            // Compute the product and destination sum independently of the incoming carry.
            // Even with both addends at u64::MAX, the full sum fits in u128.
            let t = u128::from(x) * u128::from(y) + u128::from(*dst);
            let (word, overflow) = (t as u64).overflowing_add(c);
            *dst = word;
            c = (t >> 64) as u64 + u64::from(overflow);
        }
        if i + end < out.len() {
            out[i + end] = c;
        }
    }
}

// Keep the most significant limbs of a fraction and round upward.
// Wrap modulo 1, retaining the low radix digits.
fn upper<const N: usize>(a: &[u64]) -> [u64; N] {
    let mut v: [u64; N] = a[a.len() - N..].try_into().unwrap();
    let mut carry = 2;
    for x in &mut v {
        let (sum, overflow) = x.overflowing_add(carry);
        *x = sum;
        carry = 1;
        if !overflow {
            break;
        }
    }
    v
}

// The low child keeps the fractional part of f * Q^(n/2).
// The high child drops the lower digits. Shift its fractional tail
// by +/- 1/4 according to the low child's leading bit BEFORE rounding
// can change a carry. Its new tail is between 1/4 and 3/4 up to four
// units of rounding, each below 2^-12 in digit units. Low descents
// accumulate at most two such units per level. Initial scaling from
// above and at most eight descents keep every tail in [0,1).
fn center(v: &mut [u64], shift: &[u64], subtract: bool) {
    let mask = 0u64.wrapping_sub(subtract as u64);
    let mut carry = subtract as u128;
    for (i, w) in v.iter_mut().enumerate() {
        let s = shift.get(i).copied().unwrap_or(0);
        carry += (*w as u128) + ((s ^ mask) as u128);
        *w = carry as u64;
        carry >>= 64;
    }
}

fn tree(f: &[u64], out: &mut [u8]) {
    if f.len() == 1 {
        const Q4: u64 = (Q as u64).pow(4);
        let mut x = ((u128::from(f[0]) * u128::from(Q4)) >> 64) as u64;
        for a in out.as_chunks_mut::<2>().0 {
            let d = x % Q as u64;
            *a = (d as u16).to_le_bytes();
            x /= Q as u64;
        }
        return;
    }
    macro_rules! split {
        ($index:literal,$n:literal,$w:literal) => {{
            let mut p = [0u64; $w];
            let split = &SPLITS[$index];
            product(f, split.power, &mut p, $w - $n);
            let (lo, hi) = out.split_at_mut(out.len() / 2);
            tree(&upper::<$n>(&p[..$w]), lo);
            let mut h = upper::<$n>(f);
            center(&mut h, split.quarter, p[$w - 1] >> 63 != 0);
            tree(&h, hi);
        }};
    }
    match f.len() {
        2 => split!(0, 1, 2),
        4 => split!(1, 2, 4),
        7 => split!(2, 4, 7),
        12 => split!(3, 7, 12),
        24 => split!(4, 12, 24),
        47 => split!(5, 24, 47),
        94 => split!(6, 47, 94),
        188 => split!(7, 94, 188),
        _ => unreachable!(),
    }
}

// W is the input length in 64-bit words. P includes at least 12
// extra fractional bits beyond the size of Q^n for rounding.
fn convert<const W: usize, const P: usize>(input: &[u8], recip: &[u64], out: &mut [u8], d: u32) {
    let mut a = [0u64; W];
    for (dst, b) in a.iter_mut().zip(input.rchunks(8)) {
        *dst = b.iter().fold(0u64, |x, &y| (x << 8) | y as u64);
    }
    if W == 188 {
        a[W - 1] &= 0x1fff;
    }
    let mut p = [0u64; 378];
    product(&a, recip, &mut p[..W + P], W);
    let f = upper::<P>(&p[..W + P]);
    let mut buf = [0u8; 2048];
    let n = if W == 188 { 1024 } else { 256 };
    tree(&f, &mut buf[..2 * n]);
    for (v, b) in buf[..2 * n]
        .as_chunks::<16>()
        .0
        .iter()
        .zip(out.chunks_exact_mut(d as usize))
    {
        let mut x = 0u128;
        for (i, pair) in v.as_chunks::<2>().0.iter().enumerate() {
            let raw = u16::from_le_bytes(*pair);
            x |= (compress(d, raw as u32) as u128) << (i * d as usize);
        }
        b.copy_from_slice(&x.to_le_bytes()[..d as usize]);
    }
}

/// Decode an unpadded compact encoding. The three high filler bits are ignored.
pub fn decode_compact(b: &[u8; COMPACT_LEN]) -> [u8; RAW_LEN] {
    let mut out = [0u8; RAW_LEN];

    convert::<188, 188>(
        &b[..COMPACT_VECTOR_LEN],
        RECIP1024,
        &mut out[..RAW_VECTOR_LEN],
        DU,
    );
    out[RAW_VECTOR_LEN..].copy_from_slice(&b[COMPACT_VECTOR_LEN..COMPACT_LEN]);
    out
}

/// Decode any standard encoding, including random filler, to an ML-KEM-1024 ciphertext.
pub fn decode_standard(b: &[u8; ENCODED_LEN]) -> [u8; RAW_LEN] {
    let mut out = [0u8; RAW_LEN];
    let mut dst = out.as_mut_slice();
    for (i, block) in b.as_chunks::<BLOCK_LEN>().0.iter().enumerate() {
        let d = bits(i);
        let (poly, rest) = dst.split_at_mut(N * d as usize / 8);
        convert::<48, 47>(block, RECIP256, poly, d);
        dst = rest;
    }
    out
}

// Recombine integer halves exactly, using the same precomputed powers.
fn join(d: &[u32], out: &mut [u64]) {
    // Eight base-Q digits fit in 96 bits, so the smallest split needs no scratch space.
    if d.len() == 8 {
        let value = d
            .iter()
            .rev()
            .fold(0u128, |a, &x| a * u128::from(Q) + u128::from(x));
        out[0] = value as u64;
        out[1] = (value >> 64) as u64;
        return;
    }
    let half = d.len() / 2;
    let pow = SPLITS[half.ilog2() as usize - 2].power;
    let mut hi = [0; 94];
    let hi = &mut hi[..pow.len()];
    join(&d[half..], hi);
    join(&d[..half], &mut out[..pow.len()]);
    product(hi, pow, out, 0);
}

pub(super) fn encode(digits: &[u32], b: &mut [u8], m: u128) -> Option<()> {
    let mut v = [0u64; 188];
    if b.len() == BLOCK_LEN {
        join(digits, &mut v[..47]);
        product(
            &[m as u64, (m >> 64) as u64],
            SPLITS[6].power,
            &mut v[..49],
            0,
        );
        if v[48] != 0 {
            return None;
        }
    } else {
        join(digits, &mut v);
    }
    for (w, dst) in v.iter().zip(b.rchunks_mut(8)) {
        let x = w.to_be_bytes();
        if x[..8 - dst.len()].iter().any(|&v| v != 0) {
            return None;
        }
        dst.copy_from_slice(&x[8 - dst.len()..]);
    }
    Some(())
}

#[test]
fn product_propagates_a_full_word_carry() {
    let max = u64::MAX;
    // The first word generates a maximum carry. Adding it to the second
    // word wraps the low half and brings the high half back to the maximum.
    let mut out = [max, max - 1, 0];
    product(&[max], &[max, max], &mut out, 0);
    assert_eq!(out, [0, max - 1, max]);
}

#[test]
fn tables_match_exact_integer_arithmetic() {
    use num_bigint::BigUint;

    let q = BigUint::from(Q);
    for (i, split) in SPLITS.iter().enumerate() {
        let digits = 4 << i;
        let power = q.pow(digits);
        let bits = (power.bits() + 12).next_multiple_of(64);
        let quarter = (BigUint::from(1u8) << (bits - 2)) / &power;
        assert_eq!(
            split.power,
            power.to_u64_digits(),
            "power for {digits} digits"
        );
        assert_eq!(
            split.quarter,
            quarter.to_u64_digits(),
            "quarter for {digits} digits"
        );
    }

    // Round the scaled reciprocal up, including the fractional precision of convert().
    for (digits, words, table) in [(256, 48 + 47, RECIP256), (1024, 188 + 188, RECIP1024)] {
        let denominator = q.pow(digits);
        let numerator = BigUint::from(1u8) << (64usize * words);
        let reciprocal = (numerator + &denominator - 1u8) / denominator;
        assert_eq!(
            table,
            reciprocal.to_u64_digits(),
            "reciprocal for {digits} digits"
        );
    }
}
