//! Pure-Rust scalar reference implementations for specialized hardware
//! instructions used by the emulated SIMD backends.

/// Standard FIPS-197 AES S-box.
const AES_SBOX: [u8; 256] = [
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16,
];

/// Carry-less (GF(2)\[x\]) multiplication of two `u64` values.
#[inline]
pub(crate) fn clmul_u64(a: u64, b: u64) -> u128 {
    let mut acc = 0u128;
    let a = u128::from(a);
    let mut i = 0u32;
    while i < 64 {
        if (b >> i) & 1 != 0 {
            acc ^= a << i;
        }
        i += 1;
    }
    acc
}

/// Carry-less (GF(2)\[x\]) multiplication of two `u8` values.
#[inline]
pub(crate) fn clmul_u8(a: u8, b: u8) -> u16 {
    let mut acc = 0u16;
    let a = u16::from(a);
    let mut i = 0u32;
    while i < 8 {
        if (b >> i) & 1 != 0 {
            acc ^= a << i;
        }
        i += 1;
    }
    acc
}

/// Castagnoli CRC-32C single-byte update.
#[inline]
pub(crate) fn crc32c_u8(mut crc: u32, byte: u8) -> u32 {
    crc ^= u32::from(byte);
    let mut i = 0;
    while i < 8 {
        let mask = 0u32.wrapping_sub(crc & 1);
        crc = (crc >> 1) ^ (0x82F6_3B78 & mask);
        i += 1;
    }
    crc
}

/// Castagnoli CRC-32C `u16` update (little-endian byte order).
#[inline]
pub(crate) fn crc32c_u16(mut crc: u32, word: u16) -> u32 {
    for b in word.to_le_bytes() {
        crc = crc32c_u8(crc, b);
    }
    crc
}

/// Castagnoli CRC-32C `u32` update (little-endian byte order).
#[inline]
pub(crate) fn crc32c_u32(mut crc: u32, word: u32) -> u32 {
    for b in word.to_le_bytes() {
        crc = crc32c_u8(crc, b);
    }
    crc
}

/// Castagnoli CRC-32C `u64` update (little-endian byte order).
#[inline]
pub(crate) fn crc32c_u64(mut crc: u32, word: u64) -> u32 {
    for b in word.to_le_bytes() {
        crc = crc32c_u8(crc, b);
    }
    crc
}

/// GF(2^8) multiplication modulo the AES polynomial `x^8 + x^4 + x^3 + x + 1` (`0x11B`).
#[inline]
pub(crate) fn gf2p8_mul(mut a: u8, mut b: u8) -> u8 {
    let mut out = 0u8;
    let mut i = 0;
    while i < 8 {
        if b & 1 != 0 {
            out ^= a;
        }
        let hi = a & 0x80;
        a <<= 1;
        if hi != 0 {
            a ^= 0x1B;
        }
        b >>= 1;
        i += 1;
    }
    out
}

/// Intel GFNI `VGF2P8AFFINEQB` single-byte affine transformation.
///
/// For each output bit `b in 0..8`:
/// `out.bit[b] = parity(matrix_qword[7 - b] & x) ^ ((imm >> b) & 1)`.
#[inline]
pub(crate) fn gf2p8_affine_byte(matrix_qword: [u8; 8], x: u8, imm: i32) -> u8 {
    let mut out = 0u8;
    let mut b = 0u32;
    while b < 8 {
        let row = matrix_qword[7 - b as usize];
        let dot = ((row & x).count_ones() & 1) as u8;
        let c = ((imm >> b) & 1) as u8;
        out |= (dot ^ c) << b;
        b += 1;
    }
    out
}

/// Applies Intel GFNI `VGF2P8AFFINEQB` across an `N`-byte vector (`N` a
/// multiple of 8), using each 8-byte quadword of `matrix` as the 8x8 bit
/// matrix for the corresponding 8 bytes of `x`.
#[inline]
pub(crate) fn gf2p8_affine_bytes<const N: usize>(x: [u8; N], matrix: [u8; N], imm: i32) -> [u8; N] {
    let mut out = [0u8; N];
    let mut q = 0;
    while q < N {
        let mq = [
            matrix[q],
            matrix[q + 1],
            matrix[q + 2],
            matrix[q + 3],
            matrix[q + 4],
            matrix[q + 5],
            matrix[q + 6],
            matrix[q + 7],
        ];
        let mut k = 0;
        while k < 8 {
            out[q + k] = gf2p8_affine_byte(mq, x[q + k], imm);
            k += 1;
        }
        q += 8;
    }
    out
}

/// AVX-512IFMA `VPMADD52LUQ` lane operation.
#[inline]
pub(crate) fn madd52lo(acc: u64, a: u64, b: u64) -> u64 {
    const MASK52: u64 = (1u64 << 52) - 1;
    let prod = u128::from(a & MASK52) * u128::from(b & MASK52);
    // Low 52 bits always fit cleanly in `u64`.
    acc.wrapping_add((prod as u64) & MASK52)
}

/// AVX-512IFMA `VPMADD52HUQ` lane operation.
#[inline]
pub(crate) fn madd52hi(acc: u64, a: u64, b: u64) -> u64 {
    const MASK52: u64 = (1u64 << 52) - 1;
    let prod = u128::from(a & MASK52) * u128::from(b & MASK52);
    // Product of two 52-bit values is at most 104 bits, so `>> 52` fits in 52 bits (< 64 bits).
    acc.wrapping_add((prod >> 52) as u64)
}

/// AVX-512 `VPTERNLOGD` truth-table evaluation on a single `u32` lane.
#[inline]
pub(crate) fn ternary_u32(mask: i32, a: u32, b: u32, c: u32) -> u32 {
    let mut out = 0u32;
    let mut bit = 0u32;
    while bit < 8 {
        if ((mask >> bit) & 1) != 0 {
            let ta = if (bit & 4) != 0 { a } else { !a };
            let tb = if (bit & 2) != 0 { b } else { !b };
            let tc = if (bit & 1) != 0 { c } else { !c };
            out |= ta & tb & tc;
        }
        bit += 1;
    }
    out
}

/// AVX-512 `VPTERNLOGQ` truth-table evaluation on a single `u64` lane.
#[inline]
pub(crate) fn ternary_u64(mask: i32, a: u64, b: u64, c: u64) -> u64 {
    let mut out = 0u64;
    let mut bit = 0u32;
    while bit < 8 {
        if ((mask >> bit) & 1) != 0 {
            let ta = if (bit & 4) != 0 { a } else { !a };
            let tb = if (bit & 2) != 0 { b } else { !b };
            let tc = if (bit & 1) != 0 { c } else { !c };
            out |= ta & tb & tc;
        }
        bit += 1;
    }
    out
}

#[inline]
fn sha256_ch(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (!x & z)
}

#[inline]
fn sha256_maj(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (x & z) ^ (y & z)
}

#[inline]
fn sha256_cap_sigma0(x: u32) -> u32 {
    x.rotate_right(2) ^ x.rotate_right(13) ^ x.rotate_right(22)
}

#[inline]
fn sha256_cap_sigma1(x: u32) -> u32 {
    x.rotate_right(6) ^ x.rotate_right(11) ^ x.rotate_right(25)
}

#[inline]
fn sha256_sigma0(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}

#[inline]
fn sha256_sigma1(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
}

/// Intel SHA-NI `SHA256RNDS2(a, b, k)`.
#[inline]
pub(crate) fn sha256_rounds2(a_in: [u32; 4], b_in: [u32; 4], k: [u32; 4]) -> [u32; 4] {
    let mut a = b_in[3];
    let mut b = b_in[2];
    let mut c = a_in[3];
    let mut d = a_in[2];
    let mut e = b_in[1];
    let mut f = b_in[0];
    let mut g = a_in[1];
    let mut h = a_in[0];

    for wk in [k[0], k[1]] {
        let t1 = h
            .wrapping_add(sha256_cap_sigma1(e))
            .wrapping_add(sha256_ch(e, f, g))
            .wrapping_add(wk);
        let t2 = sha256_cap_sigma0(a).wrapping_add(sha256_maj(a, b, c));
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }

    [f, e, b, a]
}

/// Intel SHA-NI `SHA256MSG1(a, b)`.
#[inline]
pub(crate) fn sha256_msg1(a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
    [
        a[0].wrapping_add(sha256_sigma0(a[1])),
        a[1].wrapping_add(sha256_sigma0(a[2])),
        a[2].wrapping_add(sha256_sigma0(a[3])),
        a[3].wrapping_add(sha256_sigma0(b[0])),
    ]
}

/// Intel SHA-NI `SHA256MSG2(a, b)`.
#[inline]
pub(crate) fn sha256_msg2(a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
    let w16 = a[0].wrapping_add(sha256_sigma1(b[2]));
    let w17 = a[1].wrapping_add(sha256_sigma1(b[3]));
    let w18 = a[2].wrapping_add(sha256_sigma1(w16));
    let w19 = a[3].wrapping_add(sha256_sigma1(w17));
    [w16, w17, w18, w19]
}

#[inline]
fn arm_sha256_rounds4(abcd: [u32; 4], efgh: [u32; 4], wk: [u32; 4]) -> ([u32; 4], [u32; 4]) {
    let [mut a, mut b, mut c, mut d] = abcd;
    let [mut e, mut f, mut g, mut h] = efgh;

    for w in wk {
        let t1 = h
            .wrapping_add(sha256_cap_sigma1(e))
            .wrapping_add(sha256_ch(e, f, g))
            .wrapping_add(w);
        let t2 = sha256_cap_sigma0(a).wrapping_add(sha256_maj(a, b, c));
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }

    ([a, b, c, d], [e, f, g, h])
}

/// ARMv8 `SHA256H`.
#[inline]
pub(crate) fn sha256_h(abcd: [u32; 4], efgh: [u32; 4], wk: [u32; 4]) -> [u32; 4] {
    arm_sha256_rounds4(abcd, efgh, wk).0
}

/// ARMv8 `SHA256H2`.
#[inline]
pub(crate) fn sha256_h2(efgh: [u32; 4], abcd: [u32; 4], wk: [u32; 4]) -> [u32; 4] {
    arm_sha256_rounds4(abcd, efgh, wk).1
}

/// ARMv8 `SHA256SU0`.
#[inline]
pub(crate) fn sha256_su0(w0_3: [u32; 4], w4_7: [u32; 4]) -> [u32; 4] {
    sha256_msg1(w0_3, w4_7)
}

/// ARMv8 `SHA256SU1`.
#[inline]
pub(crate) fn sha256_su1(tw0_3: [u32; 4], w8_11: [u32; 4], w12_15: [u32; 4]) -> [u32; 4] {
    let t0 = tw0_3[0]
        .wrapping_add(w8_11[1])
        .wrapping_add(sha256_sigma1(w12_15[2]));
    let t1 = tw0_3[1]
        .wrapping_add(w8_11[2])
        .wrapping_add(sha256_sigma1(w12_15[3]));
    let t2 = tw0_3[2]
        .wrapping_add(w8_11[3])
        .wrapping_add(sha256_sigma1(t0));
    let t3 = tw0_3[3]
        .wrapping_add(w12_15[0])
        .wrapping_add(sha256_sigma1(t1));
    [t0, t1, t2, t3]
}

#[inline]
fn sha512_ch(x: u64, y: u64, z: u64) -> u64 {
    (x & y) ^ (!x & z)
}

#[inline]
fn sha512_maj(x: u64, y: u64, z: u64) -> u64 {
    (x & y) ^ (x & z) ^ (y & z)
}

#[inline]
fn sha512_cap_sigma0(x: u64) -> u64 {
    x.rotate_right(28) ^ x.rotate_right(34) ^ x.rotate_right(39)
}

#[inline]
fn sha512_cap_sigma1(x: u64) -> u64 {
    x.rotate_right(14) ^ x.rotate_right(18) ^ x.rotate_right(41)
}

#[inline]
fn sha512_sigma0(x: u64) -> u64 {
    x.rotate_right(1) ^ x.rotate_right(8) ^ (x >> 7)
}

#[inline]
fn sha512_sigma1(x: u64) -> u64 {
    x.rotate_right(19) ^ x.rotate_right(61) ^ (x >> 6)
}

/// ARMv8.2 `SHA512H(v, fg, de)`.
#[inline]
pub(crate) fn sha512_h(v: [u64; 2], fg: [u64; 2], de: [u64; 2]) -> [u64; 2] {
    let ms1_hi = sha512_cap_sigma1(de[1])
        .wrapping_add(sha512_ch(de[1], fg[0], fg[1]))
        .wrapping_add(v[1]);
    let lo_e = ms1_hi.wrapping_add(de[0]);
    let ms1_lo = sha512_cap_sigma1(lo_e)
        .wrapping_add(sha512_ch(lo_e, de[1], fg[0]))
        .wrapping_add(v[0]);
    [ms1_lo, ms1_hi]
}

/// ARMv8.2 `SHA512H2(t, cd, ab)`.
#[inline]
pub(crate) fn sha512_h2(t: [u64; 2], cd: [u64; 2], ab: [u64; 2]) -> [u64; 2] {
    let hi = t[1]
        .wrapping_add(sha512_cap_sigma0(ab[0]))
        .wrapping_add(sha512_maj(cd[0], ab[1], ab[0]));
    let lo = t[0]
        .wrapping_add(sha512_cap_sigma0(hi))
        .wrapping_add(sha512_maj(hi, ab[0], ab[1]));
    [lo, hi]
}

/// ARMv8.2 `SHA512SU0(a, b)`.
#[inline]
pub(crate) fn sha512_su0(a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
    [
        a[0].wrapping_add(sha512_sigma0(a[1])),
        a[1].wrapping_add(sha512_sigma0(b[0])),
    ]
}

/// ARMv8.2 `SHA512SU1(a, b, c)`.
#[inline]
pub(crate) fn sha512_su1(a: [u64; 2], b: [u64; 2], c: [u64; 2]) -> [u64; 2] {
    [
        a[0].wrapping_add(c[0]).wrapping_add(sha512_sigma1(b[0])),
        a[1].wrapping_add(c[1]).wrapping_add(sha512_sigma1(b[1])),
    ]
}

/// FIPS-197 SubBytes + ShiftRows on a single 16-byte AES state block.
#[inline]
fn aes_sub_shift_block(s: [u8; 16]) -> [u8; 16] {
    // Column-major 4x4 state: byte (row, col) is at index 4*col + row.
    // ShiftRows rotates row `r` left by `r` columns.
    [
        AES_SBOX[usize::from(s[0])],
        AES_SBOX[usize::from(s[5])],
        AES_SBOX[usize::from(s[10])],
        AES_SBOX[usize::from(s[15])],
        AES_SBOX[usize::from(s[4])],
        AES_SBOX[usize::from(s[9])],
        AES_SBOX[usize::from(s[14])],
        AES_SBOX[usize::from(s[3])],
        AES_SBOX[usize::from(s[8])],
        AES_SBOX[usize::from(s[13])],
        AES_SBOX[usize::from(s[2])],
        AES_SBOX[usize::from(s[7])],
        AES_SBOX[usize::from(s[12])],
        AES_SBOX[usize::from(s[1])],
        AES_SBOX[usize::from(s[6])],
        AES_SBOX[usize::from(s[11])],
    ]
}

/// FIPS-197 MixColumns on a single 16-byte AES state block.
#[inline]
pub(crate) fn aes_mix_columns_block(s: [u8; 16]) -> [u8; 16] {
    let mut out = [0u8; 16];
    let mut col = 0;
    while col < 4 {
        let base = col * 4;
        let a0 = s[base];
        let a1 = s[base + 1];
        let a2 = s[base + 2];
        let a3 = s[base + 3];
        out[base] = gf2p8_mul(2, a0) ^ gf2p8_mul(3, a1) ^ a2 ^ a3;
        out[base + 1] = a0 ^ gf2p8_mul(2, a1) ^ gf2p8_mul(3, a2) ^ a3;
        out[base + 2] = a0 ^ a1 ^ gf2p8_mul(2, a2) ^ gf2p8_mul(3, a3);
        out[base + 3] = gf2p8_mul(3, a0) ^ a1 ^ a2 ^ gf2p8_mul(2, a3);
        col += 1;
    }
    out
}

/// ARMv8 `AESE`: `ShiftRows(SubBytes(state ^ round_key))`.
#[inline]
pub(crate) fn aes_enc_arm_block(state: [u8; 16], round_key: [u8; 16]) -> [u8; 16] {
    let mut xored = [0u8; 16];
    let mut i = 0;
    while i < 16 {
        xored[i] = state[i] ^ round_key[i];
        i += 1;
    }
    aes_sub_shift_block(xored)
}

/// x86 `AESENC`: `MixColumns(ShiftRows(SubBytes(state))) ^ round_key`.
#[inline]
pub(crate) fn aes_enc_x86_block(state: [u8; 16], round_key: [u8; 16]) -> [u8; 16] {
    let mixed = aes_mix_columns_block(aes_sub_shift_block(state));
    let mut out = [0u8; 16];
    let mut i = 0;
    while i < 16 {
        out[i] = mixed[i] ^ round_key[i];
        i += 1;
    }
    out
}

/// x86 `AESENCLAST`: `ShiftRows(SubBytes(state)) ^ round_key`.
#[inline]
pub(crate) fn aes_enc_last_x86_block(state: [u8; 16], round_key: [u8; 16]) -> [u8; 16] {
    let sub = aes_sub_shift_block(state);
    let mut out = [0u8; 16];
    let mut i = 0;
    while i < 16 {
        out[i] = sub[i] ^ round_key[i];
        i += 1;
    }
    out
}
