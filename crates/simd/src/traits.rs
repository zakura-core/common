//! Core SIMD capability token traits, frontier profile subtraits, and
//! composable [`Operation`] dispatch.

/// Portable SIMD capability token.
///
/// Every backend implements `Simd` with its native register width in bits:
///
/// | Backend | Bit width | `U8_LANES` | `U16_LANES` | `U32_LANES` | `U64_LANES` | `U128_LANES` |
/// | --- | --- | --- | --- | --- | --- | --- |
/// | [`EmulatedScalar`](crate::EmulatedScalar) | 64 | 8 | 4 | 2 | 1 | 1 |
/// | `Neon` / `NeonSha3` / `ArmV9` | 128 | 16 | 8 | 4 | 2 | 1 |
/// | `X86V3` (AVX2) / `X86V3C` (AVX2+VPCLMUL+GFNI) | 256 | 32 | 16 | 8 | 4 | 2 |
/// | `X86V4C` (AVX-512) | 512 | 64 | 32 | 16 | 8 | 4 |
///
/// Because `U8_LANES == 2 * U16_LANES == 4 * U32_LANES == 8 * U64_LANES` holds
/// on every backend, bitcasts between native vector types are lossless and
/// zero-cost.
///
/// # Performance note
///
/// Native implementations re-enter `#[target_feature]` inside [`Simd::execute`].
/// Mark generic SIMD kernels and hot helpers `#[inline(always)]` so LLVM
/// inlines them into the trampoline and keeps vector values in registers.
pub trait Simd: Copy + Send + Sync + 'static {
    /// Native-width vector of `u8` lanes.
    type U8: Copy + Send + Sync;
    /// Number of `u8` lanes in [`Self::U8`].
    const U8_LANES: usize;

    /// Native-width vector of `u16` lanes.
    type U16: Copy + Send + Sync;
    /// Number of `u16` lanes in [`Self::U16`].
    const U16_LANES: usize;

    /// Native-width vector of `u32` lanes.
    type U32: Copy + Send + Sync;
    /// Number of `u32` lanes in [`Self::U32`].
    const U32_LANES: usize;

    /// Native-width vector of `u64` lanes.
    type U64: Copy + Send + Sync;
    /// Number of `u64` lanes in [`Self::U64`].
    const U64_LANES: usize;

    /// Native-width vector of 128-bit lanes (for `GF(2)[x]` carry-less
    /// arithmetic and `GF(2^128)` field kernels).
    type U128: Copy + Send + Sync;
    /// Number of 128-bit lanes in [`Self::U128`].
    const U128_LANES: usize;

    /// Fixed-width 128-bit vector of four `u32` lanes.
    ///
    /// Useful for algorithms with 128-bit blocks or states (such as SHA-256,
    /// ChaCha20, or 4x4 word transposes) that cross [`Operation`] boundaries.
    type U32x4: Copy + Send + Sync;

    /// 16-byte lookup table prepared for [`Simd::u8_table_lookup`].
    type U8Table: Copy + Send + Sync;

    /// Executes `operation` using this backend's specialized [`Operation`] path
    /// and target-feature scope.
    fn execute<O: Operation<Self>>(self, operation: O) -> O::Output;

    // -------------------------------------------------------------------------
    // Scalar crypto & checksum helpers
    // -------------------------------------------------------------------------

    /// Carry-less (GF(2)\[x\]) multiplication of two `u64` values, producing a
    /// 128-bit polynomial product.
    fn clmul_u64(self, a: u64, b: u64) -> u128;

    /// Carry-less (GF(2)\[x\]) multiplication of two `u32` values, producing a
    /// 64-bit polynomial product.
    #[inline(always)]
    fn clmul_u32(self, a: u32, b: u32) -> u64 {
        // The product of two 32-bit polynomials has degree at most 62, so it
        // always fits in the low 64 bits.
        self.clmul_u64(u64::from(a), u64::from(b)) as u64
    }

    /// Updates a Castagnoli CRC-32C accumulator with one byte.
    fn crc32c_u8(self, crc: u32, byte: u8) -> u32;

    /// Updates a Castagnoli CRC-32C accumulator with one little-endian `u16`.
    fn crc32c_u16(self, crc: u32, word: u16) -> u32;

    /// Updates a Castagnoli CRC-32C accumulator with one little-endian `u32`.
    fn crc32c_u32(self, crc: u32, word: u32) -> u32;

    /// Updates a Castagnoli CRC-32C accumulator with one little-endian `u64`.
    fn crc32c_u64(self, crc: u32, word: u64) -> u32;

    /// Hints to the CPU that `data` will soon be read.
    #[inline(always)]
    fn prefetch_read(self, _data: &[u8]) {}

    // -------------------------------------------------------------------------
    // Fixed 128-bit U32x4 operations
    // -------------------------------------------------------------------------

    /// Loads four `u32` values from `input[..4]`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < 4`.
    fn u32x4_load(self, input: &[u32]) -> Self::U32x4;

    /// Stores four `u32` values into `output[..4]`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < 4`.
    fn u32x4_store(self, value: Self::U32x4, output: &mut [u32]);

    /// Loads four little-endian `u32` values from `input[..16]`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < 16`.
    fn u32x4_load_le(self, input: &[u8]) -> Self::U32x4;

    /// Stores four little-endian `u32` values into `output[..16]`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < 16`.
    fn u32x4_store_le(self, value: Self::U32x4, output: &mut [u8]);

    /// Loads four big-endian `u32` values from `input[..16]`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < 16`.
    fn u32x4_load_be(self, input: &[u8]) -> Self::U32x4;

    /// Stores four big-endian `u32` values into `output[..16]`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < 16`.
    fn u32x4_store_be(self, value: Self::U32x4, output: &mut [u8]);

    /// Broadcasts `value` to all four lanes.
    fn u32x4_splat(self, value: u32) -> Self::U32x4;

    /// Lane-wise wrapping addition.
    fn u32x4_add(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Lane-wise wrapping subtraction.
    fn u32x4_sub(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Lane-wise bitwise XOR.
    fn u32x4_xor(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Lane-wise bitwise AND.
    fn u32x4_and(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Lane-wise bitwise OR.
    fn u32x4_or(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Lane-wise right rotation by `N & 31` bits.
    fn u32x4_rotate_right<const N: u32>(self, value: Self::U32x4) -> Self::U32x4;

    /// Permutes lanes of `value` using 2-bit indices packed into `MASK`.
    ///
    /// Output lane `i` (for `i in 0..4`) receives input lane `(MASK >> (2 * i)) & 3`.
    fn u32x4_shuffle<const MASK: i32>(self, value: Self::U32x4) -> Self::U32x4;

    /// Concatenates `[b, a]` (eight lanes, `b` low and `a` high) and extracts
    /// four lanes starting at `N & 3`.
    ///
    /// For `N = 1`, the result is `[b[1], b[2], b[3], a[0]]`.
    fn u32x4_align<const N: i32>(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Selects each lane `i` from `b` if `(MASK >> i) & 1 != 0`, else from `a`.
    fn u32x4_blend<const MASK: i32>(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Interleaves the low two lanes: `[a[0], b[0], a[1], b[1]]`.
    fn u32x4_zip_lo(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Interleaves the high two lanes: `[a[2], b[2], a[3], b[3]]`.
    fn u32x4_zip_hi(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Interleaves 64-bit halves (low): `[a[0], a[1], b[0], b[1]]`.
    fn u32x4_zip64_lo(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Interleaves 64-bit halves (high): `[a[2], a[3], b[2], b[3]]`.
    fn u32x4_zip64_hi(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Deinterleaves even lanes: `[a[0], a[2], b[0], b[2]]`.
    fn u32x4_unzip_lo(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Deinterleaves odd lanes: `[a[1], a[3], b[1], b[3]]`.
    fn u32x4_unzip_hi(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    // -------------------------------------------------------------------------
    // Native-width U8 operations
    // -------------------------------------------------------------------------

    /// Loads `Self::U8_LANES` bytes from `input`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < Self::U8_LANES`.
    fn u8_load(self, input: &[u8]) -> Self::U8;

    /// Stores `Self::U8_LANES` bytes into `output`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < Self::U8_LANES`.
    fn u8_store(self, value: Self::U8, output: &mut [u8]);

    /// Loads `min(input.len(), Self::U8_LANES)` bytes, zero-filling the tail.
    fn u8_load_partial(self, input: &[u8]) -> Self::U8;

    /// Stores `min(output.len(), Self::U8_LANES)` low bytes into `output`.
    fn u8_store_partial(self, value: Self::U8, output: &mut [u8]);

    /// Broadcasts `value` to every `u8` lane.
    fn u8_splat(self, value: u8) -> Self::U8;

    /// Lane-wise wrapping addition.
    fn u8_add(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Lane-wise wrapping subtraction.
    fn u8_sub(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Lane-wise unsigned saturating addition.
    fn u8_add_saturating(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Lane-wise unsigned saturating subtraction.
    fn u8_sub_saturating(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Lane-wise bitwise AND.
    fn u8_and(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Lane-wise bitwise OR.
    fn u8_or(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Lane-wise bitwise XOR.
    fn u8_xor(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Lane-wise bitwise `(!a) & b`.
    fn u8_andnot(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Lane-wise unsigned minimum.
    fn u8_min(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Lane-wise unsigned maximum.
    fn u8_max(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Lane-wise equality mask (`0xFF` if equal, `0x00` otherwise).
    fn u8_eq(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Lane-wise unsigned greater-than mask (`0xFF` if `a > b`, `0x00` otherwise).
    fn u8_gt(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Extracts the most significant bit of each lane into bit `i` of a `u64`.
    ///
    /// Bits at positions `>= Self::U8_LANES` are zero.
    fn u8_movemask(self, value: Self::U8) -> u64;

    /// Returns `true` if any lane in `value` is non-zero.
    fn u8_any(self, value: Self::U8) -> bool;

    /// Returns `true` if every lane in `value` is non-zero.
    fn u8_all(self, value: Self::U8) -> bool;

    /// Lane-wise left shift by `N` bits (zeros shifted in; `N >= 8` yields 0).
    fn u8_shl<const N: u32>(self, value: Self::U8) -> Self::U8;

    /// Lane-wise logical right shift by `N` bits (`N >= 8` yields 0).
    fn u8_shr<const N: u32>(self, value: Self::U8) -> Self::U8;

    /// Prepares a 16-byte lookup table for [`Simd::u8_table_lookup`].
    fn u8_table_load(self, table: &[u8; 16]) -> Self::U8Table;

    /// Performs parallel 16-entry byte table lookup across all lanes.
    ///
    /// For each lane `idx`:
    /// - If `idx & 0x80 != 0`, the result is `0`.
    /// - Otherwise, the result is `table[(idx & 0x0F) as usize]`.
    fn u8_table_lookup(self, table: Self::U8Table, indices: Self::U8) -> Self::U8;

    /// Interleaves the low half of `a` and `b` within each vector.
    fn u8_zip_lo(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Interleaves the high half of `a` and `b` within each vector.
    fn u8_zip_hi(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Extracts even-indexed bytes from `a` followed by even-indexed bytes from `b`.
    fn u8_unzip_even(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Extracts odd-indexed bytes from `a` followed by odd-indexed bytes from `b`.
    fn u8_unzip_odd(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// XOR-reduces all lanes of `value` into a single byte.
    fn u8_xor_fold(self, value: Self::U8) -> u8;

    // -------------------------------------------------------------------------
    // Native-width U16 operations
    // -------------------------------------------------------------------------

    /// Loads `Self::U16_LANES` values from `input`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < Self::U16_LANES`.
    fn u16_load(self, input: &[u16]) -> Self::U16;

    /// Stores `Self::U16_LANES` values into `output`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < Self::U16_LANES`.
    fn u16_store(self, value: Self::U16, output: &mut [u16]);

    /// Broadcasts `value` to every `u16` lane.
    fn u16_splat(self, value: u16) -> Self::U16;

    /// Lane-wise wrapping addition.
    fn u16_add(self, a: Self::U16, b: Self::U16) -> Self::U16;

    /// Lane-wise wrapping subtraction.
    fn u16_sub(self, a: Self::U16, b: Self::U16) -> Self::U16;

    /// Lane-wise wrapping multiplication (low 16 bits of product).
    fn u16_mul(self, a: Self::U16, b: Self::U16) -> Self::U16;

    /// Lane-wise unsigned high multiplication (`((a as u32 * b as u32) >> 16) as u16`).
    fn u16_mul_high(self, a: Self::U16, b: Self::U16) -> Self::U16;

    /// Lane-wise unsigned minimum.
    fn u16_min(self, a: Self::U16, b: Self::U16) -> Self::U16;

    /// Lane-wise unsigned maximum.
    fn u16_max(self, a: Self::U16, b: Self::U16) -> Self::U16;

    /// Lane-wise bitwise AND.
    fn u16_and(self, a: Self::U16, b: Self::U16) -> Self::U16;

    /// Lane-wise bitwise OR.
    fn u16_or(self, a: Self::U16, b: Self::U16) -> Self::U16;

    /// Lane-wise bitwise XOR.
    fn u16_xor(self, a: Self::U16, b: Self::U16) -> Self::U16;

    /// Lane-wise left shift by `N` bits (`N >= 16` yields 0).
    fn u16_shl<const N: u32>(self, value: Self::U16) -> Self::U16;

    /// Lane-wise logical right shift by `N` bits (`N >= 16` yields 0).
    fn u16_shr<const N: u32>(self, value: Self::U16) -> Self::U16;

    // -------------------------------------------------------------------------
    // Native-width U32 operations
    // -------------------------------------------------------------------------

    /// Loads `Self::U32_LANES` values from `input`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < Self::U32_LANES`.
    fn u32_load(self, input: &[u32]) -> Self::U32;

    /// Stores `Self::U32_LANES` values into `output`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < Self::U32_LANES`.
    fn u32_store(self, value: Self::U32, output: &mut [u32]);

    /// Loads `Self::U32_LANES` little-endian `u32` values from `input`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < Self::U32_LANES * 4`.
    fn u32_load_le(self, input: &[u8]) -> Self::U32;

    /// Stores `Self::U32_LANES` little-endian `u32` values into `output`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < Self::U32_LANES * 4`.
    fn u32_store_le(self, value: Self::U32, output: &mut [u8]);

    /// Loads `Self::U32_LANES` big-endian `u32` values from `input`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < Self::U32_LANES * 4`.
    fn u32_load_be(self, input: &[u8]) -> Self::U32;

    /// Stores `Self::U32_LANES` big-endian `u32` values into `output`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < Self::U32_LANES * 4`.
    fn u32_store_be(self, value: Self::U32, output: &mut [u8]);

    /// Broadcasts `value` to every `u32` lane.
    fn u32_splat(self, value: u32) -> Self::U32;

    /// Lane-wise wrapping addition.
    fn u32_add(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Lane-wise wrapping subtraction.
    fn u32_sub(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Lane-wise wrapping multiplication (low 32 bits of product).
    fn u32_mul(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Lane-wise unsigned high multiplication (`((a as u64 * b as u64) >> 32) as u32`).
    ///
    /// Useful for Shoup and Barrett modular reduction (for example in NTTs).
    fn u32_mul_high(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Lane-wise bitwise AND.
    fn u32_and(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Lane-wise bitwise OR.
    fn u32_or(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Lane-wise bitwise XOR.
    fn u32_xor(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Lane-wise bitwise `(!a) & b`.
    fn u32_andnot(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Lane-wise left shift by `N` bits (`N >= 32` yields 0).
    fn u32_shl<const N: u32>(self, value: Self::U32) -> Self::U32;

    /// Lane-wise logical right shift by `N` bits (`N >= 32` yields 0).
    fn u32_shr<const N: u32>(self, value: Self::U32) -> Self::U32;

    /// Lane-wise right rotation by `N & 31` bits.
    fn u32_rotate_right<const N: u32>(self, value: Self::U32) -> Self::U32;

    /// Lane-wise left rotation by `N & 31` bits.
    fn u32_rotate_left<const N: u32>(self, value: Self::U32) -> Self::U32;

    /// Lane-wise unsigned minimum.
    fn u32_min(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Lane-wise unsigned maximum.
    fn u32_max(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Lane-wise equality mask (`0xFFFF_FFFF` if equal, `0` otherwise).
    fn u32_eq(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Bitwise select: `(mask & when_true) | (!mask & when_false)`.
    fn u32_select(self, mask: Self::U32, when_true: Self::U32, when_false: Self::U32) -> Self::U32;

    // -------------------------------------------------------------------------
    // Native-width U64 operations
    // -------------------------------------------------------------------------

    /// Loads `Self::U64_LANES` values from `input`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < Self::U64_LANES`.
    fn u64_load(self, input: &[u64]) -> Self::U64;

    /// Stores `Self::U64_LANES` values into `output`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < Self::U64_LANES`.
    fn u64_store(self, value: Self::U64, output: &mut [u64]);

    /// Loads `Self::U64_LANES` little-endian `u64` values from `input`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < Self::U64_LANES * 8`.
    fn u64_load_le(self, input: &[u8]) -> Self::U64;

    /// Stores `Self::U64_LANES` little-endian `u64` values into `output`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < Self::U64_LANES * 8`.
    fn u64_store_le(self, value: Self::U64, output: &mut [u8]);

    /// Loads `Self::U64_LANES` big-endian `u64` values from `input`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < Self::U64_LANES * 8`.
    fn u64_load_be(self, input: &[u8]) -> Self::U64;

    /// Stores `Self::U64_LANES` big-endian `u64` values into `output`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < Self::U64_LANES * 8`.
    fn u64_store_be(self, value: Self::U64, output: &mut [u8]);

    /// Broadcasts `value` to every `u64` lane.
    fn u64_splat(self, value: u64) -> Self::U64;

    /// Lane-wise wrapping addition.
    fn u64_add(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Lane-wise wrapping subtraction.
    fn u64_sub(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Lane-wise widening multiplication of the low 32 bits of each `u64` lane:
    /// `((a & 0xFFFF_FFFF) * (b & 0xFFFF_FFFF))`.
    ///
    /// Maps directly to single widening-multiply instructions on x86-64
    /// (`VPMULUDQ`) and AArch64 (`VMULL`), and is ideal for multi-limb field
    /// arithmetic.
    fn u64_mul_lo32(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Lane-wise bitwise AND.
    fn u64_and(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Lane-wise bitwise OR.
    fn u64_or(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Lane-wise bitwise XOR.
    fn u64_xor(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Lane-wise bitwise `(!a) & b`.
    fn u64_andnot(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Lane-wise left shift by `N` bits (`N >= 64` yields 0).
    fn u64_shl<const N: u32>(self, value: Self::U64) -> Self::U64;

    /// Lane-wise logical right shift by `N` bits (`N >= 64` yields 0).
    fn u64_shr<const N: u32>(self, value: Self::U64) -> Self::U64;

    /// Lane-wise right rotation by `N & 63` bits.
    fn u64_rotate_right<const N: u32>(self, value: Self::U64) -> Self::U64;

    /// Lane-wise left rotation by `N & 63` bits.
    fn u64_rotate_left<const N: u32>(self, value: Self::U64) -> Self::U64;

    /// Lane-wise XOR followed by right rotation by `N & 63` bits.
    ///
    /// Uses single-instruction `XAR` on AArch64 targets with `FEAT_SHA3`
    /// (Apple Silicon, Graviton 3/4) and falls back to XOR + rotate elsewhere.
    #[inline(always)]
    fn u64_xor_rotate_right<const N: u32>(self, a: Self::U64, b: Self::U64) -> Self::U64 {
        self.u64_rotate_right::<N>(self.u64_xor(a, b))
    }

    /// Lane-wise three-way XOR (`a ^ b ^ c`).
    ///
    /// Uses single-instruction `EOR3` on AArch64 `FEAT_SHA3` and `VPTERNLOGQ`
    /// on `X86V4C`.
    #[inline(always)]
    fn u64_eor3(self, a: Self::U64, b: Self::U64, c: Self::U64) -> Self::U64 {
        self.u64_xor(self.u64_xor(a, b), c)
    }

    /// Lane-wise equality mask (`u64::MAX` if equal, `0` otherwise).
    fn u64_eq(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Lane-wise signed greater-than mask (`u64::MAX` if `(a as i64) > (b as i64)`, `0` otherwise).
    fn u64_gt_signed(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Lane-wise unsigned less-than mask (`u64::MAX` if `a < b`, `0` otherwise).
    fn u64_lt(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Wrapping horizontal sum of all `u64` lanes.
    fn u64_sum(self, value: Self::U64) -> u64;

    /// Bitwise select: `(mask & when_true) | (!mask & when_false)`.
    fn u64_select(self, mask: Self::U64, when_true: Self::U64, when_false: Self::U64) -> Self::U64;

    // -------------------------------------------------------------------------
    // Native-width U128 (128-bit lane / GF(2)[x] carry-less) operations
    // -------------------------------------------------------------------------

    /// Loads `Self::U128_LANES` `u128` values from `input`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < Self::U128_LANES`.
    fn u128_load(self, input: &[u128]) -> Self::U128;

    /// Stores `Self::U128_LANES` `u128` values into `output`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < Self::U128_LANES`.
    fn u128_store(self, value: Self::U128, output: &mut [u128]);

    /// Loads `Self::U128_LANES` little-endian `u128` values from `input`.
    ///
    /// # Panics
    ///
    /// Panics if `input.len() < Self::U128_LANES * 16`.
    fn u128_load_le(self, input: &[u8]) -> Self::U128;

    /// Stores `Self::U128_LANES` little-endian `u128` values into `output`.
    ///
    /// # Panics
    ///
    /// Panics if `output.len() < Self::U128_LANES * 16`.
    fn u128_store_le(self, value: Self::U128, output: &mut [u8]);

    /// Broadcasts `value` to every 128-bit lane.
    fn u128_splat(self, value: u128) -> Self::U128;

    /// Returns a vector with all 128-bit lanes set to zero.
    fn u128_zero(self) -> Self::U128;

    /// Lane-wise bitwise XOR across all 128-bit lanes.
    fn u128_xor(self, a: Self::U128, b: Self::U128) -> Self::U128;

    /// Lane-wise three-way XOR (`a ^ b ^ c`) across all 128-bit lanes.
    ///
    /// Uses single-instruction `EOR3` on AArch64 `FEAT_SHA3` (`NativeNeonSha3`
    /// and `NativeArmV9`) and `VPTERNLOGQ` on `X86V4C`.
    #[inline(always)]
    fn u128_eor3(self, a: Self::U128, b: Self::U128, c: Self::U128) -> Self::U128 {
        self.u128_xor(self.u128_xor(a, b), c)
    }

    /// Lane-wise carry-less (GF(2)\[x\]) multiplication of the low 64-bit
    /// halves of each 128-bit lane: `clmul(a.lo, b.lo)` (`PCLMULQDQ` imm `0x00`).
    fn u128_clmul_lo_lo(self, a: Self::U128, b: Self::U128) -> Self::U128;

    /// Lane-wise carry-less (GF(2)\[x\]) multiplication of the high 64-bit
    /// halves of each 128-bit lane: `clmul(a.hi, b.hi)` (`PCLMULQDQ` imm `0x11`).
    fn u128_clmul_hi_hi(self, a: Self::U128, b: Self::U128) -> Self::U128;

    /// Lane-wise carry-less (GF(2)\[x\]) multiplication of the low 64-bit half
    /// of `a` by the high 64-bit half of `b`: `clmul(a.lo, b.hi)` (`PCLMULQDQ`
    /// imm `0x10`).
    fn u128_clmul_lo_hi(self, a: Self::U128, b: Self::U128) -> Self::U128;

    /// Lane-wise carry-less (GF(2)\[x\]) multiplication of the high 64-bit half
    /// of `a` by the low 64-bit half of `b`: `clmul(a.hi, b.lo)` (`PCLMULQDQ`
    /// imm `0x01`).
    fn u128_clmul_hi_lo(self, a: Self::U128, b: Self::U128) -> Self::U128;

    /// Swaps the low and high 64-bit halves within each 128-bit lane: `[hi, lo]`.
    fn u128_swap64(self, value: Self::U128) -> Self::U128;

    /// Shifts each 128-bit lane left by 64 bits: `[0, lo]`.
    fn u128_shl64(self, value: Self::U128) -> Self::U128;

    /// Shifts each 128-bit lane right by 64 bits: `[hi, 0]`.
    fn u128_shr64(self, value: Self::U128) -> Self::U128;

    /// Packs the low 64-bit halves of `a` and `b` within each 128-bit lane:
    /// `[a.lo, b.lo]`.
    fn u128_unpack_lo64(self, a: Self::U128, b: Self::U128) -> Self::U128;

    /// Packs the high 64-bit halves of `a` and `b` within each 128-bit lane:
    /// `[a.hi, b.hi]`.
    fn u128_unpack_hi64(self, a: Self::U128, b: Self::U128) -> Self::U128;

    /// Extracts even-indexed 128-bit lanes across the concatenation `[a, b]`:
    /// - 1 lane: `[a[0]]`
    /// - 2 lanes: `[a[0], b[0]]`
    /// - 4 lanes: `[a[0], a[2], b[0], b[2]]`
    fn u128_unzip_even(self, a: Self::U128, b: Self::U128) -> Self::U128;

    /// Extracts odd-indexed 128-bit lanes across the concatenation `[a, b]`:
    /// - 1 lane: `[b[0]]`
    /// - 2 lanes: `[a[1], b[1]]`
    /// - 4 lanes: `[a[1], a[3], b[1], b[3]]`
    fn u128_unzip_odd(self, a: Self::U128, b: Self::U128) -> Self::U128;

    /// XOR-reduces all 128-bit lanes of `value` into a single `u128`.
    fn u128_xor_fold(self, value: Self::U128) -> u128;

    // -------------------------------------------------------------------------
    // Zero-cost register bitcasts (little-endian lane layout)
    // -------------------------------------------------------------------------

    /// Reinterprets a `U8` register as `U16` (little-endian byte order).
    fn u8_to_u16(self, value: Self::U8) -> Self::U16;

    /// Reinterprets a `U16` register as `U8` (little-endian byte order).
    fn u16_to_u8(self, value: Self::U16) -> Self::U8;

    /// Reinterprets a `U8` register as `U32` (little-endian byte order).
    fn u8_to_u32(self, value: Self::U8) -> Self::U32;

    /// Reinterprets a `U32` register as `U8` (little-endian byte order).
    fn u32_to_u8(self, value: Self::U32) -> Self::U8;

    /// Reinterprets a `U8` register as `U64` (little-endian byte order).
    fn u8_to_u64(self, value: Self::U8) -> Self::U64;

    /// Reinterprets a `U64` register as `U8` (little-endian byte order).
    fn u64_to_u8(self, value: Self::U64) -> Self::U8;

    /// Reinterprets a `U32` register as `U64` (little-endian lane order).
    fn u32_to_u64(self, value: Self::U32) -> Self::U64;

    /// Reinterprets a `U64` register as `U32` (little-endian lane order).
    fn u64_to_u32(self, value: Self::U64) -> Self::U32;
}

/// Mid-tier x86-64 crypto profile: AVX2 + SSSE3 + SSE4.2 + BMI2 + PCLMULQDQ +
/// VPCLMULQDQ + GFNI (256-bit registers).
///
/// Covers Intel 12th-15th gen consumer CPUs (Alder/Raptor/Meteor/Arrow Lake)
/// without AVX-512, as well as AMD Zen 4/5 when AVX-512 is masked.
pub trait X86V3C: Simd {
    /// Byte-wise GF(2^8) multiplication modulo the AES polynomial `0x11B`
    /// (`VGF2P8MULB`).
    fn u8_gf_mul(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Byte-wise GF(2) affine transformation (`VGF2P8AFFINEQB`).
    ///
    /// Within each 64-bit quadword, `matrix` holds an 8x8 bit matrix (byte `i`
    /// is row `i`, from least-significant to most-significant byte of the
    /// quadword), and each byte `x_k` of `x` in that quadword is transformed as:
    ///
    /// `out_k.bit[b] = parity(matrix_qword.byte[7 - b] & x_k) ^ ((IMM >> b) & 1)`
    ///
    /// for `b in 0..8`, matching Intel SDM `VGF2P8AFFINEQB` /
    /// `_mm256_gf2p8affine_epi64_epi8` and `_mm512_gf2p8affine_epi64_epi8`.
    fn u8_gf_affine<const IMM: i32>(self, x: Self::U8, matrix: Self::U8) -> Self::U8;

    /// Performs an independent 16-byte shuffle within each 128-bit lane (`VPSHUFB`).
    fn u8_shuffle128(self, value: Self::U8, indices: Self::U8) -> Self::U8;

    /// Interleaves the low 8 bytes of `a` and `b` within each 128-bit lane (`VPUNPCKLBW`).
    fn u8_unpack_lo128(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Interleaves the high 8 bytes of `a` and `b` within each 128-bit lane (`VPUNPCKHBW`).
    fn u8_unpack_hi128(self, a: Self::U8, b: Self::U8) -> Self::U8;

    /// Interleaves the low four `u16` words of `a` and `b` within each 128-bit lane (`VPUNPCKLWD`).
    fn u16_unpack_lo128(self, a: Self::U16, b: Self::U16) -> Self::U16;

    /// Interleaves the high four `u16` words of `a` and `b` within each 128-bit lane (`VPUNPCKHWD`).
    fn u16_unpack_hi128(self, a: Self::U16, b: Self::U16) -> Self::U16;

    /// Interleaves the low two `u32` words of `a` and `b` within each 128-bit lane (`VPUNPCKLDQ`).
    fn u32_unpack_lo128(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Interleaves the high two `u32` words of `a` and `b` within each 128-bit lane (`VPUNPCKHDQ`).
    fn u32_unpack_hi128(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// Interleaves the low `u64` qword of `a` and `b` within each 128-bit lane (`VPUNPCKLQDQ`).
    fn u64_unpack_lo128(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Interleaves the high `u64` qword of `a` and `b` within each 128-bit lane (`VPUNPCKHQDQ`).
    fn u64_unpack_hi128(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Reinterprets a `U8` register as `U128` (little-endian byte order).
    fn u8_to_u128(self, value: Self::U8) -> Self::U128;

    /// Reinterprets a `U128` register as `U8` (little-endian byte order).
    fn u128_to_u8(self, value: Self::U128) -> Self::U8;
}

/// Frontier x86-64 server profile: [`X86V3C`] plus AVX-512 (F, BW, CD, VL,
/// IFMA) + SHA-NI + VAES (512-bit registers).
///
/// Targets Intel Ice Lake (2019+) and AMD Zen 4 (2022+) and newer CPUs.
pub trait X86V4C: X86V3C {
    /// Two SHA-256 rounds (`SHA256RNDS2`), using the low two `u32` lanes of `k`.
    fn sha256_rounds2(self, a: Self::U32x4, b: Self::U32x4, k: Self::U32x4) -> Self::U32x4;

    /// First step of SHA-256 message schedule expansion (`SHA256MSG1`).
    fn sha256_msg1(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Second step of SHA-256 message schedule expansion (`SHA256MSG2`).
    fn sha256_msg2(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Arbitrary 3-input bitwise logic on `u32` lanes (`VPTERNLOGD`).
    ///
    /// For each bit position, the output bit is `(MASK >> idx) & 1` where
    /// `idx = ((a_bit << 2) | (b_bit << 1) | c_bit)`.
    fn u32_ternary<const MASK: i32>(self, a: Self::U32, b: Self::U32, c: Self::U32) -> Self::U32;

    /// Arbitrary 3-input bitwise logic on `u64` lanes (`VPTERNLOGQ`).
    fn u64_ternary<const MASK: i32>(self, a: Self::U64, b: Self::U64, c: Self::U64) -> Self::U64;

    /// AVX-512IFMA low 52-bit multiply-add (`VPMADD52LUQ`):
    /// `acc.wrapping_add(((a & MASK52) as u128 * (b & MASK52) as u128) as u64 & MASK52)`.
    fn u64_madd52lo(self, acc: Self::U64, a: Self::U64, b: Self::U64) -> Self::U64;

    /// AVX-512IFMA high 52-bit multiply-add (`VPMADD52HUQ`):
    /// `acc.wrapping_add((((a & MASK52) as u128 * (b & MASK52) as u128) >> 52) as u64)`.
    fn u64_madd52hi(self, acc: Self::U64, a: Self::U64, b: Self::U64) -> Self::U64;

    /// Returns a 16-bit equality mask across all 16 `u32` lanes (`VPCMPEQD`).
    fn u32_eq_mask(self, a: Self::U32, b: Self::U32) -> u16;

    /// Returns an 8-bit equality mask across all 8 `u64` lanes (`VPCMPEQQ`).
    fn u64_eq_mask(self, a: Self::U64, b: Self::U64) -> u8;

    /// One standard AES encryption round across each 128-bit lane (`VAESENC`).
    fn aes_enc_round(self, state: Self::U8, round_key: Self::U8) -> Self::U8;

    /// Final AES encryption round (no MixColumns) across each 128-bit lane (`VAESENCLAST`).
    fn aes_enc_last(self, state: Self::U8, round_key: Self::U8) -> Self::U8;

    /// Lane-wise count of leading zero bits (`VPLZCNTQ`).
    fn u64_leading_zeros(self, value: Self::U64) -> Self::U64;
}

/// Frontier AArch64 baseline profile: NEON + SHA-256 + AES/PMULL + CRC32.
///
/// Covers Apple Silicon laptops/desktops and AWS Graviton 2/3 servers.
pub trait Neon: Simd {
    /// Four SHA-256 rounds producing the updated `abcd` state (`SHA256H`).
    fn sha256_h(self, abcd: Self::U32x4, efgh: Self::U32x4, wk: Self::U32x4) -> Self::U32x4;

    /// Four SHA-256 rounds producing the updated `efgh` state (`SHA256H2`).
    fn sha256_h2(self, efgh: Self::U32x4, abcd: Self::U32x4, wk: Self::U32x4) -> Self::U32x4;

    /// First step of ARMv8 SHA-256 message schedule update (`SHA256SU0`).
    fn sha256_su0(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Second step of ARMv8 SHA-256 message schedule update (`SHA256SU1`).
    fn sha256_su1(self, a: Self::U32x4, b: Self::U32x4, c: Self::U32x4) -> Self::U32x4;

    /// Converts a dynamic 16-byte vector into a lookup table for [`Simd::u8_table_lookup`].
    fn u8_table(self, table: Self::U8) -> Self::U8Table;

    /// Carry-less multiply of the low 8 bytes of `a` and `b` into 8 `u16` lanes (`PMULL`).
    fn u8_clmul_lo(self, a: Self::U8, b: Self::U8) -> Self::U16;

    /// Carry-less multiply of the high 8 bytes of `a` and `b` into 8 `u16` lanes (`PMULL2`).
    fn u8_clmul_hi(self, a: Self::U8, b: Self::U8) -> Self::U16;

    /// Widening multiply-add of the low four `u16` lanes into `u32` (`UMLAL`).
    fn u16_widen_madd_lo(self, acc: Self::U32, a: Self::U16, b: Self::U16) -> Self::U32;

    /// Widening multiply-add of the high four `u16` lanes into `u32` (`UMLAL2`).
    fn u16_widen_madd_hi(self, acc: Self::U32, a: Self::U16, b: Self::U16) -> Self::U32;

    /// Widening multiply-add of the low two `u32` lanes into `u64` (`UMLAL`).
    fn u32_widen_madd_lo(self, acc: Self::U64, a: Self::U32, b: Self::U32) -> Self::U64;

    /// Widening multiply-add of the high two `u32` lanes into `u64` (`UMLAL2`).
    fn u32_widen_madd_hi(self, acc: Self::U64, a: Self::U32, b: Self::U32) -> Self::U64;

    /// Extracts `[a[1], b[0]]` (`EXT` by 8 bytes).
    fn u64_ext(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// ARMv8 AES single-round encryption: AddRoundKey, SubBytes, ShiftRows (`AESE`).
    fn aes_enc(self, state: Self::U8, round_key: Self::U8) -> Self::U8;

    /// ARMv8 AES MixColumns (`AESMC`).
    fn aes_mix_columns(self, state: Self::U8) -> Self::U8;
}

/// Frontier AArch64 server profile: [`Neon`] plus ARMv8.2 SHA-3/SHA-512 and
/// SVE/SVE2 instructions (such as AWS Graviton 4).
pub trait ArmV9: Neon {
    /// ARMv8.2 SHA-512 round part 1 (`SHA512H`).
    fn sha512_h(self, v: Self::U64, fg: Self::U64, de: Self::U64) -> Self::U64;

    /// ARMv8.2 SHA-512 round part 2 (`SHA512H2`).
    fn sha512_h2(self, t: Self::U64, cd: Self::U64, ab: Self::U64) -> Self::U64;

    /// ARMv8.2 SHA-512 message schedule update 0 (`SHA512SU0`).
    fn sha512_su0(self, a: Self::U64, b: Self::U64) -> Self::U64;

    /// ARMv8.2 SHA-512 message schedule update 1 (`SHA512SU1`).
    fn sha512_su1(self, a: Self::U64, b: Self::U64, c: Self::U64) -> Self::U64;

    /// XOR followed by right rotation by `N & 31` bits on `U32` lanes (SVE2 `XAR`).
    fn u32_xor_rotate_right<const N: u32>(self, a: Self::U32, b: Self::U32) -> Self::U32;

    /// XOR followed by right rotation by `N & 31` bits on `U32x4` lanes (SVE2 `XAR`).
    fn u32x4_xor_rotate_right<const N: u32>(self, a: Self::U32x4, b: Self::U32x4) -> Self::U32x4;

    /// Bit-clear and XOR: `a ^ (b & !c)` (SHA3 `BCAX`).
    fn u64_bcax(self, a: Self::U64, b: Self::U64, c: Self::U64) -> Self::U64;

    /// Lane-wise count of leading zero bits on `u64` lanes (SVE `CLZ`).
    fn u64_leading_zeros(self, value: Self::U64) -> Self::U64;
}

/// A composable SIMD computation that can specialize per frontier profile.
///
/// Only [`Operation::portable`] is required. Profile methods default downward
/// (`arm_v9 -> neon -> portable`, `x86_v4c -> x86_v3c -> portable`), so an
/// algorithm only overrides the targets where specialized instructions pay off.
///
/// Because `S` is a parameter of the trait, an `Operation` can capture and
/// return registers like `S::U32` or `S::U32x4` directly, letting specialized
/// leaves compose cleanly inside generic kernels via [`Simd::execute`].
pub trait Operation<S: Simd>: Sized {
    /// Result produced by executing this operation.
    type Output;

    /// Portable implementation available on every backend (including
    /// [`EmulatedScalar`](crate::EmulatedScalar) and `X86V3`).
    fn portable(self, simd: S) -> Self::Output;

    /// Specialized path for [`X86V3C`] backends. Defaults to [`Operation::portable`].
    #[inline(always)]
    fn x86_v3c(self, simd: S) -> Self::Output
    where
        S: X86V3C,
    {
        self.portable(simd)
    }

    /// Specialized path for [`X86V4C`] backends. Defaults to [`Operation::x86_v3c`].
    #[inline(always)]
    fn x86_v4c(self, simd: S) -> Self::Output
    where
        S: X86V4C,
    {
        self.x86_v3c(simd)
    }

    /// Specialized path for [`Neon`] backends.
    #[inline(always)]
    fn neon(self, simd: S) -> Self::Output
    where
        S: Neon,
    {
        self.portable(simd)
    }

    /// Specialized path for [`ArmV9`] backends. Defaults to [`Operation::neon`].
    #[inline(always)]
    fn arm_v9(self, simd: S) -> Self::Output
    where
        S: ArmV9,
    {
        self.neon(simd)
    }
}

impl<S: Simd, R, F: FnOnce(S) -> R> Operation<S> for F {
    type Output = R;

    #[inline(always)]
    fn portable(self, simd: S) -> R {
        self(simd)
    }
}
