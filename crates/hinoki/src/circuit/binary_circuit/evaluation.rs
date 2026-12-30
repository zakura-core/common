//! Evaluate a circuit's gates on packed bits.
//!
//! The carry chain of a word addition is a run of gates that read the same
//! wires, each moved one bit along from the gate before, and the bits of a
//! word's rotation or sum are derived forms that do the same. A [`Program`]
//! groups them, so that a group is evaluated a word at a time: the wires
//! whose values are settled before the group are read as words, and the
//! remaining dependence of each gate on the outputs of the gates before it
//! is solved as a prefix computation. The program also holds only what
//! evaluation reads, in the order it reads it, which the gate tables do not.

use alloc::{vec, vec::Vec};

use super::{Affine, BinaryCircuit, TemporaryProduct, Wire, word_additions::Addition};

pub(super) const WORD: usize = u64::BITS as usize;

// The operations of a program, each followed by its operands.
/// The index of a word addition.
pub(super) const ADDITION: u32 = 0;
/// A count of consecutive derived forms, then the first form.
pub(super) const DERIVED: u32 = 1;
/// A count of consecutive gates, the derived forms before each with whether
/// the gates have a product in the top bit, the first output and the stride
/// of the outputs. Then the first gate's forms, each with its lags: the
/// derived forms, the linear form and the factors.
pub(super) const GATES: u32 = 2;
/// A count of consecutive derived wires that each hold a temporary product,
/// followed by their linear, left-factor and right-factor forms.
pub(super) const DERIVED_PRODUCT: u32 = 3;
/// A run of consecutive gates where each gate has one temporary product at
/// `temp_idx` among its `derived` preceding derived forms:
/// `[GATES_TEMP, count, derived | (has_product ? FLAG : 0), temp_idx,
///  first_output, output_stride, forms...]`.
/// Each form carries both `out_lags` (bits 0..63 = output lag 1..64) and
/// `temp_lags` (bit 0 = current gate's temp, bits 1..63 = temp lag 1..63).
pub(super) const GATES_TEMP: u32 = 4;
/// A count of consecutive pairs of derived forms (`2 * pairs` derived wires),
/// followed by the even form and the odd form (both without lags).
pub(super) const DERIVED_PAIR: u32 = 5;
/// A count of consecutive pairs of pure affine gates (`2 * pairs` gates) with
/// contiguous outputs starting at `first_output`, followed by the even and odd
/// settled linear forms (both without lags).
pub(super) const GATES_PAIR: u32 = 6;
/// A single derived form without lags or strides (`1 u32` per wire).
pub(super) const SINGLE_DERIVED: u32 = 7;
/// A single derived wire with a temporary product (`1 u32` per wire).
pub(super) const SINGLE_DERIVED_PRODUCT: u32 = 8;
/// A single gate without preceding derived forms (`output | (has_product ? FLAG : 0)`,
/// followed by 1 or 3 compact forms).
pub(super) const SINGLE_GATE: u32 = 9;
/// A specialized 2-bit full-adder carry chain (`DD*DG*`):
/// `[CARRY2, count, first_output | (wrap_b0 ? FLAG : 0),
///  Form(a_e), Form(b_e), Form(a_o), Form(b_o), (CompactForm(b0_at_0))]`.
pub(super) const CARRY2: u32 = 10;

/// The top bit of a form's wire count holds its constant.
pub(super) const FLAG: u32 = 1 << (u32::BITS - 1);

/// The low half of `bits` with a zero after every bit.
#[inline]
pub(crate) fn spread2(bits: u64) -> u64 {
    let mut x = bits & 0xffff_ffff;
    x = (x | (x << 16)) & 0x0000_ffff_0000_ffff;
    x = (x | (x << 8)) & 0x00ff_00ff_00ff_00ff;
    x = (x | (x << 4)) & 0x0f0f_0f0f_0f0f_0f0f;
    x = (x | (x << 2)) & 0x3333_3333_3333_3333;
    (x | (x << 1)) & 0x5555_5555_5555_5555
}

/// Even bit positions `0, 2, ..., 62` compacted into the low 32 bits.
#[inline]
fn compact2(bits: u64) -> u64 {
    let mut x = bits & 0x5555_5555_5555_5555;
    x = (x | (x >> 1)) & 0x3333_3333_3333_3333;
    x = (x | (x >> 2)) & 0x0f0f_0f0f_0f0f_0f0f;
    x = (x | (x >> 4)) & 0x00ff_00ff_00ff_00ff;
    x = (x | (x >> 8)) & 0x0000_ffff_0000_ffff;
    (x | (x >> 16)) & 0xffff_ffff
}

/// The low 21 bits of `bits` placed at positions `0, 3, 6, ..., 60`.
#[inline]
fn spread3(bits: u64) -> u64 {
    let mut x = bits & 0x001f_ffff;
    x = (x | (x << 32)) & 0x001f_0000_0000_ffff;
    x = (x | (x << 16)) & 0x001f_0000_ff00_00ff;
    x = (x | (x << 8)) & 0x100f_00f0_0f00_f00f;
    x = (x | (x << 4)) & 0x10c3_0c30_c30c_30c3;
    (x | (x << 2)) & 0x1249_2492_4924_9249
}

/// Bit positions `0, 3, 6, ..., 60` compacted into the low 21 bits.
#[inline]
fn compact3(bits: u64) -> u64 {
    let mut x = bits & 0x1249_2492_4924_9249;
    x = (x | (x >> 2)) & 0x10c3_0c30_c30c_30c3;
    x = (x | (x >> 4)) & 0x100f_00f0_0f00_f00f;
    x = (x | (x >> 8)) & 0x001f_0000_ff00_00ff;
    x = (x | (x >> 16)) & 0x001f_0000_0000_ffff;
    (x | (x >> 32)) & 0x001f_ffff
}

/// Bit positions `0, 4, 8, ..., 60` compacted into the low 16 bits.
#[inline]
fn compact4(bits: u64) -> u64 {
    let mut x = bits & 0x1111_1111_1111_1111;
    x = (x | (x >> 3)) & 0x0303_0303_0303_0303;
    x = (x | (x >> 6)) & 0x000f_000f_000f_000f;
    x = (x | (x >> 12)) & 0x0000_00ff_0000_00ff;
    (x | (x >> 24)) & 0xffff
}

/// The low `len` bits of a word, for at most a whole word.
#[inline(always)]
fn low(len: usize) -> u64 {
    if len == 0 {
        0
    } else if len >= WORD {
        u64::MAX
    } else {
        u64::MAX >> (WORD - len)
    }
}

/// The low `len` bits of a word, for `1 <= len <= WORD`.
#[inline(always)]
fn low_nonzero(len: usize) -> u64 {
    debug_assert!((1..=WORD).contains(&len));
    u64::MAX >> (WORD - len)
}

/// Every bit of a word set to `bit`.
fn all(bit: bool) -> u64 {
    u64::from(bit).wrapping_neg()
}

/// The signed distance from one table index to another.
pub(super) fn distance(from: u32, to: u32) -> i64 {
    i64::from(to) - i64::from(from)
}

/// Bits packed into words, lowest bit first.
#[derive(Clone, Debug)]
pub(crate) struct Bits(Vec<u64>);

impl Bits {
    pub(crate) fn new(len: usize) -> Self {
        // A spare word lets a window read the word after its first.
        Self(vec![0; len.div_ceil(WORD) + 1])
    }

    /// Make room for `len` bits, which keep whatever values they have.
    #[cfg(feature = "std")]
    pub(super) fn reserve(&mut self, len: usize) {
        let words = len.div_ceil(WORD) + 1;
        if self.0.len() < words {
            self.0.resize(words, 0);
        }
    }

    /// Replace the `len` bits from `at` by those of `from` from `start`.
    pub(crate) fn copy(&mut self, at: usize, from: &Self, start: usize, len: usize) {
        for done in (0..len).step_by(WORD) {
            let count = (len - done).min(WORD);
            self.write(at + done, count, from.window(start + done, count));
        }
    }

    /// Replace the bits from `at` by `values`.
    pub(crate) fn load(&mut self, at: usize, values: &[bool]) {
        for (i, values) in values.chunks(WORD).enumerate() {
            let (bytes, tail) = values.as_chunks::<8>();
            let mut word = 0;
            for (byte, lanes) in bytes.iter().enumerate() {
                // Multiplying moves the low bit of each lane into the top
                // byte, lowest lane first.
                let lanes = u64::from_le_bytes(lanes.map(u8::from));
                word |= (lanes.wrapping_mul(0x0102_0408_1020_4080) >> 56) << (byte * 8);
            }
            for (bit, &value) in tail.iter().enumerate() {
                word |= u64::from(value) << (bytes.len() * 8 + bit);
            }
            self.write(at + i * WORD, values.len(), word);
        }
    }

    /// Copy the bits from `at` to `values`, one to a `bool`.
    pub(crate) fn store(&self, at: usize, values: &mut [bool]) {
        self.store_words(at, values, false);
    }

    /// Copy the bits from `at` to `values`, which are all `false`. A block's
    /// slots mostly are when its evaluation starts, and a word of them
    /// without a bit set stays as it is.
    pub(crate) fn store_over_zeros(&self, at: usize, values: &mut [bool]) {
        self.store_words(at, values, true);
    }

    fn store_words(&self, at: usize, values: &mut [bool], zeros: bool) {
        for (i, values) in values.chunks_mut(WORD).enumerate() {
            let word = self.window(at + i * WORD, values.len());
            if zeros && word == 0 {
                continue;
            }
            let (bytes, tail) = values.as_chunks_mut::<8>();
            for (lanes, byte) in bytes.iter_mut().zip(word.to_le_bytes()) {
                *lanes = unpack_byte(byte);
            }
            let rest = bytes.len() * 8;
            for (bit, value) in tail.iter_mut().enumerate() {
                *value = word >> (rest + bit) & 1 != 0;
            }
        }
    }

    #[inline]
    pub(crate) fn get(&self, at: usize) -> bool {
        self.0[at / WORD] >> (at % WORD) & 1 != 0
    }

    #[inline]
    pub(crate) fn set(&mut self, at: usize, value: bool) {
        let word = &mut self.0[at / WORD];
        *word = *word & !(1 << (at % WORD)) | u64::from(value) << (at % WORD);
    }

    /// The `len` bits from `at`, for at most a word.
    #[inline]
    pub(crate) fn window(&self, at: usize, len: usize) -> u64 {
        let shift = at % WORD;
        let above = self.0[at / WORD + 1] << 1 << (WORD - 1 - shift);
        (self.0[at / WORD] >> shift | above) & low(len)
    }

    /// Replace the `len` bits from `at` by the low bits of `value`, which has
    /// no others.
    #[inline]
    pub(crate) fn write(&mut self, at: usize, len: usize, value: u64) {
        let shift = at % WORD;
        let word = &mut self.0[at / WORD];
        *word = *word & !(low(len) << shift) | value << shift;
        if shift + len > WORD {
            let word = &mut self.0[at / WORD + 1];
            *word = *word & !(low(len) >> (WORD - shift)) | value >> (WORD - shift);
        }
    }

    /// The `len` bits from `at`, for `1 <= len <= WORD`.
    #[inline(always)]
    fn window_nonzero(&self, at: usize, len: usize) -> u64 {
        let shift = at % WORD;
        let idx = at / WORD;
        let above = self.0[idx + 1] << 1 << (WORD - 1 - shift);
        (self.0[idx] >> shift | above) & low_nonzero(len)
    }

    /// The bits that `count` consecutive members of a group read through a
    /// wire: the first reads `at` and each next one `by` further. At most a
    /// word.
    #[inline]
    fn gather(&self, at: usize, by: isize, count: usize) -> u64 {
        if count == 0 {
            return 0;
        }
        match by {
            1 => self.window_nonzero(at, count),
            3 => {
                let c0 = count.min(21);
                let mut res = compact3(self.window_nonzero(at, 3 * c0 - 2));
                if count > 21 {
                    let c1 = (count - 21).min(21);
                    res |= compact3(self.window_nonzero(at + 63, 3 * c1 - 2)) << 21;
                    if count > 42 {
                        let c2 = (count - 42).min(21);
                        res |= compact3(self.window_nonzero(at + 126, 3 * c2 - 2)) << 42;
                        if count == 64 {
                            res |= u64::from(self.get(at + 189)) << 63;
                        }
                    }
                }
                res
            }
            2 => {
                let lo_n = count.min(32);
                let mut res = compact2(self.window_nonzero(at, 2 * lo_n - 1));
                if count > 32 {
                    let hi_n = count - 32;
                    res |= compact2(self.window_nonzero(at + 64, 2 * hi_n - 1)) << 32;
                }
                res
            }
            0 => all(self.get(at)) & low_nonzero(count),
            -1 => self.window_nonzero(at + 1 - count, count).reverse_bits() >> (WORD - count),
            6 => {
                let mut res = 0u64;
                let mut done = 0usize;
                while done < count {
                    let n = (count - done).min(11);
                    res |=
                        compact2(compact3(self.window_nonzero(at + done * 6, 6 * n - 5))) << done;
                    done += 11;
                }
                res
            }
            4 => {
                let mut res = 0u64;
                let mut done = 0usize;
                while done < count {
                    let n = (count - done).min(16);
                    res |= compact4(self.window_nonzero(at + done * 4, 4 * n - 3)) << done;
                    done += 16;
                }
                res
            }
            -2 | -3 | -4 | -6 => {
                let step = -by;
                let start = at - (count - 1) * (step as usize);
                self.gather(start, step, count).reverse_bits() >> (WORD - count)
            }
            _ => (0..count).fold(0, |word, member| {
                let at = at.wrapping_add_signed(by * member as isize);
                word | u64::from(self.get(at)) << member
            }),
        }
    }

    /// The first `len` bits, one to a `bool`.
    pub(crate) fn unpack(&self, len: usize) -> Vec<bool> {
        let mut bits = Vec::with_capacity(len.next_multiple_of(WORD));
        for &word in &self.0[..len.div_ceil(WORD)] {
            for byte in word.to_le_bytes() {
                bits.extend(unpack_byte(byte));
            }
        }
        bits.truncate(len);
        bits
    }
}

/// The bits of a byte, lowest first.
#[inline]
fn unpack_byte(byte: u8) -> [bool; 8] {
    // Copy the byte to every lane and keep bit i in lane i.
    let copies = u64::from(byte) * 0x0101_0101_0101_0101;
    let lanes = (copies & 0x8040_2010_0804_0201).to_le_bytes();
    lanes.map(|lane| lane != 0)
}

/// A form in a program: the first of a group, whose later members read the
/// same wires, each moved by its stride.
#[derive(Clone, Copy)]
struct Form<'a> {
    constant: bool,
    // The earlier outputs of a run that the form reads: bit `i` is set for
    // the output of the gate `i + 1` before.
    lags: u64,
    // For `GATES_TEMP`: bit 0 is set for the current gate's temporary product,
    // and bit `i` (`1..64`) is set for the temporary product `i` gates before.
    temp_lags: u64,
    // For each wire, where the first member reads it and its stride.
    wires: &'a [u32],
}

impl<'a> Form<'a> {
    const EMPTY: Self = Self {
        constant: false,
        lags: 0,
        temp_lags: 0,
        wires: &[],
    };

    /// Read a form at `*at`, which moves past it. `lag_words` is 0 (none),
    /// 1 (`lags`), or 2 (`lags` and `temp_lags`).
    #[inline]
    fn read(code: &'a [u32], at: &mut usize, lag_words: usize) -> Self {
        let head = code[*at];
        *at += 1;
        let mut lags = 0;
        let mut temp_lags = 0;
        if lag_words >= 1 {
            lags = u64::from(code[*at]) | u64::from(code[*at + 1]) << u32::BITS;
            *at += 2;
        }
        if lag_words >= 2 {
            temp_lags = u64::from(code[*at]) | u64::from(code[*at + 1]) << u32::BITS;
            *at += 2;
        }
        let wires = &code[*at..*at + 2 * (head & !FLAG) as usize];
        *at += wires.len();
        Self {
            constant: head & FLAG != 0,
            lags,
            temp_lags,
            wires,
        }
    }

    /// Evaluate a single-member form (`start == 0, len == 1`).
    #[inline]
    fn bit(&self, bits: &Bits) -> bool {
        let mut sum = self.constant;
        let wires = self.wires.as_chunks::<2>().0;
        for &[at, _] in wires {
            sum ^= bits.get(at as usize);
        }
        sum
    }

    /// Evaluate a form at step `-1` (`at - by` for each wire).
    #[inline]
    fn bit_at_neg1(&self, bits: &Bits) -> bool {
        let mut sum = self.constant;
        let wires = self.wires.as_chunks::<2>().0;
        for &[at, by] in wires {
            let pos = (at as usize).wrapping_add_signed((by as i32 as isize).wrapping_neg());
            sum ^= bits.get(pos);
        }
        sum
    }

    /// The sum of the settled wires for `len` members from `start`, a
    /// member to a bit.
    #[inline]
    fn word(&self, bits: &Bits, start: usize, len: usize) -> u64 {
        eval_wires(self.constant, self.wires, bits, start, len)
    }

    /// If `self`'s settled wires start with `prefix`'s settled wires, return
    /// `(self.constant ^ prefix.constant, tail_wires)`.
    #[inline]
    fn tail_after(&self, prefix: &Self) -> Option<(bool, &'a [u32])> {
        self.wires
            .strip_prefix(prefix.wires)
            .map(|tail| (self.constant ^ prefix.constant, tail))
    }

    /// Whether `self`'s settled wires equal `other`'s settled wires shifted
    /// back by one step (`at + by == other.at` with the same `by` and constant).
    #[inline]
    fn is_lag1_of(&self, other: &Self) -> bool {
        if self.constant != other.constant || self.wires.len() != other.wires.len() {
            return false;
        }
        self.wires
            .as_chunks::<2>()
            .0
            .iter()
            .zip(other.wires.as_chunks::<2>().0)
            .all(|(&[at, by], &[at2, by2])| {
                by == by2 && (at as usize).wrapping_add_signed(by as i32 as isize) == at2 as usize
            })
    }

    /// Whether `self` evaluated at step `1` (`at + by`) has the exact same
    /// wires and constant as `other` at step `0` (`other.at`), regardless of
    /// `self`'s stride. Used when `count == 2` across a rotation wraparound.
    #[inline]
    fn step1_equals_step0(&self, other: &Self) -> bool {
        if self.constant != other.constant || self.wires.len() != other.wires.len() {
            return false;
        }
        self.wires
            .as_chunks::<2>()
            .0
            .iter()
            .zip(other.wires.as_chunks::<2>().0)
            .all(|(&[at, by], &[at2, _])| {
                (at as usize).wrapping_add_signed(by as i32 as isize) == at2 as usize
            })
    }
}

#[inline]
fn eval_wires(constant: bool, wires: &[u32], bits: &Bits, start: usize, len: usize) -> u64 {
    let wires = wires.as_chunks::<2>().0;
    let init = all(constant);
    let sum = match wires {
        [] => init,
        &[[at, by]] => {
            let by = by as i32 as isize;
            init ^ bits.gather(
                (at as usize).wrapping_add_signed(by * start as isize),
                by,
                len,
            )
        }
        &[[a0, b0], [a1, b1]] => {
            let b0 = b0 as i32 as isize;
            let b1 = b1 as i32 as isize;
            init ^ bits.gather(
                (a0 as usize).wrapping_add_signed(b0 * start as isize),
                b0,
                len,
            ) ^ bits.gather(
                (a1 as usize).wrapping_add_signed(b1 * start as isize),
                b1,
                len,
            )
        }
        _ => wires.iter().fold(init, |sum, &[at, by]| {
            let by = by as i32 as isize;
            let at = (at as usize).wrapping_add_signed(by * start as isize);
            sum ^ bits.gather(at, by, len)
        }),
    };
    sum & low(len)
}

#[inline(always)]
fn eval_compact_bit(code: &[u32], at: &mut usize, bits: &Bits) -> bool {
    let head = code[*at];
    let n = (head & !FLAG) as usize;
    let start = *at + 1;
    *at = start + n;
    let init = head & FLAG != 0;
    match &code[start..start + n] {
        [] => init,
        &[a] => init ^ bits.get(a as usize),
        &[a, b] => init ^ bits.get(a as usize) ^ bits.get(b as usize),
        &[a, b, c] => init ^ bits.get(a as usize) ^ bits.get(b as usize) ^ bits.get(c as usize),
        slice => {
            let mut sum = init;
            for &wire in slice {
                sum ^= bits.get(wire as usize);
            }
            sum
        }
    }
}

/// If `code[start..]` is a `GATES_TEMP` matching the 2-bit full-adder carry
/// chain (`DD*DG*`), rewrite it in-place into the compact `CARRY2` op.
pub(super) fn try_rewrite_carry2(code: &mut Vec<u32>, start: usize) {
    if code.get(start) != Some(&GATES_TEMP) {
        return;
    }
    let count = code[start + 1];
    let derived = (code[start + 2] & !FLAG) as usize;
    let has_product = code[start + 2] & FLAG != 0;
    let temp_idx = code[start + 3] as usize;
    let first_output = code[start + 4];
    let output_stride = code[start + 5] as i32;
    if derived != 3
        || !has_product
        || temp_idx != 1
        || output_stride != 1
        || first_output == 0
        || first_output & FLAG != 0
    {
        return;
    }
    let mut pos = start + 6;
    let f_b0 = Form::read(code, &mut pos, 2);
    let f_tlin = Form::read(code, &mut pos, 2);
    let f_tleft = Form::read(code, &mut pos, 2);
    let f_tright = Form::read(code, &mut pos, 2);
    let f_b2 = Form::read(code, &mut pos, 2);
    let f_glin = Form::read(code, &mut pos, 2);
    let f_gleft = Form::read(code, &mut pos, 2);
    let f_gright = Form::read(code, &mut pos, 2);
    if f_b0.lags != 0
        || f_b0.temp_lags != 2
        || f_tlin.lags != 0
        || f_tlin.temp_lags != 0
        || f_tleft.lags != 0
        || f_tleft.temp_lags != 0
        || f_tright.lags != 1
        || f_tright.temp_lags != 0
        || f_b2.lags != 1
        || f_b2.temp_lags != 0
        || f_glin.lags != 0
        || f_glin.temp_lags != 0
        || f_gleft.lags != 0
        || f_gleft.temp_lags != 0
        || f_gright.lags != 0
        || f_gright.temp_lags != 1
    {
        return;
    }
    if f_tright.constant != f_tlin.constant
        || f_tright.wires != f_tlin.wires
        || f_b2.constant != f_tleft.constant
        || f_b2.wires != f_tleft.wires
        || f_gright.constant != f_glin.constant
        || f_gright.wires != f_glin.wires
    {
        return;
    }
    let wrap_b0 = if f_b0.is_lag1_of(&f_gleft) {
        false
    } else if count == 2 && f_b0.step1_equals_step0(&f_gleft) {
        true
    } else {
        return;
    };
    let Some((be_const, be_wires)) = f_tleft.tail_after(&f_tlin) else {
        return;
    };
    let Some((bo_const, bo_wires)) = f_gleft.tail_after(&f_glin) else {
        return;
    };
    let mut out = Vec::with_capacity(
        10 + f_tlin.wires.len()
            + be_wires.len()
            + f_glin.wires.len()
            + bo_wires.len()
            + if wrap_b0 { f_b0.wires.len() / 2 + 1 } else { 0 },
    );
    out.extend([CARRY2, count, first_output | if wrap_b0 { FLAG } else { 0 }]);
    for (constant, wires) in [
        (f_tlin.constant, f_tlin.wires),
        (be_const, be_wires),
        (f_glin.constant, f_glin.wires),
        (bo_const, bo_wires),
    ] {
        out.push((wires.len() / 2) as u32 | if constant { FLAG } else { 0 });
        out.extend_from_slice(wires);
    }
    if wrap_b0 {
        let b0_wires = f_b0.wires.as_chunks::<2>().0;
        out.push(b0_wires.len() as u32 | if f_b0.constant { FLAG } else { 0 });
        for &[at, _] in b0_wires {
            out.push(at);
        }
    }
    code.truncate(start);
    code.extend_from_slice(&out);
}

/// What evaluating one gate reads: the derived forms scheduled before it,
/// its temporary products, its linear form and the factors of its product,
/// if it has one.
#[derive(Clone, Copy)]
struct Visit<'a> {
    output: u32,
    // Whether a derivation step starts at this gate, with the forms it adds.
    stepped: bool,
    derived_start: u32,
    derived: &'a [Affine],
    hidden: &'a [TemporaryProduct],
    linear: &'a Affine,
    factors: &'a [Affine],
}

impl Visit<'_> {
    /// Whether the two gates read forms with the same constants and wire kinds,
    /// appending the per-wire strides into `strides`.
    fn strides(&self, circuit: &BinaryCircuit, other: &Self, strides: &mut Vec<i64>) -> bool {
        strides.clear();
        if self.stepped != other.stepped
            || self.derived.len() != other.derived.len()
            || self.hidden.len() != other.hidden.len()
            || self.factors.len() != other.factors.len()
        {
            return false;
        }
        for (a, b) in self.hidden.iter().zip(other.hidden) {
            if a.derived_index - self.derived_start != b.derived_index - other.derived_start {
                return false;
            }
        }
        let mut h = 0;
        for (d, (a, b)) in self.derived.iter().zip(other.derived).enumerate() {
            if !circuit.form_strides(a, b, strides) {
                return false;
            }
            if let Some(pa) = self
                .hidden
                .get(h)
                .filter(|p| (p.derived_index - self.derived_start) as usize == d)
            {
                let pb = &other.hidden[h];
                if !circuit.form_strides(&pa.factors[0], &pb.factors[0], strides)
                    || !circuit.form_strides(&pa.factors[1], &pb.factors[1], strides)
                {
                    return false;
                }
                h += 1;
            }
        }
        if !circuit.form_strides(self.linear, other.linear, strides) {
            return false;
        }
        self.factors
            .iter()
            .zip(other.factors)
            .all(|(a, b)| circuit.form_strides(a, b, strides))
    }
}

/// A circuit's evaluation schedule, with consecutive gates and derived forms
/// that read alike grouped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Program(Vec<u32>);

/// Appends a circuit's schedule to a program, in evaluation order.
struct Compiler<'a> {
    circuit: &'a BinaryCircuit,
    code: Vec<u32>,
    // The next gate, derived form, derivation step, product, hidden product and addition.
    gate: usize,
    derived: usize,
    step: usize,
    product: usize,
    hidden: usize,
    addition: usize,
}

/// A wire that keeps its distance to each member of a group: its kind, zero
/// for a witness bit and one for a derived value, where the first member
/// reads it and how far the next member's read is from there.
type Moving = (usize, usize, i64);

impl BinaryCircuit {
    /// Append the per-wire strides from `a` to `b` into `out`, if they have
    /// the same constant, length, and wire kind at each position.
    fn form_strides(&self, a: &Affine, b: &Affine, out: &mut Vec<i64>) -> bool {
        if a.constant() != b.constant() {
            return false;
        }
        let wa = self.wires(a);
        let wb = self.wires(b);
        if wa.len() != wb.len() {
            return false;
        }
        let start = out.len();
        if a.span == b.span {
            let d0 = distance(a.bases[0], b.bases[0]);
            let d1 = distance(a.bases[1], b.bases[1]);
            for w in wa {
                out.push(match w {
                    Wire::Witness(_) => d0,
                    Wire::Derived(_) => d1,
                });
            }
            return true;
        }
        for (x, y) in wa.zip(wb) {
            match (x, y) {
                (Wire::Witness(i), Wire::Witness(j)) | (Wire::Derived(i), Wire::Derived(j)) => {
                    out.push(distance(i, j));
                }
                _ => {
                    out.truncate(start);
                    return false;
                }
            }
        }
        true
    }

    /// The wires of `form`, as the first member of its group reads them,
    /// with per-wire strides from `by`.
    fn moving_per_wire<'a>(
        &'a self,
        form: &'a Affine,
        by: &'a [i64],
    ) -> impl Iterator<Item = Moving> + 'a {
        self.wires(form)
            .zip(by)
            .map(move |(wire, &stride)| match wire {
                Wire::Witness(index) => (0, index as usize, stride),
                Wire::Derived(index) => (1, self.bits + index as usize, stride),
            })
    }
}

impl Compiler<'_> {
    /// One past the last bit with a value: every form reads below it.
    fn frontier(&self) -> usize {
        self.circuit.bits + self.derived
    }

    /// Append the additions scheduled before the next gate, or all that
    /// remain after the last.
    fn additions(&mut self) {
        let circuit = self.circuit;
        while let Some(add) = circuit.additions.get(self.addition)
            && (add.before_gate == self.gate || self.gate == circuit.gates.len())
        {
            self.code.extend([ADDITION, self.addition as u32]);
            self.addition += 1;
        }
    }

    /// The derivation step that starts at the next gate, as the index after
    /// its last form, and the gate's product.
    fn scheduled(&self) -> (Option<usize>, Option<usize>) {
        let circuit = self.circuit;
        let through = circuit
            .derivation_steps
            .get(self.step)
            .filter(|&&(first, _)| first as usize == self.gate)
            .map(|&(_, last)| last as usize + 1);
        let has_product = circuit.products.get(self.product) == Some(&(self.gate as u32));
        (through, has_product.then_some(self.product))
    }

    /// The number of gates from the next that read compatible forms, each
    /// moved by a constant per-wire stride from the gate before, along with
    /// those strides (when `len >= 2`).
    fn run_len(&self, by: &mut Vec<i64>, next_by: &mut Vec<i64>) -> usize {
        let circuit = self.circuit;
        let (mut derived, mut step, mut product, mut hidden) =
            (self.derived, self.step, self.product, self.hidden);
        let mut visit = |gate: usize| {
            let stepped = circuit
                .derivation_steps
                .get(step)
                .filter(|&&(first, _)| first as usize == gate);
            let through = stepped.map_or(derived, |&(_, last)| last as usize + 1);
            let hidden_start = hidden;
            while circuit
                .hidden
                .get(hidden)
                .is_some_and(|p| (p.derived_index as usize) < through)
            {
                hidden += 1;
            }
            let has_product = circuit.products.get(product) == Some(&(gate as u32));
            let visit = Visit {
                output: circuit.gates[gate].output,
                stepped: stepped.is_some(),
                derived_start: derived as u32,
                derived: &circuit.derived[derived..through],
                hidden: &circuit.hidden[hidden_start..hidden],
                linear: &circuit.gates[gate].linear,
                factors: if has_product {
                    &circuit.product_factors[product]
                } else {
                    &[]
                },
            };
            derived = through;
            step += usize::from(stepped.is_some());
            product += usize::from(has_product);
            visit
        };
        let mut last = visit(self.gate);
        let mut apart = 0;
        let mut len = 1;
        by.clear();
        while self.gate + len < circuit.gates.len() && len < u32::MAX as usize {
            let gate = self.gate + len;
            // An addition writes its outputs between two gates.
            if circuit
                .additions
                .get(self.addition)
                .is_some_and(|add| add.before_gate == gate)
            {
                break;
            }
            let next = visit(gate);
            let output = distance(last.output, next.output);
            if !last.strides(circuit, &next, next_by)
                || (len > 1 && (output != apart || *next_by != *by))
            {
                break;
            }
            if len == 1 {
                core::mem::swap(by, next_by);
                apart = output;
            }
            last = next;
            len += 1;
        }
        len
    }

    /// Append a compact single-bit form (one `u32` per wire, no stride or lags).
    fn compact_form(&mut self, form: &Affine) -> Result<(), &'static str> {
        let head = self.code.len();
        self.code.push(0);
        let mut wires = 0;
        for wire in self.circuit.wires(form) {
            let at = match wire {
                Wire::Witness(index) => index as usize,
                Wire::Derived(index) => self.circuit.bits + index as usize,
            };
            if at >= self.frontier() {
                return Err("binary form reads a value before it is evaluated");
            }
            self.code.push(at as u32);
            wires += 1;
        }
        self.code[head] = wires | if form.constant() { FLAG } else { 0 };
        Ok(())
    }

    /// Append a form that is evaluated alone, with room for lags if `lagged`.
    fn form(&mut self, form: &Affine, lagged: bool) -> Result<(), &'static str> {
        let head = self.code.len();
        self.code.push(0);
        if lagged {
            self.code.extend([0; 2]);
        }
        let mut wires = 0;
        for wire in self.circuit.wires(form) {
            let at = match wire {
                Wire::Witness(index) => index as usize,
                Wire::Derived(index) => self.circuit.bits + index as usize,
            };
            if at >= self.frontier() {
                return Err("binary form reads a value before it is evaluated");
            }
            self.code.extend([at as u32, 0]);
            wires += 1;
        }
        self.code[head] = wires | if form.constant() { FLAG } else { 0 };
        Ok(())
    }

    /// Append the first form of a group of `count`, each member moved by
    /// per-wire strides `by` from the one before, if every member reads settled
    /// wires or, in a run of gates, earlier outputs of the run (and, when
    /// `temps` is `Some`, the run's temporary products).
    fn moving_form(
        &mut self,
        form: &Affine,
        by: &[i64],
        count: usize,
        outputs: Option<(usize, i64)>,
        temps: Option<(usize, usize, bool)>,
    ) -> Option<(u64, u64)> {
        let circuit = self.circuit;
        let last = count as i64 - 1;
        let reach = |at: usize, by: i64| {
            let end = at as i64 + by * last;
            (end.min(at as i64), end.max(at as i64))
        };
        let written = outputs.map(|(first, by)| reach(first, by));
        let head = self.code.len();
        self.code.push(0);
        if outputs.is_some() {
            self.code.extend([0; 2]);
        }
        if temps.is_some() {
            self.code.extend([0; 2]);
        }
        let mut wires = 0;
        let mut lags = 0u64;
        let mut temp_lags = 0u64;
        for (kind, at, by) in circuit.moving_per_wire(form, by) {
            let (low, high) = reach(at, by);
            // No member of the group changes what a settled wire reads: a
            // derived value from before the group, or a witness bit that
            // is not an output of the group.
            let settled = low >= 0
                && if kind == 0 {
                    high < circuit.bits as i64
                        && written.is_none_or(|written| high < written.0 || low > written.1)
                } else {
                    high < self.frontier() as i64
                };
            if settled && let Ok(by) = i32::try_from(by) {
                self.code.extend([at as u32, by as u32]);
                wires += 1;
                continue;
            }
            if kind == 1 {
                let (first_temp, stride, allow_cur) =
                    temps.filter(|&(_, stride, _)| by == stride as i64)?;
                let behind = first_temp.checked_sub(at)?;
                let tlag = behind / stride;
                if tlag >= WORD
                    || tlag * stride != behind
                    || (tlag == 0 && !allow_cur)
                    || (temp_lags >> tlag) & 1 != 0
                {
                    return None;
                }
                temp_lags |= 1 << tlag;
                continue;
            }
            // Otherwise it has to read the output of the gate a fixed
            // number of gates before, at most a word back.
            let (first, apart) = outputs.filter(|&(_, apart)| kind == 0 && by == apart)?;
            let behind = first as i64 - at as i64;
            let lag = if apart == 0 { 0 } else { behind / apart };
            // The slots it reads before the run lie between `at` and the
            // first output, so they are witness bits if `at` is.
            if !(1..=WORD as i64).contains(&lag)
                || at >= circuit.bits
                || lag * apart != behind
                || lags >> (lag - 1) & 1 != 0
            {
                return None;
            }
            lags |= 1 << (lag - 1);
        }
        self.code[head] = wires | if form.constant() { FLAG } else { 0 };
        if outputs.is_some() {
            self.code[head + 1] = lags as u32;
            self.code[head + 2] = (lags >> u32::BITS) as u32;
        }
        if temps.is_some() {
            self.code[head + 3] = temp_lags as u32;
            self.code[head + 4] = (temp_lags >> u32::BITS) as u32;
        }
        Some((lags, temp_lags))
    }

    /// Append a settled form (no lags) for a group of `count` members, checking
    /// that witness wires avoid `written_slots` (inclusive range) and derived
    /// wires are strictly below `frontier`.
    fn settled_form(
        &mut self,
        form: &Affine,
        by: &[i64],
        count: usize,
        written_slots: Option<(i64, i64)>,
    ) -> bool {
        let circuit = self.circuit;
        let last = count as i64 - 1;
        let head = self.code.len();
        self.code.push(0);
        let mut wires = 0;
        for (kind, at, by) in circuit.moving_per_wire(form, by) {
            let end = at as i64 + by * last;
            let (low, high) = (end.min(at as i64), end.max(at as i64));
            let settled = low >= 0
                && if kind == 0 {
                    high < circuit.bits as i64
                        && written_slots.is_none_or(|w| high < w.0 || low > w.1)
                } else {
                    high < self.frontier() as i64
                };
            if settled && let Ok(by) = i32::try_from(by) {
                self.code.extend([at as u32, by as u32]);
                wires += 1;
            } else {
                return false;
            }
        }
        self.code[head] = wires | if form.constant() { FLAG } else { 0 };
        true
    }

    /// Append the derived forms up to `through`, including any temporary
    /// products among them.
    fn derive(&mut self, through: usize) -> Result<(), &'static str> {
        let circuit = self.circuit;
        let mut by = Vec::new();
        let mut next_by = Vec::new();
        let mut by_even = Vec::new();
        let mut by_odd = Vec::new();
        while self.derived < through {
            let at = self.derived;
            if let Some(product) = circuit
                .hidden
                .get(self.hidden)
                .filter(|p| p.derived_index as usize == at)
            {
                self.code.push(SINGLE_DERIVED_PRODUCT);
                self.compact_form(&circuit.derived[at])?;
                self.compact_form(&product.factors[0])?;
                self.compact_form(&product.factors[1])?;
                self.derived += 1;
                self.hidden += 1;
                continue;
            }
            let stop = circuit
                .hidden
                .get(self.hidden)
                .map_or(through, |p| (p.derived_index as usize).min(through));
            let first = &circuit.derived[at];
            // Consecutive forms over the same wire kinds, each moved by a
            // constant per-wire stride from the one before, as the bits of a
            // word are.
            let mut len = 1;
            by.clear();
            if at + 1 < stop && circuit.form_strides(first, &circuit.derived[at + 1], &mut by) {
                len = 2;
                while at + len < stop {
                    next_by.clear();
                    if circuit.form_strides(
                        &circuit.derived[at + len - 1],
                        &circuit.derived[at + len],
                        &mut next_by,
                    ) && next_by == by
                    {
                        len += 1;
                    } else {
                        break;
                    }
                }
            }
            if len <= 2 && at + 3 < stop {
                by_even.clear();
                by_odd.clear();
                if circuit.form_strides(first, &circuit.derived[at + 2], &mut by_even)
                    && circuit.form_strides(
                        &circuit.derived[at + 1],
                        &circuit.derived[at + 3],
                        &mut by_odd,
                    )
                {
                    let mut pairs = 2;
                    while at + 2 * pairs + 1 < stop {
                        next_by.clear();
                        let ok_e = circuit.form_strides(
                            &circuit.derived[at + 2 * pairs - 2],
                            &circuit.derived[at + 2 * pairs],
                            &mut next_by,
                        ) && next_by == by_even;
                        if !ok_e {
                            break;
                        }
                        next_by.clear();
                        let ok_o = circuit.form_strides(
                            &circuit.derived[at + 2 * pairs - 1],
                            &circuit.derived[at + 2 * pairs + 1],
                            &mut next_by,
                        ) && next_by == by_odd;
                        if !ok_o {
                            break;
                        }
                        pairs += 1;
                    }
                    let start = self.code.len();
                    self.code.extend([DERIVED_PAIR, pairs as u32]);
                    if self.settled_form(first, &by_even, pairs, None)
                        && self.settled_form(&circuit.derived[at + 1], &by_odd, pairs, None)
                    {
                        self.derived += 2 * pairs;
                        continue;
                    }
                    self.code.truncate(start);
                }
            }
            let start = self.code.len();
            self.code.extend([DERIVED, len as u32]);
            if len > 1 && self.moving_form(first, &by, len, None, None).is_some() {
                self.derived += len;
                continue;
            }
            // A form of the group reads another: append them one by one.
            self.code.truncate(start);
            for form in &circuit.derived[at..at + len] {
                self.code.push(SINGLE_DERIVED);
                self.compact_form(form)?;
                self.derived += 1;
            }
        }
        Ok(())
    }

    /// Try to emit a `GATES_PAIR` run of pure affine gates (no derived steps,
    /// no products, no additions) with contiguous outputs and period-2 strides.
    fn try_gate_pairs(&mut self) -> bool {
        let circuit = self.circuit;
        let g0 = self.gate;
        if g0 + 3 >= circuit.gates.len() {
            return false;
        }
        let plain = |gate: usize| {
            circuit
                .additions
                .get(self.addition)
                .is_none_or(|add| add.before_gate != gate)
                && circuit
                    .derivation_steps
                    .get(self.step)
                    .is_none_or(|&(first, _)| first as usize != gate)
                && circuit.products.get(self.product) != Some(&(gate as u32))
        };
        let first_output = circuit.gates[g0].output as usize;
        for k in 0..4 {
            if !plain(g0 + k) || circuit.gates[g0 + k].output as usize != first_output + k {
                return false;
            }
        }
        let mut by_e = Vec::new();
        let mut by_o = Vec::new();
        if !circuit.form_strides(
            &circuit.gates[g0].linear,
            &circuit.gates[g0 + 2].linear,
            &mut by_e,
        ) || !circuit.form_strides(
            &circuit.gates[g0 + 1].linear,
            &circuit.gates[g0 + 3].linear,
            &mut by_o,
        ) {
            return false;
        }
        let mut next_by = Vec::new();
        let mut pairs = 2;
        while g0 + 2 * pairs + 1 < circuit.gates.len() {
            let ge = g0 + 2 * pairs;
            let go = ge + 1;
            if !plain(ge)
                || !plain(go)
                || circuit.gates[ge].output as usize != first_output + 2 * pairs
                || circuit.gates[go].output as usize != first_output + 2 * pairs + 1
            {
                break;
            }
            next_by.clear();
            if !circuit.form_strides(
                &circuit.gates[ge - 2].linear,
                &circuit.gates[ge].linear,
                &mut next_by,
            ) || next_by != by_e
            {
                break;
            }
            next_by.clear();
            if !circuit.form_strides(
                &circuit.gates[go - 2].linear,
                &circuit.gates[go].linear,
                &mut next_by,
            ) || next_by != by_o
            {
                break;
            }
            pairs += 1;
        }
        let last_output = first_output + 2 * pairs - 1;
        if last_output >= circuit.bits {
            return false;
        }
        let written = Some((first_output as i64, last_output as i64));
        let start = self.code.len();
        self.code
            .extend([GATES_PAIR, pairs as u32, first_output as u32]);
        if self.settled_form(&circuit.gates[g0].linear, &by_e, pairs, written)
            && self.settled_form(&circuit.gates[g0 + 1].linear, &by_o, pairs, written)
        {
            self.gate += 2 * pairs;
            return true;
        }
        self.code.truncate(start);
        false
    }

    /// Append the next gate, after the additions and the derived forms
    /// scheduled before it.
    fn single(&mut self) -> Result<(), &'static str> {
        let circuit = self.circuit;
        self.additions();
        let (through, product) = self.scheduled();
        if let Some(through) = through {
            self.derive(through)?;
            self.step += 1;
        }
        let gate = &circuit.gates[self.gate];
        if gate.output as usize >= self.frontier() {
            return Err("binary gate output outside the evaluated bits");
        }
        let flag = if product.is_some() { FLAG } else { 0 };
        if gate.output & FLAG == 0 {
            self.code.extend([SINGLE_GATE, gate.output | flag]);
            self.compact_form(&gate.linear)?;
            if let Some(product) = product {
                let [left, right] = &circuit.product_factors[product];
                self.compact_form(left)?;
                self.compact_form(right)?;
                self.product += 1;
            }
        } else {
            self.code.extend([GATES, 1, flag, gate.output, 0]);
            self.form(&gate.linear, true)?;
            if let Some(product) = product {
                let [left, right] = &circuit.product_factors[product];
                self.form(left, true)?;
                self.form(right, true)?;
                self.product += 1;
            }
        }
        self.gate += 1;
        Ok(())
    }

    /// Append the next `count` gates, which form a run with per-wire strides
    /// `by`, as one group. Returns `false`, with nothing appended, if the run
    /// needs its gates evaluated one by one.
    fn run(&mut self, count: usize, by: &[i64]) -> bool {
        let circuit = self.circuit;
        let (through, product) = self.scheduled();
        let stepped = through.is_some();
        let through = through.unwrap_or(self.derived);
        let derived = through - self.derived;
        let mut hidden_end = self.hidden;
        while circuit
            .hidden
            .get(hidden_end)
            .is_some_and(|p| (p.derived_index as usize) < through)
        {
            hidden_end += 1;
        }
        let hidden_per_gate = hidden_end - self.hidden;
        if hidden_per_gate > 1 {
            return false;
        }
        let gate = &circuit.gates[self.gate];
        let after = &circuit.gates[self.gate + 1];
        let first_output = gate.output as usize;
        let apart = distance(gate.output, after.output);
        let last_output = first_output as i64 + apart * (count as i64 - 1);
        let (Ok(output_stride), Ok(forms)) = (i32::try_from(apart), u32::try_from(derived)) else {
            return false;
        };
        // Every output is a witness bit: the first and the last bound the rest.
        let within = |at: i64| (0..circuit.bits as i64).contains(&at);
        if !within(first_output as i64) || !within(last_output) || forms & FLAG != 0 {
            return false;
        }
        let flag = if product.is_some() { FLAG } else { 0 };
        let start = self.code.len();
        let outputs = Some((first_output, apart));
        let mut pos = 0;
        let mut next_by = |form: &Affine| {
            let len = circuit.wires(form).len();
            let slice = &by[pos..pos + len];
            pos += len;
            slice
        };
        let regular = if hidden_per_gate == 0 {
            self.code.extend([
                GATES,
                count as u32,
                forms | flag,
                gate.output,
                output_stride as u32,
            ]);
            let mut regular = circuit.derived[self.derived..through].iter().all(|first| {
                let form_by = next_by(first);
                self.moving_form(first, form_by, count, outputs, None)
                    .is_some()
            });
            // The gate's own forms may only read the output of the gate before.
            let mut own = |first: &Affine| {
                let form_by = next_by(first);
                self.moving_form(first, form_by, count, outputs, None)
                    .is_some_and(|(lags, _)| lags <= 1)
            };
            regular = regular && own(&gate.linear);
            if let Some(product) = product {
                let first = &circuit.product_factors[product];
                regular = regular && own(&first[0]) && own(&first[1]);
            }
            regular
        } else {
            let temp_first = &circuit.hidden[self.hidden];
            let temp_idx = temp_first.derived_index as usize - self.derived;
            let first_temp = self.frontier() + temp_idx;
            self.code.extend([
                GATES_TEMP,
                count as u32,
                forms | flag,
                temp_idx as u32,
                gate.output,
                output_stride as u32,
            ]);
            let mut regular = true;
            for (d, first) in circuit.derived[self.derived..through].iter().enumerate() {
                if d == temp_idx {
                    let temps = Some((first_temp, derived, false));
                    let mut tform = |a: &Affine| {
                        let form_by = next_by(a);
                        self.moving_form(a, form_by, count, outputs, temps)
                            .is_some_and(|(lags, tlags)| lags <= 1 && tlags == 0)
                    };
                    regular = regular
                        && tform(first)
                        && tform(&temp_first.factors[0])
                        && tform(&temp_first.factors[1]);
                } else {
                    let form_by = next_by(first);
                    let temps = Some((first_temp, derived, d > temp_idx));
                    regular = regular
                        && self
                            .moving_form(first, form_by, count, outputs, temps)
                            .is_some();
                }
                if !regular {
                    break;
                }
            }
            let temps = Some((first_temp, derived, true));
            let mut own = |first: &Affine| {
                let form_by = next_by(first);
                self.moving_form(first, form_by, count, outputs, temps)
                    .is_some_and(|(lags, tlags)| lags <= 1 && tlags <= 1)
            };
            regular = regular && own(&gate.linear);
            if let Some(product) = product {
                let first = &circuit.product_factors[product];
                regular = regular && own(&first[0]) && own(&first[1]);
            }
            regular
        };
        if !regular {
            self.code.truncate(start);
            return false;
        }
        if hidden_per_gate == 1 {
            try_rewrite_carry2(&mut self.code, start);
        }
        // Every gate of a run has a derivation step, or none has, and
        // likewise for a product.
        self.derived += count * derived;
        self.step += if stepped { count } else { 0 };
        self.product += if product.is_some() { count } else { 0 };
        self.hidden += count * hidden_per_gate;
        self.gate += count;
        true
    }
}

impl Program {
    /// A program from its operations, which are those that [`Self::new`]
    /// appends for a circuit.
    pub(super) fn of_operations(code: Vec<u32>) -> Self {
        Self(code)
    }

    pub(super) fn new(circuit: &BinaryCircuit) -> Result<Self, &'static str> {
        // A program addresses a witness bit or a derived value in a word.
        circuit
            .bits
            .checked_add(circuit.derived.len())
            .filter(|&capacity| u32::try_from(capacity).is_ok())
            .ok_or("binary witness too large")?;
        if u32::try_from(circuit.additions.len()).is_err() {
            return Err("binary witness too large");
        }
        let mut compiler = Compiler {
            circuit,
            code: Vec::new(),
            gate: 0,
            derived: 0,
            step: 0,
            product: 0,
            hidden: 0,
            addition: 0,
        };
        let mut by = Vec::new();
        let mut next_by = Vec::new();
        while compiler.gate < circuit.gates.len() {
            compiler.additions();
            let count = compiler.run_len(&mut by, &mut next_by);
            if count <= 2 && compiler.try_gate_pairs() {
                continue;
            }
            if count < 2 || !compiler.run(count, &by) {
                for _ in 0..count {
                    compiler.single()?;
                }
            }
        }
        compiler.additions();
        compiler.code.shrink_to_fit();
        Ok(Self(compiler.code))
    }

    /// Evaluate the gates of `circuit`, which the program was made from, as
    /// `BinaryCircuit::evaluate_recording_products` does.
    pub(super) fn evaluate(
        &self,
        circuit: &BinaryCircuit,
        values: &[bool],
        record: impl FnMut([bool; 2]),
    ) -> Result<Vec<bool>, &'static str> {
        if values.len() != circuit.inputs.len() {
            return Err("binary input length mismatch");
        }
        let mut bits = Bits::new(circuit.bits + circuit.derived.len());
        for (&slot, &value) in circuit.inputs.iter().zip(values) {
            bits.set(slot as usize, value);
        }
        self.run(&circuit.additions, circuit.bits, &mut bits, record);
        Ok(bits.unpack(circuit.bits))
    }

    /// Run the program on `bits`: the `slots` witness bits of the circuit it
    /// was made from, with the inputs set, and then room for its derived
    /// values. Every other witness bit and every derived value is written.
    pub(super) fn run(
        &self,
        additions: &[Addition],
        slots: usize,
        bits: &mut Bits,
        mut record: impl FnMut([bool; 2]),
    ) {
        self.run_words(additions, slots, bits, |temporary, left, right, len| {
            debug_assert!(!temporary);
            for gate in 0..len {
                record([left >> gate & 1 != 0, right >> gate & 1 != 0]);
            }
        });
    }

    /// Run the program on `bits`, delivering up to 64 product pairs at a time
    /// to `record(temporary, left, right, len)`, where `temporary` is `false`
    /// for gate products and `true` for temporary products.
    pub(super) fn run_words(
        &self,
        additions: &[Addition],
        slots: usize,
        bits: &mut Bits,
        mut record: impl FnMut(bool, u64, u64, usize),
    ) {
        #[inline]
        fn write_derived_3(bits: &mut Bits, at: usize, len: usize, w0: u64, w1: u64, w2: u64) {
            let c0 = len.min(21);
            bits.write(
                at,
                3 * c0,
                spread3(w0) | (spread3(w1) << 1) | (spread3(w2) << 2),
            );
            if len > 21 {
                let c1 = (len - 21).min(21);
                bits.write(
                    at + 63,
                    3 * c1,
                    spread3(w0 >> 21) | (spread3(w1 >> 21) << 1) | (spread3(w2 >> 21) << 2),
                );
                if len > 42 {
                    let c2 = (len - 42).min(21);
                    bits.write(
                        at + 126,
                        3 * c2,
                        spread3(w0 >> 42) | (spread3(w1 >> 42) << 1) | (spread3(w2 >> 42) << 2),
                    );
                    if len == 64 {
                        bits.write(
                            at + 189,
                            3,
                            (w0 >> 63) | ((w1 >> 63) << 1) | ((w2 >> 63) << 2),
                        );
                    }
                }
            }
        }

        #[inline]
        fn write_derived_words(
            bits: &mut Bits,
            frontier: usize,
            start: usize,
            len: usize,
            derived: usize,
            words: &[u64],
        ) {
            match derived {
                0 => {}
                1 => bits.write(frontier + start, len, words[0]),
                2 => {
                    let at = frontier + start * 2;
                    let w0 = words[0];
                    let w1 = words[1];
                    let lo = len.min(32);
                    bits.write(at, 2 * lo, spread2(w0) | (spread2(w1) << 1));
                    if len > 32 {
                        let hi = len - 32;
                        bits.write(
                            at + 64,
                            2 * hi,
                            spread2(w0 >> 32) | (spread2(w1 >> 32) << 1),
                        );
                    }
                }
                3 => write_derived_3(
                    bits,
                    frontier + start * 3,
                    len,
                    words[0],
                    words[1],
                    words[2],
                ),
                _ => {
                    for gate in 0..len {
                        for (form, word) in words.iter().enumerate() {
                            let at = frontier + (start + gate) * derived + form;
                            bits.set(at, word >> gate & 1 != 0);
                        }
                    }
                }
            }
        }

        let code = self.0.as_slice();
        // Where the next derived value goes.
        let mut frontier = slots;
        let mut forms_heap = Vec::new();
        let mut words_heap = Vec::new();
        let mut at = 0;
        while at < code.len() {
            let operation = code[at];
            at += 1;
            match operation {
                ADDITION => {
                    additions[code[at] as usize].evaluate_packed(bits, slots);
                    at += 1;
                }
                DERIVED => {
                    let count = code[at] as usize;
                    at += 1;
                    let form = Form::read(code, &mut at, 0);
                    if count == 1 {
                        bits.set(frontier, form.bit(bits));
                    } else {
                        for start in (0..count).step_by(WORD) {
                            let len = (count - start).min(WORD);
                            bits.write(frontier + start, len, form.word(bits, start, len));
                        }
                    }
                    frontier += count;
                }
                DERIVED_PRODUCT => {
                    let count = code[at] as usize;
                    at += 1;
                    let linear = Form::read(code, &mut at, 0);
                    let left_form = Form::read(code, &mut at, 0);
                    let right_form = Form::read(code, &mut at, 0);
                    if count == 1 {
                        let l = left_form.bit(bits);
                        let r = right_form.bit(bits);
                        record(true, u64::from(l), u64::from(r), 1);
                        bits.set(frontier, linear.bit(bits) ^ (l & r));
                    } else {
                        for start in (0..count).step_by(WORD) {
                            let len = (count - start).min(WORD);
                            let l = left_form.word(bits, start, len);
                            let r = right_form.word(bits, start, len);
                            record(true, l, r, len);
                            let v = linear.word(bits, start, len) ^ (l & r);
                            bits.write(frontier + start, len, v);
                        }
                    }
                    frontier += count;
                }
                DERIVED_PAIR => {
                    let pairs = code[at] as usize;
                    at += 1;
                    let even = Form::read(code, &mut at, 0);
                    let odd = Form::read(code, &mut at, 0);
                    for start in (0..pairs).step_by(WORD) {
                        let len = (pairs - start).min(WORD);
                        let e = even.word(bits, start, len);
                        let o = odd.word(bits, start, len);
                        let dst = frontier + start * 2;
                        let lo = len.min(32);
                        bits.write(dst, 2 * lo, spread2(e) | (spread2(o) << 1));
                        if len > 32 {
                            let hi = len - 32;
                            bits.write(
                                dst + 64,
                                2 * hi,
                                spread2(e >> 32) | (spread2(o >> 32) << 1),
                            );
                        }
                    }
                    frontier += 2 * pairs;
                }
                GATES_PAIR => {
                    let pairs = code[at] as usize;
                    let first_output = code[at + 1] as usize;
                    at += 2;
                    let even = Form::read(code, &mut at, 0);
                    let odd = Form::read(code, &mut at, 0);
                    for start in (0..pairs).step_by(WORD) {
                        let len = (pairs - start).min(WORD);
                        let e = even.word(bits, start, len);
                        let o = odd.word(bits, start, len);
                        let dst = first_output + start * 2;
                        let lo = len.min(32);
                        bits.write(dst, 2 * lo, spread2(e) | (spread2(o) << 1));
                        if len > 32 {
                            let hi = len - 32;
                            bits.write(
                                dst + 64,
                                2 * hi,
                                spread2(e >> 32) | (spread2(o >> 32) << 1),
                            );
                        }
                    }
                }
                GATES => {
                    let count = code[at] as usize;
                    let derived = (code[at + 1] & !FLAG) as usize;
                    let has_product = code[at + 1] & FLAG != 0;
                    let first_output = code[at + 2] as usize;
                    let output_stride = code[at + 3] as i32 as isize;
                    at += 4;
                    if count == 1 && derived == 0 {
                        let linear = Form::read(code, &mut at, 1);
                        let mut val = linear.bit(bits);
                        if has_product {
                            let l = Form::read(code, &mut at, 1).bit(bits);
                            let r = Form::read(code, &mut at, 1).bit(bits);
                            record(false, u64::from(l), u64::from(r), 1);
                            val ^= l & r;
                        }
                        bits.set(first_output, val);
                        continue;
                    }
                    let total_forms = derived + if has_product { 3 } else { 1 };
                    let mut forms_inline = [Form::EMPTY; 8];
                    let forms: &[Form<'_>] = if total_forms <= forms_inline.len() {
                        for slot in &mut forms_inline[..total_forms] {
                            *slot = Form::read(code, &mut at, 1);
                        }
                        &forms_inline[..total_forms]
                    } else {
                        forms_heap.clear();
                        for _ in 0..total_forms {
                            forms_heap.push(Form::read(code, &mut at, 1));
                        }
                        &forms_heap
                    };
                    let (before, own) = forms.split_at(derived);
                    let carried: [bool; 3] =
                        core::array::from_fn(|i| own.get(i).is_some_and(|form| form.lags != 0));
                    let left_tail = if has_product {
                        own[1].tail_after(&own[0])
                    } else {
                        None
                    };
                    let right_tail = if has_product {
                        own[2].tail_after(&own[0])
                    } else {
                        None
                    };
                    let read = forms.iter().fold(0, |read, form| read | form.lags);
                    let furthest = WORD - read.leading_zeros() as usize;
                    let mut recent = (0..furthest).fold(0u64, |recent, lag| {
                        let behind = output_stride * (lag as isize + 1);
                        let value = bits.get(first_output.wrapping_add_signed(-behind));
                        recent | u64::from(value) << (WORD - 1 - lag)
                    });
                    let mut words_inline = [0u64; 8];
                    let words: &mut [u64] = if derived <= words_inline.len() {
                        &mut words_inline[..derived]
                    } else {
                        words_heap.resize(derived, 0);
                        &mut words_heap[..derived]
                    };
                    for start in (0..count).step_by(WORD) {
                        let len = (count - start).min(WORD);
                        let mask = low(len);
                        let linear = own[0].word(bits, start, len);
                        let (mut fixed, mut passed) = (linear, all(carried[0]));
                        let mut factors = [0; 2];
                        if has_product {
                            let left = match left_tail {
                                Some((false, &[])) => linear,
                                Some((true, &[])) => linear ^ mask,
                                Some((c, tail)) => linear ^ eval_wires(c, tail, bits, start, len),
                                None => own[1].word(bits, start, len),
                            };
                            let right = match right_tail {
                                Some((false, &[])) => linear,
                                Some((true, &[])) => linear ^ mask,
                                Some((c, tail)) => linear ^ eval_wires(c, tail, bits, start, len),
                                None => own[2].word(bits, start, len),
                            };
                            factors = [left, right];
                            let [left_carried, right_carried] = [all(carried[1]), all(carried[2])];
                            fixed ^= left & right;
                            passed ^= (left & right_carried)
                                ^ (right & left_carried)
                                ^ (left_carried & right_carried);
                        }
                        for (dst, form) in words.iter_mut().zip(before) {
                            *dst = if has_product && let Some((c, &[])) = form.tail_after(&own[1]) {
                                if c { factors[0] ^ mask } else { factors[0] }
                            } else if let Some((c, &[])) = form.tail_after(&own[0]) {
                                if c { linear ^ mask } else { linear }
                            } else {
                                form.word(bits, start, len)
                            };
                        }
                        passed &= mask;
                        if passed != 0 {
                            for reach in [1, 2, 4, 8, 16, 32] {
                                fixed ^= passed & (fixed << reach);
                                passed &= passed << reach | low(reach);
                            }
                        }
                        let previous = all(recent >> (WORD - 1) != 0);
                        let outputs = (fixed ^ (passed & previous)) & mask;
                        let lagged = |lag: usize| {
                            let within = if lag < WORD { outputs << lag } else { 0 };
                            (within | recent >> (WORD - lag)) & mask
                        };
                        if has_product {
                            let previous = lagged(1);
                            let left = factors[0] ^ (previous & all(carried[1]));
                            let right = factors[1] ^ (previous & all(carried[2]));
                            record(false, left, right, len);
                        }
                        for (form, word) in before.iter().zip(words.iter_mut()) {
                            let mut lags = form.lags;
                            while lags != 0 {
                                *word ^= lagged(lags.trailing_zeros() as usize + 1);
                                lags &= lags - 1;
                            }
                        }
                        write_derived_words(bits, frontier, start, len, derived, words);
                        if output_stride == 1 {
                            bits.write(first_output + start, len, outputs);
                        } else {
                            for gate in 0..len {
                                let offset = output_stride * (start + gate) as isize;
                                let at = first_output.wrapping_add_signed(offset);
                                bits.set(at, outputs >> gate & 1 != 0);
                            }
                        }
                        recent = outputs;
                    }
                    frontier += count * derived;
                }
                GATES_TEMP => {
                    let count = code[at] as usize;
                    let derived = (code[at + 1] & !FLAG) as usize;
                    let has_product = code[at + 1] & FLAG != 0;
                    let temp_idx = code[at + 2] as usize;
                    let first_output = code[at + 3] as usize;
                    let output_stride = code[at + 4] as i32 as isize;
                    at += 5;
                    let derived_forms = derived + 2;
                    let total_forms = derived_forms + if has_product { 3 } else { 1 };
                    let mut forms_inline = [Form::EMPTY; 12];
                    let forms: &[Form<'_>] = if total_forms <= forms_inline.len() {
                        for slot in &mut forms_inline[..total_forms] {
                            *slot = Form::read(code, &mut at, 2);
                        }
                        &forms_inline[..total_forms]
                    } else {
                        forms_heap.clear();
                        for _ in 0..total_forms {
                            forms_heap.push(Form::read(code, &mut at, 2));
                        }
                        &forms_heap
                    };
                    let (before_all, own) = forms.split_at(derived_forms);
                    let (before_lo, rest) = before_all.split_at(temp_idx);
                    let (temp_forms, before_hi) = rest.split_at(3);
                    let t_left_tail = temp_forms[1].tail_after(&temp_forms[0]);
                    let t_right_tail = temp_forms[2].tail_after(&temp_forms[0]);
                    let g_left_tail = if has_product {
                        own[1].tail_after(&own[0])
                    } else {
                        None
                    };
                    let g_right_tail = if has_product {
                        own[2].tail_after(&own[0])
                    } else {
                        None
                    };
                    // In `DD*DG*` carry chains, `before_lo[0]` is `g_left` shifted
                    // back by one gate, and `before_hi[0]` equals `t_left`.
                    let before_lo0_lag_gleft =
                        has_product && before_lo.first().is_some_and(|f| f.is_lag1_of(&own[1]));
                    let mut prev_g_left_bit = if before_lo0_lag_gleft {
                        u64::from(before_lo[0].bit(bits))
                    } else {
                        0
                    };
                    let before_hi0_eq_tleft = before_hi
                        .first()
                        .and_then(|f| f.tail_after(&temp_forms[1]))
                        .filter(|(_, tail)| tail.is_empty())
                        .map(|(c, _)| c);
                    let t_carried: [u64; 3] =
                        core::array::from_fn(|i| all(temp_forms[i].lags != 0));
                    let g_out_carried: [u64; 3] = core::array::from_fn(|i| {
                        all(own.get(i).is_some_and(|form| form.lags != 0))
                    });
                    let g_tmp_carried: [u64; 3] = core::array::from_fn(|i| {
                        all(own.get(i).is_some_and(|form| form.temp_lags & 1 != 0))
                    });
                    let read_out = forms.iter().fold(0, |r, form| r | form.lags);
                    let furthest_out = WORD - read_out.leading_zeros() as usize;
                    let mut recent_out = (0..furthest_out).fold(0u64, |recent, lag| {
                        let behind = output_stride * (lag as isize + 1);
                        let value = bits.get(first_output.wrapping_add_signed(-behind));
                        recent | u64::from(value) << (WORD - 1 - lag)
                    });
                    let read_temp = forms.iter().fold(0, |r, form| r | (form.temp_lags >> 1));
                    let furthest_temp = WORD - read_temp.leading_zeros() as usize;
                    let mut recent_temp = (0..furthest_temp).fold(0u64, |recent, lag| {
                        let pos = frontier + temp_idx - (lag + 1) * derived;
                        recent | u64::from(bits.get(pos)) << (WORD - 1 - lag)
                    });
                    let mut words_inline = [0u64; 8];
                    let words: &mut [u64] = if derived <= words_inline.len() {
                        &mut words_inline[..derived]
                    } else {
                        words_heap.resize(derived, 0);
                        &mut words_heap[..derived]
                    };
                    for start in (0..count).step_by(WORD) {
                        let len = (count - start).min(WORD);
                        let mask = low(len);
                        let t_lin = temp_forms[0].word(bits, start, len);
                        let t_left = match t_left_tail {
                            Some((false, &[])) => t_lin,
                            Some((true, &[])) => t_lin ^ mask,
                            Some((c, tail)) => t_lin ^ eval_wires(c, tail, bits, start, len),
                            None => temp_forms[1].word(bits, start, len),
                        };
                        let t_right = match t_right_tail {
                            Some((false, &[])) => t_lin,
                            Some((true, &[])) => t_lin ^ mask,
                            Some((c, tail)) => t_lin ^ eval_wires(c, tail, bits, start, len),
                            None => temp_forms[2].word(bits, start, len),
                        };
                        let t_fixed = t_lin ^ (t_left & t_right);
                        let t_passed = (t_carried[0]
                            ^ (t_left & t_carried[2])
                            ^ (t_right & t_carried[1])
                            ^ (t_carried[1] & t_carried[2]))
                            & mask;
                        let lin_s = own[0].word(bits, start, len);
                        let lin_a = lin_s ^ (g_tmp_carried[0] & t_fixed);
                        let lin_b = g_out_carried[0] ^ (g_tmp_carried[0] & t_passed);
                        let (mut fixed, mut passed) = (lin_a, lin_b);
                        let mut g_factors = [(0u64, 0u64); 2];
                        let mut g_left_s = 0u64;
                        if has_product {
                            let l_s = match g_left_tail {
                                Some((false, &[])) => lin_s,
                                Some((true, &[])) => lin_s ^ mask,
                                Some((c, tail)) => lin_s ^ eval_wires(c, tail, bits, start, len),
                                None => own[1].word(bits, start, len),
                            };
                            let r_s = match g_right_tail {
                                Some((false, &[])) => lin_s,
                                Some((true, &[])) => lin_s ^ mask,
                                Some((c, tail)) => lin_s ^ eval_wires(c, tail, bits, start, len),
                                None => own[2].word(bits, start, len),
                            };
                            g_left_s = l_s;
                            let l_a = l_s ^ (g_tmp_carried[1] & t_fixed);
                            let l_b = g_out_carried[1] ^ (g_tmp_carried[1] & t_passed);
                            let r_a = r_s ^ (g_tmp_carried[2] & t_fixed);
                            let r_b = g_out_carried[2] ^ (g_tmp_carried[2] & t_passed);
                            g_factors = [(l_a, l_b), (r_a, r_b)];
                            fixed ^= l_a & r_a;
                            passed ^= (l_a & r_b) ^ (r_a & l_b) ^ (l_b & r_b);
                        }
                        if before_lo0_lag_gleft {
                            words[0] = ((g_left_s << 1) | prev_g_left_bit) & mask;
                            prev_g_left_bit = g_left_s >> (WORD - 1);
                            for (dst, form) in words[1..temp_idx].iter_mut().zip(&before_lo[1..]) {
                                *dst = form.word(bits, start, len);
                            }
                        } else {
                            for (dst, form) in words[..temp_idx].iter_mut().zip(before_lo) {
                                *dst = form.word(bits, start, len);
                            }
                        }
                        if let Some(c) = before_hi0_eq_tleft {
                            words[temp_idx + 1] = if c { t_left ^ mask } else { t_left };
                            for (dst, form) in words[temp_idx + 2..].iter_mut().zip(&before_hi[1..])
                            {
                                *dst = form.word(bits, start, len);
                            }
                        } else {
                            for (dst, form) in words[temp_idx + 1..].iter_mut().zip(before_hi) {
                                *dst = form.word(bits, start, len);
                            }
                        }
                        passed &= mask;
                        if passed != 0 {
                            for reach in [1, 2, 4, 8, 16, 32] {
                                fixed ^= passed & (fixed << reach);
                                passed &= passed << reach | low(reach);
                            }
                        }
                        let previous = all(recent_out >> (WORD - 1) != 0);
                        let outputs = (fixed ^ (passed & previous)) & mask;
                        let lagged_out = |lag: usize| {
                            let within = if lag < WORD { outputs << lag } else { 0 };
                            (within | recent_out >> (WORD - lag)) & mask
                        };
                        let prev_out = lagged_out(1);
                        let temps = (t_fixed ^ (t_passed & prev_out)) & mask;
                        record(
                            true,
                            t_left ^ (prev_out & t_carried[1]),
                            t_right ^ (prev_out & t_carried[2]),
                            len,
                        );
                        if has_product {
                            let [(l_a, l_b), (r_a, r_b)] = g_factors;
                            record(false, l_a ^ (prev_out & l_b), r_a ^ (prev_out & r_b), len);
                        }
                        let lagged_temp = |lag: usize| {
                            let within = if lag < WORD { temps << lag } else { 0 };
                            (within | recent_temp >> (WORD - lag)) & mask
                        };
                        words[temp_idx] = temps;
                        let (words_lo, words_rest) = words.split_at_mut(temp_idx);
                        for (form, word) in before_lo
                            .iter()
                            .zip(words_lo.iter_mut())
                            .chain(before_hi.iter().zip(words_rest[1..].iter_mut()))
                        {
                            let mut lags = form.lags;
                            while lags != 0 {
                                *word ^= lagged_out(lags.trailing_zeros() as usize + 1);
                                lags &= lags - 1;
                            }
                            let mut tlags = form.temp_lags;
                            if tlags & 1 != 0 {
                                *word ^= temps;
                            }
                            tlags >>= 1;
                            while tlags != 0 {
                                *word ^= lagged_temp(tlags.trailing_zeros() as usize + 1);
                                tlags &= tlags - 1;
                            }
                        }
                        write_derived_words(bits, frontier, start, len, derived, words);
                        if output_stride == 1 {
                            bits.write(first_output + start, len, outputs);
                        } else {
                            for gate in 0..len {
                                let offset = output_stride * (start + gate) as isize;
                                let at = first_output.wrapping_add_signed(offset);
                                bits.set(at, outputs >> gate & 1 != 0);
                            }
                        }
                        recent_out = outputs;
                        recent_temp = temps;
                    }
                    frontier += count * derived;
                }
                SINGLE_DERIVED => {
                    let v = eval_compact_bit(code, &mut at, bits);
                    bits.set(frontier, v);
                    frontier += 1;
                }
                SINGLE_DERIVED_PRODUCT => {
                    let lin = eval_compact_bit(code, &mut at, bits);
                    let l = eval_compact_bit(code, &mut at, bits);
                    let r = eval_compact_bit(code, &mut at, bits);
                    record(true, u64::from(l), u64::from(r), 1);
                    bits.set(frontier, lin ^ (l & r));
                    frontier += 1;
                }
                SINGLE_GATE => {
                    let head = code[at];
                    at += 1;
                    let output = (head & !FLAG) as usize;
                    let mut val = eval_compact_bit(code, &mut at, bits);
                    if head & FLAG != 0 {
                        let l = eval_compact_bit(code, &mut at, bits);
                        let r = eval_compact_bit(code, &mut at, bits);
                        record(false, u64::from(l), u64::from(r), 1);
                        val ^= l & r;
                    }
                    bits.set(output, val);
                }
                CARRY2 => {
                    let count = code[at] as usize;
                    let out_word = code[at + 1];
                    let wrap_b0 = out_word & FLAG != 0;
                    let first_output = (out_word & !FLAG) as usize;
                    at += 2;
                    let ae_f = Form::read(code, &mut at, 0);
                    let be_f = Form::read(code, &mut at, 0);
                    let ao_f = Form::read(code, &mut at, 0);
                    let bo_f = Form::read(code, &mut at, 0);
                    let mut prev_out_bit = u64::from(bits.get(first_output - 1));
                    let mut prev_temp_bit = u64::from(bits.get(frontier - 2));
                    let mut prev_po_bit = if wrap_b0 {
                        u64::from(eval_compact_bit(code, &mut at, bits))
                    } else {
                        u64::from(ao_f.bit_at_neg1(bits) ^ bo_f.bit_at_neg1(bits))
                    };
                    for start in (0..count).step_by(WORD) {
                        let len = (count - start).min(WORD);
                        let mask = low(len);
                        let ae = ae_f.word(bits, start, len);
                        let be = be_f.word(bits, start, len);
                        let ao = ao_f.word(bits, start, len);
                        let bo = bo_f.word(bits, start, len);
                        let pe = ae ^ be;
                        let ge = ae & be;
                        let po = ao ^ bo;
                        let go = ao & bo;
                        let mut fixed = go ^ (po & ge);
                        let mut passed = (po & pe) & mask;
                        if passed != 0 {
                            fixed ^= passed & (fixed << 1);
                            passed &= (passed << 1) | 1;
                            if len > 2 {
                                fixed ^= passed & (fixed << 2);
                                passed &= (passed << 2) | 3;
                                if len > 4 {
                                    fixed ^= passed & (fixed << 4);
                                    passed &= (passed << 4) | 0xf;
                                    if len > 8 {
                                        fixed ^= passed & (fixed << 8);
                                        passed &= (passed << 8) | 0xff;
                                        if len > 16 {
                                            fixed ^= passed & (fixed << 16);
                                            passed &= (passed << 16) | 0xffff;
                                            if len > 32 {
                                                fixed ^= passed & (fixed << 32);
                                                passed &= (passed << 32) | 0xffff_ffff;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        let outputs = (fixed ^ (passed & prev_out_bit.wrapping_neg())) & mask;
                        let prev_out = ((outputs << 1) | prev_out_bit) & mask;
                        let temps = (ge ^ (pe & prev_out)) & mask;
                        record(true, pe, ae ^ prev_out, len);
                        record(false, po, ao ^ temps, len);
                        let w0 =
                            (((po << 1) | prev_po_bit) ^ ((temps << 1) | prev_temp_bit)) & mask;
                        let w2 = pe ^ prev_out;
                        write_derived_3(bits, frontier + start * 3, len, w0, temps, w2);
                        bits.write(first_output + start, len, outputs);
                        prev_out_bit = outputs >> (WORD - 1);
                        prev_temp_bit = temps >> (WORD - 1);
                        prev_po_bit = po >> (WORD - 1);
                    }
                    frontier += count * 3;
                }
                _ => unreachable!("a program holds only its own operations"),
            }
        }
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::{BinaryCircuitBuilder, BinaryWire};

    type Word = Vec<BinaryWire>;

    /// A deterministic stream of bits and small numbers.
    struct Stream(u64);

    impl Stream {
        fn next(&mut self, below: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 20) as usize % below
        }
    }

    /// The sum of two words by a carry chain: a run of gates.
    fn add(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word, derive: bool) -> Word {
        let mut carry = BinaryWire::constant(false);
        a.iter()
            .zip(b)
            .map(|(a, b)| {
                let sum = a.clone().xor(b).unwrap().xor(&carry).unwrap();
                let left = a.clone().xor(b).unwrap();
                let right = a.clone().xor(&carry).unwrap();
                let sum = if derive { g.derive(sum).unwrap() } else { sum };
                carry = g.assign(a.clone(), Some([left, right])).unwrap();
                sum
            })
            .collect()
    }

    /// A sum bit that reads the carry of two gates before.
    fn add_delayed(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word) -> Word {
        let mut carries = [BinaryWire::constant(false), BinaryWire::constant(true)];
        a.iter()
            .zip(b)
            .map(|(a, b)| {
                let sum = g.derive(a.clone().xor(&carries[0]).unwrap()).unwrap();
                let left = a.clone().xor(b).unwrap();
                let right = b.clone().xor(&carries[1]).unwrap();
                let carry = g.assign(carries[1].clone(), Some([left, right])).unwrap();
                carries = [carries[1].clone(), carry];
                sum
            })
            .collect()
    }

    /// A carry chain whose factors both read the carry, with two derived
    /// forms before each gate. Returns the sums and the other forms.
    fn add_majority(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word) -> [Word; 2] {
        let mut carry = BinaryWire::constant(false);
        let mut words = [Word::new(), Word::new()];
        for (a, b) in a.iter().zip(b) {
            let left = a.clone().xor(&carry).unwrap();
            let right = b.clone().xor(&carry).unwrap();
            words[0].push(g.derive(left.clone().xor(b).unwrap()).unwrap());
            words[1].push(g.derive(a.clone().xor(b).unwrap()).unwrap());
            carry = g.assign(carry.clone(), Some([left, right])).unwrap();
        }
        words
    }

    /// Derived forms that each read the one before.
    fn prefix(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word) -> Word {
        let mut word = vec![g.derive(a[0].clone().xor(&b[0]).unwrap()).unwrap()];
        for (i, bit) in a.iter().enumerate().skip(1) {
            let sum = word[i - 1].clone().xor(bit).unwrap();
            word.push(g.derive(sum).unwrap());
        }
        word
    }

    /// A chain whose gates read the output of two gates before, which a
    /// word cannot solve.
    fn add_far(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word) -> Word {
        let mut carries = [BinaryWire::constant(true), BinaryWire::constant(false)];
        a.iter()
            .zip(b)
            .map(|(a, b)| {
                let left = a.clone().xor(&carries[0]).unwrap();
                let right = b.clone().xor(&carries[1]).unwrap();
                let carry = g.assign(a.clone(), Some([left, right])).unwrap();
                carries = [carries[1].clone(), carry.clone()];
                carry
            })
            .collect()
    }

    fn xor(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word, derive: bool) -> Word {
        a.iter()
            .zip(b)
            .map(|(a, b)| {
                let sum = a.clone().xor(b).unwrap();
                if derive { g.derive(sum).unwrap() } else { sum }
            })
            .collect()
    }

    /// A circuit of word operations over `width`-bit words, with its inputs.
    fn circuit(
        mut g: BinaryCircuitBuilder,
        width: usize,
        steps: usize,
        seed: u64,
    ) -> (BinaryCircuit, Vec<bool>) {
        let mut stream = Stream(seed | 1);
        let mut words: Vec<Word> = (0..4)
            .map(|_| (0..width).map(|_| g.input().unwrap()).collect())
            .collect();
        // Random bits seldom carry far: also add ones to a word of ones.
        let inputs = match seed % 4 {
            1 => vec![true; 4 * width],
            3 => (0..4 * width).map(|i| i % (2 * width) <= width).collect(),
            _ => (0..4 * width).map(|_| stream.next(2) == 1).collect(),
        };
        for _ in 0..steps {
            let [a, b, to] = [0; 3].map(|_| stream.next(words.len()));
            let (x, y) = (words[a].clone(), words[b].clone());
            words[to] = match stream.next(12) {
                9 => {
                    let [sum, other] = add_majority(&mut g, &x, &y);
                    words[a] = other;
                    sum
                }
                10 => add_far(&mut g, &x, &y),
                11 => prefix(&mut g, &x, &y),
                0 => add(&mut g, &x, &y, true),
                1 => add(&mut g, &x, &y, false),
                2 => add_delayed(&mut g, &x, &y),
                3 => xor(&mut g, &x, &y, true),
                4 => {
                    // Reads that move down while the outputs move up.
                    let reversed = y.iter().rev().cloned().collect();
                    add(&mut g, &x, &reversed, true)
                }
                5 => {
                    let mut rotated = xor(&mut g, &x, &y, true);
                    rotated.rotate_left(stream.next(width));
                    rotated
                }
                6 => {
                    // Outputs that do not follow one another.
                    let mut sum = add(&mut g, &x, &y, true);
                    for i in (0..width).step_by(3) {
                        sum[i] = g.and(&sum[i], &y[i]).unwrap();
                    }
                    sum
                }
                7 if width == 64 => {
                    let [x, y]: [[BinaryWire; 64]; 2] = [x, y].map(|word| word.try_into().unwrap());
                    g.add_words(&[&x, &y]).unwrap().to_vec()
                }
                _ => xor(&mut g, &x, &y, false),
            };
            if stream.next(4) == 0 {
                g.projection_boundary();
            }
        }
        // Read every word, so that each derived form is scheduled.
        for word in &words {
            for bit in word {
                g.assign(bit.clone(), None).unwrap();
            }
        }
        (g.build().unwrap(), inputs)
    }

    fn check(circuit: &BinaryCircuit, inputs: &[bool]) {
        let tables = circuit.expand();
        let mut pairs = Vec::new();
        let program = Program::new(&tables).unwrap();
        let bits = program.evaluate(&tables, inputs, |pair| pairs.push(pair));
        let mut expected = Vec::new();
        let reference = tables.evaluate_gates(inputs, |pair| expected.push(pair));
        assert_eq!(bits, reference);
        assert_eq!(pairs, expected);

        // A circuit held as blocks has the digest and witness of its tables.
        let digest = |circuit: &BinaryCircuit| {
            let mut hash = blake2s_simd::State::new();
            circuit.absorb(&mut hash);
            hash.finalize()
        };
        assert_eq!(digest(circuit), digest(&tables));
        let (bits, operands) = circuit.evaluate_with_operands(inputs).unwrap();
        assert_eq!(Ok(bits), reference);
        assert_eq!(operands, expected.into_iter().collect());
        if let Some(gates) = circuit.product_gates() {
            assert_eq!(gates, tables.products);
        }
    }

    /// The gates in the groups of more than one, and the derived forms.
    fn grouped(circuit: &BinaryCircuit) -> [usize; 2] {
        let Program(code) = Program::new(&circuit.expand()).unwrap();
        let mut grouped = [0; 2];
        let mut at = 0;
        while at < code.len() {
            let (operation, count) = (code[at], code[at + 1] as usize);
            at += 1;
            match operation {
                ADDITION => at += 1,
                DERIVED => {
                    at += 1;
                    Form::read(&code, &mut at, 0);
                    grouped[1] += if count > 1 { count } else { 0 };
                }
                DERIVED_PRODUCT => {
                    at += 1;
                    for _ in 0..3 {
                        Form::read(&code, &mut at, 0);
                    }
                    grouped[1] += if count > 1 { count } else { 0 };
                }
                DERIVED_PAIR => {
                    at += 1;
                    for _ in 0..2 {
                        Form::read(&code, &mut at, 0);
                    }
                    grouped[1] += 2 * count;
                }
                GATES_PAIR => {
                    at += 2;
                    for _ in 0..2 {
                        Form::read(&code, &mut at, 0);
                    }
                    grouped[0] += 2 * count;
                }
                SINGLE_DERIVED => {
                    let n = (code[at] & !FLAG) as usize;
                    at += 1 + n;
                }
                SINGLE_DERIVED_PRODUCT => {
                    for _ in 0..3 {
                        let n = (code[at] & !FLAG) as usize;
                        at += 1 + n;
                    }
                }
                SINGLE_GATE => {
                    let has_product = code[at] & FLAG != 0;
                    at += 1;
                    for _ in 0..if has_product { 3 } else { 1 } {
                        let n = (code[at] & !FLAG) as usize;
                        at += 1 + n;
                    }
                }
                CARRY2 => {
                    let wrap_b0 = code[at + 1] & FLAG != 0;
                    at += 2;
                    for _ in 0..4 {
                        Form::read(&code, &mut at, 0);
                    }
                    if wrap_b0 {
                        let n = (code[at] & !FLAG) as usize;
                        at += 1 + n;
                    }
                    grouped[0] += count;
                }
                GATES_TEMP => {
                    let forms =
                        (code[at + 1] & !FLAG) + 2 + if code[at + 1] & FLAG != 0 { 3 } else { 1 };
                    at += 5;
                    for _ in 0..forms {
                        Form::read(&code, &mut at, 2);
                    }
                    grouped[0] += if count > 1 { count } else { 0 };
                }
                _ => {
                    let forms =
                        (code[at + 1] & !FLAG) + if code[at + 1] & FLAG != 0 { 3 } else { 1 };
                    at += 4;
                    for _ in 0..forms {
                        Form::read(&code, &mut at, 1);
                    }
                    grouped[0] += if count > 1 { count } else { 0 };
                }
            }
        }
        grouped
    }

    #[test]
    fn packed_bits_read_and_write_across_words() {
        let mut bits = Bits::new(200);
        let mut expected = [false; 200];
        let mut stream = Stream(7);
        for _ in 0..2000 {
            let len = 1 + stream.next(64);
            let at = stream.next(200 - len + 1);
            let value = (stream.next(1 << 16) as u64) << 48
                | (stream.next(1 << 24) as u64) << 24
                | stream.next(1 << 24) as u64;
            let value = value & low(len);
            bits.write(at, len, value);
            for i in 0..len {
                expected[at + i] = value >> i & 1 != 0;
            }
            let len = 1 + stream.next(64);
            let at = stream.next(200 - len + 1);
            let window = (0..len).fold(0, |word, i| word | u64::from(expected[at + i]) << i);
            assert_eq!(bits.window(at, len), window);
            assert_eq!(
                bits.gather(at + len - 1, -1, len),
                window.reverse_bits() >> (64 - len)
            );
            let at = stream.next(200);
            bits.set(at, !expected[at]);
            expected[at] = !expected[at];
            assert_eq!(bits.get(at), expected[at]);
        }
        assert_eq!(bits.unpack(200), expected);
        assert_eq!(bits.unpack(131), expected[..131]);
    }

    #[test]
    fn programs_agree_with_the_gates_of_word_circuits() {
        let mut gates = [0; 2];
        for seed in 0..40 {
            for width in [1, 2, 3, 7, 32, 63, 64, 65, 130, 200] {
                let mut g = BinaryCircuitBuilder::new();
                if seed % 2 == 0 {
                    g = g.with_constant_folding();
                }
                if seed % 3 == 0 {
                    g = g.with_word_additions(4, 0);
                }
                let (circuit, inputs) = circuit(g, width, 12, seed * 977 + 13);
                check(&circuit, &inputs);
                let grouped = grouped(&circuit);
                gates = [gates[0] + grouped[0], gates[1] + grouped[1]];
            }
        }
        // The circuits have to exercise the groups, not only single gates.
        assert!(gates[0] > 20_000 && gates[1] > 20_000, "{gates:?}");
    }

    #[test]
    fn blocks_are_evaluated_a_word_at_a_time() {
        let mut totals = [0; 4];
        for seed in 0..40 {
            for width in [7, 64, 130] {
                let g = BinaryCircuitBuilder::new().with_word_additions(4, 0);
                let (circuit, inputs) = circuit(g, width, 12, seed * 977 + 13);
                // `check` compares the blocks with the tables. Here every
                // block has a program, so the programs are what it compares.
                check(&circuit, &inputs);
                // A circuit without a boundary keeps its tables.
                let Some(plan) = circuit.projection.as_ref() else {
                    continue;
                };
                let [blocks, programs, adding, tail] = plan.word_blocks(&circuit.additions);
                assert_eq!(programs, blocks);
                totals = [
                    totals[0] + blocks,
                    totals[1] + adding,
                    totals[2] + tail,
                    totals[3] + circuit.additions.len(),
                ];
            }
        }
        // The circuits have to reach a block with a word addition inside, and
        // a derived form that no gate of its block follows.
        let [blocks, adding, tail, additions] = totals;
        assert!(
            blocks > 300 && adding > 20 && tail > 500 && additions > adding,
            "{totals:?}"
        );
    }

    /// The steps of a shape make its program by comparing forms register by
    /// register, up to a length. A block with a longer form takes the
    /// program that the tables of its circuit make, and it evaluates the
    /// block as the gates do.
    #[test]
    fn a_block_with_a_long_form_takes_the_program_of_its_tables() {
        let mut g = BinaryCircuitBuilder::new().with_word_additions(4, 0);
        let [a, b]: [Word; 2] = [(); 2].map(|()| (0..64).map(|_| g.input().unwrap()).collect());
        g.projection_boundary();
        for round in 0..3 {
            let mut long = BinaryWire::constant(round == 1);
            for bit in &a[round..round + 40] {
                long = long.xor(bit).unwrap();
            }
            let long = g.derive(long).unwrap();
            let mut sum = add(&mut g, &a, &b, true);
            sum[round] = g.and(&sum[round], &long).unwrap();
            for bit in &sum {
                g.assign(bit.clone(), None).unwrap();
            }
            g.projection_boundary();
        }
        // A block without a long form, whose steps make its program.
        for bit in add(&mut g, &b, &a, false) {
            g.assign(bit, None).unwrap();
        }
        let circuit = g.build().unwrap();
        let inputs: Vec<bool> = (0..128).map(|i| i % 3 == 0 || i % 7 == 2).collect();
        check(&circuit, &inputs);
        let plan = circuit
            .projection
            .as_ref()
            .expect("a circuit held as blocks");
        let [blocks, programs, ..] = plan.word_blocks(&circuit.additions);
        assert_eq!(programs, blocks);
        let long = plan.blocks_with_a_long_form();
        assert!(long >= 3 && long < blocks, "{long} of {blocks}");
    }

    #[test]
    fn a_block_with_a_temporary_product_takes_a_program() {
        // Repeated blocks with a temporary product in each gate, which a
        // circuit keeps as blocks only if they align, and then an adder.
        let mut g = BinaryCircuitBuilder::new().require_aligned_projection();
        let mut output = g.input().unwrap();
        for _ in 0..10 {
            g.projection_boundary();
            for _ in 0..65 {
                let [a, b] = [(); 2].map(|()| g.input().unwrap());
                let carry = g.transient(a.clone(), [output.clone(), b]).unwrap();
                output = g.assign(output, Some([a, carry])).unwrap();
            }
        }
        g.projection_boundary();
        let [a, b]: [Word; 2] = [(); 2].map(|()| (0..64).map(|_| g.input().unwrap()).collect());
        for bit in add(&mut g, &a, &b, true) {
            output = g.assign(bit.xor(&output).unwrap(), None).unwrap();
        }
        let circuit = g.build().unwrap();
        circuit.prepare_evaluation().unwrap();
        let plan = circuit.projection.as_ref().expect("aligned blocks");
        let [blocks, programs, ..] = plan.word_blocks(&circuit.additions);
        assert_eq!((blocks, programs), (12, 12));
        let tables = circuit.expand();
        let mut stream = Stream(41);
        for _ in 0..8 {
            let inputs: Vec<bool> = (0..circuit.input_count())
                .map(|_| stream.next(2) == 1)
                .collect();
            // A build with debug assertions also compares the operands.
            let (bits, _) = circuit.evaluate_with_operands(&inputs).unwrap();
            assert_eq!(Ok(bits), tables.evaluate_gates(&inputs, |_| {}));
        }
    }

    #[test]
    fn bit_spread_and_compact_round_trip() {
        let mut stream = Stream(0x1234_5678_9abc_def1);
        for _ in 0..500 {
            let x = (stream.next(1 << 22) as u64) << 42
                | (stream.next(1 << 22) as u64) << 21
                | stream.next(1 << 21) as u64;
            assert_eq!(compact2(spread2(x)), x & 0xffff_ffff);
            assert_eq!(compact3(spread3(x)), x & 0x001f_ffff);
            let mut expected4 = 0u64;
            for i in 0..16 {
                expected4 |= ((x >> (4 * i)) & 1) << i;
            }
            assert_eq!(compact4(x), expected4);
        }
        let mut bits = Bits::new(500);
        let mut expected = [false; 500];
        for (i, slot) in expected.iter_mut().enumerate() {
            let v = stream.next(2) == 1;
            bits.set(i, v);
            *slot = v;
        }
        for by in [-6isize, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6] {
            for count in [
                1usize, 2, 11, 12, 15, 16, 17, 21, 22, 31, 32, 33, 42, 43, 63, 64,
            ] {
                let start = if by < 0 { 450 } else { 7 };
                let got = bits.gather(start, by, count);
                let want = (0..count).fold(0u64, |w, i| {
                    let at = start.wrapping_add_signed(by * i as isize);
                    w | u64::from(expected[at]) << i
                });
                assert_eq!(got, want, "by={by} count={count}");
            }
        }
    }

    #[test]
    fn a_circuit_with_temporary_products_keeps_no_program() {
        let mut g = BinaryCircuitBuilder::new();
        let [x, y] = [(); 2].map(|()| g.input().unwrap());
        let product = g
            .transient(BinaryWire::constant(false), [x.clone(), y.clone()])
            .unwrap();
        g.assign(product, None).unwrap();
        let circuit = g.build().unwrap();
        assert_eq!(circuit.hidden.len(), 1);
        circuit.prepare_evaluation().unwrap();
        let mut pairs = Vec::new();
        let bits = circuit
            .evaluate_recording_products(&[true, true], |pair| pairs.push(pair))
            .unwrap();
        assert_eq!((bits.last(), pairs), (Some(&true), vec![[true, true]]));
        assert!(circuit.evaluation.get().is_none());
    }

    #[test]
    fn a_form_that_reads_only_a_far_output_reads_every_slot_before_the_run() {
        // The gate `lag` before the first gates of the run is a slot before
        // the run: with a lag of three, the second gate reads the slot two
        // before the first output, which no form reads at a lag of two.
        for lag in [2, 3, 5, 64] {
            for width in [lag + 1, 70, 150] {
                let mut g = BinaryCircuitBuilder::new();
                let [x, y]: [Word; 2] =
                    [(); 2].map(|()| (0..width).map(|_| g.input().unwrap()).collect());
                // The slots just before the first output.
                let mut recent: Word = (0..lag).map(|_| g.input().unwrap()).collect();
                let mut sums = Word::new();
                for (x, y) in x.iter().zip(&y) {
                    sums.push(g.derive(x.clone().xor(&recent[0]).unwrap()).unwrap());
                    recent.push(g.assign(y.clone(), None).unwrap());
                    recent.remove(0);
                }
                for sum in &sums {
                    g.assign(sum.clone(), None).unwrap();
                }
                let circuit = g.build().unwrap();
                assert_eq!(grouped(&circuit)[0], 2 * width);
                for seed in 0..20 {
                    let mut stream = Stream(seed + 1);
                    let mut inputs: Vec<_> =
                        (0..2 * width + lag).map(|_| stream.next(2) == 1).collect();
                    if seed == 0 {
                        // Only the slots before the run are set.
                        inputs[..2 * width].fill(false);
                        inputs[2 * width..].fill(true);
                    }
                    check(&circuit, &inputs);
                    let bits = circuit.evaluate(&inputs).unwrap();
                    for i in 0..width {
                        let before = if i < lag {
                            inputs[2 * width + i]
                        } else {
                            inputs[width + i - lag]
                        };
                        assert_eq!(bits[bits.len() - width + i], inputs[i] ^ before);
                    }
                }
            }
        }
    }

    #[test]
    fn a_carry_chain_is_one_group_and_a_wide_one_spans_words() {
        for width in [5, 64, 300] {
            let mut g = BinaryCircuitBuilder::new();
            let [a, b]: [Word; 2] =
                [(); 2].map(|()| (0..width).map(|_| g.input().unwrap()).collect());
            let sum = add(&mut g, &a, &b, true);
            for bit in &sum {
                g.assign(bit.clone(), None).unwrap();
            }
            let circuit = g.build().unwrap();
            // The first gate has no carry to read, and so is not alike.
            assert!(grouped(&circuit)[0] >= 2 * width - 2);
            for seed in 0..20 {
                let mut stream = Stream(seed + 1);
                let mut inputs: Vec<_> = (0..2 * width).map(|_| stream.next(2) == 1).collect();
                // A carry from the first bit through a number of the others.
                if seed < 10 {
                    let through = if seed < 5 {
                        width
                    } else {
                        1 + stream.next(width)
                    };
                    inputs[..through].fill(true);
                    inputs[width..].fill(false);
                    inputs[width] = true;
                }
                check(&circuit, &inputs);
                let bits = circuit.evaluate(&inputs).unwrap();
                // The sum bits were assigned to the last gates, in order.
                let mut carry = false;
                for i in 0..width {
                    let (x, y) = (inputs[i], inputs[width + i]);
                    assert_eq!(bits[bits.len() - width + i], x ^ y ^ carry);
                    carry = (x & y) | (carry & (x ^ y));
                }
            }
        }
    }

    /// Alternating temporary-product and gate-product carry chains (`DD*DG*`),
    /// including rotated operands (wraparound `CARRY2`) and wide words (`> 64`
    /// gates), followed by word XORs (`DERIVED_PAIR` / `GATES_PAIR`).
    #[test]
    fn two_bit_carry_chains_with_temporary_products_and_rotations() {
        fn add_two_bit(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word) -> Word {
            let mut carry = BinaryWire::constant(false);
            let mut sum = Vec::with_capacity(a.len());
            for (i, (a, b)) in a.iter().zip(b).enumerate() {
                let p = a.clone().xor(b).unwrap();
                let s = g.derive(p.clone().xor(&carry).unwrap()).unwrap();
                let right = a.clone().xor(&carry).unwrap();
                carry = if i % 2 == 0 {
                    g.transient(a.clone(), [p, right]).unwrap()
                } else {
                    g.assign(a.clone(), Some([p, right])).unwrap()
                };
                sum.push(s);
            }
            sum
        }

        for width in [32usize, 64, 150] {
            let mut g = BinaryCircuitBuilder::new().require_aligned_projection();
            let [a, b]: [Word; 2] =
                [(); 2].map(|()| (0..width).map(|_| g.input().unwrap()).collect());
            for _ in 0..8 {
                g.projection_boundary();
                let mut cur = a.clone();
                for _ in 0..2 {
                    let s1 = add_two_bit(&mut g, &cur, &b);
                    let s1_slots: Word = s1
                        .iter()
                        .map(|bit| g.assign(bit.clone(), None).unwrap())
                        .collect();
                    let mut rot = s1_slots.clone();
                    rot.rotate_right(width / 3);
                    let s2 = add_two_bit(&mut g, &s1_slots, &rot);
                    let x = xor(&mut g, &s1, &s2, true);
                    cur = x
                        .into_iter()
                        .map(|bit| g.assign(bit, None).unwrap())
                        .collect();
                }
            }
            let circuit = g.build().unwrap();
            circuit.prepare_evaluation().unwrap();
            let plan = circuit.projection.as_ref().unwrap();
            let [blocks, programs, ..] = plan.word_blocks(&circuit.additions);
            assert_eq!(programs, blocks);
            let tables = circuit.expand();
            let mut stream = Stream(width as u64 * 97 + 13);
            for seed in 0..6 {
                let inputs: Vec<bool> = if seed == 0 {
                    vec![true; circuit.input_count()]
                } else {
                    (0..circuit.input_count())
                        .map(|_| stream.next(2) == 1)
                        .collect()
                };
                // Debug builds assert bit-for-bit equality of both witness
                // bits and `Operands` against the scalar reference evaluator.
                let (bits, _) = circuit.evaluate_with_operands(&inputs).unwrap();
                assert_eq!(Ok(bits), tables.evaluate_gates(&inputs, |_| {}));
            }
        }
    }
}
