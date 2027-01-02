//! Binary circuits built from affine forms and quadratic gates over bits.

use alloc::{boxed::Box, vec, vec::Vec};
use core::ops::Range;
#[cfg(feature = "std")]
use std::{collections::HashMap, hash::BuildHasher, sync::Arc};

// Without `std` only a compiled circuit's emptied side table uses the map.
#[cfg(not(feature = "std"))]
use alloc::collections::BTreeMap as HashMap;

use ff::PrimeField;
use pasta_curves::Fp;

use super::layout::CellAddress;
use crate::transcript::ChunkedSection;

mod evaluation;
pub(crate) use evaluation::Bits;
// Only `std` builds hold circuits as blocks.
#[cfg(feature = "std")]
mod input_bits;
#[cfg(feature = "std")]
pub use input_bits::InputBits;
#[cfg(feature = "std")]
pub(crate) mod projection;
#[cfg(feature = "std")]
pub(crate) mod repeated_blocks;
#[cfg(feature = "std")]
mod repeated_parts;
mod span;
pub(crate) mod word_additions;
use span::Span;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Wire {
    Witness(u32),
    Derived(u32),
}

impl Wire {
    fn absolute(self, [witness, derived]: [u32; 2]) -> Self {
        match self {
            Self::Witness(index) => Self::Witness(witness + index),
            Self::Derived(index) => Self::Derived(derived + index),
        }
    }
}

/// A relative wire offset with its kind in the high bit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(transparent)]
struct PackedWireOffset(u32);

impl PackedWireOffset {
    const DERIVED: u32 = 1 << (u32::BITS - 1);
    // Reserve one encoding for offsets stored in the full-width side table.
    const WIDE: Self = Self(u32::MAX);

    fn pack(wire: Wire) -> Option<Self> {
        let (tag, offset) = match wire {
            Wire::Witness(offset) => (0, offset),
            Wire::Derived(offset) => (Self::DERIVED, offset),
        };
        let encoded = tag | offset;
        (offset < Self::DERIVED && encoded != Self::WIDE.0).then_some(Self(encoded))
    }

    fn unpack_inline(self) -> Wire {
        if self.0 & Self::DERIVED != 0 {
            Wire::Derived(self.0 & !Self::DERIVED)
        } else {
            Wire::Witness(self.0)
        }
    }

    fn unpack(self) -> Option<Wire> {
        (self.0 != Self::WIDE.0).then(|| self.unpack_inline())
    }
}

/// Names the builder that made a wire. No two builders share a name, so a
/// wire can be checked against its builder without a shared allocation, and
/// copying a wire does not touch a reference count.
#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Owner(u64);

#[cfg(feature = "std")]
impl Default for Owner {
    /// A name that no other builder in this process has.
    fn default() -> Self {
        use core::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(0);
        // A 64-bit counter does not wrap in the life of a process.
        Self(NEXT.fetch_add(1, Ordering::Relaxed))
    }
}

/// The wires of a form under construction. Most forms have a few wires and
/// live for one gate, so a short list is kept in place and allocates nothing.
#[cfg(feature = "std")]
#[derive(Clone, Debug)]
enum Wires {
    Inline {
        len: u8,
        wires: [Wire; Wires::INLINE],
    },
    Heap(Vec<Wire>),
}

#[cfg(feature = "std")]
impl Wires {
    // A longer list makes every copy of a wire larger, and a shorter one
    // sends more forms to the heap. Four was the fastest to build the
    // Recovery, payment and key switch keys on an M4, and within one
    // percent of the fastest on an EPYC.
    const INLINE: usize = 4;

    fn as_slice(&self) -> &[Wire] {
        match self {
            Self::Inline { len, wires } => &wires[..*len as usize],
            Self::Heap(wires) => wires,
        }
    }

    fn as_mut_slice(&mut self) -> &mut [Wire] {
        match self {
            Self::Inline { len, wires } => &mut wires[..*len as usize],
            Self::Heap(wires) => wires,
        }
    }

    fn push(&mut self, wire: Wire) {
        match self {
            Self::Inline { len, wires } => {
                if let Some(slot) = wires.get_mut(*len as usize) {
                    *slot = wire;
                    *len += 1;
                } else {
                    let mut heap = Vec::with_capacity(2 * Self::INLINE);
                    heap.extend_from_slice(wires);
                    heap.push(wire);
                    *self = Self::Heap(heap);
                }
            }
            Self::Heap(wires) => wires.push(wire),
        }
    }

    /// Remove the wire at `index`, moving the last wire into its place.
    fn swap_remove(&mut self, index: usize) {
        match self {
            Self::Inline { len, wires } => {
                let last = *len as usize - 1;
                wires[index] = wires[last];
                *len -= 1;
            }
            Self::Heap(wires) => {
                wires.swap_remove(index);
            }
        }
    }
}

#[cfg(feature = "std")]
impl Wires {
    /// One wire.
    #[inline]
    fn one(wire: Wire) -> Self {
        Self::Inline {
            len: 1,
            wires: [wire, Wire::Witness(0), Wire::Witness(0), Wire::Witness(0)],
        }
    }
}

#[cfg(feature = "std")]
impl Default for Wires {
    fn default() -> Self {
        Self::Inline {
            len: 0,
            wires: [Wire::Witness(0); Self::INLINE],
        }
    }
}

#[cfg(feature = "std")]
impl core::ops::Deref for Wires {
    type Target = [Wire];

    fn deref(&self) -> &[Wire] {
        self.as_slice()
    }
}

#[cfg(feature = "std")]
impl FromIterator<Wire> for Wires {
    fn from_iter<I: IntoIterator<Item = Wire>>(wires: I) -> Self {
        let wires = wires.into_iter();
        // A long list of a known length is allocated once.
        if wires.size_hint().0 > Self::INLINE {
            return Self::Heap(wires.collect());
        }
        let mut list = Self::default();
        for wire in wires {
            list.push(wire);
        }
        list
    }
}

// Two lists are equal when they hold the same wires in the same order,
// wherever they keep them.
#[cfg(feature = "std")]
impl PartialEq for Wires {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

#[cfg(feature = "std")]
impl Eq for Wires {}

#[cfg(feature = "std")]
impl core::hash::Hash for Wires {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

#[cfg(feature = "std")]
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
struct AffineBuilder {
    constant: bool,
    wires: Wires,
}

#[cfg(feature = "std")]
impl AffineBuilder {
    fn bit(wire: Wire) -> Self {
        Self {
            constant: false,
            wires: core::iter::once(wire).collect(),
        }
    }

    fn xor(mut self, rhs: &Self) -> Self {
        self.constant ^= rhs.constant;
        for &wire in rhs.wires.iter() {
            if let Some(index) = self.wires.iter().position(|&other| wire == other) {
                self.wires.swap_remove(index);
            } else {
                self.wires.push(wire);
            }
        }
        self
    }
}

/// Append `value` in seven-bit groups, least significant first, with the high
/// bit set on every byte but the last. Each value has one encoding.
fn encode_number(out: &mut Vec<u8>, mut value: u64) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

/// Append a form as the digest reads it, with each wire's kind if `tagged`.
/// One number holds the count of wires and, in its lowest bit, the constant.
fn encode_form(
    out: &mut Vec<u8>,
    tagged: bool,
    constant: bool,
    wires: impl ExactSizeIterator<Item = Wire>,
) {
    encode_number(out, (wires.len() as u64) << 1 | u64::from(constant));
    for wire in wires {
        let (tag, index) = match wire {
            Wire::Witness(slot) => (0, slot),
            Wire::Derived(index) => (1, index),
        };
        if tagged {
            out.push(tag);
        }
        out.extend_from_slice(&index.to_le_bytes());
    }
}

/// Encode consecutive blocks of `items`, on the pool when there is one.
pub(crate) fn encode_blocks<T: Sync>(
    items: &[T],
    block: usize,
    encode: impl Fn(&[T]) -> Vec<u8> + Sync + Send,
) -> Vec<Vec<u8>> {
    #[cfg(feature = "multicore")]
    {
        use crate::multicore::prelude::*;
        items.par_chunks(block).map(encode).collect()
    }
    #[cfg(not(feature = "multicore"))]
    {
        items.chunks(block).map(encode).collect()
    }
}

/// An affine form over committed bits and earlier derived forms.
#[derive(Clone, Debug)]
pub(crate) struct Affine {
    span: Span,
    bases: [u32; 2],
}

impl Affine {
    pub(crate) fn constant(&self) -> bool {
        self.span.constant()
    }
}

/// A bit or an affine XOR expression belonging to one circuit builder.
///
/// Wires cannot be constructed from unchecked indices. Constants can be used with
/// any builder; all other wires can only be used with their original builder.
#[cfg(feature = "std")]
#[derive(Clone, Debug, Default)]
pub struct BinaryWire {
    value: AffineBuilder,
    owner: Option<Owner>,
}

#[cfg(feature = "std")]
impl BinaryWire {
    /// A constant bit that does not allocate a committed slot.
    pub fn constant(value: bool) -> Self {
        Self {
            value: AffineBuilder {
                constant: value,
                wires: Wires::default(),
            },
            owner: None,
        }
    }

    /// The bit value when this wire is a literal constant.
    pub fn constant_value(&self) -> Option<bool> {
        self.value.wires.is_empty().then_some(self.value.constant)
    }

    /// Make this the form of `constant` and `wires`, where it is kept.
    fn set(&mut self, constant: bool, wires: &[Wire], owner: Option<Owner>) {
        self.value.constant = constant;
        self.owner = owner;
        if wires.len() <= Wires::INLINE {
            let mut inline = [Wire::Witness(0); Wires::INLINE];
            inline[..wires.len()].copy_from_slice(wires);
            self.value.wires = Wires::Inline {
                len: wires.len() as u8,
                wires: inline,
            };
        } else {
            self.value.wires = Wires::Heap(wires.to_vec());
        }
    }

    /// Write the XOR of this expression and `rhs` to `sum`: what
    /// [`Self::xor`] returns, made where it is kept. A word of some
    /// kilobytes is made faster this way than from wires that are returned
    /// and moved one by one.
    ///
    /// # Errors
    ///
    /// Returns an error if the two belong to different builders.
    pub fn xor_into(&self, rhs: &Self, sum: &mut Self) -> Result<(), &'static str> {
        if let (Some(left), Some(right)) = (self.owner, rhs.owner)
            && left != right
        {
            return Err("binary wire belongs to another builder");
        }
        sum.owner = self.owner.or(rhs.owner);
        sum.value.constant = self.value.constant ^ rhs.value.constant;
        if let (
            Wires::Inline { len, wires },
            Wires::Inline {
                len: more,
                wires: others,
            },
        ) = (&self.value.wires, &rhs.value.wires)
        {
            // The wires of this one, and then each of the other as
            // `AffineBuilder::xor` adds it, while they fit in place.
            sum.value.wires = Wires::Inline {
                len: *len,
                wires: *wires,
            };
            if let Wires::Inline { len, wires } = &mut sum.value.wires {
                let mut count = usize::from(*len);
                let mut fits = true;
                for &wire in &others[..usize::from(*more)] {
                    if let Some(index) = wires[..count].iter().position(|&other| other == wire) {
                        wires[index] = wires[count - 1];
                        count -= 1;
                    } else if count < Wires::INLINE {
                        wires[count] = wire;
                        count += 1;
                    } else {
                        fits = false;
                        break;
                    }
                }
                if fits {
                    *len = count as u8;
                    return Ok(());
                }
            }
        }
        sum.value.wires = self.value.clone().xor(&rhs.value).wires;
        Ok(())
    }

    /// XOR two affine expressions without allocating a gate.
    pub fn xor(self, rhs: &Self) -> Result<Self, &'static str> {
        if let (Some(left), Some(right)) = (self.owner, rhs.owner)
            && left != right
        {
            return Err("binary wire belongs to another builder");
        }
        Ok(Self {
            value: self.value.xor(&rhs.value),
            owner: self.owner.or(rhs.owner),
        })
    }
}

/// In characteristic two the output equals linear + left * right.
#[derive(Clone, Debug)]
pub(crate) struct Gate {
    pub(crate) output: u32,
    pub(crate) linear: Affine,
}

/// A contiguous, little-endian group of bits bound to a field cell.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Binding {
    pub(crate) start: usize,
    pub(crate) bits: usize,
    pub(crate) cell: CellAddress,
    // Checked against the advice column at key generation. The digest commits
    // to the gates and bindings themselves, independently of this check.
    pub(crate) context: Box<[u8]>,
}

/// A derived wire whose affine part is stored alongside the other derivations.
#[derive(Clone, Debug)]
pub(crate) struct TemporaryProduct {
    pub(crate) derived_index: u32,
    pub(crate) factors: [Affine; 2],
}

/// Indices into the derived wires and temporary products at one dependency depth.
#[derive(Clone, Debug, Default)]
pub(crate) struct ProductLevel {
    pub(crate) affine_forms: Vec<u32>,
    pub(crate) products: Vec<u32>,
}

/// Evaluated binary witness bits that may still need block slots copied in.
#[cfg(feature = "multicore")]
pub(crate) enum DeferredBits {
    Ready(Bits),
    Pending(projection::PendingBits),
}

#[cfg(feature = "multicore")]
impl DeferredBits {
    pub(crate) fn into_bits(self) -> Bits {
        match self {
            Self::Ready(bits) => bits,
            Self::Pending(pending) => pending.into_bits(),
        }
    }
}

/// Product operands that may still need to be placed from parallel block
/// evaluation outputs.
#[cfg(feature = "multicore")]
pub(crate) enum DeferredOperands {
    Ready(Operands),
    Pending(projection::PendingOperands),
}

#[cfg(feature = "multicore")]
impl DeferredOperands {
    pub(crate) fn into_operands(self) -> Operands {
        match self {
            Self::Ready(operands) => operands,
            Self::Pending(pending) => pending.place(),
        }
    }
}

/// Both operands of each product of a circuit, two bits a product.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Operands {
    words: Vec<u64>,
    len: usize,
}

impl Operands {
    /// The number of products stored in a word.
    pub(crate) const PAIRS: usize = u64::BITS as usize / 2;

    /// The bits in a word that hold a product's left operand.
    pub(crate) const LEFT_MASK: u64 = 0x5555_5555_5555_5555;

    /// `len` pairs of zeros, for [`Self::set`].
    fn zeros(len: usize) -> Self {
        Self {
            words: vec![0; len.div_ceil(Self::PAIRS)],
            len,
        }
    }

    /// Number of products.
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// The left and right operand of a product.
    #[inline]
    pub(crate) fn get(&self, i: usize) -> [bool; 2] {
        let pair = self.words[i / Self::PAIRS] >> (2 * (i % Self::PAIRS));
        [pair & 1 != 0, pair & 2 != 0]
    }

    /// One packed word starting at product `start`, including any products
    /// after a caller's subrange.
    #[inline]
    pub(crate) fn word_at(&self, start: usize) -> u64 {
        let first = start / Self::PAIRS;
        let shift = 2 * (start % Self::PAIRS);
        let mut word = self.words[first] >> shift;
        if shift != 0 {
            let next = self.words.get(first + 1).copied().unwrap_or(0);
            word |= next << (u64::BITS as usize - shift);
        }
        word
    }

    /// The left operands of the `count` products from `start`, a bit for
    /// each in order, and their right operands: at most a word of products.
    #[inline]
    pub(crate) fn sides(&self, start: usize, count: usize) -> [u32; 2] {
        debug_assert!((1..=Self::PAIRS).contains(&count));
        let word = self.word_at(start);
        [word, word >> 1].map(|mut side| {
            // Drop the other side and move the bits together in order.
            side &= Self::LEFT_MASK;
            side = (side | (side >> 1)) & 0x3333_3333_3333_3333;
            side = (side | (side >> 2)) & 0x0f0f_0f0f_0f0f_0f0f;
            side = (side | (side >> 4)) & 0x00ff_00ff_00ff_00ff;
            side = (side | (side >> 8)) & 0x0000_ffff_0000_ffff;
            (side | (side >> 16)) as u32 & (u32::MAX >> (Self::PAIRS - count))
        })
    }

    /// Pack the left bits of a contiguous range in product order.
    /// The unused high bits of the final byte are zero.
    pub(crate) fn left_bits(&self, range: Range<usize>) -> Vec<u8> {
        assert!(range.start <= range.end && range.end <= self.len);
        const BITS_PER_BYTE: usize = u8::BITS as usize;
        let mut bytes = Vec::with_capacity(range.len().div_ceil(BITS_PER_BYTE));
        let end = range.end;
        for start in range.step_by(Self::PAIRS) {
            let mut word = self.word_at(start);
            // Drop the right bits and move the left bits together in order.
            word &= Self::LEFT_MASK;
            word = (word | (word >> 1)) & 0x3333_3333_3333_3333;
            word = (word | (word >> 2)) & 0x0f0f_0f0f_0f0f_0f0f;
            word = (word | (word >> 4)) & 0x00ff_00ff_00ff_00ff;
            word = (word | (word >> 8)) & 0x0000_ffff_0000_ffff;
            let left = (word | (word >> 16)) as u32;
            let width = (end - start).min(Self::PAIRS);
            let left = left & (u32::MAX >> (Self::PAIRS - width));
            bytes.extend_from_slice(&left.to_le_bytes()[..width.div_ceil(BITS_PER_BYTE)]);
        }
        bytes
    }

    /// Set a pair that is still zero.
    #[inline]
    fn set(&mut self, i: usize, [left, right]: [bool; 2]) {
        let pair = u64::from(left) | u64::from(right) << 1;
        self.words[i / Self::PAIRS] |= pair << (2 * (i % Self::PAIRS));
    }

    /// OR interleaved pairs into zeroed operands starting at product `start`.
    #[inline]
    fn or_pairs(&mut self, start: usize, bits: u64) {
        if bits == 0 {
            return;
        }
        let word = start / Self::PAIRS;
        let shift = 2 * (start % Self::PAIRS);
        self.words[word] |= bits << shift;
        if shift != 0 {
            let hi = bits >> (u64::BITS as usize - shift);
            if hi != 0 {
                self.words[word + 1] |= hi;
            }
        }
    }

    /// Set `len` pairs (`<= 64`) at `start, start + stride, ...` from packed
    /// `left` and `right` bitmasks (with zero bits above `len`).
    #[inline]
    fn set_bits(&mut self, start: usize, stride: usize, left: u64, right: u64, len: usize) {
        debug_assert!(len <= evaluation::WORD);
        debug_assert!(len == evaluation::WORD || (left | right) >> len == 0);
        if len == 1 {
            self.set(start, [left & 1 != 0, right & 1 != 0]);
            return;
        }
        if stride == 1 {
            let lo = evaluation::spread2(left) | (evaluation::spread2(right) << 1);
            self.or_pairs(start, lo);
            if len > Self::PAIRS {
                let hi = evaluation::spread2(left >> Self::PAIRS)
                    | (evaluation::spread2(right >> Self::PAIRS) << 1);
                self.or_pairs(start + Self::PAIRS, hi);
            }
            return;
        }
        for i in 0..len {
            self.set(
                start + i * stride,
                [left >> i & 1 != 0, right >> i & 1 != 0],
            );
        }
    }

    /// Append the operands of one more product.
    fn push(&mut self, pair: [bool; 2]) {
        if self.len.is_multiple_of(Self::PAIRS) {
            self.words.push(0);
        }
        self.len += 1;
        self.set(self.len - 1, pair);
    }
}

impl FromIterator<[bool; 2]> for Operands {
    fn from_iter<I: IntoIterator<Item = [bool; 2]>>(pairs: I) -> Self {
        let mut operands = Self::default();
        for pair in pairs {
            operands.push(pair);
        }
        operands
    }
}

/// A binary relation and its connections to cells in a field circuit.
///
/// Inputs are supplied in allocation order. Gate outputs occupy the same bit
/// vector as inputs, and are evaluated in construction order. Empty circuits and
/// circuits containing only affine gates are supported.
#[derive(Clone, Debug, Default)]
pub struct BinaryCircuit {
    pub(crate) gates: Vec<Gate>,
    pub(crate) products: Vec<u32>,
    // Only the gates in `products` have factor pairs, in the same order.
    product_factors: Vec<[Affine; 2]>,
    pub(crate) derived: Vec<Affine>,
    pub(crate) hidden: Vec<TemporaryProduct>,
    pub(crate) levels: Vec<ProductLevel>,
    // Gate index and inclusive last derived-wire index at each prefix change.
    derivation_steps: Vec<(u32, u32)>,
    wire_offsets: Vec<PackedWireOffset>,
    wide_wire_offsets: HashMap<usize, Wire>,
    wide_spans: Vec<Range<usize>>,
    pub(crate) bits: usize,
    pub(crate) inputs: Vec<u32>,
    pub(crate) bindings: Vec<Binding>,
    pub(crate) additions: Vec<word_additions::Addition>,
    // The evaluation schedule of the tables above, made with a proving key
    // or else by the first evaluation, unless the circuit has temporary
    // products. Not part of the digest. Code that changes a table afterwards
    // has to call `forget_evaluation`.
    #[cfg(feature = "std")]
    evaluation: std::sync::OnceLock<Result<evaluation::Program, &'static str>>,
    // Effective constants after substituting the derived wires, in gate,
    // left-factor and right-factor order. Derived from the hashed circuit.
    projected_constants: [Vec<u64>; 3],
    // The gates and derivations of a circuit with block boundaries, whose
    // tables above are empty.
    #[cfg(feature = "std")]
    pub(crate) projection: Option<Arc<projection::Plan>>,
    // Not part of the digest: it decides only whether a fallback is an error.
    #[cfg(feature = "std")]
    alignment: Alignment,
    // Set by `compact`, which empties the gate, derivation, addition and input
    // tables and the projection plan. A device key's bytes hold a circuit in
    // this form only, see `stored`.
    pub(crate) compact: Option<Box<crate::lowmem::CompactBinary>>,
}

#[cfg(feature = "std")]
/// Why a circuit that required aligned projection cannot build a key.
pub(crate) const NO_ALIGNED_GROUP: &str = "aligned projection formed no group of repeated blocks";

#[cfg(feature = "std")]
/// Whether, and how strictly, the builder asked for aligned projection.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Alignment {
    #[default]
    Off,
    Preferred,
    Required,
}

#[cfg(feature = "std")]
/// Repeated blocks grouped by [`BinaryCircuitBuilder::with_aligned_projection`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AlignedProjection {
    /// Groups of identical blocks interleaved in the sumcheck orders. Zero
    /// means the circuit kept the ordinary layout.
    pub groups: usize,
    /// Blocks in those groups.
    pub grouped_blocks: usize,
    /// Witness slots of the grouped blocks. A key with a separated binary
    /// witness packs these with shared low coordinates unless it falls back,
    /// which [`BinaryCircuitBuilder::require_aligned_projection`] refuses.
    pub grouped_slots: usize,
}

impl BinaryCircuit {
    /// Number of temporary products at each dependency depth.
    pub(crate) fn temporary_levels(&self) -> Vec<usize> {
        #[cfg(feature = "std")]
        if let Some(plan) = &self.projection {
            // A plan holds products of depth one only.
            return Vec::from_iter((plan.temporaries != 0).then_some(plan.temporaries));
        }
        let levels = self.levels.iter().skip(1);
        levels.map(|level| level.products.len()).collect()
    }

    /// Number of temporary products at every depth.
    pub(crate) fn temporary_count(&self) -> usize {
        self.temporary_levels().iter().sum()
    }

    /// The position in the gate sumcheck of each product's gate, or `None` if
    /// `products` holds them.
    pub(crate) fn product_gates(&self) -> Option<Vec<u32>> {
        #[cfg(feature = "std")]
        if let Some(plan) = &self.projection {
            return Some(plan.product_gates());
        }
        let compact = self.compact.as_ref()?;
        Some(compact.product_gates().map(|gate| gate as u32).collect())
    }

    /// Free what only evaluation and the digest read. A plan is enough to
    /// verify.
    #[cfg(feature = "std")]
    pub(crate) fn discard_witness_tables(&mut self) {
        if let Some(mut plan) = self.projection.take() {
            if let Some(plan) = Arc::get_mut(&mut plan) {
                plan.discard_shapes();
            }
            *self = Self {
                bits: self.bits,
                projection: Some(plan),
                ..Self::default()
            };
        }
    }

    /// Prepare complete tables for proving: the constants of their projection
    /// or the levels of their temporary products.
    #[cfg(feature = "std")]
    fn finish_tables(&mut self) {
        // Growing left up to half of each table unused.
        self.gates.shrink_to_fit();
        self.derived.shrink_to_fit();
        self.hidden.shrink_to_fit();
        self.products.shrink_to_fit();
        self.product_factors.shrink_to_fit();
        self.derivation_steps.shrink_to_fit();
        self.wire_offsets.shrink_to_fit();
        self.wide_spans.shrink_to_fit();
        self.inputs.shrink_to_fit();
        self.bindings.shrink_to_fit();
        self.additions.shrink_to_fit();
        if self.hidden.is_empty() {
            self.projected_constants = self.project_constants();
            return;
        }
        let mut depths = Vec::<usize>::with_capacity(self.derived.len());
        let mut next = 0usize;
        let mut levels = vec![ProductLevel::default()];
        for (i, linear) in self.derived.iter().enumerate() {
            let depth = |a: &Affine| {
                self.wires(a)
                    .map(|w| match w {
                        Wire::Witness(_) => 0,
                        Wire::Derived(k) => depths[k as usize],
                    })
                    .max()
                    .unwrap_or(0)
            };
            let mut d = depth(linear);
            if let Some(product) = self
                .hidden
                .get(next)
                .filter(|product| product.derived_index as usize == i)
            {
                let [a, b] = &product.factors;
                d = 1 + d.max(depth(a)).max(depth(b));
                if levels.len() == d {
                    levels.push(ProductLevel::default());
                }
                levels[d].products.push(next as u32);
                next += 1;
            } else {
                levels[d].affine_forms.push(i as u32);
            }
            depths.push(d);
        }
        assert_eq!(next, self.hidden.len());
        self.levels = levels;
    }

    fn project_constants(&self) -> [Vec<u64>; 3] {
        let mut derived = Vec::with_capacity(self.derived.len());
        let evaluate = |affine: &Affine, derived: &[bool]| {
            self.fold_wires(affine, affine.constant(), |value, wire| match wire {
                Wire::Witness(_) => value,
                Wire::Derived(i) => value ^ derived[i as usize],
            })
        };
        for affine in &self.derived {
            derived.push(evaluate(affine, &derived));
        }
        let pack = |flags: &mut dyn Iterator<Item = bool>| {
            let mut words = Vec::new();
            for (i, flag) in flags.enumerate() {
                if flag {
                    if i / 64 >= words.len() {
                        words.resize(i / 64 + 1, 0);
                    }
                    words[i / 64] |= 1 << (i % 64);
                }
            }
            words.shrink_to_fit();
            words
        };
        let gates = pack(&mut self.gates.iter().map(|g| evaluate(&g.linear, &derived)));
        let [left, right] = [0, 1].map(|factor| {
            pack(
                &mut self
                    .product_factors
                    .iter()
                    .map(|f| evaluate(&f[factor], &derived)),
            )
        });
        [gates, left, right]
    }

    pub(crate) fn projection_constant_indices(&self) -> [impl Iterator<Item = usize> + '_; 3] {
        self.projected_constants.each_ref().map(|words| {
            words.iter().copied().enumerate().flat_map(|(i, mut bits)| {
                core::iter::from_fn(move || {
                    if bits == 0 {
                        return None;
                    }
                    let position = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    Some(i * 64 + position)
                })
            })
        })
    }

    fn store_wires(&mut self, wires: &[Wire]) -> Range<usize> {
        let start = self.wire_offsets.len();
        let wide = &mut self.wide_wire_offsets;
        self.wire_offsets
            .extend(wires.iter().enumerate().map(|(i, &wire)| {
                PackedWireOffset::pack(wire).unwrap_or_else(|| {
                    wide.insert(start + i, wire);
                    PackedWireOffset::WIDE
                })
            }));
        start..self.wire_offsets.len()
    }

    fn offsets(&self, range: Range<usize>) -> impl ExactSizeIterator<Item = Wire> + '_ {
        let start = range.start;
        self.wire_offsets[range]
            .iter()
            .copied()
            .enumerate()
            .map(move |(i, offset)| {
                offset
                    .unpack()
                    .unwrap_or_else(|| self.wide_wire_offsets[&(start + i)])
            })
    }

    pub(crate) fn wires(&self, affine: &Affine) -> impl ExactSizeIterator<Item = Wire> + '_ {
        let bases = affine.bases;
        self.offsets(affine.span.range(&self.wide_spans))
            .map(move |wire| wire.absolute(bases))
    }

    #[inline]
    pub(crate) fn fold_wires<B>(
        &self,
        affine: &Affine,
        init: B,
        mut f: impl FnMut(B, Wire) -> B,
    ) -> B {
        if self.wide_wire_offsets.is_empty() {
            let range = affine.span.range(&self.wide_spans);
            // With an empty wide-offset table, every entry is inline.
            self.wire_offsets[range].iter().fold(init, |acc, offset| {
                f(acc, offset.unpack_inline().absolute(affine.bases))
            })
        } else {
            self.wires(affine).fold(init, f)
        }
    }

    fn evaluate_affine(&self, affine: &Affine, values: &[bool]) -> bool {
        self.fold_wires(affine, affine.constant(), |sum, wire| {
            let index = match wire {
                Wire::Witness(index) => index as usize,
                Wire::Derived(index) => self.bits + index as usize,
            };
            sum ^ values[index]
        })
    }

    #[cfg(feature = "std")]
    /// The groups formed by aligned projection, or `None` if it was not
    /// requested. Reports only the circuit; slot packing is decided when
    /// the key is built.
    pub fn aligned_projection(&self) -> Option<AlignedProjection> {
        if self.alignment == Alignment::Off {
            return None;
        }
        let [groups, grouped_blocks, grouped_slots] = self
            .projection
            .as_ref()
            .map_or([0; 3], |plan| plan.alignment_counts());
        Some(AlignedProjection {
            groups,
            grouped_blocks,
            grouped_slots,
        })
    }

    #[cfg(feature = "std")]
    /// Whether building the key must fail instead of falling back.
    pub(crate) fn requires_alignment(&self) -> bool {
        self.alignment == Alignment::Required
    }

    #[cfg(feature = "std")]
    /// Refuse a circuit that required aligned projection but formed no
    /// group. Checked for every key layout; slot packing is checked later,
    /// only for a separated witness.
    pub(crate) fn check_alignment(&self) -> Result<(), &'static str> {
        let aligned = self
            .projection
            .as_ref()
            .is_some_and(|plan| plan.is_aligned());
        if self.requires_alignment() && self.levels.len() > 2 {
            return Err("aligned projection does not support nested temporary products");
        }
        if self.requires_alignment() && !aligned {
            return Err(NO_ALIGNED_GROUP);
        }
        Ok(())
    }

    /// Start building a binary circuit.
    #[cfg(feature = "std")]
    pub fn builder() -> BinaryCircuitBuilder {
        BinaryCircuitBuilder::default()
    }

    /// Each cell that the circuit binds, with the number of bits bound to
    /// it, in the order of the calls that bound them.
    pub fn bindings(&self) -> impl Iterator<Item = (CellAddress, usize)> + '_ {
        self.bindings
            .iter()
            .map(|binding| (binding.cell, binding.bits))
    }

    /// Number of externally supplied input bits.
    pub fn input_count(&self) -> usize {
        self.inputs.len()
    }

    /// Number of input and gate-output bits in the evaluated witness.
    pub fn bit_count(&self) -> usize {
        self.bits
    }

    /// Make the evaluation schedule now, so that the first evaluation does
    /// not. It is a function of the circuit alone.
    #[cfg(feature = "std")]
    pub(crate) fn prepare_evaluation(&self) -> Result<(), &'static str> {
        if self.compact.is_some() {
            return Ok(());
        }
        // A circuit held as blocks has a program for each shape instead.
        if let Some(plan) = &self.projection {
            plan.prepare_evaluation(&self.additions);
            return Ok(());
        }
        if !self.hidden.is_empty() {
            return Ok(());
        }
        self.evaluation
            .get_or_init(|| evaluation::Program::new(self))
            .as_ref()
            .map(|_| ())
            .map_err(|&err| err)
    }

    /// Drop the evaluation schedule: a verifier does not evaluate, and code
    /// that changes a table the schedule was made from has to make it again.
    #[cfg(feature = "std")]
    pub(crate) fn forget_evaluation(&mut self) {
        self.evaluation = Default::default();
    }

    /// Evaluate the gates using exactly one value for every allocated input.
    pub fn evaluate(&self, values: &[bool]) -> Result<Vec<bool>, &'static str> {
        Ok(self.evaluate_with_operands(values)?.0)
    }

    /// Evaluate the gates as [`Self::evaluate_packed`] does, with a `bool`
    /// for each bit.
    pub(crate) fn evaluate_with_operands(
        &self,
        values: &[bool],
    ) -> Result<(Vec<bool>, Operands), &'static str> {
        let (bits, operands) = self.evaluate_packed(values)?;
        Ok((bits.unpack(self.bits), operands))
    }

    /// Evaluate the gates as [`Self::evaluate_packed`] does, deferring
    /// parallel operand placement so the prover can overlap it with witness
    /// packing and commitment.
    #[cfg(feature = "multicore")]
    pub(crate) fn evaluate_packed_deferred(
        &self,
        values: &[bool],
    ) -> Result<(DeferredBits, DeferredOperands), &'static str> {
        if let Some(plan) = &self.projection {
            let bits = self.input_bits(values)?;
            return Ok(plan.evaluate_deferred(self, bits));
        }
        let (bits, operands) = self.evaluate_packed(values)?;
        Ok((DeferredBits::Ready(bits), DeferredOperands::Ready(operands)))
    }

    /// Evaluate the gates, also returning the operands of the ordinary
    /// products and then of the temporary ones. A plan orders each as its
    /// sumcheck does, and the tables in construction order.
    pub(crate) fn evaluate_packed(
        &self,
        values: &[bool],
    ) -> Result<(Bits, Operands), &'static str> {
        #[cfg(feature = "std")]
        if let Some(plan) = &self.projection {
            let mut bits = self.input_bits(values)?;
            let operands = plan.evaluate(self, &mut bits);
            return Ok((bits, operands));
        }
        let mut operands = Operands::default();
        let values = self.evaluate_recording_products(values, |pair| operands.push(pair))?;
        let mut bits = Bits::new(values.len());
        bits.load(0, &values);
        Ok((bits, operands))
    }

    /// The witness bits with only the inputs set.
    #[cfg(feature = "std")]
    fn input_bits(&self, values: &[bool]) -> Result<Bits, &'static str> {
        if values.len() != self.inputs.len() {
            return Err("binary input length mismatch");
        }
        let mut bits = Bits::new(self.bits);
        for (&slot, &value) in self.inputs.iter().zip(values) {
            bits.set(slot as usize, value);
        }
        Ok(bits)
    }

    /// Evaluate the tables. Record ordinary product pairs in gate order, then
    /// temporary pairs in declaration order.
    pub(crate) fn evaluate_recording_products(
        &self,
        values: &[bool],
        record: impl FnMut([bool; 2]),
    ) -> Result<Vec<bool>, &'static str> {
        if let Some(compact) = &self.compact {
            return compact.evaluate_recording_products(values, record);
        }
        if values.len() != self.inputs.len() {
            return Err("binary input length mismatch");
        }
        // The schedule packs no gates in a circuit with temporary products, so
        // it would only repeat the tables: 2 GB for a 5x5 payment's circuit.
        if !self.hidden.is_empty() {
            return self.evaluate_gates(values, record);
        }
        #[cfg(feature = "std")]
        let program = self
            .evaluation
            .get_or_init(|| evaluation::Program::new(self))
            .as_ref()
            .map_err(|&err| err)?;
        #[cfg(not(feature = "std"))]
        let program = &evaluation::Program::new(self)?;
        #[cfg(not(debug_assertions))]
        return program.evaluate(self, values, record);
        // Builds with debug assertions also evaluate gate by gate, and check
        // that the program agrees.
        #[cfg(debug_assertions)]
        {
            let mut record = record;
            let mut pairs = Vec::new();
            let bits = program.evaluate(self, values, |pair| {
                pairs.push(pair);
                record(pair);
            })?;
            let mut expected = Vec::with_capacity(pairs.len());
            let reference = self.evaluate_gates(values, |pair| expected.push(pair))?;
            assert!(
                bits == reference && pairs == expected,
                "the evaluation program disagrees with the gates"
            );
            Ok(bits)
        }
    }

    /// Evaluate the uncompacted gates one at a time, in the order of the
    /// tables.
    fn evaluate_gates(
        &self,
        values: &[bool],
        mut record: impl FnMut([bool; 2]),
    ) -> Result<Vec<bool>, &'static str> {
        if values.len() != self.inputs.len() {
            return Err("binary input length mismatch");
        }
        // Append derived values in evaluation order so future values remain
        // outside the initialized witness buffer.
        let capacity = self
            .bits
            .checked_add(self.derived.len())
            .ok_or("binary witness too large")?;
        let mut extra = Vec::with_capacity(self.hidden.len());
        let mut bits = Vec::with_capacity(capacity);
        bits.resize(self.bits, false);
        for (&slot, &value) in self.inputs.iter().zip(values) {
            bits[slot as usize] = value;
        }
        let mut additions = self.additions.iter().peekable();
        for (index, (gate, factors, through)) in self.scheduled_gates().enumerate() {
            while let Some(addition) = additions.next_if(|add| add.before_gate == index) {
                addition.evaluate(&mut bits[..self.bits]);
            }
            for affine in &self.derived[bits.len() - self.bits..through] {
                let mut value = self.evaluate_affine(affine, &bits);
                if let Some(TemporaryProduct {
                    derived_index: idx,
                    factors: [a, b],
                }) = self.hidden.get(extra.len())
                    && *idx as usize == bits.len() - self.bits
                {
                    let pair = [
                        self.evaluate_affine(a, &bits),
                        self.evaluate_affine(b, &bits),
                    ];
                    extra.push(pair);
                    value ^= pair[0] & pair[1];
                }
                bits.push(value);
            }
            let product = factors.is_some_and(|[a, b]| {
                let a = self.evaluate_affine(a, &bits);
                let b = self.evaluate_affine(b, &bits);
                record([a, b]);
                a & b
            });
            bits[gate.output as usize] = self.evaluate_affine(&gate.linear, &bits) ^ product;
        }
        for addition in additions {
            addition.evaluate(&mut bits[..self.bits]);
        }
        if extra.len() != self.hidden.len() {
            return Err("unevaluated product");
        }
        for pair in extra {
            record(pair);
        }
        bits.truncate(self.bits);
        Ok(bits)
    }

    pub(crate) fn gates_with_products(
        &self,
    ) -> impl ExactSizeIterator<Item = (&Gate, Option<&[Affine; 2]>)> {
        self.gates_in(0..self.gates.len()).1
    }

    /// Iterate over a contiguous block of gates with its first product index.
    pub(crate) fn gates_in(
        &self,
        range: Range<usize>,
    ) -> (
        usize,
        impl ExactSizeIterator<Item = (&Gate, Option<&[Affine; 2]>)>,
    ) {
        assert_eq!(self.products.len(), self.product_factors.len());
        let gate_start = range.start;
        let product_start = self
            .products
            .partition_point(|&gate| (gate as usize) < gate_start);
        let mut products = self.products[product_start..]
            .iter()
            .copied()
            .zip(&self.product_factors[product_start..]);
        let mut next = products.next();
        let gates = range.clone().zip(&self.gates[range]).map(move |(i, gate)| {
            let factors = match next {
                Some((index, factors)) if index as usize == i => {
                    next = products.next();
                    Some(factors)
                }
                _ => None,
            };
            (gate, factors)
        });
        (product_start, gates)
    }

    fn scheduled_gates(&self) -> impl Iterator<Item = (&Gate, Option<&[Affine; 2]>, usize)> {
        let mut schedule = self.derivation_steps.iter().copied();
        let mut next = schedule.next();
        let mut through = 0;
        self.gates_with_products()
            .enumerate()
            .map(move |(i, (gate, factors))| {
                if let Some((index, last)) = next
                    && index as usize == i
                {
                    through = last as usize + 1;
                    next = schedule.next();
                }
                (gate, factors, through)
            })
    }

    #[cfg(test)]
    pub(crate) fn absorb(&self, hash: &mut blake2s_simd::State) {
        self.absorb_into(&mut crate::transcript::BufferedHasher::new(hash));
    }

    /// [`Self::absorb`], to a writer that may be a recording.
    pub(crate) fn absorb_into(&self, hash: &mut crate::transcript::BufferedHasher<'_>) {
        #[cfg(feature = "hinoki-trace")]
        if crate::trace::enabled() {
            use crate::trace::{numbers, record};
            numbers(
                "compile/counts",
                &[
                    self.bits,
                    self.inputs.len(),
                    self.derived_count(),
                    self.gate_count(),
                    self.product_count(),
                    self.temporary_count(),
                ],
            );
            for (path, is_gate) in [("compile/derived", false), ("compile/gates", true)] {
                let mut sink = crate::transcript::BufferedHasher::recording();
                let mut section = ChunkedSection::new(&mut sink);
                section.capture = Some(path);
                if is_gate {
                    self.absorb_gates(&mut section);
                } else {
                    self.absorb_derived(&mut section);
                }
                section.finish();
            }
            let mut inputs = Vec::new();
            for slot in &self.inputs {
                inputs.extend_from_slice(&slot.to_le_bytes());
            }
            record("compile/inputs", &inputs);
            let mut adds = Vec::new();
            for a in &self.additions {
                a.encode(&mut adds);
            }
            record("compile/additions", &adds);
        }
        #[cfg(feature = "std")]
        if let Some(plan) = self.projection.as_ref() {
            plan.absorb_alignment(hash);
            if plan.block_digest {
                hash.update(b"hinoki-block-shapes-v1");
                plan.absorb_shapes(hash);
            }
        }
        // With a digest by blocks, the shapes above hold every gate, derived
        // wire and temporary product, and only their counts follow.
        #[cfg(feature = "std")]
        let listed = !(self.projection.as_ref()).is_some_and(|plan| plan.block_digest);
        #[cfg(not(feature = "std"))]
        let listed = true;
        let temporaries = self.temporary_count();
        if temporaries != 0 {
            hash.update(b"layered-products-v4");
            hash.update(&(temporaries as u64).to_le_bytes());
            if listed {
                let mut section = ChunkedSection::new(hash);
                self.absorb_temporaries(&mut section);
                section.finish();
            }
        }
        let derived = self.derived_count();
        if derived != 0 {
            hash.update(b"bitz-binary-circuit-v8");
            hash.update(&(derived as u64).to_le_bytes());
            if listed {
                let mut section = ChunkedSection::new(hash);
                self.absorb_derived(&mut section);
                section.finish();
            }
        } else {
            hash.update(b"bitz-binary-circuit-v7");
        }
        hash.update(&(self.bits as u64).to_le_bytes());
        hash.update(&(self.inputs.len() as u64).to_le_bytes());
        for slot in &self.inputs {
            hash.update(&slot.to_le_bytes());
        }
        hash.update(&(self.gate_count() as u64).to_le_bytes());
        if listed {
            let mut section = ChunkedSection::new(hash);
            self.absorb_gates(&mut section);
            section.finish();
        }
        if !self.additions.is_empty() {
            hash.update(b"bitz-word-additions-v1");
            hash.update(&(self.additions.len() as u64).to_le_bytes());
            // Written on all workers. The hash reads them in order.
            for additions in self.additions.chunks(1 << 14) {
                for bytes in encode_blocks(additions, 64, |additions| {
                    let mut out = Vec::new();
                    for addition in additions {
                        addition.encode(&mut out);
                    }
                    out
                }) {
                    hash.update_owned(bytes);
                }
            }
        }
        hash.update(&(self.bindings.len() as u64).to_le_bytes());
        for binding in &self.bindings {
            for value in [binding.start, binding.bits, binding.cell.0, binding.cell.1] {
                hash.update(&(value as u64).to_le_bytes());
            }
        }
    }

    /// Append a form of the tables as the digest reads it.
    fn encode_affine(&self, out: &mut Vec<u8>, affine: &Affine) {
        let tagged = !self.derived.is_empty();
        encode_form(out, tagged, affine.constant(), self.wires(affine));
    }

    // Each section is encoded in blocks on the pool and hashed in chunks,
    // which do not depend on the blocks. See `ChunkedSection`.
    const DIGEST_BLOCK: usize = 4096;

    /// Hash the factors of the temporary products.
    fn absorb_temporaries(&self, hash: &mut ChunkedSection<'_, '_>) {
        #[cfg(feature = "std")]
        if let Some(plan) = &self.projection {
            return plan.absorb_temporaries(hash);
        }
        for chunk in self.hidden.chunks(Self::DIGEST_BLOCK) {
            let mut out = Vec::new();
            for product in chunk {
                out.extend_from_slice(&product.derived_index.to_le_bytes());
                for factor in &product.factors {
                    self.encode_affine(&mut out, factor);
                }
            }
            hash.update(&[out]);
        }
    }

    /// Hash the forms of the derived wires.
    fn absorb_derived(&self, hash: &mut ChunkedSection<'_, '_>) {
        #[cfg(feature = "std")]
        if let Some(plan) = &self.projection {
            return plan.absorb_derived(hash);
        }
        let window = Self::DIGEST_BLOCK * 4 * crate::multicore::current_num_threads().max(1);
        for values in self.derived.chunks(window) {
            let blocks = encode_blocks(values, Self::DIGEST_BLOCK, |values| {
                let mut out = Vec::new();
                for value in values {
                    self.encode_affine(&mut out, value);
                }
                out
            });
            hash.update(&blocks);
        }
    }

    /// Hash the gates, each with the number of derived wires before it.
    fn absorb_gates(&self, hash: &mut ChunkedSection<'_, '_>) {
        #[cfg(feature = "std")]
        if let Some(plan) = &self.projection {
            return plan.absorb_gates(hash);
        }
        let has_derived = !self.derived.is_empty();
        let window = Self::DIGEST_BLOCK * 4 * crate::multicore::current_num_threads().max(1);
        let mut scheduled = self.scheduled_gates();
        let mut gates = Vec::new();
        loop {
            gates.clear();
            gates.extend(scheduled.by_ref().take(window));
            if gates.is_empty() {
                break;
            }
            let blocks = encode_blocks(&gates, Self::DIGEST_BLOCK, |gates| {
                let mut out = Vec::new();
                for &(gate, factors, through) in gates {
                    out.extend_from_slice(&gate.output.to_le_bytes());
                    if has_derived {
                        encode_number(&mut out, through as u64);
                    }
                    self.encode_affine(&mut out, &gate.linear);
                    out.push(u8::from(factors.is_some()));
                    for factor in factors.into_iter().flatten() {
                        self.encode_affine(&mut out, factor);
                    }
                }
                out
            });
            hash.update(&blocks);
        }
    }

    fn bind_range(
        &mut self,
        cell: CellAddress,
        start: usize,
        bits: usize,
        context: &[u8],
    ) -> Result<(), &'static str> {
        if bits == 0 || bits > Fp::NUM_BITS as usize {
            return Err("binary binding width must be between 1 and Fp::NUM_BITS");
        }
        if start.checked_add(bits).is_none_or(|end| end > self.bits) {
            return Err("binary binding range out of bounds");
        }
        self.bindings.push(Binding {
            start,
            bits,
            cell,
            context: context.into(),
        });
        Ok(())
    }
}

/// A multiply-and-fold hash for the builder's own tables, whose keys are wire
/// lists that the builder made itself. Each word is mixed in one multiplication.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct FormHasher(u64);

impl core::hash::Hasher for FormHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        // Read whole words without a call to copy each one. Most keys are
        // slices of `u32` or `u16`, and long.
        let (words, rest) = bytes.as_chunks::<8>();
        for &word in words {
            self.write_u64(u64::from_le_bytes(word));
        }
        if !rest.is_empty() {
            let mut word = [0; 8];
            word[..rest.len()].copy_from_slice(rest);
            self.write_u64(u64::from_le_bytes(word));
        }
    }
    #[inline]
    fn write_u64(&mut self, word: u64) {
        let mixed = u128::from(self.0.wrapping_add(0x9e37_79b9_7f4a_7c15) ^ word)
            * u128::from(0x2545_f491_4f6c_dd1du64);
        self.0 = (mixed as u64) ^ ((mixed >> 64) as u64);
    }
    #[inline]
    fn write_u8(&mut self, word: u8) {
        self.write_u64(word.into());
    }
    #[inline]
    fn write_u32(&mut self, word: u32) {
        self.write_u64(word.into());
    }
    #[inline]
    fn write_usize(&mut self, word: usize) {
        self.write_u64(word as u64);
    }
    #[inline]
    fn write_isize(&mut self, word: isize) {
        self.write_u64(word as u64);
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

pub(crate) type FormBuild = core::hash::BuildHasherDefault<FormHasher>;

/// A short form that the builder stored, with the offsets themselves, so
/// that finding it again reads nothing else.
#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug)]
struct RecentForm {
    fingerprint: u64,
    span: Option<Span>,
    count: u8,
    offsets: [PackedWireOffset; RecentForm::WIRES],
}

#[cfg(feature = "std")]
impl RecentForm {
    // Most forms have this many wires or fewer.
    const WIRES: usize = 4;
    // A power of two. The table is 32 KiB.
    const ENTRIES: usize = 1 << 10;
    const NONE: Self = Self {
        fingerprint: 0,
        span: None,
        count: 0,
        offsets: [PackedWireOffset(0); Self::WIRES],
    };
}

/// A form that was stored, as its offsets and where they are kept.
#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug)]
struct LastForm {
    count: u8,
    span: Option<Span>,
    offsets: [PackedWireOffset; LastForm::WIRES],
}

#[cfg(feature = "std")]
impl LastForm {
    // The forms of a sum whose operands were never named are this long.
    const WIRES: usize = 64;
    const NONE: Self = Self {
        count: 0,
        span: None,
        offsets: [PackedWireOffset(0); Self::WIRES],
    };
}

/// XOR the form of `wires` into the form of `into`, as
/// [`AffineBuilder::xor`] does: a wire that both have is removed, with the
/// last wire moved into its place, and any other is added at the end.
#[cfg(feature = "std")]
#[inline]
fn xor_wires(into: &mut Vec<Wire>, wires: &[Wire]) {
    for &wire in wires {
        if let Some(index) = into.iter().position(|&other| other == wire) {
            into.swap_remove(index);
        } else {
            into.push(wire);
        }
    }
}

/// A form that a sum keeps between its bits.
#[cfg(feature = "std")]
#[derive(Debug, Default)]
struct Carry {
    constant: bool,
    wires: Vec<Wire>,
    owner: Option<Owner>,
}

/// The carry of three bits, as [`BinaryCircuitBuilder::carry_of`] made it.
#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug)]
enum CarryOf {
    /// A constant.
    Constant(bool),
    /// The bit at this index of the three.
    Bit(usize),
    /// The slot of a gate.
    Slot(u32),
}

/// Constructs a binary circuit while checking every wire's origin and range.
#[cfg(feature = "std")]
#[derive(Debug, Default)]
pub struct BinaryCircuitBuilder {
    circuit: BinaryCircuit,
    owner: Owner,
    shared_forms: HashMap<u64, Span, FormBuild>,
    // The forms stored last, by the low bits of their fingerprints. Nearly
    // every form is one of these, and this table is small enough to stay in
    // the nearest cache while `shared_forms` and the wires it points to are
    // megabytes. Empty until the first form.
    recent_forms: Vec<RecentForm>,
    // The blocks before the last boundary. The circuit's tables hold only
    // what came after it, and index their own entries. Wires keep the
    // positions they have in the whole circuit.
    blocks: projection::Compiler,
    // The blocks that `repeated_block` can copy.
    templates: repeated_blocks::Templates,
    // What `repeated_block` finds the distinct wires of a block's inputs
    // with, kept from one block to the next.
    wire_indices: repeated_blocks::WireIndices,
    // The block of each template in `templates` that this builder's
    // compiler holds, by the template's address: the one this builder
    // built, or its first copy of another builder's.
    local_blocks: HashMap<usize, usize, FormBuild>,
    // The blocks that are built ahead of this builder, if it was given any.
    prebuilt: Option<repeated_blocks::PrebuiltBlocks>,
    // Whether there was a boundary.
    bounded: bool,
    // Whether no gate follows the last temporary product.
    open_temporary: bool,
    // One bit for each derived wire that depends on a temporary product.
    nonlinear: Vec<u64>,
    // Whether a temporary product depends on another.
    nested: bool,
    alignment: Alignment,
    #[cfg(feature = "benchmark-slab-layout")]
    benchmark_slabs: bool,
    fold_constants: bool,
    block_digest: bool,
    compression_blocks: bool,
    #[cfg(feature = "benchmark-committed-carries")]
    benchmark_committed_carries: bool,
    word_addition_budgets: [usize; 2],
    word_operands: HashMap<AffineBuilder, u32, FormBuild>,
    // How often `word_operands` was read.
    word_operand_uses: usize,
    // The copied blocks whose operands `word_operands` does not hold, in
    // the order of the circuit.
    copies: Vec<repeated_blocks::CopiedBlock>,
    // The word operands that the block being built commits, while
    // `repeated_block` builds one that it may copy later.
    operand_log: Option<repeated_blocks::OperandLog>,
    // The parts that `repeated_part` can repeat.
    parts: repeated_parts::Parts,
    /// The parts that were repeated in the current block.
    replays: repeated_parts::Replays,
    /// Whether the current block is sure to end: it is the block of
    /// [`Self::repeated_block`].
    block_ends: bool,
    // The derived wires, temporary products and gates that the part being
    // built adds, in their order, while `repeated_part` builds one.
    part_log: Option<Vec<u8>>,
}

#[cfg(feature = "std")]
impl BinaryCircuitBuilder {
    /// Construct an empty builder.
    pub fn new() -> Self {
        Self::default()
    }

    /// Group identical projection blocks in the gate and product sumchecks.
    ///
    /// Call [`Self::projection_boundary`] around each repeatable block.
    /// Matching blocks can be grouped even when other blocks separate them.
    /// A group needs at least eight blocks, each with at least 64 gates,
    /// 64 products and no incoming derived wires. Interleaving a group
    /// changes the key digest and requires fresh proofs. The verification
    /// speedup depends on the fraction of work shared and the worker count.
    ///
    /// If no group forms, the circuit keeps its ordinary layout. With a
    /// separated binary witness, the key also tries to interleave grouped
    /// slots at the start of the binary-only region so each group shares
    /// low coordinates in the packed commitment. If packing fails, the
    /// sumchecks stay grouped and the slots keep their ordinary order.
    /// Witness evaluation, slot indices and public bindings are unchanged.
    ///
    /// [`BinaryCircuit::aligned_projection`] reports the groups formed before
    /// packing. [`Self::require_aligned_projection`] makes either fallback
    /// a key construction error.
    pub fn with_aligned_projection(mut self) -> Self {
        self.alignment = Alignment::Preferred;
        self
    }

    /// Like [`Self::with_aligned_projection`], but building the key fails
    /// instead of falling back: when no group forms, for any key layout, or
    /// when a separated binary witness cannot pack the grouped slots because
    /// a grouped block holds a word-addition slot, a group is wider than the
    /// opening rows, or a group would start at a misaligned packed address.
    /// The digest of a key that builds is the same as with
    /// [`Self::with_aligned_projection`].
    pub fn require_aligned_projection(mut self) -> Self {
        self.alignment = Alignment::Required;
        self
    }

    /// Benchmark placing repeated blocks in fixed-offset sumcheck slabs.
    ///
    /// The circuit must use a block digest, temporary products and aligned
    /// witness packing. This layout has its own key digest and proof format.
    #[cfg(feature = "benchmark-slab-layout")]
    pub fn with_benchmark_slab_layout(mut self) -> Self {
        self.benchmark_slabs = true;
        self
    }

    /// Benchmark delegated hashes that commit every carry.
    ///
    /// Gadgets that read [`Self::benchmark_committed_carries`] use another
    /// constraint layout and require a key and proofs for that layout.
    #[cfg(feature = "benchmark-committed-carries")]
    pub fn with_benchmark_committed_carries(mut self) -> Self {
        self.benchmark_committed_carries = true;
        self
    }

    /// Whether delegated hashes use the benchmark layout selected by
    /// [`Self::with_benchmark_committed_carries`].
    #[cfg(feature = "benchmark-committed-carries")]
    pub fn benchmark_committed_carries(&self) -> bool {
        self.benchmark_committed_carries
    }

    /// Hash the circuit into the key digest by its blocks.
    ///
    /// The digest of a key is a hash over every gate of its binary circuit,
    /// and takes most of the time to build a large key. With this option the
    /// digest holds each distinct block of the circuit once, and for every
    /// block which one it is, where it starts and what it imports. That
    /// fixes the same gates in far fewer bytes when blocks repeat, as the
    /// rounds of a hash do.
    ///
    /// The digest then depends on where the blocks end. A circuit built with
    /// other calls to [`Self::projection_boundary`], or with none, has
    /// another digest, where without this option the boundaries leave the
    /// digest as it is. So every party has to build the circuit with the
    /// same boundaries. The option has no effect on a circuit with temporary
    /// products outside an aligned layout, which is not held as blocks.
    pub fn with_block_digest(mut self) -> Self {
        self.block_digest = true;
        self
    }

    /// Enable constant folding in participating hash gadgets.
    ///
    /// This can change the allocated wire layout and the resulting circuit digest.
    pub fn with_constant_folding(mut self) -> Self {
        self.fold_constants = true;
        self
    }

    /// Whether participating hash gadgets should fold constant inputs.
    pub fn folds_constants(&self) -> bool {
        self.fold_constants
    }

    /// Make each compression of a participating hash gadget a block of its
    /// own, between two [`Self::projection_boundary`] calls.
    ///
    /// A circuit of many hashes then holds each distinct compression once
    /// and copies it with [`Self::repeated_block`], where it would build
    /// every one gate by gate into one long block. The gates are the same.
    /// The boundaries are new, so the option can change the layout of an
    /// aligned circuit, and with it the digest and the proofs.
    pub fn with_compression_blocks(mut self) -> Self {
        self.compression_blocks = true;
        self
    }

    /// Whether participating hash gadgets should make each compression a
    /// block of its own.
    pub fn compression_blocks(&self) -> bool {
        self.compression_blocks
    }

    /// Store a form of at most 32 wires whose offsets all pack, which is
    /// the usual case. The offsets are packed once, into a buffer that
    /// serves the fingerprint, the comparison with a stored form and the
    /// stored form itself. `None` for any other form.
    fn store_packed(&mut self, expression: &AffineBuilder) -> Result<Option<Affine>, &'static str> {
        self.store_packed_wires(expression.constant, expression.wires.as_slice())
    }

    /// [`Self::store_packed`] for a form given as its constant and wires.
    pub(super) fn store_packed_wires(
        &mut self,
        constant: bool,
        wires: &[Wire],
    ) -> Result<Option<Affine>, &'static str> {
        use core::hash::Hasher;
        const SHORT: usize = 32;
        let count = wires.len();
        if count > SHORT {
            return Ok(None);
        }
        if count == 0 {
            return Ok(Some(Affine {
                span: Span::new(0..0, constant, &mut self.circuit.wide_spans)?,
                bases: [0; 2],
            }));
        }
        let mut bases = [u32::MAX; 2];
        for &wire in wires.iter() {
            match wire {
                Wire::Witness(index) => bases[0] = bases[0].min(index),
                Wire::Derived(index) => bases[1] = bases[1].min(index),
            }
        }
        let mut packed = [PackedWireOffset(0); SHORT];
        let mut hasher = FormHasher::default();
        hasher.write_usize(count);
        for (slot, &wire) in packed.iter_mut().zip(wires.iter()) {
            let offset = match wire {
                Wire::Witness(index) => Wire::Witness(index - bases[0]),
                Wire::Derived(index) => Wire::Derived(index - bases[1]),
            };
            let Some(offset) = PackedWireOffset::pack(offset) else {
                return Ok(None);
            };
            hasher.write_u32(offset.0);
            *slot = offset;
        }
        let packed = &packed[..count];
        // A fingerprint finds a candidate, and the offsets decide.
        let fingerprint = hasher.finish();
        // A form stored a moment ago is the usual case.
        let recent = (count <= RecentForm::WIRES)
            .then_some(fingerprint as usize & (RecentForm::ENTRIES - 1));
        if let Some(at) = recent {
            if self.recent_forms.is_empty() {
                self.recent_forms = vec![RecentForm::NONE; RecentForm::ENTRIES];
            }
            let form = &self.recent_forms[at];
            if let Some(span) = form.span
                && form.fingerprint == fingerprint
                && usize::from(form.count) == count
                && form.offsets[..count] == *packed
            {
                return Ok(Some(Affine {
                    span: span.with_constant(constant),
                    bases,
                }));
            }
        }
        let existing = self.shared_forms.get(&fingerprint).copied().filter(|span| {
            self.circuit.wire_offsets[span.range(&self.circuit.wide_spans)] == *packed
        });
        let span = match existing {
            Some(span) => span,
            None => {
                let start = self.circuit.wire_offsets.len();
                self.circuit.wire_offsets.extend_from_slice(packed);
                let span = Span::new(start..start + count, false, &mut self.circuit.wide_spans)?;
                self.shared_forms.entry(fingerprint).or_insert(span);
                span
            }
        };
        if let Some(at) = recent {
            let mut offsets = [PackedWireOffset(0); RecentForm::WIRES];
            offsets[..count].copy_from_slice(packed);
            self.recent_forms[at] = RecentForm {
                fingerprint,
                span: Some(span),
                count: count as u8,
                offsets,
            };
        }
        Ok(Some(Affine {
            span: span.with_constant(constant),
            bases,
        }))
    }

    fn store_affine(&mut self, mut expression: AffineBuilder) -> Result<Affine, &'static str> {
        if expression.wires.is_empty() {
            return Ok(Affine {
                span: Span::new(0..0, expression.constant, &mut self.circuit.wide_spans)?,
                bases: [0; 2],
            });
        }
        if let Some(stored) = self.store_packed(&expression)? {
            return Ok(stored);
        }

        // Reuse an ordered list of offsets across expressions at different indices.
        let mut bases = [u32::MAX; 2];
        for &wire in expression.wires.iter() {
            match wire {
                Wire::Witness(index) => bases[0] = bases[0].min(index),
                Wire::Derived(index) => bases[1] = bases[1].min(index),
            }
        }
        for wire in expression.wires.as_mut_slice() {
            match wire {
                Wire::Witness(index) => *index -= bases[0],
                Wire::Derived(index) => *index -= bases[1],
            }
        }
        // A fingerprint finds a candidate. Compare the ordered wire kinds
        // and offsets before reusing its range.
        let fingerprint = self.shared_forms.hasher().hash_one(&expression.wires);
        let existing = self
            .shared_forms
            .get(&fingerprint)
            .filter(|span| {
                let range = span.range(&self.circuit.wide_spans);
                // Packing is one-to-one, so equal packed offsets are equal
                // wires. Only an offset in the side table needs unpacking.
                let stored = &self.circuit.wire_offsets[range.clone()];
                let packed = stored.len() == expression.wires.len()
                    && stored
                        .iter()
                        .zip(expression.wires.iter())
                        .all(|(stored, &wire)| {
                            PackedWireOffset::pack(wire).is_some_and(|wire| wire.0 == stored.0)
                        });
                packed
                    || (!self.circuit.wide_wire_offsets.is_empty()
                        && self
                            .circuit
                            .offsets(range)
                            .eq(expression.wires.iter().copied()))
            })
            .copied();
        let span = if let Some(span) = existing {
            span
        } else {
            let range = self.circuit.store_wires(&expression.wires);
            let span = Span::new(range, false, &mut self.circuit.wide_spans)?;
            self.shared_forms.entry(fingerprint).or_insert(span);
            span
        };
        Ok(Affine {
            span: span.with_constant(expression.constant),
            bases,
        })
    }

    /// Number of slots allocated so far.
    pub fn bit_count(&self) -> usize {
        self.circuit.bits
    }

    /// Check that a wire belongs to this builder or is a shared constant.
    pub fn validate(&self, wire: &BinaryWire) -> Result<(), &'static str> {
        if wire.owner.is_some_and(|owner| owner != self.owner) {
            return Err("binary wire belongs to another builder");
        }
        if wire.value.wires.iter().any(|&wire| match wire {
            Wire::Witness(slot) => slot as usize >= self.circuit.bits,
            Wire::Derived(index) => index as usize >= self.derived_count(),
        }) {
            return Err("binary wire index out of range");
        }
        Ok(())
    }

    /// Number of derived wires, including those in finished blocks.
    fn derived_count(&self) -> usize {
        self.blocks.end.derived + self.circuit.derived.len()
    }

    /// Number of gates, including those in finished blocks.
    fn gate_count(&self) -> usize {
        self.blocks.end.gates + self.circuit.gates.len()
    }

    /// Whether a form reads a temporary product, directly or not.
    fn is_nonlinear(&self, form: &AffineBuilder) -> bool {
        form.wires.iter().any(|wire| match *wire {
            Wire::Witness(_) => false,
            Wire::Derived(index) => self.is_marked(index),
        })
    }

    /// Whether a derived wire depends on a temporary product.
    fn is_marked(&self, index: u32) -> bool {
        let word = self.nonlinear.get(index as usize / 64);
        word.is_some_and(|word| word >> (index % 64) & 1 != 0)
    }

    /// Record that a derived wire depends on a temporary product.
    fn mark_nonlinear(&mut self, index: u32) {
        let word = index as usize / 64;
        if word >= self.nonlinear.len() {
            self.nonlinear.resize(word + 1, 0);
        }
        self.nonlinear[word] |= 1 << (index % 64);
    }

    /// [`Self::mark_nonlinear`] for `first + i` of each bit `i` of `marks`.
    /// A part has a mark for most of its derived wires or for none, so its
    /// marks are moved a word at a time.
    fn mark_nonlinear_from(&mut self, first: u32, marks: &[u64]) {
        // As marking each wire does, make room up to the last mark only.
        let Some(last) = marks.iter().rposition(|&word| word != 0) else {
            return;
        };
        let marks = &marks[..=last];
        let (word, shift) = (first as usize / 64, first % 64);
        let high = shift != 0 && marks[last] >> (64 - shift) != 0;
        let end = word + marks.len() + usize::from(high);
        if self.nonlinear.len() < end {
            self.nonlinear.resize(end, 0);
        }
        for (i, &bits) in marks.iter().enumerate() {
            self.nonlinear[word + i] |= bits << shift;
            if shift != 0 && bits >> (64 - shift) != 0 {
                self.nonlinear[word + i + 1] |= bits >> (64 - shift);
            }
        }
    }

    /// Append a gate, scheduling the derived wires that precede it.
    fn push_gate(&mut self, gate: Gate, factors: Option<[Affine; 2]>) {
        // Each gate allocates a slot, so the gate index also fits u32, and
        // `derive` checks each derived wire's index before adding it.
        let index = self.circuit.gates.len() as u32;
        if let Some(factors) = factors {
            self.circuit.products.push(index);
            self.circuit.product_factors.push(factors);
        }
        if let Some(last) = self.circuit.derived.len().checked_sub(1) {
            let last = last as u32;
            let schedule = &mut self.circuit.derivation_steps;
            if schedule
                .last()
                .is_none_or(|&(_, previous)| previous != last)
            {
                schedule.push((index, last));
            }
        }
        self.circuit.gates.push(gate);
        self.open_temporary = false;
    }

    fn slot(&mut self) -> Result<u32, &'static str> {
        let slot = self
            .circuit
            .bits
            .try_into()
            .map_err(|_| "too many binary slots")?;
        self.circuit.bits = self
            .circuit
            .bits
            .checked_add(1)
            .ok_or("too many binary slots")?;
        Ok(slot)
    }

    fn wire(&self, slot: u32) -> BinaryWire {
        BinaryWire {
            value: AffineBuilder::bit(Wire::Witness(slot)),
            owner: Some(self.owner),
        }
    }

    /// Allocate an input bit, supplied in this method's call order.
    pub fn input(&mut self) -> Result<BinaryWire, &'static str> {
        let slot = self.slot()?;
        self.circuit.inputs.push(slot);
        Ok(self.wire(slot))
    }

    /// Form an affine XOR without allocating a gate.
    pub fn xor(&self, left: &BinaryWire, right: &BinaryWire) -> Result<BinaryWire, &'static str> {
        self.validate(left)?;
        self.validate(right)?;
        left.clone().xor(right)
    }

    /// Retain an affine expression as a single wire without committing another bit.
    ///
    /// A derived wire can be used in later gates and affine expressions. Use
    /// [`Self::assign`] to give it a committed slot when binding it to a field cell.
    pub fn derive(&mut self, wire: BinaryWire) -> Result<BinaryWire, &'static str> {
        self.validate(&wire)?;
        if wire.value.wires.len() <= 1 {
            return Ok(wire);
        }
        let index = self
            .derived_count()
            .try_into()
            .map_err(|_| "too many binary derivations")?;
        if self.is_nonlinear(&wire.value) {
            self.mark_nonlinear(index);
        }
        let affine = self.store_affine(wire.value)?;
        self.circuit.derived.push(affine);
        self.log_step(repeated_parts::DERIVE);
        Ok(BinaryWire {
            value: AffineBuilder::bit(Wire::Derived(index)),
            owner: Some(self.owner),
        })
    }

    /// Derive a temporary bit whose product is checked in a separate masked layer.
    ///
    /// Computes `linear XOR (a AND b)` without committing the resulting bit.
    /// Consume it in a subsequent gate. Use [`Self::assign`] before binding it.
    /// This opts the circuit into an experimental proof format. Proving and
    /// verifying share work across aligned groups of depth-one products.
    /// Nested products always use the full gate tables and fail key generation
    /// if alignment is required.
    /// [`Self::build`] returns an error if no gate follows the last temporary.
    /// Key generation refuses more than 169 nested levels when indexed lookup
    /// tables give the opening its compact work nonces.
    pub fn transient(
        &mut self,
        linear: BinaryWire,
        [a, b]: [BinaryWire; 2],
    ) -> Result<BinaryWire, &'static str> {
        self.validate(&linear)?;
        self.validate(&a)?;
        self.validate(&b)?;
        let idx = self
            .derived_count()
            .try_into()
            .map_err(|_| "too many derivations")?;
        self.nested |= [&linear, &a, &b]
            .iter()
            .any(|wire| self.is_nonlinear(&wire.value));
        self.mark_nonlinear(idx);
        self.open_temporary = true;
        let value = self.store_affine(linear.value)?;
        let factors = [self.store_affine(a.value)?, self.store_affine(b.value)?];
        self.circuit.hidden.push(TemporaryProduct {
            derived_index: self.circuit.derived.len() as u32,
            factors,
        });
        self.circuit.derived.push(value);
        self.log_step(repeated_parts::TRANSIENT);
        Ok(BinaryWire {
            value: AffineBuilder::bit(Wire::Derived(idx)),
            owner: Some(self.owner),
        })
    }

    /// Store a form given as its constant and its wires in their order: what
    /// [`Self::store_affine`] stores for it.
    fn store_wires(&mut self, constant: bool, wires: &[Wire]) -> Result<Affine, &'static str> {
        if wires.is_empty() {
            return Ok(Affine {
                span: Span::new(0..0, constant, &mut self.circuit.wide_spans)?,
                bases: [0; 2],
            });
        }
        if let Some(stored) = self.store_packed_wires(constant, wires)? {
            return Ok(stored);
        }
        self.store_affine(AffineBuilder {
            constant,
            wires: wires.iter().copied().collect(),
        })
    }

    /// [`Self::store_wires`] for a form that is likely the form `last` at
    /// other bases: the one that was stored in its place a step before.
    /// Such a form is the stored one, and is found without its fingerprint.
    fn store_wires_like(
        &mut self,
        constant: bool,
        wires: &[Wire],
        last: &mut LastForm,
    ) -> Result<Affine, &'static str> {
        let count = wires.len();
        if count == 0 || count > LastForm::WIRES {
            return self.store_wires(constant, wires);
        }
        let mut bases = [u32::MAX; 2];
        for &wire in wires {
            match wire {
                Wire::Witness(index) => bases[0] = bases[0].min(index),
                Wire::Derived(index) => bases[1] = bases[1].min(index),
            }
        }
        let mut offsets = [PackedWireOffset(0); LastForm::WIRES];
        for (slot, &wire) in offsets.iter_mut().zip(wires) {
            let offset = match wire {
                Wire::Witness(index) => Wire::Witness(index - bases[0]),
                Wire::Derived(index) => Wire::Derived(index - bases[1]),
            };
            let Some(offset) = PackedWireOffset::pack(offset) else {
                return self.store_wires(constant, wires);
            };
            *slot = offset;
        }
        if let Some(span) = last.span
            && usize::from(last.count) == count
            && last.offsets[..count] == offsets[..count]
        {
            // Storing these offsets again finds the span that storing them
            // before returned.
            return Ok(Affine {
                span: span.with_constant(constant),
                bases,
            });
        }
        let stored = self.store_wires(constant, wires)?;
        *last = LastForm {
            count: count as u8,
            span: Some(stored.span),
            offsets,
        };
        Ok(stored)
    }

    /// Whether a form of these wires reads a temporary product.
    fn reads_temporary(&self, wires: &[Wire]) -> bool {
        wires.iter().any(|wire| match *wire {
            Wire::Witness(_) => false,
            Wire::Derived(index) => self.is_marked(index),
        })
    }

    /// The sum of the words `a` and `b`, of as many bits as `sum`, whose
    /// carries are by turns a temporary product and a gate. A bit of the
    /// sum that is a form of two wires or more is kept as [`Self::derive`]
    /// keeps it.
    ///
    /// It adds what these calls add for each bit `i`, the lowest first,
    /// with a carry that is zero at first:
    ///
    /// ```text
    /// parity = xor(a[i], b[i])
    /// sum[i] = derive(xor(parity, carry))
    /// carry  = transient(a[i], [parity, xor(a[i], carry)])   for an even i
    /// carry  = assign(a[i], Some([parity, xor(a[i], carry)])) for an odd i
    /// ```
    ///
    /// The last bit has no carry. With constant folding, a bit whose carry
    /// and whose bit of `b` are both the constant zero is the bit of `a`.
    /// The forms are made a word at a time here, with no wire copied for
    /// each step and each bit checked once, and the circuit is the same.
    ///
    /// # Errors
    ///
    /// Returns an error for words of other lengths, foreign wires or a
    /// full builder.
    pub fn add_with_temporary_carries(
        &mut self,
        a: &[BinaryWire],
        b: &[BinaryWire],
        sum: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        if a.len() != sum.len() || b.len() != sum.len() {
            return Err("a sum has as many bits as its words");
        }
        fn add(into: &mut Vec<Wire>, wires: &[Wire]) {
            // As `AffineBuilder::xor` does.
            for &wire in wires {
                if let Some(index) = into.iter().position(|&other| other == wire) {
                    into.swap_remove(index);
                } else {
                    into.push(wire);
                }
            }
        }
        /// [`add`] of `wires` to a list that held `first` and has since
        /// gained only wires of `wires`. The wires of a form differ from
        /// each other, so one of `wires` is in the list only if it is in
        /// `first`, which is the shorter search: an operand that is one wire
        /// meets a form of many, and the list grows to that many.
        fn add_to(into: &mut Vec<Wire>, first: &[Wire], wires: &[Wire]) {
            for &wire in wires {
                if first.contains(&wire) {
                    add(into, &[wire]);
                } else {
                    into.push(wire);
                }
            }
        }
        let bits = sum.len();
        // The carry is a constant or one wire.
        let (mut carry_constant, mut carry) = (false, None::<Wire>);
        let mut parity: Vec<Wire> = Vec::new();
        let mut with_carry: Vec<Wire> = Vec::new();
        let mut total: Vec<Wire> = Vec::new();
        let mut linear: Vec<Wire> = Vec::new();
        // The forms of a bit are mostly those of the bit two before it, at
        // other bases: the carry is by turns a derived wire and a slot.
        const LINEAR: usize = 0;
        const PARITY: usize = 1;
        const WITH_CARRY: usize = 2;
        const TOTAL: usize = 3;
        let mut last = [[LastForm::NONE; 4]; 2];
        for i in 0..bits {
            let last = &mut last[i % 2];
            let (left, right) = (&a[i], &b[i]);
            if self.fold_constants
                && carry.is_none()
                && !carry_constant
                && right.constant_value() == Some(false)
            {
                sum[i] = left.clone();
                continue;
            }
            self.validate(left)?;
            self.validate(right)?;
            let (left_constant, left_wires) = (left.value.constant, left.value.wires.as_slice());
            let carried = carry.as_slice();
            // parity = a[i] + b[i]
            parity.clear();
            parity.extend_from_slice(left_wires);
            add_to(&mut parity, left_wires, right.value.wires.as_slice());
            let parity_constant = left_constant ^ right.value.constant;
            // The bit of the sum, with the carry into this bit.
            total.clear();
            total.extend_from_slice(&parity);
            // The carry was made in this call, after every wire of the
            // operands, so no form of theirs has it.
            debug_assert!(carried.iter().all(|carry| !parity.contains(carry)));
            total.extend_from_slice(carried);
            let total_constant = parity_constant ^ carry_constant;
            let owner = left.owner.or(right.owner).or(carry.map(|_| self.owner));
            if i + 1 < bits {
                with_carry.clear();
                with_carry.extend_from_slice(left_wires);
                debug_assert!(carried.iter().all(|carry| !left_wires.contains(carry)));
                with_carry.extend_from_slice(carried);
                let with_carry_constant = left_constant ^ carry_constant;
                if i % 2 == 0 {
                    let index: u32 =
                        (self.derived_count().try_into()).map_err(|_| "too many derivations")?;
                    self.nested |= self.reads_temporary(left_wires)
                        || self.reads_temporary(&parity)
                        || self.reads_temporary(&with_carry);
                    self.mark_nonlinear(index);
                    self.open_temporary = true;
                    let value =
                        self.store_wires_like(left_constant, left_wires, &mut last[LINEAR])?;
                    let factors = [
                        self.store_wires_like(parity_constant, &parity, &mut last[PARITY])?,
                        self.store_wires_like(
                            with_carry_constant,
                            &with_carry,
                            &mut last[WITH_CARRY],
                        )?,
                    ];
                    self.circuit.hidden.push(TemporaryProduct {
                        derived_index: self.circuit.derived.len() as u32,
                        factors,
                    });
                    self.circuit.derived.push(value);
                    self.log_step(repeated_parts::TRANSIENT);
                    (carry_constant, carry) = (false, Some(Wire::Derived(index)));
                } else {
                    // As `assign` does with a factor that is a constant.
                    linear.clear();
                    linear.extend_from_slice(left_wires);
                    let mut linear_constant = left_constant;
                    let mut product = true;
                    if parity.is_empty() {
                        if parity_constant {
                            add(&mut linear, &with_carry);
                            linear_constant ^= with_carry_constant;
                        }
                        product = false;
                    } else if with_carry.is_empty() {
                        if with_carry_constant {
                            add(&mut linear, &parity);
                            linear_constant ^= parity_constant;
                        }
                        product = false;
                    }
                    let stored =
                        self.store_wires_like(linear_constant, &linear, &mut last[LINEAR])?;
                    let factors = if product {
                        Some([
                            self.store_wires_like(parity_constant, &parity, &mut last[PARITY])?,
                            self.store_wires_like(
                                with_carry_constant,
                                &with_carry,
                                &mut last[WITH_CARRY],
                            )?,
                        ])
                    } else {
                        None
                    };
                    let output = self.slot()?;
                    self.push_gate(
                        Gate {
                            output,
                            linear: stored,
                        },
                        factors,
                    );
                    self.log_step(repeated_parts::GATE);
                    (carry_constant, carry) = (false, Some(Wire::Witness(output)));
                }
            }
            // As `derive` does.
            // The bit is written where it goes, field by field: a wire that
            // is made elsewhere and moved is read back while it is written.
            let bit = &mut sum[i];
            if total.len() <= 1 {
                bit.value.constant = total_constant;
                bit.value.wires = match total.first() {
                    Some(&wire) => Wires::one(wire),
                    None => Wires::default(),
                };
                bit.owner = owner;
            } else {
                let index: u32 =
                    (self.derived_count().try_into()).map_err(|_| "too many binary derivations")?;
                if self.reads_temporary(&total) {
                    self.mark_nonlinear(index);
                }
                let affine = self.store_wires_like(total_constant, &total, &mut last[TOTAL])?;
                self.circuit.derived.push(affine);
                self.log_step(repeated_parts::DERIVE);
                bit.value.constant = false;
                bit.value.wires = Wires::one(Wire::Derived(index));
                bit.owner = Some(self.owner);
            }
        }
        Ok(())
    }

    /// Keep the form of `constant` and `wires` as one wire in `bit`, as
    /// [`Self::derive`] keeps it. A form of one wire or none stays a form.
    fn derive_into(
        &mut self,
        constant: bool,
        wires: &[Wire],
        owner: Option<Owner>,
        last: &mut LastForm,
        bit: &mut BinaryWire,
    ) -> Result<(), &'static str> {
        if wires.len() <= 1 {
            bit.set(constant, wires, owner);
            return Ok(());
        }
        let index: u32 =
            (self.derived_count().try_into()).map_err(|_| "too many binary derivations")?;
        if self.reads_temporary(wires) {
            self.mark_nonlinear(index);
        }
        let affine = self.store_wires_like(constant, wires, last)?;
        self.circuit.derived.push(affine);
        self.log_step(repeated_parts::DERIVE);
        bit.set(false, &[Wire::Derived(index)], Some(self.owner));
        Ok(())
    }

    /// Keep each of `wires` that is a form of two wires or more as one
    /// wire, in place: what [`Self::derive`] returns for each, the first
    /// one first. The forms of a word are mostly one form at other wires,
    /// and such a form is stored without its fingerprint.
    ///
    /// # Errors
    ///
    /// Returns an error for foreign wires or a full builder.
    pub fn derive_each(&mut self, wires: &mut [BinaryWire]) -> Result<(), &'static str> {
        let mut last = LastForm::NONE;
        let mut form = Vec::new();
        for bit in wires {
            self.validate(bit)?;
            if bit.value.wires.len() <= 1 {
                continue;
            }
            form.clear();
            form.extend_from_slice(bit.value.wires.as_slice());
            self.derive_into(bit.value.constant, &form, bit.owner, &mut last, bit)?;
        }
        Ok(())
    }

    /// The carry of the bits `x`, `y` and `z`, each a constant and wires,
    /// which is their majority. With constant folding, the carry of two
    /// constants and a bit is the constant if the two are equal, and the
    /// bit otherwise. Any other carry is the gate
    ///
    /// ```text
    /// assign(x, Some([xor(x, y), xor(x, z)]))
    /// ```
    ///
    /// since `(x + y)(x + z) + x` is the majority in characteristic two.
    /// `last` holds the forms of the gate before this one of the sum, and
    /// `forms` is room for its three.
    fn carry_of(
        &mut self,
        [x, y, z]: [(bool, &[Wire]); 3],
        last: &mut [LastForm; 3],
        forms: &mut [Vec<Wire>; 3],
    ) -> Result<CarryOf, &'static str> {
        if self.fold_constants {
            let fixed = |one: bool, other: bool, bit: usize| {
                if one == other {
                    CarryOf::Constant(one)
                } else {
                    CarryOf::Bit(bit)
                }
            };
            match (x.1.is_empty(), y.1.is_empty(), z.1.is_empty()) {
                (true, true, _) => return Ok(fixed(x.0, y.0, 2)),
                (true, _, true) => return Ok(fixed(x.0, z.0, 1)),
                (_, true, true) => return Ok(fixed(y.0, z.0, 0)),
                _ => {}
            }
        }
        let [linear, left, right] = forms;
        left.clear();
        left.extend_from_slice(x.1);
        xor_wires(left, y.1);
        let left_constant = x.0 ^ y.0;
        right.clear();
        right.extend_from_slice(x.1);
        xor_wires(right, z.1);
        let right_constant = x.0 ^ z.0;
        // As `assign` does with a factor that is a constant.
        linear.clear();
        linear.extend_from_slice(x.1);
        let mut linear_constant = x.0;
        let mut product = true;
        if left.is_empty() {
            if left_constant {
                xor_wires(linear, right);
                linear_constant ^= right_constant;
            }
            product = false;
        } else if right.is_empty() {
            if right_constant {
                xor_wires(linear, left);
                linear_constant ^= left_constant;
            }
            product = false;
        }
        let [last_linear, last_left, last_right] = last;
        let stored = self.store_wires_like(linear_constant, linear, last_linear)?;
        let factors = if product {
            Some([
                self.store_wires_like(left_constant, left, last_left)?,
                self.store_wires_like(right_constant, right, last_right)?,
            ])
        } else {
            None
        };
        let output = self.slot()?;
        self.push_gate(
            Gate {
                output,
                linear: stored,
            },
            factors,
        );
        self.log_step(repeated_parts::GATE);
        Ok(CarryOf::Slot(output))
    }

    /// The sum of the words `a` and `b`, of as many bits as `sum`, with a
    /// gate for each carry. A bit of the sum that is a form of two wires or
    /// more is kept as [`Self::derive`] keeps it.
    ///
    /// It adds what these calls add for each bit `i`, the lowest first,
    /// with a carry that is zero at first:
    ///
    /// ```text
    /// bit    = xor(xor(a[i], b[i]), carry)
    /// carry  = assign(carry, Some([xor(carry, a[i]), xor(carry, b[i])]))
    /// sum[i] = derive(bit)
    /// ```
    ///
    /// The last bit has no carry. With constant folding, the carry of two
    /// constants and a bit is the constant if the two are equal and the bit
    /// otherwise, and adds no gate. The forms are made a word at a time
    /// here, with no wire copied for each step and each bit checked once,
    /// and the circuit is the same.
    ///
    /// # Errors
    ///
    /// Returns an error for words of other lengths, foreign wires or a
    /// full builder.
    pub fn add_with_carries(
        &mut self,
        a: &[BinaryWire],
        b: &[BinaryWire],
        sum: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        if a.len() != sum.len() || b.len() != sum.len() {
            return Err("a sum has as many bits as its words");
        }
        let bits = sum.len();
        let mut carry = Carry::default();
        let mut total: Vec<Wire> = Vec::new();
        let mut forms: [Vec<Wire>; 3] = Default::default();
        // The forms of a bit are mostly those of the bit before it, at
        // other wires.
        let mut last = [LastForm::NONE; 3];
        let mut last_total = LastForm::NONE;
        for i in 0..bits {
            let (left, right) = (&a[i], &b[i]);
            self.validate(left)?;
            self.validate(right)?;
            let (left_constant, left_wires) = (left.value.constant, left.value.wires.as_slice());
            let (right_constant, right_wires) =
                (right.value.constant, right.value.wires.as_slice());
            // The bit of the sum, with the carry into this bit.
            total.clear();
            total.extend_from_slice(left_wires);
            xor_wires(&mut total, right_wires);
            xor_wires(&mut total, &carry.wires);
            let total_constant = left_constant ^ right_constant ^ carry.constant;
            let owner = left.owner.or(right.owner).or(carry.owner);
            if i + 1 < bits {
                let of = [
                    (carry.constant, carry.wires.as_slice()),
                    (left_constant, left_wires),
                    (right_constant, right_wires),
                ];
                match self.carry_of(of, &mut last, &mut forms)? {
                    CarryOf::Constant(constant) => {
                        carry.constant = constant;
                        carry.wires.clear();
                        carry.owner = None;
                    }
                    // The carry stays.
                    CarryOf::Bit(0) => {}
                    CarryOf::Bit(bit) => {
                        let bit = if bit == 1 { left } else { right };
                        carry.constant = bit.value.constant;
                        carry.wires.clear();
                        carry.wires.extend_from_slice(bit.value.wires.as_slice());
                        carry.owner = bit.owner;
                    }
                    CarryOf::Slot(output) => {
                        carry.constant = false;
                        carry.wires.clear();
                        carry.wires.push(Wire::Witness(output));
                        carry.owner = Some(self.owner);
                    }
                }
            }
            self.derive_into(total_constant, &total, owner, &mut last_total, &mut sum[i])?;
        }
        Ok(())
    }

    /// The carries of the sum of the words `a`, `b` and `c`, each moved to
    /// the bit it is added to: `carries[0]` is zero, and `carries[i]` is
    /// the majority of the bits `i - 1` of the three. The sum of the three
    /// words is the sum of this word and their XOR.
    ///
    /// It adds what this call adds for each bit `i` but the last, the
    /// lowest first:
    ///
    /// ```text
    /// carries[i + 1] = assign(a[i], Some([xor(a[i], b[i]), xor(a[i], c[i])]))
    /// ```
    ///
    /// With constant folding, the carry of two constants and a bit is the
    /// constant if the two are equal and the bit otherwise, and adds no
    /// gate. The forms are made a word at a time here, and the circuit is
    /// the same.
    ///
    /// # Errors
    ///
    /// Returns an error for words of other lengths, foreign wires or a
    /// full builder.
    pub fn carries_of_three(
        &mut self,
        a: &[BinaryWire],
        b: &[BinaryWire],
        c: &[BinaryWire],
        carries: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let bits = carries.len();
        if a.len() != bits || b.len() != bits || c.len() != bits {
            return Err("a sum has as many bits as its words");
        }
        let mut forms: [Vec<Wire>; 3] = Default::default();
        let mut last = [LastForm::NONE; 3];
        if let Some(first) = carries.first_mut() {
            *first = BinaryWire::default();
        }
        for i in 1..bits {
            let of = [&a[i - 1], &b[i - 1], &c[i - 1]];
            for bit in of {
                self.validate(bit)?;
            }
            let forms_of = of.map(|bit| (bit.value.constant, bit.value.wires.as_slice()));
            match self.carry_of(forms_of, &mut last, &mut forms)? {
                CarryOf::Constant(constant) => carries[i] = BinaryWire::constant(constant),
                CarryOf::Bit(bit) => carries[i].clone_from(of[bit]),
                CarryOf::Slot(output) => {
                    carries[i].set(false, &[Wire::Witness(output)], Some(self.owner));
                }
            }
        }
        Ok(())
    }

    /// Allocate a gate computing the AND of two bits or affine expressions.
    pub fn and(
        &mut self,
        left: &BinaryWire,
        right: &BinaryWire,
    ) -> Result<BinaryWire, &'static str> {
        self.assign(BinaryWire::default(), Some([left.clone(), right.clone()]))
    }

    /// Allocate a gate computing `linear + left * right` in characteristic two.
    ///
    /// Omitting the product allocates an affine gate. Constant factors are folded
    /// into the linear expression, retaining the same allocated output slot.
    pub fn assign(
        &mut self,
        linear: BinaryWire,
        product: Option<[BinaryWire; 2]>,
    ) -> Result<BinaryWire, &'static str> {
        self.validate(&linear)?;
        if let Some([left, right]) = &product {
            self.validate(left)?;
            self.validate(right)?;
        }
        let mut linear = linear.value;
        let mut product = product.map(|[left, right]| [left.value, right.value]);
        if let Some([left, right]) = &product {
            if left.wires.is_empty() {
                if left.constant {
                    linear = linear.xor(right);
                }
                product = None;
            } else if right.wires.is_empty() {
                if right.constant {
                    linear = linear.xor(left);
                }
                product = None;
            }
        }
        let linear = self.store_affine(linear)?;
        let product = product
            .map(|[left, right]| -> Result<_, &'static str> {
                Ok([self.store_affine(left)?, self.store_affine(right)?])
            })
            .transpose()?;
        let output = self.slot()?;
        self.push_gate(Gate { output, linear }, product);
        self.log_step(repeated_parts::GATE);
        Ok(self.wire(output))
    }

    /// Return a checked slot index for an input or allocated gate output.
    ///
    /// An unassigned affine expression is not a slot. Allocate it with `assign`
    /// before using it in a contiguous group of bound bits.
    pub fn wire_index(&self, wire: &BinaryWire) -> Result<usize, &'static str> {
        self.validate(wire)?;
        match (wire.value.constant, wire.value.wires.as_slice()) {
            (false, [Wire::Witness(slot)]) => Ok(*slot as usize),
            _ => Err("binary wire is not an allocated slot"),
        }
    }

    /// Bind contiguous slots, least-significant bit first, to a field cell.
    ///
    /// Widths from one through `Fp::NUM_BITS` are accepted, including a full-width
    /// canonical field representation. Field-relation compilation must enforce
    /// that a full-width value is below the modulus, not just equal modulo it.
    /// Repeated or noncontiguous slots and unassigned affine forms are rejected.
    pub fn bind(&mut self, cell: CellAddress, wires: &[BinaryWire]) -> Result<(), &'static str> {
        self.bind_with_context(cell, wires, &[])
    }

    /// Bind wires as in [`Self::bind`], checking at key generation that `context`
    /// matches the one declared by the field circuit for this column.
    ///
    /// Use the same parameters here as in the operation that produced the wires.
    /// See [`ConstraintSystem::require_binary_binding_with_context`].
    ///
    /// [`ConstraintSystem::require_binary_binding_with_context`]: halo2_proofs::plonk::ConstraintSystem::require_binary_binding_with_context
    pub fn bind_with_context(
        &mut self,
        cell: CellAddress,
        wires: &[BinaryWire],
        context: &[u8],
    ) -> Result<(), &'static str> {
        if wires.is_empty() || wires.len() > Fp::NUM_BITS as usize {
            return Err("binary binding width must be between 1 and Fp::NUM_BITS");
        }
        let start = self.wire_index(&wires[0])?;
        for (offset, wire) in wires.iter().enumerate() {
            if self.wire_index(wire)? != start + offset {
                return Err("binary binding slots must be contiguous");
            }
        }
        self.circuit.bind_range(cell, start, wires.len(), context)
    }

    /// Name the cell of every binding made so far, in the order they were
    /// made, in place of the cell each was made with.
    ///
    /// The gates of a circuit do not depend on which cells its wires are
    /// bound to. A caller that learns the cells late, from a synthesis of
    /// the field circuit, can build the circuit meanwhile with any cells and
    /// name the right ones here.
    ///
    /// # Errors
    ///
    /// Returns an error, and changes nothing, unless there is one cell for
    /// each binding.
    pub fn set_bound_cells(&mut self, cells: &[CellAddress]) -> Result<(), &'static str> {
        if cells.len() != self.circuit.bindings.len() {
            return Err("one cell is needed for each binding");
        }
        for (binding, &cell) in self.circuit.bindings.iter_mut().zip(cells) {
            binding.cell = cell;
        }
        Ok(())
    }

    /// The word additions of two and of three operands that the circuit can
    /// still take, as [`Self::with_word_additions`] set them and the
    /// additions since have left them.
    pub fn word_additions_left(&self) -> [usize; 2] {
        self.word_addition_budgets
    }

    /// The cell of every binding made so far, in the order they were made.
    pub fn bound_cells(&self) -> impl Iterator<Item = CellAddress> + '_ {
        self.circuit.bindings.iter().map(|binding| binding.cell)
    }

    /// Append `other` as the part of the circuit that follows this one.
    ///
    /// The circuit is the one that results from building the gates of
    /// `other` here, after what this builder holds, provided that:
    ///
    /// * this builder is at a [`Self::projection_boundary`], with no input
    ///   or gate after it;
    /// * `other` was made with the options of this builder, reads no wire of
    ///   this builder, and has no word addition or word operand;
    /// * this builder would have refused it the same word additions, which
    ///   the caller knows from [`Self::word_additions_left`].
    ///
    /// Such a part can be built on another thread.
    ///
    /// # Errors
    ///
    /// Returns an error, and changes nothing, if the first two conditions do
    /// not hold or the circuit would be too large.
    pub fn append(&mut self, mut other: Self) -> Result<(), &'static str> {
        let end = self.blocks.end;
        if self.circuit.bits != end.bits
            || !self.circuit.gates.is_empty()
            || !self.circuit.derived.is_empty()
            || self.open_temporary
            || self.operand_log.is_some()
        {
            return Err("a part is appended at a projection boundary");
        }
        if (self.alignment != other.alignment)
            || [
                self.fold_constants,
                self.block_digest,
                self.compression_blocks,
            ] != [
                other.fold_constants,
                other.block_digest,
                other.compression_blocks,
            ]
        {
            return Err("a part is built with the options of the circuit");
        }
        if !other.circuit.additions.is_empty()
            || !other.word_operands.is_empty()
            || other.operand_log.is_some()
        {
            return Err("an appended part has no word additions");
        }
        let fits = |a: usize, b: usize| {
            a.checked_add(b)
                .is_some_and(|sum| u32::try_from(sum).is_ok())
        };
        if !fits(end.bits, other.circuit.bits) || !fits(end.derived, other.derived_count()) {
            return Err("too many binary slots or derivations");
        }
        // The tables of `other` are read here.
        other.fill_parts()?;
        let [slot, derived] = [end.bits as u32, end.derived as u32];
        // A form names its wires from the first of each kind, and has no
        // first of a kind that it has no wire of.
        let moved = |form: &mut Affine| {
            for (base, by) in form.bases.iter_mut().zip([slot, derived]) {
                if *base != u32::MAX {
                    *base += by;
                }
            }
        };
        // The tables of `other` hold its last, open block. They index their
        // own entries, and name wires by their place in the whole circuit.
        let part = &mut other.circuit;
        for gate in &mut part.gates {
            gate.output += slot;
            moved(&mut gate.linear);
        }
        part.product_factors.iter_mut().flatten().for_each(moved);
        part.derived.iter_mut().for_each(moved);
        for product in &mut part.hidden {
            product.factors.iter_mut().for_each(moved);
        }
        for binding in &mut part.bindings {
            binding.start += end.bits;
        }
        self.mark_nonlinear_from(derived, &other.nonlinear);
        let circuit = &mut self.circuit;
        circuit.gates = core::mem::take(&mut part.gates);
        circuit.products = core::mem::take(&mut part.products);
        circuit.product_factors = core::mem::take(&mut part.product_factors);
        circuit.derived = core::mem::take(&mut part.derived);
        circuit.hidden = core::mem::take(&mut part.hidden);
        circuit.derivation_steps = core::mem::take(&mut part.derivation_steps);
        // The forms of those tables are in the wire tables of `other`. This
        // builder had none left to keep: its own tables were empty.
        circuit.wire_offsets = core::mem::take(&mut part.wire_offsets);
        circuit.wide_wire_offsets = core::mem::take(&mut part.wide_wire_offsets);
        circuit.wide_spans = core::mem::take(&mut part.wide_spans);
        self.shared_forms = core::mem::take(&mut other.shared_forms);
        // The forms stored lately were in this builder's own wire tables.
        self.recent_forms = core::mem::take(&mut other.recent_forms);
        // And so were the forms of the parts that it could repeat.
        self.parts.clear();
        self.replays.clear();
        circuit.bits = end.bits + part.bits;
        circuit
            .inputs
            .extend(part.inputs.iter().map(|input| input + slot));
        circuit.bindings.append(&mut part.bindings);
        self.blocks.append(core::mem::take(&mut other.blocks));
        self.bounded |= other.bounded;
        self.nested |= other.nested;
        self.open_temporary = other.open_temporary;
        self.word_operand_uses += other.word_operand_uses;
        Ok(())
    }

    /// End the current block of a circuit made of repeated subcircuits.
    ///
    /// Call between them, such as after each hash compression. The circuit
    /// then holds one copy of the blocks that repeat, both while it is built
    /// and in the key, and it is proved and verified from those copies.
    /// Smaller blocks bound temporary storage but can require more cross-block
    /// reads. Without alignment, multiple workers can overlap two batches of
    /// up to eight blocks. Independent blocks can finish together. Workers
    /// gather updates to final slots in place once all substitutions have
    /// finished. The plan caches the routing and one schedule per batch width
    /// used, up to eight. Concurrent proofs and verifications share this
    /// metadata. Each has its own weights.
    /// Boundaries affect the digest and proof only when alignment forms a
    /// group, or with [`Self::with_block_digest`].
    /// Without any calls the verifier retains its ordinary forward evaluation.
    /// A block of 2^31 wires or more makes [`Self::build`] return an error.
    pub fn projection_boundary(&mut self) {
        self.log_step(repeated_parts::BOUNDARY);
        // A block that does not fit stays open, so `build` fails on it too.
        let _ = self.end_block();
    }

    /// Move the current block from the tables to `blocks`. If it does not
    /// fit, return an error and leave the tables as they are.
    fn end_block(&mut self) -> Result<(), &'static str> {
        self.bounded = true;
        // The block is compiled from the steps of its repeated parts where
        // every register of it fits a word of them.
        let registers = 1 + self.circuit.bits + self.derived_count();
        if u32::try_from(registers).is_err() || projection::without_parts() {
            self.fill_parts()?;
        }
        self.blocks
            .push(&self.circuit, &self.replays, &self.parts)
            .ok_or("too many wires between projection boundaries")?;
        self.replays.clear();
        self.circuit.gates.clear();
        self.circuit.products.clear();
        self.circuit.product_factors.clear();
        self.circuit.derived.clear();
        self.circuit.hidden.clear();
        self.circuit.derivation_steps.clear();
        Ok(())
    }

    /// Finish construction, returning an error if the final temporary has
    /// no following gate to schedule its evaluation, or if there are too many
    /// wires between two calls to [`Self::projection_boundary`].
    pub fn build(mut self) -> Result<BinaryCircuit, &'static str> {
        if self.open_temporary {
            return Err("temporary product requires a subsequent gate");
        }
        #[cfg(feature = "benchmark-slab-layout")]
        if self.benchmark_slabs
            && (!self.bounded || self.nested || self.alignment == Alignment::Off)
        {
            return Err("slab layout requires an aligned depth-one block plan");
        }
        self.circuit.alignment = self.alignment;
        if !self.bounded {
            // The circuit is its tables.
            self.fill_parts()?;
            let mut circuit = self.circuit;
            circuit.finish_tables();
            return Ok(circuit);
        }
        // The pieces of the final block need its tables, which `end_block`
        // clears.
        #[cfg(feature = "parallel-projection")]
        if self.alignment != Alignment::Off && !self.nested {
            self.fill_parts()?;
        }
        #[cfg(feature = "parallel-projection")]
        let tail = (self.alignment != Alignment::Off && !self.nested)
            .then(|| projection::Tail::compile(&mut self.circuit, self.blocks.end))
            .flatten();
        self.end_block()?;
        // A block names each block that it imports from in 32 bits.
        if u32::try_from(self.blocks.blocks().len()).is_err() {
            return Err("too many binary blocks");
        }
        let mut plan = self.blocks.finish();
        plan.block_digest = self.block_digest;
        if self.alignment != Alignment::Off && !self.nested {
            plan.align(
                #[cfg(feature = "benchmark-slab-layout")]
                self.benchmark_slabs,
            )?;
            #[cfg(feature = "parallel-projection")]
            if let Some(tail) = tail {
                plan.schedule_tail(tail);
            }
        }
        // Only aligned, depth-one plans can share the projection of
        // temporary products.
        let tables = plan.temporaries != 0 && !plan.is_aligned();
        let circuit = BinaryCircuit {
            bits: self.circuit.bits,
            inputs: self.circuit.inputs,
            bindings: self.circuit.bindings,
            additions: self.circuit.additions,
            alignment: self.alignment,
            projection: Some(Arc::new(plan)),
            ..BinaryCircuit::default()
        };
        Ok(if tables { circuit.expand() } else { circuit })
    }
}

/// One step of the evaluation schedule, as [`BinaryCircuit::walk_forward`] visits it.
#[cfg(feature = "device-key")]
pub(crate) enum Scheduled<'a> {
    /// A gate with its product index and factors, if it has a product.
    Gate {
        index: usize,
        gate: &'a Gate,
        factors: Option<(usize, &'a [Affine; 2])>,
    },
    /// A derived wire's definition, scheduled before the first gate that may use it.
    Derived { index: usize, affine: &'a Affine },
    /// A word addition writing its output and carry slots.
    Addition(&'a word_additions::Addition),
}

impl BinaryCircuit {
    /// Number of gates, also in a plan or after `compact`.
    pub(crate) fn gate_count(&self) -> usize {
        #[cfg(feature = "std")]
        if let Some(plan) = &self.projection {
            return plan.gates;
        }
        self.compact.as_ref().map_or(self.gates.len(), |c| c.gates)
    }

    /// Number of product gates, also in a plan or after `compact`.
    pub(crate) fn product_count(&self) -> usize {
        #[cfg(feature = "std")]
        if let Some(plan) = &self.projection {
            return plan.products;
        }
        self.compact
            .as_ref()
            .map_or(self.products.len(), |c| c.products)
    }

    /// Number of derived wires, also in a plan.
    fn derived_count(&self) -> usize {
        #[cfg(feature = "std")]
        if let Some(plan) = &self.projection {
            return plan.derived;
        }
        self.derived.len()
    }

    /// The same circuit with its gates in tables instead of a plan.
    #[cfg(feature = "std")]
    pub(crate) fn expand(&self) -> Self {
        let Some(plan) = &self.projection else {
            return self.clone();
        };
        let mut circuit = Self {
            bits: self.bits,
            inputs: self.inputs.clone(),
            bindings: self.bindings.clone(),
            additions: self.additions.clone(),
            alignment: self.alignment,
            ..plan.expand()
        };
        circuit.finish_tables();
        circuit
    }

    /// Replace the evaluation schedule by its compressed form. Proving reads
    /// it through the compressed form; verifying needs the uncompacted circuit.
    #[cfg(feature = "device-key")]
    pub(crate) fn compact(&mut self) {
        if self.projection.is_some() {
            *self = self.expand();
        }
        let compact = crate::lowmem::CompactBinary::new(self);
        self.gates = Vec::new();
        self.products = Vec::new();
        self.product_factors = Vec::new();
        self.derived = Vec::new();
        self.derivation_steps = Vec::new();
        self.evaluation = Default::default();
        self.wire_offsets = Vec::new();
        self.wide_wire_offsets = HashMap::new();
        self.wide_spans = Vec::new();
        self.inputs = Vec::new();
        self.additions = Vec::new();
        self.compact = Some(Box::new(compact));
    }

    /// Visit the evaluation schedule of `evaluate_recording_products` in order.
    #[cfg(feature = "device-key")]
    pub(crate) fn walk_forward<'a>(&'a self, mut visit: impl FnMut(Scheduled<'a>)) {
        let mut additions = self.additions.iter().peekable();
        let mut steps = self.derivation_steps.iter().peekable();
        let mut next_derived = 0;
        let mut product = 0;
        for (index, gate) in self.gates.iter().enumerate() {
            while let Some(addition) = additions.next_if(|add| add.before_gate == index) {
                visit(Scheduled::Addition(addition));
            }
            if let Some(&(_, last)) = steps.next_if(|step| step.0 as usize == index) {
                let end = last as usize + 1;
                for (index, affine) in (next_derived..).zip(&self.derived[next_derived..end]) {
                    visit(Scheduled::Derived { index, affine });
                }
                next_derived = end;
            }
            let factors = (self.products.get(product) == Some(&(index as u32))).then(|| {
                product += 1;
                (product - 1, &self.product_factors[product - 1])
            });
            visit(Scheduled::Gate {
                index,
                gate,
                factors,
            });
        }
        for addition in additions {
            visit(Scheduled::Addition(addition));
        }
    }
}

/// A compacted circuit as a device key's bytes hold it: its slot count, the
/// constants its projection adds and its schedule. Serde reaches
/// [`BinaryCircuit`] only through this module, as the `with` of the relation's
/// field. So the public type has no serde impls, and a key's bytes can't hold
/// a circuit that isn't compacted.
#[cfg(any(feature = "device-key", feature = "device-prover"))]
pub(crate) mod stored {
    use alloc::{boxed::Box, vec::Vec};

    use serde::{Deserialize, Deserializer, Serialize, Serializer, ser::Error};

    use super::BinaryCircuit;
    use crate::lowmem::CompactBinary;

    /// The stored fields, borrowed to write them and owned to read them.
    #[derive(Serialize, Deserialize)]
    struct Fields<Constants, Schedule> {
        bits: usize,
        projected_constants: Constants,
        compact: Schedule,
    }

    /// Write `circuit`, which must be compacted.
    pub(crate) fn serialize<S: Serializer>(
        circuit: &BinaryCircuit,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        let compact = circuit
            .compact
            .as_deref()
            .ok_or_else(|| S::Error::custom("a device key's binary circuit is compacted"))?;
        Fields {
            bits: circuit.bits,
            projected_constants: &circuit.projected_constants,
            compact,
        }
        .serialize(serializer)
    }

    /// Read a compacted circuit.
    pub(crate) fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<BinaryCircuit, D::Error> {
        let Fields {
            bits,
            projected_constants,
            compact,
        } = Fields::<[Vec<u64>; 3], Box<CompactBinary>>::deserialize(deserializer)?;
        Ok(BinaryCircuit {
            bits,
            projected_constants,
            compact: Some(compact),
            ..BinaryCircuit::default()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A sum that is written where it is kept is the sum that is returned:
    /// of constants, of forms that share wires, and of forms too long to be
    /// kept in place.
    #[test]
    fn left_operand_bits_match_individual_reads_across_words() {
        let pairs = 2 * Operands::PAIRS + 7;
        let operands: Operands = (0..pairs)
            .map(|i| [i.count_ones().is_multiple_of(3), i.is_multiple_of(3)])
            .collect();
        for start in 0..=pairs {
            for end in start..=pairs {
                let expected: Vec<_> = (start..end)
                    .step_by(8)
                    .map(|first| {
                        (first..end).take(8).fold(0, |byte, i| {
                            byte | (u8::from(operands.get(i)[0]) << (i - first))
                        })
                    })
                    .collect();
                assert_eq!(operands.left_bits(start..end), expected);
            }
        }
    }

    #[test]
    fn a_sum_made_in_place_is_the_sum_that_is_returned() {
        let mut g = BinaryCircuitBuilder::new();
        let pool: Vec<BinaryWire> = (0..12).map(|_| g.input().unwrap()).collect();
        let mut seed = 0x2545_F491_4F6C_DD1Du64;
        let mut next = move |below: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % below
        };
        let mut form = |wires: u64| {
            (0..wires).fold(BinaryWire::constant(next(2) == 1), |form, _| {
                form.xor(&pool[next(12) as usize]).unwrap()
            })
        };
        for case in 0..4000 {
            let (left, right) = (form(case % 7), form(case / 7 % 9));
            let returned = left.clone().xor(&right).unwrap();
            // Whatever was there before is replaced.
            let mut made = form(case % 6);
            left.xor_into(&right, &mut made).unwrap();
            assert_eq!(made.value, returned.value, "case {case}");
            assert_eq!(made.owner, returned.owner, "case {case}");
        }
        let other = BinaryCircuitBuilder::new().input().unwrap();
        let mut sum = BinaryWire::default();
        assert!(pool[0].xor_into(&other, &mut sum).is_err());
    }

    /// The steps that [`BinaryCircuitBuilder::add_with_temporary_carries`]
    /// stands for, one call for each.
    fn add_with_temporary_carries_by_steps(
        g: &mut BinaryCircuitBuilder,
        a: &[BinaryWire],
        b: &[BinaryWire],
    ) -> Vec<BinaryWire> {
        let mut carry = BinaryWire::default();
        (0..a.len())
            .map(|i| {
                if g.folds_constants()
                    && carry.constant_value() == Some(false)
                    && b[i].constant_value() == Some(false)
                {
                    return a[i].clone();
                }
                let parity = g.xor(&a[i], &b[i]).unwrap();
                let sum = g.xor(&parity, &carry).unwrap();
                if i + 1 < a.len() {
                    let factors = [parity, g.xor(&a[i], &carry).unwrap()];
                    carry = if i % 2 == 0 {
                        g.transient(a[i].clone(), factors).unwrap()
                    } else {
                        g.assign(a[i].clone(), Some(factors)).unwrap()
                    };
                }
                g.derive(sum).unwrap()
            })
            .collect()
    }

    /// A word-sized sum is the circuit that its steps build, whatever its
    /// operands are: constants, slots, forms of many wires that share some,
    /// forms that cancel, and wires that depend on temporary products.
    #[test]
    fn a_sum_with_temporary_carries_is_the_circuit_of_its_steps() {
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = move |below: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % below
        };
        for case in 0..400 {
            let fold = case % 2 == 0;
            let width = [8usize, 32, 64][case % 3];
            // Every fourth circuit has forms of more wires than the kernel
            // keeps of the form it stored last.
            let wires: u64 = if case % 4 == 3 { 96 } else { 24 };
            let picks: Vec<u64> = (0..4096).map(|_| next(1 << 32)).collect();
            let build = |by_steps: bool| {
                let mut at = 0;
                let mut pick = |below: u64| {
                    at += 1;
                    picks[at % picks.len()] % below
                };
                let mut g = BinaryCircuitBuilder::new();
                if fold {
                    g = g.with_constant_folding();
                }
                let pool: Vec<BinaryWire> = (0..wires).map(|_| g.input().unwrap()).collect();
                // A word of bits of every kind.
                let word = |g: &mut BinaryCircuitBuilder, pick: &mut dyn FnMut(u64) -> u64| {
                    (0..width)
                        .map(|_| match pick(10) {
                            0 => BinaryWire::constant(false),
                            1 => BinaryWire::constant(true),
                            2 | 3 => pool[pick(wires) as usize].clone(),
                            4 => pool[pick(wires) as usize]
                                .clone()
                                .xor(&BinaryWire::constant(true))
                                .unwrap(),
                            5 => {
                                let form = (0..2 + pick(3))
                                    .fold(BinaryWire::default(), |form, _| {
                                        form.xor(&pool[pick(wires) as usize]).unwrap()
                                    });
                                g.derive(form).unwrap()
                            }
                            6 => {
                                let (x, y) = (pick(wires) as usize, pick(wires) as usize);
                                g.transient(pool[x].clone(), [pool[y].clone(), pool[x].clone()])
                                    .unwrap()
                            }
                            _ => (0..1 + pick(2 * wires)).fold(BinaryWire::default(), |form, _| {
                                form.xor(&pool[pick(wires) as usize]).unwrap()
                            }),
                        })
                        .collect::<Vec<_>>()
                };
                let mut a = word(&mut g, &mut pick);
                let mut forms = Vec::new();
                for _ in 0..3 {
                    let b = word(&mut g, &mut pick);
                    a = if by_steps {
                        add_with_temporary_carries_by_steps(&mut g, &a, &b)
                    } else {
                        let mut sum = vec![BinaryWire::default(); width];
                        g.add_with_temporary_carries(&a, &b, &mut sum).unwrap();
                        sum
                    };
                    forms.extend(a.iter().map(|bit| (bit.value.clone(), bit.owner.is_some())));
                    // Mix the sum with itself, so that later operands are forms.
                    a = (0..width)
                        .map(|i| a[i].clone().xor(&a[(i + 5) % width]).unwrap())
                        .collect();
                }
                // A gate after the last temporary product.
                for bit in a {
                    g.assign(bit, None).unwrap();
                }
                let (nested, bits) = (g.nested, g.bit_count());
                let circuit = g.build().unwrap();
                let mut state = blake2s_simd::State::new();
                circuit.absorb(&mut state);
                (
                    state.finalize(),
                    forms,
                    nested,
                    bits,
                    circuit.wire_offsets.len(),
                )
            };
            assert!(build(true) == build(false), "case {case}");
        }
    }

    /// The gate or the folded bit that [`BinaryCircuitBuilder::carry_of`]
    /// stands for.
    fn carry_by_steps(
        g: &mut BinaryCircuitBuilder,
        a: &BinaryWire,
        b: &BinaryWire,
        c: &BinaryWire,
    ) -> BinaryWire {
        if g.folds_constants() {
            let fixed = |x, y, remaining: &BinaryWire| {
                if x == y {
                    BinaryWire::constant(x)
                } else {
                    remaining.clone()
                }
            };
            match (a.constant_value(), b.constant_value(), c.constant_value()) {
                (Some(x), Some(y), _) => return fixed(x, y, c),
                (Some(x), _, Some(y)) => return fixed(x, y, b),
                (_, Some(x), Some(y)) => return fixed(x, y, a),
                _ => {}
            }
        }
        let factors = [a.clone().xor(b).unwrap(), a.clone().xor(c).unwrap()];
        g.assign(a.clone(), Some(factors)).unwrap()
    }

    /// The steps that [`BinaryCircuitBuilder::add_with_carries`] stands
    /// for, one call for each.
    fn add_with_carries_by_steps(
        g: &mut BinaryCircuitBuilder,
        a: &[BinaryWire],
        b: &[BinaryWire],
    ) -> Vec<BinaryWire> {
        let mut carry = BinaryWire::default();
        (0..a.len())
            .map(|i| {
                let sum = a[i].clone().xor(&b[i]).unwrap().xor(&carry).unwrap();
                if i + 1 < a.len() {
                    carry = carry_by_steps(g, &carry, &a[i], &b[i]);
                }
                g.derive(sum).unwrap()
            })
            .collect()
    }

    /// A word of bits of every kind: constants, slots, inverted slots,
    /// derived wires, temporary products, and forms of many wires that
    /// share some and cancel some. `pick(n)` is a number below `n`.
    fn mixed_word(
        g: &mut BinaryCircuitBuilder,
        pool: &[BinaryWire],
        width: usize,
        pick: &mut dyn FnMut(u64) -> u64,
    ) -> Vec<BinaryWire> {
        let any = |pick: &mut dyn FnMut(u64) -> u64| pool[pick(pool.len() as u64) as usize].clone();
        (0..width)
            .map(|_| match pick(12) {
                0 | 1 => BinaryWire::constant(false),
                2 => BinaryWire::constant(true),
                3..=5 => any(&mut *pick),
                6 => any(&mut *pick).xor(&BinaryWire::constant(true)).unwrap(),
                7 => {
                    let form = (0..2 + pick(3)).fold(BinaryWire::default(), |form, _| {
                        form.xor(&any(&mut *pick)).unwrap()
                    });
                    g.derive(form).unwrap()
                }
                8 => {
                    let (x, y) = (any(&mut *pick), any(&mut *pick));
                    g.transient(x.clone(), [y, x]).unwrap()
                }
                9 => any(&mut *pick).xor(&any(&mut *pick)).unwrap(),
                _ => (0..1 + pick(40)).fold(BinaryWire::constant(pick(2) == 1), |form, _| {
                    form.xor(&any(&mut *pick)).unwrap()
                }),
            })
            .collect()
    }

    /// The sums of words with a gate for each carry, the carries of three
    /// words, and the bits of a word kept as wires are the circuit that
    /// their steps build, whatever the words are.
    #[test]
    fn sums_with_carries_are_the_circuit_of_their_steps() {
        let mut seed = 0xD1B5_4A32_D192_ED03u64;
        let mut next = move |below: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % below
        };
        for case in 0..600 {
            let fold = case % 2 == 0;
            let width = [1usize, 8, 32, 64][case % 4];
            let picks: Vec<u64> = (0..8192).map(|_| next(1 << 32)).collect();
            let build = |by_steps: bool| {
                let mut at = 0;
                let mut pick = |below: u64| {
                    at += 1;
                    picks[at % picks.len()] % below
                };
                let mut g = BinaryCircuitBuilder::new();
                if fold {
                    g = g.with_constant_folding();
                }
                let pool: Vec<BinaryWire> = (0..24).map(|_| g.input().unwrap()).collect();
                let mut forms = Vec::new();
                let mut a = mixed_word(&mut g, &pool, width, &mut pick);
                for round in 0..4 {
                    let mut b = mixed_word(&mut g, &pool, width, &mut pick);
                    let c = mixed_word(&mut g, &pool, width, &mut pick);
                    // Name a word as the wires of its bits.
                    if by_steps {
                        for bit in &mut b {
                            *bit = g.derive(core::mem::take(bit)).unwrap();
                        }
                    } else {
                        g.derive_each(&mut b).unwrap();
                    }
                    forms.extend(b.iter().map(|bit| (bit.value.clone(), bit.owner.is_some())));
                    // A sum of two words, with the sum itself in a later round.
                    let two = if round % 2 == 0 { &b } else { &a };
                    let sum = if by_steps {
                        add_with_carries_by_steps(&mut g, &a, two)
                    } else {
                        let mut sum = vec![BinaryWire::default(); width];
                        g.add_with_carries(&a, two, &mut sum).unwrap();
                        sum
                    };
                    forms.extend(
                        sum.iter()
                            .map(|bit| (bit.value.clone(), bit.owner.is_some())),
                    );
                    // The carries of three words, and the sum of the three.
                    let carries = if by_steps {
                        (0..width)
                            .map(|i| match i {
                                0 => BinaryWire::default(),
                                _ => carry_by_steps(&mut g, &sum[i - 1], &b[i - 1], &c[i - 1]),
                            })
                            .collect()
                    } else {
                        let mut carries = vec![BinaryWire::constant(true); width];
                        g.carries_of_three(&sum, &b, &c, &mut carries).unwrap();
                        carries
                    };
                    forms.extend(
                        carries
                            .iter()
                            .map(|bit| (bit.value.clone(), bit.owner.is_some())),
                    );
                    let parity: Vec<BinaryWire> = (0..width)
                        .map(|i| sum[i].clone().xor(&b[i]).unwrap().xor(&c[i]).unwrap())
                        .collect();
                    a = if by_steps {
                        add_with_carries_by_steps(&mut g, &parity, &carries)
                    } else {
                        let mut sum = vec![BinaryWire::default(); width];
                        g.add_with_carries(&parity, &carries, &mut sum).unwrap();
                        sum
                    };
                    forms.extend(a.iter().map(|bit| (bit.value.clone(), bit.owner.is_some())));
                    // Mix the sum with itself, so that later operands are forms.
                    a = (0..width)
                        .map(|i| a[i].clone().xor(&a[(i + 5) % width]).unwrap())
                        .collect();
                }
                // A gate after the last temporary product.
                for bit in a {
                    g.assign(bit, None).unwrap();
                }
                let (nested, bits) = (g.nested, g.bit_count());
                let circuit = g.build().unwrap();
                let mut state = blake2s_simd::State::new();
                circuit.absorb(&mut state);
                (
                    state.finalize(),
                    forms,
                    nested,
                    bits,
                    circuit.wire_offsets.len(),
                )
            };
            assert!(build(true) == build(false), "case {case}");
        }
        // Words of other lengths and wires of another builder are refused.
        let mut g = BinaryCircuitBuilder::new();
        let word: Vec<BinaryWire> = (0..4).map(|_| g.input().unwrap()).collect();
        let other = vec![BinaryCircuitBuilder::new().input().unwrap(); 4];
        let mut sum = vec![BinaryWire::default(); 4];
        assert!(g.add_with_carries(&word[..3], &word, &mut sum).is_err());
        assert!(g.add_with_carries(&word, &other, &mut sum).is_err());
        assert!(
            g.carries_of_three(&word, &word, &word[..3], &mut sum)
                .is_err()
        );
        assert!(g.carries_of_three(&word, &other, &word, &mut sum).is_err());
        assert!(g.derive_each(&mut other.clone()).is_err());
    }

    /// A word whose bits are committed as the operands of a word addition
    /// in one call is the word whose bits are committed one by one, and a
    /// word addition commits its operands as committing each ahead of it
    /// does.
    #[test]
    fn word_operands_committed_as_a_word_are_those_committed_one_by_one() {
        fn build<const N: usize>(picks: &[u64], fold: bool, by_steps: bool) -> impl PartialEq {
            let mut at = 0;
            let mut pick = |below: u64| {
                at += 1;
                picks[at % picks.len()] % below
            };
            let mut g = BinaryCircuitBuilder::new();
            if fold {
                g = g.with_constant_folding();
            }
            let pool: Vec<BinaryWire> = (0..24).map(|_| g.input().unwrap()).collect();
            let mut word = |g: &mut BinaryCircuitBuilder| -> [BinaryWire; N] {
                let bits = mixed_word(g, &pool, N, &mut pick);
                core::array::from_fn(|i| bits[i].clone())
            };
            let mut forms = Vec::new();
            let mut a = word(&mut g);
            for round in 0..3 {
                let (mut b, c) = (word(&mut g), word(&mut g));
                if by_steps {
                    for bit in &mut b {
                        *bit = g.commit_word_operand(core::mem::take(bit)).unwrap();
                    }
                } else {
                    g.commit_word_operands(&mut b).unwrap();
                }
                forms.extend(b.iter().map(|bit| (bit.value.clone(), bit.owner.is_some())));
                let words = if round % 2 == 0 {
                    vec![&a, &b, &c]
                } else {
                    vec![&a, &c]
                };
                if by_steps {
                    for bit in words.iter().copied().flatten() {
                        g.commit_word_operand(bit.clone()).unwrap();
                    }
                }
                let sum = g.add_words(&words).unwrap();
                forms.extend(
                    sum.iter()
                        .map(|bit| (bit.value.clone(), bit.owner.is_some())),
                );
                // Mix the sum with a word, so that later operands are forms.
                a = core::array::from_fn(|i| sum[i].clone().xor(&b[(i + 5) % N]).unwrap());
            }
            // A gate after the last temporary product.
            for bit in a {
                g.assign(bit, None).unwrap();
            }
            let bits = g.bit_count();
            let circuit = g.build().unwrap();
            let mut state = blake2s_simd::State::new();
            circuit.absorb(&mut state);
            (state.finalize(), forms, bits, circuit.wire_offsets.len())
        }
        let mut seed = 0xA076_1D64_78BD_642Fu64;
        let mut next = move |below: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % below
        };
        for case in 0..300 {
            let fold = case % 2 == 0;
            let picks: Vec<u64> = (0..8192).map(|_| next(1 << 32)).collect();
            if case % 4 < 2 {
                assert!(build::<32>(&picks, fold, true) == build::<32>(&picks, fold, false));
            } else {
                assert!(build::<64>(&picks, fold, true) == build::<64>(&picks, fold, false));
            }
        }
        let mut g = BinaryCircuitBuilder::new();
        let mut other = vec![BinaryCircuitBuilder::new().input().unwrap(); 4];
        assert!(g.commit_word_operands(&mut other).is_err());
    }

    #[test]
    fn a_collected_list_holds_the_wires_that_pushing_them_gives() {
        // A list of a known length is allocated once if it is long, and a
        // list of an unknown length grows. Both hold the same wires.
        for count in 0..4 * Wires::INLINE as u32 {
            let wire = |i: u32| {
                if i.is_multiple_of(3) {
                    Wire::Derived(i)
                } else {
                    Wire::Witness(i)
                }
            };
            let mut pushed = Wires::default();
            for i in 0..count {
                pushed.push(wire(i));
            }
            let known: Wires = (0..count).map(wire).collect();
            let unknown: Wires = (0..count).filter(|_| true).map(wire).collect();
            assert_eq!(known.as_slice(), pushed.as_slice());
            assert_eq!(unknown.as_slice(), pushed.as_slice());
            assert_eq!(known, pushed);
            let hash = |wires: &Wires| FormBuild::default().hash_one(wires);
            assert_eq!(hash(&known), hash(&pushed));
        }
    }

    #[test]
    fn a_form_keeps_its_wires_in_order_past_the_inline_limit() {
        let hash = |form: &AffineBuilder| FormBuild::default().hash_one(form);
        // XOR in more wires than fit in place, then cancel them one at a
        // time. A plain vector is the model.
        let mut form = AffineBuilder::default();
        let mut model = Vec::new();
        let count = 3 * Wires::INLINE as u32;
        let wire = |i: u32| {
            if i.is_multiple_of(3) {
                Wire::Derived(i)
            } else {
                Wire::Witness(i)
            }
        };
        for i in (0..count).chain((0..count).map(|i| (7 * i + 2) % count)) {
            form = form.xor(&AffineBuilder::bit(wire(i)));
            if let Some(at) = model.iter().position(|&w| w == wire(i)) {
                model.swap_remove(at);
            } else {
                model.push(wire(i));
            }
            assert_eq!(form.wires.as_slice(), model);
            // A form is the same form wherever it keeps its wires.
            let collected = AffineBuilder {
                constant: false,
                wires: model.iter().copied().collect(),
            };
            assert_eq!(form, collected);
            assert_eq!(hash(&form), hash(&collected));
        }
        assert!(form.wires.is_empty());
    }

    #[test]
    fn preserves_packed_and_full_width_wire_offsets() {
        let limit = PackedWireOffset::DERIVED;
        let wires = [
            Wire::Witness(0),
            Wire::Derived(0),
            Wire::Witness(limit - 1),
            Wire::Derived(limit - 2),
            Wire::Derived(limit - 1),
            Wire::Witness(limit),
            Wire::Derived(limit),
            Wire::Witness(u32::MAX),
            Wire::Derived(u32::MAX),
        ];
        let mut circuit = BinaryCircuit::default();
        circuit.store_wires(&[Wire::Witness(7)]);
        let range = circuit.store_wires(&wires);

        assert_eq!(core::mem::size_of::<PackedWireOffset>(), 4);
        assert_eq!(circuit.wide_wire_offsets.len(), 5);
        assert_eq!(range, 1..1 + wires.len());
        assert!(circuit.offsets(range).eq(wires));
    }

    #[test]
    fn shares_translated_lists_with_committed_and_derived_wires() {
        let mut builder = BinaryCircuit::builder();
        let inputs: [_; 6] = core::array::from_fn(|_| builder.input().unwrap());
        for (a, b, reversed) in [(0, 1, false), (2, 3, false), (4, 5, true)] {
            let parity = inputs[a].clone().xor(&inputs[b]).unwrap();
            let derived = builder.derive(parity).unwrap();
            let form = if reversed {
                derived.xor(&inputs[a]).unwrap()
            } else {
                inputs[a].clone().xor(&derived).unwrap()
            };
            builder.assign(form, None).unwrap();
        }
        let circuit = builder.build().unwrap();
        assert_eq!(circuit.gates[0].linear.span, circuit.gates[1].linear.span);
        assert_ne!(circuit.gates[1].linear.span, circuit.gates[2].linear.span);
        let expected = [
            [Wire::Witness(0), Wire::Derived(0)],
            [Wire::Witness(2), Wire::Derived(1)],
            [Wire::Derived(2), Wire::Witness(4)],
        ];
        for (gate, expected) in circuit.gates.iter().zip(expected) {
            assert!(circuit.wires(&gate.linear).eq(expected));
        }
        let inputs = [true, true, false, true, false, false];
        assert_eq!(
            &circuit.evaluate(&inputs).unwrap()[inputs.len()..],
            &[true, true, false]
        );
    }

    #[test]
    fn derived_forms_evaluate_across_committed_gates() {
        let mut builder = BinaryCircuit::builder();
        let a = builder.input().unwrap();
        let b = builder.input().unwrap();
        let parity = builder.derive(a.clone().xor(&b).unwrap()).unwrap();
        assert!(builder.wire_index(&parity).is_err());
        let product = builder.and(&parity, &a).unwrap();
        let shifted = product
            .clone()
            .xor(&parity)
            .unwrap()
            .xor(&BinaryWire::constant(true))
            .unwrap();
        let shifted = builder.derive(shifted).unwrap();
        let output = builder.assign(shifted, None).unwrap();
        let index = builder.wire_index(&output).unwrap();
        let circuit = builder.build().unwrap();
        assert_eq!(circuit.bit_count(), 4);
        assert_eq!(circuit.derived.len(), 2);
        for a in [false, true] {
            for b in [false, true] {
                let bits = circuit.evaluate(&[a, b]).unwrap();
                let parity = a ^ b;
                assert_eq!(bits[index], (parity & a) ^ parity ^ true);
            }
        }
    }

    #[test]
    fn empty_affine_and_product_circuits_evaluate() {
        assert!(BinaryCircuit::default().evaluate(&[]).unwrap().is_empty());
        let mut builder = BinaryCircuit::builder();
        let a = builder.input().unwrap();
        let b = builder.input().unwrap();
        let parity = builder.xor(&a, &b).unwrap();
        let parity = builder.assign(parity, None).unwrap();
        let product = builder.and(&a, &b).unwrap();
        builder.and(&product, &parity).unwrap();
        let indices = [
            builder.wire_index(&parity).unwrap(),
            builder.wire_index(&product).unwrap(),
        ];
        let circuit = builder.build().unwrap();
        for a in [false, true] {
            for b in [false, true] {
                let bits = circuit.evaluate(&[a, b]).unwrap();
                assert_eq!(bits[indices[0]], a ^ b);
                assert_eq!(bits[indices[1]], a & b);
                let mut products = Vec::new();
                let recorded = circuit
                    .evaluate_recording_products(&[a, b], |pair| products.push(pair))
                    .unwrap();
                assert_eq!(recorded, bits);
                assert_eq!(products, [[a, b], [a & b, a ^ b]]);
            }
        }
        assert!(circuit.evaluate(&[true]).is_err());
        assert!(circuit.evaluate(&[true, false, true]).is_err());
        let mut builder = BinaryCircuit::builder();
        builder.assign(BinaryWire::constant(true), None).unwrap();
        let circuit = builder.build().unwrap();
        assert!(circuit.products.is_empty());
        assert_eq!(circuit.evaluate(&[]).unwrap(), [true]);
    }

    #[test]
    fn a_form_reuses_the_stored_wires_of_an_equal_form() {
        let mut b = BinaryCircuitBuilder::new();
        let mut store = |wires: &[Wire]| {
            let form = AffineBuilder {
                constant: false,
                wires: FromIterator::from_iter(wires.iter().copied()),
            };
            let stored = b.store_affine(form).unwrap();
            (stored.span, b.circuit.wire_offsets.len())
        };
        // An offset this large does not pack and goes to the side table.
        let far = PackedWireOffset::DERIVED + 7;
        let near = [Wire::Witness(3), Wire::Derived(9), Wire::Witness(5)];
        let moved = [Wire::Witness(13), Wire::Derived(10), Wire::Witness(15)];
        let reordered = [Wire::Witness(3), Wire::Witness(5), Wire::Derived(9)];
        let wide = [Wire::Witness(3), Wire::Witness(3 + far), Wire::Derived(9)];
        let wide_moved = [Wire::Witness(4), Wire::Witness(4 + far), Wire::Derived(2)];
        let wider = [Wire::Witness(3), Wire::Witness(4 + far), Wire::Derived(9)];

        let (first, len) = store(&near);
        // The same wires at the same distances from the first of each kind.
        assert_eq!(store(&moved), (first, len));
        let (second, len) = store(&reordered);
        assert_ne!(second, first);
        // A form with a wide offset is found again as well, and one that
        // differs only in that offset is not taken for it.
        let (third, len_wide) = store(&wide);
        assert!(third != first && third != second && len_wide > len);
        assert_eq!(store(&wide_moved), (third, len_wide));
        assert_eq!(store(&wide), (third, len_wide));
        let (fourth, len) = store(&wider);
        assert!(fourth != third && len > len_wide);
        assert_eq!(store(&near), (first, len));
        // A form too long for the packed buffer takes the other path, and
        // is found again there too.
        let long: Vec<_> = (0..40).map(|i| Wire::Witness(3 * i + 1)).collect();
        let long_moved: Vec<_> = (0..40).map(|i| Wire::Witness(3 * i + 8)).collect();
        let (fifth, len) = store(&long);
        assert!(fifth != first && fifth != fourth);
        assert_eq!(store(&long_moved), (fifth, len));
    }

    #[test]
    fn a_number_has_one_short_encoding() {
        let decode = |bytes: &[u8]| {
            let (last, rest) = bytes.split_last().unwrap();
            assert!(*last < 0x80 && rest.iter().all(|byte| *byte >= 0x80));
            // No encoding ends in a zero group, except that of zero.
            assert!(*last != 0 || rest.is_empty());
            let groups = bytes.iter().rev();
            groups.fold(0u64, |value, byte| value << 7 | u64::from(byte & 0x7f))
        };
        for (value, len) in [
            (0, 1),
            (1, 1),
            (127, 1),
            (128, 2),
            (16_383, 2),
            (16_384, 3),
            (u64::from(u32::MAX), 5),
            (u64::MAX, 10),
        ] {
            let mut out = Vec::new();
            encode_number(&mut out, value);
            assert_eq!(out.len(), len, "{value}");
            assert_eq!(decode(&out), value);
        }
        // A form's count and constant share a number, and its wires follow.
        let wires = [Wire::Witness(7), Wire::Derived(9)];
        let mut out = Vec::new();
        encode_form(&mut out, true, true, wires.into_iter());
        assert_eq!(out, [5, 0, 7, 0, 0, 0, 1, 9, 0, 0, 0]);
    }

    #[test]
    fn the_digest_changes_with_one_gate_and_not_with_how_a_circuit_is_kept() {
        // A chain of products with derived wires in four blocks, or in none.
        // `flip` changes a constant in one gate.
        let digest = |flip: bool, blocks: bool| {
            let mut b = BinaryCircuitBuilder::new();
            let mut x = b.input().unwrap();
            let y = b.input().unwrap();
            for i in 0..200 {
                let bit = BinaryWire::constant((i % 3 == 0) ^ (flip && i == 137));
                let sum = x.clone().xor(&y).unwrap().xor(&bit).unwrap();
                let left = b.derive(sum).unwrap();
                x = b.assign(x, Some([left, y.clone()])).unwrap();
                if blocks && i % 50 == 49 {
                    b.projection_boundary();
                }
            }
            let mut hash = blake2s_simd::State::new();
            b.build().unwrap().absorb(&mut hash);
            (hash.finalize(), hash.count())
        };
        let kept_as_blocks = digest(false, true);
        assert_eq!(kept_as_blocks, digest(false, false));
        assert_ne!(kept_as_blocks.0, digest(true, true).0);
        // A gate with its derived wire took 74 bytes with eight-byte counts.
        assert!(kept_as_blocks.1 < 200 * 40, "{}", kept_as_blocks.1);
    }

    #[test]
    fn the_digest_of_repeated_blocks_tells_their_circuits_apart() {
        // Nine blocks of the same gates. Each reads an output of an earlier
        // block. A variant changes one thing: a constant in one block, which
        // block a block reads, which output it reads, a temporary product in
        // one block, the number of blocks, or a temporary product in every
        // block, at one of two gates.
        let digest = |by_blocks: bool, variant: usize| {
            let mut b = BinaryCircuitBuilder::new().with_aligned_projection();
            if by_blocks {
                b = b.with_block_digest();
            }
            let y = b.input().unwrap();
            let mut outputs = vec![vec![b.input().unwrap(), b.input().unwrap()]];
            b.projection_boundary();
            let blocks = if variant == 5 { 10 } else { 9 };
            for block in 0..blocks {
                let from = if variant == 2 && block == 4 { 2 } else { block };
                let which = usize::from(variant == 3 && block == 3);
                let mut x = outputs[from][which].clone();
                let mut made = Vec::new();
                for i in 0..70 {
                    let flip = variant == 1 && block == 2 && i == 41;
                    let bit = BinaryWire::constant((i % 3 == 0) ^ flip);
                    let sum = x.clone().xor(&y).unwrap().xor(&bit).unwrap();
                    let temporary = match variant {
                        4 => block == 5 && i == 7,
                        6 => i == 7,
                        7 => i == 8,
                        _ => false,
                    };
                    let left = if temporary {
                        b.transient(sum, [x.clone(), y.clone()]).unwrap()
                    } else {
                        b.derive(sum).unwrap()
                    };
                    x = b.assign(x, Some([left, y.clone()])).unwrap();
                    made.push(x.clone());
                }
                outputs.push(vec![made[69].clone(), made[30].clone()]);
                b.projection_boundary();
            }
            let mut hash = blake2s_simd::State::new();
            b.build().unwrap().absorb(&mut hash);
            hash.finalize()
        };
        let [listed, by_blocks] =
            [false, true].map(|by| (0..8).map(|v| digest(by, v)).collect::<Vec<_>>());
        for a in 0..8 {
            assert_eq!(by_blocks[a], digest(true, a));
            // With a temporary product in every block no aligned layout
            // forms. The circuit is then not held as blocks, and the option
            // has no effect.
            assert_eq!(by_blocks[a] == listed[a], a >= 6, "variant {a}");
            for b in 0..a {
                assert_ne!(listed[a], listed[b], "variants {a} and {b}");
                assert_ne!(by_blocks[a], by_blocks[b], "variants {a} and {b}");
            }
        }
    }

    #[test]
    fn a_digest_by_blocks_depends_on_where_the_blocks_end() {
        // The same gates in blocks of `every` gates.
        let digest = |by_blocks: bool, every: usize| {
            let mut b = BinaryCircuitBuilder::new();
            if by_blocks {
                b = b.with_block_digest();
            }
            let mut x = b.input().unwrap();
            let y = b.input().unwrap();
            for i in 0..120 {
                let sum = b.derive(x.clone().xor(&y).unwrap()).unwrap();
                x = b.assign(x, Some([sum, y.clone()])).unwrap();
                if i % every == every - 1 {
                    b.projection_boundary();
                }
            }
            let mut hash = blake2s_simd::State::new();
            b.build().unwrap().absorb(&mut hash);
            hash.finalize()
        };
        assert_eq!(digest(false, 30), digest(false, 40));
        assert_ne!(digest(true, 30), digest(true, 40));
        assert_eq!(digest(true, 30), digest(true, 30));
    }

    #[test]
    fn foreign_and_invalid_wires_are_rejected_without_mutation() {
        let mut builder = BinaryCircuit::builder();
        let own = builder.input().unwrap();
        let foreign = BinaryCircuit::builder().input().unwrap();
        assert!(builder.xor(&own, &foreign).is_err());
        assert!(own.clone().xor(&foreign).is_err());
        assert!(builder.and(&own, &foreign).is_err());
        assert!(builder.assign(foreign.clone(), None).is_err());
        assert!(builder.bind((0, 0), &[foreign]).is_err());
        let invalid = builder.wire(5);
        assert!(builder.wire_index(&invalid).is_err());
        assert!(builder.assign(invalid, None).is_err());
        assert_eq!(builder.bit_count(), 1);
        assert_eq!(builder.build().unwrap().evaluate(&[true]).unwrap(), [true]);
    }

    #[test]
    fn bindings_accept_full_width_but_require_contiguous_slots() {
        let mut builder = BinaryCircuit::builder();
        let wires: Vec<_> = (0..Fp::NUM_BITS)
            .map(|_| builder.input().unwrap())
            .collect();
        builder.bind((3, 7), &wires).unwrap();
        assert!(builder.bind((3, 8), &[]).is_err());
        assert!(
            builder
                .bind((3, 8), &[wires[1].clone(), wires[0].clone()])
                .is_err()
        );
        let affine = wires[0].clone().xor(&wires[1]).unwrap();
        assert!(builder.bind((3, 8), &[affine]).is_err());
        let extra = builder.input().unwrap();
        let mut too_wide = wires;
        too_wide.push(extra);
        assert!(builder.bind((3, 8), &too_wide).is_err());
        let mut circuit = builder.build().unwrap();
        assert_eq!(circuit.bindings[0].bits, Fp::NUM_BITS as usize);
        assert!(circuit.bind_range((3, 8), usize::MAX, 1, &[]).is_err());
        assert!(circuit.bind_range((3, 8), circuit.bits, 1, &[]).is_err());
        assert!(circuit.bind_range((3, 8), 0, 0, &[]).is_err());
        assert_eq!(circuit.bindings.len(), 1);
    }

    #[test]
    fn absorption_includes_input_order_and_cell_bindings() {
        let mut builder = BinaryCircuit::builder();
        let bit = builder.input().unwrap();
        let unbound = builder.circuit.clone();
        builder.bind((2, 3), &[bit]).unwrap();
        let bound = builder.build().unwrap();
        let digest = |circuit: &BinaryCircuit| {
            let mut hash = blake2s_simd::State::new();
            circuit.absorb(&mut hash);
            hash.finalize()
        };
        assert_ne!(digest(&unbound), digest(&bound));
        let mut changed = bound.clone();
        changed.bindings[0].cell.1 += 1;
        assert_ne!(digest(&bound), digest(&changed));
        let mut builder = BinaryCircuit::builder();
        builder.input().unwrap();
        builder.input().unwrap();
        let ordered = builder.build().unwrap();
        let mut reversed = ordered.clone();
        reversed.inputs.reverse();
        assert_ne!(digest(&ordered), digest(&reversed));
    }

    #[test]
    fn constant_factors_fold_into_affine_gates() {
        let mut builder = BinaryCircuit::builder();
        let input = builder.input().unwrap();
        let true_bit = BinaryWire::constant(true);
        let false_bit = BinaryWire::constant(false);
        builder.and(&input, &true_bit).unwrap();
        builder.and(&false_bit, &input).unwrap();
        builder
            .assign(true_bit.clone(), Some([true_bit, input]))
            .unwrap();
        let circuit = builder.build().unwrap();
        assert!(circuit.products.is_empty());
        for bit in [false, true] {
            assert_eq!(circuit.evaluate(&[bit]).unwrap(), [bit, bit, false, !bit]);
        }
    }
}
