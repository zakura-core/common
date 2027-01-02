//! Lift the Halo2 layout to equations over Pallas itself.

#[cfg(feature = "std")]
mod later;
#[cfg(feature = "std")]
mod products;
#[cfg(feature = "std")]
mod room;
mod separated_binary;
#[cfg(feature = "std")]
mod shaped;
mod split_lookup;

pub(crate) use separated_binary::{BoundBits, SeparatedBinary};
#[cfg(feature = "std")]
use shaped::{CompiledShape, NOT_INTERNED};

use alloc::{
    collections::{BTreeMap, BTreeSet},
    vec,
    vec::Vec,
};
#[cfg(debug_assertions)]
use alloc::{format, string::String};
use core::ops::Range;
#[cfg(feature = "std")]
use std::collections::HashMap;

use ff::{Field, PrimeField};
#[cfg(feature = "std")]
use halo2_proofs::plonk::backend::Assembled;
use pasta_curves::{deferred::DeferredField, pallas::Base as Fp};

use crate::{
    BinaryCircuit, InstanceShape,
    circuit::binary_circuit::{Bits, FormBuild, Operands},
};

use super::layout::{self, Atom, Cell, CellAddress, Expr, Gate, Layout};
#[cfg(test)]
pub(crate) use split_lookup::SelectionRow;

pub(crate) use split_lookup::{
    HIGH_BITS, HIGH_SUBSETS, SELECTION_LOG, SIDE_BITS, SIDE_SUBSETS, SplitSelection,
    monomial_coefficients,
};

type Var = u32;
/// A range of one of a relation's tables. The tables hold fewer than 2^32
/// entries, and half-width offsets halve the equations and products.
pub(crate) type Span = Range<u32>;

fn span(range: &Span) -> Range<usize> {
    range.start as usize..range.end as usize
}

fn offset(len: usize) -> u32 {
    u32::try_from(len).expect("a relation table holds fewer than 2^32 entries")
}
const WORD_BITS: usize = u64::BITS as usize;
const XOR_TABLE_BITS: usize = 4;

#[cfg(test)]
fn word_from_bits(bits: &[bool]) -> u64 {
    debug_assert!(bits.len() <= WORD_BITS);
    let (bytes, tail) = bits.as_chunks::<8>();
    let mut word = 0;
    for (i, &byte) in bytes.iter().enumerate() {
        let lanes = u64::from_le_bytes(byte.map(u8::from));
        // Multiplying moves the low bit of each byte into the top byte,
        // in little-endian bit order.
        let contiguous = lanes.wrapping_mul(0x0102_0408_1020_4080) >> 56;
        word |= contiguous << (i * 8);
    }
    for (i, &bit) in tail.iter().enumerate() {
        word |= u64::from(bit) << (bytes.len() * 8 + i);
    }
    word
}

#[derive(Clone, Copy)]
pub struct WordShape {
    pub bit: usize,
    pub width: u8,
}

impl WordShape {
    fn max(self) -> u128 {
        (1u128 << self.width) - 1
    }
}

pub struct Packed {
    pub words: Vec<u64>,
}

impl Packed {
    #[cfg(test)]
    pub fn new(bits: usize) -> Self {
        Self {
            words: vec![0; bits.div_ceil(64)],
        }
    }

    fn with_words(words: usize) -> Self {
        Self {
            words: vec![0; words],
        }
    }

    #[inline]
    pub(crate) fn bit_in(words: &[u64], index: usize) -> bool {
        words[index / 64] >> (index % 64) & 1 != 0
    }

    pub(crate) fn bit(&self, index: usize) -> bool {
        Self::bit_in(&self.words, index)
    }

    #[inline]
    pub(crate) fn read_words(words: &[u64], at: WordShape) -> u64 {
        let index = at.bit / 64;
        let shift = at.bit % 64;
        let hi = if shift + usize::from(at.width) > 64 {
            words[index + 1] << (64 - shift)
        } else {
            0
        };
        ((words[index] >> shift) | hi) & at.max() as u64
    }

    /// Read `at` as if adjacent bit pairs `(2k, 2k + 1)` in every word were swapped.
    #[inline]
    pub(crate) fn read_words_swapped(words: &[u64], at: WordShape) -> u64 {
        const EVEN: u64 = 0x5555_5555_5555_5555;
        #[inline(always)]
        fn swap(word: u64) -> u64 {
            (word & EVEN) << 1 | (word & !EVEN) >> 1
        }
        let index = at.bit / 64;
        let shift = at.bit % 64;
        let lo = swap(words[index]);
        let hi = if shift + usize::from(at.width) > 64 {
            swap(words[index + 1]) << (64 - shift)
        } else {
            0
        };
        ((lo >> shift) | hi) & at.max() as u64
    }

    pub fn read(&self, at: WordShape) -> u64 {
        Self::read_words(&self.words, at)
    }

    fn write(&mut self, at: WordShape, value: u64) -> Result<(), &'static str> {
        if u128::from(value) > at.max() {
            return Err("integer witness exceeds its width");
        }
        let index = at.bit / 64;
        let shift = at.bit % 64;
        self.words[index] = (self.words[index] & !((at.max() as u64) << shift)) | (value << shift);
        if shift + usize::from(at.width) > 64 {
            let mask = at.max() as u64 >> (64 - shift);
            self.words[index + 1] = (self.words[index + 1] & !mask) | (value >> (64 - shift));
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Value {
    Constant(Fp),
    Var(Var),
}

impl Value {
    pub(crate) fn evaluate(self, values: &[Fp]) -> Fp {
        match self {
            Self::Constant(value) => value,
            Self::Var(var) => values[var as usize],
        }
    }
}

/// A gate as [`Compiler::gate`] compiles it.
#[derive(Default)]
struct CompiledGate {
    /// The polynomial, with each cell where its slot goes.
    poly: Poly,
    /// The cells, in the order that the compiler reads them.
    cells: Vec<Cell>,
}

/// The shapes compiled so far, by everything that [`Compiler::gate`] reads
/// of a gate of a shape. See [`Compiler::shaped_gate`].
#[cfg(feature = "std")]
type CompiledShapes = std::sync::RwLock<
    HashMap<
        Vec<u8>,
        Option<alloc::sync::Arc<CompiledShape>>,
        crate::circuit::binary_circuit::FormBuild,
    >,
>;

/// What working a gate out fills and empties, kept from one gate to the
/// next.
#[cfg(feature = "std")]
#[derive(Default)]
struct Scratch {
    /// What says which compiled shape the gate has.
    key: Vec<u8>,
    /// The cells of the gate in order, each above its number.
    order: Vec<u64>,
    /// What the table of compiled shapes answered when this scratch asked
    /// it, by what it was asked with. The table is behind a lock that all
    /// workers take, and a worker that waits for it sleeps: with more
    /// workers than processors that are free, asking for every gate took
    /// longer than compiling the shapes. A scratch is used with one table.
    asked: HashMap<
        Vec<u8>,
        Option<alloc::sync::Arc<CompiledShape>>,
        crate::circuit::binary_circuit::FormBuild,
    >,
}

/// What the compiler does with a gate, worked out ahead of the compiler's
/// turn at it.
#[cfg(feature = "std")]
enum Sized {
    /// A range of four values: the two bits of the cell are not both set.
    TwoBits(Cell),
    /// A bit, as a constant and the cells it sums.
    Bit(Fp, Vec<(Cell, Fp)>),
    /// Any other gate, compiled if that needs no slot.
    Gate(Option<CompiledGate>),
    /// A gate of a shape that compiles without a slot, and its cells.
    Shaped(alloc::sync::Arc<CompiledShape>, Box<[Cell]>),
    /// A range that the width of a public cell discharges.
    Packed(Cell),
    /// A range that the width of its cell discharges.
    Nothing,
}

#[derive(Clone, Default)]
struct Poly {
    constant: Fp,
    linear: Vec<(Var, Fp)>,
    products: Vec<FactoredProduct<LinearForm, Fp>>,
}

type LinearForm = Vec<(Var, Fp)>;

#[derive(Clone)]
struct FactoredProduct<Form, Scalar> {
    left: Form,
    right: Form,
    extra: Vec<Form>,
    coefficient: Scalar,
}

impl<Form, Scalar> FactoredProduct<Form, Scalar> {
    fn len(&self) -> usize {
        2 + self.extra.len()
    }

    fn forms(&self) -> impl Iterator<Item = &Form> {
        [&self.left, &self.right].into_iter().chain(&self.extra)
    }
}

impl FactoredProduct<LinearForm, Fp> {
    fn scaled(&self, coefficient: Fp) -> Self {
        let mut result = self.clone();
        result.coefficient *= coefficient;
        result
    }

    fn times_linear(&self, form: &LinearForm) -> Self {
        let mut result = self.clone();
        result.extra.push(form.clone());
        result
    }

    fn times_product(&self, other: &Self) -> Self {
        let mut result = self.scaled(other.coefficient);
        result.extra.extend(other.forms().cloned());
        result
    }
}

fn linear_value(terms: impl IntoIterator<Item = (Var, Fp)>, values: &[Fp]) -> Fp {
    terms.into_iter().fold(Fp::ZERO, |sum, (var, weight)| {
        sum + weight * values[var as usize]
    })
}

impl Poly {
    fn value(value: Value) -> Self {
        match value {
            Value::Constant(constant) => Self {
                constant,
                ..Self::default()
            },
            Value::Var(var) => Self {
                linear: vec![(var, Fp::ONE)],
                ..Self::default()
            },
        }
    }

    fn add(mut self, other: Self) -> Self {
        self.constant += other.constant;
        self.linear.extend(other.linear);
        self.products.extend(other.products);
        self
    }

    fn scale(mut self, coefficient: Fp) -> Self {
        self.constant *= coefficient;
        self.linear.iter_mut().for_each(|(_, c)| *c *= coefficient);
        self.products
            .iter_mut()
            .for_each(|term| term.coefficient *= coefficient);
        self
    }

    /// Whether a product of these two is split: the factors that hold
    /// products are first replaced by a slot each.
    ///
    /// An indexed lookup enables factored gates throughout the circuit.
    /// Bound both the expansion of products of sums and the degree of
    /// single-term products. Each distinct degree d needs d terminal
    /// values in the factored sumcheck, all of which need masking.
    /// Splitting at degree eight bounds that cost to 2 + ... + 8 = 35.
    fn splits(a: &Self, b: &Self, factored: bool) -> bool {
        const MAX_EXPANDED_TERMS: usize = 64;
        const MAX_DEGREE: usize = 8;
        !factored
            || a.term_count().saturating_mul(b.term_count()) > MAX_EXPANDED_TERMS
            || a.degree().saturating_add(b.degree()) > MAX_DEGREE
    }

    /// The product of two normalized polynomials, neither a constant.
    fn product(mut a: Self, mut b: Self) -> Self {
        // Each linear form times the constant of the other. Most forms have
        // no constant, and a term with a zero coefficient is one that
        // `normalize` drops whatever it is merged with, so leave those out.
        fn scaled(form: &LinearForm, constant: Fp) -> impl Iterator<Item = (Var, Fp)> + '_ {
            let keep = constant != Fp::ZERO;
            let one = constant == Fp::ONE;
            (form.iter().filter(move |_| keep))
                .map(move |&(var, c)| (var, if one { c } else { c * constant }))
        }
        let linear = scaled(&a.linear, b.constant)
            .chain(scaled(&b.linear, a.constant))
            .collect();
        let mut products = Vec::new();
        if !a.linear.is_empty() && !b.linear.is_empty() {
            // Two affine forms, the usual case, are done with their linear
            // forms after this.
            let last_use = a.products.is_empty() && b.products.is_empty();
            let take = |form: &mut LinearForm| {
                if last_use {
                    core::mem::take(form)
                } else {
                    form.clone()
                }
            };
            products.push(FactoredProduct {
                left: take(&mut a.linear),
                right: take(&mut b.linear),
                extra: Vec::new(),
                coefficient: Fp::ONE,
            });
        }
        // Distribute over sums while retaining each affine factor. These
        // products are evaluated in prover scratch space during sumcheck.
        for term in &a.products {
            if b.constant != Fp::ZERO {
                products.push(term.scaled(b.constant));
            }
            if !b.linear.is_empty() {
                products.push(term.times_linear(&b.linear));
            }
            products.extend(b.products.iter().map(|other| term.times_product(other)));
        }
        for term in &b.products {
            if a.constant != Fp::ZERO {
                products.push(term.scaled(a.constant));
            }
            if !a.linear.is_empty() {
                products.push(term.times_linear(&a.linear));
            }
        }
        Poly {
            constant: a.constant * b.constant,
            linear,
            products,
        }
    }

    /// Put the linear terms in the order of their variables, with one term
    /// for each variable and none that is zero, and drop the zero products.
    fn normalize(&mut self) {
        // Most forms are short and already in order, so sort and merge in
        // place: a map with a node for each term spends its time allocating.
        if !self.linear.is_sorted_by(|a, b| a.0 < b.0) {
            self.linear.sort_by_key(|&(var, _)| var);
            self.linear.dedup_by(|term, kept| {
                let same = term.0 == kept.0;
                if same {
                    kept.1 += term.1;
                }
                same
            });
        }
        self.linear.retain(|&(_, c)| c != Fp::ZERO);
        self.products.retain(|term| term.coefficient != Fp::ZERO);
    }

    // Distribution treats the entire linear form as one factor.
    fn term_count(&self) -> usize {
        self.products.len()
            + usize::from(!self.linear.is_empty())
            + usize::from(self.constant != Fp::ZERO)
    }

    fn degree(&self) -> usize {
        self.products
            .iter()
            .map(FactoredProduct::len)
            .max()
            .unwrap_or_else(|| usize::from(!self.linear.is_empty()))
    }

    fn key(&self) -> Vec<u8> {
        let mut key = self.constant.to_repr().to_vec();
        key.extend_from_slice(&(self.linear.len() as u32).to_le_bytes());
        for (word, coefficient) in &self.linear {
            key.extend_from_slice(&word.to_le_bytes());
            key.extend_from_slice(coefficient.to_repr().as_ref());
        }
        for term in &self.products {
            // Materialized expressions can contain products of different
            // degrees. Frame each product so its factors have a unique parse.
            key.extend_from_slice(&term.len().to_le_bytes());
            for form in term.forms() {
                key.extend_from_slice(&(form.len() as u32).to_le_bytes());
                for (word, coefficient) in form {
                    key.extend_from_slice(&word.to_le_bytes());
                    key.extend_from_slice(coefficient.to_repr().as_ref());
                }
            }
            key.extend_from_slice(term.coefficient.to_repr().as_ref());
        }
        key
    }
}

// Each slot denotes the integer encoded by these bits, reduced into
// Pallas. Bit views can refer to an interval already allocated.
#[derive(Clone, Copy)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Slot {
    // A witness has fewer than 2^32 bits, and a slot at most 255.
    bit: u32,
    width: u16,
}

impl Slot {
    pub(crate) fn new(bit: usize, width: usize) -> Self {
        Self {
            bit: u32::try_from(bit).expect("a witness holds fewer than 2^32 bits"),
            width: u16::try_from(width).expect("a slot is narrower than 2^16 bits"),
        }
    }

    /// The slot's first bit in the packed witness.
    pub(crate) fn bit(self) -> usize {
        self.bit as usize
    }

    pub(crate) fn width(self) -> usize {
        usize::from(self.width)
    }

    pub(crate) fn words(self) -> impl Iterator<Item = WordShape> {
        let (bit, width) = (self.bit(), self.width());
        (0..width).step_by(WORD_BITS).map(move |offset| WordShape {
            bit: bit + offset,
            width: (width - offset).min(WORD_BITS) as u8,
        })
    }

    fn read(self, packed: &Packed) -> Fp {
        let mut limbs = [0; 4];
        for (limb, word) in limbs.iter_mut().zip(self.words()) {
            *limb = packed.read(word);
        }
        Fp::from_raw(limbs)
    }

    fn write(self, packed: &mut Packed, value: Fp) -> Result<(), &'static str> {
        let repr = value.to_repr();
        let limbs = repr.as_chunks::<{ size_of::<u64>() }>().0;
        let limbs = limbs.iter().copied().map(u64::from_le_bytes);
        let width = self.width();
        let mut high = limbs.clone().skip(width / WORD_BITS);
        if high
            .next()
            .is_some_and(|limb| limb >> (width % WORD_BITS) != 0)
            || high.any(|limb| limb != 0)
        {
            return Err("Pallas witness exceeds its packed width");
        }
        for (word, limb) in self.words().zip(limbs) {
            packed.write(word, limb)?;
        }
        Ok(())
    }
}

// The steps run in slot order, so a step names no slot: `Select` sets the
// next slots, one for each of its selectors, and every other step the next
// one.
#[derive(Clone, Copy)]
enum Step {
    /// Read a cell.
    Read(Cell),
    /// Solve the equation of a `Relation::witness_polys` entry for the slot.
    Evaluate(u32),
    /// Multiply the operands of a `Relation::witness_bit_operands` entry.
    BitProduct(u32),
    /// Read bits packed by an earlier field step or by binary evaluation.
    Packed,
    /// Set the selector of a `Relation::witness_selections` entry's row.
    Select(u32),
}

/// A [`Step`] in four bytes: its kind in the low bits and its cell or table
/// index above them. There is a step for almost every slot.
#[derive(Clone, Copy)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct PackedStep(u32);

impl PackedStep {
    const KIND_BITS: u32 = 3;

    fn new(step: Step) -> Result<Self, &'static str> {
        let (kind, index) = match step {
            Step::Read(cell) => (0, cell),
            Step::Evaluate(poly) => (1, poly),
            Step::BitProduct(product) => (2, product),
            Step::Packed => (3, 0),
            Step::Select(selection) => (4, selection),
        };
        if index >> (u32::BITS - Self::KIND_BITS) != 0 {
            return Err("a witness step's index exceeds 29 bits");
        }
        Ok(Self(index << Self::KIND_BITS | kind))
    }

    #[inline]
    fn step(self) -> Step {
        let index = self.0 >> Self::KIND_BITS;
        match self.0 & ((1 << Self::KIND_BITS) - 1) {
            0 => Step::Read(index),
            1 => Step::Evaluate(index),
            2 => Step::BitProduct(index),
            3 => Step::Packed,
            _ => Step::Select(index),
        }
    }
}

/// A slot whose value solves an equation, which holds the slot with
/// coefficient minus one.
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct WitnessPoly {
    equation: u32,
    // The equation's products, in `Relation::witness_products`.
    products: Span,
}

/// Where a product of a [`WitnessPoly`] is, since the witness reads it
/// outside its group.
#[derive(Clone, Copy, Default)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct WitnessProduct {
    product: u32,
    bounds: u32,
    degree: u32,
}

#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct SelectionWitness {
    inputs: Vec<Value>,
    // The table's index in `Relation::witness_tables`.
    table: u32,
    selectors: Vec<Var>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Coefficient(u32);

impl Coefficient {
    /// The index of the coefficient among those of its relation.
    pub(crate) fn index(self) -> u32 {
        self.0
    }

    // Reserve indices for common public coefficients without enlarging a term.
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);
    const NEG_ONE: Self = Self(2);

    fn special() -> [(Self, Fp); 3] {
        [
            (Self::ZERO, Fp::ZERO),
            (Self::ONE, Fp::ONE),
            (Self::NEG_ONE, -Fp::ONE),
        ]
    }
}

#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Equation {
    pub(crate) constant: Coefficient,
    pub(crate) linear: Span,
}

#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy)]
pub(crate) struct Product {
    pub(crate) equation: u32,
    pub(crate) coefficient: Coefficient,
}

/// A run of products of one degree. A product's factors are adjacent forms
/// in the term arena, and `degree + 1` entries of `Relation::factor_bounds`
/// are where they start and end. The entries of a group's products follow
/// one another from `bounds`, so a product holds neither index nor degree.
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct ProductGroup {
    degree: u32,
    products: Span,
    bounds: u32,
}

/// Consecutive slots of a table with a word for each slot, for [`scatter`].
pub(crate) struct Piece<'a> {
    start: usize,
    words: &'a mut [Fp],
}

impl Piece<'_> {
    /// The word of `slot`, if the piece holds it.
    #[inline]
    pub(crate) fn word(&mut self, slot: Var) -> Option<&mut Fp> {
        self.words.get_mut((slot as usize).wrapping_sub(self.start))
    }
}

/// Words of slots that sums are added to.
pub(crate) trait Words {
    /// Adds `value` to the word of `slot`. It is not asked for if these
    /// words do not hold the slot.
    fn add(&mut self, slot: Var, value: impl FnOnce() -> Fp);

    /// Subtracts `value` from the word of `slot`.
    fn sub(&mut self, slot: Var, value: Fp);
}

impl Words for Piece<'_> {
    #[inline]
    fn add(&mut self, slot: Var, value: impl FnOnce() -> Fp) {
        if let Some(word) = self.word(slot) {
            *word += value();
        }
    }

    #[inline]
    fn sub(&mut self, slot: Var, value: Fp) {
        if let Some(word) = self.word(slot) {
            *word -= value;
        }
    }
}

impl Words for &mut [Fp] {
    #[inline]
    fn add(&mut self, slot: Var, value: impl FnOnce() -> Fp) {
        self[slot as usize] += value();
    }

    #[inline]
    fn sub(&mut self, slot: Var, value: Fp) {
        self[slot as usize] -= value;
    }
}

/// What a job of [`scatter_jobs`] adds to the words of slots, kept apart
/// for each piece of the words.
#[cfg(feature = "multicore")]
pub(crate) struct Sorted {
    pieces: Vec<Vec<(Var, Fp)>>,
    /// A piece has two to this power of slots.
    shift: u32,
}

#[cfg(feature = "multicore")]
impl Words for Sorted {
    #[inline]
    fn add(&mut self, slot: Var, value: impl FnOnce() -> Fp) {
        self.pieces[(slot >> self.shift) as usize].push((slot, value()));
    }

    #[inline]
    fn sub(&mut self, slot: Var, value: Fp) {
        self.add(slot, || -value);
    }
}

/// Adds to `words` what `fill` adds for each of the `jobs`.
///
/// [`scatter`] has every worker go through all that is added, which suits
/// sums that cost little to read. Here a worker runs each job once: what the
/// job adds is kept by the piece of the words it falls in, and the pieces
/// are then added up, one to a worker. That suits sums whose values take
/// work, such as the weights of the factors of a product.
#[cfg(feature = "multicore")]
pub(crate) fn scatter_jobs(
    words: &mut [Fp],
    jobs: usize,
    fill: impl Fn(usize, &mut Sorted) + Sync,
) {
    use crate::multicore::{current_num_threads, prelude::*};
    // Fewer slots than this are not worth a piece of their own.
    const MIN_SLOTS: usize = 1 << 12;
    let len = (words.len().div_ceil(current_num_threads()))
        .max(MIN_SLOTS)
        .next_power_of_two();
    let pieces = words.len().div_ceil(len);
    let sorted: Vec<_> = (0..jobs)
        .into_par_iter()
        .map(|job| {
            let mut sorted = Sorted {
                pieces: vec![Vec::new(); pieces],
                shift: len.ilog2(),
            };
            fill(job, &mut sorted);
            sorted.pieces
        })
        .collect();
    words
        .par_chunks_mut(len)
        .enumerate()
        .for_each(|(piece, words)| {
            for job in &sorted {
                for &(slot, value) in &job[piece] {
                    words[slot as usize - piece * len] += value;
                }
            }
        });
}

/// Adds to `words` what `fill` adds to a piece of them, for pieces that
/// together are `words`, one to a worker.
///
/// The sums that weight a relation's slots add a product for every term of
/// its equations and of the factors of its products, each to the word of the
/// term's slot. The terms are in the order of the equations, so the slots of
/// neighbouring terms are anywhere. Every worker goes through all the terms
/// and adds those of its own slots: reading a term costs little beside the
/// multiplication, and field sums do not depend on their order.
pub(crate) fn scatter(words: &mut [Fp], fill: impl Fn(&mut Piece<'_>) + Sync) {
    #[cfg(feature = "multicore")]
    {
        use crate::multicore::{current_num_threads, prelude::*};
        // Fewer slots than this are not worth a second pass over the terms.
        const MIN_SLOTS: usize = 1 << 12;
        let workers = current_num_threads();
        if workers > 1 && words.len() >= 2 * MIN_SLOTS {
            let len = words.len().div_ceil(workers).max(MIN_SLOTS);
            words
                .par_chunks_mut(len)
                .enumerate()
                .for_each(|(piece, words)| {
                    fill(&mut Piece {
                        start: piece * len,
                        words,
                    })
                });
            return;
        }
    }
    fill(&mut Piece { start: 0, words });
}

/// The products of a [`ProductGroup`].
#[derive(Clone, Copy)]
pub(crate) struct ProductRun<'a> {
    /// The number of linear forms each product multiplies.
    pub(crate) degree: usize,
    products: &'a [Product],
    bounds: &'a [u32],
}

impl<'a> ProductRun<'a> {
    pub(crate) fn len(self) -> usize {
        self.products.len()
    }

    /// The run in consecutive pieces of at most `len` products.
    #[cfg(feature = "std")]
    pub(crate) fn pieces(self, len: usize) -> impl Iterator<Item = Self> + use<'a> {
        let bounds = self.bounds.chunks(len * (self.degree + 1));
        (self.products.chunks(len).zip(bounds)).map(move |(products, bounds)| Self {
            degree: self.degree,
            products,
            bounds,
        })
    }

    /// Each product with its factors, as ranges of the term arena.
    pub(crate) fn iter(
        self,
    ) -> impl ExactSizeIterator<Item = (&'a Product, impl ExactSizeIterator<Item = Span> + use<'a>)>
    + use<'a> {
        self.products
            .iter()
            .zip(self.bounds.chunks_exact(self.degree + 1).map(factors))
    }
}

/// The forms between consecutive bounds.
fn factors(bounds: &[u32]) -> impl ExactSizeIterator<Item = Span> + use<'_> {
    bounds.windows(2).map(|bounds| bounds[0]..bounds[1])
}

/// A Boolean multiplication equation, kept in operand order for the
/// quadratic gate sumcheck to combine terms with a shared right factor.
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct BitProduct {
    pub(crate) equation: u32,
    pub(crate) output: Var,
    pub(crate) left: Var,
    pub(crate) right: Var,
}

/// The plain table contains (index, x, y). The tagged table contains
/// (enabled, index, x, y) and has one all-zero disabled row.
#[derive(Clone, Copy)]
pub(crate) enum LookupKind {
    Plain,
    Tagged,
}

impl LookupKind {
    pub(crate) fn columns(self) -> usize {
        match self {
            Self::Plain => 3,
            Self::Tagged => 4,
        }
    }

    fn row_index(self, row: &[Fp; 4]) -> Option<usize> {
        match self {
            Self::Plain => table_index(row[0]),
            Self::Tagged if row[0] == Fp::ONE => table_index(row[1]).map(|index| index + 1),
            Self::Tagged if *row == [Fp::ZERO; 4] => Some(0),
            Self::Tagged => None,
        }
    }
}

/// Recognize either complete ten-bit encoding with its exact declared key positions.
/// Declarations select a candidate format; every table tuple is still validated.
fn indexed_table(lookup: &layout::Lookup) -> Option<(LookupKind, Vec<[Fp; 4]>)> {
    let kind = match (lookup.table.first()?.len(), lookup.key_positions.as_slice()) {
        (3, [0]) => LookupKind::Plain,
        (4, [0, 1]) => LookupKind::Tagged,
        _ => return None,
    };
    let len = (1 << 10) + usize::from(matches!(kind, LookupKind::Tagged));
    if lookup.table.len() != len {
        return None;
    }
    let mut rows = vec![None; len];
    for entry in &lookup.table {
        if entry.len() != kind.columns() {
            return None;
        }
        let mut row = [Fp::ZERO; 4];
        row[..entry.len()].copy_from_slice(entry);
        let index = kind.row_index(&row)?;
        if rows.get_mut(index)?.replace(row).is_some() {
            return None;
        }
    }
    Some((kind, rows.into_iter().collect::<Option<_>>()?))
}

fn table_index(value: Fp) -> Option<usize> {
    let bytes = value.to_repr();
    bytes[2..]
        .iter()
        .all(|&byte| byte == 0)
        .then(|| usize::from(u16::from_le_bytes([bytes[0], bytes[1]])))
}

/// The packed bits, the value of every slot, and the operands of every binary product.
pub(crate) type Witness = (Packed, Vec<Fp>, Operands);

struct WitnessProgress {
    packed: Packed,
    values: Vec<Fp>,
    step: usize,
    var: usize,
}

impl WitnessProgress {
    fn new(relation: &Relation, min_words: usize) -> Self {
        Self {
            packed: Packed::with_words(relation.bits.div_ceil(64).max(min_words)),
            values: vec![Fp::ZERO; relation.slots.len()],
            step: 0,
            var: 0,
        }
    }
}

#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Relation {
    pub(crate) equations: Vec<Equation>,
    pub(crate) products: Vec<Product>,
    // Equations and product factors are slices of the same term arena.
    terms: Vec<(Var, Coefficient)>,
    product_groups: Vec<ProductGroup>,
    // Where each product's factors start and end in the term arena.
    factor_bounds: Vec<u32>,
    coefficients: Vec<Fp>,
    pub(crate) bit_products: Vec<BitProduct>,
    pub(crate) factored: bool,
    pub(crate) selections: Vec<SplitSelection>,
    pub(crate) slots: Vec<Slot>,
    pub(crate) public: Vec<(usize, Cell)>,
    pub(crate) bits: usize,
    pub(crate) binary_start: usize,
    #[cfg_attr(
        any(feature = "device-key", feature = "device-prover"),
        serde(with = "crate::circuit::binary_circuit::stored")
    )]
    pub(crate) binary: BinaryCircuit,
    pub(crate) separated_binary: Option<SeparatedBinary>,
    #[cfg_attr(
        any(feature = "device-key", feature = "device-prover"),
        serde(with = "crate::instance::stored")
    )]
    pub(crate) instance_shape: InstanceShape,
    pub(crate) instance_columns: usize,
    pub(crate) rows: usize,
    pub(crate) usable_rows_end: usize,
    pub(crate) advice_len: usize,
    // Skipped, so debug and release builds read and write the same device keys.
    #[cfg(debug_assertions)]
    #[cfg_attr(any(feature = "device-key", feature = "device-prover"), serde(skip))]
    copy_checks: Vec<(Cell, Atom)>,
    /// Verifier-only precomputed plans for `batch` linear terms and factored
    /// product projection. Built in [`Self::discard_witness_program`], never
    /// hashed into key digests, and skipped during device-key serialization.
    #[cfg(feature = "std")]
    #[cfg_attr(any(feature = "device-key", feature = "device-prover"), serde(skip))]
    verifier_plan: Option<VerifierPlan>,
    steps: Vec<PackedStep>,
    // Keep the larger payloads out of the common read and bit-product steps.
    witness_polys: Vec<WitnessPoly>,
    // An equation's products together.
    witness_products: Vec<WitnessProduct>,
    // The operands of each bit product in step order, which the witness reads
    // in sequence. `bit_products` is sorted for the gate sumcheck instead.
    witness_bit_operands: Vec<[Var; 2]>,
    witness_selections: Vec<SelectionWitness>,
    // Each selected table once, however many queries select from it, so a
    // serialized key holds one copy too.
    witness_tables: Vec<Vec<Vec<Fp>>>,
}

/// Compact verifier-only term opcodes for `Relation::terms` doubling chains.
#[cfg(feature = "std")]
pub(crate) mod term_op {
    use ff::Field;
    use pasta_curves::pallas::Base as Fp;

    pub(crate) const ZERO: u8 = 0;
    pub(crate) const ONE: u8 = 1;
    pub(crate) const NEG_ONE: u8 = 2;
    pub(crate) const MUL_LEAF: u8 = 3;
    pub(crate) const MUL_SAVE: u8 = 4;
    pub(crate) const SAME: u8 = 5;
    pub(crate) const NEG: u8 = 6;
    pub(crate) const DOUBLE: u8 = 7;
    pub(crate) const NEG_DOUBLE: u8 = 8;
    pub(crate) const WEIGHT_POS2: u8 = 9;
    pub(crate) const WEIGHT_NEG2: u8 = 10;
    pub(crate) const WEIGHT_POS3: u8 = 11;
    pub(crate) const WEIGHT_NEG3: u8 = 12;
    pub(crate) const WEIGHT_POS4: u8 = 13;
    pub(crate) const WEIGHT_NEG4: u8 = 14;
    pub(crate) const WEIGHT_POS6: u8 = 15;
    pub(crate) const WEIGHT_NEG6: u8 = 16;
    pub(crate) const WEIGHT_POS8: u8 = 17;
    pub(crate) const WEIGHT_NEG8: u8 = 18;
    pub(crate) const WEIGHT_POS12: u8 = 19;
    pub(crate) const WEIGHT_NEG12: u8 = 20;
    pub(crate) const WEIGHT_POS16: u8 = 21;
    pub(crate) const WEIGHT_NEG16: u8 = 22;
    pub(crate) const WEIGHT_POS24: u8 = 23;
    pub(crate) const WEIGHT_NEG24: u8 = 24;
    pub(crate) const UNSET: u8 = 255;

    #[inline(always)]
    pub(crate) fn small_weight_op(value: Fp) -> Option<u8> {
        let two = Fp::ONE.double();
        if value == two {
            return Some(WEIGHT_POS2);
        }
        if value == -two {
            return Some(WEIGHT_NEG2);
        }
        let three = two + Fp::ONE;
        if value == three {
            return Some(WEIGHT_POS3);
        }
        if value == -three {
            return Some(WEIGHT_NEG3);
        }
        let four = two.double();
        if value == four {
            return Some(WEIGHT_POS4);
        }
        if value == -four {
            return Some(WEIGHT_NEG4);
        }
        let six = three.double();
        if value == six {
            return Some(WEIGHT_POS6);
        }
        if value == -six {
            return Some(WEIGHT_NEG6);
        }
        let eight = four.double();
        if value == eight {
            return Some(WEIGHT_POS8);
        }
        if value == -eight {
            return Some(WEIGHT_NEG8);
        }
        let twelve = six.double();
        if value == twelve {
            return Some(WEIGHT_POS12);
        }
        if value == -twelve {
            return Some(WEIGHT_NEG12);
        }
        let sixteen = eight.double();
        if value == sixteen {
            return Some(WEIGHT_POS16);
        }
        if value == -sixteen {
            return Some(WEIGHT_NEG16);
        }
        let twenty_four = twelve.double();
        if value == twenty_four {
            return Some(WEIGHT_POS24);
        }
        if value == -twenty_four {
            return Some(WEIGHT_NEG24);
        }
        None
    }

    #[inline(always)]
    pub(crate) fn eval_small_weight(op: u8, w: Fp) -> Fp {
        match op {
            WEIGHT_POS2 => w.double(),
            WEIGHT_NEG2 => -w.double(),
            WEIGHT_POS3 => w.double() + w,
            WEIGHT_NEG3 => -(w.double() + w),
            WEIGHT_POS4 => w.double().double(),
            WEIGHT_NEG4 => -w.double().double(),
            WEIGHT_POS6 => (w.double() + w).double(),
            WEIGHT_NEG6 => -(w.double() + w).double(),
            WEIGHT_POS8 => w.double().double().double(),
            WEIGHT_NEG8 => -w.double().double().double(),
            WEIGHT_POS12 => (w.double() + w).double().double(),
            WEIGHT_NEG12 => -(w.double() + w).double().double(),
            WEIGHT_POS16 => w.double().double().double().double(),
            WEIGHT_NEG16 => -w.double().double().double().double(),
            WEIGHT_POS24 => (w.double() + w).double().double().double(),
            WEIGHT_NEG24 => -(w.double() + w).double().double().double(),
            _ => unreachable!("invalid small weight opcode"),
        }
    }
}

/// Compact per-product coefficient opcodes for the last factor of a product run.
#[cfg(feature = "std")]
pub(crate) mod prod_op {
    pub(crate) const ZERO: u8 = 0;
    pub(crate) const ONE: u8 = 1;
    pub(crate) const NEG_ONE: u8 = 2;
    pub(crate) const MUL: u8 = 3;
    // POS_POW2_BASE + (k - 1) for 2^k, k in 1..=6.
    pub(crate) const POS_POW2_BASE: u8 = 4;
    // NEG_POW2_BASE + (k - 1) for -2^k, k in 1..=6.
    pub(crate) const NEG_POW2_BASE: u8 = 10;
    pub(crate) const MAX_POW2_SHIFT: usize = 6;
    pub(crate) const POS_3: u8 = 16;
    pub(crate) const NEG_3: u8 = 17;
    pub(crate) const POS_6: u8 = 18;
    pub(crate) const NEG_6: u8 = 19;
}

/// Compact entry opcodes for [`ProductColPlan::entries`] (stored in high 4 bits).
#[cfg(feature = "std")]
pub(crate) mod col_op {
    pub(crate) const SHIFT: u32 = 28;
    pub(crate) const SLOT_MASK: u32 = (1 << SHIFT) - 1;
    pub(crate) const ONE: u32 = 0;
    pub(crate) const NEG_ONE: u32 = 1;
    pub(crate) const MUL_SAVE: u32 = 2;
    pub(crate) const SAME: u32 = 3;
    pub(crate) const NEG: u32 = 4;
    pub(crate) const DOUBLE: u32 = 5;
    pub(crate) const NEG_DOUBLE: u32 = 6;
    pub(crate) const W_POS2: u32 = 7;
    pub(crate) const W_NEG2: u32 = 8;
    pub(crate) const W_POS3: u32 = 9;
    pub(crate) const W_NEG3: u32 = 10;
    pub(crate) const W_POS6: u32 = 11;
    pub(crate) const W_NEG6: u32 = 12;
}

/// Compact per-product `(equation, product_coeff)` entry for the last column
/// of a product run, evaluated once per distinct pair per verify call.
#[cfg(feature = "std")]
pub(crate) struct LastEcEntry {
    /// Index into `ProductColPlan::last_eqs`.
    pub(crate) local_eq: u32,
    /// `prod_op::*` opcode (never `ZERO`).
    pub(crate) op: u8,
    /// Coefficient index in `Relation::coefficients()` when `op == prod_op::MUL`.
    pub(crate) coeff: u32,
}

/// Verifier-only precomputed plan for one factor column of a product run.
#[cfg(feature = "std")]
pub(crate) struct ProductColPlan {
    /// Distinct global slot indices touched by this column, sorted ascending.
    pub(crate) slots: Vec<Var>,
    /// Start/end offsets into `entries` for each product (`len == run.len() + 1`).
    pub(crate) offsets: Vec<u32>,
    /// Packed `(op << 28) | local_slot_index` entries (`col_op::ONE == 0`).
    pub(crate) entries: Vec<u32>,
    /// Coefficient indices consumed by `col_op::MUL_SAVE` entries, in order.
    pub(crate) coeffs: Vec<u32>,
    /// Last column only: distinct global equation indices used by this run.
    pub(crate) last_eqs: Vec<u32>,
    /// Last column only: distinct `(local_eq, prod_op, coeff)` pairs for this run.
    pub(crate) last_ecs: Vec<LastEcEntry>,
    /// Last column only: index into `last_ecs` per product, or `u32::MAX` for zero coeff.
    pub(crate) prod_ec_idx: Vec<u32>,
}

#[cfg(feature = "std")]
pub(crate) struct VerifierPlan {
    /// Per-term opcodes parallel to `Relation::terms` for `equation.linear` spans.
    term_ops: Vec<u8>,
    /// Per-product-group, per-factor-column compact plans.
    pub(crate) product_cols: Vec<Vec<ProductColPlan>>,
    /// Largest `slots.len()` across all product columns.
    pub(crate) max_col_slots: usize,
}

#[cfg(feature = "std")]
impl VerifierPlan {
    fn build(relation: &Relation) -> Self {
        let coeffs = relation.coefficients();
        let small_ops: Vec<Option<u8>> = coeffs
            .iter()
            .map(|&c| term_op::small_weight_op(c))
            .collect();

        // 1. Build term_ops for linear equation spans.
        let mut term_ops = vec![term_op::UNSET; relation.terms.len()];
        for equation in &relation.equations {
            let r = span(&equation.linear);
            if r.is_empty() {
                continue;
            }
            if term_ops[r.start..r.end]
                .iter()
                .any(|&op| op != term_op::UNSET)
            {
                continue;
            }
            let mut has_prev = false;
            let mut prev_val = Fp::ZERO;
            let mut prev_idx: Option<usize> = None;
            for (offset, &(_, c)) in relation.terms[r.clone()].iter().enumerate() {
                let idx = r.start + offset;
                let op = match c {
                    Coefficient::ZERO => {
                        has_prev = false;
                        prev_idx = None;
                        term_op::ZERO
                    }
                    Coefficient::ONE => {
                        has_prev = false;
                        prev_idx = None;
                        term_op::ONE
                    }
                    Coefficient::NEG_ONE => {
                        has_prev = false;
                        prev_idx = None;
                        term_op::NEG_ONE
                    }
                    _ => {
                        let val = coeffs[c.0 as usize];
                        let chained = if has_prev {
                            if val == prev_val {
                                Some(term_op::SAME)
                            } else if val == -prev_val {
                                Some(term_op::NEG)
                            } else if val == prev_val.double() {
                                Some(term_op::DOUBLE)
                            } else if val == -prev_val.double() {
                                Some(term_op::NEG_DOUBLE)
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        let op = if let Some(ch) = chained {
                            // If the producer of `prev` was a lazy mul, promote it so
                            // multicore `Piece` workers still populate `prev`.
                            if let Some(pidx) = prev_idx
                                && term_ops[pidx] == term_op::MUL_LEAF
                            {
                                term_ops[pidx] = term_op::MUL_SAVE;
                            }
                            ch
                        } else if let Some(small) = small_ops[c.0 as usize] {
                            small
                        } else {
                            term_op::MUL_LEAF
                        };
                        has_prev = true;
                        prev_val = val;
                        prev_idx = Some(idx);
                        op
                    }
                };
                term_ops[idx] = op;
            }
        }

        // 2. Build product coefficient opcode lookup for the last factor column.
        let prod_coeff_lut: Vec<u8> = coeffs
            .iter()
            .enumerate()
            .map(|(i, &val)| match i {
                0 => prod_op::ZERO,
                1 => prod_op::ONE,
                2 => prod_op::NEG_ONE,
                _ => {
                    let mut p = Fp::ONE;
                    for shift in 1..=prod_op::MAX_POW2_SHIFT {
                        p = p.double();
                        if val == p {
                            return prod_op::POS_POW2_BASE + (shift as u8 - 1);
                        }
                        if val == -p {
                            return prod_op::NEG_POW2_BASE + (shift as u8 - 1);
                        }
                    }
                    let three = Fp::ONE.double() + Fp::ONE;
                    if val == three {
                        return prod_op::POS_3;
                    }
                    if val == -three {
                        return prod_op::NEG_3;
                    }
                    let six = three.double();
                    if val == six {
                        return prod_op::POS_6;
                    }
                    if val == -six {
                        return prod_op::NEG_6;
                    }
                    prod_op::MUL
                }
            })
            .collect();

        // 3. Build compact per-column plans for every product group.
        let mut product_cols = Vec::with_capacity(relation.product_groups.len());
        let mut max_col_slots = 0usize;
        let two = Fp::ONE.double();
        let three = two + Fp::ONE;
        let six = three.double();
        for run in relation.product_runs() {
            let degree = run.degree;
            let mut cols: Vec<Vec<Var>> = vec![Vec::new(); degree];
            for (_, forms) in run.iter() {
                for (c, form) in forms.enumerate() {
                    for &(slot, coeff) in &relation.terms[span(&form)] {
                        if coeff != Coefficient::ZERO {
                            cols[c].push(slot);
                        }
                    }
                }
            }
            let slot_maps: Vec<(Vec<Var>, HashMap<Var, u32, FormBuild>)> = cols
                .into_iter()
                .map(|mut slots| {
                    slots.sort_unstable();
                    slots.dedup();
                    assert!(
                        slots.len() < (1 << col_op::SHIFT),
                        "column slot count exceeds compact entry encoding"
                    );
                    max_col_slots = max_col_slots.max(slots.len());
                    let mut map =
                        HashMap::with_capacity_and_hasher(slots.len(), FormBuild::default());
                    for (local, &slot) in slots.iter().enumerate() {
                        map.insert(slot, local as u32);
                    }
                    (slots, map)
                })
                .collect();

            let mut plans: Vec<ProductColPlan> = slot_maps
                .iter()
                .enumerate()
                .map(|(c, (slots, _))| {
                    let is_last = c + 1 == degree;
                    let mut offsets = Vec::with_capacity(run.len() + 1);
                    offsets.push(0);
                    ProductColPlan {
                        slots: slots.clone(),
                        offsets,
                        entries: Vec::new(),
                        coeffs: Vec::new(),
                        last_eqs: Vec::new(),
                        last_ecs: Vec::new(),
                        prod_ec_idx: if is_last {
                            Vec::with_capacity(run.len())
                        } else {
                            Vec::new()
                        },
                    }
                })
                .collect();

            let mut eq_map: HashMap<u32, u32, FormBuild> =
                HashMap::with_hasher(FormBuild::default());
            let mut ec_map: HashMap<(u32, u32), u32, FormBuild> =
                HashMap::with_hasher(FormBuild::default());
            for (term, forms) in run.iter() {
                for (c, form) in forms.enumerate() {
                    let plan = &mut plans[c];
                    let map = &slot_maps[c].1;
                    let mut has_prev = false;
                    let mut prev_val = Fp::ZERO;
                    for &(slot, coeff) in &relation.terms[span(&form)] {
                        if coeff == Coefficient::ZERO {
                            continue;
                        }
                        let local = map[&slot];
                        let op = match coeff {
                            Coefficient::ONE => {
                                has_prev = false;
                                col_op::ONE
                            }
                            Coefficient::NEG_ONE => {
                                has_prev = false;
                                col_op::NEG_ONE
                            }
                            _ => {
                                let val = coeffs[coeff.0 as usize];
                                let op = if has_prev && val == prev_val {
                                    col_op::SAME
                                } else if has_prev && val == -prev_val {
                                    col_op::NEG
                                } else if has_prev && val == prev_val.double() {
                                    col_op::DOUBLE
                                } else if has_prev && val == -prev_val.double() {
                                    col_op::NEG_DOUBLE
                                } else if val == two {
                                    col_op::W_POS2
                                } else if val == -two {
                                    col_op::W_NEG2
                                } else if val == three {
                                    col_op::W_POS3
                                } else if val == -three {
                                    col_op::W_NEG3
                                } else if val == six {
                                    col_op::W_POS6
                                } else if val == -six {
                                    col_op::W_NEG6
                                } else {
                                    plan.coeffs.push(coeff.0);
                                    col_op::MUL_SAVE
                                };
                                has_prev = true;
                                prev_val = val;
                                op
                            }
                        };
                        plan.entries.push((op << col_op::SHIFT) | local);
                    }
                    plan.offsets.push(plan.entries.len() as u32);
                }
                let last_plan = &mut plans[degree - 1];
                let pop = prod_coeff_lut[term.coefficient.0 as usize];
                if pop == prod_op::ZERO {
                    last_plan.prod_ec_idx.push(u32::MAX);
                } else {
                    let local_eq = *eq_map.entry(term.equation).or_insert_with(|| {
                        let id = last_plan.last_eqs.len() as u32;
                        last_plan.last_eqs.push(term.equation);
                        id
                    });
                    let ec_key = (local_eq, term.coefficient.0);
                    let ec_idx = *ec_map.entry(ec_key).or_insert_with(|| {
                        let id = last_plan.last_ecs.len() as u32;
                        last_plan.last_ecs.push(LastEcEntry {
                            local_eq,
                            op: pop,
                            coeff: term.coefficient.0,
                        });
                        id
                    });
                    last_plan.prod_ec_idx.push(ec_idx);
                }
            }
            product_cols.push(plans);
        }

        Self {
            term_ops,
            product_cols,
            max_col_slots,
        }
    }
}

#[cfg(feature = "std")]
struct Compiler {
    relation: Relation,
    widths: layout::cells::Widths,
    // The slot of each cell that has one.
    sources: layout::cells::Numbered,
    // The view of each bit that has one. Only looked up by its bit.
    views: HashMap<usize, Var, FormBuild>,
    materialized: BTreeMap<Vec<u8>, Var>,
    // The keys are the compiler's own coefficients, so a plain hash serves.
    coefficient_indices: HashMap<<Fp as PrimeField>::Repr, Coefficient, FormBuild>,
    // The first slot each step sets, to check that the steps run in slot order.
    step_slots: Vec<Var>,
    // The degree of each product, until `order_products` groups them by it.
    product_degrees: Vec<u32>,
    // Public cells whose range checks are discharged by their slot widths.
    packed_public: Vec<Cell>,
    // The gates that write their terms after the gates, on all workers.
    later: later::Later,
}

impl Relation {
    #[cfg(test)]
    pub(crate) fn compile(
        data: &Assembled<Fp>,
        instance_shape: InstanceShape,
    ) -> Result<Self, &'static str> {
        if data.binary_bound_advice().next().is_some() {
            return Err("the circuit requires a binary circuit to bind some of its cells");
        }
        Self::compile_with_binary(data, instance_shape, BinaryCircuit::default(), false)
    }

    #[cfg(test)]
    pub(crate) fn compile_with_binary(
        data: &Assembled<Fp>,
        instance_shape: InstanceShape,
        binary: BinaryCircuit,
        eliminate_linear_advice: bool,
    ) -> Result<Self, &'static str> {
        Self::compile_binary(data, instance_shape, binary, eliminate_linear_advice, None)
    }

    #[cfg(test)]
    pub(crate) fn compile_binary(
        data: &Assembled<Fp>,
        instance_shape: InstanceShape,
        binary: BinaryCircuit,
        eliminate_linear_advice: bool,
        separate_at: Option<usize>,
    ) -> Result<Self, &'static str> {
        let options = eliminate_linear_advice
            .then(|| crate::KeygenOptions::default().without_private_advice_inlining());
        Self::compile_for_key(data, instance_shape, binary, options, separate_at)
    }

    #[cfg(feature = "std")]
    pub(crate) fn compile_for_key(
        data: &Assembled<Fp>,
        instance_shape: InstanceShape,
        binary: BinaryCircuit,
        options: Option<crate::KeygenOptions>,
        separate_at: Option<usize>,
    ) -> Result<Self, &'static str> {
        let mut relation =
            Self::compile_bound(data, instance_shape, &binary, options, separate_at, None)?;
        relation.binary = binary;
        Ok(relation)
    }

    /// Like [`Self::compile_for_key`], but the relation is returned without
    /// its binary circuit, which the caller puts in [`Self::binary`]. Binding
    /// the circuit to the field side reads it and changes nothing of it, so
    /// a caller can make what else it needs of the circuit meanwhile.
    ///
    /// `early` is a [`FieldSide`] made for the same `data`, `instance_shape`
    /// and `options`, and is used only if it was made for the cells and
    /// widths that `binary` binds.
    #[cfg(feature = "std")]
    pub(crate) fn compile_bound(
        data: &Assembled<Fp>,
        instance_shape: InstanceShape,
        binary: &BinaryCircuit,
        options: Option<crate::KeygenOptions>,
        separate_at: Option<usize>,
        early: Option<FieldSide>,
    ) -> Result<Self, &'static str> {
        binary.check_alignment()?;
        // Check physical addresses before copy aliases can merge them. Layout
        // compilation checks the other direction, including any missing cells.
        //
        // The check reads the circuit and the bindings and nothing of the
        // field side, so it runs beside the binding. Its error is still the
        // first to be reported.
        let check = || {
            let mut bound = BTreeSet::new();
            for binding in &binary.bindings {
                let first = bound.insert(binding.cell);
                let context = data
                    .binary_binding_context(binding.cell.0)
                    .unwrap_or_default();
                if binding.context.as_ref() != context {
                    return Err("binary binding context differs from the configured advice column");
                }
                if let Some(width) = data.binary_binding_exact_width(binding.cell.0) {
                    if binding.bits != width {
                        return Err(
                            "binary binding width differs from the configured advice column",
                        );
                    }
                    if !first
                        || data
                            .binary_bound_cells
                            .binary_search(&binding.cell)
                            .is_err()
                    {
                        return Err("unexpected binary binding for an advice column");
                    }
                }
            }
            Ok(())
        };
        let bind = || Self::bind_checked(data, instance_shape, binary, options, separate_at, early);
        let (checked, bound) = crate::multicore::join(check, bind);
        checked?;
        Self::finish_compile(bound?)
    }

    /// What [`Self::compile_bound`] does once the bindings are checked,
    /// short of finishing the relation.
    #[cfg(feature = "std")]
    fn bind_checked(
        data: &Assembled<Fp>,
        instance_shape: InstanceShape,
        binary: &BinaryCircuit,
        options: Option<crate::KeygenOptions>,
        separate_at: Option<usize>,
        early: Option<FieldSide>,
    ) -> Result<Compiler, &'static str> {
        let widths: Vec<_> = binary.bindings.iter().map(|b| (b.cell, b.bits)).collect();
        let field = match early {
            Some(field) if field.is_for(&widths) => field,
            _ => FieldSide::compile(data, instance_shape, &widths, options)?,
        };
        let FieldSide {
            compiler: mut c,
            atoms,
            active,
            spent,
            ..
        } = field;
        // A caller that frees them later has taken them.
        if let Some(spent) = spent {
            spent.free();
        }
        let bindings = binary
            .bindings
            .iter()
            .map(|binding| (binding.start, binding.bits, atoms[&binding.cell]))
            .collect();
        match separate_at.filter(|_| binary.bits != 0) {
            // This orders the products too, beside placing the slots.
            Some(rows) => c.bind_separated_binary_and_order(binary, bindings, rows)?,
            None => {
                c.bind_binary_of(binary, bindings)?;
                c.check_step_order()?;
                c.order_products();
            }
        }
        #[cfg(feature = "std")]
        if std::env::var_os("HALO2_FULL_BITZ_CENSUS").is_some() {
            println!(
                "layout active_rows={} materialized_fields={}",
                active,
                c.materialized.len(),
            );
        }
        Ok(c)
    }
}

/// Free the compiled shapes, one on each worker.
///
/// Each compiled shape keeps the shape of the layout that it was compiled
/// from, and once the gates are gone nothing else does. So freeing the
/// compiled shapes frees the expression of every shape, a tree of boxes
/// each, which takes milliseconds on the thread that goes on to bind the
/// binary circuit. The shapes have nothing in common.
///
/// This is apart from the compiler's loop, and never inlined into it: the
/// loop is the longest stretch of a key on one processor, where this does
/// not run.
#[cfg(all(feature = "std", feature = "multicore"))]
#[inline(never)]
fn free_on_all_workers(shapes: CompiledShapes) {
    use crate::multicore::prelude::*;
    let shapes = shapes.into_inner().expect("no panic with the lock");
    let shapes: Vec<_> = shapes.into_iter().collect();
    shapes.into_par_iter().for_each(drop);
}

/// What compiling the field side made that nothing reads again: the
/// compiled shapes, which hold the expression of every shape of the layout.
///
/// Freeing them takes the thread that binds the binary circuit several
/// milliseconds, even with every worker's help, and nothing that follows
/// needs the memory. So a caller that has more to make takes them from the
/// field side, and has them freed when it is done.
#[cfg(feature = "std")]
pub(crate) struct Spent {
    shapes: CompiledShapes,
    /// Whether the shapes were compiled on all workers.
    ahead: bool,
}

#[cfg(feature = "std")]
impl Spent {
    /// Free them now: on all workers if there are any, as the field side
    /// did at its end before a caller could take them.
    fn free(self) {
        let Self { shapes, ahead } = self;
        #[cfg(feature = "multicore")]
        if ahead {
            return free_on_all_workers(shapes);
        }
        let _ = ahead;
        drop(shapes);
    }

    /// Free them without waiting for it, where there is a worker to do it:
    /// one frees them when it has nothing else to do, which may be after
    /// this returns. Nothing waits for that, and it waits for nothing. With
    /// one worker they are freed here.
    pub(crate) fn free_later(self) {
        #[cfg(feature = "multicore")]
        if self.ahead {
            return maybe_rayon::spawn(move || drop(self));
        }
        drop(self);
    }
}

/// The part of a relation that the field circuit decides, together with the
/// cells that the binary circuit binds and the width of each binding. It
/// reads nothing else of the binary circuit, so it can be compiled while
/// that circuit is built.
#[cfg(feature = "std")]
pub(crate) struct FieldSide {
    compiler: Compiler,
    // What each bound cell resolved to.
    atoms: BTreeMap<CellAddress, Atom>,
    // The bindings this was compiled for, in order of cell and width.
    widths: Vec<(CellAddress, usize)>,
    active: usize,
    // What is left to free, unless a caller took it.
    spent: Option<Spent>,
}

#[cfg(feature = "std")]
impl FieldSide {
    /// Take what is left to free, to free it later. Otherwise it is freed
    /// when the field side is bound.
    pub(crate) fn take_spent(&mut self) -> Option<Spent> {
        self.spent.take()
    }

    /// Whether this was compiled for bindings of exactly these cells and
    /// widths, in any order.
    fn is_for(&self, widths: &[(CellAddress, usize)]) -> bool {
        let mut widths = widths.to_vec();
        widths.sort_unstable();
        widths == self.widths
    }

    /// Compile the field circuit for a binary circuit with a binding of each
    /// of these cells and widths. The order of the bindings has no effect.
    pub(crate) fn compile(
        data: &Assembled<Fp>,
        instance_shape: InstanceShape,
        widths: &[(CellAddress, usize)],
        options: Option<crate::KeygenOptions>,
    ) -> Result<Self, &'static str> {
        let bound = widths.iter().map(|&(cell, _)| cell).collect();
        let (mut layout, aliases) = Layout::compile(data, &instance_shape, &bound)?;
        // A binding only lowers the width of its cell, so the bindings can
        // be applied in any order.
        let mut atoms = BTreeMap::new();
        for &(cell, bits) in widths {
            let atom = layout.resolve(&aliases, cell)?;
            layout.bound(atom, bits)?;
            atoms.insert(cell, atom);
        }
        #[cfg(debug_assertions)]
        let copy_checks = aliases.checks();
        drop(aliases);
        layout.propagate_widths();
        let tables: Vec<_> = layout.lookups.iter().map(indexed_table).collect();
        let factored = tables.iter().any(Option::is_some);
        if let Some(options) = options {
            layout.eliminate_linear_advice(
                atoms.values().filter_map(|&atom| match atom {
                    Atom::Cell(cell) => Some(cell),
                    Atom::Const(_) => None,
                }),
                if options.preserve_private_advice {
                    layout::Inlining::Off
                } else if factored {
                    layout::Inlining::Factored
                } else {
                    layout::Inlining::Unfactored
                },
            );
        }
        let mut c = Compiler {
            sources: layout::cells::Numbered::new(layout.widths.len()),
            views: HashMap::default(),
            materialized: BTreeMap::new(),
            coefficient_indices: HashMap::default(),
            step_slots: Vec::new(),
            product_degrees: Vec::new(),
            packed_public: layout.narrowed_public,
            later: later::Later::default(),
            widths: layout.widths,
            relation: Relation {
                equations: Vec::new(),
                products: Vec::new(),
                terms: Vec::new(),
                product_groups: Vec::new(),
                factor_bounds: Vec::new(),
                coefficients: Vec::new(),
                bit_products: Vec::new(),
                factored,
                selections: Vec::new(),
                slots: Vec::new(),
                public: Vec::new(),
                bits: 0,
                binary_start: 0,
                // The caller puts the binary circuit here once it has one.
                binary: BinaryCircuit::default(),
                separated_binary: None,
                instance_shape,
                instance_columns: data.num_instance_columns(),
                rows: layout.rows,
                usable_rows_end: layout.active,
                advice_len: layout.advice_len,
                #[cfg(debug_assertions)]
                copy_checks,
                #[cfg(feature = "std")]
                verifier_plan: None,
                steps: Vec::new(),
                witness_polys: Vec::new(),
                witness_products: Vec::new(),
                witness_bit_operands: Vec::new(),
                witness_selections: Vec::new(),
                witness_tables: Vec::new(),
            },
        };
        // What a gate becomes depends on the gate, on the widths and on
        // which cells have a slot, none of which the compiler changes for a
        // cell that it has not read. So all of that is worked out for every
        // gate before the first is written, on all workers. What is left to
        // do in order is what depends on the gates before: reading a gate's
        // cells, which gives each its slot, and writing the equation.
        //
        // With every gate worked out, how much the gates write is known
        // before they write it, and the tables of the relation are given
        // the room.
        //
        // With one worker there is nobody to compile a gate ahead, and the
        // compiler does it when it comes to the gate, as it also does for a
        // gate that could not be compiled ahead. A gate that differs from
        // another only in its cells is not compiled at all.
        let ahead = crate::multicore::current_num_threads() > 1;
        let shapes = CompiledShapes::default();
        let sized = |c: &Compiler, scratch: &mut Scratch, gate: &Gate| {
            // A rewritten gate may expose a range that was absent when the
            // slot widths were inferred. Use the packed range checks only when
            // the stored width is already small enough. Keep public checks
            // explicit in the reduced layout so they bind to their instances.
            // A packed range on a public cell still needs its bound slot.
            let range = gate.range().filter(|&(cell, mask)| {
                let largest_root = mask.ilog2();
                let width = u32::BITS - largest_root.leading_zeros();
                u32::from(c.widths.get(cell as usize)) <= width
                    && (options.is_none() || (cell as usize) < c.relation.advice_len)
            });
            if let Some((cell, 7)) = range {
                Sized::TwoBits(cell)
            } else if !range.is_some_and(|(_, mask)| layout::discharged_by_width(mask)) {
                if let Some((constant, terms)) = gate.boolean_affine() {
                    Sized::Bit(constant, terms)
                } else {
                    match c.compiled_shape(gate, &shapes, scratch) {
                        // The cells of a shape of the layout are taken
                        // from the gate below.
                        Some((Some(shape), cells)) => Sized::Shaped(shape, cells),
                        Some((None, _)) => Sized::Gate(None),
                        None => Sized::Gate(if ahead { c.gate(gate) } else { None }),
                    }
                }
            } else if let Some((cell, _)) = range {
                Sized::Packed(cell)
            } else {
                Sized::Nothing
            }
        };
        // A gate with an expression of its own is a tree of boxes that the
        // workers made. Only a gate that the compiler still has to compile
        // is kept. The others are freed by the worker that has just read
        // them: taking the trees apart one gate at a time in the loop below
        // was two fifths of it.
        let sized = |c: &Compiler, scratch: &mut Scratch, (_, gate): (usize, Gate)| match (
            sized(c, scratch, &gate),
            gate,
        ) {
            (Sized::Shaped(shape, _), Gate::Shaped(_, cells)) => {
                (Sized::Shaped(shape, cells), None)
            }
            (sized @ Sized::Shaped(..), Gate::Owned(_)) => (sized, None),
            (sized, gate) => {
                let kept = matches!(sized, Sized::Gate(None)).then_some(gate);
                (sized, kept)
            }
        };
        let gates = core::mem::take(&mut layout.gates);
        let in_order = |c: &Compiler, gates: Vec<(usize, Gate)>| -> Vec<_> {
            let mut scratch = Scratch::default();
            let worked_out = gates.into_iter().map(|gate| sized(c, &mut scratch, gate));
            worked_out.collect()
        };
        #[cfg(feature = "multicore")]
        let worked_out = if ahead {
            use crate::multicore::prelude::*;
            let c = &c;
            // A worker takes many pieces of the gates, and keeps one scratch
            // for all of them, with what it has asked the table already.
            let scratches: Vec<_> = (0..crate::multicore::current_num_threads())
                .map(|_| std::sync::Mutex::new(Scratch::default()))
                .collect();
            let scratch = || scratches.iter().find_map(|scratch| scratch.try_lock().ok());
            let worked_out =
                (gates.into_par_iter()).map_init(scratch, |scratch, gate| match scratch {
                    Some(scratch) => sized(c, scratch, gate),
                    None => sized(c, &mut Scratch::default(), gate),
                });
            worked_out.collect()
        } else {
            in_order(&c, gates)
        };
        #[cfg(not(feature = "multicore"))]
        let worked_out = in_order(&c, gates);
        let mut room = room::Room::default();
        for (sized, _) in &worked_out {
            match sized {
                Sized::Shaped(shape, _) => room.add(shape.room),
                Sized::Gate(Some(compiled)) => room.add(room::Room::of(&compiled.poly)),
                _ => {}
            }
        }
        c.make_room(room);
        for (sized, gate) in worked_out {
            match sized {
                Sized::TwoBits(cell) => {
                    let value = c.read(Atom::Cell(cell))?;
                    let lo = c.bit(value, 0);
                    let hi = c.bit(value, 1);
                    let exclusion = c.multiply(Poly::value(lo), Poly::value(hi))?;
                    c.emit(exclusion)?;
                }
                Sized::Bit(constant, terms) => {
                    let mut poly = Poly {
                        constant,
                        ..Poly::default()
                    };
                    for (cell, coefficient) in terms {
                        poly = poly.add(Poly::value(c.read(Atom::Cell(cell))?).scale(coefficient));
                    }
                    c.assign(poly, 1)?;
                }
                Sized::Gate(compiled) => {
                    let poly = match compiled {
                        Some(compiled) => c.place(compiled)?,
                        None => None,
                    };
                    // A gate that needs a slot for a part of itself, which
                    // depends on the slots made before, is compiled here.
                    let poly = match (poly, gate) {
                        (Some(poly), _) => poly,
                        (None, Some(gate)) => c.expression(gate.into_expr())?,
                        // A gate was compiled ahead with the cells that have
                        // slots, and a cell does not lose its slot.
                        (None, None) => return Err("a compiled gate read a cell without a slot"),
                    };
                    c.emit(poly)?;
                }
                // With other workers, a gate of a shape leaves its terms
                // for them. The first gate of a shape writes its own, to
                // give each coefficient of the shape its index.
                Sized::Shaped(shape, cells) if ahead && shape.is_written() => {
                    c.emit_shaped_later(shape, cells)?;
                }
                Sized::Shaped(shape, cells) => c.emit_shaped(&shape, &cells)?,
                Sized::Packed(cell) => c.pack_public(cell),
                Sized::Nothing => {}
            }
        }
        c.write_later();
        for (lookup, table) in layout.lookups.into_iter().zip(tables) {
            c.lookup(lookup, table)?;
        }
        c.bind_packed_public()?;
        let mut widths = widths.to_vec();
        widths.sort_unstable();
        Ok(Self {
            compiler: c,
            atoms,
            widths,
            active: layout.active,
            spent: Some(Spent { shapes, ahead }),
        })
    }
}

#[cfg(any(test, feature = "test-check"))]
mod checking;

impl Relation {
    #[cfg(feature = "std")]
    fn finish_compile(mut c: Compiler) -> Result<Self, &'static str> {
        c.relation.steps.shrink_to_fit();
        c.relation.witness_polys.shrink_to_fit();
        c.relation.witness_products.shrink_to_fit();
        c.relation.witness_bit_operands.shrink_to_fit();
        c.relation.factor_bounds.shrink_to_fit();
        c.relation.witness_selections.shrink_to_fit();
        c.relation.witness_tables.shrink_to_fit();
        c.relation.equations.shrink_to_fit();
        c.relation.products.shrink_to_fit();
        c.relation.terms.shrink_to_fit();
        c.relation.coefficients.shrink_to_fit();
        c.relation.bit_products.shrink_to_fit();
        c.relation.selections.shrink_to_fit();
        c.relation.slots.shrink_to_fit();
        c.relation.public.shrink_to_fit();
        Ok(c.relation)
    }

    pub(crate) fn compact_opening_work(&self) -> bool {
        !self.selections.is_empty()
    }

    /// Check the public inputs against their declared lengths and value bounds.
    /// Compilation checked that the declared columns fit in the usable rows.
    pub(crate) fn accepts_instance(&self, instance: &[&[Fp]]) -> bool {
        self.instance_shape.accepts(instance)
    }

    pub(crate) fn public_cell(&self, instance: &[&[Fp]], cell: Cell) -> Fp {
        let index = cell as usize - self.advice_len;
        instance[index / self.rows]
            .get(index % self.rows)
            .copied()
            .unwrap_or(Fp::ZERO)
    }

    pub(crate) fn coefficient(&self, index: Coefficient) -> Fp {
        self.coefficients[index.0 as usize]
    }

    /// The distinct coefficients of the relation, in the order of their
    /// indices.
    pub(crate) fn coefficients(&self) -> &[Fp] {
        &self.coefficients
    }

    /// The terms of a form, each with the index of its coefficient among
    /// [`Self::coefficients`].
    pub(crate) fn indexed_terms(
        &self,
        range: &Span,
    ) -> impl ExactSizeIterator<Item = (Var, u32)> + '_ {
        self.terms[span(range)]
            .iter()
            .map(|&(var, coefficient)| (var, coefficient.0))
    }

    /// The products in order, as runs of one degree.
    pub(crate) fn product_runs(&self) -> impl ExactSizeIterator<Item = ProductRun<'_>> {
        (0..self.product_groups.len()).map(|group| self.product_run(group))
    }

    pub(crate) fn product_run(&self, group: usize) -> ProductRun<'_> {
        let group = &self.product_groups[group];
        let degree = group.degree as usize;
        let products = &self.products[span(&group.products)];
        ProductRun {
            degree,
            products,
            bounds: &self.factor_bounds[group.bounds as usize..][..products.len() * (degree + 1)],
        }
    }

    pub(crate) fn scaled_coefficient(&self, index: Coefficient, value: Fp) -> Fp {
        match index {
            Coefficient::ZERO => Fp::ZERO,
            Coefficient::ONE => value,
            Coefficient::NEG_ONE => -value,
            _ => value * self.coefficient(index),
        }
    }

    /// Sum the weighted equation constants with one reduction for products.
    pub(crate) fn batch_constant(&self, weights: &[Fp]) -> Fp {
        let mut constant = Fp::ZERO;
        let mut products = <Fp as DeferredField>::Accumulator::default();
        let mut has_products = false;
        for (equation, &weight) in self.equations.iter().zip(weights) {
            match equation.constant {
                Coefficient::ZERO => (),
                Coefficient::ONE => constant += weight,
                Coefficient::NEG_ONE => constant -= weight,
                coefficient => {
                    Fp::mul_accumulate(&mut products, &weight, &self.coefficient(coefficient));
                    has_products = true;
                }
            }
        }
        if has_products {
            constant += Fp::reduce(products);
        }
        constant
    }

    /// Evaluate a stored form using the coefficient indices to handle zero,
    /// one and minus one without field multiplication.
    pub(crate) fn evaluate_form(&self, range: &Span, values: &[Fp]) -> Fp {
        self.terms[span(range)]
            .iter()
            .fold(Fp::ZERO, |sum, &(var, coefficient)| {
                sum + self.scaled_coefficient(coefficient, values[var as usize])
            })
    }

    #[cfg(test)]
    pub(crate) fn add_scaled_terms(&self, words: &mut [Fp], range: &Span, weight: Fp) {
        for &(slot, coefficient) in &self.terms[span(range)] {
            let word = &mut words[slot as usize];
            match coefficient {
                Coefficient::ZERO => (),
                Coefficient::ONE => *word += weight,
                Coefficient::NEG_ONE => *word -= weight,
                _ => *word += weight * self.coefficient(coefficient),
            }
        }
    }

    /// [`Self::add_scaled_terms`] for the slots that `words` holds.
    pub(crate) fn add_scaled_terms_in(&self, words: &mut impl Words, range: &Span, weight: Fp) {
        let r = span(range);
        let terms = &self.terms[r.clone()];
        #[cfg(feature = "std")]
        if let Some(plan) = &self.verifier_plan {
            let ops = &plan.term_ops[r];
            let len = ops.len();
            if len != 0 && ops[0] != term_op::UNSET {
                let mut prev = Fp::ZERO;
                let mut i = 0;
                while i < len {
                    let (slot, coefficient) = terms[i];
                    let op = ops[i];
                    if op == term_op::DOUBLE {
                        // Tight loop over contiguous doubling chains (most linear terms).
                        prev = prev.double();
                        words.add(slot, || prev);
                        i += 1;
                        while i < len && ops[i] == term_op::DOUBLE {
                            prev = prev.double();
                            words.add(terms[i].0, || prev);
                            i += 1;
                        }
                        continue;
                    }
                    match op {
                        term_op::ONE => words.add(slot, || weight),
                        term_op::NEG_ONE => words.sub(slot, weight),
                        term_op::MUL_LEAF => {
                            words.add(slot, || weight * self.coefficient(coefficient))
                        }
                        term_op::ZERO => (),
                        term_op::MUL_SAVE => {
                            prev = weight * self.coefficient(coefficient);
                            words.add(slot, || prev);
                        }
                        term_op::SAME => words.add(slot, || prev),
                        term_op::NEG => {
                            prev = -prev;
                            words.add(slot, || prev);
                        }
                        term_op::NEG_DOUBLE => {
                            prev = -prev.double();
                            words.add(slot, || prev);
                        }
                        small => {
                            prev = term_op::eval_small_weight(small, weight);
                            words.add(slot, || prev);
                        }
                    }
                    i += 1;
                }
                return;
            }
        }
        for &(slot, coefficient) in terms {
            match coefficient {
                Coefficient::ZERO => (),
                Coefficient::ONE => words.add(slot, || weight),
                Coefficient::NEG_ONE => words.sub(slot, weight),
                _ => words.add(slot, || weight * self.coefficient(coefficient)),
            }
        }
    }

    #[cfg(feature = "std")]
    pub(crate) fn verifier_plan(&self) -> Option<&VerifierPlan> {
        self.verifier_plan.as_ref()
    }

    fn terms(&self, range: &Span) -> impl ExactSizeIterator<Item = (Var, Fp)> + '_ {
        self.terms[span(range)]
            .iter()
            .map(|&(var, coefficient)| (var, self.coefficient(coefficient)))
    }

    #[cfg(feature = "std")]
    pub(crate) fn discard_witness_program(&mut self) {
        self.steps = Vec::new();
        self.witness_polys = Vec::new();
        self.witness_products = Vec::new();
        self.witness_bit_operands = Vec::new();
        self.witness_selections = Vec::new();
        self.witness_tables = Vec::new();
        self.binary.discard_witness_tables();
        self.binary.forget_evaluation();
        self.verifier_plan = Some(VerifierPlan::build(self));
    }

    /// Physical cells read by witness instructions, excluding copy diagnostics.
    pub(crate) fn witness_advice_cells(&self) -> impl Iterator<Item = usize> + '_ {
        self.steps.iter().filter_map(|step| match step.step() {
            Step::Read(cell) if (cell as usize) < self.advice_len => Some(cell as usize),
            _ => None,
        })
    }

    /// Physical advice cells read by the witness program and debug checks.
    pub(crate) fn advice_cells(&self) -> impl Iterator<Item = usize> + '_ {
        let reads = self.witness_advice_cells();
        #[cfg(debug_assertions)]
        let reads = reads.chain(self.copy_checks.iter().flat_map(|&(cell, head)| {
            let head = match head {
                Atom::Cell(head) if (head as usize) < self.advice_len => Some(head as usize),
                _ => None,
            };
            core::iter::once(cell as usize).chain(head)
        }));
        reads
    }

    #[cfg(debug_assertions)]
    pub(crate) fn check_copy_advice(
        &self,
        instance: &[&[Fp]],
        advice: impl Fn(usize) -> Option<Fp>,
    ) -> Result<(), String> {
        // Advice from a reloaded device key includes only witness-program reads.
        // Copy diagnostics can compare the values available from synthesis.
        for &(cell, head) in &self.copy_checks {
            let cell = cell as usize;
            let Some(actual) = advice(cell) else {
                continue;
            };
            let expected = match head {
                Atom::Const(value) => Some(value),
                Atom::Cell(head) if (head as usize) < self.advice_len => advice(head as usize),
                Atom::Cell(head) => Some(self.public_cell(instance, head)),
            };
            if expected.is_some_and(|expected| actual != expected) {
                return Err(format!(
                    "inconsistent copy-constrained advice at column {}, row {}",
                    cell / self.rows,
                    cell % self.rows,
                ));
            }
        }
        Ok(())
    }

    #[cfg(test)]
    fn witness_with_binary(
        &self,
        advice: &[Vec<Fp>],
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Result<Witness, &'static str> {
        if !self.accepts_instance(instance) {
            return Err("wrong instance columns");
        }
        if advice.len() != self.advice_len / self.rows
            || advice.iter().any(|column| column.len() != self.rows)
        {
            return Err("wrong advice columns");
        }
        self.witness_from_advice(instance, inputs, |index| {
            Some(advice[index / self.rows][index % self.rows])
        })
    }

    /// Each step with the first slot it sets.
    #[cfg(test)]
    fn steps_with_slots(&self) -> impl Iterator<Item = (usize, Step)> + '_ {
        self.steps.iter().scan(0, |next, step| {
            let (var, step) = (*next, step.step());
            *next += match step {
                Step::Select(selection) => {
                    self.witness_selections[selection as usize].selectors.len()
                }
                _ => 1,
            };
            Some((var, step))
        })
    }

    /// The value of `var` that satisfies the equation `poly` names, given the
    /// slots before it.
    fn solve(&self, poly: &WitnessPoly, var: Var, values: &[Fp]) -> Fp {
        let equation = &self.equations[poly.equation as usize];
        let mut y = self.coefficient(equation.constant);
        for (slot, coefficient) in self.terms(&equation.linear) {
            if slot != var {
                y += coefficient * values[slot as usize];
            }
        }
        for at in &self.witness_products[span(&poly.products)] {
            let product = &self.products[at.product as usize];
            let bounds = &self.factor_bounds[at.bounds as usize..][..=at.degree as usize];
            y += factors(bounds).fold(self.coefficient(product.coefficient), |value, form| {
                value * linear_value(self.terms(&form), values)
            });
        }
        y
    }

    #[cfg(any(test, feature = "test-check"))]
    pub(crate) fn witness_from_advice(
        &self,
        instance: &[&[Fp]],
        inputs: &[bool],
        advice: impl Fn(usize) -> Option<Fp>,
    ) -> Result<Witness, &'static str> {
        self.witness_from_advice_sized(instance, inputs, advice, 0)
    }

    pub(crate) fn witness_from_advice_sized(
        &self,
        instance: &[&[Fp]],
        inputs: &[bool],
        advice: impl Fn(usize) -> Option<Fp>,
        min_words: usize,
    ) -> Result<Witness, &'static str> {
        if !self.accepts_instance(instance) {
            return Err("wrong instance columns");
        }
        let binary = self.binary.evaluate_packed(inputs)?;
        let progress = WitnessProgress::new(self, min_words);
        self.finish_witness(instance, binary, advice, progress)
    }

    /// Assemble the field witness up to its first read of a binary slot.
    /// The returned closure places the binary witness and resumes assembly.
    #[cfg(all(test, feature = "multicore"))]
    pub(crate) fn prepare_arithmetic_witness<'a>(
        &'a self,
        instance: &'a [&'a [Fp]],
        advice: impl Fn(usize) -> Option<Fp> + 'a,
    ) -> impl FnOnce((Bits, Operands)) -> Result<Witness, &'static str> + 'a {
        let finish = self.prepare_arithmetic_witness_sized(instance, advice, 0);
        move |(bits, operands)| {
            let (packed, values) = finish(bits)?;
            Ok((packed, values, operands))
        }
    }

    /// Assemble the field witness up to its first read of a binary slot,
    /// pre-sizing the packed buffer to at least `min_words` words. The
    /// returned closure takes only the evaluated binary bits so product
    /// operands can be assembled asynchronously.
    #[cfg(feature = "multicore")]
    pub(crate) fn prepare_arithmetic_witness_sized<'a>(
        &'a self,
        instance: &'a [&'a [Fp]],
        advice: impl Fn(usize) -> Option<Fp> + 'a,
        min_words: usize,
    ) -> impl FnOnce(Bits) -> Result<(Packed, Vec<Fp>), &'static str> + 'a {
        let mut progress = WitnessProgress::new(self, min_words);
        let prepared = self.fill_witness::<true>(instance, &advice, &mut progress);
        move |binary_bits| {
            prepared?;
            self.finish_witness_bits(instance, &binary_bits, advice, progress)
        }
    }

    fn finish_witness(
        &self,
        instance: &[&[Fp]],
        (binary_bits, binary_operands): (Bits, Operands),
        advice: impl Fn(usize) -> Option<Fp>,
        progress: WitnessProgress,
    ) -> Result<Witness, &'static str> {
        let (packed, values) =
            self.finish_witness_bits(instance, &binary_bits, advice, progress)?;
        Ok((packed, values, binary_operands))
    }

    fn finish_witness_bits(
        &self,
        instance: &[&[Fp]],
        binary_bits: &Bits,
        advice: impl Fn(usize) -> Option<Fp>,
        mut progress: WitnessProgress,
    ) -> Result<(Packed, Vec<Fp>), &'static str> {
        let packed = &mut progress.packed;
        let binary_len = self.binary.bit_count();
        if let Some(placement) = &self.separated_binary {
            placement.pack_witness(binary_bits, binary_len, packed)?;
        } else {
            for start in (0..binary_len).step_by(WORD_BITS) {
                let width = (binary_len - start).min(WORD_BITS);
                packed.write(
                    WordShape {
                        bit: self.binary_start + start,
                        width: width as u8,
                    },
                    binary_bits.window(start, width),
                )?;
            }
        }
        self.fill_witness::<false>(instance, &advice, &mut progress)?;
        Ok((progress.packed, progress.values))
    }

    fn fill_witness<const STOP_AT_BINARY: bool>(
        &self,
        instance: &[&[Fp]],
        advice: &impl Fn(usize) -> Option<Fp>,
        progress: &mut WitnessProgress,
    ) -> Result<(), &'static str> {
        let packed = &mut progress.packed;
        let values = &mut progress.values;
        let cell_value = |cell: Cell| {
            let index = cell as usize;
            if index < self.advice_len {
                advice(index).ok_or("missing advice cell required by the witness")
            } else {
                Ok(self.public_cell(instance, cell))
            }
        };
        // The slot the next step sets.
        let mut var = progress.var;
        for (index, step) in self.steps[progress.step..].iter().enumerate() {
            let step = step.step();
            // The compiler allocates field values and their bit products
            // below binary_start. A Packed step can also view a binary slot.
            if STOP_AT_BINARY && matches!(step, Step::Packed) {
                let slot = self.slots[var];
                if slot.bit() + slot.width() > self.binary_start {
                    progress.step += index;
                    progress.var = var;
                    return Ok(());
                }
            }
            let value = match step {
                Step::Read(cell) => cell_value(cell)?,
                Step::Evaluate(poly) => {
                    self.solve(&self.witness_polys[poly as usize], var as Var, values)
                }
                Step::BitProduct(product) => {
                    let [left, right] = self.witness_bit_operands[product as usize];
                    let left = packed.bit(self.slots[left as usize].bit());
                    let right = packed.bit(self.slots[right as usize].bit());
                    let bit = u64::from(left & right);
                    packed.write(
                        WordShape {
                            bit: self.slots[var].bit(),
                            width: 1,
                        },
                        bit,
                    )?;
                    values[var] = Fp::from(bit);
                    var += 1;
                    continue;
                }
                Step::Packed => {
                    values[var] = self.slots[var].read(packed);
                    var += 1;
                    continue;
                }
                Step::Select(selection) => {
                    let SelectionWitness {
                        inputs,
                        table,
                        selectors,
                    } = &self.witness_selections[selection as usize];
                    let table = &self.witness_tables[*table as usize];
                    let candidate: Vec<_> =
                        inputs.iter().map(|value| value.evaluate(values)).collect();
                    let chosen = table
                        .iter()
                        .position(|row| row == &candidate)
                        .ok_or("lookup fails")?;
                    let chosen = selectors[chosen] as usize;
                    values[chosen] = Fp::ONE;
                    self.slots[chosen].write(packed, Fp::ONE)?;
                    var += selectors.len();
                    continue;
                }
            };
            values[var] = value;
            self.slots[var].write(packed, value)?;
            var += 1;
        }
        progress.step = self.steps.len();
        progress.var = var;
        Ok(())
    }
}

#[cfg(feature = "std")]
impl Compiler {
    /// Bind `binary`, which the relation is given afterwards, to the
    /// field side. Nothing of the circuit is changed.
    fn bind_binary_of(
        &mut self,
        binary: &BinaryCircuit,
        bindings: Vec<(usize, usize, Atom)>,
    ) -> Result<(), &'static str> {
        let offset = self.relation.bits;
        self.relation.binary_start = offset;
        self.relation.bits = offset
            .checked_add(binary.bits)
            .ok_or("binary witness too large")?;
        self.bind_word_additions(&binary.additions, offset)?;
        for (start, width, atom) in bindings {
            if start.checked_add(width).is_none_or(|end| end > binary.bits) {
                return Err("invalid binary binding interval");
            }
            let view = self.view(offset + start, width);
            self.step(Step::Packed, view)?;
            if width == Fp::NUM_BITS as usize {
                self.canonical(Value::Var(view))?;
            }
            let value = self.read(atom)?;
            self.emit(Poly::value(Value::Var(view)).add(Poly::value(value).scale(-Fp::ONE)))?;
        }
        Ok(())
    }

    fn bind_word_additions(
        &mut self,
        additions: &[super::binary_circuit::word_additions::Addition],
        offset: usize,
    ) -> Result<(), &'static str> {
        // Word outputs and their inputs share the preceding binary allocation.
        let mut words = BTreeMap::new();
        for add in additions {
            self.emit_word_addition(offset, add, &mut words)?;
        }
        Ok(())
    }

    /// The packed slots bound the residual below the Pallas modulus in
    /// absolute value, so the field equality also holds over the integers.
    fn emit_word_addition(
        &mut self,
        offset: usize,
        add: &super::binary_circuit::word_additions::Addition,
        words: &mut BTreeMap<(usize, usize), Var>,
    ) -> Result<(), &'static str> {
        use super::binary_circuit::word_additions::Bit;

        let mut equation = Poly::default();
        for input in add.inputs() {
            let mut i = 0;
            while i < input.len() {
                let coefficient = Fp::from(1u64 << i);
                match input[i] {
                    Bit::Constant(value) => {
                        if value {
                            equation.constant += coefficient;
                        }
                        i += 1;
                    }
                    Bit::Witness {
                        slot,
                        inverted: true,
                    } => {
                        equation.constant += coefficient;
                        let var = self.word_view(words, offset + slot as usize, 1);
                        equation.linear.push((var, -coefficient));
                        i += 1;
                    }
                    Bit::Witness {
                        slot,
                        inverted: false,
                    } => {
                        let first = i;
                        i += 1;
                        while input.get(i).is_some_and(|bit| {
                            matches!(bit, Bit::Witness { slot: next, inverted: false } if *next as usize == slot as usize + i - first)
                        }) {
                            i += 1;
                        }
                        let var = self.word_view(words, offset + slot as usize, i - first);
                        equation.linear.push((var, coefficient));
                    }
                }
            }
        }
        let result = self.word_view(words, offset + add.output as usize, add.width);
        let carry_out = self.word_view(words, offset + add.carry(), add.carry_width);
        equation.linear.push((result, -Fp::ONE));
        equation
            .linear
            .push((carry_out, -Fp::from_u128(1u128 << add.width)));
        self.emit(equation)
    }

    fn word_view(
        &mut self,
        words: &mut BTreeMap<(usize, usize), Var>,
        bit: usize,
        width: usize,
    ) -> Var {
        *words.entry((bit, width)).or_insert_with(|| {
            let var = self.view(bit, width);
            self.step(Step::Packed, var)
                .expect("a packed step has no index");
            var
        })
    }

    /// Require a full-width binary integer to be the canonical field representative.
    fn canonical(&mut self, value: Value) -> Result<(), &'static str> {
        let mut modulus = (-Fp::ONE).to_repr();
        modulus[0] = modulus[0].checked_add(1).expect("Pallas modulus low byte");
        let mut less = Poly::value(Value::Constant(Fp::ZERO));
        for i in 0..Fp::NUM_BITS as usize {
            let x = Poly::value(self.bit(value, i));
            let one_minus_x = Poly::value(Value::Constant(Fp::ONE)).add(x.clone().scale(-Fp::ONE));
            let smaller = if modulus[i / 8] >> (i % 8) & 1 != 0 {
                one_minus_x.add(self.multiply(x, less)?)
            } else {
                self.multiply(one_minus_x, less)?
            };
            less = Poly::value(Value::Var(self.assign(smaller, 1)?));
        }
        self.emit(less.add(Poly::value(Value::Constant(-Fp::ONE))))
    }

    fn view(&mut self, bit: usize, width: usize) -> Var {
        let var = self.relation.slots.len().try_into().unwrap();
        self.relation.slots.push(Slot::new(bit, width));
        var
    }

    /// Add a witness step that sets `var`, or the slots from `var` on.
    pub(super) fn step(&mut self, step: Step, var: Var) -> Result<(), &'static str> {
        self.relation.steps.push(PackedStep::new(step)?);
        self.step_slots.push(var);
        Ok(())
    }

    /// Sort the products by degree for the factored gate sumcheck, group
    /// them and their factor bounds by it, and sort the bit products by their
    /// shared right factor. The witness polynomials name products by index,
    /// so they follow.
    fn order_products(&mut self) {
        let (products, bit_products, _) = self.products_and_slots();
        products.order();
        products::order_bit_products(bit_products);
    }

    /// What [`Self::order_products`] reads and writes of the products, the
    /// bit products that it sorts, and the slots, which it does not read.
    /// A caller that has the three apart can order the products, sort the
    /// bit products and move the slots at a time.
    fn products_and_slots(&mut self) -> (products::Products<'_>, &mut [BitProduct], &mut [Slot]) {
        let relation = &mut self.relation;
        let products = products::Products {
            degrees: &self.product_degrees,
            factored: relation.factored,
            products: &mut relation.products,
            factor_bounds: &mut relation.factor_bounds,
            groups: &mut relation.product_groups,
            witness: &mut relation.witness_products,
        };
        (products, &mut relation.bit_products, &mut relation.slots)
    }

    /// The witness steps name no slots, so check that they set every slot
    /// once and in order. This runs before the bit products are sorted, while
    /// they are in step order.
    fn check_step_order(&self) -> Result<(), &'static str> {
        const ERROR: &str = "witness steps are out of slot order";
        let relation = &self.relation;
        let mut next = 0;
        for (step, &var) in relation.steps.iter().zip(&self.step_slots) {
            if var != next {
                return Err(ERROR);
            }
            next += match step.step() {
                Step::Select(selection) => {
                    let selectors = &relation.witness_selections[selection as usize].selectors;
                    if !selectors
                        .iter()
                        .copied()
                        .eq(var..var + offset(selectors.len()))
                    {
                        return Err(ERROR);
                    }
                    offset(selectors.len())
                }
                Step::BitProduct(product) => {
                    if relation.bit_products[product as usize].output != var {
                        return Err(ERROR);
                    }
                    1
                }
                Step::Read(_) | Step::Evaluate(_) | Step::Packed => 1,
            };
        }
        if next as usize != relation.slots.len() {
            return Err(ERROR);
        }
        Ok(())
    }

    fn allocate(&mut self, width: usize) -> Var {
        let bit = self.relation.bits;
        self.relation.bits += width;
        self.view(bit, width)
    }

    fn read(&mut self, atom: Atom) -> Result<Value, &'static str> {
        let Atom::Cell(cell) = atom else {
            let Atom::Const(value) = atom else {
                unreachable!()
            };
            return Ok(Value::Constant(value));
        };
        if let Some(var) = self.sources.get(cell as usize) {
            return Ok(Value::Var(var));
        }
        let width = self.widths.get(cell as usize) as usize;
        let public = cell as usize >= self.relation.advice_len;
        if width == 0 && !public {
            return Ok(Value::Constant(Fp::ZERO));
        }
        let var = self.allocate(width);
        self.sources.set(cell as usize, var)?;
        self.step(Step::Read(cell), var)?;
        if public {
            self.relation
                .public
                .push((self.relation.equations.len(), cell));
            self.emit(Poly::value(Value::Var(var)))?;
        }
        Ok(Value::Var(var))
    }

    /// A range check discharged by a slot's width emits no equation. Remember a
    /// public cell, so that the check binds its instance value even when no
    /// other constraint reads the cell. A declared advice width that reaches a
    /// public cell is such a check, and starts in this list.
    fn pack_public(&mut self, cell: Cell) {
        if cell as usize >= self.relation.advice_len {
            self.packed_public.push(cell);
        }
    }

    /// Give each remembered public cell its slot and instance equation. Doing
    /// this after the gates and lookups keeps every slot they read in place.
    fn bind_packed_public(&mut self) -> Result<(), &'static str> {
        for cell in core::mem::take(&mut self.packed_public) {
            self.read(Atom::Cell(cell))?;
        }
        Ok(())
    }

    fn bit(&mut self, value: Value, index: usize) -> Value {
        match value {
            Value::Constant(value) => Value::Constant(Fp::from(u64::from(
                value.to_repr()[index / 8] >> (index % 8) & 1,
            ))),
            Value::Var(var) => {
                let slot = self.relation.slots[var as usize];
                if index >= slot.width() {
                    return Value::Constant(Fp::ZERO);
                }
                if slot.width() == 1 {
                    return Value::Var(var);
                }
                let bit = slot.bit() + index;
                let view = if let Some(&view) = self.views.get(&bit) {
                    view
                } else {
                    let view = self.view(bit, 1);
                    self.step(Step::Packed, view)
                        .expect("a packed step has no index");
                    self.views.insert(bit, view);
                    view
                };
                Value::Var(view)
            }
        }
    }

    /// Whether [`Self::read`] gives `cell` a slot. It gives none to a cell
    /// of no width that is not public, which is the constant zero. The
    /// answer for a cell does not change: only reading it gives it a slot.
    fn has_slot(&self, cell: Cell) -> bool {
        // Nearly every cell has a width, and the widths are a quarter of
        // the size of the slots, so they are asked first.
        self.widths.get(cell as usize) != 0
            || cell as usize >= self.relation.advice_len
            || self.sources.get(cell as usize).is_some()
    }

    /// What [`Self::expression`] makes of `gate`, with each cell in place of
    /// its slot, and the cells in the order that it reads them. `None` if a
    /// product in the gate is split, which takes a slot.
    ///
    /// This reads the compiler and changes nothing, so the gates can be
    /// compiled all at once.
    fn gate(&self, gate: &Gate) -> Option<CompiledGate> {
        let mut compiled = CompiledGate::default();
        let (gate, numbered) = gate.view();
        let (poly, cells) = (&mut compiled.poly, &mut compiled.cells);
        self.accumulate_cells(gate, numbered, Fp::ONE, poly, cells)?;
        Some(compiled)
    }

    /// [`Self::gate`], compiling once the gates that differ only in their
    /// cells. With the compiled gate come the cells of a gate that has an
    /// expression of its own, in the order of their first use. `None` for
    /// a gate that is compiled by itself.
    ///
    /// The gates of a shape are one expression over other cells. What
    /// `gate` makes of it depends, beyond the expression, on which of the
    /// cells have a slot and on the order of the cells, since a form is
    /// kept in the order of its cells. Two gates alike in that give the
    /// same polynomial, each over its own cells. So the first is compiled,
    /// and every other is given the result, to write with its own cells.
    ///
    /// A gate that a pass rewrote has an expression of its own. The pass
    /// rewrites the gates of a shape alike, so most of these are again one
    /// expression over other cells, and the expression is read to find
    /// that out, which takes less than compiling it.
    #[allow(clippy::type_complexity)]
    fn compiled_shape(
        &self,
        gate: &Gate,
        shapes: &CompiledShapes,
        scratch: &mut Scratch,
    ) -> Option<(Option<alloc::sync::Arc<CompiledShape>>, Box<[Cell]>)> {
        let Scratch { key, order, asked } = scratch;
        key.clear();
        let mut own = Vec::new();
        let (shape, cells) = match gate.shaped() {
            Some((shape, cells)) => {
                key.reserve(8 + 3 * cells.len());
                key.extend_from_slice(&(alloc::sync::Arc::as_ptr(shape) as usize).to_le_bytes());
                (Some(shape), cells)
            }
            None => {
                // No shape is at address zero.
                key.extend_from_slice(&0usize.to_le_bytes());
                Self::expression_key(gate.view().0, key, &mut own)?;
                (None, &own[..])
            }
        };
        // Whether each cell has a slot, and where the cell comes among the
        // cells in their order: the numbers of the cells in the order of
        // the cells. A cell above its number in one word sorts without
        // looking the cell up.
        order.clear();
        order.extend(
            (cells.iter().zip(0u64..)).map(|(&cell, number)| u64::from(cell) << 32 | number),
        );
        order.sort_unstable();
        for (&cell, &place) in cells.iter().zip(order.iter()) {
            key.push(u8::from(self.has_slot(cell)));
            key.extend_from_slice(&(place as u16).to_le_bytes());
        }
        if let Some(compiled) = asked.get(&key[..]) {
            return Some((compiled.clone(), own.into_boxed_slice()));
        }
        let known = shapes
            .read()
            .expect("no panic with the lock")
            .get(&key[..])
            .cloned();
        let compiled = known.unwrap_or_else(|| {
            let compiled = self.gate(gate).map(
                |CompiledGate {
                     mut poly,
                     cells: read,
                 }| {
                    let number = |cell: Cell| {
                        let number = cells.iter().position(|&other| other == cell);
                        number.expect("a cell of the gate") as Cell
                    };
                    let numbered = |form: &mut LinearForm| {
                        for (cell, _) in form.iter_mut() {
                            *cell = number(*cell);
                        }
                    };
                    numbered(&mut poly.linear);
                    for product in &mut poly.products {
                        let FactoredProduct {
                            left, right, extra, ..
                        } = product;
                        [left, right].into_iter().chain(extra).for_each(numbered);
                    }
                    let read = read.into_iter().map(number).collect();
                    alloc::sync::Arc::new(CompiledShape::new(poly, read, shape.cloned()))
                },
            );
            let mut shapes = shapes.write().expect("no panic with the lock");
            shapes.entry(key.clone()).or_insert(compiled).clone()
        });
        asked.insert(key.clone(), compiled.clone());
        Some((compiled, own.into_boxed_slice()))
    }

    /// Add to `key` everything of `expression` but which cells it reads:
    /// its nodes in order, each constant, and for a cell its number among
    /// the distinct cells in the order of their first use, which are added
    /// to `cells`. `None` for an expression with more cells than are worth
    /// numbering this way.
    fn expression_key(expression: &Expr, key: &mut Vec<u8>, cells: &mut Vec<Cell>) -> Option<()> {
        const MOST_CELLS: usize = 1 << u8::BITS;
        // Most constants are one or its negation, and the comparison is
        // cheaper than the canonical bytes.
        fn constant_key(constant: &Fp, key: &mut Vec<u8>) {
            if *constant == Fp::ONE {
                key.push(0);
            } else if *constant == -Fp::ONE {
                key.push(1);
            } else {
                key.push(2);
                key.extend_from_slice(constant.to_repr().as_ref());
            }
        }
        match expression {
            Expr::Atom(Atom::Const(constant)) => {
                key.push(0);
                constant_key(constant, key);
            }
            Expr::Atom(Atom::Cell(cell)) => {
                let known = cells.iter().position(|other| other == cell);
                let number = match known {
                    Some(number) => number,
                    None if cells.len() == MOST_CELLS => return None,
                    None => {
                        cells.push(*cell);
                        cells.len() - 1
                    }
                };
                key.extend_from_slice(&[1, number as u8]);
            }
            Expr::Neg(value) => {
                key.push(2);
                Self::expression_key(value, key, cells)?;
            }
            Expr::Scale(constant, value) => {
                key.push(3);
                constant_key(constant, key);
                Self::expression_key(value, key, cells)?;
            }
            Expr::Add(left, right) | Expr::Mul(left, right) => {
                key.push(if matches!(expression, Expr::Add(..)) {
                    4
                } else {
                    5
                });
                Self::expression_key(left, key, cells)?;
                Self::expression_key(right, key, cells)?;
            }
        }
        Some(())
    }

    /// Read the cells of a gate of a compiled shape and write its
    /// equation: what [`Self::place`] and [`Self::emit`] do with the
    /// polynomial of the shape over these cells, without making it.
    ///
    /// The polynomial of the shape is as `emit` writes one, so all that
    /// is left for a gate is the order of each form, which is the order of
    /// the slots of its cells. A coefficient is the same for every gate of
    /// the shape, so only the first gate looks it up, in the order that
    /// `emit` does, and the others are given its index.
    fn emit_shaped(&mut self, shape: &CompiledShape, cells: &[Cell]) -> Result<(), &'static str> {
        for &number in &shape.cells {
            // A gate was compiled ahead with the cells that have slots,
            // and a cell does not lose its slot.
            if !matches!(
                self.read(Atom::Cell(cells[number as usize]))?,
                Value::Var(_)
            ) {
                return Err("a compiled gate read a cell without a slot");
            }
        }
        self.special_coefficients();
        let mut ordered: Vec<(Var, shaped::Code)> = Vec::new();
        // Write a form of the shape.
        let mut store = |c: &mut Self, form: &[shaped::ShapeTerm]| {
            ordered.clear();
            ordered.extend(form.iter().map(|&(number, code)| {
                let cell = cells[number as usize] as usize;
                (c.sources.get(cell).expect("the cell was read"), code)
            }));
            ordered.sort_unstable_by_key(|&(var, _)| var);
            let start = offset(c.terms_len());
            c.relation.terms.reserve(form.len());
            for &(var, code) in &ordered {
                let coefficient = c.intern_shaped(shape, code);
                c.relation.terms.push((var, coefficient));
            }
            start..offset(c.terms_len())
        };
        let equation = self.relation.equations.len();
        let constant = self.intern_shaped(shape, shape.constant);
        let (linear, mut rest) = shape.linear();
        let linear = store(self, linear);
        self.relation.equations.push(Equation { constant, linear });
        for (coefficient, forms) in shape.products() {
            self.product_degrees.push(offset(forms.len()));
            self.relation.factor_bounds.push(offset(self.terms_len()));
            for &form in forms {
                let (form, after) = rest.split_at(form as usize);
                rest = after;
                let end = store(self, form).end;
                self.relation.factor_bounds.push(end);
            }
            let coefficient = self.intern_shaped(shape, coefficient);
            self.relation.products.push(Product {
                equation: offset(equation),
                coefficient,
            });
        }
        shape.set_written();
        Ok(())
    }

    /// How many terms the relation has, with those that gates have left
    /// for later: where the next term goes.
    fn terms_len(&self) -> usize {
        self.relation.terms.len() + self.later.terms
    }

    /// [`Self::emit_shaped`] for a gate of a shape that has written a
    /// gate, with the terms left for [`Self::write_later`]: the cells are
    /// read, and the equation and its products are written with the place
    /// of each form among the terms.
    fn emit_shaped_later(
        &mut self,
        shape: alloc::sync::Arc<CompiledShape>,
        cells: Box<[Cell]>,
    ) -> Result<(), &'static str> {
        for &number in &shape.cells {
            if !matches!(
                self.read(Atom::Cell(cells[number as usize]))?,
                Value::Var(_)
            ) {
                return Err("a compiled gate read a cell without a slot");
            }
        }
        let equation = self.relation.equations.len();
        let start = self.terms_len();
        let mut end = start + shape.linear().0.len();
        self.relation.equations.push(Equation {
            constant: shape.index(shape.constant),
            linear: offset(start)..offset(end),
        });
        for (coefficient, forms) in shape.products() {
            self.product_degrees.push(offset(forms.len()));
            self.relation.factor_bounds.push(offset(end));
            for &form in forms {
                end += form as usize;
                self.relation.factor_bounds.push(offset(end));
            }
            self.relation.products.push(Product {
                equation: offset(equation),
                coefficient: shape.index(coefficient),
            });
        }
        self.later.leave(self.relation.terms.len(), shape, cells);
        debug_assert_eq!(end, self.terms_len());
        Ok(())
    }

    /// Write the terms that gates left for later, on this thread and the
    /// workers that are free.
    fn write_later(&mut self) {
        if self.later.is_empty() {
            return;
        }
        let later = core::mem::take(&mut self.later);
        let terms = &mut self.relation.terms;
        *terms = later.write(terms, &self.sources, terms.capacity());
    }

    /// [`Self::accumulate`] with cells for slots, as [`Self::gate`] says.
    /// With `numbered`, a cell of the expression is the number of one of
    /// those cells, as in the expression of a [`layout::Shape`].
    fn accumulate_cells(
        &self,
        expression: &Expr,
        numbered: Option<&[Cell]>,
        scale: Fp,
        poly: &mut Poly,
        cells: &mut Vec<Cell>,
    ) -> Option<()> {
        match expression {
            Expr::Atom(Atom::Const(constant)) => poly.constant += *constant * scale,
            Expr::Atom(Atom::Cell(cell)) => {
                let cell = numbered.map_or(*cell, |cells| cells[*cell as usize]);
                // A cell without a slot is zero, and reading it does nothing.
                if self.has_slot(cell) {
                    cells.push(cell);
                    poly.linear.push((cell, scale));
                }
            }
            Expr::Neg(value) => self.accumulate_cells(value, numbered, -scale, poly, cells)?,
            Expr::Scale(c, value) => {
                self.accumulate_cells(value, numbered, scale * *c, poly, cells)?;
            }
            Expr::Add(a, b) => {
                self.accumulate_cells(a, numbered, scale, poly, cells)?;
                self.accumulate_cells(b, numbered, scale, poly, cells)?;
            }
            Expr::Mul(a, b) => {
                let mut factor = |expression| {
                    let mut poly = Poly::default();
                    self.accumulate_cells(expression, numbered, Fp::ONE, &mut poly, cells)?;
                    poly.normalize();
                    Some(poly)
                };
                let a = factor(a)?;
                let b = factor(b)?;
                let product = if a.products.is_empty() && a.linear.is_empty() {
                    b.scale(a.constant)
                } else if b.products.is_empty() && b.linear.is_empty() {
                    a.scale(b.constant)
                } else {
                    let split = Poly::splits(&a, &b, self.relation.factored);
                    if split && !(a.products.is_empty() && b.products.is_empty()) {
                        return None;
                    }
                    Poly::product(a, b)
                };
                poly.constant += product.constant * scale;
                let linear = product.linear.into_iter();
                poly.linear.extend(linear.map(|(var, c)| (var, c * scale)));
                poly.products
                    .extend(product.products.into_iter().map(|mut term| {
                        term.coefficient *= scale;
                        term
                    }));
            }
        }
        Some(())
    }

    /// Read the cells of a gate that [`Self::gate`] compiled, in its order,
    /// and put each cell's slot in its place. This is the polynomial that
    /// [`Self::expression`] makes of the gate, with the same reads.
    ///
    /// A linear form is kept in the order of its slots, so each is put in
    /// that order again. `None`, with the cells read, if a cell has no slot
    /// after all.
    fn place(&mut self, compiled: CompiledGate) -> Result<Option<Poly>, &'static str> {
        let CompiledGate { mut poly, cells } = compiled;
        for cell in cells {
            if !matches!(self.read(Atom::Cell(cell))?, Value::Var(_)) {
                return Ok(None);
            }
        }
        let sources = &self.sources;
        let slots = |form: &mut LinearForm| {
            for (var, _) in form.iter_mut() {
                *var = sources.get(*var as usize).expect("the cell was read");
            }
        };
        slots(&mut poly.linear);
        for product in &mut poly.products {
            let FactoredProduct {
                left, right, extra, ..
            } = product;
            for form in [left, right].into_iter().chain(extra) {
                slots(form);
                form.sort_unstable_by_key(|&(var, _)| var);
            }
        }
        Ok(Some(poly))
    }

    fn expression(&mut self, expression: Expr) -> Result<Poly, &'static str> {
        let mut poly = Poly::default();
        self.accumulate(expression, Fp::ONE, &mut poly)?;
        Ok(poly)
    }

    /// Add `scale` times `expression` to `poly`.
    ///
    /// A gate is mostly sums, negations and scalings of cells. Making a
    /// polynomial for each of those nodes, to scale it and append it to
    /// another, is an allocation and a pass for each node. This carries the
    /// scale down and appends each term once. The terms come in the same
    /// order with the same coefficients, and the cells are read in the same
    /// order.
    fn accumulate(
        &mut self,
        expression: Expr,
        scale: Fp,
        poly: &mut Poly,
    ) -> Result<(), &'static str> {
        match expression {
            Expr::Atom(atom) => match self.read(atom)? {
                Value::Constant(constant) => poly.constant += constant * scale,
                Value::Var(var) => poly.linear.push((var, scale)),
            },
            Expr::Neg(value) => self.accumulate(*value, -scale, poly)?,
            Expr::Scale(c, value) => self.accumulate(*value, scale * c, poly)?,
            Expr::Add(a, b) => {
                self.accumulate(*a, scale, poly)?;
                self.accumulate(*b, scale, poly)?;
            }
            Expr::Mul(a, b) => {
                let a = self.expression(*a)?;
                let b = self.expression(*b)?;
                let product = self.multiply(a, b)?;
                poly.constant += product.constant * scale;
                let linear = product.linear.into_iter();
                poly.linear.extend(linear.map(|(var, c)| (var, c * scale)));
                poly.products
                    .extend(product.products.into_iter().map(|mut term| {
                        term.coefficient *= scale;
                        term
                    }));
            }
        }
        Ok(())
    }

    fn multiply(&mut self, mut a: Poly, mut b: Poly) -> Result<Poly, &'static str> {
        a.normalize();
        b.normalize();
        if a.products.is_empty() && a.linear.is_empty() {
            return Ok(b.scale(a.constant));
        }
        if b.products.is_empty() && b.linear.is_empty() {
            return Ok(a.scale(b.constant));
        }
        if Poly::splits(&a, &b, self.relation.factored) {
            for poly in [&mut a, &mut b] {
                if !poly.products.is_empty() {
                    *poly = self.materialize(core::mem::take(poly))?;
                }
            }
        }
        Ok(Poly::product(a, b))
    }

    fn assign(&mut self, poly: Poly, bits: usize) -> Result<Var, &'static str> {
        let index = u32::try_from(self.relation.witness_polys.len())
            .map_err(|_| "too many witness polynomials")?;
        let var = self.allocate(bits);
        self.step(Step::Evaluate(index), var)?;
        // The equation holds the polynomial, so the witness solves it for
        // the slot instead of keeping the polynomial again.
        let equation = offset(self.relation.equations.len());
        let products = offset(self.relation.products.len());
        self.emit(poly.add(Poly::value(Value::Var(var)).scale(-Fp::ONE)))?;
        let start = offset(self.relation.witness_products.len());
        self.relation.witness_products.extend(
            (products..offset(self.relation.products.len())).map(|product| WitnessProduct {
                product,
                ..WitnessProduct::default()
            }),
        );
        self.relation.witness_polys.push(WitnessPoly {
            equation,
            products: start..offset(self.relation.witness_products.len()),
        });
        Ok(var)
    }

    fn materialize(&mut self, mut poly: Poly) -> Result<Poly, &'static str> {
        poly.normalize();
        if poly.linear.is_empty() && poly.products.is_empty() {
            return Ok(poly);
        }
        let key = poly.key();
        let var = if let Some(&var) = self.materialized.get(&key) {
            var
        } else {
            let var = self.assign(poly, Fp::NUM_BITS as usize)?;
            self.materialized.insert(key, var);
            var
        };
        Ok(Poly::value(Value::Var(var)))
    }

    fn emit(&mut self, mut poly: Poly) -> Result<(), &'static str> {
        poly.normalize();
        let equation = self.relation.equations.len();
        let constant = self.intern_coefficient(poly.constant);
        let linear = self.store_terms(poly.linear);
        self.relation.equations.push(Equation { constant, linear });
        for factors in poly.products {
            self.product_degrees.push(offset(factors.len()));
            self.relation.factor_bounds.push(offset(self.terms_len()));
            let FactoredProduct {
                left,
                right,
                extra,
                coefficient,
            } = factors;
            for form in [left, right].into_iter().chain(extra) {
                let end = self.store_terms(form).end;
                self.relation.factor_bounds.push(end);
            }
            let coefficient = self.intern_coefficient(coefficient);
            self.relation.products.push(Product {
                equation: offset(equation),
                coefficient,
            });
        }
        Ok(())
    }

    fn intern_coefficient(&mut self, value: Fp) -> Coefficient {
        self.special_coefficients();
        // Most coefficients are one of these three, and the comparison is
        // cheaper than the canonical bytes that the table is keyed by.
        for (index, special) in Coefficient::special() {
            if value == special {
                return index;
            }
        }
        let coefficients = &mut self.relation.coefficients;
        *self
            .coefficient_indices
            .entry(value.to_repr())
            .or_insert_with(|| {
                let index = Coefficient(offset(coefficients.len()));
                coefficients.push(value);
                index
            })
    }

    /// Give the special coefficients their indices, which are the first.
    fn special_coefficients(&mut self) {
        let coefficients = &mut self.relation.coefficients;
        if coefficients.is_empty() {
            for (index, special) in Coefficient::special() {
                assert_eq!(index.0 as usize, coefficients.len());
                self.coefficient_indices.insert(special.to_repr(), index);
                coefficients.push(special);
            }
        }
    }

    /// The index of a coefficient of `shape`, which its first gate looks
    /// up: the same index as [`Self::intern_coefficient`] gives its value,
    /// given when this is called, so the coefficients of a relation are in
    /// the same order. A coefficient that a gate of the shape has looked
    /// up is not looked up again.
    fn intern_shaped(&mut self, shape: &CompiledShape, code: shaped::Code) -> Coefficient {
        use core::sync::atomic::Ordering::Relaxed;
        let place = match code.other() {
            Ok(place) => place,
            Err(special) => return special,
        };
        let known = shape.interned[place].load(Relaxed);
        if known != NOT_INTERNED {
            return Coefficient(known);
        }
        let repr = shape.others[place];
        let coefficients = &mut self.relation.coefficients;
        let index = *self.coefficient_indices.entry(repr).or_insert_with(|| {
            let index = Coefficient(offset(coefficients.len()));
            // The bytes are those of a coefficient.
            coefficients.push(Fp::from_repr(repr).unwrap());
            index
        });
        shape.interned[place].store(index.0, Relaxed);
        index
    }

    fn store_terms(&mut self, form: LinearForm) -> Span {
        let start = offset(self.terms_len());
        self.relation.terms.reserve(form.len());
        for (var, value) in form {
            let coefficient = self.intern_coefficient(value);
            self.relation.terms.push((var, coefficient));
        }
        start..offset(self.terms_len())
    }

    fn lookup_inputs(&mut self, row: Vec<Expr>, widths: &[u8]) -> Result<Vec<Value>, &'static str> {
        row.into_iter()
            .zip(widths)
            .map(|(expr, &width)| {
                if let Some(atom) = expr.atom() {
                    self.read(atom)
                } else {
                    let expression = self.expression(expr)?;
                    Ok(Value::Var(self.assign(expression, usize::from(width))?))
                }
            })
            .collect()
    }

    fn lookup(
        &mut self,
        lookup: layout::Lookup,
        indexed: Option<(LookupKind, Vec<[Fp; 4]>)>,
    ) -> Result<(), &'static str> {
        let widths = lookup.column_widths();
        if let Some((kind, table)) = indexed {
            let inputs: Vec<[Value; 4]> = lookup
                .inputs
                .into_iter()
                .map(|row| {
                    if row.len() != kind.columns() {
                        return Err("wrong indexed lookup arity");
                    }
                    let values = self.lookup_inputs(row, &widths)?;
                    let mut fields = [Value::Constant(Fp::ZERO); 4];
                    fields[..values.len()].copy_from_slice(&values);
                    Ok(fields)
                })
                .collect::<Result<_, _>>()?;
            return self.split_lookup(kind, &table, inputs);
        }
        let table = lookup.table;
        let arity = widths.len();
        let length = table.len();
        if arity == 1
            && length.is_power_of_two()
            && table
                .iter()
                .all(|row| u32::from(layout::bits(row[0])) <= length.ilog2())
        {
            // A cell's width already enforces membership in a complete
            // range table. A compound input needs its own bounded value.
            for row in lookup.inputs {
                let mut row = row.into_iter();
                let expression = row.next().ok_or("missing range input")?;
                if let Some(atom) = expression.atom() {
                    match atom {
                        Atom::Const(x) => {
                            if u32::from(layout::bits(x)) > length.ilog2() {
                                return Err("constant outside range table");
                            }
                        }
                        Atom::Cell(cell) => self.pack_public(cell),
                    }
                } else {
                    let expression = self.expression(expression)?;
                    self.assign(expression, usize::from(widths[0]))?;
                }
            }
            return Ok(());
        }

        let nibble_count = 1 << XOR_TABLE_BITS;
        let xor_table = arity == 4
            && length == nibble_count * nibble_count
            && table.iter().all(|row| {
                let bytes = [row[0], row[1], row[2], row[3]].map(|x| x.to_repr());
                let [a, b, c, msb] = bytes.each_ref().map(|b| b[0]);
                bytes.iter().all(|b| b[1..].iter().all(|&x| x == 0))
                    && usize::from(a) < nibble_count
                    && usize::from(b) < nibble_count
                    && c == a ^ b
                    && msb == c >> (XOR_TABLE_BITS - 1)
            });
        // The relation keeps the table once, for all the queries that select
        // from it.
        let table_index = u32::try_from(self.relation.witness_tables.len())
            .map_err(|_| "too many witness tables")?;
        let mut queried = false;
        for row in lookup.inputs {
            let inputs = self.lookup_inputs(row, &widths)?;
            if xor_table {
                for (&value, width) in
                    inputs
                        .iter()
                        .zip([XOR_TABLE_BITS, XOR_TABLE_BITS, XOR_TABLE_BITS, 1])
                {
                    if let Value::Constant(x) = value
                        && usize::from(layout::bits(x)) > width
                    {
                        return Err("constant outside XOR table");
                    }
                }
                for i in 0..XOR_TABLE_BITS {
                    let a = Poly::value(self.bit(inputs[0], i));
                    let b = Poly::value(self.bit(inputs[1], i));
                    let c = Poly::value(self.bit(inputs[2], i));
                    let product = self.multiply(a.clone(), b.clone())?.scale(-Fp::from(2));
                    self.emit(a.add(b).add(c.scale(-Fp::ONE)).add(product))?;
                }
                let a = Poly::value(self.bit(inputs[2], XOR_TABLE_BITS - 1));
                let b = Poly::value(self.bit(inputs[3], 0));
                self.emit(a.add(b.scale(-Fp::ONE)))?;
            } else {
                // Each query commits one selector bit per table row and adds
                // equations with one term per row. A table in an indexed form
                // avoids this cost only when the circuit declares its key.
                let selectors: Vec<_> = (0..length).map(|_| self.allocate(1)).collect();
                self.emit(Poly {
                    constant: -Fp::ONE,
                    linear: selectors.iter().map(|&v| (v, Fp::ONE)).collect(),
                    products: Vec::new(),
                })?;
                for (i, &input) in inputs.iter().enumerate() {
                    let selected = Poly {
                        linear: selectors
                            .iter()
                            .zip(table.iter())
                            .map(|(&v, row)| (v, row[i]))
                            .collect(),
                        ..Poly::default()
                    };
                    self.emit(selected.add(Poly::value(input).scale(-Fp::ONE)))?;
                }
                let index = u32::try_from(self.relation.witness_selections.len())
                    .map_err(|_| "too many witness selections")?;
                let first = selectors[0];
                self.relation.witness_selections.push(SelectionWitness {
                    inputs,
                    table: table_index,
                    selectors,
                });
                self.step(Step::Select(index), first)?;
                queried = true;
            }
        }
        if queried {
            self.relation.witness_tables.push(table);
        }
        Ok(())
    }
}

#[cfg(feature = "hinoki-trace")]
impl Relation {
    /// Expand the slot program so each instruction names the table entries
    /// it uses. References to equations and products use digest order.
    pub(crate) fn trace_program(&self) {
        if !crate::trace::enabled() {
            return;
        }
        let mut program = Vec::new();
        for step in &self.steps {
            match step.step() {
                Step::Read(cell) => {
                    program.push(0);
                    program.extend_from_slice(&cell.to_le_bytes());
                }
                Step::Evaluate(i) => {
                    program.push(1);
                    let poly = &self.witness_polys[i as usize];
                    program.extend_from_slice(&poly.equation.to_le_bytes());
                    let products = &self.witness_products[span(&poly.products)];
                    program.extend_from_slice(&(products.len() as u64).to_le_bytes());
                    for product in products {
                        program.extend_from_slice(&product.product.to_le_bytes());
                    }
                }
                Step::BitProduct(i) => {
                    program.push(2);
                    for x in self.witness_bit_operands[i as usize] {
                        program.extend_from_slice(&x.to_le_bytes());
                    }
                }
                Step::Packed => program.push(3),
                Step::Select(i) => {
                    program.push(4);
                    let sel = &self.witness_selections[i as usize];
                    program.extend_from_slice(&(sel.inputs.len() as u64).to_le_bytes());
                    for &input in &sel.inputs {
                        match input {
                            Value::Constant(x) => {
                                program.push(0);
                                program.extend_from_slice(&x.to_repr());
                            }
                            Value::Var(x) => {
                                program.push(1);
                                program.extend_from_slice(&x.to_le_bytes());
                            }
                        }
                    }
                    let table = &self.witness_tables[sel.table as usize];
                    program.extend_from_slice(&(table.len() as u64).to_le_bytes());
                    for (row, selector) in table.iter().zip(&sel.selectors) {
                        for x in row {
                            program.extend_from_slice(&x.to_repr());
                        }
                        program.extend_from_slice(&selector.to_le_bytes());
                    }
                }
            }
        }
        crate::trace::record("compile/program", &program);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Jobs add to slots anywhere, and the same slot from several jobs.
    #[cfg(feature = "multicore")]
    #[test]
    fn jobs_add_what_they_would_add_one_after_another() {
        // More slots than a piece holds, and a last piece that is short.
        for slots in [1usize, 5000, (1 << 14) + 3] {
            let value = |job: usize, i: usize| Fp::from((job * 1000 + i) as u64 + 1).square();
            let slot = |job: usize, i: usize| ((job * 7919 + i * 104_729) % slots) as Var;
            let jobs = 9;
            let mut expected: Vec<_> = (0..slots as u64).map(Fp::from).collect();
            let mut words = expected.clone();
            for job in 0..jobs {
                for i in 0..2000 + job {
                    if i % 3 == 0 {
                        expected[slot(job, i) as usize] -= value(job, i);
                    } else {
                        expected[slot(job, i) as usize] += value(job, i);
                    }
                }
            }
            scatter_jobs(&mut words, jobs, |job, words| {
                for i in 0..2000 + job {
                    if i % 3 == 0 {
                        words.sub(slot(job, i), value(job, i));
                    } else {
                        words.add(slot(job, i), || value(job, i));
                    }
                }
            });
            assert_eq!(words, expected);
        }
    }

    #[test]
    fn slot_write_checks_the_width_before_packing() {
        let start = 5;
        let mut packed = Packed::new(start + Fp::NUM_BITS as usize);
        let empty = packed.words.clone();
        let zero = Slot::new(start, 0);
        zero.write(&mut packed, Fp::ZERO).unwrap();
        assert_eq!(packed.words, empty);
        let mut value = Fp::ONE;
        for bit in 0..Fp::NUM_BITS as usize {
            packed.words.fill(0);
            let narrow = Slot::new(start, bit);
            assert_eq!(
                narrow.write(&mut packed, value),
                Err("Pallas witness exceeds its packed width"),
            );
            assert_eq!(packed.words, empty);

            let exact = Slot::new(start, bit + 1);
            exact.write(&mut packed, value).unwrap();
            assert_eq!(exact.read(&packed), value);
            value = value.double();
        }
    }

    /// The key that finds a compiled gate for a rewritten one has to tell
    /// apart every two expressions that compile differently, and nothing
    /// but the cells may be left out of it.
    #[test]
    fn an_expression_key_leaves_out_only_which_cells_are_read() {
        let cell = |cell| Box::new(Expr::Atom(Atom::Cell(cell)));
        let scale = |factor: u64, value| Box::new(Expr::Scale(Fp::from(factor), value));
        let key = |expression: &Expr| {
            let (mut key, mut cells) = (Vec::new(), Vec::new());
            Compiler::expression_key(expression, &mut key, &mut cells).unwrap();
            (key, cells)
        };
        let gate = |a, b, c, factor| {
            Expr::Add(
                Box::new(Expr::Mul(cell(a), cell(b))),
                scale(factor, Box::new(Expr::Neg(cell(c)))),
            )
        };
        let (first, cells) = key(&gate(7, 3, 7, 5));
        assert_eq!(cells, [7, 3]);
        // Other cells in the same places.
        assert_eq!(key(&gate(2, 9, 2, 5)), (first.clone(), vec![2, 9]));
        // A cell that is read again elsewhere, or not again.
        assert_ne!(key(&gate(2, 9, 9, 5)).0, first);
        assert_ne!(key(&gate(2, 9, 4, 5)).0, first);
        // Another constant, also where the first is one or its negation.
        assert_ne!(key(&gate(7, 3, 7, 6)).0, first);
        let one = key(&gate(7, 3, 7, 1)).0;
        assert_ne!(one, first);
        assert_ne!(
            key(&Expr::Scale(-Fp::ONE, cell(1))).0,
            key(&Expr::Scale(Fp::ONE, cell(1))).0
        );
        assert_ne!(
            key(&Expr::Scale(Fp::ONE, cell(1))).0,
            key(&Expr::Neg(cell(1))).0
        );
        // A sum is not a product, and a constant is not a scaling.
        assert_ne!(
            key(&Expr::Add(cell(1), cell(2))).0,
            key(&Expr::Mul(cell(1), cell(2))).0
        );
        // An expression with too many cells to number has no key.
        let many =
            (1..=1 << u8::BITS).fold(*cell(0), |sum, next| Expr::Add(Box::new(sum), cell(next)));
        let (mut key, mut cells) = (Vec::new(), Vec::new());
        assert!(Compiler::expression_key(&many, &mut key, &mut cells).is_none());
    }
    use halo2_proofs::{
        circuit::{Layouter, SimpleFloorPlanner, Value as CircuitValue},
        plonk::{
            Assignment, Circuit, Column, ConstraintSystem, Error, Fixed, Selector, TableColumn,
            backend::{Assembly, assemble},
        },
        poly::Rotation,
    };

    /// Enables a selector on the first row and loads a lookup table. Each test
    /// configures its own constraint system.
    struct LoadTable<const N: usize>(Vec<[u64; N]>);

    impl<const N: usize> Circuit<Fp> for LoadTable<N> {
        type Config = (Selector, [TableColumn; N]);
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self(self.0.clone())
        }

        fn configure(_: &mut ConstraintSystem<Fp>) -> Self::Config {
            unreachable!()
        }

        fn synthesize(
            &self,
            (selector, columns): Self::Config,
            mut layouter: impl Layouter<Fp>,
        ) -> Result<(), Error> {
            layouter.assign_region(|| "first row", |mut region| selector.enable(&mut region, 0))?;
            layouter.assign_table(
                || "table",
                |mut table| {
                    for (row, values) in self.0.iter().enumerate() {
                        for (&column, &value) in columns.iter().zip(values) {
                            let value = || CircuitValue::known(Fp::from(value));
                            table.assign_cell(|| "entry", column, row, value)?;
                        }
                    }
                    Ok(())
                },
            )
        }
    }

    fn assemble_on_usable_rows(cs: ConstraintSystem<Fp>, enabled: Column<Fixed>) -> Assembled<Fp> {
        let mut assembly = Assembly::new(4, &cs).unwrap();
        assembly
            .fill_from_row(enabled, 0, CircuitValue::known(Fp::ONE.into()))
            .unwrap();
        assembly.finish(cs)
    }

    fn binary_data(public: bool) -> Assembled<Fp> {
        let mut cs = ConstraintSystem::default();
        let advice = cs.advice_column();
        cs.enable_equality(advice);
        let instance = public.then(|| {
            let column = cs.instance_column();
            cs.enable_equality(column);
            column
        });
        let mut assembly = Assembly::new(4, &cs).unwrap();
        if let Some(instance) = instance {
            assembly.copy(advice.into(), 0, instance.into(), 0).unwrap();
        }
        assembly.finish(cs)
    }

    fn bound_binary(width: usize, cell: layout::CellAddress) -> BinaryCircuit {
        let mut builder = BinaryCircuit::builder();
        let wires = (0..width)
            .map(|_| builder.input().unwrap())
            .collect::<Vec<_>>();
        builder.bind(cell, &wires).unwrap();
        builder.build().unwrap()
    }

    fn satisfied(relation: &Relation, values: &[Fp], instance: &[&[Fp]]) -> bool {
        relation.failing(values, instance).is_empty()
    }

    fn packed_satisfied(relation: &Relation, packed: &Packed, instance: &[&[Fp]]) -> bool {
        let values = relation
            .slots
            .iter()
            .map(|slot| slot.read(packed))
            .collect::<Vec<_>>();
        satisfied(relation, &values, instance)
    }

    // Search the small fixtures directly. In particular, the honest witness
    // generator refuses missing lookup rows before it sets the selectors.
    fn admits_row<const N: usize>(relation: &Relation, row: [u64; N]) -> bool {
        let column = row.map(Fp::from);
        let instance = [&column[..]];
        assert!(relation.accepts_instance(&instance));
        assert!(relation.bits <= 8, "expected at most one byte of witness");
        (0..1 << relation.bits)
            .any(|word| packed_satisfied(relation, &Packed { words: vec![word] }, &instance))
    }

    fn test_compiler(relation: Relation, width: u8) -> Compiler {
        Compiler {
            widths: vec![width; relation.advice_len].into(),
            sources: layout::cells::Numbered::new(relation.advice_len),
            views: HashMap::default(),
            materialized: BTreeMap::new(),
            coefficient_indices: HashMap::default(),
            step_slots: Vec::new(),
            product_degrees: Vec::new(),
            packed_public: Vec::new(),
            later: later::Later::default(),
            relation,
        }
    }

    #[test]
    fn gates_share_a_compiled_shape_when_their_cells_are_in_the_same_order() {
        let relation =
            Relation::compile(&binary_data(false), InstanceShape::unbounded([])).unwrap();
        let compiler = test_compiler(relation, 8);
        let cell = |cell| Box::new(Expr::Atom(Atom::Cell(cell)));
        // A product of the first two cells, and the third.
        let gate = |cells: &[Cell]| {
            let product = Expr::Mul(cell(cells[0]), cell(cells[1]));
            let sum = (cells[2..].iter())
                .fold(product, |sum, &next| Expr::Add(Box::new(sum), cell(next)));
            Gate::from(sum)
        };
        let shapes = CompiledShapes::default();
        // One scratch for all of them, as the compiler has.
        let mut scratch = Scratch::default();
        let mut compiled = |cells: &[Cell]| {
            let (shape, own) =
                (compiler.compiled_shape(&gate(cells), &shapes, &mut scratch)).expect("few cells");
            assert_eq!(&own[..], cells);
            shape.expect("no product is split")
        };
        let first = compiled(&[1, 2, 3]);
        // Other cells in the same order, also after a longer gate and a
        // shorter one have used the scratch.
        assert!(alloc::sync::Arc::ptr_eq(&first, &compiled(&[5, 7, 9])));
        let longer = compiled(&[1, 2, 3, 4, 6]);
        assert!(!alloc::sync::Arc::ptr_eq(&first, &longer));
        assert!(alloc::sync::Arc::ptr_eq(&first, &compiled(&[0, 4, 15])));
        assert!(alloc::sync::Arc::ptr_eq(
            &longer,
            &compiled(&[2, 3, 5, 8, 13])
        ));
        // The same expression over cells in another order is another shape:
        // a form is kept in the order of its cells.
        let reversed = compiled(&[9, 7, 5]);
        assert!(!alloc::sync::Arc::ptr_eq(&first, &reversed));
        assert!(alloc::sync::Arc::ptr_eq(&reversed, &compiled(&[3, 2, 1])));
        assert!(!alloc::sync::Arc::ptr_eq(&first, &compiled(&[2, 1, 3])));
        assert_eq!(shapes.read().unwrap().len(), 4);
    }

    /// A gate that leaves its terms for later has the terms that it writes
    /// in its turn, where it would have written them, and the coefficients
    /// of the relation are in the same order.
    #[test]
    fn the_terms_left_for_later_are_those_written_in_turn() {
        let cell = |cell| Box::new(Expr::Atom(Atom::Cell(cell)));
        let scaled = |by: u64, of: Cell| Box::new(Expr::Scale(Fp::from(by), cell(of)));
        // (a + 3b) c + 5d + 3a, whose forms take the order of the slots.
        let gate = |cells: &[Cell]| {
            let sum = Box::new(Expr::Add(cell(cells[0]), scaled(3, cells[1])));
            let product = Box::new(Expr::Mul(sum, cell(cells[2])));
            let rest = Box::new(Expr::Add(product, scaled(5, cells[3])));
            Gate::from(Expr::Add(rest, scaled(3, cells[0])))
        };
        // Two shapes, by the order of the cells. Later gates read cells
        // that have slots, in another order than the slots.
        let gates: [[Cell; 4]; 8] = [
            [1, 2, 3, 4],
            [5, 6, 7, 8],
            [12, 11, 10, 9],
            [2, 13, 14, 15],
            [8, 7, 6, 5],
            [9, 10, 11, 12],
            [4, 3, 2, 1],
            [1, 6, 11, 15],
        ];
        let written = |later: bool| {
            let relation =
                Relation::compile(&binary_data(false), InstanceShape::unbounded([])).unwrap();
            let mut c = test_compiler(relation, 8);
            let shapes = CompiledShapes::default();
            let mut scratch = Scratch::default();
            let mut left = 0;
            for cells in &gates {
                let (shape, own) =
                    (c.compiled_shape(&gate(cells), &shapes, &mut scratch)).expect("few cells");
                let shape = shape.expect("no product is split");
                if later && shape.is_written() {
                    c.emit_shaped_later(shape, own).unwrap();
                    left += 1;
                } else {
                    c.emit_shaped(&shape, &own).unwrap();
                }
                // A polynomial that is written in its turn, between them.
                c.emit(Poly::value(Value::Var(0)).scale(Fp::from(9)))
                    .unwrap();
            }
            assert_eq!(c.later.is_empty(), left == 0);
            c.write_later();
            assert!(c.later.is_empty());
            let relation = c.relation;
            let equations = relation.equations.iter();
            let products = relation.products.iter();
            (
                left,
                (
                    (relation.terms.iter())
                        .map(|&(var, coefficient)| (var, coefficient.index()))
                        .collect::<Vec<_>>(),
                    equations
                        .map(|equation| (equation.constant.index(), equation.linear.clone()))
                        .collect::<Vec<_>>(),
                    products
                        .map(|product| (product.equation, product.coefficient.index()))
                        .collect::<Vec<_>>(),
                    relation.factor_bounds,
                    relation.coefficients,
                    c.product_degrees,
                    relation.slots.len(),
                ),
            )
        };
        let (none, in_turn) = written(false);
        let (left, later) = written(true);
        assert_eq!((none, left), (0, 6));
        // The terms of the gates, and one for each polynomial in between.
        assert!(in_turn.0.len() >= 8 * 5 + 8, "{}", in_turn.0.len());
        assert_eq!(in_turn, later);
    }

    #[test]
    fn the_room_of_a_polynomial_is_what_writing_it_adds() {
        let relation =
            Relation::compile(&binary_data(false), InstanceShape::unbounded([])).unwrap();
        let mut compiler = test_compiler(relation, Fp::NUM_BITS as u8);
        let form = |vars: &[Var]| -> LinearForm {
            (vars.iter().zip(2..))
                .map(|(&var, weight)| (var, Fp::from(weight)))
                .collect()
        };
        let product = |forms: &[&[Var]], coefficient: u64| FactoredProduct {
            left: form(forms[0]),
            right: form(forms[1]),
            extra: forms[2..].iter().map(|vars| form(vars)).collect(),
            coefficient: Fp::from(coefficient),
        };
        let polys = [
            Poly::default(),
            Poly {
                constant: Fp::from(3),
                linear: form(&[0, 1, 2]),
                products: Vec::new(),
            },
            Poly {
                constant: Fp::ZERO,
                linear: form(&[4]),
                products: vec![
                    product(&[&[0], &[1, 2]], 5),
                    product(&[&[0, 3], &[1], &[2, 4, 5], &[6]], 7),
                ],
            },
        ];
        let mut counted = room::Room::default();
        for poly in polys {
            counted.add(room::Room::of(&poly));
            compiler.emit(poly).unwrap();
        }
        // With the room made first, writing the polynomials grows no table.
        let mut made = test_compiler(
            Relation::compile(&binary_data(false), InstanceShape::unbounded([])).unwrap(),
            Fp::NUM_BITS as u8,
        );
        made.make_room(counted);
        let written = &compiler.relation;
        let lens = [
            (written.equations.len(), made.relation.equations.capacity()),
            (written.terms.len(), made.relation.terms.capacity()),
            (written.products.len(), made.relation.products.capacity()),
            (
                written.factor_bounds.len(),
                made.relation.factor_bounds.capacity(),
            ),
            (
                compiler.product_degrees.len(),
                made.product_degrees.capacity(),
            ),
        ];
        assert_eq!(lens.map(|(len, _)| len), [3, 14, 2, 8, 2]);
        for (len, capacity) in lens {
            // A quarter more than what was counted, at least.
            assert!(capacity >= len + len / 4);
        }
    }

    #[test]
    fn coefficient_shortcuts_match_field_multiplication() {
        let relation =
            Relation::compile(&binary_data(false), InstanceShape::unbounded([])).unwrap();
        let mut compiler = test_compiler(relation, Fp::NUM_BITS as u8);
        // Encounter an ordinary coefficient before any of the reserved values.
        let coefficients = [Fp::from(7), Fp::ZERO, Fp::ONE, -Fp::ONE, -Fp::from(13)];
        let terms = compiler.store_terms((0..).zip(coefficients).collect());
        let relation = &compiler.relation;
        for weight in [Fp::ZERO, Fp::ONE, -Fp::from(11)] {
            for &(slot, index) in &relation.terms[span(&terms)] {
                assert_eq!(
                    relation.scaled_coefficient(index, weight),
                    weight * coefficients[slot as usize]
                );
            }

            let initial = Fp::from(3);
            let mut words = coefficients.map(|_| initial);
            relation.add_scaled_terms(&mut words, &terms, weight);
            assert_eq!(words, coefficients.map(|c| initial + weight * c));
        }
    }

    #[test]
    fn elimination_preserves_offsets_and_products() {
        use halo2_proofs::plonk::Expression;

        for offset in [false, true] {
            let mut cs = ConstraintSystem::default();
            let a = cs.advice_column();
            let public = cs.instance_column();
            let q = cs.selector();
            cs.create_gate("private intermediate", |meta| {
                let q = meta.query_selector(q);
                let a = meta.query_advice(a, Rotation::cur());
                let x = meta.query_instance(public, Rotation::cur());
                let y = meta.query_instance(public, Rotation::next());
                let gates = if offset {
                    [
                        a.clone() - x - Expression::Constant(Fp::ONE),
                        a.clone() * a - y,
                    ]
                } else {
                    [a.clone() - x.clone() * x, a - y]
                };
                gates.map(|gate| q.clone() * gate)
            });
            let mut assembly = Assembly::new(4, &cs).unwrap();
            assembly.enable_selector(|| "first", &q, 0).unwrap();
            let data = assembly.finish(cs);
            for eliminate in [false, true] {
                let relation = Relation::compile_with_binary(
                    &data,
                    InstanceShape::unbounded([2]),
                    BinaryCircuit::default(),
                    eliminate,
                )
                .unwrap();
                let accepts = |a: u64, y: u64| {
                    let column = [Fp::from(2), Fp::from(y)];
                    let instance = [&column[..]];
                    let (packed, _, _) = relation
                        .witness_from_advice(&instance, &[], |_| Some(Fp::from(a)))
                        .unwrap();
                    packed_satisfied(&relation, &packed, &instance)
                };
                if offset {
                    // At x = 2, dropping the offset allows a = 2 instead of 3.
                    assert!(accepts(3, 9));
                    assert!(!accepts(2, 4));
                } else {
                    // Keeping just the affine prefix of a - x*x gives a = 0.
                    assert!(accepts(4, 4));
                    assert!(!accepts(0, 0));
                }
            }
        }
    }

    #[test]
    fn two_roots_need_not_fill_the_packed_range() {
        use halo2_proofs::plonk::Expression;

        // Both root sets fit in two bits. The second also exercises the
        // Boolean affine check on a - 2, whose constant must be preserved.
        for lo in [0u64, 2] {
            let mut cs = ConstraintSystem::default();
            let a = cs.advice_column();
            let public = cs.instance_column();
            let q = cs.selector();
            cs.create_gate("two roots", |meta| {
                let q = meta.query_selector(q);
                let a = meta.query_advice(a, Rotation::cur());
                let x = meta.query_instance(public, Rotation::cur());
                let f = a.clone() - Expression::Constant(Fp::from(lo));
                [
                    q.clone() * (a.clone() - x),
                    q * f * (Expression::Constant(Fp::from(3)) - a),
                ]
            });
            let mut assembly = Assembly::new(4, &cs).unwrap();
            assembly.enable_selector(|| "first", &q, 0).unwrap();
            let data = assembly.finish(cs);
            let relation = Relation::compile_with_binary(
                &data,
                InstanceShape::unbounded([1]),
                BinaryCircuit::default(),
                true,
            )
            .unwrap();
            for x in 0..4 {
                assert_eq!(
                    admits_row(&relation, [x]),
                    x == lo || x == 3,
                    "lo = {lo}, x = {x}"
                );
            }
        }
    }

    fn public_lookup<const N: usize>(rows: &[[u64; N]]) -> Relation {
        let mut cs = ConstraintSystem::default();
        let public = cs.instance_column();
        let q = cs.complex_selector();
        let columns: [_; N] = core::array::from_fn(|_| cs.lookup_table_column());
        cs.lookup(|meta| {
            columns
                .iter()
                .enumerate()
                .map(|(i, &column)| {
                    let input = meta.query_instance(public, Rotation(i as i32));
                    (meta.query_selector(q) * input, column)
                })
                .collect()
        });
        let data = assemble(9, cs, (q, columns), &LoadTable(rows.to_vec())).unwrap();
        Relation::compile(&data, InstanceShape::unbounded([N])).unwrap()
    }

    #[test]
    fn public_lookup_preserves_the_actual_table() {
        for table in [[[0], [1]], [[0], [3]]] {
            let relation = public_lookup(&table);
            for x in 0..4 {
                assert_eq!(
                    admits_row(&relation, [x]),
                    table.contains(&[x]),
                    "table {table:?}, x = {x}"
                );
            }
        }

        // Four columns alone do not make an XOR table. Selecting both
        // nonzero rows would give [1, 1, 1, 1], which is absent.
        let table = [[0; 4], [1, 0, 0, 1], [0, 1, 1, 0]];
        let relation = public_lookup(&table);
        for bits in 0..16u64 {
            let row = core::array::from_fn(|i| (bits >> i) & 1);
            assert_eq!(
                admits_row(&relation, row),
                table.contains(&row),
                "row {row:?}"
            );
        }
    }

    /// [`LoadTable`] with its selector enabled on the first rows.
    struct QueryRows<const N: usize>(LoadTable<N>, usize);

    impl<const N: usize> Circuit<Fp> for QueryRows<N> {
        type Config = (Selector, [TableColumn; N]);
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self(self.0.without_witnesses(), self.1)
        }

        fn configure(_: &mut ConstraintSystem<Fp>) -> Self::Config {
            unreachable!()
        }

        fn synthesize(
            &self,
            config: Self::Config,
            mut layouter: impl Layouter<Fp>,
        ) -> Result<(), Error> {
            layouter.assign_region(
                || "queried rows",
                |mut region| (0..self.1).try_for_each(|row| config.0.enable(&mut region, row)),
            )?;
            self.0.synthesize(config, layouter)
        }
    }

    // Every query of a table selects from the one copy the relation keeps,
    // so a serialized key holds a table once however many rows look it up.
    #[test]
    fn queries_of_a_table_share_one_copy() {
        const QUERIES: usize = 3;
        let mut cs = ConstraintSystem::default();
        let public = cs.instance_column();
        let q = cs.complex_selector();
        let column = cs.lookup_table_column();
        cs.lookup(|meta| {
            let input = meta.query_instance(public, Rotation::cur());
            vec![(meta.query_selector(q) * input, column)]
        });
        // The table isn't a full range, so each query selects one of its rows.
        let table = LoadTable(vec![[0], [3]]);
        let data = assemble(9, cs, (q, [column]), &QueryRows(table, QUERIES)).unwrap();
        let relation = Relation::compile(&data, InstanceShape::unbounded([QUERIES])).unwrap();
        assert_eq!(relation.witness_selections.len(), QUERIES);
        assert_eq!(relation.witness_tables.len(), 1);
        assert!(relation.witness_selections.iter().all(|s| s.table == 0));

        let instance = [0, 3, 3].map(Fp::from);
        let (packed, ..) = relation
            .witness_with_binary(&[], &[&instance], &[])
            .unwrap();
        assert!(packed_satisfied(&relation, &packed, &[&instance]));
        let absent = [0, 3, 2].map(Fp::from);
        assert_eq!(
            relation
                .witness_with_binary(&[], &[&absent], &[])
                .map(|_| ()),
            Err("lookup fails")
        );
    }

    #[test]
    fn xor_lookup_checks_all_result_bits_and_the_high_bit() {
        let table = (0..256)
            .map(|i| {
                let (x, y) = (i >> 4, i & 15);
                [x, y, x ^ y, (x ^ y) >> 3]
            })
            .collect::<Vec<_>>();
        let relation = public_lookup(&table);
        for [x, y, z, high] in table {
            // Include coordinated changes to the result and its high bit.
            for result in 0..16 {
                for flag in 0..2 {
                    let row = [x, y, result, flag];
                    let column = row.map(Fp::from);
                    let instance = [&column[..]];
                    // Every claim fits the slots. Require the equations to
                    // reject wrong claims, even if witness generation changes.
                    let (packed, _, _) = relation
                        .witness_from_advice(&instance, &[], |_| unreachable!())
                        .unwrap();
                    assert_eq!(
                        packed_satisfied(&relation, &packed, &instance),
                        result == z && flag == high,
                        "row {row:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn split_index_enforces_both_coordinates_and_the_disabled_row() {
        let mut cs = ConstraintSystem::default();
        for _ in 0..4 {
            cs.advice_column();
        }
        let data = Assembly::new(4, &cs).unwrap().finish(cs);
        let table: Vec<_> = (0..1024)
            .map(|index| {
                let index = index as u64;
                let x = index.wrapping_mul(0x90b5_2d43_d31e_b893).rotate_left(7);
                let y = index.wrapping_mul(0x4f61_ca37_2569_abb7).rotate_left(37);
                [Fp::ONE, Fp::from(index), Fp::from(x) + Fp::ONE, Fp::from(y)]
            })
            .collect();
        for (kind, rows) in [
            (
                LookupKind::Plain,
                table.iter().map(|r| [r[1], r[2], r[3], Fp::ZERO]).collect(),
            ),
            (
                LookupKind::Tagged,
                core::iter::once([Fp::ZERO; 4])
                    .chain(table.iter().copied())
                    .collect::<Vec<_>>(),
            ),
        ] {
            let mut relation = Relation::compile(&data, InstanceShape::unbounded([])).unwrap();
            relation.factored = true;
            let mut compiler = test_compiler(relation, Fp::NUM_BITS as u8);
            let inputs = core::array::from_fn(|i| {
                let cell = (i * data.rows) as Cell;
                compiler.read(Atom::Cell(cell)).unwrap()
            });
            compiler.split_lookup(kind, &rows, vec![inputs]).unwrap();
            // The relation had no products, so this groups the lookup's.
            compiler.order_products();
            let relation = &compiler.relation;
            let accepts = |row: [Fp; 4]| {
                relation
                    .witness_from_advice(&[], &[], |cell| Some(row[cell / data.rows]))
                    .is_ok_and(|(_, values, _)| satisfied(relation, &values, &[]))
            };
            let index = usize::from(matches!(kind, LookupKind::Tagged));
            for &row in &rows {
                assert!(accepts(row));
                for coordinate in index + 1..index + 3 {
                    let mut wrong = row;
                    wrong[coordinate] += Fp::ONE;
                    assert!(!accepts(wrong));
                }
            }
            let mut wide = rows[0];
            wide[index] = Fp::from(1024);
            assert!(!accepts(wide));
            if matches!(kind, LookupKind::Tagged) {
                assert!(!accepts([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO]));
                assert!(!accepts([Fp::from(2), Fp::ZERO, Fp::ZERO, Fp::ZERO]));
            }
        }
    }

    #[test]
    fn separated_remap_rejects_a_slot_that_alternates_between_regions() {
        let mut builder = BinaryCircuit::builder();
        for _ in 0..2 {
            builder.input().unwrap();
        }
        let mut relation =
            Relation::compile(&binary_data(false), InstanceShape::unbounded([])).unwrap();
        relation.binary = builder.build().unwrap();
        let mut compiler = test_compiler(relation, 1);
        // Four one-bit cells occupy consecutive bits. Binding the second and
        // fourth moves them behind the other two.
        for cell in 0..4 {
            compiler.read(Atom::Cell(cell)).unwrap();
        }
        // This view starts on the first cell and ends on the last. Its
        // endpoints stay three addresses apart while the middle bits swap.
        compiler.view(0, 4);
        let bindings = vec![(0, 1, Atom::Cell(1)), (1, 1, Atom::Cell(3))];
        assert_eq!(
            compiler.bind_separated_binary(bindings, 128),
            Err("binary split would break a packed slot")
        );
    }

    #[test]
    fn separated_binding_moves_cached_bit_views_with_their_cells() {
        let width = Fp::NUM_BITS as usize;
        let mut builder = BinaryCircuit::builder();
        for _ in 0..2 * width {
            builder.input().unwrap();
        }
        let mut relation =
            Relation::compile(&binary_data(false), InstanceShape::unbounded([])).unwrap();
        relation.binary = builder.build().unwrap();
        let mut compiler = test_compiler(relation, Fp::NUM_BITS as u8);
        // The canonical check of each full-width cell caches a view of each of its
        // bits. Both cells then move behind the arithmetic bits of those checks,
        // which puts the first where the second was.
        let bindings = vec![(0, width, Atom::Cell(0)), (width, width, Atom::Cell(1))];
        compiler.bind_separated_binary(bindings, 128).unwrap();
        let first = compiler.sources.get(0).unwrap();
        let start = compiler.relation.slots[first as usize].bit();
        for i in 0..width {
            let Value::Var(view) = compiler.bit(Value::Var(first), i) else {
                unreachable!("a cell bit is a variable");
            };
            assert_eq!(
                compiler.relation.slots[view as usize].bit(),
                start + i,
                "bit {i}"
            );
        }
    }

    #[test]
    fn inverted_word_operand_is_subtracted() {
        use crate::BinaryWire;

        let mut builder = BinaryCircuit::builder();
        let x = builder.input().unwrap();
        let mut word: [_; 32] = core::array::from_fn(|_| BinaryWire::constant(false));
        word[0] = x.xor(&BinaryWire::constant(true)).unwrap();
        let one = core::array::from_fn(|i| BinaryWire::constant(i == 0));
        builder.add_words(&[&word, &one]).unwrap();
        let relation = Relation::compile_with_binary(
            &binary_data(false),
            InstanceShape::unbounded([]),
            builder.build().unwrap(),
            false,
        )
        .unwrap();
        let output = WordShape {
            bit: relation.binary_start + relation.binary.additions[0].output as usize,
            width: 32,
        };
        // (1 - x) + 1 is 1 at x = 1. Losing the minus sign permits 3.
        for (bit, expected) in [(false, 2), (true, 1)] {
            let (mut packed, _, _) = relation
                .witness_from_advice(&[], &[bit], |_| unreachable!())
                .unwrap();
            assert_eq!(packed.read(output), expected);
            for sum in 0..4 {
                packed.write(output, sum).unwrap();
                assert_eq!(
                    packed_satisfied(&relation, &packed, &[]),
                    sum == expected,
                    "x = {bit}, sum = {sum}"
                );
            }
        }
    }

    #[test]
    fn whole_word_overflow_is_checked() {
        const WORD_BITS: usize = u64::BITS as usize;
        let mut builder = BinaryCircuit::builder();
        let _binary_only = builder.input().unwrap();
        let inputs = [u64::MAX, u64::MAX, 2];
        let words: [[crate::BinaryWire; WORD_BITS]; 3] =
            core::array::from_fn(|_| core::array::from_fn(|_| builder.input().unwrap()));
        builder
            .add_words(&[&words[0], &words[1], &words[2]])
            .unwrap();
        let binary = builder.build().unwrap();
        let overflow = binary.additions[0].carry();
        let bits: Vec<_> = core::iter::once(true)
            .chain(
                inputs
                    .into_iter()
                    .flat_map(|word| (0..WORD_BITS).map(move |i| (word >> i) & 1 != 0)),
            )
            .collect();
        for separate_at in [None, Some(128)] {
            let relation = Relation::compile_binary(
                &binary_data(false),
                InstanceShape::unbounded([]),
                binary.clone(),
                false,
                separate_at,
            )
            .unwrap();
            let (mut packed, values, _) = relation
                .witness_from_advice(&[], &bits, |_| Some(Fp::ZERO))
                .unwrap();

            let carry = if let Some(placement) = &relation.separated_binary {
                assert!(placement.address(0) >= placement.arithmetic_bits);
                let carry = placement.address(overflow);
                assert!(carry + 1 < placement.arithmetic_bits);
                carry
            } else {
                relation.binary_start + overflow
            };
            assert_eq!(relation.equations.len(), 1);
            assert!(!packed.bit(carry));
            assert!(packed.bit(carry + 1));
            assert!(satisfied(&relation, &values, &[]));
            packed
                .write(
                    WordShape {
                        bit: carry,
                        width: 1,
                    },
                    1,
                )
                .unwrap();
            assert!(!packed_satisfied(&relation, &packed, &[]));
        }
    }

    #[cfg(feature = "multicore")]
    #[test]
    fn prepared_witness_resumes_after_placing_binary_slots() {
        let data = binary_data(false);
        let mut builder = BinaryCircuit::builder();
        let wires: Vec<_> = (0..Fp::NUM_BITS)
            .map(|_| builder.input().unwrap())
            .collect();
        builder.bind((0, 0), &wires).unwrap();
        let (left, right) = wires.as_chunks::<WORD_BITS>().0.split_at(1);
        builder.add_words(&[&left[0], &right[0]]).unwrap();
        let relation = Relation::compile_binary(
            &data,
            InstanceShape::unbounded([]),
            builder.build().unwrap(),
            false,
            Some(128),
        )
        .unwrap();
        let mut inputs = vec![false; wires.len()];
        inputs[0] = true;
        let advice = |_| Some(Fp::ONE);
        let (expected, expected_values, expected_operands) =
            relation.witness_from_advice(&[], &inputs, advice).unwrap();

        let reads = core::cell::Cell::new(0);
        let finish = relation.prepare_arithmetic_witness(&[], |cell| {
            reads.set(reads.get() + 1);
            advice(cell)
        });
        let prepared_reads = reads.get();
        assert_eq!(prepared_reads, 1);
        let binary = relation.binary.evaluate_packed(&inputs).unwrap();
        let (packed, values, operands) = finish(binary).unwrap();
        assert_eq!(reads.get(), prepared_reads);
        assert_eq!(packed.words, expected.words);
        assert_eq!(values, expected_values);
        assert_eq!(operands, expected_operands);
    }

    #[test]
    fn final_row_rotation_constrains_the_first_public_input() {
        let mut cs = ConstraintSystem::default();
        let public = cs.instance_column();
        let advice = cs.advice_column();
        cs.create_gate("next input is zero", |meta| {
            [meta.query_instance(public, Rotation::next())]
        });
        // The zero-padded instance disables this gate on blinded advice rows.
        cs.create_gate("input times advice", |meta| {
            [meta.query_instance(public, Rotation::cur())
                * meta.query_advice(advice, Rotation::cur())]
        });
        let data = Assembly::new(4, &cs).unwrap().finish(cs);
        let relation = Relation::compile(&data, InstanceShape::unbounded([1])).unwrap();

        // With zero advice, the only violation for input 1 is at row 15.
        for value in [Fp::ZERO, Fp::ONE] {
            let column = [value];
            let instance = [&column[..]];
            let accepts = relation
                .witness_from_advice(&instance, &[], |_| Some(Fp::ZERO))
                .is_ok_and(|(_, values, _)| satisfied(&relation, &values, &instance));
            assert_eq!(accepts, value == Fp::ZERO);
        }
    }

    #[test]
    fn rejects_a_gate_that_rotates_into_blinded_advice() {
        let mut cs = ConstraintSystem::default();
        let advice = cs.advice_column();
        let selector = cs.selector();
        cs.create_gate("previous advice is zero", |meta| {
            [meta.query_selector(selector) * meta.query_advice(advice, Rotation::prev())]
        });
        let mut assembly = Assembly::new(4, &cs).unwrap();
        assembly
            .enable_selector(|| "first row", &selector, 0)
            .unwrap();
        let data = assembly.finish(cs);
        assert!(matches!(
            Relation::compile(&data, InstanceShape::unbounded([])),
            Err("gate queries blinded advice")
        ));
    }

    #[test]
    fn lookup_rotations_only_read_usable_advice() {
        const K: u32 = 4;
        let mut cs = ConstraintSystem::default();
        let advice = cs.advice_column();
        let public = cs.instance_column();
        let selector = cs.complex_selector();
        let left = cs.lookup_table_column();
        let right = cs.lookup_table_column();
        cs.lookup(|meta| {
            let q = meta.query_selector(selector);
            let p = meta.query_instance(public, Rotation::cur());
            let prev = meta.query_advice(advice, Rotation::prev());
            let next = meta.query_advice(advice, Rotation::next());
            vec![(q.clone() * p * prev, left), (q * next, right)]
        });

        // At row 0 the first coordinate wraps into blinding. At the last
        // usable row the second coordinate advances into blinding. Selecting
        // row 1 leaves both boundary queries disabled.
        let last = (1 << K) - cs.blinding_factors() - 2;
        let blinded = Some("lookup queries blinded advice");
        for (row, expected) in [(0, blinded), (last, blinded), (1, None)] {
            let mut assembly = Assembly::new(K, &cs).unwrap();
            assembly
                .enable_selector(|| "lookup", &selector, row)
                .unwrap();
            let data = assembly.finish(cs.clone());
            let shape = InstanceShape::unbounded([data.usable_rows.end]);
            assert_eq!(Relation::compile(&data, shape).err(), expected, "row {row}");
        }
    }

    #[test]
    fn public_zeros_disable_blinded_gate_and_lookup_queries() {
        use crate::InstanceValue::{Field, Signed, Unsigned};
        use halo2_proofs::plonk::VirtualCells;

        for lookup in [false, true] {
            let mut cs = ConstraintSystem::default();
            let a = cs.advice_column();
            let p = cs.instance_column();
            let q = cs.complex_selector();
            let input = |m: &mut VirtualCells<'_, Fp>| {
                m.query_selector(q)
                    * m.query_instance(p, Rotation::cur())
                    * m.query_advice(a, Rotation::prev())
            };
            let error = if lookup {
                let table = cs.lookup_table_column();
                cs.lookup(|m| vec![(input(m), table)]);
                "lookup queries blinded advice"
            } else {
                cs.create_gate("public switch", |m| [input(m)]);
                "gate queries blinded advice"
            };
            let mut assembly = Assembly::new(4, &cs).unwrap();
            assembly.enable_selector(|| "first row", &q, 0).unwrap();
            let data = assembly.finish(cs);
            for column in [vec![], vec![Unsigned(0)], vec![Signed(0)]] {
                let shape = InstanceShape::new([column]);
                assert!(Relation::compile(&data, shape).is_ok());
            }
            for cell in [Field, Unsigned(1)] {
                let shape = InstanceShape::new([[cell]]);
                assert_eq!(Relation::compile(&data, shape).err(), Some(error));
            }
        }
    }

    #[test]
    fn copied_public_zero_still_constrains_the_other_public_cell() {
        use crate::InstanceValue::Unsigned;

        let mut cs = ConstraintSystem::default();
        let a = cs.advice_column();
        let p = cs.instance_column();
        cs.enable_equality(a);
        cs.enable_equality(p);
        let q = cs.selector();
        cs.create_gate("copied switch", |m| {
            let switch = m.query_instance(p, Rotation::cur()) + m.query_advice(a, Rotation::cur());
            [m.query_selector(q) * switch * m.query_advice(a, Rotation::prev())]
        });
        let mut assembly = Assembly::new(4, &cs).unwrap();
        assembly.enable_selector(|| "first row", &q, 0).unwrap();
        assembly.copy(a.into(), 0, p.into(), 0).unwrap();
        assembly.copy(a.into(), 0, p.into(), 1).unwrap();
        let shape = InstanceShape::new([[Unsigned(1), Unsigned(0)]]);
        let relation = Relation::compile(&assembly.finish(cs), shape).unwrap();
        let valid = [Fp::ZERO, Fp::ZERO];
        let invalid = [Fp::ONE, Fp::ZERO];
        let (_, values, _) = relation
            .witness_from_advice(&[&valid], &[], |_| Some(Fp::ZERO))
            .unwrap();
        assert!(satisfied(&relation, &values, &[&valid]));
        assert!(relation.accepts_instance(&[&invalid]));
        assert!(!satisfied(&relation, &values, &[&invalid]));
    }

    #[test]
    fn indexed_lookup_bounds_expansion_of_unrelated_gates() {
        use halo2_proofs::plonk::Expression;

        let mut cs = ConstraintSystem::default();
        let x = cs.advice_column();
        let index = cs.advice_column();
        let q = cs.complex_selector();
        let table = cs.lookup_table_column();
        cs.create_gate("power", |m| {
            let base = m.query_advice(x, Rotation::cur()) + Expression::Constant(Fp::ONE);
            [m.query_selector(q) * (1..16).fold(base.clone(), |acc, _| acc * base.clone())]
        });
        cs.create_gate("sum of powers", |m| {
            // Each power has only one term, so the expansion budget alone
            // would allow every degree from 2 through 16 into the opening.
            let base = m.query_advice(x, Rotation::cur()) + m.query_advice(index, Rotation::cur());
            let mut power = base.clone();
            let mut sum = Expression::Constant(Fp::ZERO);
            for _ in 2..=16 {
                power = power * base.clone();
                sum = sum + power.clone();
            }
            [m.query_selector(q) * sum]
        });
        cs.lookup_with_key(|m| {
            let i = m.query_selector(q) * m.query_advice(index, Rotation::cur());
            vec![
                (i.clone(), table, true),
                (i.clone(), table, false),
                (i, table, false),
            ]
        });
        let indices = LoadTable((0..1024).map(|index| [index]).collect());
        let data = assemble(11, cs, (q, [table]), &indices).unwrap();
        let relation = Relation::compile_binary(
            &data,
            InstanceShape::unbounded([]),
            BinaryCircuit::default(),
            true,
            Some(1 << 16),
        )
        .unwrap();
        assert!(relation.factored);
        // Unbounded distribution emitted 32,767 products for the first gate.
        assert!(relation.products.len() < 256);
        assert!(relation.product_runs().all(|run| run.degree <= 8));
        let witness = |value, index| {
            relation
                .witness_from_advice(&[], &[], |cell| {
                    Some(if cell < data.rows { value } else { index })
                })
                .unwrap()
                .1
        };
        let mut valid = witness(-Fp::ONE, Fp::ONE);
        assert!(satisfied(&relation, &valid, &[]));
        // In each case exactly one gate fails and the index remains in range.
        assert!(!satisfied(&relation, &witness(Fp::ZERO, Fp::ZERO), &[]));
        assert!(!satisfied(&relation, &witness(-Fp::ONE, Fp::from(2)), &[]));

        // Check the equation defining a materialized intermediate directly.
        let intermediate = relation
            .steps_with_slots()
            .find_map(|(var, step)| match step {
                Step::Evaluate(_) if relation.slots[var].width() == Fp::NUM_BITS as usize => {
                    Some(var)
                }
                _ => None,
            })
            .unwrap();
        valid[intermediate] += Fp::ONE;
        assert!(!satisfied(&relation, &valid, &[]));
    }

    #[test]
    fn rewritten_range_is_checked_with_full_width_advice() {
        use halo2_proofs::plonk::Expression;

        let mut cs = ConstraintSystem::default();
        let enabled = cs.fixed_column();
        let left = cs.advice_column();
        let right = cs.advice_column();
        cs.create_gate("linear definition and range", |meta| {
            let q = meta.query_fixed(enabled);
            let left = meta.query_advice(left, Rotation::cur());
            let right = meta.query_advice(right, Rotation::cur());
            [
                q.clone() * (left.clone() - right.clone()),
                q * left * (Expression::Constant(Fp::ONE) - right),
            ]
        });
        let data = assemble_on_usable_rows(cs, enabled);
        let relation = Relation::compile_with_binary(
            &data,
            InstanceShape::unbounded([]),
            BinaryCircuit::default(),
            true,
        )
        .unwrap();
        let mut advice = vec![vec![Fp::ONE; data.rows]; 2];
        let (_, values, _) = relation.witness_with_binary(&advice, &[], &[]).unwrap();
        assert!(satisfied(&relation, &values, &[]));

        advice[0][0] = Fp::from(2);
        advice[1][0] = Fp::from(2);
        assert!(
            !relation
                .witness_with_binary(&advice, &[], &[])
                .is_ok_and(|(_, values, _)| satisfied(&relation, &values, &[]))
        );
    }

    #[test]
    fn binary_bindings_resolve_aliases_and_require_exact_inputs() {
        let data = binary_data(true);
        let relation = Relation::compile_with_binary(
            &data,
            InstanceShape::unbounded([1]),
            bound_binary(4, (0, 0)),
            false,
        )
        .unwrap();
        let advice = vec![vec![Fp::ZERO; data.rows]];
        let public = [Fp::from(13)];
        let instance = [&public[..]];
        let inputs = [true, false, true, true];
        let (packed, values, _) = relation
            .witness_with_binary(&advice, &instance, &inputs)
            .unwrap();
        assert_eq!(relation.public.len(), 1);
        assert!(satisfied(&relation, &values, &instance));
        for (index, bit) in inputs.into_iter().enumerate() {
            assert_eq!(packed.bit(relation.binary_start + index), bit);
        }
        assert!(
            relation
                .witness_with_binary(&advice, &instance, &inputs[..3])
                .is_err()
        );
        assert!(
            relation
                .witness_with_binary(&advice, &instance, &[false; 5])
                .is_err()
        );
        let (_, values, _) = relation
            .witness_with_binary(&advice, &instance, &[false; 4])
            .unwrap();
        assert!(!satisfied(&relation, &values, &instance));
    }

    #[test]
    fn binary_binding_addresses_are_checked() {
        let data = binary_data(false);
        for cell in [
            (1, 0),
            (usize::MAX, 0),
            (0, data.usable_rows.end),
            (0, usize::MAX),
        ] {
            assert!(
                Relation::compile_with_binary(
                    &data,
                    InstanceShape::unbounded([]),
                    bound_binary(1, cell),
                    false
                )
                .is_err()
            );
        }
    }

    /// One advice column that requires binary bindings, with `rows` assigned.
    fn delegated_data(rows: &[usize]) -> Assembled<Fp> {
        use halo2_proofs::circuit::Value;

        let mut cs = ConstraintSystem::default();
        let advice = cs.advice_column();
        cs.enable_equality(advice);
        cs.require_binary_binding(advice);
        let mut assembly = Assembly::new(4, &cs).unwrap();
        for &row in rows {
            assembly
                .assign_advice(|| "delegated", advice, row, Value::<Fp>::unknown)
                .unwrap();
        }
        assembly.finish(cs)
    }

    /// Bind one input bit to each of `rows` in the first advice column.
    fn bind_rows(rows: &[usize]) -> BinaryCircuit {
        let mut builder = BinaryCircuit::builder();
        for &row in rows {
            let wire = builder.input().unwrap();
            builder.bind((0, row), &[wire]).unwrap();
        }
        builder.build().unwrap()
    }

    #[test]
    fn delegated_cells_require_binary_bindings() {
        let data = delegated_data(&[0, 2, 2]);
        assert_eq!(data.binary_bound_cells, [(0, 0), (0, 2)]);
        let shape = InstanceShape::unbounded([]);
        // Without a binary circuit, nothing constrains these cells.
        assert!(Relation::compile(&data, shape.clone()).is_err());
        // With one, every assigned cell needs a binding of its own.
        for rows in [&[][..], &[0], &[2], &[0, 1]] {
            let binary = bind_rows(rows);
            let compiled = Relation::compile_with_binary(&data, shape.clone(), binary, false);
            assert!(compiled.is_err(), "bound rows {rows:?}");
        }
        assert!(
            Relation::compile_with_binary(&data, shape.clone(), bind_rows(&[0, 2]), false).is_ok()
        );

        // A column without assignments needs no binding, but still a binary circuit.
        let unassigned = delegated_data(&[]);
        assert!(Relation::compile(&unassigned, shape.clone()).is_err());
        assert!(
            Relation::compile_with_binary(&unassigned, shape, BinaryCircuit::default(), false)
                .is_ok()
        );
    }

    #[test]
    fn exact_binary_bindings_check_addresses_multiplicity_and_width() {
        use halo2_proofs::circuit::Value;

        let mut cs = ConstraintSystem::default();
        let column = cs.advice_column();
        cs.require_exact_binary_bindings(column, 1, &[]);
        let mut assembly = Assembly::new(4, &cs).unwrap();
        assembly
            .assign_advice(|| "delegated", column, 0, Value::<Fp>::unknown)
            .unwrap();
        let data = assembly.finish(cs);
        let compile = |binary| {
            Relation::compile_with_binary(&data, InstanceShape::unbounded([]), binary, false)
        };
        assert!(compile(bind_rows(&[0])).is_ok());
        assert!(compile(bind_rows(&[])).is_err());
        assert!(compile(bind_rows(&[0, 0])).is_err());
        assert!(compile(bind_rows(&[0, 1])).is_err());
        assert!(compile(bound_binary(2, (0, 0))).is_err());
    }

    #[test]
    fn binary_binding_contexts_must_match_each_configured_cell() {
        use halo2_proofs::circuit::Value;

        let mut cs = ConstraintSystem::default();
        let column = cs.advice_column();
        cs.require_binary_binding_with_context(column, b"first");
        let mut assembly = Assembly::new(4, &cs).unwrap();
        for row in 0..2 {
            assembly
                .assign_advice(|| "delegated", column, row, Value::<Fp>::unknown)
                .unwrap();
        }
        let data = assembly.finish(cs);
        let compile = |context: &[u8]| {
            let mut builder = BinaryCircuit::builder();
            for (row, tag) in [b"first".as_slice(), context].into_iter().enumerate() {
                let bit = builder.input().unwrap();
                builder.bind_with_context((0, row), &[bit], tag).unwrap();
            }
            Relation::compile_with_binary(
                &data,
                InstanceShape::unbounded([]),
                builder.build().unwrap(),
                false,
            )
        };
        assert!(compile(b"first").is_ok());
        assert!(compile(b"second").is_err());
        assert!(compile(&[]).is_err());
    }

    #[test]
    fn delegated_reads_need_bindings_before_linear_elimination() {
        use halo2_proofs::circuit::Value;

        for lookup in [false, true] {
            let mut cs = ConstraintSystem::default();
            let advice = cs.advice_column();
            let public = cs.instance_column();
            let q = cs.complex_selector();
            cs.require_binary_binding(advice);
            if lookup {
                let table = cs.lookup_table_column();
                cs.lookup(|m| {
                    vec![(
                        m.query_selector(q) * m.query_advice(advice, Rotation::next()),
                        table,
                    )]
                });
            } else {
                cs.create_gate("public equals delegated cell", |m| {
                    [m.query_selector(q)
                        * (m.query_advice(advice, Rotation::next())
                            - m.query_instance(public, Rotation::cur()))]
                });
            }
            let mut assembly = Assembly::new(4, &cs).unwrap();
            assembly.enable_selector(|| "", &q, 0).unwrap();
            // The enabled expression reads row 1. Disabled rows read other
            // addresses, including blinded ones, and need no extra bindings.
            for row in [0, 2] {
                assembly
                    .assign_advice(|| "", advice, row, Value::<Fp>::unknown)
                    .unwrap();
            }
            let data = assembly.finish(cs);
            for (eliminate, split) in [(false, None), (true, None), (true, Some(1 << 16))] {
                let compile = |rows| {
                    let shape = InstanceShape::unbounded([1]);
                    Relation::compile_binary(&data, shape, bind_rows(rows), eliminate, split)
                };
                assert_eq!(
                    compile(&[0, 2]).err(),
                    Some("a cell that requires a binary binding has none")
                );
                assert!(compile(&[0, 1, 2]).is_ok());
            }
        }
    }

    #[test]
    fn delegated_copy_endpoints_need_their_own_bindings() {
        let mut cs = ConstraintSystem::default();
        let advice = cs.advice_column();
        let fixed = cs.fixed_column();
        cs.require_binary_binding(advice);
        cs.enable_equality(advice);
        cs.enable_equality(fixed);
        let mut assembly = Assembly::new(4, &cs).unwrap();
        assembly.copy(advice.into(), 1, fixed.into(), 0).unwrap();
        let data = assembly.finish(cs);
        let compile = |rows| {
            let shape = InstanceShape::unbounded([]);
            Relation::compile_with_binary(&data, shape, bind_rows(rows), true)
        };
        assert_eq!(
            compile(&[]).err(),
            Some("a cell that requires a binary binding has none")
        );
        assert!(compile(&[1]).is_ok());
    }

    #[test]
    fn binary_binding_widths_propagate_to_packed_preimages() {
        let mut cs = ConstraintSystem::default();
        let enabled = cs.fixed_column();
        let columns = [cs.advice_column(), cs.advice_column(), cs.advice_column()];
        cs.create_gate("pack nibbles", |meta| {
            let [lo, hi, word] = columns.map(|column| meta.query_advice(column, Rotation::cur()));
            vec![meta.query_fixed(enabled) * (word - lo - hi * Fp::from(16))]
        });
        let data = assemble_on_usable_rows(cs, enabled);
        let mut builder = BinaryCircuit::builder();
        for column in 0..2 {
            let wires = (0..4).map(|_| builder.input().unwrap()).collect::<Vec<_>>();
            builder.bind((column, 0), &wires).unwrap();
        }
        let relation = Relation::compile_with_binary(
            &data,
            InstanceShape::unbounded([]),
            builder.build().unwrap(),
            false,
        )
        .unwrap();
        let word = relation
            .steps_with_slots()
            .find_map(|(var, step)| match step {
                Step::Read(cell) if cell as usize == 2 * data.rows => Some(var),
                _ => None,
            })
            .unwrap();
        assert_eq!(relation.slots[word].width(), 8);
        let mut advice = vec![vec![Fp::ZERO; data.rows]; 3];
        advice[0][0] = Fp::from(15);
        advice[1][0] = Fp::from(15);
        advice[2][0] = Fp::from(255);
        let (_, values, _) = relation
            .witness_with_binary(&advice, &[], &[true; 8])
            .unwrap();
        assert!(satisfied(&relation, &values, &[]));
        advice[2][0] = Fp::from(256);
        assert!(
            relation
                .witness_with_binary(&advice, &[], &[true; 8])
                .is_err()
        );
    }

    #[test]
    fn advice_widths_hold_through_copies() {
        // The gate reads only the copy of the narrow cell, and holds for any value.
        let assemble = |fixed_alias: Option<u64>| {
            let mut cs = ConstraintSystem::default();
            let enabled = cs.fixed_column();
            let narrow = cs.advice_column();
            let copy = cs.advice_column();
            let square = cs.advice_column();
            let constant = cs.fixed_column();
            for column in [narrow, copy] {
                cs.enable_equality(column);
            }
            cs.enable_equality(constant);
            cs.require_advice_width(narrow, 4);
            cs.create_gate("square", |meta| {
                let q = meta.query_fixed(enabled);
                let copy = meta.query_advice(copy, Rotation::cur());
                let square = meta.query_advice(square, Rotation::cur());
                [q * (copy.clone() * copy - square)]
            });
            let mut assembly = Assembly::new(4, &cs).unwrap();
            assembly
                .fill_from_row(enabled, 0, CircuitValue::known(Fp::ONE.into()))
                .unwrap();
            assembly.copy(narrow.into(), 0, copy.into(), 0).unwrap();
            if let Some(value) = fixed_alias {
                let value = halo2_proofs::circuit::Value::known(Fp::from(value));
                assembly
                    .assign_fixed(|| "alias", constant, 0, || value)
                    .unwrap();
                assembly.copy(narrow.into(), 0, constant.into(), 0).unwrap();
            }
            let data = assembly.finish(cs);
            let shape = InstanceShape::unbounded([]);
            let relation =
                Relation::compile_with_binary(&data, shape, BinaryCircuit::default(), false)?;
            Ok::<_, &'static str>((data.rows, relation))
        };

        let (rows, relation) = assemble(None).unwrap();
        // Only the first row's copy is narrow. The others hold a wider value.
        let accepts = |first: u64| {
            let column = |value: u64| {
                let mut column = vec![Fp::from(value); rows];
                column[0] = Fp::from(first);
                column
            };
            let mut square = column(16 * 16);
            square[0] = Fp::from(first * first);
            let advice = vec![column(0), column(16), square];
            relation
                .witness_with_binary(&advice, &[], &[])
                .is_ok_and(|(_, values, _)| satisfied(&relation, &values, &[]))
        };
        assert!(accepts(15));
        assert!(!accepts(16));

        // A fixed cell that a copy identifies with a narrow cell has to fit.
        assert!(assemble(Some(15)).is_ok());
        assert!(assemble(Some(16)).is_err());
    }

    #[test]
    fn advice_widths_hold_for_a_public_input_that_nothing_else_reads() {
        use crate::InstanceValue::Field;

        let mut cs = ConstraintSystem::default();
        let narrow = cs.advice_column();
        let public = cs.instance_column();
        cs.enable_equality(narrow);
        cs.enable_equality(public);
        cs.require_advice_width(narrow, 4);
        let mut assembly = Assembly::new(4, &cs).unwrap();
        assembly.copy(narrow.into(), 0, public.into(), 0).unwrap();
        let shape = InstanceShape::new([[Field]]);
        let relation = Relation::compile(&assembly.finish(cs), shape).unwrap();

        let accepts = |value: u64| {
            let instance = [Fp::from(value)];
            assert!(relation.accepts_instance(&[&instance]));
            relation
                .witness_from_advice(&[&instance], &[], |_| Some(Fp::ZERO))
                .is_ok_and(|(_, values, _)| satisfied(&relation, &values, &[&instance]))
        };
        assert!(accepts(15));
        assert!(!accepts(16));
    }

    #[test]
    fn binary_bindings_check_fixed_alias_widths() {
        let mut cs = ConstraintSystem::default();
        let advice = cs.advice_column();
        let fixed = cs.fixed_column();
        cs.enable_equality(advice);
        cs.enable_equality(fixed);
        let mut assembly = Assembly::new(4, &cs).unwrap();
        assembly
            .assign_fixed(
                || "fixed binding",
                fixed,
                0,
                || halo2_proofs::circuit::Value::known(Fp::from(16)),
            )
            .unwrap();
        assembly.copy(advice.into(), 0, fixed.into(), 0).unwrap();
        let data = assembly.finish(cs);
        let compile = |width| {
            let shape = InstanceShape::unbounded([]);
            Relation::compile_with_binary(&data, shape, bound_binary(width, (0, 0)), false)
        };
        assert!(compile(4).is_err());
        let relation = compile(5).unwrap();
        let advice = vec![vec![Fp::ZERO; data.rows]];
        let (_, values, _) = relation
            .witness_with_binary(&advice, &[], &[false, false, false, false, true])
            .unwrap();
        assert!(satisfied(&relation, &values, &[]));
    }

    #[test]
    fn full_width_binary_binding_rejects_modulus_alias() {
        let data = binary_data(false);
        let relation = Relation::compile_with_binary(
            &data,
            InstanceShape::unbounded([]),
            bound_binary(Fp::NUM_BITS as usize, (0, 0)),
            false,
        )
        .unwrap();
        let advice = vec![vec![Fp::ZERO; data.rows]];
        let zero = vec![false; Fp::NUM_BITS as usize];
        let (_, values, _) = relation.witness_with_binary(&advice, &[], &zero).unwrap();
        assert!(satisfied(&relation, &values, &[]));
        let mut modulus = (-Fp::ONE).to_repr();
        modulus[0] += 1;
        let inputs = (0..Fp::NUM_BITS as usize)
            .map(|i| modulus[i / 8] >> (i % 8) & 1 != 0)
            .collect::<Vec<_>>();
        let (_, values, _) = relation.witness_with_binary(&advice, &[], &inputs).unwrap();
        assert!(!satisfied(&relation, &values, &[]));
    }

    /// The separated layout compares the wires with the bits of the cell's own slot.
    /// A prover can spell both as the value plus the modulus, so that every bit agrees
    /// and only the canonical check on the cell rejects them.
    #[test]
    fn separated_full_width_binding_rejects_modulus_alias() {
        let width = Fp::NUM_BITS as usize;
        let data = binary_data(false);
        let relation = Relation::compile_binary(
            &data,
            InstanceShape::unbounded([]),
            bound_binary(width, (0, 0)),
            false,
            Some(128),
        )
        .unwrap();
        let placement = relation.separated_binary.as_ref().unwrap();
        let [binding] = placement.bindings.as_slice() else {
            panic!("one binding");
        };
        let BoundBits::Cell(cell) = binding.bits else {
            panic!("a binding to a cell");
        };
        let cell_var = relation
            .steps_with_slots()
            .find_map(|(var, step)| match step {
                Step::Read(0) => Some(var),
                _ => None,
            })
            .unwrap();
        let limbs = |bytes: [u8; 32]| -> [u64; 4] {
            core::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..][..8].try_into().unwrap()))
        };
        let mut modulus = (-Fp::ONE).to_repr();
        modulus[0] += 1;
        let modulus = limbs(modulus);

        // The alias is a second 255-bit spelling for values below 2^255 - p, the
        // largest of which spells as 255 ones.
        let largest = Fp::from(2).pow([Fp::NUM_BITS.into()]) - Fp::ONE;
        for value in [Fp::ZERO, Fp::from(5), largest] {
            let mut alias = [0; 4];
            let mut carry = 0;
            for ((sum, value), modulus) in alias.iter_mut().zip(limbs(value.to_repr())).zip(modulus)
            {
                let total = u128::from(value) + u128::from(modulus) + carry;
                *sum = total as u64;
                carry = total >> 64;
            }
            assert!(carry == 0 && alias[3] >> 63 == 0);
            let bits_of = |limbs: [u64; 4]| -> Vec<bool> {
                (0..width)
                    .map(|i| limbs[i / 64] >> (i % 64) & 1 != 0)
                    .collect()
            };
            let mut advice = vec![vec![Fp::ZERO; data.rows]];
            advice[0][0] = value;

            let (_, values, _) = relation
                .witness_with_binary(&advice, &[], &bits_of(limbs(value.to_repr())))
                .unwrap();
            assert!(satisfied(&relation, &values, &[]));

            // Give the wires the alias, write the cell's slot as the alias too, and
            // recompute every value that reads those bits.
            let (mut packed, mut values, _) = relation
                .witness_with_binary(&advice, &[], &bits_of(alias))
                .unwrap();
            for (word, limb) in cell.words().zip(alias) {
                packed.write(word, limb).unwrap();
            }
            for (var, step) in relation.steps_with_slots() {
                match step {
                    Step::Packed => {
                        values[var] = relation.slots[var].read(&packed);
                    }
                    Step::Evaluate(poly) => {
                        let poly = &relation.witness_polys[poly as usize];
                        let value = relation.solve(poly, var as Var, &values);
                        values[var] = value;
                        relation.slots[var].write(&mut packed, value).unwrap();
                    }
                    _ => {}
                }
            }
            // The values are what the committed bits spell, the cell still holds
            // its value, and every wire equals its bit of the cell.
            assert!(
                relation
                    .slots
                    .iter()
                    .zip(&values)
                    .all(|(slot, &value)| slot.read(&packed) == value)
            );
            assert_eq!(values[cell_var], value);
            assert!((0..width).all(|i| {
                packed.bit(placement.address(binding.start + i)) == packed.bit(cell.bit() + i)
            }));
            // Only the last equation, the canonical check's final comparison, fails.
            assert_eq!(
                relation.failing(&values, &[]),
                [relation.equations.len() - 1]
            );
        }
    }

    fn table(kind: LookupKind, delta: u64) -> layout::Lookup {
        let mut table: Vec<_> = (0..1024u64)
            .rev()
            .map(|index| {
                let mut row = vec![
                    Fp::from(index),
                    Fp::from(index + delta),
                    Fp::from(index * index + delta),
                ];
                if matches!(kind, LookupKind::Tagged) {
                    row.insert(0, Fp::ONE);
                }
                row
            })
            .collect();
        if matches!(kind, LookupKind::Tagged) {
            table.push(vec![Fp::ZERO; 4]);
        }
        layout::Lookup {
            table,
            key_positions: match kind {
                LookupKind::Plain => vec![0],
                LookupKind::Tagged => vec![0, 1],
            },
            inputs: Vec::new(),
        }
    }

    #[test]
    fn recognizes_both_indexed_encodings_without_table_order() {
        for kind in [LookupKind::Plain, LookupKind::Tagged] {
            let lookup = table(kind, 17);
            let (detected, rows) = indexed_table(&lookup).unwrap();
            assert_eq!(detected.columns(), kind.columns());
            assert_eq!(rows.len(), lookup.table.len());
            for (index, row) in rows.iter().enumerate() {
                assert_eq!(detected.row_index(row), Some(index));
                assert!(
                    lookup
                        .table
                        .iter()
                        .any(|entry| entry == &row[..kind.columns()])
                );
            }
        }
    }

    #[test]
    fn requires_the_exact_declared_key_positions() {
        for kind in [LookupKind::Plain, LookupKind::Tagged] {
            let lookup = table(kind, 17);
            for positions in [
                vec![],
                vec![0],
                vec![1],
                vec![2],
                vec![0, 1],
                vec![0, 2],
                vec![1, 2],
                vec![0, 1, 2],
                vec![1, 0],
                vec![0, 0],
                vec![4],
            ] {
                if positions == lookup.key_positions {
                    continue;
                }
                let mut candidate = table(kind, 17);
                candidate.key_positions = positions;
                assert!(indexed_table(&candidate).is_none());
            }
        }
    }

    #[test]
    fn rejects_incomplete_or_ambiguous_indexed_encodings() {
        assert!(
            indexed_table(&layout::Lookup {
                table: Vec::new(),
                key_positions: vec![0],
                inputs: Vec::new(),
            })
            .is_none()
        );
        for kind in [LookupKind::Plain, LookupKind::Tagged] {
            let mut lookup = table(kind, 17);
            lookup.table.pop();
            assert!(indexed_table(&lookup).is_none());
            let mut lookup = table(kind, 17);
            lookup.table.push(lookup.table[0].clone());
            assert!(indexed_table(&lookup).is_none());
            let mut lookup = table(kind, 17);
            lookup.table[1].pop();
            assert!(indexed_table(&lookup).is_none());
            let column = usize::from(matches!(kind, LookupKind::Tagged));
            for index in [Fp::ZERO, Fp::from(1024), Fp::from(65536), -Fp::ONE] {
                let mut lookup = table(kind, 17);
                lookup.table[0][column] = index;
                assert!(indexed_table(&lookup).is_none());
            }
        }
        for column in 0..4 {
            let mut lookup = table(LookupKind::Tagged, 17);
            lookup.table.last_mut().unwrap()[column] = Fp::ONE;
            assert!(indexed_table(&lookup).is_none());
        }
        let mut lookup = table(LookupKind::Tagged, 17);
        lookup.table[0][0] = Fp::from(2);
        assert!(indexed_table(&lookup).is_none());
    }
}
