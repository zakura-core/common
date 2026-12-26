//! Binary circuits built from affine forms and quadratic gates over bits.

use alloc::{boxed::Box, vec, vec::Vec};
use core::ops::Range;
#[cfg(feature = "experimental-circuit")]
use std::sync::OnceLock;
#[cfg(feature = "std")]
use std::{collections::HashMap, hash::BuildHasher, sync::Arc};

// Without `std` only a compiled circuit's emptied side table uses the map.
#[cfg(not(feature = "std"))]
use alloc::collections::BTreeMap as HashMap;

use ff::PrimeField;
use pasta_curves::Fp;

use super::{layout::CellAddress, relation::Packed};

#[cfg(feature = "experimental-circuit")]
mod eval;
mod evaluation;
// The verifier's, so only `std` builds have it.
#[cfg(feature = "std")]
pub(crate) mod projection;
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
#[derive(Clone, Copy, Debug)]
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

    #[cfg(feature = "experimental-circuit")]
    #[inline(always)]
    fn raw(self) -> u32 {
        self.0
    }
}

#[cfg(feature = "std")]
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
struct AffineBuilder {
    constant: bool,
    wires: Vec<Wire>,
}

#[cfg(feature = "std")]
impl AffineBuilder {
    fn bit(wire: Wire) -> Self {
        Self {
            constant: false,
            wires: vec![wire],
        }
    }

    fn xor(mut self, rhs: &Self) -> Self {
        self.constant ^= rhs.constant;
        for &wire in &rhs.wires {
            if let Some(index) = self.wires.iter().position(|&other| wire == other) {
                self.wires.swap_remove(index);
            } else {
                self.wires.push(wire);
            }
        }
        self
    }
}

/// Encode consecutive blocks of `items`, on the pool when there is one.
fn encode_blocks<T: Sync>(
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
    owner: Option<Arc<()>>,
}

#[cfg(feature = "std")]
impl BinaryWire {
    /// A constant bit that does not allocate a committed slot.
    pub fn constant(value: bool) -> Self {
        Self {
            value: AffineBuilder {
                constant: value,
                wires: Vec::new(),
            },
            owner: None,
        }
    }

    /// The bit value when this wire is a literal constant.
    pub fn constant_value(&self) -> Option<bool> {
        self.value.wires.is_empty().then_some(self.value.constant)
    }

    /// XOR two affine expressions without allocating a gate.
    pub fn xor(self, rhs: &Self) -> Result<Self, &'static str> {
        if let (Some(left), Some(right)) = (&self.owner, &rhs.owner)
            && !Arc::ptr_eq(left, right)
        {
            return Err("binary wire belongs to another builder");
        }
        Ok(Self {
            value: self.value.xor(&rhs.value),
            owner: self.owner.or_else(|| rhs.owner.clone()),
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

#[cfg(feature = "experimental-circuit")]
type ProverProductMap = (Vec<u32>, Vec<u32>);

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
    #[cfg(feature = "std")]
    pub(crate) projection: Option<Arc<projection::Plan>>,
    // The digest binds the resulting arithmetic relation.
    pub(super) inline_private_advice: bool,
    // Not part of the digest: it decides only whether a fallback is an error.
    #[cfg(feature = "std")]
    alignment: Alignment,
    // Set by `compact`, which empties the gate, derivation, addition and input
    // tables and the projection plan. A device key's bytes hold a circuit in
    // this form only, see `stored`.
    pub(crate) compact: Option<Box<crate::lowmem::CompactBinary>>,
    // Cached parallel evaluation slices (never hashed into key digest).
    #[cfg(feature = "experimental-circuit")]
    eval_plan: OnceLock<Option<Arc<eval::EvalPlan>>>,
    // Cached prover product permutation map `(src_product_idx, permuted_gate_idx)`
    // indexed by permuted product position (never hashed into key digest).
    #[cfg(feature = "experimental-circuit")]
    prover_product_map: OnceLock<Option<Arc<ProverProductMap>>>,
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
    // The checked alignment records both original lengths. These determine
    // sumcheck challenges and proof framing even after the gates are gone.
    pub(crate) fn sumcheck_counts(&self) -> (usize, usize) {
        #[cfg(feature = "std")]
        if let Some(plan) = &self.projection {
            if let Some(counts) = plan.aligned_counts() {
                return counts;
            }
            if self.gates.is_empty() {
                return plan.counts();
            }
        }
        (self.gate_count(), self.product_count())
    }

    // The aligned plan retains the count after the verifier drops all level indices.
    pub(crate) fn temporary_count(&self) -> usize {
        #[cfg(feature = "std")]
        if let Some(count) = self
            .projection
            .as_ref()
            .and_then(|plan| plan.aligned_temporary_count())
        {
            return count;
        }
        self.hidden.len()
    }

    #[cfg(feature = "std")]
    pub(crate) fn discard_aligned_gates(&mut self) {
        if self.projection.as_ref().is_some_and(|p| p.is_aligned()) {
            *self = Self {
                bits: self.bits,
                projection: self.projection.take(),
                ..Self::default()
            };
        }
    }

    #[cfg(feature = "std")]
    pub(crate) fn discard_projected_gates(&mut self) {
        if self.projection.is_some()
            && (self.hidden.is_empty() || self.projection.as_ref().is_some_and(|p| p.is_aligned()))
        {
            *self = Self {
                bits: self.bits,
                projection: self.projection.take(),
                ..Self::default()
            };
        }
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

    fn store_wires(&mut self, wires: Vec<Wire>) -> Range<usize> {
        let start = self.wire_offsets.len();
        let wide = &mut self.wide_wire_offsets;
        self.wire_offsets
            .extend(wires.into_iter().enumerate().map(|(i, wire)| {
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

    /// Number of externally supplied input bits.
    pub fn input_count(&self) -> usize {
        self.inputs.len()
    }

    /// Number of input and gate-output bits in the evaluated witness.
    pub fn bit_count(&self) -> usize {
        self.bits
    }

    /// Whether the serial evaluator uses a compiled schedule.
    pub(super) fn uses_serial_schedule(&self) -> bool {
        self.compact.is_none() && self.hidden.is_empty()
    }

    /// Make the evaluation schedule now, so that the first evaluation does
    /// not. It is a function of the circuit alone.
    #[cfg(feature = "std")]
    pub(crate) fn prepare_evaluation(&self) -> Result<(), &'static str> {
        if !self.uses_serial_schedule() {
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
        self.evaluate_recording_products(values, |_| {})
    }

    /// Cached inverse product permutation `(src_product_idx, permuted_gate_idx)`
    /// indexed by permuted product position, avoiding per-prove random scatters.
    #[cfg(feature = "experimental-circuit")]
    pub(crate) fn prover_product_map(&self) -> Option<&(Vec<u32>, Vec<u32>)> {
        self.prover_product_map
            .get_or_init(|| {
                let [gates, products] = self.projection.as_ref()?.permutations()?;
                let n = products.len();
                let mut src_idx = vec![0u32; n];
                let mut gate_idx = vec![0u32; n];
                for (i, &p) in products.iter().enumerate() {
                    src_idx[p as usize] = i as u32;
                    gate_idx[p as usize] = gates[self.products[i] as usize];
                }
                Some(Arc::new((src_idx, gate_idx)))
            })
            .as_deref()
    }

    #[cfg(feature = "experimental-circuit")]
    fn prefers_prepared_word_schedule(&self) -> bool {
        // Key generation has already prepared the schedule for eligible circuits.
        // Use the caller's worker count each time, since a key can be shared
        // by provers running in different thread pools.
        let scalar_visits = self.gates.len().saturating_add(self.derived.len());
        self.evaluation
            .get()
            .and_then(|program| program.as_ref().ok())
            .is_some_and(|program| {
                program.prefers_grouped(scalar_visits, crate::multicore::current_num_threads())
            })
    }

    #[cfg(feature = "experimental-circuit")]
    fn parallel_evaluation(&self) -> Option<&eval::EvalPlan> {
        if self.prefers_prepared_word_schedule() {
            return None;
        }
        self.eval_plan
            .get_or_init(|| eval::EvalPlan::build(self).map(Arc::new))
            .as_deref()
    }

    #[cfg(feature = "experimental-circuit")]
    pub(super) fn has_parallel_evaluation(&self) -> bool {
        self.parallel_evaluation().is_some()
    }

    /// Evaluate into `u8` witness bits (`0`/`1`) and append product operand pairs directly.
    #[cfg(feature = "experimental-circuit")]
    pub(crate) fn evaluate_into_u8(
        &self,
        values: &[bool],
        operands: &mut Vec<[bool; 2]>,
    ) -> Result<Vec<u8>, &'static str> {
        if let Some(compact) = &self.compact {
            let bits = compact.evaluate_recording_products(values, |pair| operands.push(pair))?;
            return Ok(bits.into_iter().map(u8::from).collect());
        }
        if let Some(plan) = self.parallel_evaluation() {
            return plan.evaluate_u8(self, values, operands);
        }
        let bits = self.evaluate_recording_products_serial(values, |pair| operands.push(pair))?;
        Ok(bits.into_iter().map(u8::from).collect())
    }

    /// Record ordinary product pairs in gate order, then temporary pairs
    /// in declaration order. The proof indexes these two ranges separately.
    pub(crate) fn evaluate_recording_products(
        &self,
        values: &[bool],
        record: impl FnMut([bool; 2]),
    ) -> Result<Vec<bool>, &'static str> {
        if let Some(compact) = &self.compact {
            return compact.evaluate_recording_products(values, record);
        }
        #[cfg(feature = "experimental-circuit")]
        if let Some(plan) = self.parallel_evaluation() {
            let mut record = record;
            let mut ops = Vec::with_capacity(self.products.len());
            let bits = plan.evaluate_u8(self, values, &mut ops)?;
            for pair in ops {
                record(pair);
            }
            return Ok(bits.into_iter().map(|b| b != 0).collect());
        }
        self.evaluate_recording_products_serial(values, record)
    }

    fn evaluate_recording_products_serial(
        &self,
        values: &[bool],
        record: impl FnMut([bool; 2]),
    ) -> Result<Vec<bool>, &'static str> {
        if let Some(compact) = &self.compact {
            return compact.evaluate_recording_products(values, record);
        }
        // The schedule packs no gates in a circuit with temporary products, so
        // it would only repeat the tables: 2 GB for a 5x5 payment's circuit.
        if !self.hidden.is_empty() {
            return self.evaluate_gates(values, record);
        }
        self.evaluate_schedule(values, record)
            .map(|bits| bits.unpack(self.bits))
    }

    /// Evaluate the serial schedule and retain its packed witness words.
    pub(super) fn evaluate_packed(
        &self,
        values: &[bool],
        record: impl FnMut([bool; 2]),
    ) -> Result<Packed, &'static str> {
        debug_assert!(self.uses_serial_schedule());
        let words = self
            .evaluate_schedule(values, record)?
            .into_words(self.bits);
        Ok(Packed { words })
    }

    fn evaluate_schedule(
        &self,
        values: &[bool],
        record: impl FnMut([bool; 2]),
    ) -> Result<evaluation::Bits, &'static str> {
        if values.len() != self.inputs.len() {
            return Err("binary input length mismatch");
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
                bits.agrees_with(&reference) && pairs == expected,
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

    pub(crate) fn absorb(&self, hash: &mut blake2s_simd::State) {
        let hash = &mut crate::transcript::BufferedHasher::new(hash);
        #[cfg(feature = "std")]
        if let Some(plan) = self.projection.as_ref() {
            plan.absorb_alignment(hash);
        }
        let has_derived = !self.derived.is_empty();
        let affine = |out: &mut Vec<u8>, value: &Affine| {
            out.push(u8::from(value.constant()));
            let wires = self.wires(value);
            out.extend_from_slice(&(wires.len() as u64).to_le_bytes());
            for wire in wires {
                let (tag, index) = match wire {
                    Wire::Witness(slot) => (0, slot),
                    Wire::Derived(index) => (1, index),
                };
                if has_derived {
                    out.push(tag);
                }
                out.extend_from_slice(&index.to_le_bytes());
            }
        };
        if !self.hidden.is_empty() {
            hash.update(b"layered-products-v1");
            hash.update(&(self.hidden.len() as u64).to_le_bytes());
            for chunk in self.hidden.chunks(4096) {
                let mut out = Vec::new();
                for TemporaryProduct {
                    derived_index: i,
                    factors: [a, b],
                } in chunk
                {
                    out.extend_from_slice(&i.to_le_bytes());
                    affine(&mut out, a);
                    affine(&mut out, b);
                }
                hash.update_block(&out);
            }
        }
        // Blocks are encoded on the pool and hashed in their order, so the
        // digest is that of one pass over the same bytes.
        const BLOCK: usize = 4096;
        let window = BLOCK * 4 * crate::multicore::current_num_threads().max(1);
        if has_derived {
            hash.update(b"bitz-binary-circuit-v2");
            hash.update(&(self.derived.len() as u64).to_le_bytes());
            for values in self.derived.chunks(window) {
                let blocks = encode_blocks(values, BLOCK, |values| {
                    let mut out = Vec::new();
                    for value in values {
                        affine(&mut out, value);
                    }
                    out
                });
                for block in blocks {
                    hash.update_block(&block);
                }
            }
        } else {
            hash.update(b"bitz-binary-circuit-v1");
        }
        hash.update(&(self.bits as u64).to_le_bytes());
        hash.update(&(self.inputs.len() as u64).to_le_bytes());
        for slot in &self.inputs {
            hash.update(&slot.to_le_bytes());
        }
        hash.update(&(self.gates.len() as u64).to_le_bytes());
        let scheduled: Vec<_> = self.scheduled_gates().collect();
        for gates in scheduled.chunks(window) {
            let blocks = encode_blocks(gates, BLOCK, |gates| {
                let mut out = Vec::new();
                for &(gate, factors, through) in gates {
                    out.extend_from_slice(&gate.output.to_le_bytes());
                    if has_derived {
                        out.extend_from_slice(&(through as u64).to_le_bytes());
                    }
                    affine(&mut out, &gate.linear);
                    out.push(u8::from(factors.is_some()));
                    if let Some([left, right]) = factors {
                        affine(&mut out, left);
                        affine(&mut out, right);
                    }
                }
                out
            });
            for block in blocks {
                hash.update_block(&block);
            }
        }
        if !self.additions.is_empty() {
            hash.update(b"bitz-word-additions-v1");
            hash.update(&(self.additions.len() as u64).to_le_bytes());
            for addition in &self.additions {
                addition.absorb(hash.hasher());
            }
        }
        hash.update(&(self.bindings.len() as u64).to_le_bytes());
        for binding in &self.bindings {
            for value in [binding.start, binding.bits, binding.cell.0, binding.cell.1] {
                hash.update(&(value as u64).to_le_bytes());
            }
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
struct FormHasher(u64);

impl core::hash::Hasher for FormHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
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

type FormBuild = core::hash::BuildHasherDefault<FormHasher>;

/// Constructs a binary circuit while checking every wire's origin and range.
#[cfg(feature = "std")]
#[derive(Debug, Default)]
pub struct BinaryCircuitBuilder {
    circuit: BinaryCircuit,
    owner: Arc<()>,
    shared_forms: HashMap<u64, Span, FormBuild>,
    projection_blocks: Vec<projection::Boundary>,
    alignment: Alignment,
    fold_constants: bool,
    word_addition_budgets: [usize; 2],
    word_operands: HashMap<AffineBuilder, u32, FormBuild>,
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

    /// Experimentally inline private arithmetic cells during separated binary
    /// key generation. Rewritten gates have degree at most six and at most
    /// 64 expanded terms. This can change the key digest and require new proofs.
    /// Public inputs, lookup inputs, width restrictions and binary bindings
    /// are preserved. Disabled by default.
    pub fn with_private_advice_inlining(mut self) -> Self {
        self.circuit.inline_private_advice = true;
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

    fn store_affine(&mut self, mut expression: AffineBuilder) -> Result<Affine, &'static str> {
        if expression.wires.is_empty() {
            return Ok(Affine {
                span: Span::new(0..0, expression.constant, &mut self.circuit.wide_spans)?,
                bases: [0; 2],
            });
        }

        // Reuse an ordered list of offsets across expressions at different indices.
        let mut bases = [u32::MAX; 2];
        for &wire in &expression.wires {
            match wire {
                Wire::Witness(index) => bases[0] = bases[0].min(index),
                Wire::Derived(index) => bases[1] = bases[1].min(index),
            }
        }
        for wire in &mut expression.wires {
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
                self.circuit
                    .offsets(span.range(&self.circuit.wide_spans))
                    .eq(expression.wires.iter().copied())
            })
            .copied();
        let span = if let Some(span) = existing {
            span
        } else {
            let range = self.circuit.store_wires(expression.wires);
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
        if let Some(owner) = &wire.owner
            && !Arc::ptr_eq(owner, &self.owner)
        {
            return Err("binary wire belongs to another builder");
        }
        if wire.value.wires.iter().any(|&wire| match wire {
            Wire::Witness(slot) => slot as usize >= self.circuit.bits,
            Wire::Derived(index) => index as usize >= self.circuit.derived.len(),
        }) {
            return Err("binary wire index out of range");
        }
        Ok(())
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
            owner: Some(self.owner.clone()),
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
            .circuit
            .derived
            .len()
            .try_into()
            .map_err(|_| "too many binary derivations")?;
        let affine = self.store_affine(wire.value)?;
        self.circuit.derived.push(affine);
        Ok(BinaryWire {
            value: AffineBuilder::bit(Wire::Derived(index)),
            owner: Some(self.owner.clone()),
        })
    }

    /// Derive a temporary bit whose product is checked in a separate masked layer.
    ///
    /// Computes `linear XOR (a AND b)` without committing the resulting bit.
    /// Consume it in a subsequent gate. Use [`Self::assign`] before binding it.
    /// This opts the circuit into an experimental proof format. The full key
    /// checks every gate. [`HinokiKey::into_verifier`] can share work across
    /// aligned groups of depth-one products. Nested products always use the
    /// dense verifier and fail key generation if alignment is required.
    /// [`Self::build`] returns an error if no gate follows the last temporary.
    /// Key generation refuses more than 169 nested levels when indexed lookup
    /// tables give the opening its compact work nonces.
    ///
    /// Requires the `unstable-temporary-products` feature, so that no circuit
    /// adopts this layer unless its crate opts in.
    ///
    /// [`HinokiKey::into_verifier`]: crate::HinokiKey::into_verifier
    #[cfg(any(test, feature = "unstable-temporary-products"))]
    pub fn transient(
        &mut self,
        linear: BinaryWire,
        [a, b]: [BinaryWire; 2],
    ) -> Result<BinaryWire, &'static str> {
        self.validate(&linear)?;
        self.validate(&a)?;
        self.validate(&b)?;
        let idx = self
            .circuit
            .derived
            .len()
            .try_into()
            .map_err(|_| "too many derivations")?;
        let value = self.store_affine(linear.value)?;
        let factors = [self.store_affine(a.value)?, self.store_affine(b.value)?];
        self.circuit.derived.push(value);
        self.circuit.hidden.push(TemporaryProduct {
            derived_index: idx,
            factors,
        });
        Ok(BinaryWire {
            value: AffineBuilder::bit(Wire::Derived(idx)),
            owner: Some(self.owner.clone()),
        })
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
        // Each gate allocates a slot, so the gate index also fits u32.
        let gate_index = self.circuit.gates.len();
        if let Some(factors) = product {
            self.circuit.products.push(gate_index as u32);
            self.circuit.product_factors.push(factors);
        }
        if let Some(last) = self.circuit.derived.len().checked_sub(1) {
            // `derive` checks each derived-wire index before adding it.
            let last = last as u32;
            let schedule = &mut self.circuit.derivation_steps;
            if schedule
                .last()
                .is_none_or(|&(_, previous)| previous != last)
            {
                schedule.push((gate_index as u32, last));
            }
        }
        self.circuit.gates.push(Gate { output, linear });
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

    /// Opt into a prepared verifier and end its current block.
    ///
    /// Call between repeated subcircuits, such as hash compressions. Smaller
    /// blocks bound temporary storage but can require more cross-block reads.
    /// Without alignment, multiple workers can overlap two batches of up to
    /// eight blocks. Independent blocks can finish together. Workers gather updates
    /// to final slots in place once all substitutions have finished. The plan
    /// caches the routing and one schedule per batch width used, up to eight.
    /// Concurrent verifications share this metadata. Each has its own weights.
    /// Building the circuit stores an additional projection plan in memory.
    /// Boundaries affect the digest and proof only when alignment forms a group.
    /// Without any calls the verifier retains its ordinary forward evaluation.
    pub fn projection_boundary(&mut self) {
        self.projection_blocks
            .push(projection::Boundary::at(&self.circuit));
    }

    /// Finish construction, returning an error if the final temporary has
    /// no following gate to schedule its evaluation.
    pub fn build(self) -> Result<BinaryCircuit, &'static str> {
        let mut circuit = self.circuit;
        if let Some(last) = circuit.hidden.last()
            && circuit
                .derivation_steps
                .last()
                .is_none_or(|&(_, through)| through < last.derived_index)
        {
            return Err("temporary product requires a subsequent gate");
        }
        circuit.alignment = self.alignment;
        drop(self.shared_forms);
        if circuit.hidden.is_empty() {
            circuit.projected_constants = circuit.project_constants();
        } else {
            let mut depths = Vec::<usize>::with_capacity(circuit.derived.len());
            let mut next = 0usize;
            let mut levels = vec![ProductLevel::default()];
            for (i, linear) in circuit.derived.iter().enumerate() {
                let depth = |a: &Affine| {
                    circuit
                        .wires(a)
                        .map(|w| match w {
                            Wire::Witness(_) => 0,
                            Wire::Derived(k) => depths[k as usize],
                        })
                        .max()
                        .unwrap_or(0)
                };
                let mut d = depth(linear);
                if let Some(product) = circuit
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
            assert_eq!(next, circuit.hidden.len());
            circuit.levels = levels;
        }
        if (circuit.hidden.is_empty()
            || (circuit.levels.len() == 2 && self.alignment != Alignment::Off))
            && !self.projection_blocks.is_empty()
        {
            circuit.projection =
                projection::Plan::compile(&circuit, self.projection_blocks).map(|mut plan| {
                    if self.alignment != Alignment::Off {
                        plan.align(circuit.gates.len(), circuit.products.len());
                    }
                    Arc::new(plan)
                });
        }
        // Only aligned, depth-one plans can share the seven-component projection.
        if !circuit.hidden.is_empty() {
            circuit.projection = circuit.projection.filter(|p| p.is_aligned());
        }
        if let Some(plan) = circuit
            .projection
            .as_ref()
            .filter(|_| !circuit.hidden.is_empty())
        {
            let order = plan.hidden_order();
            assert_eq!(order.len(), circuit.hidden.len());
            circuit.levels[1].products = order;
        }
        circuit.gates.shrink_to_fit();
        circuit.derived.shrink_to_fit();
        circuit.products.shrink_to_fit();
        circuit.product_factors.shrink_to_fit();
        circuit.derivation_steps.shrink_to_fit();
        circuit.wire_offsets.shrink_to_fit();
        circuit.wide_spans.shrink_to_fit();
        circuit.inputs.shrink_to_fit();
        circuit.bindings.shrink_to_fit();
        circuit.additions.shrink_to_fit();
        Ok(circuit)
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
    /// Number of gates, also after `compact`.
    pub(crate) fn gate_count(&self) -> usize {
        self.compact.as_ref().map_or(self.gates.len(), |c| c.gates)
    }

    /// Number of product gates, also after `compact`.
    pub(crate) fn product_count(&self) -> usize {
        self.compact
            .as_ref()
            .map_or(self.products.len(), |c| c.products)
    }

    /// Replace the evaluation schedule by its compressed form. Proving reads
    /// it through the compressed form; verifying needs the uncompacted circuit.
    #[cfg(feature = "device-key")]
    pub(crate) fn compact(&mut self) {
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
        // Only a verifier projects through the plan.
        self.projection = None;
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
        circuit.store_wires(vec![Wire::Witness(7)]);
        let range = circuit.store_wires(wires.to_vec());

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
