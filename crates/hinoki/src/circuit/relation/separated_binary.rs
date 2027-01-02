//! Place the arithmetic witness in a prefix of the packed commitment.

use crate::circuit::binary_circuit::Bits;
#[cfg(feature = "std")]
use crate::circuit::binary_circuit::{NO_ALIGNED_GROUP, projection::SlotOrder};
use alloc::{collections::BTreeSet, vec::Vec};

#[cfg(feature = "std")]
use super::Compiler;
#[cfg(feature = "benchmark-aligned-fp64")]
use super::WORD_BITS;
#[cfg(test)]
use super::word_from_bits;
use super::{Atom, Fp, Packed, PrimeField, Slot, Value, WordShape};
#[cfg(feature = "std")]
use crate::BinaryCircuit;

const ARITHMETIC: usize = 0;
const BOUND_CELL: usize = 1;
const WORD_ADDITION: usize = 2;
const BINARY_ONLY: usize = 3;
const REGIONS: usize = 4;

#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum BoundBits {
    Cell(Slot),
    Constant([u8; 32]),
}

#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct BinaryEquality {
    pub start: usize,
    pub width: usize,
    pub bits: BoundBits,
}

const ADDRESS_BLOCK: usize = u64::BITS as usize;

#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct AddressBlock {
    word_additions: u64,
    starts: [u32; 2],
}

impl AddressBlock {
    fn runs(&self, mut remaining: usize) -> impl Iterator<Item = (usize, usize)> {
        let mut mask = self.word_additions;
        core::iter::from_fn(move || {
            if remaining == 0 {
                return None;
            }
            let lane = (mask & 1) as usize;
            let consecutive = if lane == 0 {
                mask.trailing_zeros()
            } else {
                mask.trailing_ones()
            };
            let len = (consecutive as usize).min(remaining);
            remaining -= len;
            mask = mask.checked_shr(len as u32).unwrap_or(0);
            Some((lane, len))
        })
    }

    /// Write the low `width` bits of `word`, which has no others.
    fn pack(&self, mut word: u64, width: usize, packed: &mut Packed) -> Result<(), &'static str> {
        let full = u64::MAX >> (ADDRESS_BLOCK - width);
        if self.word_additions == 0 || self.word_additions == full {
            let lane = usize::from(self.word_additions != 0);
            return packed.write(
                WordShape {
                    bit: self.starts[lane] as usize,
                    width: width as u8,
                },
                word,
            );
        }

        let mut lanes = [0; 2];
        let mut widths = [0; 2];
        for (lane, len) in self.runs(width) {
            let run = word & (u64::MAX >> (ADDRESS_BLOCK - len));
            lanes[lane] |= run << widths[lane];
            widths[lane] += len;
            // In a mixed block each run is shorter than a full word.
            word >>= len;
        }
        for (lane, value) in lanes.into_iter().enumerate() {
            packed.write(
                WordShape {
                    bit: self.starts[lane] as usize,
                    width: widths[lane] as u8,
                },
                value,
            )?;
        }
        Ok(())
    }
}

/// The class of every bit of a witness, as runs of one class.
#[cfg(feature = "std")]
struct ClassRuns {
    // Where each run starts, the first at zero, and then the number of bits.
    starts: Vec<usize>,
    // The class of each run.
    classes: Vec<u8>,
    // The bits of each class before each run, and then of all.
    before: Vec<[usize; REGIONS]>,
}

#[cfg(feature = "std")]
impl ClassRuns {
    /// The classes of `bits` bits: arithmetic below `offset` and binary-only
    /// from it, then a word addition wherever `word` says, then a bound
    /// cell wherever `bound` says.
    fn new(
        bits: usize,
        offset: usize,
        mut word: Vec<core::ops::Range<usize>>,
        mut bound: Vec<core::ops::Range<usize>>,
    ) -> Self {
        // Where the class can change.
        let mut edges = vec![0, offset, bits];
        for ranges in [&mut word, &mut bound] {
            ranges.retain(|range| !range.is_empty());
            ranges.sort_unstable_by_key(|range| (range.start, range.end));
            edges.extend(ranges.iter().flat_map(|range| [range.start, range.end]));
        }
        edges.sort_unstable();
        edges.dedup();
        assert_eq!(edges.last(), Some(&bits), "a slot ends within the witness");
        // The ranges of one kind are in order of their starts, so whether a
        // piece between two edges is in one of them is known from the
        // furthest end among the ranges that start at or before it.
        let mut covered = [(0usize, 0usize); 2];
        let mut runs = Self {
            starts: Vec::new(),
            classes: Vec::new(),
            before: Vec::new(),
        };
        let mut counts = [0; REGIONS];
        for piece in edges.windows(2) {
            let [start, end] = [piece[0], piece[1]];
            let mut inside = |kind: usize, ranges: &[core::ops::Range<usize>]| {
                let (next, reach) = &mut covered[kind];
                while ranges.get(*next).is_some_and(|range| range.start <= start) {
                    *reach = (*reach).max(ranges[*next].end);
                    *next += 1;
                }
                *reach > start
            };
            let class = if inside(1, &bound) {
                BOUND_CELL
            } else if inside(0, &word) {
                WORD_ADDITION
            } else if start < offset {
                ARITHMETIC
            } else {
                BINARY_ONLY
            };
            if runs.classes.last() != Some(&(class as u8)) {
                runs.starts.push(start);
                runs.classes.push(class as u8);
                runs.before.push(counts);
            }
            counts[class] += end - start;
        }
        runs.starts.push(bits);
        runs.before.push(counts);
        runs
    }

    /// The number of bits of each class.
    fn counts(&self) -> [usize; REGIONS] {
        *self.before.last().expect("the counts of all the bits")
    }

    /// The run that holds `bit`.
    fn run(&self, bit: usize) -> usize {
        self.starts.partition_point(|&start| start <= bit) - 1
    }

    /// [`Self::run`] of `bit`, for a caller that last asked for a bit of
    /// the run `near`. A relation makes most of its slots in the order of
    /// their bits, so the run is that one or the next far more often than
    /// not, and neither is searched for.
    fn run_near(&self, bit: usize, near: usize) -> usize {
        if self.starts[near] <= bit {
            if bit < self.starts[near + 1] {
                return near;
            }
            if self.starts.get(near + 2).is_some_and(|&end| bit < end) {
                return near + 1;
            }
        }
        self.run(bit)
    }

    /// Whether `bits` are in one run. No bits are.
    fn within_one_run(&self, bits: core::ops::Range<usize>) -> bool {
        bits.is_empty() || bits.end <= self.starts[self.run(bits.start) + 1]
    }

    /// Whether every one of `bits` has the class `class`.
    fn all(&self, bits: core::ops::Range<usize>, class: usize) -> bool {
        bits.is_empty()
            || (self.within_one_run(bits.clone())
                && usize::from(self.classes[self.run(bits.start)]) == class)
    }

    /// The runs of `bits`, each cut to them, with its class.
    fn runs(
        &self,
        bits: core::ops::Range<usize>,
    ) -> impl Iterator<Item = (core::ops::Range<usize>, u8)> + '_ {
        let first = if bits.is_empty() {
            0
        } else {
            self.run(bits.start)
        };
        (first..self.classes.len())
            .map(move |run| {
                let start = self.starts[run].max(bits.start);
                let end = self.starts[run + 1].min(bits.end);
                (start..end, self.classes[run])
            })
            .take_while(|(run, _)| !run.is_empty())
    }

    /// The address of `bit`, counting each class from `starts`.
    #[cfg(test)]
    fn address(&self, bit: usize, starts: [usize; REGIONS]) -> usize {
        self.address_in(self.run(bit), bit, starts)
    }

    /// The address of `bit` in `run`, counting each class from `starts`.
    fn address_in(&self, run: usize, bit: usize, starts: [usize; REGIONS]) -> usize {
        let class = usize::from(self.classes[run]);
        starts[class] + self.before[run][class] + (bit - self.starts[run])
    }
}

/// A separate region for full-width arithmetic slots with one pad bit each.
#[cfg(feature = "benchmark-aligned-fp64")]
struct FullSlots {
    heads: Vec<usize>,
    end: usize,
}

#[cfg(feature = "benchmark-aligned-fp64")]
impl FullSlots {
    const WIDTH: usize = Fp::NUM_BITS as usize;
    const STRIDE: usize = Self::WIDTH.next_multiple_of(WORD_BITS);

    fn new(classes: &ClassRuns, slots: &[Slot]) -> Result<Self, &'static str> {
        let mut heads: Vec<_> = slots
            .iter()
            .filter(|slot| slot.width() == Self::WIDTH)
            .filter_map(|slot| {
                let bit = slot.bit();
                classes
                    .all(bit..bit + Self::WIDTH, ARITHMETIC)
                    .then_some(bit)
            })
            .collect();
        heads.sort_unstable();
        heads.dedup();
        if heads.windows(2).any(|pair| pair[0] + Self::WIDTH > pair[1]) {
            return Err("overlapping full-width arithmetic slots");
        }
        let end = heads
            .len()
            .checked_mul(Self::STRIDE)
            .ok_or("aligned arithmetic witness too large")?;
        Ok(Self { heads, end })
    }

    fn padding(&self) -> usize {
        self.end - self.heads.len() * Self::WIDTH
    }

    /// The number of full slots starting at or before `bit`, and whether
    /// `bit` is inside the last such slot.
    fn segment(&self, bit: usize) -> (usize, bool) {
        let count = self.heads.partition_point(|&start| start <= bit);
        let inside = count
            .checked_sub(1)
            .is_some_and(|i| bit - self.heads[i] < Self::WIDTH);
        (count, inside)
    }

    /// Move full slots to the prefix and keep the order of the other bits.
    fn address(&self, bit: usize, place: usize) -> usize {
        let (count, inside) = self.segment(bit);
        if inside {
            (count - 1) * Self::STRIDE + (bit - self.heads[count - 1])
        } else {
            self.end + (place - count * Self::WIDTH)
        }
    }
}

/// Binary slots are placed, in order, into either the word-addition region
/// or the binary-only region. Store the choices and both starts per block.
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct BinaryAddresses {
    blocks: Vec<AddressBlock>,
    len: usize,
}

impl BinaryAddresses {
    /// The map of slots that are word additions where `regions` says so
    /// and binary-only everywhere else.
    #[cfg(test)]
    fn from_regions(regions: &[u8], word_start: usize, binary_start: usize) -> Self {
        let masks = regions
            .chunks(ADDRESS_BLOCK)
            .map(|chunk| {
                chunk.iter().enumerate().fold(0, |mask, (i, &region)| {
                    assert!(
                        matches!(usize::from(region), WORD_ADDITION | BINARY_ONLY),
                        "binary slot outside the two binary regions"
                    );
                    mask | (u64::from(usize::from(region) == WORD_ADDITION) << i)
                })
            })
            .collect();
        Self::from_word_additions(masks, regions.len(), word_start, binary_start)
    }

    /// The map of `len` slots, given for each 64 of them, in the order they
    /// are packed in, which are word additions.
    #[cfg(any(feature = "std", test))]
    fn from_word_additions(
        word_additions: Vec<u64>,
        len: usize,
        word_start: usize,
        binary_start: usize,
    ) -> Self {
        assert_eq!(word_additions.len(), len.div_ceil(ADDRESS_BLOCK));
        let mut starts = [binary_start as u32, word_start as u32];
        let blocks = (word_additions.into_iter().enumerate())
            .map(|(i, word_additions)| {
                let block = AddressBlock {
                    word_additions,
                    starts,
                };
                let slots = (len - i * ADDRESS_BLOCK).min(ADDRESS_BLOCK) as u32;
                let words = word_additions.count_ones();
                starts[0] += slots - words;
                starts[1] += words;
                block
            })
            .collect();
        Self { blocks, len }
    }

    fn runs(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.blocks.iter().enumerate().flat_map(|(i, block)| {
            let len = (self.len - i * ADDRESS_BLOCK).min(ADDRESS_BLOCK);
            let mut next = block.starts;
            block.runs(len).map(move |(lane, len)| {
                let start = next[lane];
                next[lane] += len as u32;
                (start as usize, len)
            })
        })
    }

    fn address(&self, slot: usize) -> u32 {
        assert!(slot < self.len);
        let block = &self.blocks[slot / ADDRESS_BLOCK];
        let bit = slot % ADDRESS_BLOCK;
        let before = (block.word_additions & ((1 << bit) - 1)).count_ones();
        if block.word_additions & (1 << bit) == 0 {
            block.starts[0] + (bit as u32 - before)
        } else {
            block.starts[1] + before
        }
    }
}

#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct SeparatedBinary {
    addresses: BinaryAddresses,
    #[cfg(feature = "benchmark-aligned-fp64")]
    #[cfg_attr(any(feature = "device-key", feature = "device-prover"), serde(skip))]
    terminal_fragments: Option<TerminalFragments>,
    // Only an aligned circuit has one, and a device key is never aligned.
    #[cfg(feature = "std")]
    #[cfg_attr(any(feature = "device-key", feature = "device-prover"), serde(skip))]
    pub order: Option<SlotOrder>,
    pub arithmetic_bits: usize,
    pub projection_start: usize,
    pub end: usize,
    pub bindings: Vec<BinaryEquality>,
}

#[cfg(feature = "benchmark-aligned-fp64")]
struct TerminalFragments {
    rows: usize,
    slots: usize,
    /// Packed column, row, coefficient offset and length.
    fragments: Vec<[u32; 4]>,
}

impl SeparatedBinary {
    /// Prepare packed addresses for the serial ordinary slab projection.
    #[cfg(feature = "benchmark-aligned-fp64")]
    pub(crate) fn prepare_terminal_fragments(
        &mut self,
        plan: &crate::circuit::binary_circuit::projection::Plan,
        rows: usize,
    ) {
        let (slots, mut blocks) = plan.ordinary_terminal_ranges(self.order.is_some());
        let mut fragments = Vec::<[u32; 4]>::new();
        let (mut coefficient, mut remaining) = (0, 0);
        for (mut bit, mut len) in self.address_runs(slots) {
            while len != 0 {
                if remaining == 0 {
                    (coefficient, remaining) = blocks.next().expect("a projected slot block");
                }
                let row = bit % rows;
                let column = bit / rows;
                let count = len.min(remaining).min(rows - row);
                if let Some([last_column, last_row, last_coefficient, last_count]) =
                    fragments.last_mut()
                    && *last_column as usize == column
                    && *last_row as usize + *last_count as usize == row
                    && *last_coefficient as usize + *last_count as usize == coefficient
                {
                    *last_count += u32::try_from(count).expect("a terminal range fits in a word");
                } else {
                    fragments.push(
                        [column, row, coefficient, count].map(|i| {
                            u32::try_from(i).expect("a terminal range index fits in a word")
                        }),
                    );
                }
                bit += count;
                len -= count;
                coefficient += count;
                remaining -= count;
            }
        }
        assert!(remaining == 0 && blocks.next().is_none());
        self.terminal_fragments = Some(TerminalFragments {
            rows,
            slots,
            fragments,
        });
    }

    /// Prepared fragments for the given row and ordinary coefficient counts.
    #[cfg(feature = "benchmark-aligned-fp64")]
    pub(crate) fn terminal_fragments(&self, rows: usize, slots: usize) -> Option<&[[u32; 4]]> {
        let terminal = self.terminal_fragments.as_ref()?;
        (rows == terminal.rows && slots == terminal.slots).then_some(terminal.fragments.as_slice())
    }

    pub fn address(&self, binary_slot: usize) -> usize {
        #[cfg(feature = "std")]
        let binary_slot = self
            .order
            .as_ref()
            .map_or(binary_slot, |o| o.index(binary_slot));
        self.addresses.address(binary_slot) as usize
    }

    /// Contiguous packed address ranges in packing order. When the prefix
    /// is evaluated in factored form, visit just the remaining slots.
    pub(crate) fn address_runs(&self, len: usize) -> impl Iterator<Item = (usize, usize)> + '_ {
        let mut skip = self.addresses.len - len;
        #[cfg(feature = "std")]
        assert!(skip == 0 || self.order.as_ref().is_some_and(|o| skip == o.prefix));
        self.addresses.runs().filter_map(move |(bit, n)| {
            let omitted = skip.min(n);
            skip -= omitted;
            (omitted < n).then_some((bit + omitted, n - omitted))
        })
    }

    /// Write the `len` evaluated bits of the binary circuit to `packed`.
    pub(super) fn pack_witness(
        &self,
        bits: &Bits,
        len: usize,
        packed: &mut Packed,
    ) -> Result<(), &'static str> {
        assert_eq!(len, self.addresses.len);
        #[cfg(feature = "std")]
        let reordered = self.order.as_ref().map(|o| o.reorder_bits(bits, len));
        #[cfg(feature = "std")]
        let bits = reordered.as_ref().unwrap_or(bits);
        for (block, start) in self
            .addresses
            .blocks
            .iter()
            .zip((0..len).step_by(ADDRESS_BLOCK))
        {
            let width = (len - start).min(ADDRESS_BLOCK);
            block.pack(bits.window(start, width), width, packed)?;
        }
        Ok(())
    }

    pub(crate) fn absorb(&self, hasher: &mut crate::transcript::BufferedHasher<'_>) {
        hasher.update(b"separated binary witness v4");
        let number = |h: &mut crate::transcript::BufferedHasher<'_>, n: usize| {
            h.update(&(n as u64).to_le_bytes());
        };
        number(hasher, self.arithmetic_bits);
        number(hasher, self.projection_start);
        number(hasher, self.end);
        number(hasher, self.addresses.len);
        // The address of a slot follows from two things: where the order
        // of the slots puts it, and where each block of 64 places starts in
        // the two regions and which of its places are word additions. Those
        // are a few megabytes for a circuit whose addresses would be tens.
        #[cfg(feature = "std")]
        match &self.order {
            Some(order) => {
                hasher.update(&[1]);
                order.absorb(hasher);
            }
            None => {
                hasher.update(&[0]);
            }
        }
        #[cfg(not(feature = "std"))]
        hasher.update(&[0]);
        {
            let mut blocks = Vec::with_capacity(16 * self.addresses.blocks.len());
            for block in &self.addresses.blocks {
                let [binary, word] = block.starts;
                blocks.extend_from_slice(&block.word_additions.to_le_bytes());
                blocks.extend_from_slice(&binary.to_le_bytes());
                blocks.extend_from_slice(&word.to_le_bytes());
            }
            let mut section = crate::transcript::ChunkedSection::new(hasher);
            #[cfg(feature = "hinoki-trace")]
            crate::trace::record("compile/address-blocks", &blocks);
            section.update(&[blocks]);
            section.finish();
        }
        number(hasher, self.bindings.len());
        for binding in &self.bindings {
            number(hasher, binding.start);
            number(hasher, binding.width);
            match &binding.bits {
                BoundBits::Cell(slot) => {
                    hasher.update(&[0]);
                    number(hasher, slot.bit());
                    number(hasher, slot.width());
                }
                BoundBits::Constant(bits) => {
                    hasher.update(&[1]).update(bits);
                }
            }
        }
    }
}

#[cfg(feature = "std")]
impl Compiler {
    /// [`Self::bind_separated_binary_of`] the binary circuit that the
    /// relation has.
    #[cfg(test)]
    pub(super) fn bind_separated_binary(
        &mut self,
        bindings: Vec<(usize, usize, Atom)>,
        rows: usize,
    ) -> Result<(), &'static str> {
        let binary = core::mem::take(&mut self.relation.binary);
        let bound = self.bind_separated_binary_of(&binary, bindings, rows);
        self.relation.binary = binary;
        bound
    }

    /// Bind `binary`, which the relation is given afterwards, to the field
    /// side, with its slots apart from the arithmetic ones. Nothing of the
    /// circuit is changed.
    #[cfg(test)]
    pub(super) fn bind_separated_binary_of(
        &mut self,
        binary: &BinaryCircuit,
        bindings: Vec<(usize, usize, Atom)>,
        rows: usize,
    ) -> Result<(), &'static str> {
        let unplaced = self.bind_unplaced(binary, bindings)?;
        let placed = Self::place_slots(&mut self.relation.slots, binary, unplaced, rows)?;
        self.set_placed(placed);
        Ok(())
    }

    /// [`Self::bind_separated_binary_of`], then [`Self::check_step_order`]
    /// and [`Self::order_products`], with the errors in that order.
    ///
    /// Once the bound cells are read and the word additions are bound, the
    /// relation has all its slots and products. Where the slots go reads
    /// and writes the slots alone, and the order of the products nothing of
    /// the slots, so the two are worked out at a time, and the bit products
    /// are sorted beside both.
    pub(super) fn bind_separated_binary_and_order(
        &mut self,
        binary: &BinaryCircuit,
        bindings: Vec<(usize, usize, Atom)>,
        rows: usize,
    ) -> Result<(), &'static str> {
        let unplaced = self.bind_unplaced(binary, bindings)?;
        // The steps are checked while the bit products are in step order.
        // The check reads how many slots there are and not where they are.
        let step_order = self.check_step_order();
        let (products, bit_products, slots) = self.products_and_slots();
        let order = || {
            crate::multicore::join(
                || products.order(),
                || super::products::order_bit_products(bit_products),
            );
        };
        let place = || Self::place_slots(slots, binary, unplaced, rows);
        let (placed, ()) = crate::multicore::join(place, order);
        self.set_placed(placed?);
        step_order
    }

    /// Read the cells that `binary` binds and bind its word additions,
    /// which gives the relation its last slots and products. The slots are
    /// still where they were made.
    fn bind_unplaced(
        &mut self,
        binary: &BinaryCircuit,
        bindings: Vec<(usize, usize, Atom)>,
    ) -> Result<Unplaced, &'static str> {
        let mut resolved = Vec::with_capacity(bindings.len());
        let mut canonical = BTreeSet::new();
        for (start, width, atom) in bindings {
            if start.checked_add(width).is_none_or(|end| end > binary.bits) {
                return Err("invalid binary binding interval");
            }
            let value = self.read(atom)?;
            if let Value::Var(var) = value {
                let slot = self.relation.slots[var as usize];
                if slot.width() > width {
                    return Err("binary binding cell exceeds its width");
                }
                if slot.width() == Fp::NUM_BITS as usize && canonical.insert(var) {
                    // A 255-bit cell must represent its Pallas value canonically.
                    self.canonical(value)?;
                }
            }
            resolved.push((start, width, value));
        }

        let offset = self.relation.bits;
        let bits = offset
            .checked_add(binary.bits)
            .ok_or("binary witness too large")?;
        self.relation.bits = bits;
        self.bind_word_additions(&binary.additions, offset)?;
        Ok(Unplaced {
            resolved,
            offset,
            bits,
        })
    }

    /// Where each slot goes with the slots of `binary` apart from the
    /// arithmetic ones, moving the slots there.
    fn place_slots(
        slots: &mut [Slot],
        binary: &BinaryCircuit,
        unplaced: Unplaced,
        rows: usize,
    ) -> Result<Placed, &'static str> {
        let Unplaced {
            resolved,
            offset,
            bits,
        } = unplaced;
        // Keep each word-addition interval contiguous. Binding cells occupy
        // the end of the original arithmetic region so the binary projection
        // can visit them without allocating rows for every Pallas column.
        // The class of each bit, as runs of one class. A witness has millions
        // of bits and a few thousand runs: the arithmetic bits, the bound
        // cells among them, and the word additions among the binary slots.
        let word = (slots.iter())
            .filter(|slot| slot.bit() >= offset)
            .map(|slot| slot.bit()..slot.bit() + slot.width());
        let bound = resolved.iter().filter_map(|&(_, _, value)| match value {
            Value::Var(var) => {
                let slot = slots[var as usize];
                Some(slot.bit()..slot.bit() + slot.width())
            }
            Value::Constant(_) => None,
        });
        let classes = ClassRuns::new(bits, offset, word.collect(), bound.collect());
        let counts = classes.counts();
        let projection_start = counts[ARITHMETIC];
        #[cfg(feature = "benchmark-aligned-fp64")]
        let full = if rows.is_multiple_of(FullSlots::STRIDE)
            && binary
                .projection
                .as_ref()
                .is_some_and(|plan| plan.has_ordinary_slabs())
        {
            Some(FullSlots::new(&classes, slots)?)
        } else {
            None
        };
        #[cfg(feature = "benchmark-aligned-fp64")]
        let projection_start = projection_start
            .checked_add(full.as_ref().map_or(0, FullSlots::padding))
            .ok_or("aligned arithmetic witness too large")?;
        let binary_start = projection_start
            .checked_add(counts[BOUND_CELL])
            .ok_or("arithmetic witness too large")?;
        let live_arithmetic = binary_start
            .checked_add(counts[WORD_ADDITION])
            .ok_or("arithmetic witness too large")?;
        let arithmetic_bits = if counts[BINARY_ONLY] == 0 {
            live_arithmetic
        } else {
            live_arithmetic
                .checked_next_multiple_of(rows)
                .ok_or("arithmetic witness too large")?
        };
        let end = arithmetic_bits
            .checked_add(counts[BINARY_ONLY])
            .filter(|&end| u32::try_from(end).is_ok())
            .ok_or("binary witness too large")?;
        // Binary-only slots are addressed from `arithmetic_bits`, and the
        // grouped slots come first among them.
        let order = match binary.projection.as_deref() {
            Some(plan) => plan.slot_order(rows, arithmetic_bits, |range| {
                classes.all(offset + range.start..offset + range.end, BINARY_ONLY)
            }),
            None => Err(NO_ALIGNED_GROUP),
        };
        let order = match order {
            Ok(order) => Some(order),
            Err(reason) if binary.requires_alignment() => return Err(reason),
            // Ordinary packing keeps every slot in construction order.
            Err(_) => None,
        };
        // The bound cells were allocated in the original Pallas prefix. The
        // remaining slots have only the two binary placement classes, and
        // the map needs to know which of them are word additions, in the
        // order the slots are packed in.
        let mut word_additions = vec![0u64; (bits - offset).div_ceil(ADDRESS_BLOCK)];
        for (run, class) in classes.runs(offset..bits) {
            match usize::from(class) {
                BINARY_ONLY => {}
                WORD_ADDITION => {
                    let run = run.start - offset..run.end - offset;
                    let mut mark = |places: core::ops::Range<usize>| {
                        for place in places {
                            word_additions[place / ADDRESS_BLOCK] |= 1 << (place % ADDRESS_BLOCK);
                        }
                    };
                    match &order {
                        Some(order) => order.places(run, &mut mark),
                        None => mark(run),
                    }
                }
                _ => panic!("binary slot outside the two binary regions"),
            }
        }
        // The map is a few megabytes that the key keeps, and nothing of
        // it is read here. It is made beside moving the slots.
        let addresses = || {
            BinaryAddresses::from_word_additions(
                word_additions,
                bits - offset,
                binary_start,
                arithmetic_bits,
            )
        };
        if std::env::var_os("HALO2_FULL_BITZ_TRACE").is_some() {
            eprintln!(
                "separated binary witness arithmetic_bits={live_arithmetic} arithmetic_padding={} word_addition_bits={} binary_only_bits={}",
                arithmetic_bits - live_arithmetic,
                counts[WORD_ADDITION],
                counts[BINARY_ONLY],
            );
        }
        // Each class numbers its bits in order from where the class starts.
        // Where a slot goes depends on the slot alone, and a relation has
        // many, so they are moved on all workers.
        let starts = [0, projection_start, binary_start, arithmetic_bits];
        let address = |run: usize, bit: usize| {
            let place = classes.address_in(run, bit, starts);
            #[cfg(feature = "benchmark-aligned-fp64")]
            if let Some(full) = &full
                && usize::from(classes.classes[run]) == ARITHMETIC
            {
                return full.address(bit, place);
            }
            place
        };
        let moved = |near: &mut usize, slot: &mut Slot| {
            if slot.width() == 0 {
                return Ok(());
            }
            let bits = slot.bit()..slot.bit() + slot.width();
            let run = classes.run_near(bits.start, *near);
            *near = run;
            let start = address(run, bits.start);
            #[cfg(feature = "benchmark-aligned-fp64")]
            if let Some(full) = &full
                && usize::from(classes.classes[run]) == ARITHMETIC
                && full.segment(bits.start) != full.segment(bits.end - 1)
            {
                return Err("arithmetic alignment would break a packed slot");
            }
            // Every bit must keep its offset. A slot within one run does. A
            // slot that alternates between two adjacent regions could keep
            // its endpoints and swap the rest, so any other is read bit by
            // bit.
            let moved = bits.end > classes.starts[run + 1]
                && bits
                    .clone()
                    .enumerate()
                    .any(|(offset, bit)| address(classes.run(bit), bit) != start + offset);
            if moved {
                return Err("binary split would break a packed slot");
            }
            *slot = Slot::new(start, slot.width());
            Ok(())
        };
        let move_slots = || {
            use crate::multicore::prelude::*;
            const PIECE: usize = 1 << 12;
            let pieces: Vec<&mut [Slot]> = slots.chunks_mut(PIECE).collect();
            (pieces.into_par_iter()).try_for_each(|piece| {
                let mut near = 0;
                (piece.iter_mut()).try_for_each(|slot| moved(&mut near, slot))
            })
        };
        let (binary_addresses, moved) = crate::multicore::join(addresses, move_slots);
        moved?;
        let bindings = resolved
            .into_iter()
            .map(|(start, width, value)| BinaryEquality {
                start,
                width,
                bits: match value {
                    Value::Constant(value) => BoundBits::Constant(value.to_repr()),
                    Value::Var(var) => BoundBits::Cell(slots[var as usize]),
                },
            })
            .collect();
        Ok(Placed {
            binary_start,
            separated: SeparatedBinary {
                #[cfg(feature = "benchmark-aligned-fp64")]
                terminal_fragments: None,
                addresses: binary_addresses,
                order,
                arithmetic_bits,
                projection_start,
                end,
                bindings,
            },
        })
    }

    /// Take up where [`Self::place_slots`] put the slots.
    fn set_placed(&mut self, placed: Placed) {
        // Cached bit views are keyed by their addresses before the move.
        self.views.clear();
        self.relation.bits = placed.separated.end;
        self.relation.binary_start = placed.binary_start;
        self.relation.separated_binary = Some(placed.separated);
    }
}

/// What [`Compiler::bind_unplaced`] found, for [`Compiler::place_slots`].
#[cfg(feature = "std")]
struct Unplaced {
    /// Where each binding starts in the binary circuit, its width, and what
    /// its cell resolved to.
    resolved: Vec<(usize, usize, Value)>,
    /// The first bit of the binary circuit, before the slots are placed.
    offset: usize,
    /// The bits of the relation with the binary circuit's.
    bits: usize,
}

/// Where [`Compiler::place_slots`] put the slots.
#[cfg(feature = "std")]
struct Placed {
    binary_start: usize,
    separated: SeparatedBinary,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[should_panic(expected = "binary slot outside the two binary regions")]
    fn address_map_refuses_an_unknown_region() {
        BinaryAddresses::from_regions(&[BINARY_ONLY as u8, 1], 0, 0);
    }

    /// The run of a bit is the one a search finds, whichever run a caller
    /// asked for last, and its address there is its address.
    #[cfg(feature = "std")]
    #[test]
    fn a_run_is_found_from_any_run_before() {
        let word = vec![50..60, 70..71, 71..80];
        let bound = vec![3..5, 10..20, 39..40];
        let runs = ClassRuns::new(100, 40, word, bound);
        let count = runs.classes.len();
        assert_eq!(count, 11);
        let starts = [0, 1000, 2000, 3000];
        for bit in 0..100 {
            let run = runs.run(bit);
            for near in 0..count {
                assert_eq!(runs.run_near(bit, near), run, "bit {bit} from run {near}");
            }
            assert_eq!(runs.address_in(run, bit, starts), runs.address(bit, starts));
        }
    }

    #[test]
    fn packs_every_byte_in_little_endian_order() {
        for value in 0..=u8::MAX {
            let bits: [bool; 8] = core::array::from_fn(|i| value & (1 << i) != 0);
            assert_eq!(word_from_bits(&bits), u64::from(value));
        }
    }

    #[test]
    fn binary_addresses_preserve_dense_placement() {
        let mut regions = vec![BINARY_ONLY as u8; ADDRESS_BLOCK];
        regions.extend([WORD_ADDITION as u8; ADDRESS_BLOCK]);
        regions.extend((0..ADDRESS_BLOCK + 5).map(|i| {
            if i % 3 == 0 {
                WORD_ADDITION as u8
            } else {
                BINARY_ONLY as u8
            }
        }));
        let map = BinaryAddresses::from_regions(&regions, 123, 1024);
        let addresses = map.runs().flat_map(|(start, len)| start..start + len);
        assert!(addresses.eq((0..regions.len()).map(|slot| map.address(slot) as usize)));
        let bits: Vec<_> = (0..regions.len()).map(|i| i % 5 < 2).collect();
        let mut packed = Packed::new(2048);
        for (block, bits) in map.blocks.iter().zip(bits.chunks(ADDRESS_BLOCK)) {
            block
                .pack(word_from_bits(bits), bits.len(), &mut packed)
                .unwrap();
        }
        let mut next = [1024, 123];
        for (slot, &region) in regions.iter().enumerate() {
            assert_eq!(packed.bit(map.address(slot) as usize), bits[slot]);
            let lane = usize::from(usize::from(region) == WORD_ADDITION);
            assert_eq!(map.address(slot), next[lane]);
            next[lane] += 1;
        }
    }
}
