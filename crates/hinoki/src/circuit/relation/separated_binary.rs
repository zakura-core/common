//! Place the arithmetic witness in a prefix of the packed commitment.

#[cfg(feature = "std")]
use crate::circuit::binary_circuit::{NO_ALIGNED_GROUP, projection::SlotOrder};
use alloc::{collections::BTreeSet, vec::Vec};

#[cfg(feature = "std")]
use super::Compiler;
#[cfg(any(test, not(feature = "experimental-circuit")))]
use super::word_from_bits;
use super::{Atom, Fp, Packed, PrimeField, Slot, Value, WordShape};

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

    #[cfg(any(test, not(feature = "experimental-circuit")))]
    fn pack(&self, bits: &[bool], packed: &mut Packed) -> Result<(), &'static str> {
        self.pack_word(word_from_bits(bits), bits.len(), packed)
    }

    fn pack_word(
        &self,
        mut word: u64,
        width: usize,
        packed: &mut Packed,
    ) -> Result<(), &'static str> {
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
    fn from_regions(regions: &[u8], word_start: usize, binary_start: usize) -> Self {
        let mut starts = [binary_start as u32, word_start as u32];
        let blocks = regions
            .chunks(ADDRESS_BLOCK)
            .map(|chunk| {
                let word_additions = chunk.iter().enumerate().fold(0, |mask, (i, &region)| {
                    // Any other class would be placed as binary-only. This
                    // runs once, while the key is built.
                    assert!(
                        matches!(usize::from(region), WORD_ADDITION | BINARY_ONLY),
                        "binary slot outside the two binary regions"
                    );
                    mask | (u64::from(usize::from(region) == WORD_ADDITION) << i)
                });
                let block = AddressBlock {
                    word_additions,
                    starts,
                };
                let words = word_additions.count_ones();
                starts[0] += chunk.len() as u32 - words;
                starts[1] += words;
                block
            })
            .collect();
        Self {
            blocks,
            len: regions.len(),
        }
    }

    #[cfg(test)]
    fn runs(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.runs_range(0..self.len)
    }

    /// Coalesced contiguous packed-address runs for reordered slot indices in `range`.
    fn runs_range(
        &self,
        range: core::ops::Range<usize>,
    ) -> impl Iterator<Item = (usize, usize)> + '_ {
        assert!(range.end <= self.len);
        let mut cursor = range.start;
        let end = range.end;
        let mut pending: Option<(usize, usize)> = None;
        // Track an in-progress mixed block so we never allocate.
        let mut block_remaining = 0usize;
        let mut block_mask = 0u64;
        let mut block_next = [0u32; 2];

        core::iter::from_fn(move || {
            loop {
                // First drain any remaining sub-runs in the current mixed block.
                if block_remaining > 0 {
                    let lane = (block_mask & 1) as usize;
                    let consecutive = if lane == 0 {
                        block_mask.trailing_zeros()
                    } else {
                        block_mask.trailing_ones()
                    };
                    let n = (consecutive as usize).min(block_remaining);
                    block_remaining -= n;
                    block_mask = block_mask.checked_shr(n as u32).unwrap_or(0);
                    let start = block_next[lane] as usize;
                    block_next[lane] += n as u32;
                    if let Some((p_start, p_len)) = pending {
                        if p_start + p_len == start {
                            pending = Some((p_start, p_len + n));
                            continue;
                        }
                        pending = Some((start, n));
                        return Some((p_start, p_len));
                    }
                    pending = Some((start, n));
                    continue;
                }

                if cursor >= end {
                    return pending.take();
                }

                let b_idx = cursor / ADDRESS_BLOCK;
                let bit = cursor % ADDRESS_BLOCK;
                let block = &self.blocks[b_idx];
                let take = (ADDRESS_BLOCK - bit).min(end - cursor);
                cursor += take;

                // Fast path: full or partial homogeneous block (all binary-only or all word-addition).
                let full_mask = if take == ADDRESS_BLOCK {
                    u64::MAX
                } else {
                    (1u64 << take) - 1
                };
                let shifted = block.word_additions >> bit;
                let masked = shifted & full_mask;
                if masked == 0 || masked == full_mask {
                    let lane = usize::from(masked != 0);
                    let start = if bit == 0 {
                        block.starts[lane] as usize
                    } else {
                        let before = (block.word_additions & ((1u64 << bit) - 1)).count_ones();
                        if lane == 0 {
                            (block.starts[0] + (bit as u32 - before)) as usize
                        } else {
                            (block.starts[1] + before) as usize
                        }
                    };
                    if let Some((p_start, p_len)) = pending {
                        if p_start + p_len == start {
                            pending = Some((p_start, p_len + take));
                            continue;
                        }
                        pending = Some((start, take));
                        return Some((p_start, p_len));
                    }
                    pending = Some((start, take));
                    continue;
                }

                // Mixed block: initialize sub-run state.
                let before = if bit == 0 {
                    0
                } else {
                    (block.word_additions & ((1u64 << bit) - 1)).count_ones()
                };
                block_next = [
                    block.starts[0] + (bit as u32 - before),
                    block.starts[1] + before,
                ];
                block_mask = shifted;
                block_remaining = take;
            }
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
    // Only an aligned circuit has one, and a device key is never aligned.
    #[cfg(feature = "std")]
    #[cfg_attr(any(feature = "device-key", feature = "device-prover"), serde(skip))]
    pub order: Option<SlotOrder>,
    pub arithmetic_bits: usize,
    pub projection_start: usize,
    pub end: usize,
    pub bindings: Vec<BinaryEquality>,
}

impl SeparatedBinary {
    pub(super) fn has_order(&self) -> bool {
        #[cfg(feature = "std")]
        {
            self.order.is_some()
        }
        #[cfg(not(feature = "std"))]
        {
            false
        }
    }

    pub fn address(&self, binary_slot: usize) -> usize {
        #[cfg(feature = "std")]
        let binary_slot = self
            .order
            .as_ref()
            .map_or(binary_slot, |o| o.index(binary_slot));
        self.addresses.address(binary_slot) as usize
    }

    #[cfg(feature = "experimental-circuit")]
    pub(crate) fn address_of_reordered(&self, reordered_slot: usize) -> usize {
        self.addresses.address(reordered_slot) as usize
    }

    /// Contiguous packed address ranges in packing order. When the prefix
    /// is evaluated in factored form, visit just the remaining slots.
    pub(crate) fn address_runs(&self, len: usize) -> impl Iterator<Item = (usize, usize)> + '_ {
        let skip = self.addresses.len - len;
        #[cfg(feature = "std")]
        assert!(skip == 0 || self.order.as_ref().is_some_and(|o| skip == o.prefix));
        self.addresses.runs_range(skip..self.addresses.len)
    }

    /// Contiguous packed address ranges for an arbitrary range of reordered slot indices.
    pub(crate) fn reordered_address_runs(
        &self,
        range: core::ops::Range<usize>,
    ) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.addresses.runs_range(range)
    }

    /// Total number of binary witness slots mapped by this placement.
    pub(crate) fn slot_count(&self) -> usize {
        self.addresses.len
    }

    /// Visit contiguous packed address runs for logical binary slots `start..start + width`,
    /// resolving `SlotOrder` per segment instead of per bit.
    pub(crate) fn for_each_slot_address_run(
        &self,
        start: usize,
        width: usize,
        mut visit: impl FnMut(usize, usize),
    ) {
        #[cfg(feature = "std")]
        if let Some(order) = &self.order {
            let (mut start, mut width) = (start, width);
            while width > 0 {
                let (reordered, stride, avail) = order.segment_for(start);
                let take = width.min(avail);
                if stride == 1 {
                    for (addr, len) in self.addresses.runs_range(reordered..reordered + take) {
                        visit(addr, len);
                    }
                } else {
                    for k in 0..take {
                        visit(self.addresses.address(reordered + k * stride) as usize, 1);
                    }
                }
                start += take;
                width -= take;
            }
            return;
        }
        for (addr, len) in self.addresses.runs_range(start..start + width) {
            visit(addr, len);
        }
    }

    #[cfg(any(test, not(feature = "experimental-circuit")))]
    pub(super) fn pack_witness(
        &self,
        bits: &[bool],
        packed: &mut Packed,
    ) -> Result<(), &'static str> {
        assert_eq!(bits.len(), self.addresses.len);
        #[cfg(feature = "std")]
        let reordered = self.order.as_ref().map(|o| o.reorder(bits));
        #[cfg(feature = "std")]
        let bits = reordered.as_deref().unwrap_or(bits);
        for (block, bits) in self.addresses.blocks.iter().zip(bits.chunks(ADDRESS_BLOCK)) {
            block.pack(bits, packed)?;
        }
        Ok(())
    }

    #[cfg(feature = "experimental-circuit")]
    pub(super) fn pack_witness_u8(
        &self,
        bits: &[u8],
        packed: &mut Packed,
    ) -> Result<(), &'static str> {
        assert_eq!(bits.len(), self.addresses.len);
        let reordered = self.order.as_ref().map(|o| o.reorder_u8_par(bits));
        let bits = reordered.as_deref().unwrap_or(bits);
        #[cfg(feature = "multicore")]
        if bits.len() >= 65_536 && crate::multicore::current_num_threads() > 1 {
            use crate::multicore::prelude::*;
            let words: Vec<u64> = bits
                .par_chunks(ADDRESS_BLOCK)
                .with_min_len(256)
                .map(super::word_from_u8)
                .collect();
            for (i, (block, &word)) in self.addresses.blocks.iter().zip(&words).enumerate() {
                let width = (self.addresses.len - i * ADDRESS_BLOCK).min(ADDRESS_BLOCK);
                block.pack_word(word, width, packed)?;
            }
            return Ok(());
        }
        for (block, chunk) in self.addresses.blocks.iter().zip(bits.chunks(ADDRESS_BLOCK)) {
            block.pack_word(super::word_from_u8(chunk), chunk.len(), packed)?;
        }
        Ok(())
    }

    pub(super) fn pack_witness_words(
        &self,
        witness: &Packed,
        packed: &mut Packed,
    ) -> Result<(), &'static str> {
        #[cfg(feature = "std")]
        let reordered = self
            .order
            .as_ref()
            .map(|order| order.reorder_packed(witness, self.addresses.len))
            .transpose()?;
        #[cfg(feature = "std")]
        let witness = reordered.as_ref().unwrap_or(witness);

        assert_eq!(
            witness.words.len(),
            self.addresses.len.div_ceil(ADDRESS_BLOCK)
        );
        for (i, (block, &word)) in self.addresses.blocks.iter().zip(&witness.words).enumerate() {
            let width = (self.addresses.len - i * ADDRESS_BLOCK).min(ADDRESS_BLOCK);
            block.pack_word(word, width, packed)?;
        }
        Ok(())
    }

    pub fn absorb(&self, hasher: &mut blake2s_simd::State) {
        hasher.update(b"separated binary witness v1");
        let number = |h: &mut blake2s_simd::State, n: usize| {
            h.update(&(n as u64).to_le_bytes());
        };
        number(hasher, self.arithmetic_bits);
        number(hasher, self.projection_start);
        number(hasher, self.end);
        number(hasher, self.addresses.len);
        for slot in 0..self.addresses.len {
            hasher.update(&(self.address(slot) as u32).to_le_bytes());
        }
        number(hasher, self.bindings.len());
        for binding in &self.bindings {
            number(hasher, binding.start);
            number(hasher, binding.width);
            match &binding.bits {
                BoundBits::Cell(slot) => {
                    hasher.update(&[0]);
                    number(hasher, slot.bit);
                    number(hasher, slot.width);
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
    pub(super) fn bind_separated_binary(
        &mut self,
        bindings: Vec<(usize, usize, Atom)>,
        rows: usize,
    ) -> Result<(), &'static str> {
        let mut resolved = Vec::with_capacity(bindings.len());
        let mut canonical = BTreeSet::new();
        for (start, width, atom) in bindings {
            if start
                .checked_add(width)
                .is_none_or(|end| end > self.relation.binary.bits)
            {
                return Err("invalid binary binding interval");
            }
            let value = self.read(atom)?;
            if let Value::Var(var) = value {
                let slot = self.relation.slots[var as usize];
                if slot.width > width {
                    return Err("binary binding cell exceeds its width");
                }
                if slot.width == Fp::NUM_BITS as usize && canonical.insert(var) {
                    // A 255-bit cell must represent its Pallas value canonically.
                    self.canonical(value)?;
                }
            }
            resolved.push((start, width, value));
        }

        let offset = self.relation.bits;
        let bits = offset
            .checked_add(self.relation.binary.bits)
            .ok_or("binary witness too large")?;
        self.relation.bits = bits;
        self.bind_word_additions(offset)?;

        // Keep each word-addition interval contiguous. Binding cells occupy
        // the end of the original arithmetic region so the binary projection
        // can visit them without allocating rows for every Pallas column.
        let mut region = vec![ARITHMETIC as u8; bits];
        region[offset..].fill(BINARY_ONLY as u8);
        for slot in self.relation.slots.iter().filter(|slot| slot.bit >= offset) {
            region[slot.bit..slot.bit + slot.width].fill(WORD_ADDITION as u8);
        }
        for &(_, _, value) in &resolved {
            if let Value::Var(var) = value {
                let slot = self.relation.slots[var as usize];
                region[slot.bit..slot.bit + slot.width].fill(BOUND_CELL as u8);
            }
        }
        let mut counts = [0usize; REGIONS];
        for &class in &region {
            counts[usize::from(class)] += 1;
        }
        let projection_start = counts[ARITHMETIC];
        let binary_start = projection_start + counts[BOUND_CELL];
        let live_arithmetic = binary_start + counts[WORD_ADDITION];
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
        // The bound cells were allocated in the original Pallas prefix. The
        // remaining slots have only the two binary placement classes.
        let classes = &region[offset..];
        // Binary-only slots are addressed from `arithmetic_bits`, and the
        // grouped slots come first among them.
        let order = match self.relation.binary.projection.as_deref() {
            Some(plan) => plan.slot_order(rows, arithmetic_bits, |range| {
                classes[range].iter().all(|&c| c == BINARY_ONLY as u8)
            }),
            None => Err(NO_ALIGNED_GROUP),
        };
        let order = match order {
            Ok(order) => Some(order),
            Err(reason) if self.relation.binary.requires_alignment() => return Err(reason),
            // Ordinary packing keeps every slot in construction order.
            Err(_) => None,
        };
        let reordered = order.as_ref().map(|o| o.reorder(classes));
        let binary_addresses = BinaryAddresses::from_regions(
            reordered.as_deref().unwrap_or(classes),
            binary_start,
            arithmetic_bits,
        );
        if std::env::var_os("HALO2_FULL_BITZ_TRACE").is_some() {
            eprintln!(
                "separated binary witness arithmetic_bits={live_arithmetic} arithmetic_padding={} word_addition_bits={} binary_only_bits={}",
                arithmetic_bits - live_arithmetic,
                counts[WORD_ADDITION],
                counts[BINARY_ONLY],
            );
        }
        let mut next = [0, projection_start, binary_start, arithmetic_bits];
        let addresses: Vec<_> = region
            .into_iter()
            .map(|class| {
                let next = &mut next[usize::from(class)];
                let address = *next;
                *next += 1;
                address as u32
            })
            .collect();
        for slot in &mut self.relation.slots {
            if slot.width == 0 {
                continue;
            }
            let start = addresses[slot.bit] as usize;
            // Every bit must keep its offset. A slot that alternates between
            // two adjacent regions can keep its endpoints and swap the rest.
            let moved = addresses[slot.bit..slot.bit + slot.width]
                .iter()
                .enumerate()
                .any(|(offset, &address)| address as usize != start + offset);
            if moved {
                return Err("binary split would break a packed slot");
            }
            slot.bit = start;
        }
        // Cached bit views are keyed by their addresses before the move.
        self.views.clear();
        let bindings = resolved
            .into_iter()
            .map(|(start, width, value)| BinaryEquality {
                start,
                width,
                bits: match value {
                    Value::Constant(value) => BoundBits::Constant(value.to_repr()),
                    Value::Var(var) => BoundBits::Cell(self.relation.slots[var as usize]),
                },
            })
            .collect();
        self.relation.bits = end;
        self.relation.binary_start = binary_start;
        self.relation.separated_binary = Some(SeparatedBinary {
            addresses: binary_addresses,
            order,
            arithmetic_bits,
            projection_start,
            end,
            bindings,
        });
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[should_panic(expected = "binary slot outside the two binary regions")]
    fn address_map_refuses_an_unknown_region() {
        BinaryAddresses::from_regions(&[BINARY_ONLY as u8, 1], 0, 0);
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
            block.pack(bits, &mut packed).unwrap();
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
