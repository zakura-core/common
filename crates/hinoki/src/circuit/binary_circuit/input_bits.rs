//! Input bits that are allocated together, with wires made when asked for.
//!
//! A wire is much larger than the slot it names. A circuit that takes a long
//! input and reads it a part at a time, as a signature check reads its
//! signature, would write a wire for every bit before it reads the first,
//! and that memory is new to the process. With [`InputBits`] the slots are
//! taken at once, which fixes the order of the inputs, and the wires of a
//! part are written where the part is read.

use super::{AffineBuilder, BinaryCircuitBuilder, BinaryWire, Owner, Wire, Wires};

/// Input bits of a circuit that [`BinaryCircuitBuilder::input_bits`]
/// allocated together, in their order. Their wires are made by
/// [`Self::wires`] and [`Self::to_vec`], and can be used with the builder
/// that allocated the bits.
#[derive(Clone, Copy, Debug)]
pub struct InputBits {
    /// The slot of the first bit. The slots of the others follow it.
    first: usize,
    count: usize,
    owner: Owner,
}

impl InputBits {
    /// The number of bits.
    pub fn len(&self) -> usize {
        self.count
    }

    /// Whether there are no bits.
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// The bits before `mid` and the bits from `mid`.
    ///
    /// # Panics
    ///
    /// Panics if `mid` is more than [`Self::len`], as a slice does.
    pub fn split_at(self, mid: usize) -> (Self, Self) {
        assert!(mid <= self.count, "mid is more than the number of bits");
        let before = Self { count: mid, ..self };
        let after = Self {
            first: self.first + mid,
            count: self.count - mid,
            ..self
        };
        (before, after)
    }

    /// The wires of the bits, in their order.
    pub fn wires(self) -> impl ExactSizeIterator<Item = BinaryWire> + Clone {
        let owner = Some(self.owner);
        // Every slot was allocated, so its index fits `u32`.
        (self.first..self.first + self.count).map(move |slot| BinaryWire {
            value: AffineBuilder {
                constant: false,
                wires: Wires::one(Wire::Witness(slot as u32)),
            },
            owner,
        })
    }

    /// The wires of the bits, in their order.
    pub fn to_vec(self) -> Vec<BinaryWire> {
        let mut wires = Vec::with_capacity(self.count);
        wires.extend(self.wires());
        wires
    }
}

impl BinaryCircuitBuilder {
    /// Allocate `count` input bits, as [`Self::input`] does that many
    /// times, without making their wires.
    ///
    /// # Errors
    ///
    /// Returns an error, having allocated nothing, if the builder has no
    /// room for them.
    pub fn input_bits(&mut self, count: usize) -> Result<InputBits, &'static str> {
        let first = self.circuit.bits;
        let bits = InputBits {
            first,
            count,
            owner: self.owner,
        };
        if count == 0 {
            return Ok(bits);
        }
        let end = first.checked_add(count).ok_or("too many binary slots")?;
        // The index of every slot has to fit `u32`, as `input` asks.
        let (Ok(first), Ok(last)) = (u32::try_from(first), u32::try_from(end - 1)) else {
            return Err("too many binary slots");
        };
        self.circuit.inputs.extend(first..=last);
        self.circuit.bits = end;
        Ok(bits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Inputs allocated together are the inputs allocated one at a time:
    /// the same slots in the same order, among gates and other inputs,
    /// whichever of their wires are made and in whatever order.
    #[test]
    fn bits_allocated_together_are_inputs_allocated_one_at_a_time() {
        let build = |together: bool| {
            let mut g = BinaryCircuitBuilder::new();
            let mut wires = Vec::new();
            for count in [3, 0, 1, 70] {
                if together {
                    let bits = g.input_bits(count).unwrap();
                    assert_eq!((bits.len(), bits.is_empty()), (count, count == 0));
                    // The later part first, and one part twice.
                    let (low, high) = bits.split_at(count / 2);
                    let high = high.to_vec();
                    assert_eq!(low.wires().len(), count / 2);
                    wires.extend(low.wires());
                    wires.extend(high);
                    assert_eq!(low.to_vec().len(), count / 2);
                } else {
                    wires.extend((0..count).map(|_| g.input().unwrap()));
                }
                let product = g.and(&wires[0], wires.last().unwrap()).unwrap();
                wires.push(product);
            }
            let indices: Vec<_> = (wires.iter())
                .map(|wire| g.wire_index(wire).unwrap())
                .collect();
            let circuit = g.build().unwrap();
            let mut hash = blake2s_simd::State::new();
            circuit.absorb(&mut hash);
            (indices, circuit.input_count(), *hash.finalize().as_array())
        };
        let (indices, inputs, digest) = build(true);
        assert_eq!(inputs, 74);
        assert_eq!((indices, inputs, digest), build(false));
    }

    /// A wire of bits belongs to the builder that allocated them.
    #[test]
    fn the_wires_of_bits_belong_to_their_builder() {
        let mut g = BinaryCircuitBuilder::new();
        let bits = g.input_bits(2).unwrap();
        let wire = bits.wires().next().unwrap();
        assert!(g.validate(&wire).is_ok());
        assert!(BinaryCircuitBuilder::new().validate(&wire).is_err());
    }
}
