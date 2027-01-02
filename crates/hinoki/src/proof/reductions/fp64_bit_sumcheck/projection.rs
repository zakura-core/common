//! An aligned slot has the same low address and width as all other
//! instances of its template. Its limb intervals therefore have identical
//! low equality weights, even if a limb crosses a row boundary.
//!
//! Only the high row and the Pallas scalar vary. In particular the scalar
//! must be split into canonical digits separately for each occurrence.

use super::{COLUMNS, Fp, Fq2, Fq2Products, LIMB_BITS, LIMBS, LimbMixes, SumcheckField, digits};
use crate::circuit::relation::Slot;
use alloc::vec::Vec;

struct Template {
    low: u16,
    width: u16,
    end: u32,
}

struct Instance {
    slot: u32,
    row: u32,
}

pub(super) struct Plan {
    templates: Vec<Template>,
    instances: Vec<Instance>,
}

impl Plan {
    pub(super) fn new(slots: &[Slot], log_bits: usize) -> Self {
        let log = log_bits.div_ceil(2);
        let mask = (1 << log) - 1;
        let shape = |i: &u32| {
            let slot = slots[*i as usize];
            (slot.width(), slot.bit() & mask)
        };
        let mut order: Vec<_> = (0..u32::try_from(slots.len()).unwrap()).collect();
        order.sort_unstable_by_key(shape);
        let mut templates = Vec::new();
        let mut instances = Vec::with_capacity(slots.len());
        for group in order.chunk_by(|a, b| shape(a) == shape(b)) {
            let (width, low) = shape(&group[0]);
            instances.extend(group.iter().map(|&slot| Instance {
                slot,
                row: (slots[slot as usize].bit() >> log) as u32,
            }));
            // A witness has at most 25 address bits, a slot at most 255 bits.
            templates.push(Template {
                low: u16::try_from(low).unwrap(),
                width: u16::try_from(width).unwrap(),
                end: instances.len() as u32,
            });
        }
        templates.shrink_to_fit();
        Self {
            templates,
            instances,
        }
    }

    pub(super) fn len(&self) -> usize {
        self.instances.len()
    }

    pub(super) fn bytes(&self) -> usize {
        size_of_val(self.instances.as_slice()) + size_of_val(self.templates.as_slice())
    }

    pub(super) fn add(
        &self,
        weights: &[Fp],
        mixes: &[Fq2; COLUMNS],
        suffix: &[Fq2],
        rows: &mut [Fq2Products],
    ) {
        let table = LimbMixes::new(mixes);
        let stride = suffix.len() - 1;
        let mut pieces = Vec::new();
        let mut scratch = [Fq2::ZERO; LIMBS];
        let mut start = 0;
        for template in &self.templates {
            let width = usize::from(template.width);
            pieces.clear();
            for offset in (0..width).step_by(LIMB_BITS) {
                let mut bit = usize::from(template.low) + offset;
                let mut remaining = (width - offset).min(LIMB_BITS);
                let mut shift = 0;
                while remaining > 0 {
                    let low = bit % stride;
                    let len = remaining.min(stride - low);
                    let weight = suffix[low] - suffix[low + len].scale_pow2(len as u32);
                    let weight = if shift == 0 {
                        weight
                    } else {
                        weight.scale_pow2(shift)
                    };
                    pieces.push((bit / stride, offset / LIMB_BITS, weight));
                    bit += len;
                    shift += len as u32;
                    remaining -= len;
                }
            }
            let end = template.end as usize;
            let limb_weights = &mut scratch[..width.div_ceil(LIMB_BITS)];
            for instance in &self.instances[start..end] {
                let weight = &weights[instance.slot as usize];
                if *weight != Fp::SC_ZERO {
                    table.fill_slot(&digits(weight), limb_weights);
                    for &(row, limb, low) in &pieces {
                        rows[instance.row as usize + row].add(limb_weights[limb], low);
                    }
                }
            }
            start = end;
        }
    }
}
