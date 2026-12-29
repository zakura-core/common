//! Schedule independent copies of a block for packed witness evaluation.

use super::{Plan, blocks::Shape};
use crate::circuit::binary_circuit::word_additions::Addition;
use std::{collections::HashMap, sync::Arc};

pub(super) const LANES: usize = u64::BITS as usize;
const MIN_LANES: usize = u8::BITS as usize;

#[derive(Debug)]
pub(super) struct Schedule {
    pub(super) first: usize,
    order: Vec<usize>,
    ends: Vec<usize>,
}

impl Schedule {
    pub(super) fn batches(&self) -> impl Iterator<Item = &[usize]> {
        self.ends
            .windows(2)
            .map(|pair| &self.order[pair[0]..pair[1]])
    }
}

impl Plan {
    pub(super) fn witness_batches(&self, additions: &[Addition]) -> Option<&Schedule> {
        self.witness_batches
            .get_or_init(|| self.schedule_witness_batches(additions))
            .as_ref()
    }

    fn schedule_witness_batches(&self, additions: &[Addition]) -> Option<Schedule> {
        if self.temporaries == 0 || !self.is_aligned() {
            return None;
        }
        // Keep word additions in the original order. They can read slots
        // outside a block without an import in the block's shape.
        let first = additions.last().map_or(0, |last| {
            let end = last.carry() + last.carry_width;
            self.blocks
                .partition_point(|b| b.gate <= last.before_gate || b.slots.start < end)
        });

        let mut waves: Vec<Vec<usize>> = Vec::new();
        let mut ready = vec![0; first];
        let mut shapes = HashMap::<*const Shape, usize>::new();
        let mut representative = vec![0; first];
        for (i, block) in self.blocks.iter().enumerate().skip(first) {
            let wave = block
                .imports
                .iter()
                .map(|&(owner, _)| ready[owner as usize])
                .max()
                .unwrap_or(0);
            ready.push(wave + 1);
            if wave == waves.len() {
                waves.push(Vec::new());
            }
            waves[wave].push(i);
            // Aligned blocks have no derived registers to export. The
            // packed evaluator can leave those proof-local.
            let shape = if block.hidden_len != 0 && self.grouped(i) {
                *shapes.entry(Arc::as_ptr(&block.shape)).or_insert(i)
            } else {
                i
            };
            representative.push(shape);
        }

        let mut order = Vec::with_capacity(self.blocks.len() - first);
        let mut ends = vec![0];
        let mut packed = false;
        for mut wave in waves {
            // Keep the first use of a shape as its order, independent of
            // where the shape is stored.
            wave.sort_unstable_by_key(|&i| (representative[i], i));
            for group in wave.chunk_by(|&a, &b| representative[a] == representative[b]) {
                for batch in group.chunks(LANES) {
                    order.extend_from_slice(batch);
                    if batch.len() >= MIN_LANES {
                        packed = true;
                        ends.push(order.len());
                    } else {
                        ends.extend(order.len() - batch.len() + 1..=order.len());
                    }
                }
            }
        }
        packed.then_some(Schedule { first, order, ends })
    }
}
