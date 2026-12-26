//! Group blocks whose reverse substitutions are independent.

use super::{Contribution, Incoming, Plan};
use std::collections::BinaryHeap;

#[derive(Debug)]
pub(super) struct Schedule {
    pub(super) batches: Vec<Vec<usize>>,
    pub(super) capacities: Vec<usize>,
    pub(super) offsets: Vec<usize>,
}

impl Plan {
    fn is_slot(&self, owner: usize, register: usize) -> bool {
        register <= self.blocks[owner].slots.len()
    }

    // Each receiving block gathers its own contributions, so independent
    // blocks never write to one another's registers.
    pub(super) fn incoming(&self) -> &[Incoming] {
        self.incoming.get_or_init(|| {
            let mut inputs: Vec<_> = self.blocks.iter().map(|_| Incoming::default()).collect();
            for (source, block) in self.blocks.iter().enumerate() {
                // `Plan::new` checked that every owner precedes its source.
                for (index, &(owner, register)) in block.imports.iter().enumerate() {
                    let input = &mut inputs[owner];
                    let updates = if self.is_slot(owner, register) {
                        &mut input.slots
                    } else {
                        &mut input.derived
                    };
                    updates.push(Contribution {
                        source,
                        index,
                        register,
                    });
                }
            }
            for input in &mut inputs {
                input.slots.shrink_to_fit();
                input.derived.shrink_to_fit();
            }
            inputs
        })
    }

    pub(super) fn is_independent(&self) -> bool {
        *self
            .independent
            .get_or_init(|| self.incoming().iter().all(|inc| inc.derived.is_empty()))
    }

    pub(super) fn slot_offsets(&self) -> &[usize] {
        self.slot_offsets
            .get_or_init(|| self.blocks.iter().map(|b| b.slots.start).collect())
    }

    pub(super) fn schedule(&self, width: usize) -> &Schedule {
        self.schedules[width - 1].get_or_init(|| {
            let batches = self.batches(width);
            // Alternate between two sets of lanes. Each lane retains its
            // finished outputs and reuses the remaining space for scratch.
            let mut capacities = vec![0; 2 * width];
            let mut offsets = vec![0; self.blocks.len()];
            let mut base = 0;
            for (lane, capacity) in capacities.iter_mut().enumerate() {
                let rounds = batches.iter().skip(lane / width).step_by(2);
                let mut used = 0;
                for &i in rounds.filter_map(|batch| batch.get(lane % width)) {
                    let block = &self.blocks[i];
                    offsets[i] = base + used + 1;
                    *capacity = (*capacity).max(used + block.work_len());
                    used += 1 + block.slots.len();
                }
                base += *capacity;
            }
            Schedule {
                batches,
                capacities,
                offsets,
            }
        })
    }

    fn batches(&self, width: usize) -> Vec<Vec<usize>> {
        // Each import of a derived register holds up its owner. Count
        // individual imports so we can release them directly from the
        // compiled block without building a second dependency graph.
        let mut remaining = Vec::with_capacity(self.blocks.len());
        let mut cost = vec![0usize; self.blocks.len()];
        for (owner, input) in self.incoming().iter().enumerate() {
            remaining.push(input.derived.len());
            // Prioritize the longest dependent chains. Every source follows
            // its owner, so one forward pass suffices.
            cost[owner] = cost[owner].saturating_add(self.blocks[owner].work_len());
            for update in &input.derived {
                cost[update.source] = cost[update.source].max(cost[owner]);
            }
        }

        let mut ready = BinaryHeap::new();
        for (i, &count) in remaining.iter().enumerate() {
            if count == 0 {
                ready.push((cost[i], i));
            }
        }
        let mut batches = Vec::new();
        while !ready.is_empty() {
            // Release owners only after selecting the entire batch. Otherwise
            // a block could run alongside a contributor it must wait for.
            let batch: Vec<_> = (0..width.min(ready.len()))
                .map(|_| ready.pop().unwrap().1)
                .collect();
            for &i in &batch {
                for &(owner, register) in &self.blocks[i].imports {
                    if self.is_slot(owner, register) {
                        continue;
                    }
                    remaining[owner] -= 1;
                    if remaining[owner] == 0 {
                        ready.push((cost[owner], owner));
                    }
                }
            }
            batches.push(batch);
        }
        // A block left out would keep zero coefficients. Backward imports
        // make the dependencies acyclic, so this holds; check it once per
        // width, when the schedule is cached, rather than on each proof.
        assert_eq!(
            batches.iter().map(Vec::len).sum::<usize>(),
            self.blocks.len(),
            "projection schedule left blocks out"
        );
        batches
    }
}
