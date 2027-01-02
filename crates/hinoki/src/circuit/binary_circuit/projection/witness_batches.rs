//! Schedule independent copies of a block for packed witness evaluation.

#[cfg(feature = "multicore")]
use super::blocks::Words;
use super::{Plan, blocks::Shape};
use crate::circuit::binary_circuit::word_additions::Addition;
#[cfg(feature = "multicore")]
use std::ops::Range;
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

    /// The first block after every word addition. Word additions can read
    /// slots outside a block without an import in the block's shape.
    fn after_additions(&self, additions: &[Addition]) -> usize {
        additions.last().map_or(0, |last| {
            let end = last.carry() + last.carry_width;
            self.blocks
                .partition_point(|b| b.gate <= last.before_gate || b.slots.start < end)
        })
    }

    fn schedule_witness_batches(&self, additions: &[Addition]) -> Option<Schedule> {
        if self.temporaries == 0 || !self.is_aligned() {
            return None;
        }
        // Keep word additions in the original order.
        let first = self.after_additions(additions);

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

/// The blocks as jobs for evaluation on all workers, with the jobs that
/// each waits for: those whose blocks it reads.
#[cfg(feature = "multicore")]
#[derive(Debug)]
pub(super) struct Jobs {
    // The blocks, job after job.
    order: Vec<usize>,
    // The blocks of each job, among `order`. More than one are independent
    // copies of a block, for the packed evaluator.
    jobs: Vec<Range<usize>>,
    // The jobs that wait for none, the one to go on with last.
    first: Vec<u32>,
    // How many jobs each job waits for.
    waits: Vec<u32>,
    // The jobs that wait for each job, among `waiting`, the one to go on
    // with last.
    waiters: Vec<Range<usize>>,
    waiting: Vec<u32>,
    // Whether any later block imports a derived wire from block `i`.
    exports_derived: Vec<bool>,
}

#[cfg(feature = "multicore")]
impl Jobs {
    pub(super) fn jobs(&self) -> usize {
        self.jobs.len()
    }

    pub(super) fn exports_derived(&self, block: usize) -> bool {
        self.exports_derived[block]
    }

    /// The blocks of a job.
    pub(super) fn blocks(&self, job: usize) -> &[usize] {
        &self.order[self.jobs[job].clone()]
    }

    /// The jobs that wait for none.
    pub(super) fn first(&self) -> &[u32] {
        &self.first
    }

    /// How many jobs each job waits for.
    pub(super) fn waits(&self) -> &[u32] {
        &self.waits
    }

    /// The jobs that wait for `job`.
    pub(super) fn waiters(&self, job: usize) -> &[u32] {
        &self.waiting[self.waiters[job].clone()]
    }
}

#[cfg(feature = "multicore")]
impl Plan {
    pub(super) fn witness_jobs(
        &self,
        additions: &[Addition],
        words: &[Option<Arc<Words>>],
    ) -> Option<&Jobs> {
        self.witness_jobs
            .get_or_init(|| self.schedule_witness_jobs(additions, words))
            .as_ref()
    }

    /// The block that holds witness slot `slot`, if one of `blocks` does.
    /// A slot before every block or between two is an input.
    pub(super) fn owner(&self, blocks: usize, slot: usize) -> Option<usize> {
        let owner = self.blocks[..blocks].partition_point(|b| b.slots.end <= slot);
        (owner < blocks && self.blocks[owner].slots.start <= slot).then_some(owner)
    }

    /// `None` if a block's evaluation reads what this cannot name: the
    /// blocks are then evaluated in their order.
    pub(super) fn schedule_witness_jobs(
        &self,
        additions: &[Addition],
        words: &[Option<Arc<Words>>],
    ) -> Option<Jobs> {
        if words.len() != self.blocks.len() || u32::try_from(self.blocks.len()).is_err() {
            return None;
        }
        // Only aligned blocks after the word additions can be packed. Copies
        // of one block in a wave are packed whether or not the block has a
        // word program: a word of lanes takes one pass over its steps, and a
        // program takes one for each copy.
        let first = if self.temporaries == 0 || !self.is_aligned() {
            self.blocks.len()
        } else {
            self.after_additions(additions)
        };
        // A block is in the wave after the last of the blocks that it
        // reads, and the blocks of a wave that are copies of one block
        // make a job together.
        let mut additions = additions.iter().peekable();
        let mut waves: Vec<Vec<usize>> = Vec::new();
        // Each block that a block reads, with the block that reads it.
        let mut reads: Vec<(u32, u32)> = Vec::new();
        let mut ready = Vec::with_capacity(self.blocks.len());
        let mut shapes = HashMap::<*const Shape, usize>::new();
        let mut representative = Vec::with_capacity(self.blocks.len());
        let mut slots = 0;
        let mut exports_derived = vec![false; self.blocks.len()];
        for (i, block) in self.blocks.iter().enumerate() {
            if block.slots.start < slots {
                return None;
            }
            slots = block.slots.end;
            // The imports of a block name few blocks, in runs.
            let mut wave = 0;
            let mut last = u32::MAX;
            for &(owner, register) in &block.imports {
                if register as usize > self.blocks[owner as usize].slots.len() {
                    exports_derived[owner as usize] = true;
                }
                if owner != last {
                    last = owner;
                    wave = wave.max(ready[owner as usize]);
                    reads.push((owner, i as u32));
                }
            }
            let inside = self.additions_inside(i, &mut additions);
            match &words[i] {
                // The program runs the block's additions. They write the
                // block's slots, and read those or the slots it lists.
                Some(words) => {
                    for &slot in words.outside.iter() {
                        if let Some(owner) = self.owner(i, slot as usize) {
                            wave = wave.max(ready[owner]);
                            reads.push((owner as u32, i as u32));
                        } else if slot as usize >= block.slots.start {
                            return None;
                        }
                    }
                }
                // An addition between the steps of a block reads the
                // witness wherever its operands are.
                None if !inside.is_empty() => return None,
                None => {}
            }
            ready.push(wave + 1);
            if wave == waves.len() {
                waves.push(Vec::new());
            }
            waves[wave].push(i);
            let packs = i >= first && block.hidden_len != 0 && self.grouped(i);
            representative.push(if packs {
                *shapes.entry(Arc::as_ptr(&block.shape)).or_insert(i)
            } else {
                i
            });
        }
        if additions.next().is_some() {
            return None;
        }
        let mut order = Vec::with_capacity(self.blocks.len());
        let mut jobs = Vec::new();
        let mut job_of = vec![0; self.blocks.len()];
        for mut wave in waves {
            wave.sort_unstable_by_key(|&i| (representative[i], i));
            for group in wave.chunk_by(|&a, &b| representative[a] == representative[b]) {
                for batch in group.chunks(LANES) {
                    let pieces = if batch.len() >= MIN_LANES {
                        batch.len()
                    } else {
                        1
                    };
                    for piece in batch.chunks(pieces) {
                        for &block in piece {
                            job_of[block] = jobs.len() as u32;
                        }
                        jobs.push(order.len()..order.len() + piece.len());
                        order.extend_from_slice(piece);
                    }
                }
            }
        }
        // The jobs that each job reads, once each, and from them the jobs
        // that wait for each.
        for (owner, block) in &mut reads {
            (*owner, *block) = (job_of[*owner as usize], job_of[*block as usize]);
        }
        reads.sort_unstable();
        reads.dedup();
        let mut waits = vec![0; jobs.len()];
        for &(_, job) in &reads {
            waits[job as usize] += 1;
        }
        // A worker that ends a job starts those that waited for it alone,
        // and goes on with the one it started last. That should be the one
        // with the most work still to follow it, so the jobs that wait for
        // a job are in the order of the work after each: its own registers,
        // and those of the longest sequence of jobs that wait for it.
        let mut after = vec![0_u64; jobs.len()];
        let mut at = reads.len();
        for (job, blocks) in jobs.iter().enumerate().rev() {
            let mut longest = 0;
            while at > 0 && reads[at - 1].0 == job as u32 {
                at -= 1;
                longest = longest.max(after[reads[at].1 as usize]);
            }
            let block = &self.blocks[order[blocks.start]];
            after[job] = longest + (block.slots.len() + block.derived.len()) as u64;
        }
        reads.sort_unstable_by_key(|&(owner, job)| (owner, after[job as usize], job));
        let mut first: Vec<u32> = (0..jobs.len() as u32)
            .filter(|&job| waits[job as usize] == 0)
            .collect();
        first.sort_unstable_by_key(|&job| (after[job as usize], job));
        let mut waiters = Vec::with_capacity(jobs.len());
        let mut at = 0;
        for job in 0..jobs.len() as u32 {
            let start = at;
            while reads.get(at).is_some_and(|&(owner, _)| owner == job) {
                at += 1;
            }
            waiters.push(start..at);
        }
        Some(Jobs {
            order,
            jobs,
            first,
            waits,
            waiters,
            waiting: reads.into_iter().map(|(_, job)| job).collect(),
            exports_derived,
        })
    }
}
