//! Optional reverse evaluation of the binary projection.
//!
//! Each block numbers its constant, witness slots, derived forms and imports
//! in that order. Only the builder can create block boundaries. Every import
//! targets an earlier block, so one reverse pass suffices. Keep the plan local
//! to the circuit: no proof or key bytes are parsed as instructions.

mod aligned;
mod blocks;
mod compile;
mod execute;
mod schedule;

#[cfg(feature = "parallel-projection")]
pub(super) use aligned::parallel::Tail;
pub(crate) use aligned::slots::SlotOrder;
pub(super) use compile::{Compiler, locate};
pub(crate) use execute::ProjectedSlots;

use std::{
    ops::Range,
    sync::{Arc, OnceLock},
};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Boundary {
    pub(super) bits: usize,
    pub(super) gates: usize,
    pub(super) derived: usize,
    pub(super) products: usize,
}

impl Boundary {
    /// The end of a block that starts here and is as large as the one
    /// between `from` and `to`.
    pub(super) fn after(self, [from, to]: [Self; 2]) -> Self {
        Self {
            bits: self.bits + (to.bits - from.bits),
            gates: self.gates + (to.gates - from.gates),
            derived: self.derived + (to.derived - from.derived),
            products: self.products + (to.products - from.products),
        }
    }
}

/// The circuit as blocks, with the counts of what they hold.
#[derive(Debug)]
pub(crate) struct Plan {
    // Whether the key digest holds the blocks in place of every gate. See
    // `BinaryCircuitBuilder::with_block_digest`.
    pub(super) block_digest: bool,
    blocks: Vec<Block>,
    pub(super) gates: usize,
    pub(super) products: usize,
    pub(super) derived: usize,
    pub(super) temporaries: usize,
    alignment: Option<aligned::Layout>,
    // Only circuit metadata is shared. Each proof owns all field elements.
    schedules: [OnceLock<schedule::Schedule>; MAX_BATCH],
    incoming: OnceLock<Vec<Incoming>>,
    // Each block's shape as a program that evaluates it a word at a time.
    words: OnceLock<Vec<Option<Arc<blocks::Words>>>>,
}

const MAX_BATCH: usize = 8;

#[derive(Debug, Default)]
struct Incoming {
    derived: Vec<Contribution>,
    slots: Vec<Contribution>,
}

#[derive(Debug)]
struct Contribution {
    source: usize,
    index: usize,
    register: usize,
}

#[derive(Clone, Debug)]
pub(super) struct Block {
    pub(super) slots: Range<usize>,
    derived: Range<usize>,
    gate: usize,
    product: usize,
    // Each entry names the block and local register receiving this weight.
    pub(super) imports: Vec<(usize, usize)>,
    shape: Arc<blocks::Shape>,
    gates: Program,
    definitions: Program,
    hidden_start: usize,
    hidden_len: usize,
    layered: Arc<[u32]>,
}

impl Block {
    /// About how many bytes the block's shape and programs hold.
    #[cfg(feature = "std")]
    pub(super) fn bytes(&self) -> usize {
        let pages =
            |program: &Program| -> usize { program.iter().map(|page| 4 * page.len()).sum() };
        pages(&self.gates) + pages(&self.definitions) + 4 * self.layered.len() + self.shape.size()
    }
}

// Repeated hash blocks share whole sequences of checked instruction pages.
// Addresses and imports are still specific to each occurrence.
type Program = Arc<[Arc<[u32]>]>;

impl Plan {
    // Both evaluators run blocks in reverse, so a weight sent to a block
    // that is not earlier would arrive after that block has finished and be
    // lost. The compiler only creates backward imports; refuse any other
    // plan once here, while the circuit is built, instead of on each proof.
    fn new(blocks: Vec<Block>, end: Boundary) -> Self {
        for (source, block) in blocks.iter().enumerate() {
            for &(owner, _) in &block.imports {
                assert!(
                    owner < source,
                    "projection block {source} imports from block {owner}, which is not earlier"
                );
            }
        }
        let temporaries = blocks.iter().map(|block| block.hidden_len).sum();
        Self {
            block_digest: false,
            blocks,
            gates: end.gates,
            products: end.products,
            derived: end.derived,
            temporaries,
            alignment: None,
            schedules: Default::default(),
            incoming: Default::default(),
            words: Default::default(),
        }
    }
}

// Register zero holds the constant. Gate outputs are in 1..PRODUCT, so
// the first word of a gate instruction distinguishes three encodings:
//   output           ordinary gate (PRODUCT on the linear length marks a product)
//   PRODUCT | output single compact gate (four words)
//   PRODUCT          carry run (six words)
const PRODUCT: u32 = 1 << 31;
// Definition pages contain only XORs. The same high bit on a definition
// length marks a run of shifted definitions instead of a product.
const RUN: u32 = 1 << 31;

// Each run stores the output, two other registers and which input
// reads the preceding output. The sum's side fixes its product weight.
const LEFT_SUM: u32 = 0;
const LEFT_FEEDBACK: u32 = 1;
const RIGHT_FEEDBACK: u32 = 2;
const COMPACT_FEEDBACK: u32 = 3;

#[cfg(test)]
mod tests {
    use super::*;

    fn block(slots: Range<usize>, derived: Range<usize>, imports: Vec<(usize, usize)>) -> Block {
        Block {
            slots,
            derived,
            gate: 0,
            product: 0,
            imports,
            gates: Arc::from([]),
            definitions: Arc::from([]),
            hidden_start: 0,
            hidden_len: 0,
            layered: Arc::from([]),
            shape: Default::default(),
        }
    }

    fn plan(blocks: Vec<Block>) -> Plan {
        Plan::new(blocks, Boundary::default())
    }

    #[test]
    fn accepts_backward_imports() {
        let plan = plan(vec![
            block(0..1, 0..1, vec![]),
            block(1..2, 1..2, vec![(0, 2)]),
        ]);
        for width in [1, 2] {
            assert_eq!(plan.schedule(width).batches, [[1], [0]]);
        }
    }

    #[test]
    #[should_panic(expected = "which is not earlier")]
    fn refuses_an_import_from_a_later_block() {
        plan(vec![
            block(0..1, 0..1, vec![(1, 2)]),
            block(1..2, 1..2, vec![]),
        ]);
    }

    #[test]
    #[should_panic(expected = "which is not earlier")]
    fn refuses_an_import_from_the_same_block() {
        plan(vec![block(0..1, 0..1, vec![(0, 2)])]);
    }

    // `Plan::new` refuses such plans, so build this one directly to reach
    // the schedule's own check.
    #[test]
    #[should_panic(expected = "projection schedule left blocks out")]
    fn schedule_refuses_to_drop_blocks() {
        let plan = Plan {
            blocks: vec![
                block(0..1, 0..1, vec![(1, 2)]),
                block(1..2, 1..2, vec![(0, 2)]),
            ],
            ..plan(vec![])
        };
        plan.schedule(1);
    }
}
