//! Block-based evaluation of the binary circuit and its projection.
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
mod witness_batches;

pub(crate) use aligned::batch::ProjectionInput;
#[cfg(feature = "parallel-projection")]
pub(super) use aligned::parallel::Tail;
pub(crate) use aligned::slots::{BytePatterns, SlotOrder};
pub(crate) use aligned::{RegionWeights, TemporaryWeights};
#[cfg(feature = "multicore")]
pub(crate) use blocks::{PendingBits, PendingOperands};
pub(crate) use blocks::{ProductRuns, RunCursor};
pub(super) use blocks::{step_header, without_factors};
#[cfg(test)]
pub(super) use compile::WITHOUT_PARTS;
pub(super) use compile::{Compiler, locate_near, without_parts};
pub use compile::{is_off_the_pool, off_the_pool};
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
    witness_batches: OnceLock<Option<witness_batches::Schedule>>,
    // Where the gates of the products are, for the prover's gate sumcheck.
    product_runs: OnceLock<Option<blocks::ProductRuns>>,
    // The blocks as the jobs that evaluate them on all workers.
    #[cfg(feature = "multicore")]
    witness_jobs: OnceLock<Option<witness_batches::Jobs>>,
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
    pub(super) imports: Vec<Import>,
    shape: Arc<blocks::Shape>,
    gates: Program,
    definitions: Program,
    hidden_start: usize,
    hidden_len: usize,
    layered: Arc<[u32]>,
}

/// A block and a local register of it, as a block keeps what it imports.
///
/// Both fit: a register is an operand of a step, which is 32 bits or fewer,
/// and the builder refuses a circuit of more blocks than 32 bits count.
pub(super) type Import = (u32, u32);

/// A block and a local register of it as an [`Import`].
#[inline]
pub(super) fn import((owner, register): (usize, usize)) -> Import {
    (owner as u32, register as u32)
}

// Repeated hash blocks share whole sequences of checked instruction pages.
// Addresses and imports are still specific to each occurrence.
type Program = Arc<[Arc<[u32]>]>;

impl Plan {
    /// The blocks with all that they hold, to compare two plans by.
    #[cfg(test)]
    pub(super) fn blocks_as_text(&self) -> alloc::string::String {
        alloc::format!("{:?}", self.blocks)
    }

    // In reverse projection, a weight sent to a block that is not earlier
    // would arrive after that block has finished. The compiler only creates
    // backward imports. Check this once, while the circuit is built.
    fn new(blocks: Vec<Block>, end: Boundary) -> Self {
        assert!(u32::try_from(blocks.len()).is_ok(), "too many blocks");
        for (source, block) in blocks.iter().enumerate() {
            for &(owner, _) in &block.imports {
                assert!(
                    (owner as usize) < source,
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
            witness_batches: Default::default(),
            product_runs: Default::default(),
            #[cfg(feature = "multicore")]
            witness_jobs: Default::default(),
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

/// Transpose a square matrix of bits with a row in the low bits of each
/// word: a power of two of rows, at most a word's bits. Swaps the
/// off-diagonal blocks of every square of twice the size, from the halves
/// of the matrix down to single bits.
fn transpose(rows: &mut [u64]) {
    const WORD_BITS: usize = u64::BITS as usize;
    let side = rows.len();
    debug_assert!(side.is_power_of_two() && side <= WORD_BITS);
    let mut half = side / 2;
    // The low `half` bits of every `2 * half`.
    let mut mask = u64::MAX >> (WORD_BITS - side) >> half;
    while half != 0 {
        for low in (0..side).filter(|row| row & half == 0) {
            let swap = (rows[low] >> half ^ rows[low + half]) & mask;
            rows[low + half] ^= swap;
            rows[low] ^= swap << half;
        }
        half /= 2;
        mask ^= mask << half;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn block(slots: Range<usize>, derived: Range<usize>, imports: Vec<(usize, usize)>) -> Block {
        let imports = imports.into_iter().map(import).collect();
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
