//! Optional reverse evaluation of the binary projection.
//!
//! Each block numbers its constant, witness slots, derived forms and imports
//! in that order. Only the builder can create block boundaries. Every import
//! targets an earlier block, so one reverse pass suffices. Keep the plan local
//! to the circuit: no proof or key bytes are parsed as instructions.

mod compile;
mod execute;
mod schedule;

pub(in crate::plonk::hinoki) use execute::ProjectedSlots;

use std::{
    ops::Range,
    sync::{Arc, OnceLock},
};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Boundary {
    bits: usize,
    gates: usize,
    derived: usize,
    products: usize,
}

#[derive(Debug)]
pub(in crate::plonk::hinoki) struct Plan {
    blocks: Vec<Block>,
    // Only circuit metadata is shared. Each proof owns all field elements.
    schedules: [OnceLock<schedule::Schedule>; MAX_BATCH],
    incoming: OnceLock<Vec<Incoming>>,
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

#[derive(Debug)]
struct Block {
    slots: Range<usize>,
    derived: Range<usize>,
    gate: usize,
    product: usize,
    // Each entry names the block and local register receiving this weight.
    imports: Vec<(usize, usize)>,
    gates: Vec<Arc<[u32]>>,
    definitions: Vec<Arc<[u32]>>,
}

const PRODUCT: u32 = 1 << 31;
