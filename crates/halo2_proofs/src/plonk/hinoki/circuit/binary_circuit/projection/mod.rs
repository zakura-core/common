//! Optional reverse evaluation of the binary projection.
//!
//! Each block numbers its constant, witness slots, derived forms and imports
//! in that order. Only the builder can create block boundaries. Every import
//! targets an earlier block, so one reverse pass suffices. Keep the plan local
//! to the circuit: no proof or key bytes are parsed as instructions.

mod compile;
mod execute;

pub(in crate::plonk::hinoki) use execute::ProjectedSlots;

use std::{ops::Range, sync::Arc};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Boundary {
    bits: usize,
    gates: usize,
    derived: usize,
    products: usize,
}

#[derive(Debug)]
pub(in crate::plonk::hinoki) struct Plan(Vec<Block>);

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
