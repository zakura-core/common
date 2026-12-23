//! Hinoki proves Pallas circuits with a packed bit witness and a BitZ + BEEP opening.
//!
//! The prover checks the compiled relation with sumcheck and opens the packed witness
//! using the BitZ GKR reduction and BEEP. This implementation is experimental
//! and needs a complete soundness and zero-knowledge analysis.

#![deny(missing_debug_implementations)]
#![deny(missing_docs)]
#![deny(rustdoc::broken_intra_doc_links)]
#![deny(unsafe_code)]

extern crate alloc;

mod binary_field;
mod circuit;
mod fp64_field;
mod instance;
mod lowmem;
mod multicore;
mod pcs;
mod proof;
mod suite;
mod transcript;

pub use circuit::binary_circuit::{
    AlignedProjection, BinaryCircuit, BinaryCircuitBuilder, BinaryWire,
};
pub use circuit::layout::CellAddress;
pub use circuit::synthesis::{CircuitLayout, advice_column_index};
pub use instance::{InstanceShape, InstanceValue};
pub use lowmem::DeviceKey;
pub use proof::{HinokiKey, HinokiProof, HinokiVerifier, OpeningProfile};
