//! Hinoki proves Pallas circuits with a packed bit witness and a BitZ + BEEP opening.
//!
//! The prover checks the compiled relation with sumcheck and opens the packed witness
//! using the BitZ GKR reduction and BEEP. This implementation is experimental
//! and needs a complete soundness and zero-knowledge analysis.

mod binary_field;
mod circuit;
mod fp64_field;
mod instance;
mod lowmem;
mod pcs;
mod proof;
mod transcript;

#[cfg(not(feature = "std"))]
use spin::Lazy as LazyLock;
/// `std`'s lazily built statics, or `spin`'s without `std`.
#[cfg(feature = "std")]
use std::sync::LazyLock;

pub use circuit::binary_circuit::BinaryCircuit;
#[cfg(feature = "std")]
pub use circuit::binary_circuit::{BinaryCircuitBuilder, BinaryWire};
pub use circuit::layout::CellAddress;
#[cfg(feature = "std")]
pub use circuit::synthesis::{CircuitLayout, advice_column_index};
pub use instance::{InstanceShape, InstanceValue};
pub use lowmem::DeviceKey;
#[cfg(feature = "device-prover")]
pub use lowmem::{Device, DeviceAdvice};
pub use proof::{HinokiKey, HinokiProof, OpeningProfile};
