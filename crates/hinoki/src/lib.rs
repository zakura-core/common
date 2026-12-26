//! Hinoki proves Pallas circuits with a packed bit witness and a BitZ + BEEP opening.
//!
//! The prover checks the compiled relation with sumcheck and opens the packed witness
//! using the BitZ GKR reduction and BEEP. This implementation is experimental
//! and needs a complete soundness and zero-knowledge analysis.
//!
//! On x86-64, enable `runtime-pclmul` to let a generic build use PCLMULQDQ
//! when the CPU supports it. Other x86-64 CPUs use portable multiplication.
//! Builds that target `+pclmulqdq` use the instruction directly.
//! Runtime detection requires `std`.
//!
//! Enable `experimental-field` for batched field arithmetic and runtime CPU detection.
//! Enable `experimental-hash` to speed up BLAKE2s transcript hashing and
//! batch Merkle hashes and BLAKE2Xs output. The prover selects its nonce
//! search independently of this feature.
//! Enable `experimental-circuit` for circuit storage and scheduling changes.
//! The default feature set leaves all three experiments off.
//! The three experiments enable `std`.
//!
//! Without the default `std` feature the crate builds on `core` and `alloc` with
//! only the low-memory prover, which `device-prover` enables.

#![cfg_attr(not(feature = "std"), no_std)]
#![deny(missing_debug_implementations)]
#![deny(missing_docs)]
#![deny(rustdoc::broken_intra_doc_links)]
#![deny(unsafe_code)]
// Without `std` only the device prover is built, so code it shares with key
// generation is partly dead there. `std` builds keep these lints.
#![cfg_attr(
    not(feature = "std"),
    allow(dead_code, unused_imports, unused_variables)
)]

extern crate alloc;

#[cfg(not(any(feature = "std", feature = "device-prover")))]
compile_error!("Without `std` this crate proves on a device: enable `device-prover`.");

mod binary_field;
#[cfg(all(
    target_arch = "x86_64",
    target_endian = "little",
    feature = "experimental-field"
))]
mod binary_field_x86;
mod circuit;
mod fp64_field;
mod hash_opt;
mod instance;
mod lowmem;
mod multicore;
mod pcs;
mod proof;
mod suite;
mod transcript;

#[cfg(not(feature = "std"))]
use spin::Lazy as LazyLock;
/// `std`'s lazily built statics, or `spin`'s without `std`.
#[cfg(feature = "std")]
use std::sync::LazyLock;

pub use circuit::binary_circuit::BinaryCircuit;
#[cfg(feature = "std")]
pub use circuit::binary_circuit::{AlignedProjection, BinaryCircuitBuilder, BinaryWire};
pub use circuit::layout::CellAddress;
#[cfg(feature = "std")]
pub use circuit::synthesis::{CircuitLayout, advice_column_index};
pub use instance::{InstanceShape, InstanceValue};
pub use lowmem::DeviceKey;
#[cfg(feature = "device-prover")]
pub use lowmem::{Device, DeviceAdvice};
#[cfg(feature = "std")]
pub use proof::HinokiVerifier;
pub use proof::{HinokiKey, HinokiProof, OpeningProfile};
