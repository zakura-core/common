//! Hinoki proves Pallas circuits with a packed bit witness and a BitZ + BEEP opening.
//!
//! The prover checks the compiled relation with sumcheck and opens the packed witness
//! using the BitZ GKR reduction and BEEP. This implementation is experimental
//! and needs a complete soundness and zero-knowledge analysis.
//!
//! On x86-64, binary field multiplication uses PCLMULQDQ when the build
//! target guarantees it (e.g. `-C target-feature=+pclmulqdq` or a compatible
//! `target-cpu`). On little-endian AArch64 targets with `aes` (PMULL), batch
//! binary field kernels are selected automatically, including in `no_std`
//! builds. Other targets use portable multiplication.
//!
//! Without the default `std` feature the crate builds on `core` and `alloc` with
//! only the low-memory prover, which `device-prover` enables.
//!
//! The `experimental-field` feature requires `std`. Hinoki selects x86-64
//! batch kernels at compile time. PCLMULQDQ enables 128-bit batches.
//! Targets with PCLMULQDQ, AVX2 and VPCLMULQDQ also use 256-bit batches.
//! Targets without PCLMULQDQ use scalar arithmetic.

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

// These observation points are removed before type checking without the feature.
macro_rules! record_fingerprint {
    ($($record:tt)*) => {
        #[cfg(feature = "verifier-fingerprint")]
        {
            $($record)*
        }
    };
}

mod binary_field;
#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_feature = "aes",
    target_endian = "little"
))]
mod binary_field_aarch64;
#[cfg(all(
    target_arch = "x86_64",
    target_endian = "little",
    feature = "experimental-field"
))]
mod binary_field_x86;
mod circuit;
mod digest_input;
#[cfg(feature = "verifier-fingerprint")]
pub mod fingerprint;
mod fp64_field;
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
pub use circuit::binary_circuit::{
    AlignedProjection, BinaryCircuitBuilder, BinaryWire, InputBits,
    projection::{is_off_the_pool, off_the_pool},
    repeated_blocks::{BlockBody, PrebuiltBlock, PrebuiltBlocks},
};
pub use circuit::layout::CellAddress;
#[cfg(feature = "test-check")]
pub mod testing;
#[cfg(feature = "std")]
pub use circuit::synthesis::{CircuitLayout, advice_column_index};
pub use instance::{InstanceShape, InstanceValue};
pub use lowmem::DeviceKey;
#[cfg(feature = "device-prover")]
pub use lowmem::{Device, DeviceAdvice};
pub use proof::{HinokiKey, HinokiProof, OpeningProfile};
#[cfg(feature = "std")]
pub use proof::{HinokiVerifier, KeygenOptions};

#[cfg(feature = "hinoki-trace")]
pub mod trace;
