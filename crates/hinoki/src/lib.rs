//! Hinoki proves Pallas circuits with a packed bit witness and a BitZ + BEEP opening.
//!
//! The prover checks the compiled relation with sumcheck and opens the packed witness
//! using the BitZ GKR reduction and BEEP. This implementation is experimental
//! and needs a complete soundness and zero-knowledge analysis.
//!
//! # CPU targets
//!
//! Wallets can use their usual proving feature. With `std`, Hinoki selects
//! batches from the build target, including when cross-compiling.
//!
//! - Generic x86-64 builds use portable field multiplication. PCLMULQDQ
//!   enables 128-bit batches. AVX2 enables Merkle and BLAKE2Xs batches.
//!   Targets with all three of PCLMULQDQ, AVX2 and VPCLMULQDQ also use
//!   256-bit field batches.
//! - Little-endian ARM64 targets with NEON batch Merkle and BLAKE2Xs hashes.
//!   Rust's `aes` target feature enables PMULL multiplication.
//!
//! Release builders should enable only instructions every supported CPU
//! provides. For example, use `-C target-feature=+avx2,+pclmulqdq` for an
//! x86-64 release that requires both. `-C target-cpu=native` targets the
//! build machine and can make a release incompatible with other CPUs.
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
#[cfg(all(target_arch = "x86_64", target_endian = "little", feature = "std"))]
mod binary_field_x86;
mod circuit;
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
    AlignedProjection, BinaryCircuitBuilder, BinaryWire,
    repeated_blocks::{BlockBody, PrebuiltBlock, PrebuiltBlocks},
};
pub use circuit::layout::CellAddress;
#[cfg(feature = "std")]
pub use circuit::synthesis::{CircuitLayout, advice_column_index};
pub use instance::{InstanceShape, InstanceValue};
pub use lowmem::DeviceKey;
#[cfg(feature = "device-prover")]
pub use lowmem::{Device, DeviceAdvice};
pub use proof::{HinokiKey, HinokiProof, OpeningProfile};
#[cfg(feature = "std")]
pub use proof::{HinokiVerifier, KeygenOptions};
