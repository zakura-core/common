//! Hinoki proves Pallas circuits with a packed bit witness and a BitZ + BEEP opening.
//!
//! The prover checks the compiled relation with sumcheck and opens the packed witness
//! using the BitZ GKR reduction and BEEP. This implementation is experimental
//! and needs a complete soundness and zero-knowledge analysis.
//!
//! The build target selects the CPU kernels by default. On x86-64,
//! PCLMULQDQ enables carry-less multiplication and 128-bit batches.
//! Adding AVX2 and VPCLMULQDQ enables 256-bit batches. On little-endian
//! AArch64, NEON enables hash batches and `aes` enables PMULL field
//! kernels, including in `no_std` builds.
//!
//! Without the default `std` feature the crate builds on `core` and `alloc` with
//! only the low-memory prover, which `device-prover` enables.
//!
//! The `portable` Cargo feature selects the portable Hinoki and Pasta
//! backends, including the Rust fallback for firmware arithmetic. It takes
//! precedence over other Cargo features. Rust's target controls which
//! instructions the compiler can emit in those backends.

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
#[cfg(hinoki_aarch64_pmull)]
mod binary_field_aarch64;
#[cfg(hinoki_x86_pclmul)]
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

#[test]
fn backend_selection_matches_target() {
    let accelerated = !cfg!(feature = "portable");
    let aarch64_neon = accelerated
        && cfg!(all(
            target_arch = "aarch64",
            target_endian = "little",
            target_feature = "neon"
        ));
    let aarch64_pmull = aarch64_neon && cfg!(target_feature = "aes");
    let x86 = accelerated && cfg!(target_arch = "x86_64");
    let pclmul = x86 && cfg!(target_feature = "pclmulqdq");
    let avx2 = x86 && cfg!(all(feature = "std", target_feature = "avx2"));
    let x86_hash_batches = avx2 || (x86 && cfg!(feature = "merkle-batches"));

    assert_eq!(cfg!(hinoki_aarch64_neon), aarch64_neon);
    assert_eq!(cfg!(hinoki_aarch64_pmull), aarch64_pmull);
    assert_eq!(cfg!(hinoki_x86_pclmul), pclmul);
    assert_eq!(cfg!(hinoki_x86_avx2), avx2);
    assert_eq!(cfg!(hinoki_x86_hash_batches), x86_hash_batches);
    assert_eq!(
        cfg!(hinoki_arm_firmware),
        accelerated && cfg!(all(target_arch = "arm", not(feature = "std")))
    );
    assert_eq!(binary_field::opt_f_enabled(), aarch64_pmull || pclmul);
}
