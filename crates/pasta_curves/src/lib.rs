//! Implementation of the Pallas / Vesta curve cycle.
//!
//! # Timing
//!
//! This crate does not guarantee constant-time field or curve arithmetic.
//! In particular, curve addition and batch normalization branch on identity
//! and exceptional cases, and field inversion is variable-time. Scalar
//! multiplication uses these curve operations internally. Callers whose
//! threat model requires secret-independent execution must use a separately
//! audited constant-time implementation.

#![no_std]
#![cfg_attr(docsrs, feature(doc_cfg))]
#![allow(unknown_lints)]
#![allow(clippy::op_ref, clippy::same_item_push, clippy::upper_case_acronyms)]
#![deny(rustdoc::broken_intra_doc_links)]
#![deny(missing_debug_implementations)]
#![deny(missing_docs)]
#![deny(unsafe_code)]

#[cfg(feature = "alloc")]
extern crate alloc;

// `multicore` builds run on Rayon, so `std` is present; the GLV MSM keeps
// per-thread scratch buffers in a `thread_local!`.
#[cfg(any(test, feature = "multicore"))]
#[cfg_attr(test, macro_use)]
extern crate std;

#[macro_use]
mod macros;
mod curves;
mod fields;
#[cfg(feature = "sqrt-table")]
mod once;
#[cfg(pasta_curves_x86_64_runtime)]
mod x86_64_runtime;

pub mod arithmetic;
#[cfg(feature = "deferred")]
#[cfg_attr(docsrs, doc(cfg(feature = "deferred")))]
pub mod deferred;
pub mod pallas;
pub mod vesta;

#[cfg(feature = "glv")]
#[cfg_attr(docsrs, doc(cfg(feature = "glv")))]
pub mod glv;

#[cfg(feature = "alloc")]
mod hashtocurve;

#[cfg(feature = "serde")]
mod serde_impl;

pub use curves::*;
pub use fields::*;

pub extern crate group;

/// Reports whether Pasta field operations use x86-64 assembly.
///
/// With `x86_64-runtime` a generic build caches the CPU check on first use.
/// Calling this at startup is optional. Forced assembly (`x86_64-asm`) and
/// compiler-selected BMI2+ADX bypass detection and require a compatible CPU.
/// `portable` overrides both for field assembly. This does not report AVX2.
#[cfg(feature = "x86_64-runtime")]
#[inline]
pub fn x86_64_asm_enabled() -> bool {
    #[cfg(pasta_curves_x86_64_runtime)]
    {
        x86_64_runtime::available()
    }
    #[cfg(not(pasta_curves_x86_64_runtime))]
    {
        cfg!(pasta_curves_x86_64_asm)
    }
}

#[cfg(feature = "alloc")]
#[test]
fn test_endo_consistency() {
    use crate::arithmetic::CurveExt;
    use group::{Group, ff::WithSmallOrderMulGroup};

    let a = pallas::Point::generator();
    assert_eq!(a * pallas::Scalar::ZETA, a.endo());
    let a = vesta::Point::generator();
    assert_eq!(a * vesta::Scalar::ZETA, a.endo());
}
