//! Token-based portable and target-specialized SIMD abstractions for Zakura.
//!
//! This crate follows the capability-token and composable [`Operation`] design
//! described in Commonware's *"Many Too Many"*:
//!
//! - Algorithms are written once against the portable [`Simd`] trait, using
//!   backend-native register types (`S::U8`, `S::U16`, `S::U32`, `S::U64`,
//!   `S::U128`) and fixed-width 128-bit blocks (`S::U32x4`).
//! - Holding a backend token is compile-time proof that runtime CPU feature
//!   detection has already verified every instruction the backend exposes.
//!   Native constructors check CPU capabilities once at [`dispatch`] time and
//!   return zero-sized `Copy` tokens.
//! - Target-specific instructions live on profile subtraits ([`X86V3C`],
//!   [`X86V4C`], [`Neon`], [`ArmV9`]) over the exact same register types.
//!   Algorithms drop into specialized instructions at leaf boundaries via
//!   [`Operation`] and [`Simd::execute`] without duplicating surrounding
//!   generic logic or spilling registers to memory.
//! - Every profile has a pure-Rust emulated counterpart ([`EmulatedScalar`],
//!   [`EmulatedX86V3`], [`EmulatedX86V3C`], [`EmulatedX86V4C`],
//!   [`EmulatedNeon`], [`EmulatedArmV9`]), so [`check_consistent`] and
//!   [`check_dispatch`] exercise every lane width and specialized branch on any
//!   host machine.

#![no_std]
#![deny(unsafe_code)]
#![deny(rustdoc::broken_intra_doc_links)]
#![warn(missing_docs)]

#[cfg(test)]
extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

mod consistency;
mod dispatch;
pub mod emulated;
pub mod native;
mod traits;
pub mod transpose;

#[cfg(test)]
mod tests;

pub use consistency::{check_consistent, check_dispatch};
pub use dispatch::{dispatch, test_dispatch};
pub use emulated::{
    EmulatedArmV9, EmulatedNeon, EmulatedScalar, EmulatedX86V3, EmulatedX86V3C, EmulatedX86V4C,
};
pub use traits::{ArmV9, Neon, Operation, Simd, X86V3C, X86V4C};
