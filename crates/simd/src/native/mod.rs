//! Hardware-accelerated native SIMD backends.
//!
//! All `unsafe` code in `zakura-simd` is isolated within this module. Every
//! native token has a private field and can only be constructed after runtime
//! (or compile-time, under `no_std`) CPU feature detection verifies that the
//! target supports the backend's complete instruction bundle.

#![allow(unsafe_code, unsafe_op_in_unsafe_fn)]

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
mod aarch64;
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
mod x86_64;

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
pub use aarch64::{NativeArmV9, NativeNeon, NativeNeonSha3};

#[cfg(all(
    test,
    feature = "std",
    target_arch = "aarch64",
    target_feature = "neon"
))]
pub(crate) use aarch64::test_hw_sha3_sha512_ops;

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
pub use x86_64::{NativeX86V3, NativeX86V3C, NativeX86V4C};
