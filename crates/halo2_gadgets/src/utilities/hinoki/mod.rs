//! Hash, integer reduction, and witness utilities for Hinoki circuits.

#[cfg(all(feature = "unstable-hinoki", feature = "std"))]
mod binary_arx;
pub mod blake2b;
pub mod blake3;
#[cfg(all(feature = "unstable-hinoki", feature = "std"))]
pub mod bound_words;
#[cfg(all(feature = "unstable-hinoki", feature = "std"))]
pub mod chacha20;
#[cfg(all(feature = "unstable-hinoki", feature = "std"))]
pub mod edwards;
#[cfg(all(feature = "unstable-hinoki", feature = "std"))]
pub mod foreign_field;
#[cfg(all(feature = "unstable-hinoki", feature = "std"))]
pub mod hash_to_field;
pub mod reduction;
pub mod rigidity;
