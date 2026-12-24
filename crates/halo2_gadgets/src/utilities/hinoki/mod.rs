//! Hash, integer reduction, and witness utilities for Hinoki circuits.

#[cfg(all(feature = "unstable-hinoki", feature = "std"))]
mod binary_arx;
pub mod blake2b;
pub mod blake3;
pub mod reduction;
pub mod rigidity;
