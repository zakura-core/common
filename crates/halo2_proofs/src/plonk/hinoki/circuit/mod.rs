//! Translate Halo2 circuit assignments into a packed witness and constraints.

pub(super) mod binary_circuit;
pub(super) mod layout;
pub(super) mod relation;
#[cfg(not(hinoki_device))]
pub(super) mod synthesis;
