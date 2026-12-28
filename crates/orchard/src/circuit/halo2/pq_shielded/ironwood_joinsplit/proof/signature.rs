//! Binary gates of a payment's authorization.
//!
//! They hash a private Bonsai public key `pk` to `qk`, and check a private signature of `pk`
//! over `SigHash`. The field circuit gets `qk`, and requires that the signature passes.

use alloc::vec::Vec;

use crate::backend::halo2_gadgets::utilities::hinoki::{
    blake2b::binary::message_bits, blake2b::binary::temporary::hash as blake2b,
};
use hinoki::{BinaryCircuitBuilder, BinaryWire, CellAddress};

use super::{
    super::{FIELD_BYTES, SIGHASH_BYTES, SIGHASH_WORD_BYTES, WORD_BITS, bonsai_payment::CELLS},
    binary::bonsai_lite::{self, witness::pack},
    payment::BonsaiAuthorization,
};
use crate::hardware_wallet::{
    BONSAI_QK_PERSONALIZATION, CONTEXT, PUBLIC_KEY_BYTES, SIGNATURE_BYTES,
};

const BYTE_BITS: usize = u8::BITS as usize;

/// Allocate the wires of `count` input bytes.
fn input_bytes(
    circuit: &mut BinaryCircuitBuilder,
    count: usize,
) -> Result<Vec<BinaryWire>, &'static str> {
    (0..count * BYTE_BITS).map(|_| circuit.input()).collect()
}

/// The cells that [`add`] binds, each with the width of its binding.
pub(super) fn bindings(cells: &[CellAddress; CELLS]) -> impl Iterator<Item = (CellAddress, usize)> {
    let qk = FIELD_BYTES * BYTE_BITS / WORD_BITS;
    let sighash = SIGHASH_BYTES / SIGHASH_WORD_BYTES;
    let widths = core::iter::repeat_n(WORD_BITS, qk)
        .chain(core::iter::repeat_n(
            SIGHASH_WORD_BYTES * BYTE_BITS,
            sighash,
        ))
        .chain([1]);
    cells.iter().copied().zip(widths)
}

/// Add the gates, bound to the cells of
/// [`bonsai_payment::REGION`](super::super::bonsai_payment::REGION) in their order.
/// [`witness`] encodes the inputs in the order that this allocates them.
pub(super) fn add(
    circuit: &mut BinaryCircuitBuilder,
    cells: &[CellAddress; CELLS],
) -> Result<(), &'static str> {
    let mut cells = cells.iter().copied();
    // A prover could give an unbound cell and its gates different values, so each word must
    // have its cell, and the other way around.
    let mut bind = |circuit: &mut BinaryCircuitBuilder, wires: &[BinaryWire], bits: usize| {
        wires.chunks_exact(bits).try_for_each(|wires| {
            let cell = cells.next().ok_or("no cell for the signature check")?;
            circuit.bind(cell, wires)
        })
    };
    circuit.projection_boundary();

    // The signature check takes the same wires of `pk` that give `qk`.
    let public_key = input_bytes(circuit, PUBLIC_KEY_BYTES)?;
    let digest = blake2b(circuit, BONSAI_QK_PERSONALIZATION, &public_key)?;
    let qk = digest
        .into_iter()
        .take(FIELD_BYTES * BYTE_BITS)
        .map(|bit| circuit.assign(bit, None))
        .collect::<Result<Vec<_>, _>>()?;
    bind(circuit, &qk, WORD_BITS)?;

    let sighash = input_bytes(circuit, SIGHASH_BYTES)?;
    bind(circuit, &sighash, SIGHASH_WORD_BYTES * BYTE_BITS)?;
    let signature = input_bytes(circuit, SIGNATURE_BYTES)?;
    let rejected = bonsai_lite::signature(circuit, CONTEXT, &sighash, &public_key, &signature);
    bind(circuit, &[rejected], 1)?;
    match cells.next() {
        Some(_) => Err("unbound cell of the signature check"),
        None => Ok(()),
    }
}

/// Encode the inputs of [`add`] for a signature over the public `sighash`.
pub(super) fn witness(
    authorization: &BonsaiAuthorization,
    sighash: &[u8; SIGHASH_BYTES],
) -> Vec<bool> {
    let BonsaiAuthorization {
        public_key,
        signature,
    } = authorization;
    message_bits(public_key)
        .chain(message_bits(sighash))
        .chain(message_bits(&pack(CONTEXT, sighash, public_key, signature)))
        .collect()
}
