//! Binary gates of a payment's authorization.
//!
//! They hash a private Bonsai public key `pk` to `qk`, and check a private signature of `pk`
//! over `SigHash` and a private range, which has to have every input of the statement. The
//! field circuit gets `qk`, and requires that the signature and the range pass unless `sk`
//! authorizes the payment.

use alloc::vec::Vec;

use crate::backend::halo2_gadgets::utilities::hinoki::{
    blake2b::binary::message_bits, blake2b::binary::temporary::hash as blake2b,
};
use hinoki::{BinaryCircuitBuilder, BinaryWire, CellAddress};

use super::{
    super::{
        super::gadget::wires::{add as sum, constants},
        FIELD_BYTES, SIGHASH_BYTES, SIGHASH_WORD_BYTES, WORD_BITS,
        bonsai_payment::CELLS,
    },
    binary::bonsai_lite::{self, witness::pack},
    payment::BonsaiAuthorization,
};
use crate::hardware_wallet::{
    BONSAI_QK_PERSONALIZATION, CONTEXT, PUBLIC_KEY_BYTES, SIGNATURE_BYTES, payment_message,
};

const BYTE_BITS: usize = u8::BITS as usize;
/// The byte length of the position of an input.
const POSITION_BYTES: usize = size_of::<u16>();

/// Allocate the wires of `count` input bytes.
fn input_bytes(
    circuit: &mut BinaryCircuitBuilder,
    count: usize,
) -> Result<Vec<BinaryWire>, &'static str> {
    // The length is known, so the wires are written once.
    let mut wires = Vec::with_capacity(count * BYTE_BITS);
    for _ in 0..count * BYTE_BITS {
        wires.push(circuit.input()?);
    }
    Ok(wires)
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
        .chain([POSITION_BYTES * BYTE_BITS, 1, 1]);
    cells.iter().copied().zip(widths)
}

/// Whether the integer of `left` is more than that of `right`, which has as many bits.
fn exceeds(
    circuit: &mut BinaryCircuitBuilder,
    left: &[BinaryWire],
    right: &[BinaryWire],
) -> Result<BinaryWire, &'static str> {
    let complement = (right.iter())
        .map(|bit| bit.clone().xor(&BinaryWire::constant(true)))
        .collect::<Result<Vec<_>, _>>()?;
    // `left - right - 1`, plus a power of two that carries unless this is negative.
    let mut total = sum(circuit, left, &complement)?;
    total.pop().ok_or("a sum has a carry")
}

/// Add the gates of a statement with `notes` inputs, bound to the cells of
/// [`bonsai_payment::REGION`](super::super::bonsai_payment::REGION) in their order.
/// [`witness`] encodes the inputs in the order that this allocates them.
pub(super) fn add(
    circuit: &mut BinaryCircuitBuilder,
    cells: &[CellAddress; CELLS],
    notes: u16,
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
    let first = input_bytes(circuit, POSITION_BYTES)?;
    bind(circuit, &first, POSITION_BYTES * BYTE_BITS)?;
    let by_sk = circuit.input()?;
    bind(circuit, core::slice::from_ref(&by_sk), 1)?;

    // The signed range has to have the positions `first..first + notes`.
    let range = input_bytes(circuit, 2 * POSITION_BYTES)?;
    let (start, end) = range.split_at(POSITION_BYTES * BYTE_BITS);
    let starts_late = exceeds(circuit, start, &first)?;
    // One bit longer than a position, so it doesn't wrap.
    let next = sum(circuit, &first, &constants(&notes.to_le_bytes()))?;
    let end = [end, &[BinaryWire::constant(false)]].concat();
    let ends_early = exceeds(circuit, &next, &end)?;

    // The check makes the wires of the signature where it reads them.
    let signature = circuit.input_bits(SIGNATURE_BYTES * BYTE_BITS)?;
    // The bytes of [`payment_message`].
    let message = [sighash, range].concat();
    let mut rejected = bonsai_lite::signature(circuit, CONTEXT, &message, &public_key, signature);
    for outside in [starts_late, ends_early] {
        let differ = circuit.xor(&rejected, &outside)?;
        rejected = circuit.assign(differ, Some([rejected, outside]))?;
    }
    // A payment that `sk` authorizes needs no signature.
    let needed = by_sk.xor(&BinaryWire::constant(true))?;
    let unauthorized = circuit.and(&rejected, &needed)?;
    bind(circuit, &[unauthorized], 1)?;
    match cells.next() {
        Some(_) => Err("unbound cell of the signature check"),
        None => Ok(()),
    }
}

/// Encode the inputs of [`add`] for a signature over the public `sighash`, in a statement
/// whose first input is input `first` of the transaction. If `by_sk` is set, `sk` authorizes
/// it and the signature may fail.
pub(super) fn witness(
    authorization: &BonsaiAuthorization,
    by_sk: bool,
    sighash: &[u8; SIGHASH_BYTES],
    first: u16,
) -> Vec<bool> {
    let BonsaiAuthorization {
        public_key,
        inputs,
        signature,
    } = authorization;
    let message = payment_message(sighash, inputs);
    message_bits(public_key)
        .chain(message_bits(sighash))
        .chain(message_bits(&first.to_le_bytes()))
        .chain([by_sk])
        .chain(message_bits(&message[SIGHASH_BYTES..]))
        .chain(message_bits(&pack(
            CONTEXT, &message, public_key, signature,
        )))
        .collect()
}
