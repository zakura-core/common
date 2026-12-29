//! Change the assigned notes, tree paths, keys and public values together.
use super::super::{
    FIELD_BYTES, Fp, InputNote, NULLIFIER_ROW, OutputNote, PRIMARY_COLUMN, RecoveryPath,
};
use super::claims::Claim;
use crate::{
    backend::{ff::PrimeField, halo2_proofs::circuit::Value},
    note::{Nullifier, Rho},
};
use alloc::vec::Vec;

/// The notes of `claim` for a prover whose cells say something else. Each output takes the
/// `rho` that the public nullifier at its index gives. Each path starts from the leaf in
/// the cells, given as the commitment and the `rho`, so that the circuit receives the root
/// that it leads to. Returns none if the notes agree with the cells.
pub(in super::super::super) fn follow_cells<const N: usize, const M: usize>(
    claim: impl FnOnce() -> Claim<N, M>,
    instance: &[Vec<Fp>],
    leaves: &[[Fp; 2]; N],
) -> Option<([InputNote; N], [OutputNote; M])> {
    let nullifiers = &instance[PRIMARY_COLUMN][NULLIFIER_ROW..NULLIFIER_ROW + N];
    let claim = claim();
    let leaves = leaves.map(|[cmx, rho]| -> [u8; 2 * FIELD_BYTES] {
        let leaf = [cmx.to_repr(), rho.to_repr()].concat();
        leaf.try_into().expect("two field elements")
    });
    let (mut inputs, mut outputs) = claim.notes;
    let mut same = claim.paths.iter().map(|path| path.leaf).eq(leaves);
    for (output, nullifier) in outputs.iter().zip(nullifiers) {
        output
            .rho
            .map(|rho| same &= rho.to_bytes() == nullifier.to_repr());
    }
    if same {
        return None;
    }
    for (input, leaf) in inputs.iter_mut().zip(leaves) {
        input.path.as_mut().expect("a path").leaf = leaf;
    }
    for (output, nullifier) in outputs.iter_mut().zip(nullifiers) {
        let nullifier = Nullifier::from_bytes(&nullifier.to_repr()).expect("a nullifier");
        output.rho = Value::known(Rho::from_nf_old(nullifier));
    }
    Some((inputs, outputs))
}

/// Moves a path to a position that differs in one bit. A sibling on the left always exists.
pub(super) fn turn(path: &mut RecoveryPath, bit: u32) {
    path.position ^= 1 << bit;
    let sibling = &mut path.siblings[bit as usize];
    *sibling = Some(sibling.unwrap_or_default());
}
