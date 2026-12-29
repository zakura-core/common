//! Changes to keys and public inputs shared by payment and key switch tests.
use super::generators::joinsplit::Edit;
use crate::{
    backend::{ff::Field, pasta_curves::pallas::Base as Fp},
    keys::FullViewingKey,
    pq_shielded::ironwood_joinsplit::FIELD_BYTES,
};
use alloc::vec::Vec;
/// `fvk` with one part, `ak`, `nk` or `rivk_ext`, of another wallet.
pub(in crate::pq_shielded) fn mixed_key(
    fvk: &FullViewingKey,
    other: &FullViewingKey,
    part: usize,
) -> FullViewingKey {
    let mut keys = fvk.to_bytes();
    let part = part * FIELD_BYTES..(part + 1) * FIELD_BYTES;
    keys[part.clone()].copy_from_slice(&other.to_bytes()[part]);
    FullViewingKey::from_bytes(&keys).expect("a viewing key")
}

/// Applies [`Edit::Public`] to public inputs that follow a witness.
pub(in crate::pq_shielded) fn edit_public(edit: Edit, instance: &mut [Vec<Fp>]) {
    if let Edit::Public(column, row) = edit {
        let count = instance.len();
        let column = &mut instance[column % count];
        let count = column.len();
        column[row % count] += Fp::ONE;
    }
}
