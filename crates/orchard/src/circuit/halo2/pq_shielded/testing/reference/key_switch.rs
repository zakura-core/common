//! A key switch and its authorization must open the same public key commitment.
use super::{Fp, ReferenceClaim, prf_expand};
use crate::{
    hardware_wallet::KEY_BYTES,
    keys::{FullViewingKey, SpendingKey},
};
use alloc::{string::String, vec::Vec};

/// The domain byte of the commitment is after its trapdoor, and the keys follow.
const KEYS: core::ops::Range<usize> = KEY_BYTES + 1..KEY_BYTES + 1 + 3 * KEY_BYTES;

pub(in crate::pq_shielded) fn key_switch<const N: usize, const M: usize>(
    claim: &ReferenceClaim<'_, N, M>,
    calls: &[Vec<u8>],
) -> Result<(), String> {
    let keys = claim.holds()?;
    let opening = calls.last().expect("the commitment");
    if opening[KEYS] != keys {
        return Err("the commitment is to other keys".into());
    }
    check_commitment(opening, claim.instance.last().expect("the commitment"))
}

fn check_commitment(opening: &[u8], public: &[Fp]) -> Result<(), String> {
    let digest = prf_expand(opening);
    let words = digest
        .as_chunks::<8>()
        .0
        .iter()
        .map(|word| Fp::from(u64::from_le_bytes(*word)));
    if !words.eq(public.iter().copied()) {
        return Err("the public commitment is another one".into());
    }
    Ok(())
}

/// All three key derivations must use the same spending key.
pub(in crate::pq_shielded) fn authorization(
    calls: &[Vec<u8>],
    instance: &[Vec<Fp>],
) -> Result<(), String> {
    let (sk, _) = calls[0].split_first_chunk::<KEY_BYTES>().unwrap();
    if calls[..3].iter().any(|call| call[..KEY_BYTES] != *sk) {
        return Err("the spending keys differ".into());
    }
    let fvk = FullViewingKey::from(&SpendingKey::from_bytes(*sk).unwrap());
    if calls[3][KEYS] != fvk.to_bytes() {
        return Err("the commitment opens to other keys".into());
    }
    check_commitment(&calls[3], &instance[0])
}
