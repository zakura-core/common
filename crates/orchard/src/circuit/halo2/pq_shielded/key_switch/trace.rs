//! Synthetic key switch authorization inputs for the Hinoki trace generator.

use alloc::vec::Vec;

use super::{
    authorization::KeySwitchAuthKey,
    hardware_wallet::{
        KEY_BYTES, KEY_COMMITMENT_EXTRA_BYTES, KeyCommitment, KeyCommitmentExtra, TrapdoorSecret,
    },
    statement::KEY_SWITCH_AUTH_MESSAGE_BYTES,
};
use crate::keys::{FullViewingKey, SpendingKey};

/// Identifies the versioned synthetic fixture recipe in input derivations.
const RECIPE: &[u8] = b"hinoki-trace/ks-auth/v1";

/// Runs pinned key generation and, when requested, proves and verifies a synthetic case.
///
/// Key generation alone returns an empty vector. A successful proof run returns the
/// encoded proof, after verification against the synthetic commitment and message.
pub fn trace_ks(case: usize, prove: bool) -> Result<Vec<u8>, &'static str> {
    let key =
        KeySwitchAuthKey::new().map_err(|_| "key switch authorization key generation failed")?;
    if !prove {
        return Ok(Vec::new());
    }

    let case = u64::try_from(case)
        .map_err(|_| "key switch authorization case does not fit in u64")?
        .to_le_bytes();
    let sk = Option::from(SpendingKey::from_bytes(derive::<KEY_BYTES>(b"sk", &case)))
        .ok_or("invalid synthetic key switch spending key")?;
    let extra =
        KeyCommitmentExtra::from_bytes(derive::<KEY_COMMITMENT_EXTRA_BYTES>(b"extra", &case));
    let trapdoor = TrapdoorSecret::from_spending_key(&sk).trapdoor(&extra);
    let commitment = KeyCommitment::derive(&FullViewingKey::from(&sk), &extra, &trapdoor);
    let mut message = [0; KEY_SWITCH_AUTH_MESSAGE_BYTES];
    message[..RECIPE.len()].copy_from_slice(RECIPE);
    message[KEY_SWITCH_AUTH_MESSAGE_BYTES - case.len()..].copy_from_slice(&case);

    let proof = key
        .prove(&sk, &extra, &trapdoor, &message)
        .map_err(|_| "key switch authorization proving failed")?;
    if !key.verify(&commitment, &message, &proof) {
        return Err("production key switch authorization verifier rejected the proof");
    }
    Ok(proof.as_bytes().to_vec())
}

fn derive<const N: usize>(purpose: &[u8], case: &[u8]) -> [u8; N] {
    let mut hash = blake2b_simd::Params::new().hash_length(N).to_state();
    hash.update(RECIPE).update(purpose).update(case);
    hash.finalize()
        .as_bytes()
        .try_into()
        .expect("digest has the requested output length")
}
