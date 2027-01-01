//! A payment must spend the claimed notes under a valid authority.
use super::{Fp, ReferenceClaim, prf_expand};
use crate::{
    backend::{
        ff::{FromUniformBytes, PrimeField},
        pasta_curves::pallas::Scalar,
    },
    hardware_wallet::{CONTEXT, KEY_BYTES, QK_RIVK_DOMAIN, bonsai_qk, payment_message},
    keys::{FullViewingKey, SpendingKey},
    pq_shielded::{
        BonsaiAuthorization,
        gadget::prf_expand::{ASK_DOMAIN, LEGACY_RIVK_DOMAIN, NK_DOMAIN},
        ironwood_joinsplit::{
            SIGHASH_BYTES, SIGHASH_COLUMN,
            tests::layout::{SIGHASH_WORD_BYTES, SIGHASH_WORDS},
        },
    },
};
use alloc::{string::String, vec::Vec};
use zpq_blake2_144 as bonsai;

/// Generated claims name an authority. A mutated assignment may establish either one.
pub(in crate::pq_shielded) enum RequiredAuthority {
    SpendingKey,
    Signature,
    Either,
}

pub(in crate::pq_shielded) fn payment<const N: usize>(
    claim: &ReferenceClaim<'_, N, N>,
    calls: &[Vec<u8>],
    authorization: &BonsaiAuthorization,
    required: RequiredAuthority,
) -> Result<(), String> {
    let keys = claim.holds()?;
    let [ask, nk, external_rivk, ..] = calls else {
        return Err("missing payment key PRFs".into());
    };
    let from_sk = spends_with_sk(ask, nk, external_rivk, &keys);
    let signed = signs::<N>(authorization, external_rivk, claim.instance, &keys);
    match required {
        RequiredAuthority::SpendingKey => from_sk,
        RequiredAuthority::Signature => signed,
        RequiredAuthority::Either => from_sk.or(signed),
    }
}

fn spends_with_sk(
    ask: &[u8],
    nk: &[u8],
    external_rivk: &[u8],
    keys: &[u8; 96],
) -> Result<(), String> {
    let sk = ask.get(..KEY_BYTES).ok_or("missing spending key bytes")?;
    // Both branches capture space for `ak` and `nk`. The legacy domain
    // absorbs only the key and domain byte.
    if ask != [sk, &[ASK_DOMAIN]].concat()
        || nk != [sk, &[NK_DOMAIN]].concat()
        || !external_rivk.starts_with(&[sk, &[LEGACY_RIVK_DOMAIN]].concat())
    {
        return Err("the keys derive from different spending keys".into());
    }
    let sk: Option<SpendingKey> = SpendingKey::from_bytes(sk.try_into().expect("32 bytes")).into();
    let sk = sk.ok_or("an invalid spending key")?;
    if FullViewingKey::from(&sk).to_bytes() != *keys {
        return Err("the inputs are not at addresses of the spending key".into());
    }
    Ok(())
}

fn signs<const N: usize>(
    authorization: &BonsaiAuthorization,
    external_rivk: &[u8],
    instance: &[Vec<Fp>],
    keys: &[u8; 96],
) -> Result<(), String> {
    let (ak_nk, rivk) = keys.split_at(2 * KEY_BYTES);
    let BonsaiAuthorization {
        public_key,
        inputs,
        signature,
    } = authorization;
    let from_qk = Scalar::from_uniform_bytes(&prf_expand(external_rivk));
    if external_rivk != [&bonsai_qk(public_key), &[QK_RIVK_DOMAIN][..], ak_nk].concat()
        || rivk != from_qk.to_repr()
    {
        return Err("the inputs do not commit to the signer".into());
    }
    let public = &instance[SIGHASH_COLUMN];
    let mut sighash = [0; SIGHASH_BYTES];
    for (word, field) in (sighash.as_chunks_mut::<SIGHASH_WORD_BYTES>().0.iter_mut()).zip(public) {
        word.copy_from_slice(&field.to_repr()[..SIGHASH_WORD_BYTES]);
    }
    let first = public[SIGHASH_WORDS].to_repr();
    let first = u32::from(u16::from_le_bytes([first[0], first[1]]));
    if u32::from(inputs.start) > first || first + N as u32 > u32::from(inputs.end) {
        return Err("the signature does not cover every input".into());
    }
    let message = payment_message(&sighash, inputs);
    if !bonsai::verify(public_key, &message, CONTEXT, signature) {
        return Err("the signature is not valid".into());
    }
    Ok(())
}
