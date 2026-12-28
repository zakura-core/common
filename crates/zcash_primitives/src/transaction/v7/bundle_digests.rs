//! The digests of the registered bundles of an [`Envelope`], computed from their
//! payloads alone.
//!
//! For variant 0, the envelope uses the same field decoders and digest functions
//! as [`TxIdDigester`] and [`BlockTxCommitmentDigester`] use for typed transactions.
//!
//! Variant 0 payloads must be consumed exactly and pass the checks of
//! the typed field decoders, which [`Envelope::txid`] and [`Envelope::auth_digest`]
//! list. Unlike the typed layer, this accepts any `sighashInfo`, an effecting bundle
//! without its authorizing data, any consensus branch ID, and Orchard and Ironwood
//! flags that the bundle version of the branch would not permit, and it checks no
//! bundle-local rule that relates bundles to each other.
//!
//! Key switches and Bonsai payments (variant 4) use the decoders and digest functions of
//! the typed bundles too, so they need every proof that their effects call for.
//!
//! For recovery (variant 1), the transaction ID commits to withdrawal bytes and
//! four separate groups of JoinSplit fields. The authorization digest checks only
//! paired effects and hashes each supplied proof, which must be nonempty.
//!
//! [`Envelope`]: super::Envelope
//! [`Envelope::txid`]: super::Envelope::txid
//! [`Envelope::auth_digest`]: super::Envelope::auth_digest
//! [`TxIdDigester`]: crate::transaction::txid::TxIdDigester
//! [`BlockTxCommitmentDigester`]: crate::transaction::txid::BlockTxCommitmentDigester

use corez::io;

use blake2b_simd::Hash as Blake2bHash;
use orchard::ValuePool;

use super::{
    bonsai_joinsplit::{BonsaiJoinSplits, OrchardKeySwitch},
    coinbase,
    envelope::{BundleData, MapKind},
    ironwood_joinsplit,
    registry::BundleId,
    transparent,
};
use crate::transaction::{
    components::{orchard as orchard_serialization, sapling as sapling_serialization},
    txid::bytes32,
};

/// A registered bundle's payload that does not decode as its registered encoding.
pub(super) struct InvalidPayload {
    /// The map of the payload. An authorizing digest also decodes the effecting
    /// payload, for the counts it takes from it.
    pub(super) map: MapKind,
    pub(super) error: io::Error,
}

/// Returns the `bundle_effects_digest` of an entry of `mEffectBundles`, or `None` if the
/// registry defines no effecting encoding for its pair.
///
/// The pairs decoded here are exactly those the registry permits in `mEffectBundles`, as
/// a test checks, so a pair the registry gains without a decoder takes a supplied digest
/// rather than failing.
pub(super) fn effects_digest(effect: &BundleData) -> Option<Result<[u8; 32], InvalidPayload>> {
    let digest = match effect.bundle {
        BundleId::TRANSPARENT => decode(effect, MapKind::EffectBundles, |r| {
            transparent::Effects::read(r).map(|effects| effects.effects_digest())
        }),
        BundleId::COINBASE => decode(
            effect,
            MapKind::EffectBundles,
            coinbase::encoded_effects_digest,
        ),
        BundleId::SAPLING => decode(effect, MapKind::EffectBundles, |r| {
            sapling_serialization::V7Effects::read(r).map(|effects| effects.effects_digest())
        }),
        BundleId::ORCHARD => orchard_effects(effect).map(|e| e.effects_digest(ValuePool::Orchard)),
        BundleId::IRONWOOD => {
            orchard_effects(effect).map(|e| e.effects_digest(ValuePool::Ironwood))
        }
        BundleId::ORCHARD_KEY_SWITCH => decode(effect, MapKind::EffectBundles, |r| {
            OrchardKeySwitch::read_effects(r).map(|effects| effects.effects_digest())
        }),
        BundleId::BONSAI_JOINSPLIT => decode(effect, MapKind::EffectBundles, |r| {
            BonsaiJoinSplits::read_effects(r).map(|effects| effects.effects_digest())
        }),
        id if id.is_recovery() => recovery_digest(effect, MapKind::EffectBundles),
        _ => return None,
    };
    Some(digest.map(|digest| bytes32(&digest)))
}

/// Returns the `bundle_auth_digest` of an entry of `mAuthBundles`, or `None` if the
/// registry defines no authorizing encoding for its pair.
///
/// `effect` is the entry of `mEffectBundles` for the same pair, which the parsing rules
/// require, and from which the authorizing data takes its numbers of signatures and
/// proofs. As for [`effects_digest`], the pairs decoded here are exactly those the
/// registry permits in `mAuthBundles`.
pub(super) fn auth_digest(
    effect: &BundleData,
    auth: &BundleData,
) -> Option<Result<[u8; 32], InvalidPayload>> {
    debug_assert_eq!(effect.bundle, auth.bundle);
    let digest = match auth.bundle {
        BundleId::TRANSPARENT => decode(effect, MapKind::EffectBundles, |r| {
            transparent::Effects::read(r)
        })
        .and_then(|effects| {
            decode(auth, MapKind::AuthBundles, |r| effects.read_auth(r))
                .map(|input_auth| transparent::auth_digest(&input_auth))
        }),
        BundleId::SAPLING => decode(effect, MapKind::EffectBundles, |r| {
            sapling_serialization::V7Effects::read(r)
        })
        .and_then(|effects| {
            decode(auth, MapKind::AuthBundles, |r| effects.read_auth(r))
                .map(|auth| auth.auth_digest())
        }),
        BundleId::ORCHARD => orchard_auth_digest(effect, auth, ValuePool::Orchard),
        BundleId::IRONWOOD => orchard_auth_digest(effect, auth, ValuePool::Ironwood),
        BundleId::ORCHARD_KEY_SWITCH => decode(
            effect,
            MapKind::EffectBundles,
            OrchardKeySwitch::read_effects,
        )
        .and_then(|mut bundle| {
            decode(auth, MapKind::AuthBundles, |r| bundle.read_auth(r))
                .map(|()| bundle.auth_digest())
        }),
        BundleId::BONSAI_JOINSPLIT => decode(
            effect,
            MapKind::EffectBundles,
            BonsaiJoinSplits::read_effects,
        )
        .and_then(|mut bundle| {
            decode(auth, MapKind::AuthBundles, |r| bundle.read_auth(r))
                .map(|()| bundle.auth_digest())
        }),
        id if id.is_recovery() && !ironwood_joinsplit::valid_effect_length(effect) => {
            Err(InvalidPayload {
                map: MapKind::EffectBundles,
                error: io::Error::new(io::ErrorKind::InvalidData, "invalid recovery effect length"),
            })
        }
        id if id.is_recovery() => recovery_digest(auth, MapKind::AuthBundles),
        _ => return None,
    };
    Some(digest.map(|digest| bytes32(&digest)))
}

fn recovery_digest(bundle: &BundleData, map: MapKind) -> Result<Blake2bHash, InvalidPayload> {
    match map {
        MapKind::EffectBundles if ironwood_joinsplit::valid_effect_length(bundle) => {
            if bundle.bundle == BundleId::IRONWOOD_JOINSPLIT {
                Ok(joinsplit_hash(&bundle.data).expect("checked JoinSplit length"))
            } else {
                Ok(recovery_effects_hash(&bundle.data))
            }
        }
        MapKind::AuthBundles if !bundle.data.is_empty() => Ok(recovery_auth_hash(&bundle.data)),
        _ => Err(InvalidPayload {
            map,
            error: io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid recovery payload length",
            ),
        }),
    }
}

/// ZIP 244-style separation for JoinSplits. Each group runs over every pair
/// in proof order. Unlike an Action, a JoinSplit has neither cv nor rk.
/// A scanner can authenticate compact fields with the other three hashes.
/// The outer hash binds the count and recovery root once, before the groups.
pub(in crate::transaction) fn joinsplit_hash(data: &[u8]) -> Option<Blake2bHash> {
    let layout = ironwood_joinsplit::Layout::parse(data)?;
    let groups = joinsplit_groups(&layout);
    let mut root = joinsplit_hasher(b"ZTxIdIWJoinSplit");
    root.update(layout.header);
    for digest in groups {
        root.update(digest.as_bytes());
    }
    Some(root.finalize())
}

fn joinsplit_hasher(domain: &[u8; 16]) -> blake2b_simd::State {
    blake2b_simd::Params::new()
        .hash_length(32)
        .personal(domain)
        .to_state()
}

pub(super) fn joinsplit_groups(layout: &ironwood_joinsplit::Layout<'_>) -> [Blake2bHash; 4] {
    use orchard::bundle::{
        commitments::{hash_ironwood_opaque_payload, hash_opaque_payload_hashes},
        opaque_payloads::OpaquePayload,
    };
    let mut compact = joinsplit_hasher(b"ZTxIdIWJSCompact");
    let mut memos = joinsplit_hasher(b"ZTxIdIWJSMemos__");
    let mut remaining = joinsplit_hasher(b"ZTxIdIWJSNonComp");
    for record in layout.records {
        // nullifier, cmx, ephemeral key and the 52-byte scanning prefix
        let (scan, rest) = record.split_at(3 * 32 + 52);
        let (memo, ciphertexts) = rest.split_at(512);
        compact.update(scan);
        memos.update(memo);
        remaining.update(ciphertexts);
    }
    let leaves: alloc::vec::Vec<_> = layout
        .payloads
        .iter()
        .map(|bytes| {
            let payload = OpaquePayload::from_bytes(bytes.to_vec()).expect("fixed-width payload");
            hash_ironwood_opaque_payload(&payload)
        })
        .collect();
    let payloads = hash_opaque_payload_hashes(&leaves, layout.records.len())
        .expect("one payload per checked pair");
    [
        compact.finalize(),
        memos.finalize(),
        remaining.finalize(),
        payloads,
    ]
}

pub(in crate::transaction) fn recovery_effects_hash(data: &[u8]) -> Blake2bHash {
    recovery_hash(b"ZTxIdIWRecovery_", data)
}
pub(in crate::transaction) fn recovery_auth_hash(data: &[u8]) -> Blake2bHash {
    recovery_hash(b"ZAuthIWRecovery_", data)
}
fn recovery_hash(domain: &[u8; 16], data: &[u8]) -> Blake2bHash {
    blake2b_simd::Params::new()
        .hash_length(32)
        .personal(domain)
        .hash(data)
}

/// Decodes the effecting data of an Orchard or Ironwood entry, in the encoding of its
/// variant.
fn orchard_effects(
    effect: &BundleData,
) -> Result<orchard_serialization::V7Effects, InvalidPayload> {
    decode(effect, MapKind::EffectBundles, |r| {
        orchard_serialization::V7Effects::read(r)
    })
}

fn orchard_auth_digest(
    effect: &BundleData,
    auth: &BundleData,
    pool: ValuePool,
) -> Result<Blake2bHash, InvalidPayload> {
    let effects = orchard_effects(effect)?;
    decode(auth, MapKind::AuthBundles, |r| effects.read_auth(r)).map(|auth| auth.auth_digest(pool))
}

/// Decodes a payload, which `read` must consume exactly.
fn decode<T>(
    bundle: &BundleData,
    map: MapKind,
    read: impl FnOnce(&mut &[u8]) -> io::Result<T>,
) -> Result<T, InvalidPayload> {
    bundle
        .decode(read)
        .map_err(|error| InvalidPayload { map, error })
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::{auth_digest, effects_digest};
    use crate::transaction::v7::{BundleData, BundleId, BundleType, BundleVariant};

    /// A pair has a decoder in a map exactly when the registry permits it there, so the
    /// envelope digests never decode a pair the registry forbids, and never lack a
    /// decoder for one it permits.
    #[test]
    fn decoders_match_the_registry() {
        for bundle_type in 0..=255 {
            for variant in 0..=4 {
                let bundle =
                    BundleId::new(BundleType::new(bundle_type), BundleVariant::new(variant));
                let empty = BundleData {
                    bundle,
                    data: Vec::new(),
                };
                let registration = bundle.registration();
                assert_eq!(
                    effects_digest(&empty).is_some(),
                    registration.is_some_and(|r| r.effecting),
                    "effecting decoder for {bundle}"
                );
                assert_eq!(
                    auth_digest(&empty, &empty).is_some(),
                    registration.is_some_and(|r| r.authorizing),
                    "authorizing decoder for {bundle}"
                );
            }
        }
    }
}
