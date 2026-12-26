//! Tests of the PCZT section of the post-quantum transparent inputs and outputs.
//!
//! The PCZT format itself lives outside Common. These tests play its roles over
//! [`PcztParts`] the way it would for a v7 transaction: they derive the transaction's
//! effects from the parts alone, sign the transparent and PQ inputs through the PCZT
//! sections, and extract the transaction.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::convert::Infallible;

use assert_matches::assert_matches;
use rand::{SeedableRng, rngs::StdRng};

use ::transparent::{
    address::{Script, TransparentAddress},
    builder::TransparentSigningSet,
    bundle::{self as transparent, MapAuth, OutPoint, TxOut},
    pczt::Unbound,
    pq::{ParameterSet, bonsai},
};
use zcash_protocol::{
    local_consensus::LocalNetwork,
    value::{ZatBalance, Zatoshis},
};

use super::{
    NU8, network,
    pq_external_signing::{assert_verifies, build_for_signing, bytes, sign as bonsai_sign},
    pq_key, round_trip, standard,
};
use crate::transaction::{
    Authorized, Transaction, TransactionData, TxVersion,
    builder::{Builder, PcztEffects, PcztParts, PqSignatureError, PqSigningRequest},
    fees::zip317,
    pq::pczt::{
        Bundle, Input, KeyOrigin, Output, PQ_THRESHOLD_SCRIPT_TYPE, ParseError, PaymentOutputKind,
        SignerError, SpendFinalizerError, TxExtractorError,
    },
    sighash::{SignableInput, V7SignatureHashes},
    v7::{PqTxOut, V7Fields, ValueDeltas},
};

/// The seeds of the PQ keys, one per input. Each key differs, so a signature by one is
/// foreign to another's input.
const SEEDS: [u8; 3] = [3, 6, 7];

/// The seed of the PQ change key.
const CHANGE_SEED: u8 = 5;

/// The secret key of the transparent input.
fn transparent_key() -> secp256k1::SecretKey {
    secp256k1::SecretKey::from_secret_bytes([1; 32]).unwrap()
}

/// Returns the public key and single-key commitment for `seed`. Later calls reuse the
/// cached pair. Concurrent calls for an uncached seed may derive the same pair independently.
#[cfg(feature = "std")]
fn pq_public(seed: u8) -> ([u8; bonsai::PUBLIC_KEY_BYTES], [u8; 32]) {
    use std::sync::{Mutex, OnceLock};

    type Cache = BTreeMap<u8, ([u8; bonsai::PUBLIC_KEY_BYTES], [u8; 32])>;
    static CACHE: OnceLock<Mutex<Cache>> = OnceLock::new();
    let cache = CACHE.get_or_init(Default::default);
    if let Some(public) = cache.lock().unwrap().get(&seed) {
        return *public;
    }
    let (key, commitment) = pq_key(seed);
    let public = (key.public_key(), commitment);
    cache.lock().unwrap().insert(seed, public);
    public
}

/// Without `std` there is nowhere to keep the keys, so each call makes the key again.
#[cfg(not(feature = "std"))]
fn pq_public(seed: u8) -> ([u8; bonsai::PUBLIC_KEY_BYTES], [u8; 32]) {
    let (key, commitment) = pq_key(seed);
    (key.public_key(), commitment)
}

/// What a transaction spends: its transparent coins and its PQ coins, in input order.
struct Spent {
    transparent: Vec<TxOut>,
    pq: Vec<PqTxOut>,
}

/// A builder for a transaction that spends `pq_inputs` PQ coins, and one transparent coin
/// if `with_transparent` is set, and pays one PQ change output. Each PQ input is added
/// by its public key, as for a hardware signer.
fn builder(
    pq_inputs: usize,
    with_transparent: bool,
) -> (Builder<LocalNetwork, ()>, TransparentSigningSet, Spent) {
    builder_paying(pq_inputs, with_transparent, None)
}

/// The builder of [`builder`], which also pays `legacy`, an address and a value, in a
/// legacy transparent output before the change.
fn builder_paying(
    pq_inputs: usize,
    with_transparent: bool,
    legacy: Option<(TransparentAddress, Zatoshis)>,
) -> (Builder<LocalNetwork, ()>, TransparentSigningSet, Spent) {
    builder_with_fee(
        pq_inputs,
        with_transparent,
        legacy,
        &zip317::FeeRule::standard(),
    )
}

fn builder_with_fee(
    pq_inputs: usize,
    with_transparent: bool,
    legacy: Option<(TransparentAddress, Zatoshis)>,
    rule: &impl crate::transaction::fees::FeeRule<Error: core::fmt::Debug>,
) -> (Builder<LocalNetwork, ()>, TransparentSigningSet, Spent) {
    let mut signing_set = TransparentSigningSet::new();
    let mut builder = Builder::new(network(), NU8.into(), standard(None));
    let mut transparent_coins = Vec::new();
    if with_transparent {
        let pubkey = signing_set.add_key(transparent_key());
        let coin = TxOut::new(
            Zatoshis::const_from_u64(50_000),
            TransparentAddress::from_pubkey(&pubkey).script().into(),
        );
        builder
            .add_transparent_p2pkh_input(pubkey, OutPoint::new([1; 32], 0), coin.clone())
            .unwrap();
        transparent_coins.push(coin);
    }
    let mut pq_coins = Vec::new();
    for (index, seed) in SEEDS.into_iter().take(pq_inputs).enumerate() {
        let (public_key, commitment) = pq_public(seed);
        let coin = PqTxOut::new(
            Zatoshis::const_from_u64(1_000_000 * (index as u64 + 1)),
            ParameterSet::Bonsai,
            commitment,
        );
        builder
            .add_transparent_pq_input_external::<Infallible>(
                &public_key,
                OutPoint::new([2; 32], index as u32),
                coin,
            )
            .unwrap();
        pq_coins.push(coin);
    }
    let paid = match legacy {
        Some((address, value)) => {
            builder.add_transparent_output(&address, value).unwrap();
            value.into_u64()
        }
        None => 0,
    };
    #[allow(deprecated)]
    let fee = builder.get_fee(rule).unwrap();
    let spent_value = transparent_coins
        .iter()
        .map(TxOut::value)
        .chain(pq_coins.iter().map(PqTxOut::value))
        .map(Zatoshis::into_u64)
        .sum::<u64>();
    let (_, change) = pq_public(CHANGE_SEED);
    builder
        .add_transparent_pq_output::<Infallible>(
            ParameterSet::Bonsai,
            &change,
            Zatoshis::from_u64(spent_value - paid - fee.into_u64()).unwrap(),
        )
        .unwrap();
    let spent = Spent {
        transparent: transparent_coins,
        pq: pq_coins,
    };
    (builder, signing_set, spent)
}

/// The PCZT parts of the transaction that [`builder`] describes.
fn pczt(pq_inputs: usize, with_transparent: bool) -> (PcztParts<LocalNetwork>, Spent) {
    pczt_of(builder(pq_inputs, with_transparent))
}

/// The PCZT parts of the transaction that a builder of [`builder_paying`] describes.
fn pczt_of(
    (builder, _, spent): (Builder<LocalNetwork, ()>, TransparentSigningSet, Spent),
) -> (PcztParts<LocalNetwork>, Spent) {
    let parts = builder
        .build_for_pczt(StdRng::seed_from_u64(1), &zip317::FeeRule::standard())
        .unwrap()
        .pczt_parts;
    assert_eq!(parts.version, TxVersion::V7);
    (parts, spent)
}

/// The v7 fields of a standard transaction with only a transparent bundle, whose legacy
/// and PQ inputs and outputs share one value pool delta. The delta follows from their
/// values, and the fee balances it.
fn v7_fields(parts: &PcztParts<LocalNetwork>, pq: Option<&Bundle>) -> V7Fields {
    let sum = |values: Vec<Zatoshis>| {
        values
            .into_iter()
            .map(ZatBalance::from)
            .sum::<Option<ZatBalance>>()
            .unwrap()
    };
    let legacy = parts.transparent.as_ref().map_or(ZatBalance::zero(), |b| {
        (sum(b.inputs().iter().map(|i| *i.value()).collect())
            - sum(b.outputs().iter().map(|o| *o.value()).collect()))
        .unwrap()
    });
    let pq = pq.map_or(ZatBalance::zero(), |b| {
        (sum(b.inputs().iter().map(|i| i.coin().value()).collect())
            - sum(b.outputs().iter().map(|o| o.txout().value()).collect()))
        .unwrap()
    });
    let transparent = (legacy + pq).unwrap();
    V7Fields {
        value_deltas: ValueDeltas {
            transparent,
            fee: -ZatBalance::from(parts.fee),
            nsm: -ZatBalance::from(parts.zip233_amount),
            ..ValueDeltas::default()
        },
        coinbase_bundle: None,
    }
}

/// The transaction's effects, derived from the PCZT parts alone.
fn effects(parts: &PcztParts<LocalNetwork>) -> TransactionData<PcztEffects> {
    effects_with(parts, parts.pq_transparent.as_ref())
}

/// The transaction's effects, derived from the PCZT parts with `pq` as their PQ section.
fn effects_with(
    parts: &PcztParts<LocalNetwork>,
    pq: Option<&Bundle>,
) -> TransactionData<PcztEffects> {
    effects_from(parts, v7_fields(parts, pq), pq)
}

/// The transaction's effects, derived from the PCZT parts with `fields` as their v7 fields.
fn effects_with_fields(
    parts: &PcztParts<LocalNetwork>,
    fields: V7Fields,
) -> TransactionData<PcztEffects> {
    effects_from(parts, fields, parts.pq_transparent.as_ref())
}

fn effects_from(
    parts: &PcztParts<LocalNetwork>,
    fields: V7Fields,
    pq: Option<&Bundle>,
) -> TransactionData<PcztEffects> {
    TransactionData::from_parts_v7_with_pq(
        parts.consensus_branch_id,
        parts.lock_time,
        parts.expiry_height,
        parts
            .transparent
            .as_ref()
            .and_then(|b| b.extract_effects().unwrap()),
        None,
        None,
        None,
        fields,
        pq.and_then(|b| b.extract_effects().unwrap()),
    )
    .unwrap()
}

/// Finalizes `bundle`, the PQ section of a copy of `parts`, as a PCZT Spend Finalizer
/// does.
fn finalize_pq(
    parts: &PcztParts<LocalNetwork>,
    bundle: &mut Bundle,
) -> Result<(), SpendFinalizerError> {
    let tx = effects_with(parts, Some(bundle));
    bundle.finalize_spends(&tx)
}

/// Signs and finalizes the transparent inputs, as a PCZT Signer and Spend Finalizer do.
fn sign_transparent(parts: &mut PcztParts<LocalNetwork>) {
    let tx = effects(parts);
    let coins = parts
        .pq_transparent
        .as_ref()
        .map_or_else(Vec::new, Bundle::coins);
    let sighashes = V7SignatureHashes::new(&tx, &coins).unwrap();
    if let Some(bundle) = parts.transparent.as_mut() {
        for (index, input) in bundle.inputs_mut().iter_mut().enumerate() {
            input
                .sign(
                    index,
                    |input| {
                        *sighashes
                            .signature_hash(&SignableInput::Transparent(input))
                            .unwrap()
                            .as_ref()
                    },
                    &transparent_key(),
                )
                .unwrap();
        }
        bundle.finalize_spends().unwrap();
    }
}

/// A PQ signer that holds the keys of the inputs in `holds`, and leaves the others to
/// another signer.
fn signer(
    holds: &[usize],
) -> impl FnMut(&PqSigningRequest) -> Result<Option<Vec<u8>>, Infallible> + '_ {
    move |request| {
        let index = request.pq_input();
        Ok(holds
            .contains(&index)
            .then(|| bonsai_sign(SEEDS[index], request)))
    }
}

/// Signs the PQ inputs whose keys `holds` names, as a PCZT Signer does.
fn sign_pq(parts: &mut PcztParts<LocalNetwork>, holds: &[usize]) {
    let tx = effects(parts);
    parts
        .pq_transparent
        .as_mut()
        .unwrap()
        .sign(&tx, signer(holds))
        .unwrap();
}

/// Maps the transparent bundle that a PCZT extracts to its authorized form.
struct Bind;

impl MapAuth<Unbound, transparent::Authorized> for Bind {
    fn map_script_sig(&self, script_sig: zcash_script::script::Sig) -> Script {
        Script::from(&script_sig)
    }
    fn map_authorization(&self, _: Unbound) -> transparent::Authorized {
        transparent::Authorized
    }
}

/// Extracts the transaction, as a PCZT Transaction Extractor does.
fn extract(parts: &PcztParts<LocalNetwork>) -> Transaction {
    TransactionData::<Authorized>::from_parts_v7_with_pq(
        parts.consensus_branch_id,
        parts.lock_time,
        parts.expiry_height,
        parts
            .transparent
            .as_ref()
            .and_then(|b| b.extract().unwrap())
            .map(|b| b.map_authorization(Bind)),
        None,
        None,
        None,
        v7_fields(parts, parts.pq_transparent.as_ref()),
        parts
            .pq_transparent
            .as_ref()
            .and_then(|b| b.extract().unwrap()),
    )
    .unwrap()
    .freeze()
    .unwrap()
}

/// The transaction that the external signing path of [`Builder::build_for_pq_signing`]
/// gives for the same inputs, with the same keys.
fn externally_signed(pq_inputs: usize, with_transparent: bool) -> Transaction {
    let (builder, signing_set, _) = builder(pq_inputs, with_transparent);
    let mut unsigned = build_for_signing(builder, &signing_set);
    let signatures = unsigned
        .pq_signing_requests()
        .iter()
        .map(|request| {
            (
                request.id(),
                bonsai_sign(SEEDS[request.pq_input()], request),
            )
        })
        .collect::<Vec<_>>();
    unsigned.apply_pq_signatures(signatures).unwrap();
    unsigned.finish().unwrap().transaction().clone()
}

const TEST_COIN_TYPE: u32 = 1;
const BONSAI_SCHEME: u8 = 1;

fn key_origin(index: u32) -> KeyOrigin {
    KeyOrigin::new(
        [0xf0; 32],
        333,
        alloc::vec![TEST_COIN_TYPE, 0, 0, index],
        BONSAI_SCHEME,
        0,
    )
}

/// The signature of a single-key input, if a Signer added one.
fn single_signature(input: &Input) -> Option<&[u8]> {
    input
        .partial_signatures()
        .get(input.single_key_public_key()?)
        .map(Vec::as_slice)
}

/// The signatures of a single-key input that holds `signature`, or none.
fn single_key_signatures(input: &Input, signature: Option<Vec<u8>>) -> BTreeMap<Vec<u8>, Vec<u8>> {
    let public_key = input.single_key_public_key().unwrap().to_vec();
    signature
        .map(|signature| (public_key, signature))
        .into_iter()
        .collect()
}

/// Replaces the signatures of a single-key input with `signature`, or none.
fn set_single_signature(input: &mut Input, signature: Option<Vec<u8>>) {
    input.partial_signatures = single_key_signatures(input, signature);
}

/// Records where the key of a single-key input comes from.
fn set_single_key_origin(input: &mut Input, key_origin: KeyOrigin) {
    let public_key = input.single_key_public_key().unwrap().to_vec();
    input.set_key_origin(&public_key, key_origin).unwrap();
}

#[test]
fn the_builder_fills_the_pq_section() {
    let (parts, spent) = pczt(2, true);
    let bundle = parts.pq_transparent.as_ref().unwrap();
    assert_eq!(bundle.coins(), spent.pq);
    for (index, input) in bundle.inputs().iter().enumerate() {
        assert_eq!(input.outpoint(), OutPoint::new([2; 32], index as u32));
        assert_eq!(input.sequence(), None);
        let public_key = pq_key(SEEDS[index]).0.public_key();
        assert_eq!(input.single_key_public_key(), Some(&public_key[..]));
        assert_eq!(single_signature(input), None);
        assert_eq!(input.input_script(), None);
        assert_eq!(input.required_time_lock_time(), None);
        assert_eq!(input.required_height_lock_time(), None);
    }
    assert_eq!(bundle.outputs().len(), 1);
    assert_eq!(
        bundle.outputs()[0].txout().commitment(),
        &pq_key(CHANGE_SEED).1
    );
    assert_eq!(bundle.outputs()[0].body(), None);
    assert!(bundle.outputs()[0].key_origins().is_empty());
    assert_eq!(bundle.outputs()[0].user_address(), None);
}

/// Signing, finalizing and extracting through the PCZT gives spends that verify, and
/// the transaction that external signing gives. A legacy input that funds a PQ output
/// gives a section with no inputs.
#[test]
fn the_pczt_extracts_the_externally_signed_transaction() {
    for (pq_inputs, with_transparent) in [(0, true), (3, false), (2, true)] {
        let (mut parts, spent) = pczt(pq_inputs, with_transparent);
        sign_transparent(&mut parts);
        sign_pq(&mut parts, &(0..pq_inputs).collect::<Vec<_>>());
        let tx = effects(&parts);
        let bundle = parts.pq_transparent.as_mut().unwrap();
        assert!(
            bundle
                .inputs()
                .iter()
                .all(|input| single_signature(input).map(<[u8]>::len)
                    == Some(bonsai::SIGNATURE_BYTES))
        );
        bundle.finalize_spends(&tx).unwrap();
        assert!(bundle.inputs().iter().all(|input| {
            input.body().is_none()
                && input.partial_signatures().is_empty()
                && input.key_origins().is_empty()
                && input.input_script().is_some()
        }));
        let tx = round_trip(&extract(&parts));
        assert_verifies(&tx, &spent.transparent, &spent.pq);
        let expected = externally_signed(pq_inputs, with_transparent);
        assert_eq!(bytes(&tx), bytes(&expected));
    }
}

#[test]
fn the_combiner_merges_two_partial_signers() {
    let (mut first, spent) = pczt(2, true);
    let (mut second, _) = pczt(2, true);
    sign_pq(&mut first, &[0]);
    sign_pq(&mut second, &[1]);
    let first_bundle = first.pq_transparent.take().unwrap();
    let second_bundle = second.pq_transparent.take().unwrap();
    assert!(single_signature(&first_bundle.inputs()[1]).is_none());
    assert!(single_signature(&second_bundle.inputs()[0]).is_none());

    // A signer that signed the same input with other bytes conflicts.
    let mut conflicting = second_bundle.clone();
    let mut other = single_signature(&first_bundle.inputs()[0])
        .unwrap()
        .to_vec();
    other[0] ^= 1;
    set_single_signature(&mut conflicting.inputs[0], Some(other));
    assert_eq!(first_bundle.clone().merge(conflicting), None);

    // A section with other effects does not merge.
    let (shorter, _) = pczt(1, true);
    assert_eq!(
        first_bundle.clone().merge(shorter.pq_transparent.unwrap()),
        None
    );

    let mut merged = first_bundle.merge(second_bundle).unwrap();
    finalize_pq(&first, &mut merged).unwrap();
    first.pq_transparent = Some(merged);
    sign_transparent(&mut first);
    let tx = round_trip(&extract(&first));
    assert_verifies(&tx, &spent.transparent, &spent.pq);
}

/// Combining a finalized copy (whose `body` and `partial_signatures` were cleared by the
/// Spend Finalizer) with a signed copy merges their optional fields cleanly in either
/// order, and combining two copies with different `input_script`s fails.
#[test]
fn the_combiner_merges_finalized_and_signed_copies() {
    let (mut parts, spent) = pczt(1, false);
    sign_pq(&mut parts, &[0]);
    let signed = parts.pq_transparent.take().unwrap();
    let mut finalized = signed.clone();
    finalize_pq(&parts, &mut finalized).unwrap();
    assert!(finalized.inputs()[0].body().is_none());

    // Two copies with conflicting `input_script`s do not combine.
    let mut conflicting = finalized.clone();
    conflicting.inputs[0].input_script = Some(other_input_script(&finalized.inputs()[0]));
    assert_eq!(finalized.clone().merge(conflicting.clone()), None);
    assert_eq!(conflicting.merge(finalized.clone()), None);

    // Combining a signed copy (with `body` and `partial_signatures`) with the finalized
    // copy (with `input_script` and cleared `body`) succeeds in either order.
    for merged in [
        signed.clone().merge(finalized.clone()),
        finalized.merge(signed),
    ] {
        let mut merged = merged.unwrap();
        assert!(merged.inputs()[0].body().is_some());
        assert!(merged.inputs()[0].input_script().is_some());
        finalize_pq(&parts, &mut merged).unwrap();
        parts.pq_transparent = Some(merged);
        assert_verifies(&round_trip(&extract(&parts)), &spent.transparent, &spent.pq);
    }
}

/// The finalized `input_script` of `input` with one byte of its signature changed.
fn other_input_script(input: &Input) -> Script {
    let mut bytes = input.input_script().unwrap().0.0.clone();
    bytes[8] ^= 1;
    Script(zcash_script::script::Code(bytes))
}

#[test]
fn the_combiner_refuses_another_sequence_number() {
    // The builder omits the sequence number, which is then the final one.
    let (mut parts, spent) = pczt(1, false);
    let unsigned = parts.pq_transparent.clone().unwrap();
    assert_eq!(unsigned.inputs()[0].sequence(), None);
    sign_pq(&mut parts, &[0]);
    let signed = parts.pq_transparent.take().unwrap();
    let mut finalized = signed.clone();
    finalize_pq(&parts, &mut finalized).unwrap();

    for (name, done) in [("signed", signed), ("finalized", finalized)] {
        for (sequence, merges) in [(0, false), (u32::MAX - 1, false), (u32::MAX, true)] {
            let mut explicit = unsigned.clone();
            explicit.inputs[0].sequence = Some(sequence);
            let merged = [
                done.clone().merge(explicit.clone()),
                explicit.merge(done.clone()),
            ];
            for (order, merged) in merged.into_iter().enumerate() {
                let context = format!("{name}, sequence {sequence:#x}, order {order}");
                if !merges {
                    // The signature commits to the final sequence number, so another
                    // explicit one must not replace the omitted one.
                    assert_eq!(merged, None, "{context}");
                    continue;
                }
                // An explicit final sequence number is the omitted one, and the signature
                // still verifies.
                let mut merged = merged.expect(&context);
                assert_eq!(merged.inputs()[0].effective_sequence(), u32::MAX);
                if merged.inputs()[0].input_script().is_none() {
                    finalize_pq(&parts, &mut merged).unwrap();
                }
                parts.pq_transparent = Some(merged);
                assert_verifies(&round_trip(&extract(&parts)), &spent.transparent, &spent.pq);
            }
        }
    }
}

/// The signer refuses a signature made under another signing context, or with a trailing
/// hash-type byte, and stores neither.
#[test]
fn the_signer_refuses_a_bad_signature() {
    let (mut parts, _) = pczt(1, false);
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let mut request = None;
    bundle
        .sign(&tx, |r| {
            request = Some(r.clone());
            Ok::<_, Infallible>(None)
        })
        .unwrap();
    let request = request.unwrap();
    let other_context = pq_key(SEEDS[0])
        .0
        .sign(request.digest(), b"another context")
        .unwrap();
    assert_matches!(
        bundle.sign(&tx, |_| Ok::<_, Infallible>(Some(other_context.clone()))),
        Err(SignerError::Signature(PqSignatureError::Invalid(_)))
    );
    // An extra hash-type byte exceeds the scheme length.
    assert_matches!(
        bundle.sign(&tx, |r| {
            let mut signature = bonsai_sign(SEEDS[0], r);
            signature.push(::transparent::sighash::SIGHASH_ALL);
            Ok::<_, Infallible>(Some(signature))
        }),
        Err(SignerError::Signature(PqSignatureError::Length { expected, .. }))
            if expected == bonsai::SIGNATURE_BYTES
    );
    assert_eq!(single_signature(&bundle.inputs()[0]), None);
}

#[test]
fn a_refused_batch_leaves_every_input_unchanged() {
    let (mut parts, _) = pczt(2, false);
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let before = bundle.clone();
    // The second input gets a signature that does not verify, a signature with a
    // trailing byte, or a failing callback.
    for failure in 0..3 {
        let result = bundle.sign(&tx, |request| {
            let mut signature = bonsai_sign(SEEDS[request.pq_input()], request);
            match (request.pq_input(), failure) {
                (0, _) => Ok(Some(signature)),
                (_, 0) => {
                    signature[0] ^= 1;
                    Ok(Some(signature))
                }
                (_, 1) => {
                    signature.push(0);
                    Ok(Some(signature))
                }
                _ => Err("the device was unplugged"),
            }
        });
        match failure {
            0 => assert_matches!(
                result,
                Err(SignerError::Signature(PqSignatureError::Invalid(_)))
            ),
            1 => assert_matches!(
                result,
                Err(SignerError::Signature(PqSignatureError::Length { .. }))
            ),
            _ => assert_matches!(result, Err(SignerError::Signer(_))),
        }
        assert!(
            bundle.inputs()[0].partial_signatures().is_empty(),
            "failure {failure} left input 0 signed"
        );
        assert_eq!(*bundle, before);
    }
}

#[test]
fn the_signer_refuses_a_transaction_with_other_effects() {
    let (mut parts, _) = pczt(2, false);
    let (other, _) = pczt(1, false);
    let tx = effects(&other);
    assert_matches!(
        parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .sign(&tx, signer(&[0, 1])),
        Err(SignerError::EffectsMismatch)
    );
}

/// The signer refuses an input that it cannot sign before it asks for any signature: a
/// refused section spends nothing of any key's signing budget.
#[test]
fn the_signer_checks_every_input_before_it_signs_one() {
    let (mut parts, _) = pczt(2, false);
    {
        // Input 1 spends a coin that commits to `OP_1`, which no key signs.
        let input = &mut parts.pq_transparent.as_mut().unwrap().inputs[1];
        let custom_body = alloc::vec![0x51];
        input.coin = PqTxOut::new(
            input.coin.value(),
            ParameterSet::Bonsai,
            ::transparent::pq::output::commitment_to(&custom_body),
        );
        input.body = Some(custom_body);
    }
    let tx = effects(&parts);
    let mut calls = 0;
    let bundle = parts.pq_transparent.as_mut().unwrap();
    assert_matches!(
        bundle.sign(&tx, |request| {
            calls += 1;
            Ok::<_, Infallible>(Some(bonsai_sign(SEEDS[request.pq_input()], request)))
        }),
        Err(SignerError::UnsupportedBody(1))
    );
    assert_eq!(calls, 0);
    assert!(
        bundle
            .inputs()
            .iter()
            .all(|input| single_signature(input).is_none())
    );
}

/// A signature or `scriptSig` that the section already holds must spend its coin. The
/// signer names the input and makes no signature. A valid one passes, and the signer
/// does not ask for that input again.
#[test]
fn the_signer_verifies_an_existing_signature_or_script_sig() {
    let (mut parts, spent) = pczt(2, false);
    let tx = effects(&parts);
    let unsigned = parts.pq_transparent.clone().unwrap();
    let garbage = alloc::vec![0xaa; bonsai::SIGNATURE_BYTES];
    let garbage_script_sig = script_sig_of(&unsigned.inputs()[1], &garbage);
    for (signature, input_script) in [(Some(garbage), None), (None, Some(garbage_script_sig))] {
        let mut poisoned = unsigned.clone();
        set_single_signature(&mut poisoned.inputs[1], signature);
        poisoned.inputs[1].input_script = input_script;
        // Parsing cannot verify either without the transaction's effects.
        let mut poisoned = reparse(&poisoned);
        let mut calls = 0;
        assert_matches!(
            poisoned.sign(&tx, |request| {
                calls += 1;
                Ok::<_, Infallible>(Some(bonsai_sign(SEEDS[request.pq_input()], request)))
            }),
            Err(SignerError::InvalidExistingSignature(1))
        );
        assert_eq!(calls, 0);
        assert_eq!(single_signature(&poisoned.inputs()[0]), None);
    }

    // Another signer's valid signature, and then its finalized `input_script`, pass.
    sign_pq(&mut parts, &[1]);
    let mut finalized = parts.pq_transparent.clone().unwrap();
    let signature = single_signature(&finalized.inputs[1]).unwrap().to_vec();
    set_single_signature(&mut finalized.inputs[1], None);
    finalized.inputs[1].input_script = Some(script_sig_of(&finalized.inputs()[1], &signature));
    finalized.inputs[1].body = None;
    for bundle in [parts.pq_transparent.clone().unwrap(), finalized] {
        let mut bundle = reparse(&bundle);
        let mut asked = Vec::new();
        bundle
            .sign(&tx, |request| {
                asked.push(request.pq_input());
                Ok::<_, Infallible>(Some(bonsai_sign(SEEDS[request.pq_input()], request)))
            })
            .unwrap();
        assert_eq!(asked, [0]);
        bundle.finalize_spends(&tx).unwrap();
        parts.pq_transparent = Some(bundle);
        assert_verifies(&round_trip(&extract(&parts)), &spent.transparent, &spent.pq);
    }
}

/// The `input_script` that the Spend Finalizer writes for `input` from `signature`.
fn script_sig_of(input: &Input, signature: &[u8]) -> Script {
    crate::transaction::pq::single_key_script_sig(signature, input.body().unwrap())
}

#[test]
fn the_spend_finalizer_needs_every_signature() {
    let (mut parts, _) = pczt(2, false);
    sign_pq(&mut parts, &[0]);
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let before = bundle.clone();
    assert_eq!(
        bundle.finalize_spends(&tx),
        Err(SpendFinalizerError::MissingSignature(1))
    );
    assert_eq!(*bundle, before);
    assert_eq!(
        bundle.extract(),
        Err(TxExtractorError::MissingInputScript(0))
    );
}

#[test]
fn parsing_checks_the_body_and_the_lengths() {
    let (parts, _) = pczt(1, false);
    let input = &parts.pq_transparent.as_ref().unwrap().inputs()[0];
    let parse = |body: Option<Vec<u8>>,
                 scheme: u8,
                 signature: Option<Vec<u8>>,
                 input_script: Option<Vec<u8>>| {
        Input::parse(
            *input.prevout_txid().as_ref(),
            input.prevout_index(),
            input.sequence(),
            input.required_time_lock_time(),
            input.required_height_lock_time(),
            input_script,
            input.coin().value().into_u64(),
            input.coin().format(),
            scheme,
            *input.coin().commitment(),
            body,
            single_key_signatures(input, signature),
            BTreeMap::new(),
            BTreeMap::new(),
        )
    };
    let body = input.body().unwrap().to_vec();
    assert_eq!(parse(Some(body.clone()), 1, None, None).as_ref(), Ok(input));
    // Absent body (e.g. redacted) parses cleanly.
    assert!(parse(None, 1, None, None).is_ok());
    let mut other_body = body.clone();
    other_body[1] ^= 1;
    assert_eq!(
        parse(Some(other_body), 1, None, None),
        Err(ParseError::BodyMismatch)
    );
    assert_eq!(
        parse(
            Some(alloc::vec![0; zcash_script::pq::MAX_BODY_BYTES + 1]),
            1,
            None,
            None
        ),
        Err(ParseError::BodyTooLarge)
    );
    assert_eq!(
        parse(
            Some(body.clone()),
            1,
            None,
            Some(alloc::vec![0; zcash_script::pq::MAX_INPUT_SCRIPT_BYTES + 1])
        ),
        Err(ParseError::InputScriptTooLarge)
    );
    assert_eq!(
        parse(Some(body.clone()), 2, None, None),
        Err(ParseError::UnknownFormat {
            format: 0,
            scheme: 2
        })
    );
    assert_eq!(
        parse(
            Some(body),
            1,
            Some(alloc::vec![0; bonsai::SIGNATURE_BYTES + 1]),
            None
        ),
        Err(ParseError::SignatureLength {
            expected: bonsai::SIGNATURE_BYTES,
            actual: bonsai::SIGNATURE_BYTES + 1
        })
    );
}

/// A PCZT holds only pairs that some rules define, in the coins its inputs spend and in
/// its outputs, so no role signs for or pays a pair that no rules define. A parsed
/// output keeps the pair it was given.
#[test]
fn pczt_parsing_refuses_a_pq_pair_that_no_rules_define() {
    let parse = |format, scheme| {
        Output::parse(
            400,
            format,
            scheme,
            [7; 32],
            None,
            BTreeMap::new(),
            None,
            BTreeMap::new(),
        )
    };
    let output = parse(0, 1).unwrap();
    assert_eq!((output.txout().format(), output.txout().scheme()), (0, 1));
    assert_eq!(output.txout().parameters(), Some(ParameterSet::Bonsai));
    for (format, scheme) in [(0, 0), (0, 2), (1, 1), (0xff, 0xff)] {
        assert_eq!(
            parse(format, scheme),
            Err(ParseError::UnknownFormat { format, scheme })
        );
    }
}

/// A section cannot spend one outpoint twice, or the null outpoint: the transaction would
/// be invalid, and each signature made for it would be wasted.
#[test]
fn parsing_refuses_a_repeated_or_null_outpoint() {
    let (parts, _) = pczt(3, false);
    let bundle = parts.pq_transparent.unwrap();
    let mut inputs = bundle.inputs().to_vec();
    inputs[2] = inputs[0].clone();
    assert_eq!(
        Bundle::parse(inputs, bundle.outputs().to_vec()),
        Err(ParseError::DuplicatePrevout(2))
    );

    let input = &bundle.inputs()[0];
    let parse = |prevout_txid: [u8; 32], prevout_index: u32| {
        Input::parse(
            prevout_txid,
            prevout_index,
            input.sequence(),
            input.required_time_lock_time(),
            input.required_height_lock_time(),
            None,
            input.coin().value().into_u64(),
            input.coin().format(),
            input.coin().scheme(),
            *input.coin().commitment(),
            input.body().map(<[u8]>::to_vec),
            BTreeMap::new(),
            BTreeMap::new(),
            BTreeMap::new(),
        )
    };
    assert_eq!(parse([0; 32], u32::MAX), Err(ParseError::NullPrevout));
    // Either half of the null outpoint alone names a coin.
    assert!(parse([0; 32], 0).is_ok());
    assert!(parse([2; 32], u32::MAX).is_ok());
}

/// Parsing preserves origin metadata for other parties, including paths we cannot derive.
#[test]
fn parsing_preserves_unusable_input_and_output_key_origins() {
    let (parts, _) = pczt(1, false);
    let bundle = parts.pq_transparent.unwrap();
    let input = &bundle.inputs()[0];
    let output = &bundle.outputs()[0];
    let input_pk = input.single_key_public_key().unwrap().to_vec();
    let output_pk = pq_key(CHANGE_SEED).0.public_key().to_vec();
    let parse = |key_origin: KeyOrigin| {
        let input = Input::parse(
            *input.prevout_txid().as_ref(),
            input.prevout_index(),
            input.sequence(),
            input.required_time_lock_time(),
            input.required_height_lock_time(),
            None,
            input.coin().value().into_u64(),
            input.coin().format(),
            input.coin().scheme(),
            *input.coin().commitment(),
            input.body().map(<[u8]>::to_vec),
            BTreeMap::new(),
            BTreeMap::from([(input_pk.clone(), key_origin.clone())]),
            BTreeMap::new(),
        )
        .unwrap();
        let output = Output::parse(
            output.txout().value().into_u64(),
            output.txout().format(),
            output.txout().scheme(),
            *output.txout().commitment(),
            None,
            BTreeMap::from([(output_pk.clone(), key_origin.clone())]),
            None,
            BTreeMap::new(),
        )
        .unwrap();
        assert_eq!(input.key_origins().get(&input_pk), Some(&key_origin));
        assert_eq!(output.key_origins().get(&output_pk), Some(&key_origin));
    };
    const LAST: u32 = (1 << 31) - 1;
    for (coin_type, account, index, scope, mode) in [(0, 0, 0, 0, 0), (LAST, LAST, LAST, 1, 1)] {
        parse(KeyOrigin::new(
            [0xf0; 32],
            333,
            alloc::vec![coin_type, account, scope, index],
            BONSAI_SCHEME,
            mode,
        ));
    }
    for bad in [
        KeyOrigin::new([0xf0; 32], 333, alloc::vec![], BONSAI_SCHEME, 0),
        KeyOrigin::new(
            [0xf0; 32],
            48,
            alloc::vec![1, 0, PQ_THRESHOLD_SCRIPT_TYPE, 2, 9],
            BONSAI_SCHEME,
            0,
        ),
        KeyOrigin::new(
            [0xf0; 32],
            333,
            alloc::vec![LAST + 1, 0, 0, 0],
            BONSAI_SCHEME,
            0,
        ),
        KeyOrigin::new(
            [0xf0; 32],
            333,
            alloc::vec![TEST_COIN_TYPE, LAST + 1, 0, 0],
            BONSAI_SCHEME,
            0,
        ),
        KeyOrigin::new(
            [0xf0; 32],
            333,
            alloc::vec![TEST_COIN_TYPE, 0, 0, LAST + 1],
            BONSAI_SCHEME,
            0,
        ),
        KeyOrigin::new(
            [0xf0; 32],
            333,
            alloc::vec![TEST_COIN_TYPE, u32::MAX, 0, u32::MAX],
            BONSAI_SCHEME,
            0,
        ),
        KeyOrigin::new(
            [0xf0; 32],
            333,
            alloc::vec![TEST_COIN_TYPE, 0, 2, 0],
            BONSAI_SCHEME,
            0,
        ),
        KeyOrigin::new([0xf0; 32], 333, alloc::vec![TEST_COIN_TYPE, 0, 0, 0], 0, 0),
        KeyOrigin::new([0xf0; 32], 333, alloc::vec![TEST_COIN_TYPE, 0, 0, 0], 2, 0),
        KeyOrigin::new(
            [0xf0; 32],
            333,
            alloc::vec![TEST_COIN_TYPE, 0, 0, 0],
            BONSAI_SCHEME,
            2,
        ),
    ] {
        parse(bad);
    }
}

/// An `input_script` must push the input's committed body last, minimally, whether `body`
/// is present or cleared.
#[test]
fn parsing_checks_that_a_script_sig_pushes_the_body_last() {
    let (parts, _) = pczt(2, false);
    let bundle = parts.pq_transparent.as_ref().unwrap();
    let input = &bundle.inputs()[0];
    let parse = |body: Option<Vec<u8>>, input_script: Vec<u8>| {
        Input::parse(
            *input.prevout_txid().as_ref(),
            input.prevout_index(),
            input.sequence(),
            input.required_time_lock_time(),
            input.required_height_lock_time(),
            Some(input_script),
            input.coin().value().into_u64(),
            input.coin().format(),
            input.coin().scheme(),
            *input.coin().commitment(),
            body,
            BTreeMap::new(),
            BTreeMap::new(),
            BTreeMap::new(),
        )
    };
    let signature = alloc::vec![0xaa; bonsai::SIGNATURE_BYTES];
    let input_script = script_sig_of(input, &signature).0.0;
    let body = input.body().unwrap().to_vec();
    assert!(parse(Some(body.clone()), input_script.clone()).is_ok());
    assert!(parse(None, input_script.clone()).is_ok());
    // `OP_1`, a script that pushes another input's body last, and a script that is not
    // push-only.
    let mut not_push_only = input_script.clone();
    not_push_only.push(0xac);
    for bad in [
        alloc::vec![0x51],
        script_sig_of(&bundle.inputs()[1], &signature).0.0,
        not_push_only,
    ] {
        assert_eq!(
            parse(Some(body.clone()), bad.clone()),
            Err(ParseError::InvalidInputScript)
        );
        assert_eq!(parse(None, bad), Err(ParseError::InvalidInputScript));
    }
}

/// Rebuilds `bundle` from its accessors through the parsers, as a PCZT format reading
/// the section back does.
fn reparse(bundle: &Bundle) -> Bundle {
    let inputs = bundle
        .inputs()
        .iter()
        .map(|input| {
            Input::parse(
                *input.prevout_txid().as_ref(),
                input.prevout_index(),
                input.sequence(),
                input.required_time_lock_time(),
                input.required_height_lock_time(),
                input.input_script().map(|s| s.0.0.clone()),
                input.coin().value().into_u64(),
                input.coin().format(),
                input.coin().scheme(),
                *input.coin().commitment(),
                input.body().map(<[u8]>::to_vec),
                input.partial_signatures().clone(),
                input.key_origins().clone(),
                input.proprietary().clone(),
            )
        })
        .collect::<Result<_, _>>()
        .unwrap();
    let outputs = bundle
        .outputs()
        .iter()
        .map(|output| {
            Output::parse(
                output.txout().value().into_u64(),
                output.txout().format(),
                output.txout().scheme(),
                *output.txout().commitment(),
                output.body().map(<[u8]>::to_vec),
                output.key_origins().clone(),
                output.user_address().map(alloc::string::String::from),
                output.proprietary().clone(),
            )
        })
        .collect::<Result<_, _>>()
        .unwrap();
    Bundle::parse(inputs, outputs).unwrap()
}

#[test]
fn the_section_round_trips_through_the_parsers() {
    let (mut parts, _) = pczt(2, false);
    let mut states = Vec::new();
    let change_pk = pq_key(CHANGE_SEED).0.public_key().to_vec();
    let change_body = ::transparent::pq::single_key::body(ParameterSet::Bonsai, &change_pk)
        .unwrap()
        .0;
    {
        let bundle = parts.pq_transparent.as_mut().unwrap();
        for (index, input) in bundle.inputs_mut().iter_mut().enumerate() {
            set_single_key_origin(input, key_origin(index as u32));
            input
                .set_required_height_lock_time(100 + index as u32)
                .unwrap();
            input
                .set_proprietary("wallet:note".into(), alloc::vec![index as u8])
                .unwrap();
        }
        // Scope 1 (internal/change) is valid in `KeyOrigin` per ZIP 374.
        let output = &mut bundle.outputs_mut()[0];
        output.set_body(change_body.clone()).unwrap();
        output
            .set_key_origin(
                &change_pk,
                KeyOrigin::new(
                    [0xf0; 32],
                    333,
                    alloc::vec![TEST_COIN_TYPE, 0, 1, 99],
                    BONSAI_SCHEME,
                    0,
                ),
            )
            .unwrap();
        output.set_user_address("utest1example".into());
        let reparsed = reparse(bundle);
        assert_eq!(
            reparsed.inputs()[1]
                .key_origins()
                .values()
                .next()
                .unwrap()
                .path(),
            key_origin(1).path()
        );
        let output_origin = reparsed.outputs()[0].key_origins().get(&change_pk).unwrap();
        assert_eq!(
            output_origin,
            &KeyOrigin::new(
                [0xf0; 32],
                333,
                alloc::vec![TEST_COIN_TYPE, 0, 1, 99],
                BONSAI_SCHEME,
                0
            )
        );
        assert_eq!(reparsed.outputs()[0].body(), Some(change_body.as_slice()));
        assert_eq!(reparsed.outputs()[0].user_address(), Some("utest1example"));
        states.push(bundle.clone());
    }
    parts.lock_time = 101;
    sign_pq(&mut parts, &[1]);
    states.push(parts.pq_transparent.clone().unwrap());
    sign_pq(&mut parts, &[0]);
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    bundle.finalize_spends(&tx).unwrap();
    assert_eq!(bundle.inputs()[0].required_height_lock_time(), Some(100));
    assert_eq!(bundle.inputs()[1].required_height_lock_time(), Some(101));
    assert!(bundle.inputs()[0].body().is_none());
    states.push(bundle.clone());
    for state in states {
        assert_eq!(reparse(&state), state);
    }
}

#[test]
fn invalid_fee_deltas_fail_before_signing() {
    use crate::transaction::v7::TransactionRuleError;

    for (fee, expected) in [
        (-1, TransactionRuleError::Unbalanced),
        (1, TransactionRuleError::FeePositive),
    ] {
        let (mut parts, _) = pczt(1, false);
        let mut tx = effects(&parts);
        tx.v7.as_mut().unwrap().value_deltas.fee = ZatBalance::const_from_i64(fee);
        let result = parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .sign::<_, Infallible>(&tx, |_| panic!("signing invalid transaction"));
        assert_matches!(result, Err(SignerError::TransactionRule(err)) if err == expected);
    }
}

#[test]
fn an_output_is_single_key_output_of_its_key_only() {
    let (parts, _) = pczt(1, false);
    let output = &parts.pq_transparent.as_ref().unwrap().outputs()[0];
    let change = pq_key(CHANGE_SEED).0.public_key();
    assert!(output.is_single_key_output_of(&change));
    assert!(!output.is_single_key_output_of(&pq_key(66).0.public_key()));
    assert!(!output.is_single_key_output_of(&change[..32]));
}

/// The payment summary lists what the transaction pays, as the builder was told to pay
/// it, and the fee the builder computed.
#[test]
fn the_payment_summary_shows_the_outputs_and_the_fee() {
    let recipient = TransparentAddress::PublicKeyHash([9; 20]);
    let paid = Zatoshis::const_from_u64(400_000);
    let (builder, signing_set, spent) = builder_paying(2, true, Some((recipient, paid)));
    #[allow(deprecated)]
    let fee = builder.get_fee(&zip317::FeeRule::standard()).unwrap();
    let (mut parts, _) = pczt_of((builder, signing_set, spent));
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let prepared = bundle.prepare_signing::<_, Infallible>(&tx).unwrap();
    let summary = prepared.payment_summary();

    // One transparent coin of 50,000 and PQ coins of 1,000,000 and 2,000,000.
    let input_total = Zatoshis::const_from_u64(3_050_000);
    let change = (input_total - paid - fee).unwrap();
    let (change_key, change_commitment) = pq_public(CHANGE_SEED);
    assert_eq!(summary.input_total(), input_total);
    assert_eq!(summary.fee(), fee);
    assert_eq!(summary.removed_from_circulation(), Zatoshis::ZERO);
    let outputs = summary.outputs();
    assert_eq!(outputs.len(), 2);
    assert_eq!(
        outputs[0].kind(),
        &PaymentOutputKind::Transparent(recipient.script().into())
    );
    assert_eq!(outputs[0].value(), paid);
    assert_eq!(
        outputs[1].kind(),
        &PaymentOutputKind::Pq {
            parameters: ParameterSet::Bonsai,
            commitment: change_commitment,
        }
    );
    assert_eq!(outputs[1].value(), change);

    // The change output pays the change key and no other; a legacy output pays no key.
    assert!(outputs[1].pays_single_key(&change_key));
    assert!(!outputs[1].pays_single_key(&pq_public(SEEDS[0]).0));
    assert!(!outputs[1].pays_single_key(&change_key[..32]));
    assert!(!outputs[0].pays_single_key(&change_key));

    // Signing goes on from the reviewed signer.
    prepared.sign(signer(&[0, 1])).unwrap();
    assert!(
        bundle
            .inputs()
            .iter()
            .all(|input| !input.partial_signatures().is_empty())
    );
}

/// Value the transaction removes from circulation is neither an output nor fee, and the
/// summary still balances.
#[test]
fn the_payment_summary_shows_value_removed_from_circulation() {
    let (mut parts, _) = pczt(1, false);
    let mut fields = v7_fields(&parts, parts.pq_transparent.as_ref());
    let removed = ZatBalance::const_from_i64(1_000);
    fields.value_deltas.fee = (fields.value_deltas.fee + removed).unwrap();
    fields.value_deltas.nsm = -removed;
    let full_fee = Zatoshis::try_from(
        -v7_fields(&parts, parts.pq_transparent.as_ref())
            .value_deltas
            .fee,
    )
    .unwrap();
    let tx = TransactionData::<PcztEffects>::from_parts_v7_with_pq(
        parts.consensus_branch_id,
        parts.lock_time,
        parts.expiry_height,
        None,
        None,
        None,
        None,
        fields,
        parts
            .pq_transparent
            .as_ref()
            .and_then(|b| b.extract_effects().unwrap()),
    )
    .unwrap();
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let prepared = bundle.prepare_signing::<_, Infallible>(&tx).unwrap();
    let summary = prepared.payment_summary();
    assert_eq!(
        summary.removed_from_circulation(),
        Zatoshis::const_from_u64(1_000)
    );
    assert_eq!(
        (summary.fee() + summary.removed_from_circulation()).unwrap(),
        full_fee
    );
    let outputs = summary
        .outputs()
        .iter()
        .map(|output| output.value())
        .sum::<Option<Zatoshis>>()
        .unwrap();
    assert_eq!(summary.input_total(), (outputs + full_fee).unwrap());
}

#[test]
fn the_payment_summary_refuses_coinbase() {
    let reward = super::miner_reward(0, 0);
    let coinbase =
        super::build_coinbase(super::coinbase_builder(super::v7_coinbase(0), reward)).unwrap();
    let (mut parts, _) = pczt(1, false);
    parts.expiry_height = coinbase.expiry_height();
    let bundle = parts.pq_transparent.as_mut().unwrap();
    bundle.inputs.clear();
    let output = &mut bundle.outputs[0].txout;
    *output = PqTxOut::new(
        Zatoshis::const_from_u64(reward),
        output.parameters().unwrap(),
        *output.commitment(),
    );
    let tx = effects_with_fields(&parts, coinbase.v7_fields().unwrap().clone());
    let bundle = parts.pq_transparent.as_mut().unwrap();
    assert_matches!(
        bundle.prepare_signing::<_, Infallible>(&tx),
        Err(SignerError::Unsummarizable)
    );
}

#[test]
fn the_payment_summary_checks_the_combined_input_limit() {
    use zcash_protocol::value::MAX_MONEY;

    // The output and first input cancel. The second coin pays the one-zatoshi fee.
    for first in [MAX_MONEY - 1, MAX_MONEY] {
        let (mut parts, _) = pczt(2, false);
        let bundle = parts.pq_transparent.as_mut().unwrap();
        for (input, value) in bundle.inputs.iter_mut().zip([first, 1]) {
            let coin = &mut input.coin;
            *coin = PqTxOut::new(
                Zatoshis::const_from_u64(value),
                coin.parameters().unwrap(),
                *coin.commitment(),
            );
        }
        let output = &mut bundle.outputs[0].txout;
        *output = PqTxOut::new(
            Zatoshis::const_from_u64(first),
            output.parameters().unwrap(),
            *output.commitment(),
        );
        let delta = ZatBalance::const_from_i64(1);
        let fields = V7Fields {
            value_deltas: ValueDeltas {
                transparent: delta,
                fee: -delta,
                ..ValueDeltas::default()
            },
            ..V7Fields::default()
        };
        let tx = effects_with_fields(&parts, fields);
        let prepared = parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .prepare_signing::<_, Infallible>(&tx);
        if first == MAX_MONEY {
            assert_matches!(prepared, Err(SignerError::Unsummarizable));
        } else {
            assert_eq!(
                prepared.unwrap().payment_summary().input_total().into_u64(),
                MAX_MONEY
            );
        }
    }
}

/// A PCZT whose transaction does not match its PQ section, or whose claimed coin values
/// do not match the value pool delta, never gets as far as a summary.
#[test]
fn a_mismatched_pczt_has_no_payment_summary() {
    let (mut parts, _) = pczt(2, false);
    let (other, _) = pczt(1, false);
    let tx = effects(&other);
    assert_matches!(
        parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .prepare_signing::<_, Infallible>(&tx),
        Err(SignerError::EffectsMismatch)
    );

    let (mut parts, _) = pczt(1, true);
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let coin = &mut bundle.inputs[0].coin;
    *coin = PqTxOut::new(
        (coin.value() + Zatoshis::const_from_u64(1)).unwrap(),
        coin.parameters().unwrap(),
        *coin.commitment(),
    );
    assert_matches!(
        bundle.prepare_signing::<_, Infallible>(&tx),
        Err(SignerError::TransparentDeltaMismatch)
    );
}

#[test]
fn the_signer_checks_claimed_coin_values_before_signing() {
    let (mut parts, _) = pczt(1, true);
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let coin = &mut bundle.inputs[0].coin;
    *coin = PqTxOut::new(
        (coin.value() + Zatoshis::const_from_u64(1)).unwrap(),
        coin.parameters().unwrap(),
        *coin.commitment(),
    );
    let result = bundle.sign::<_, Infallible>(&tx, |_| panic!("signing invalid transaction"));
    assert_matches!(result, Err(SignerError::TransparentDeltaMismatch));
}

#[test]
fn the_signer_checks_for_repeated_legacy_and_pq_outpoints() {
    let (mut parts, _) = pczt(1, true);
    let legacy = OutPoint::new([1; 32], 0);
    let input = &mut parts.pq_transparent.as_mut().unwrap().inputs[0];
    input.prevout_txid = zcash_protocol::TxId::from_bytes(*legacy.hash());
    input.prevout_index = legacy.n();
    let tx = effects(&parts);
    let result = parts
        .pq_transparent
        .as_mut()
        .unwrap()
        .sign::<_, Infallible>(&tx, |_| panic!("signing invalid transaction"));
    // The v7 transaction rules see the repeated outpoint before the Signer's own pass.
    assert_matches!(
        result,
        Err(SignerError::TransactionRule(
            crate::transaction::v7::TransactionRuleError::DuplicatePrevout
        ))
    );
}

#[test]
fn both_finalizers_reject_an_outpoint_shared_by_legacy_and_pq() {
    let (mut parts, _) = pczt(1, true);
    let input = &mut parts.pq_transparent.as_mut().unwrap().inputs[0];
    let legacy = OutPoint::new([1; 32], 0);
    input.prevout_txid = zcash_protocol::TxId::from_bytes(*legacy.hash());
    input.prevout_index = legacy.n();
    // A custom body that succeeds without signatures isolates the transaction-level failure.
    let body = alloc::vec![0x51];
    input.coin = PqTxOut::new(
        input.coin.value(),
        ParameterSet::Bonsai,
        ::transparent::pq::output::commitment_to(&body),
    );
    input.body = Some(body);
    let script = Script(zcash_script::script::Code(alloc::vec![1, 0x51]));
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let before = bundle.clone();
    let error = SpendFinalizerError::TransactionRule(
        crate::transaction::v7::TransactionRuleError::DuplicatePrevout,
    );
    assert_eq!(
        bundle.finalize_input_with_script(&tx, 0, script.clone()),
        Err(error.clone())
    );
    assert_eq!(*bundle, before);

    bundle.inputs[0].input_script = Some(script);
    let before = bundle.clone();
    assert_eq!(bundle.finalize_spends(&tx), Err(error));
    assert_eq!(*bundle, before);
}

#[test]
fn updater_checks_the_full_path_before_replacing_an_origin() {
    let (mut parts, _) = pczt(1, false);
    let input = &mut parts.pq_transparent.as_mut().unwrap().inputs_mut()[0];
    let key = input.single_key_public_key().unwrap().to_vec();
    let origin = |zip, path| KeyOrigin::new([0; 32], zip, path, BONSAI_SCHEME, 0);
    for path in [alloc::vec![1, 9], alloc::vec![1, 2, 3, 4, 5, 6, 7, 8]] {
        let valid = origin(12345, path);
        input.set_key_origin(&key, valid.clone()).unwrap();
        assert_eq!(input.key_origins()[&key], valid);
    }
    let previous = input.key_origins().clone();
    for invalid in [
        origin(12345, alloc::vec![]),
        origin(12345, alloc::vec![1]),
        origin(12345, alloc::vec![1; 9]),
        origin(12345, alloc::vec![1, 0, 0, 0, 1 << 31, 0]),
        origin(333, alloc::vec![1, 0, 0]),
        origin(333, alloc::vec![1, 0, 0, 0, 9]),
        origin(333, alloc::vec![1, 0, 2, 9]),
        origin(48, alloc::vec![1, 0, PQ_THRESHOLD_SCRIPT_TYPE, 9]),
        origin(48, alloc::vec![1, 0, PQ_THRESHOLD_SCRIPT_TYPE, 2, 9]),
        origin(48, alloc::vec![1, 0, PQ_THRESHOLD_SCRIPT_TYPE, 1, 1 << 31]),
        origin(48, alloc::vec![1, 0, PQ_THRESHOLD_SCRIPT_TYPE, 0, 9, 0]),
    ] {
        assert_eq!(
            input.set_key_origin(&key, invalid),
            Err(ParseError::InvalidKeyOrigin)
        );
        assert_eq!(input.key_origins(), &previous);
    }
}

#[test]
fn key_origin_updates_preserve_the_previous_value_on_error() {
    let (mut parts, _) = pczt(1, false);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let public_key = bundle.inputs()[0].single_key_public_key().unwrap().to_vec();
    let output_pk = pq_key(CHANGE_SEED).0.public_key().to_vec();
    let last = (1 << 31) - 1;
    let valid = KeyOrigin::new(
        [0; 32],
        333,
        alloc::vec![last, last, 1, last],
        BONSAI_SCHEME,
        0,
    );
    bundle.inputs_mut()[0]
        .set_key_origin(&public_key, valid.clone())
        .unwrap();
    bundle.outputs_mut()[0]
        .set_key_origin(&output_pk, valid.clone())
        .unwrap();
    for (coin_type, account, index) in [
        (last + 1, 0, 0),
        (u32::MAX, 0, 0),
        (0, last + 1, 0),
        (0, 0, last + 1),
    ] {
        let invalid = KeyOrigin::new(
            [0; 32],
            333,
            alloc::vec![coin_type, account, 0, index],
            BONSAI_SCHEME,
            0,
        );
        assert_eq!(
            bundle.inputs_mut()[0].set_key_origin(&public_key, invalid.clone()),
            Err(ParseError::InvalidKeyOrigin)
        );
        assert_eq!(
            bundle.outputs_mut()[0].set_key_origin(&output_pk, invalid),
            Err(ParseError::InvalidKeyOrigin)
        );
        assert_eq!(
            bundle.inputs()[0].key_origins().get(&public_key),
            Some(&valid)
        );
        assert_eq!(
            bundle.outputs()[0].key_origins().get(&output_pk),
            Some(&valid)
        );
    }
}

/// Property tests: the order in which a transaction's PQ signatures arrive does not change
/// the transaction. They keep their slow fixtures in `std` statics.
#[cfg(feature = "std")]
mod order {
    use std::sync::OnceLock;

    use proptest::prelude::*;

    use super::*;

    /// The number of PQ inputs of the transaction below, each signed by its own key.
    const INPUTS: usize = SEEDS.len();

    /// The signature of each PQ input of `builder(INPUTS, true)`'s transaction, in input
    /// order, and that transaction's bytes once the external signing path applies them.
    /// They are made once: a Bonsai signature takes most of a second in an unoptimized
    /// test build.
    fn signed() -> &'static (Vec<Vec<u8>>, Vec<u8>) {
        static SIGNED: OnceLock<(Vec<Vec<u8>>, Vec<u8>)> = OnceLock::new();
        SIGNED.get_or_init(|| {
            let (builder, signing_set, _) = builder(INPUTS, true);
            let mut unsigned = build_for_signing(builder, &signing_set);
            let requests = unsigned.pq_signing_requests().to_vec();
            assert!(
                requests
                    .iter()
                    .enumerate()
                    .all(|(index, request)| request.pq_input() == index)
            );
            let signatures: Vec<_> = requests
                .iter()
                .map(|request| bonsai_sign(SEEDS[request.pq_input()], request))
                .collect();
            unsigned
                .apply_pq_signatures(requests.iter().map(|r| r.id()).zip(signatures.clone()))
                .unwrap();
            (signatures, bytes(unsigned.finish().unwrap().transaction()))
        })
    }

    /// An order of the PQ inputs, and after each input whether the signatures gathered so
    /// far are applied in one call.
    fn arb_batches() -> impl Strategy<Value = (Vec<usize>, Vec<bool>)> {
        (
            Just((0..INPUTS).collect::<Vec<_>>()).prop_shuffle(),
            proptest::collection::vec(any::<bool>(), INPUTS),
        )
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(16))]

        /// External signatures applied in any order, in one call or over several, give the
        /// same transaction.
        #[test]
        fn external_signatures_give_one_transaction_in_any_order(
            (order, apply_after) in arb_batches(),
        ) {
            let (signatures, expected) = signed();
            let (builder, signing_set, _) = builder(INPUTS, true);
            let mut unsigned = build_for_signing(builder, &signing_set);
            let ids: Vec<_> = unsigned.pq_signing_requests().iter().map(|r| r.id()).collect();
            let mut batch = Vec::new();
            for (position, &input) in order.iter().enumerate() {
                batch.push((ids[input], signatures[input].clone()));
                if apply_after[position] || position + 1 == order.len() {
                    unsigned.apply_pq_signatures(batch.drain(..)).unwrap();
                }
            }
            prop_assert_eq!(&bytes(unsigned.finish().unwrap().transaction()), expected);
        }
    }

    /// The unsigned PQ section of `pczt(INPUTS, true)`, and each input's signature and the
    /// `scriptSig` the Spend Finalizer writes from it.
    struct Sections {
        unsigned: Bundle,
        signatures: Vec<Vec<u8>>,
        script_sigs: Vec<Script>,
    }

    fn sections() -> &'static Sections {
        static SECTIONS: OnceLock<Sections> = OnceLock::new();
        SECTIONS.get_or_init(|| {
            let (mut parts, _) = pczt(INPUTS, true);
            let unsigned = parts.pq_transparent.clone().unwrap();
            // The PCZT Signer checks each signature against its own digest, so this also
            // checks that the builder and the PCZT sign the same digests.
            let tx = effects(&parts);
            let (signatures, _) = signed();
            let signed = parts.pq_transparent.as_mut().unwrap();
            signed
                .sign::<_, Infallible>(&tx, |request| {
                    Ok(Some(signatures[request.pq_input()].clone()))
                })
                .unwrap();
            signed.finalize_spends(&tx).unwrap();
            Sections {
                unsigned,
                signatures: signatures.clone(),
                script_sigs: signed
                    .inputs()
                    .iter()
                    .map(|input| input.input_script().unwrap().clone())
                    .collect(),
            }
        })
    }

    /// The number of partial sections the Combiner merges.
    const PARTIALS: usize = 3;

    /// Which partial sections hold each optional field of one input: bit `j` of each mask
    /// is partial section `j`. A field that no section holds stays unset.
    #[derive(Clone, Debug)]
    struct Holders {
        signature: u8,
        script_sig: u8,
        key_origin: u8,
        note: u8,
    }

    fn arb_holders() -> impl Strategy<Value = Holders> {
        let mask = || 0u8..(1 << PARTIALS);
        (mask(), mask(), mask(), mask()).prop_map(|(signature, script_sig, key_origin, note)| {
            Holders {
                signature,
                script_sig,
                key_origin,
                note,
            }
        })
    }

    /// The section holding the fields that `holds(mask)` selects, for every input, and
    /// a key origin on the change output if `holds(output_origin)`.
    fn section(holders: &[Holders], output_origin: u8, holds: impl Fn(u8) -> bool) -> Bundle {
        let sections = sections();
        let mut bundle = sections.unsigned.clone();
        for (index, (input, holders)) in bundle.inputs.iter_mut().zip(holders).enumerate() {
            if holds(holders.signature) {
                set_single_signature(input, Some(sections.signatures[index].clone()));
            }
            if holds(holders.script_sig) {
                input.input_script = Some(sections.script_sigs[index].clone());
            }
            if holds(holders.key_origin) {
                set_single_key_origin(input, key_origin(index as u32));
            }
            if holds(holders.note) {
                input
                    .set_proprietary("wallet:note".into(), alloc::vec![index as u8])
                    .unwrap();
            }
        }
        if holds(output_origin) {
            let output_pk = pq_public(CHANGE_SEED).0.to_vec();
            bundle.outputs[0]
                .set_key_origin(&output_pk, key_origin(99))
                .unwrap();
        }
        bundle
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        /// Partial sections that each hold some of the signatures, `scriptSig`s, key
        /// origins and proprietary fields merge, in any order, into the section that holds
        /// all of them. Every section, partial or merged, reads back through the parsers
        /// as itself.
        #[test]
        fn partial_sections_merge_in_any_order(
            holders in proptest::collection::vec(arb_holders(), INPUTS),
            output_origin in 0u8..(1 << PARTIALS),
            order in Just((0..PARTIALS).collect::<Vec<_>>()).prop_shuffle(),
        ) {
            let partials: Vec<_> = (0..PARTIALS)
                .map(|j| section(&holders, output_origin, |mask| mask >> j & 1 == 1))
                .collect();
            let all = section(&holders, output_origin, |mask| mask != 0);

            let mut merged = Some(partials[order[0]].clone());
            for &j in &order[1..] {
                merged = merged.and_then(|m| m.merge(partials[j].clone()));
            }
            prop_assert_eq!(merged.as_ref(), Some(&all));

            for section in partials.iter().chain([&all]) {
                prop_assert_eq!(&reparse(section), section);
            }
        }
    }
}

/// Spending a coin that a 2-of-3 threshold of cosigners controls, through the PCZT
/// workflow of ZIP 48: one cosigner builds the PCZT, each signs a copy of it, and the
/// copies are combined, finalized and extracted.
mod threshold {
    use super::*;
    use ::transparent::pq::threshold::Threshold;

    /// The seeds of the three cosigners' keys for this address.
    const COSIGNERS: [u8; 3] = [11, 12, 13];

    /// The value of the threshold coin.
    const VALUE: u64 = 2_000_000;

    fn public_key(seed: u8) -> Vec<u8> {
        pq_public(seed).0.to_vec()
    }

    fn two_of_three() -> Threshold {
        let keys = COSIGNERS.map(public_key);
        Threshold::sorted(ParameterSet::Bonsai, 2, keys.iter().map(Vec::as_slice)).unwrap()
    }

    #[test]
    fn unsorted_threshold_requires_custom_finalization() {
        let mut parts = threshold_pczt();
        let mut body = two_of_three().body().0;
        // Each key push is followed by its checking opcode. Swap only the key bytes.
        let key_len = bonsai::PUBLIC_KEY_BYTES;
        let (first, second) = body.split_at_mut(key_len + 2);
        first[1..=key_len].swap_with_slice(&mut second[1..=key_len]);
        let input = &mut parts.pq_transparent.as_mut().unwrap().inputs[0];
        input.coin = PqTxOut::new(
            input.coin.value(),
            ParameterSet::Bonsai,
            ::transparent::pq::output::commitment_to(&body),
        );
        let coin = input.coin;
        let threshold = Threshold::from_body(ParameterSet::Bonsai, &body).unwrap();
        input.body = Some(body);
        assert_eq!(sign_as(&mut parts, &COSIGNERS[..2]), 2);
        let tx = effects(&parts);
        let bundle = parts.pq_transparent.as_mut().unwrap();
        assert_eq!(
            bundle.finalize_spends(&tx),
            Err(SpendFinalizerError::UnsupportedBody(0))
        );
        let signatures = bundle.inputs()[0].partial_signatures();
        let script = threshold
            .script_sig(|key| signatures.get(key).map(Vec::as_slice))
            .unwrap();
        bundle
            .finalize_input_with_script(&tx, 0, Script(script))
            .unwrap();
        assert_verifies(&round_trip(&extract(&parts)), &[], &[coin]);
    }

    /// The coin the threshold controls.
    fn coin() -> PqTxOut {
        PqTxOut::new(
            Zatoshis::const_from_u64(VALUE),
            ParameterSet::Bonsai,
            two_of_three().commitment(),
        )
    }

    /// A builder spending the threshold coin, with its change back to the same address.
    fn threshold_builder() -> Builder<LocalNetwork, ()> {
        let mut builder = Builder::new(network(), NU8.into(), standard(None));
        builder
            .add_transparent_pq_threshold_input::<Infallible>(
                &two_of_three(),
                OutPoint::new([4; 32], 0),
                coin(),
            )
            .unwrap();
        #[allow(deprecated)]
        let fee = builder.get_fee(&zip317::FeeRule::standard()).unwrap();
        builder
            .add_transparent_pq_output::<Infallible>(
                ParameterSet::Bonsai,
                &two_of_three().commitment(),
                Zatoshis::from_u64(VALUE - fee.into_u64()).unwrap(),
            )
            .unwrap();
        builder
    }

    /// The PCZT that the proposing cosigner builds and sends to the others.
    fn threshold_pczt() -> PcztParts<LocalNetwork> {
        pczt_of((
            threshold_builder(),
            TransparentSigningSet::new(),
            Spent {
                transparent: Vec::new(),
                pq: alloc::vec![coin()],
            },
        ))
        .0
    }

    /// Signs `parts` as the cosigners holding the keys of `seeds` do, and returns how many
    /// signatures they were asked for.
    fn sign_as(parts: &mut PcztParts<LocalNetwork>, seeds: &[u8]) -> usize {
        let tx = effects(parts);
        let mut asked = 0;
        parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .sign(&tx, |request| {
                let seed = seeds
                    .iter()
                    .find(|seed| public_key(**seed) == request.public_key());
                asked += usize::from(seed.is_some());
                Ok::<_, Infallible>(seed.map(|seed| bonsai_sign(*seed, request)))
            })
            .unwrap();
        asked
    }

    #[test]
    fn two_cosigners_sign_their_own_copies_and_the_combined_spend_verifies() {
        let mut first = threshold_pczt();
        let mut third = threshold_pczt();
        sign_as(&mut first, &[COSIGNERS[0]]);
        sign_as(&mut third, &[COSIGNERS[2]]);

        let mut first = first;
        let first_bundle = first.pq_transparent.take().unwrap();
        let third_bundle = third.pq_transparent.take().unwrap();
        let input = &first_bundle.inputs()[0];
        assert_eq!(input.signing_keys().unwrap().0, 2);
        assert_eq!(input.partial_signatures().len(), 1);
        assert!(
            input
                .partial_signatures()
                .contains_key(&public_key(COSIGNERS[0]))
        );
        // Each cosigner's wallet checks that change goes back to the address being spent.
        assert!(first_bundle.output_is_change_to(0, &two_of_three()));

        // One signature is not enough to finalize.
        let mut alone = first_bundle.clone();
        assert_eq!(
            finalize_pq(&first, &mut alone),
            Err(SpendFinalizerError::MissingSignature(0))
        );
        assert_eq!(alone, first_bundle);

        // The copies combine, in either order, into one holding both signatures, which
        // reads back through the parsers as itself.
        let merged = first_bundle.clone().merge(third_bundle.clone()).unwrap();
        assert_eq!(third_bundle.merge(first_bundle).unwrap(), merged);
        assert_eq!(merged.inputs()[0].partial_signatures().len(), 2);
        assert_eq!(reparse(&merged), merged);

        let mut finalized = merged;
        finalize_pq(&first, &mut finalized).unwrap();
        let input = &finalized.inputs()[0];
        assert!(input.body().is_none());
        assert!(input.partial_signatures().is_empty());
        assert_eq!(
            input.input_script().unwrap().0.0.len(),
            two_of_three().script_sig_len()
        );
        assert_eq!(reparse(&finalized), finalized);

        first.pq_transparent = Some(finalized);
        let tx = round_trip(&extract(&first));
        assert_verifies(&tx, &[], &[coin()]);
    }

    #[test]
    fn standard_threshold_uses_the_first_signed_positions() {
        let mut parts = threshold_pczt();
        let mut other = threshold_pczt();
        sign_as(&mut parts, &COSIGNERS[..2]);
        sign_as(&mut other, &COSIGNERS[2..]);
        let merged = parts
            .pq_transparent
            .take()
            .unwrap()
            .merge(other.pq_transparent.take().unwrap())
            .unwrap();
        parts.pq_transparent = Some(merged);
        let tx = effects(&parts);
        let bundle = parts.pq_transparent.as_mut().unwrap();
        let threshold = two_of_three();
        let keys: Vec<_> = threshold.keys().collect();
        let sigs = bundle.inputs()[0].partial_signatures();
        assert_eq!(sigs.len(), 3);
        let script_omitting = |omitted: &[u8]| {
            Script(
                threshold
                    .script_sig(|key| {
                        if key == omitted {
                            None
                        } else {
                            sigs.get(key).map(Vec::as_slice)
                        }
                    })
                    .unwrap(),
            )
        };
        let first_two = script_omitting(keys[2]);
        let last_two = script_omitting(keys[0]);

        let mut redacted = bundle.clone();
        redacted.inputs_mut()[0].clear_body();
        let before = redacted.clone();
        assert_eq!(
            redacted.finalize_input_with_script(&tx, 0, last_two),
            Err(SpendFinalizerError::StandardBody(0))
        );
        assert_eq!(redacted, before);
        bundle.finalize_spends(&tx).unwrap();
        assert_eq!(bundle.inputs()[0].input_script(), Some(&first_two));
        assert_verifies(&round_trip(&extract(&parts)), &[], &[coin()]);
    }

    /// A signer that holds more keys than the threshold needs is asked for only as many
    /// signatures as it requires: a third would be wasted, and would break the count.
    #[test]
    fn a_signer_is_not_asked_past_the_threshold() {
        let mut parts = threshold_pczt();
        assert_eq!(sign_as(&mut parts, &COSIGNERS), 2);
        let tx = effects(&parts);
        let bundle = parts.pq_transparent.as_mut().unwrap();
        assert_eq!(bundle.inputs()[0].partial_signatures().len(), 2);
        bundle.finalize_spends(&tx).unwrap();
        let tx = round_trip(&extract(&parts));
        assert_verifies(&tx, &[], &[coin()]);

        // A cosigner that comes later is not asked at all.
        let mut parts = threshold_pczt();
        sign_as(&mut parts, &COSIGNERS[..2]);
        assert_eq!(sign_as(&mut parts, &[COSIGNERS[2]]), 0);
    }

    /// A copy holding a forged signature under the first key, with the right length, and
    /// a copy holding valid signatures under the other two keys, as `signers` names them.
    /// Parsing and combining cannot tell the forged one from a valid one.
    fn forged_and_signed(signers: &[usize]) -> (PcztParts<LocalNetwork>, Bundle, Bundle) {
        let keys: Vec<Vec<u8>> = two_of_three().keys().map(<[u8]>::to_vec).collect();
        let seed_of = |key: &[u8]| {
            *COSIGNERS
                .iter()
                .find(|seed| public_key(**seed) == key)
                .unwrap()
        };
        let mut parts = threshold_pczt();
        let mut forged = parts.pq_transparent.clone().unwrap();
        forged.inputs[0]
            .partial_signatures
            .insert(keys[0].clone(), alloc::vec![0xaa; bonsai::SIGNATURE_BYTES]);
        let forged = reparse(&forged);
        let seeds: Vec<u8> = signers.iter().map(|&index| seed_of(&keys[index])).collect();
        sign_as(&mut parts, &seeds);
        let signed = parts.pq_transparent.take().unwrap();
        (parts, forged, signed)
    }

    /// The Spend Finalizer uses only the signatures that verify, so a forged signature under
    /// the first key does not take the place of a valid one, and the spend verifies.
    #[test]
    fn a_forged_signature_does_not_displace_a_valid_one() {
        let (mut parts, forged, signed) = forged_and_signed(&[1, 2]);
        let mut merged = forged.merge(signed).unwrap();
        assert_eq!(merged.inputs()[0].partial_signatures().len(), 3);

        finalize_pq(&parts, &mut merged).unwrap();
        let input = &merged.inputs()[0];
        assert!(input.body().is_none());
        assert!(input.partial_signatures().is_empty());
        assert_eq!(
            input.input_script().unwrap().0.0.len(),
            two_of_three().script_sig_len()
        );
        parts.pq_transparent = Some(merged);
        let tx = round_trip(&extract(&parts));
        assert_verifies(&tx, &[], &[coin()]);
    }

    /// With a forged signature and fewer valid ones than the threshold requires, the Spend
    /// Finalizer refuses the input and changes nothing.
    #[test]
    fn a_forged_signature_does_not_count_toward_the_threshold() {
        let (parts, forged, signed) = forged_and_signed(&[1]);
        let mut merged = forged.merge(signed).unwrap();
        assert_eq!(merged.inputs()[0].partial_signatures().len(), 2);
        let before = merged.clone();
        assert_eq!(
            finalize_pq(&parts, &mut merged),
            Err(SpendFinalizerError::MissingSignature(0))
        );
        assert_eq!(merged, before);
    }

    /// Two copies that hold different signatures for one key do not combine, whichever
    /// the Combiner sees first: it cannot tell which one verifies.
    #[test]
    fn copies_with_different_signatures_for_one_key_do_not_combine() {
        let mut signed = threshold_pczt();
        sign_as(&mut signed, &[COSIGNERS[0]]);
        let signed = signed.pq_transparent.unwrap();
        let mut other = signed.clone();
        let key = public_key(COSIGNERS[0]);
        other.inputs[0]
            .partial_signatures
            .insert(key, alloc::vec![0xaa; bonsai::SIGNATURE_BYTES]);
        assert_eq!(signed.clone().merge(other.clone()), None);
        assert_eq!(other.merge(signed), None);
    }

    /// A signature or key origin for a key the body does not name is refused, by the
    /// parser and by the Updater.
    #[test]
    fn keys_outside_the_threshold_are_refused() {
        let mut parts = threshold_pczt();
        sign_as(&mut parts, &[COSIGNERS[0]]);
        let bundle = parts.pq_transparent.as_mut().unwrap();
        let outsider = public_key(SEEDS[0]);
        let origin = KeyOrigin::new(
            [0xf0; 32],
            48,
            alloc::vec![TEST_COIN_TYPE, 0, PQ_THRESHOLD_SCRIPT_TYPE, 0, 0],
            BONSAI_SCHEME,
            0,
        );
        assert_eq!(
            bundle.inputs_mut()[0].set_key_origin(&outsider, origin.clone()),
            Err(ParseError::UnknownKey)
        );
        bundle.inputs_mut()[0]
            .set_key_origin(&public_key(COSIGNERS[1]), origin)
            .unwrap();

        let input = &bundle.inputs()[0];
        let parse = |signatures: BTreeMap<Vec<u8>, Vec<u8>>| {
            Input::parse(
                *input.prevout_txid().as_ref(),
                input.prevout_index(),
                input.sequence(),
                input.required_time_lock_time(),
                input.required_height_lock_time(),
                None,
                input.coin().value().into_u64(),
                input.coin().format(),
                input.coin().scheme(),
                *input.coin().commitment(),
                input.body().map(<[u8]>::to_vec),
                signatures,
                input.key_origins().clone(),
                BTreeMap::new(),
            )
        };
        assert_eq!(
            parse(input.partial_signatures().clone()).as_ref(),
            Ok(input)
        );
        let mut foreign = input.partial_signatures().clone();
        foreign.insert(outsider, alloc::vec![0xaa; bonsai::SIGNATURE_BYTES]);
        assert_eq!(parse(foreign), Err(ParseError::UnknownKey));
    }

    /// The index of the threshold address the coin pays, in every cosigner's ZIP 48 tree.
    const ADDRESS_INDEX: u32 = 0;

    /// The seed fingerprint of the cosigner holding the key of `seed`.
    fn fingerprint(seed: u8) -> [u8; 32] {
        [seed; 32]
    }

    /// Where the key of the cosigner holding `seed` comes from: its ZIP 48 key at `index`.
    fn threshold_origin(seed: u8, index: u32) -> KeyOrigin {
        KeyOrigin::new(
            fingerprint(seed),
            48,
            alloc::vec![TEST_COIN_TYPE, 0, PQ_THRESHOLD_SCRIPT_TYPE, 0, index],
            BONSAI_SCHEME,
            0,
        )
    }

    #[test]
    fn zip48_origins_preserve_both_branches_for_the_signer() {
        let mut parts = threshold_pczt();
        let tx = effects(&parts);
        let bundle = parts.pq_transparent.as_mut().unwrap();
        let seed = COSIGNERS[0];
        let key = public_key(seed);
        for branch in [0, 1] {
            let origin = KeyOrigin::new(
                fingerprint(seed),
                48,
                alloc::vec![TEST_COIN_TYPE, 0, PQ_THRESHOLD_SCRIPT_TYPE, branch, 9],
                BONSAI_SCHEME,
                0,
            );
            bundle.inputs_mut()[0]
                .set_key_origin(&key, origin.clone())
                .unwrap();
            bundle.outputs_mut()[0]
                .set_key_origin(&key, origin.clone())
                .unwrap();
            let mut parsed = reparse(bundle);
            assert_eq!(parsed.outputs()[0].key_origins()[&key], origin);
            let mut requested = Vec::new();
            parsed
                .sign_by_origin(&tx, &fingerprint(seed), TEST_COIN_TYPE, |_, origin| {
                    requested.push(origin.clone());
                    Ok::<_, Infallible>(None)
                })
                .unwrap();
            assert_eq!(requested, [origin]);
            assert!(parsed.inputs()[0].partial_signatures().is_empty());
        }
    }

    /// Derive directly from the recorded ZIP 48 path, including the change level.
    #[test]
    fn zip48_origin_preserves_script_type_and_nonzero_address_index() {
        use zip32::{
            ChildIndex,
            registered::{PathElement, cryptovalue_from_subpath},
        };

        let origin = threshold_origin(COSIGNERS[0], 9);
        let tag = [origin.scheme(), origin.mode()];
        let (&index, prefix) = origin.path().split_last().unwrap();
        let mut path: Vec<_> = prefix
            .iter()
            .map(|&i| PathElement::new(ChildIndex::hardened(i), &[]))
            .collect();
        path.push(PathElement::new(ChildIndex::hardened(index), &tag));
        let seed: Vec<u8> = (0..32).collect();
        let material = cryptovalue_from_subpath(
            b"Zcash PQ transparent keys",
            &seed,
            origin.zip_number().try_into().unwrap(),
            &path,
        )
        .unwrap();
        // Same independent Testnet vector as wallet-libraries' ZIP 48 derivation test.
        let digest = blake2b_simd::Params::new()
            .hash_length(32)
            .hash(&material[..60]);
        assert_eq!(
            digest.to_hex().as_str(),
            "ad11148ef12938510bfa5eda7211c627d5e05cb6040b5e976283c3ae5989f902"
        );
    }

    /// The seed of the key that the cosigner holding `seed` derives at `origin`.
    ///
    /// This stands in for ZIP 48 and ZIP 333 derivation: the cosigner's ZIP 48 key at the
    /// address index is its key in the threshold, and every other origin gives another key,
    /// as a real derivation does.
    fn derive(seed: u8, origin: &KeyOrigin) -> u8 {
        match (origin.zip_number(), origin.path()) {
            (48, [_, _, PQ_THRESHOLD_SCRIPT_TYPE, 0, ADDRESS_INDEX]) => seed,
            _ => seed + 100,
        }
    }

    /// Records each cosigner's key origin for its key, as an Updater does.
    fn set_threshold_origins(parts: &mut PcztParts<LocalNetwork>, index: u32) {
        let input = &mut parts.pq_transparent.as_mut().unwrap().inputs_mut()[0];
        for seed in COSIGNERS {
            input
                .set_key_origin(&public_key(seed), threshold_origin(seed, index))
                .unwrap();
        }
    }

    /// Signs `parts` as the cosigner holding `seed` does when it finds its keys by their
    /// origins alone: it derives at each origin with its seed fingerprint, and signs only
    /// if the derived key is the one the request names. Returns how many it signed.
    fn sign_by_origin_as(parts: &mut PcztParts<LocalNetwork>, seed: u8) -> usize {
        let tx = effects(parts);
        let mut signed = 0;
        parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .sign_by_origin(
                &tx,
                &fingerprint(seed),
                TEST_COIN_TYPE,
                |request, origin| {
                    let derived = derive(seed, origin);
                    if public_key(derived) != request.public_key() {
                        return Ok::<_, Infallible>(None);
                    }
                    signed += 1;
                    Ok(Some(bonsai_sign(derived, request)))
                },
            )
            .unwrap();
        signed
    }

    /// Parses a copy of `input` with `key_origins` in place of its own.
    fn parse_with_origins(
        input: &Input,
        key_origins: BTreeMap<Vec<u8>, KeyOrigin>,
    ) -> Result<Input, ParseError> {
        Input::parse(
            *input.prevout_txid().as_ref(),
            input.prevout_index(),
            input.sequence(),
            input.required_time_lock_time(),
            input.required_height_lock_time(),
            input.input_script().map(|script| script.0.0.clone()),
            input.coin().value().into_u64(),
            input.coin().format(),
            input.coin().scheme(),
            *input.coin().commitment(),
            input.body().map(<[u8]>::to_vec),
            input.partial_signatures().clone(),
            key_origins,
            BTreeMap::new(),
        )
    }

    /// Cosigners that hold only their seeds find their keys through the ZIP 48 key origins
    /// in the PCZT, and the combined spend verifies. A signer whose seed has no origin in
    /// the section is asked for nothing.
    #[test]
    fn cosigners_sign_by_their_zip48_key_origins_alone() {
        let mut proposed = threshold_pczt();
        set_threshold_origins(&mut proposed, ADDRESS_INDEX);
        let origins = proposed.pq_transparent.as_ref().unwrap().inputs()[0]
            .key_origins()
            .clone();
        assert_eq!(origins.len(), 3);
        for origin in origins.values() {
            assert_eq!(origin.zip_number(), 48);
            assert_eq!(
                origin.path(),
                &[
                    TEST_COIN_TYPE,
                    0,
                    PQ_THRESHOLD_SCRIPT_TYPE,
                    0,
                    ADDRESS_INDEX
                ]
            );
        }

        let mut outsider = threshold_pczt();
        set_threshold_origins(&mut outsider, ADDRESS_INDEX);
        let tx = effects(&outsider);
        outsider
            .pq_transparent
            .as_mut()
            .unwrap()
            .sign_by_origin::<_, Infallible>(&tx, &fingerprint(SEEDS[0]), TEST_COIN_TYPE, |_, _| {
                panic!("called a signer whose seed fingerprint matches no key origin")
            })
            .unwrap();
        // A matching seed fingerprint with a mismatched coin_type is also never called
        // (ZIP 374: PqKeyOrigin.coin_type must equal Global.coin_type).
        outsider
            .pq_transparent
            .as_mut()
            .unwrap()
            .sign_by_origin::<_, Infallible>(&tx, &fingerprint(COSIGNERS[0]), 133, |_, _| {
                panic!("called a signer whose coin_type differs from origin")
            })
            .unwrap();
        assert!(
            outsider.pq_transparent.as_ref().unwrap().inputs()[0]
                .partial_signatures()
                .is_empty()
        );

        // Each cosigner signs its own copy of the proposal.
        let mut first = proposed;
        let mut third = threshold_pczt();
        set_threshold_origins(&mut third, ADDRESS_INDEX);
        assert_eq!(sign_by_origin_as(&mut first, COSIGNERS[0]), 1);
        assert_eq!(sign_by_origin_as(&mut third, COSIGNERS[2]), 1);

        let first_bundle = first.pq_transparent.take().unwrap();
        let merged = first_bundle
            .merge(third.pq_transparent.take().unwrap())
            .unwrap();
        assert_eq!(merged.inputs()[0].key_origins(), &origins);
        assert_eq!(merged.inputs()[0].partial_signatures().len(), 2);
        assert_eq!(reparse(&merged), merged);

        let mut finalized = merged;
        finalize_pq(&first, &mut finalized).unwrap();
        first.pq_transparent = Some(finalized);
        let tx = round_trip(&extract(&first));
        assert_verifies(&tx, &[], &[coin()]);
    }

    /// Cosigners using different ZIPs can exchange origins and sign independently.
    #[test]
    fn mixed_origins_survive_combining_and_sign_only_supported_keys() {
        let [alice, bob, carol] = COSIGNERS;
        let mut parts = threshold_pczt();
        let mut first = parts.pq_transparent.take().unwrap();
        let mut second = first.clone();
        let alice_origin = threshold_origin(alice, ADDRESS_INDEX);
        let bob_origin = KeyOrigin::new(
            fingerprint(bob),
            333,
            alloc::vec![TEST_COIN_TYPE, 0, 0, ADDRESS_INDEX],
            BONSAI_SCHEME,
            0,
        );
        // Use Alice's fingerprint so only the unsupported ZIP prevents a signing request.
        let foreign = KeyOrigin::new(
            fingerprint(alice),
            12345,
            alloc::vec![TEST_COIN_TYPE, 0, 17, 18, 19, 20, 21, ADDRESS_INDEX],
            BONSAI_SCHEME,
            0,
        );
        let expected = BTreeMap::from([
            (public_key(alice), alice_origin.clone()),
            (public_key(bob), bob_origin.clone()),
            (public_key(carol), foreign.clone()),
        ]);
        for (bundle, seed, origin) in [
            (&mut first, alice, alice_origin),
            (&mut second, bob, bob_origin),
        ] {
            bundle.inputs_mut()[0]
                .set_key_origin(&public_key(seed), origin)
                .unwrap();
        }
        second.inputs_mut()[0]
            .set_key_origin(&public_key(carol), foreign)
            .unwrap();
        let combined = first.merge(second).unwrap();
        parts.pq_transparent = Some(reparse(&combined));
        let tx = effects(&parts);
        let bundle = parts.pq_transparent.as_mut().unwrap();
        assert_eq!(bundle.inputs()[0].key_origins(), &expected);
        assert_eq!(
            expected[&public_key(carol)].path(),
            &[TEST_COIN_TYPE, 0, 17, 18, 19, 20, 21, ADDRESS_INDEX]
        );
        for (seed, zip) in [(alice, 48), (bob, 333)] {
            let mut calls = 0;
            bundle
                .sign_by_origin(
                    &tx,
                    &fingerprint(seed),
                    TEST_COIN_TYPE,
                    |request, origin| {
                        assert_eq!(origin.zip_number(), zip);
                        assert_eq!(request.public_key(), public_key(seed));
                        calls += 1;
                        Ok::<_, Infallible>(Some(bonsai_sign(seed, request)))
                    },
                )
                .unwrap();
            assert_eq!(calls, 1);
        }
        assert_eq!(bundle.inputs()[0].key_origins(), &expected);
        assert_eq!(bundle.inputs()[0].partial_signatures().len(), 2);
        bundle.finalize_spends(&tx).unwrap();
        assert_verifies(&round_trip(&extract(&parts)), &[], &[coin()]);
    }

    /// Invalid origin fields and signatures made by a different key are refused.
    #[test]
    fn a_mismatched_key_origin_is_refused() {
        let mut parts = threshold_pczt();
        let input = &parts.pq_transparent.as_ref().unwrap().inputs()[0];
        let key = public_key(COSIGNERS[1]);

        // ZIP 48 defines one script type for PQ threshold keys.
        let other_script_type = KeyOrigin::new(
            fingerprint(COSIGNERS[0]),
            48,
            alloc::vec![
                TEST_COIN_TYPE,
                0,
                PQ_THRESHOLD_SCRIPT_TYPE + 1,
                0,
                ADDRESS_INDEX,
            ],
            BONSAI_SCHEME,
            0,
        );
        assert_eq!(
            input
                .clone()
                .set_key_origin(&key, other_script_type.clone()),
            Err(ParseError::InvalidKeyOrigin)
        );
        // Both entries match the signing seed and network. Only the valid path may
        // reach the wallet, even when another key in the same threshold has an unusable path.
        let good_key = public_key(COSIGNERS[0]);
        let origins = BTreeMap::from([
            (key, other_script_type),
            (
                good_key.clone(),
                threshold_origin(COSIGNERS[0], ADDRESS_INDEX),
            ),
        ]);
        let parsed = parse_with_origins(input, origins.clone()).unwrap();
        parts.pq_transparent.as_mut().unwrap().inputs_mut()[0] = parsed;
        let tx = effects(&parts);
        let bundle = parts.pq_transparent.as_mut().unwrap();
        let mut requested = Vec::new();
        bundle
            .sign_by_origin(
                &tx,
                &fingerprint(COSIGNERS[0]),
                TEST_COIN_TYPE,
                |request, _| {
                    requested.push(request.public_key().to_vec());
                    Ok::<_, Infallible>(Some(bonsai_sign(COSIGNERS[0], request)))
                },
            )
            .unwrap();
        assert_eq!(bundle.inputs()[0].partial_signatures().len(), 1);
        assert_eq!(requested, [good_key]);
        assert_eq!(bundle.inputs()[0].key_origins(), &origins);

        // At the wrong index each cosigner derives a key the body does not name.
        let mut wrong_index = threshold_pczt();
        set_threshold_origins(&mut wrong_index, ADDRESS_INDEX + 1);
        for seed in COSIGNERS {
            assert_eq!(sign_by_origin_as(&mut wrong_index, seed), 0);
        }

        // An origin of the first cosigner's seed recorded for the second cosigner's key
        // gives the first cosigner's own key, which is not the one the request names.
        let mut swapped = threshold_pczt();
        swapped.pq_transparent.as_mut().unwrap().inputs_mut()[0]
            .set_key_origin(
                &public_key(COSIGNERS[1]),
                threshold_origin(COSIGNERS[0], ADDRESS_INDEX),
            )
            .unwrap();
        assert_eq!(sign_by_origin_as(&mut swapped, COSIGNERS[0]), 0);

        // A signer that skips the comparison signs with a key the request does not name.
        let tx = effects(&wrong_index);
        let bundle = wrong_index.pq_transparent.as_mut().unwrap();
        let seed = COSIGNERS[0];
        assert_matches!(
            bundle.sign_by_origin(
                &tx,
                &fingerprint(seed),
                TEST_COIN_TYPE,
                |request, origin| {
                    Ok::<_, Infallible>(Some(bonsai_sign(derive(seed, origin), request)))
                },
            ),
            Err(SignerError::Signature(PqSignatureError::Invalid(_)))
        );
        assert!(bundle.inputs()[0].partial_signatures().is_empty());
    }

    /// When an output carries its `body`, its `key_origins` entries must name keys in
    /// `body`. Their derivations are independent of the output's script.
    #[test]
    fn output_key_origins_must_name_members_of_the_body() {
        let mut parts = threshold_pczt();
        let output = &mut parts.pq_transparent.as_mut().unwrap().outputs_mut()[0];
        let body = two_of_three().body().0;
        let cosigner_pk = public_key(COSIGNERS[0]);
        let outsider_pk = public_key(SEEDS[0]);
        let zip48 = threshold_origin(COSIGNERS[0], ADDRESS_INDEX);
        let zip333 = KeyOrigin::new(
            fingerprint(COSIGNERS[0]),
            333,
            alloc::vec![TEST_COIN_TYPE, 0, 1, ADDRESS_INDEX],
            BONSAI_SCHEME,
            0,
        );

        output.set_body(body.clone()).unwrap();
        assert_eq!(output.set_key_origin(&cosigner_pk, zip333.clone()), Ok(()));
        assert_eq!(
            output.set_key_origin(&outsider_pk, zip48.clone()),
            Err(ParseError::UnknownKey)
        );
        assert_eq!(output.key_origins().get(&cosigner_pk), Some(&zip333));

        let txout = *output.txout();
        let parse = |origins| {
            Output::parse(
                txout.value().into_u64(),
                txout.format(),
                txout.scheme(),
                *txout.commitment(),
                Some(body.clone()),
                origins,
                None,
                BTreeMap::new(),
            )
            .map(|_| ())
        };
        assert_eq!(
            parse(BTreeMap::from([(cosigner_pk.clone(), zip333)])),
            Ok(())
        );
        assert_eq!(
            parse(BTreeMap::from([(cosigner_pk.clone(), zip48.clone())])),
            Ok(())
        );
        output.set_key_origin(&cosigner_pk, zip48.clone()).unwrap();
        assert_eq!(output.key_origins().get(&cosigner_pk), Some(&zip48));

        // A single-key output can also carry a ZIP 48 origin.
        let (mut single_parts, _) = pczt(1, false);
        let single_out = &mut single_parts.pq_transparent.as_mut().unwrap().outputs_mut()[0];
        let change_pk = pq_key(CHANGE_SEED).0.public_key().to_vec();
        let change_body = ::transparent::pq::single_key::body(ParameterSet::Bonsai, &change_pk)
            .unwrap()
            .0;
        single_out.set_body(change_body).unwrap();
        assert_eq!(single_out.set_key_origin(&change_pk, zip48), Ok(()));
    }

    /// Only the PCZT can bring the cosigners' signatures together, so the builds that sign
    /// refuse a threshold input instead of leaving it unsigned.
    #[test]
    fn the_signing_builds_refuse_a_threshold_input() {
        let result = threshold_builder().build(
            &TransparentSigningSet::new(),
            &[],
            &[],
            StdRng::seed_from_u64(1),
            &::sapling::prover::mock::MockSpendProver,
            &::sapling::prover::mock::MockOutputProver,
            #[allow(deprecated)]
            &zip317::FeeRule::standard(),
        );
        assert!(matches!(
            result,
            Err(crate::transaction::builder::Error::PqThresholdInputNeedsPczt)
        ));

        let result = threshold_builder().build_for_pq_signing(
            &TransparentSigningSet::new(),
            &[],
            &[],
            StdRng::seed_from_u64(1),
            &::sapling::prover::mock::MockSpendProver,
            &::sapling::prover::mock::MockOutputProver,
            #[allow(deprecated)]
            &zip317::FeeRule::standard(),
        );
        assert!(matches!(
            result,
            Err(crate::transaction::builder::Error::PqThresholdInputNeedsPczt)
        ));

        // A coin that commits to another body is not this threshold's.
        let mut builder = Builder::new(network(), NU8.into(), standard(None));
        let other = PqTxOut::new(
            Zatoshis::const_from_u64(VALUE),
            ParameterSet::Bonsai,
            pq_public(SEEDS[0]).1,
        );
        assert_matches!(
            builder.add_transparent_pq_threshold_input::<Infallible>(
                &two_of_three(),
                OutPoint::new([4; 32], 0),
                other,
            ),
            Err(crate::transaction::builder::Error::PqInputKeyMismatch)
        );
    }

    /// Change to an address the transaction does not spend is not change by the initial
    /// threshold rule.
    #[test]
    fn change_to_another_address_is_not_change() {
        let (parts, _) = pczt(2, false);
        let bundle = parts.pq_transparent.unwrap();
        assert!(!bundle.output_is_change_to(0, &two_of_three()));
        assert!(!bundle.output_is_change_to(1, &two_of_three()));
    }

    /// A host that adds a coin of its own address to the spend, and pays everything back
    /// to that address, does not make the payment change: the output must pay the
    /// threshold the cosigner's own policy names, not merely some coin being spent.
    #[test]
    fn change_to_a_coin_the_host_added_is_not_change() {
        // A 1-of-2 over one cosigner's key and the host's own: the host alone can spend
        // it, yet its body names a key the cosigner holds.
        let host = Threshold::sorted(
            ParameterSet::Bonsai,
            1,
            [public_key(COSIGNERS[0]), public_key(SEEDS[0])]
                .iter()
                .map(Vec::as_slice),
        )
        .unwrap();
        let host_coin = PqTxOut::new(
            Zatoshis::const_from_u64(10_000),
            ParameterSet::Bonsai,
            host.commitment(),
        );
        let mut builder = Builder::new(network(), NU8.into(), standard(None));
        for (index, (threshold, coin)) in [(two_of_three(), coin()), (host.clone(), host_coin)]
            .iter()
            .enumerate()
        {
            builder
                .add_transparent_pq_threshold_input::<Infallible>(
                    threshold,
                    OutPoint::new([4; 32], index as u32),
                    *coin,
                )
                .unwrap();
        }
        #[allow(deprecated)]
        let fee = builder.get_fee(&zip317::FeeRule::standard()).unwrap();
        builder
            .add_transparent_pq_output::<Infallible>(
                ParameterSet::Bonsai,
                &host.commitment(),
                Zatoshis::from_u64(VALUE + 10_000 - fee.into_u64()).unwrap(),
            )
            .unwrap();
        let (parts, _) = pczt_of((
            builder,
            TransparentSigningSet::new(),
            Spent {
                transparent: Vec::new(),
                pq: alloc::vec![coin(), host_coin],
            },
        ));
        let bundle = parts.pq_transparent.unwrap();

        // The output does pay a coin that the transaction spends.
        assert_eq!(
            bundle.outputs()[0].txout().commitment(),
            bundle.inputs()[1].coin().commitment()
        );
        // It is change only to the threshold the host chose, never to the cosigner's own.
        assert!(!bundle.output_is_change_to(0, &two_of_three()));
        assert!(bundle.output_is_change_to(0, &host));
        assert!(!bundle.output_is_change_to(1, &host));
    }
}

/// Lock-time fields on PQ inputs enforce ZIP 374 bounds, merge as optional fields, and
/// survive Spend Finalizer execution.
#[test]
fn pq_input_lock_times_validate_merge_and_survive_finalization() {
    let (mut parts, _) = pczt(1, false);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let input = &mut bundle.inputs_mut()[0];

    assert_eq!(
        input.set_required_time_lock_time(499_999_999),
        Err(ParseError::InvalidRequiredTimeLockTime)
    );
    assert_eq!(
        input.set_required_height_lock_time(0),
        Err(ParseError::InvalidRequiredHeightLockTime)
    );
    assert_eq!(
        input.set_required_height_lock_time(500_000_000),
        Err(ParseError::InvalidRequiredHeightLockTime)
    );
    assert_eq!(input.required_time_lock_time(), None);
    assert_eq!(input.required_height_lock_time(), None);

    input.set_required_time_lock_time(500_000_000).unwrap();
    input.set_required_height_lock_time(499_999_999).unwrap();
    assert_eq!(reparse(bundle), *bundle);

    // Adding either requirement can change the lock time covered by an existing signature.
    let (base_parts, _) = pczt(1, false);
    let base = base_parts.pq_transparent.unwrap();
    for time_based in [false, true] {
        let mut constrained = base.clone();
        let input = &mut constrained.inputs_mut()[0];
        if time_based {
            input.set_required_time_lock_time(500_000_000).unwrap();
        } else {
            input.set_required_height_lock_time(100).unwrap();
        }
        assert_eq!(base.clone().merge(constrained.clone()), None);
        assert_eq!(constrained.merge(base.clone()), None);
    }
    assert_eq!(
        bundle.clone().merge(bundle.clone()).as_ref(),
        Some(&*bundle)
    );

    let mut conflict_time = bundle.clone();
    conflict_time.inputs_mut()[0]
        .set_required_time_lock_time(500_000_001)
        .unwrap();
    assert_eq!(bundle.clone().merge(conflict_time), None);

    let mut conflict_height = bundle.clone();
    conflict_height.inputs_mut()[0]
        .set_required_height_lock_time(1)
        .unwrap();
    assert_eq!(bundle.clone().merge(conflict_height), None);

    // With `lock_time = 0`, both signing and finalizing refuse the bundle.
    {
        let tx = effects(&parts);
        let bundle = parts.pq_transparent.as_mut().unwrap();
        assert_matches!(
            bundle.sign::<_, Infallible>(&tx, |_| panic!("should fail before signing")),
            Err(SignerError::EffectsMismatch)
        );
        assert_eq!(
            bundle.finalize_spends(&tx),
            Err(SpendFinalizerError::EffectsMismatch)
        );
    }

    // Setting a satisfying `lock_time` allows signing and finalization, which preserves
    // sequence and required lock times while clearing body/sigs/origins.
    parts.lock_time = 499_999_999;
    sign_pq(&mut parts, &[0]);
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    bundle.finalize_spends(&tx).unwrap();
    let finalized = &bundle.inputs()[0];
    assert_eq!(finalized.required_time_lock_time(), Some(500_000_000));
    assert_eq!(finalized.required_height_lock_time(), Some(499_999_999));
    assert!(finalized.body().is_none());
    assert!(finalized.partial_signatures().is_empty());
    assert!(finalized.key_origins().is_empty());
    assert!(finalized.input_script().is_some());
}

/// The exact lock time depends on the types supported by every constrained input.
#[test]
fn signing_and_finalization_check_the_determined_lock_time() {
    let time = 500_000_100;
    for (legacy, first, second, accepted, rejected) in [
        (false, (Some(100), None), (None, None), Some(100), 101),
        (
            false,
            (None, Some(time)),
            (None, None),
            Some(time),
            time + 1,
        ),
        (
            false,
            (Some(100), Some(time)),
            (Some(101), Some(time + 1)),
            Some(101),
            time + 1,
        ),
        (
            false,
            (Some(100), Some(time)),
            (None, Some(time + 1)),
            Some(time + 1),
            time,
        ),
        (false, (Some(100), None), (None, Some(time)), None, 100),
        // A legacy input can require a later height than the PQ inputs.
        (true, (Some(100), None), (None, None), Some(101), 99),
    ] {
        let (mut parts, _) = pczt(2, legacy);
        for (input, (height, time)) in parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .inputs_mut()
            .iter_mut()
            .zip([first, second])
        {
            if let Some(height) = height {
                input.set_required_height_lock_time(height).unwrap();
            }
            if let Some(time) = time {
                input.set_required_time_lock_time(time).unwrap();
            }
        }
        parts.lock_time = rejected;
        let tx = effects(&parts);
        let bundle = parts.pq_transparent.as_mut().unwrap();
        assert_matches!(
            bundle.prepare_signing::<_, Infallible>(&tx),
            Err(SignerError::EffectsMismatch)
        );
        assert_eq!(
            bundle.finalize_spends(&tx),
            Err(SpendFinalizerError::EffectsMismatch)
        );
        if let Some(accepted) = accepted {
            parts.lock_time = accepted;
            let tx = effects(&parts);
            parts
                .pq_transparent
                .as_mut()
                .unwrap()
                .prepare_signing::<_, Infallible>(&tx)
                .unwrap();
        }
    }
}

/// Redacting `body` on an input another signer owns lets this signer sign its own input
/// without error, while finalizing without `body` fails with `MissingBody` until `body` is
/// restored (either via `set_body` or the Combiner).
#[test]
fn redacted_input_body_round_trips_signs_other_inputs_and_merges() {
    let (mut parts, spent) = pczt(2, false);
    let orig_body_1 = parts.pq_transparent.as_ref().unwrap().inputs()[1]
        .body()
        .unwrap()
        .to_vec();

    // Redact input 1's body; input 0 can still be signed while input 1 is skipped.
    let mut redacted_parts = pczt(2, false).0;
    redacted_parts.pq_transparent.as_mut().unwrap().inputs_mut()[1].clear_body();
    assert_eq!(
        reparse(redacted_parts.pq_transparent.as_ref().unwrap()),
        *redacted_parts.pq_transparent.as_ref().unwrap()
    );
    let tx = effects(&redacted_parts);
    let mut asked = Vec::new();
    redacted_parts
        .pq_transparent
        .as_mut()
        .unwrap()
        .sign(&tx, |request| {
            asked.push(request.pq_input());
            Ok::<_, Infallible>(Some(bonsai_sign(SEEDS[request.pq_input()], request)))
        })
        .unwrap();
    assert_eq!(asked, [0]);

    // Finalizing without input 1's body fails cleanly with `MissingBody(1)`.
    assert_eq!(
        redacted_parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .finalize_spends(&tx),
        Err(SpendFinalizerError::MissingBody(1))
    );

    // Restoring a mismatched body fails without mutating the input; restoring the real
    // body succeeds.
    assert_eq!(
        redacted_parts.pq_transparent.as_mut().unwrap().inputs_mut()[1].set_body(alloc::vec![0x51]),
        Err(ParseError::BodyMismatch)
    );
    assert!(
        redacted_parts.pq_transparent.as_ref().unwrap().inputs()[1]
            .body()
            .is_none()
    );

    // Combine with a second signer who signed input 1 and still carries its body.
    sign_pq(&mut parts, &[1]);
    let merged = redacted_parts
        .pq_transparent
        .take()
        .unwrap()
        .merge(parts.pq_transparent.take().unwrap())
        .unwrap();
    assert_eq!(merged.inputs()[1].body(), Some(orig_body_1.as_slice()));
    let mut merged = merged;
    finalize_pq(&parts, &mut merged).unwrap();
    parts.pq_transparent = Some(merged);
    assert_verifies(&round_trip(&extract(&parts)), &spent.transparent, &spent.pq);
}

/// Output `body`, `key_origins`, and `user_address` validate, redact, and merge cleanly.
#[test]
fn output_optional_fields_validate_redact_and_merge() {
    let (mut first, _) = pczt(1, false);
    let (mut second, _) = pczt(1, false);
    let change_pk = pq_key(CHANGE_SEED).0.public_key().to_vec();
    let change_body = ::transparent::pq::single_key::body(ParameterSet::Bonsai, &change_pk)
        .unwrap()
        .0;

    let out1 = &mut first.pq_transparent.as_mut().unwrap().outputs_mut()[0];
    assert_eq!(
        out1.set_body(alloc::vec![0x51]),
        Err(ParseError::BodyMismatch)
    );
    out1.set_body(change_body.clone()).unwrap();
    out1.set_user_address("utest1first".into());

    let out2 = &mut second.pq_transparent.as_mut().unwrap().outputs_mut()[0];
    out2.set_key_origin(&change_pk, key_origin(7)).unwrap();

    let mut merged = first
        .pq_transparent
        .clone()
        .unwrap()
        .merge(second.pq_transparent.clone().unwrap())
        .unwrap();
    assert_eq!(merged.outputs()[0].body(), Some(change_body.as_slice()));
    assert_eq!(
        merged.outputs()[0].key_origins().get(&change_pk),
        Some(&key_origin(7))
    );
    assert_eq!(merged.outputs()[0].user_address(), Some("utest1first"));
    assert_eq!(reparse(&merged), merged);

    // Conflicting `user_address` refuses merge.
    let mut conflict = second.pq_transparent.unwrap();
    conflict.outputs_mut()[0].set_user_address("utest1other".into());
    assert_eq!(first.pq_transparent.unwrap().merge(conflict), None);

    // Redacting clears each optional output field cleanly.
    let out = &mut merged.outputs_mut()[0];
    out.clear_body();
    out.remove_key_origin(&change_pk);
    out.clear_user_address();
    assert_eq!(out.body(), None);
    assert!(out.key_origins().is_empty());
    assert_eq!(out.user_address(), None);
}

#[test]
fn supplied_single_key_script_requires_standard_assembly() {
    let (mut parts, _) = pczt(1, false);
    sign_pq(&mut parts, &[0]);
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let mut finalized = bundle.clone();
    finalized.finalize_spends(&tx).unwrap();
    let script = finalized.inputs()[0].input_script().unwrap().clone();
    bundle.inputs[0].partial_signatures.clear();
    let before = bundle.clone();
    assert_eq!(
        bundle.finalize_input_with_script(&tx, 0, script),
        Err(SpendFinalizerError::StandardBody(0))
    );
    assert_eq!(*bundle, before);
}

/// A Spend Finalizer holding arguments for a custom (non-single-key, non-threshold) body
/// can finalize that input via `finalize_input_with_script`, which verifies ZIP 273 spend
/// rules before setting `input_script` and clearing `body`, `partial_signatures`, and
/// `key_origins`.
#[test]
fn custom_body_finalizes_through_finalize_input_with_script() {
    let (mut parts, mut spent) = pczt(1, false);
    let custom_body = alloc::vec![0x51]; // OP_1
    let commitment = ::transparent::pq::output::commitment_to(&custom_body);
    let coin = PqTxOut::new(spent.pq[0].value(), ParameterSet::Bonsai, commitment);
    spent.pq[0] = coin;
    {
        let input = &mut parts.pq_transparent.as_mut().unwrap().inputs[0];
        input.coin = coin;
        input.body = Some(custom_body.clone());
    }
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();

    // Standard `finalize_spends` does not know how to construct arguments for `OP_1`.
    assert_eq!(
        bundle.finalize_spends(&tx),
        Err(SpendFinalizerError::UnsupportedBody(0))
    );
    // An invalid `input_script` (e.g. pushing `OP_0` as body) is rejected without mutation.
    let bad_script = Script(zcash_script::script::Code(alloc::vec![0x01, 0x00]));
    assert_eq!(
        bundle.finalize_input_with_script(&tx, 0, bad_script),
        Err(SpendFinalizerError::InvalidInputScript(0))
    );
    assert!(bundle.inputs()[0].input_script().is_none());

    // Valid input script pushing the 1-byte body `OP_1` passes ZIP 273 verification.
    let good_script = Script(zcash_script::script::Code(alloc::vec![0x01, 0x51]));
    bundle
        .finalize_input_with_script(&tx, 0, good_script.clone())
        .unwrap();
    assert_eq!(bundle.inputs()[0].input_script(), Some(&good_script));
    assert!(bundle.inputs()[0].body().is_none());

    // Calling `finalize_spends` afterward skips already-finalized inputs cleanly.
    bundle.finalize_spends(&tx).unwrap();
    assert_verifies(&round_trip(&extract(&parts)), &spent.transparent, &spent.pq);
}

/// If a merged PCZT carries a syntactically valid (`body`-pushing) but cryptographically
/// invalid `input_script` alongside valid `partial_signatures` and `body`,
/// `finalize_spends` rejects it with `InvalidInputScript` and leaves the section intact.
#[test]
fn finalize_spends_verifies_existing_input_script_and_preserves_state() {
    let (mut parts, _) = pczt(1, false);
    sign_pq(&mut parts, &[0]);
    let signed = parts.pq_transparent.clone().unwrap();

    // A peer supplies a syntactically valid `input_script` (pushes the committed `body`
    // last) with garbage signature bytes and no partial signatures.
    let mut forged = pczt(1, false).0.pq_transparent.unwrap();
    let garbage = alloc::vec![0xaa; bonsai::SIGNATURE_BYTES];
    forged.inputs[0].input_script = Some(script_sig_of(&forged.inputs[0], &garbage));
    forged.inputs[0].body = None;
    let forged = reparse(&forged);

    // Combiner merges the two copies because only one holds `input_script`.
    let mut merged = signed.merge(forged).unwrap();
    let before = merged.clone();
    assert!(merged.inputs()[0].body().is_some());
    assert!(!merged.inputs()[0].partial_signatures().is_empty());
    assert!(merged.inputs()[0].input_script().is_some());

    assert_eq!(
        finalize_pq(&parts, &mut merged),
        Err(SpendFinalizerError::InvalidInputScript(0))
    );
    assert_eq!(merged, before);
}

/// A maximum-size 20-of-200 ZIP 374 threshold body with 200 key origins parses in a
/// single body classification pass, and rejects keys outside the body.
#[test]
fn threshold_200_key_body_parses_with_200_key_origins() {
    let key_with_id = |id: u16| -> Vec<u8> {
        let mut key = [0u8; bonsai::PUBLIC_KEY_BYTES];
        key[..2].copy_from_slice(&id.to_le_bytes());
        key.to_vec()
    };
    let n = ::transparent::pq::threshold::MAX_BODY_KEYS;
    let keys: Vec<Vec<u8>> = (0..n as u16).map(key_with_id).collect();
    let mut body = Vec::with_capacity(n * (bonsai::PUBLIC_KEY_BYTES + 2) + 3);
    for (index, key) in keys.iter().enumerate() {
        body.push(bonsai::PUBLIC_KEY_BYTES as u8);
        body.extend_from_slice(key);
        body.push(if index == 0 {
            zcash_script::pq::OP_CHECKPQSIG
        } else {
            zcash_script::pq::OP_CHECKPQSIGADD
        });
    }
    body.extend_from_slice(&[0x01, 20, 0x9c]); // push 20, OP_NUMEQUAL

    let commitment = ::transparent::pq::output::commitment_to(&body);
    let origins: BTreeMap<Vec<u8>, KeyOrigin> = keys
        .iter()
        .enumerate()
        .map(|(i, key)| {
            (
                key.clone(),
                KeyOrigin::new(
                    [0x11; 32],
                    48,
                    alloc::vec![TEST_COIN_TYPE, 0, PQ_THRESHOLD_SCRIPT_TYPE, 0, i as u32],
                    BONSAI_SCHEME,
                    0,
                ),
            )
        })
        .collect();

    let parse = |origins: BTreeMap<Vec<u8>, KeyOrigin>| {
        Input::parse(
            [7; 32],
            0,
            None,
            None,
            None,
            None,
            1_000_000,
            0,
            BONSAI_SCHEME,
            commitment,
            Some(body.clone()),
            BTreeMap::new(),
            origins,
            BTreeMap::new(),
        )
    };

    let parsed = parse(origins.clone()).unwrap();
    assert_eq!(parsed.key_origins().len(), n);

    let mut with_outsider = origins.clone();
    with_outsider.insert(
        key_with_id(n as u16),
        KeyOrigin::new(
            [0x11; 32],
            48,
            alloc::vec![TEST_COIN_TYPE, 0, PQ_THRESHOLD_SCRIPT_TYPE, 0, n as u32],
            BONSAI_SCHEME,
            0,
        ),
    );
    assert_eq!(parse(with_outsider), Err(ParseError::UnknownKey));

    let mut with_mixed_origins = origins;
    with_mixed_origins.insert(
        keys[0].clone(),
        KeyOrigin::new(
            [0x11; 32],
            333,
            alloc::vec![TEST_COIN_TYPE, 0, 0, 0],
            BONSAI_SCHEME,
            0,
        ),
    );
    assert_eq!(
        parse(with_mixed_origins.clone()).unwrap().key_origins(),
        &with_mixed_origins
    );
}

// The stored signature commits to the original 250,000-zatoshi fee and change.
// Keep that transaction independent of changes in fee policy.
fn counter_fixture_fee() -> crate::transaction::fees::fixed::FeeRule {
    crate::transaction::fees::fixed::FeeRule::non_standard(Zatoshis::const_from_u64(250_000))
}

fn counter_fixture_pczt() -> (PcztParts<LocalNetwork>, Spent) {
    let rule = counter_fixture_fee();
    let (builder, _, spent) = builder_with_fee(1, false, None, &rule);
    let parts = builder
        .build_for_pczt(StdRng::seed_from_u64(1), &rule)
        .unwrap()
        .pczt_parts;
    (parts, spent)
}

// Generated with Bonsai RC3's second-counter-in-layer-0 test procedure for
// builder(1, false), regular seed [3; 60], and the request's digest and ZcashT context.
#[test]
fn wallets_refuse_a_valid_signature_that_skips_the_first_counter() {
    let signature = include_bytes!("second-counter.sig");
    let rule = counter_fixture_fee();
    let (builder, signing_set, _) = builder_with_fee(1, false, None, &rule);
    let mut unsigned = builder
        .build_for_pq_signing(
            &signing_set,
            &[],
            &[],
            StdRng::seed_from_u64(1),
            &::sapling::prover::mock::MockSpendProver,
            &::sapling::prover::mock::MockOutputProver,
            &rule,
        )
        .unwrap();
    let request = &unsigned.pq_signing_requests()[0];
    let id = request.id();
    bonsai::verify(
        request.public_key(),
        request.digest(),
        request.signing_context(),
        signature,
    )
    .unwrap();
    let honest = bonsai_sign(SEEDS[0], request);

    let (mut parts, _) = counter_fixture_pczt();
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let result = bundle.sign(&tx, |r| {
        assert_eq!(r, request);
        Ok::<_, Infallible>(Some(signature.to_vec()))
    });
    let applied = unsigned.apply_pq_signatures([(id, signature.to_vec())]);
    assert_eq!(applied, Err(PqSignatureError::NonCanonical(id)));
    assert_matches!(result, Err(SignerError::Signature(PqSignatureError::NonCanonical(got))) if got == id);
    assert!(bundle.inputs()[0].partial_signatures().is_empty());

    // A partial signature imported from another PCZT must not bypass the check.
    let mut imported = bundle.clone();
    set_single_signature(&mut imported.inputs[0], Some(signature.to_vec()));
    assert_matches!(
        imported.prepare_signing::<_, Infallible>(&tx),
        Err(SignerError::InvalidExistingSignature(0))
    );
    assert_matches!(
        imported.finalize_spends(&tx),
        Err(SpendFinalizerError::MissingSignature(0))
    );
    assert!(imported.inputs()[0].input_script().is_none());

    unsigned
        .apply_pq_signatures([(id, honest.clone())])
        .unwrap();
    bundle
        .sign(&tx, |_| Ok::<_, Infallible>(Some(honest.clone())))
        .unwrap();
    assert_eq!(
        single_signature(&bundle.inputs()[0]),
        Some(honest.as_slice())
    );
}

#[test]
fn an_existing_script_can_spend_with_a_later_qualifying_counter() {
    let (mut parts, spent) = counter_fixture_pczt();
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let input = &mut bundle.inputs[0];
    let script = script_sig_of(input, include_bytes!("second-counter.sig"));
    input.input_script = Some(script.clone());
    input.body = None;

    // A peer already assembled the script. Only the spend rules apply.
    *bundle = reparse(bundle);
    bundle
        .sign(&tx, |_| -> Result<_, Infallible> {
            panic!("a finalized input needs no signature")
        })
        .unwrap();
    bundle.finalize_spends(&tx).unwrap();
    assert_eq!(bundle.inputs()[0].input_script(), Some(&script));
    assert_verifies(&round_trip(&extract(&parts)), &spent.transparent, &spent.pq);
}

/// Shared authorization of the PQ inputs in the builder and this section.
mod shared;
