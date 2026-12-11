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
        Bundle, Input, KeyOrigin, Output, ParseError, PaymentOutputKind, SignerError,
        SpendFinalizerError, TxExtractorError,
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
    let fee = builder.get_fee(&zip317::FeeRule::standard()).unwrap();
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
fn v7_fields(parts: &PcztParts<LocalNetwork>) -> V7Fields {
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
    let pq = parts
        .pq_transparent
        .as_ref()
        .map_or(ZatBalance::zero(), |b| {
            (sum(b.inputs().iter().map(|i| i.coin().value()).collect())
                - sum(b.outputs().iter().map(|o| o.txout().value()).collect()))
            .unwrap()
        });
    let transparent = (legacy + pq).unwrap();
    V7Fields {
        value_deltas: ValueDeltas {
            transparent,
            fee: -transparent,
            ..ValueDeltas::default()
        },
        coinbase_bundle: None,
    }
}

/// The transaction's effects, derived from the PCZT parts alone.
fn effects(parts: &PcztParts<LocalNetwork>) -> TransactionData<PcztEffects> {
    effects_with_fields(parts, v7_fields(parts))
}

fn effects_with_fields(
    parts: &PcztParts<LocalNetwork>,
    fields: V7Fields,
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
        parts
            .pq_transparent
            .as_ref()
            .and_then(Bundle::extract_effects),
    )
    .unwrap()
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
        v7_fields(parts),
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

fn key_origin(index: u32) -> KeyOrigin {
    KeyOrigin::new([0xf0; 32], 0, 0, index, 0, 1)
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
        assert_eq!(input.signature(), None);
        assert_eq!(input.script_sig(), None);
    }
    assert_eq!(bundle.outputs().len(), 1);
    assert_eq!(
        bundle.outputs()[0].txout().commitment(),
        &pq_key(CHANGE_SEED).1
    );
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
        let bundle = parts.pq_transparent.as_mut().unwrap();
        assert!(
            bundle
                .inputs()
                .iter()
                .all(|input| input.signature().map(<[u8]>::len) == Some(bonsai::SIGNATURE_BYTES))
        );
        bundle.finalize_spends().unwrap();
        assert!(
            bundle
                .inputs()
                .iter()
                .all(|input| input.signature().is_none())
        );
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
    assert!(first_bundle.inputs()[1].signature().is_none());
    assert!(second_bundle.inputs()[0].signature().is_none());

    // A signer that signed the same input with other bytes conflicts.
    let mut conflicting = second_bundle.clone();
    let mut other = first_bundle.inputs()[0].signature().unwrap().to_vec();
    other[0] ^= 1;
    conflicting.inputs[0].signature = Some(other);
    assert_eq!(first_bundle.clone().merge(conflicting), None);

    // A section with other effects does not merge.
    let (shorter, _) = pczt(1, true);
    assert_eq!(
        first_bundle.clone().merge(shorter.pq_transparent.unwrap()),
        None
    );

    let mut merged = first_bundle.merge(second_bundle).unwrap();
    merged.finalize_spends().unwrap();
    first.pq_transparent = Some(merged);
    sign_transparent(&mut first);
    let tx = round_trip(&extract(&first));
    assert_verifies(&tx, &spent.transparent, &spent.pq);
}

/// A section whose `scriptSig` does not spend an input's signature does not merge with
/// the section that holds the signature, in either order. Otherwise the Spend Finalizer
/// would keep that `scriptSig` and drop the valid signature.
#[test]
fn the_combiner_refuses_a_script_sig_that_does_not_spend_the_signature() {
    let (mut parts, spent) = pczt(1, false);
    let unsigned = parts.pq_transparent.clone().unwrap();
    sign_pq(&mut parts, &[0]);
    let signed = parts.pq_transparent.take().unwrap();
    let mut finalized = signed.clone();
    finalized.finalize_spends().unwrap();

    // A scriptSig that pushes another signature.
    let mut unrelated = unsigned;
    unrelated.inputs[0].script_sig = Some(other_script_sig(&finalized.inputs()[0]));
    assert_eq!(signed.clone().merge(unrelated.clone()), None);
    assert_eq!(unrelated.merge(signed.clone()), None);

    // The scriptSig that the Spend Finalizer writes from the same signature merges, and
    // the merged input verifies.
    for merged in [
        signed.clone().merge(finalized.clone()),
        finalized.merge(signed),
    ] {
        let mut merged = merged.unwrap();
        merged.finalize_spends().unwrap();
        parts.pq_transparent = Some(merged);
        assert_verifies(&round_trip(&extract(&parts)), &spent.transparent, &spent.pq);
    }
}

/// The finalized `scriptSig` of `input` with one byte of its signature changed.
fn other_script_sig(input: &Input) -> Script {
    let mut bytes = input.script_sig().unwrap().0.0.clone();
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
    finalized.finalize_spends().unwrap();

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
                if merged.inputs()[0].script_sig().is_none() {
                    merged.finalize_spends().unwrap();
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
    assert_eq!(bundle.inputs()[0].signature(), None);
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
            bundle.inputs()[0].signature().is_none(),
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
        input.body = alloc::vec![0x51];
        input.coin = PqTxOut::new(
            input.coin.value(),
            ParameterSet::Bonsai,
            ::transparent::pq::output::commitment_to(&input.body),
        );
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
            .all(|input| input.signature().is_none())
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
    for (signature, script_sig) in [(Some(garbage), None), (None, Some(garbage_script_sig))] {
        let mut poisoned = unsigned.clone();
        poisoned.inputs[1].signature = signature;
        poisoned.inputs[1].script_sig = script_sig;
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
        assert_eq!(poisoned.inputs()[0].signature(), None);
    }

    // Another signer's valid signature, and then its finalized `scriptSig`, pass.
    sign_pq(&mut parts, &[1]);
    let mut finalized = parts.pq_transparent.clone().unwrap();
    let signature = finalized.inputs[1].signature.take().unwrap();
    finalized.inputs[1].script_sig = Some(script_sig_of(&finalized.inputs()[1], &signature));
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
        bundle.finalize_spends().unwrap();
        parts.pq_transparent = Some(bundle);
        assert_verifies(&round_trip(&extract(&parts)), &spent.transparent, &spent.pq);
    }
}

/// The `scriptSig` that the Spend Finalizer writes for `input` from `signature`.
fn script_sig_of(input: &Input, signature: &[u8]) -> Script {
    crate::transaction::pq::single_key_script_sig(signature, input.body())
}

#[test]
fn the_spend_finalizer_needs_every_signature() {
    let (mut parts, _) = pczt(2, false);
    sign_pq(&mut parts, &[0]);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let before = bundle.clone();
    assert_eq!(
        bundle.finalize_spends(),
        Err(SpendFinalizerError::MissingSignature(1))
    );
    assert_eq!(*bundle, before);
    assert_eq!(bundle.extract(), Err(TxExtractorError::MissingScriptSig(0)));
}

#[test]
fn parsing_checks_the_body_and_the_lengths() {
    let (parts, _) = pczt(1, false);
    let input = &parts.pq_transparent.as_ref().unwrap().inputs()[0];
    let parse =
        |body: Vec<u8>, scheme: u8, signature: Option<Vec<u8>>, script_sig: Option<Vec<u8>>| {
            Input::parse(
                *input.prevout_txid().as_ref(),
                input.prevout_index(),
                input.sequence(),
                input.coin().value().into_u64(),
                input.coin().format(),
                scheme,
                *input.coin().commitment(),
                body,
                None,
                signature,
                script_sig,
                BTreeMap::new(),
            )
        };
    let body = input.body().to_vec();
    assert_eq!(parse(body.clone(), 1, None, None).as_ref(), Ok(input));
    let mut other_body = body.clone();
    other_body[1] ^= 1;
    assert_eq!(
        parse(other_body, 1, None, None),
        Err(ParseError::BodyMismatch)
    );
    assert_eq!(
        parse(
            alloc::vec![0; zcash_script::pq::MAX_BODY_BYTES + 1],
            1,
            None,
            None
        ),
        Err(ParseError::BodyTooLarge)
    );
    assert_eq!(
        parse(
            body.clone(),
            1,
            None,
            Some(alloc::vec![0; zcash_script::pq::MAX_INPUT_SCRIPT_BYTES + 1])
        ),
        Err(ParseError::ScriptSigTooLarge)
    );
    assert_eq!(
        parse(body.clone(), 2, None, None),
        Err(ParseError::UnknownFormat {
            format: 0,
            scheme: 2
        })
    );
    assert_eq!(
        parse(
            body,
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

#[test]
fn parsing_checks_that_the_script_sig_spends_the_signature() {
    let (mut parts, _) = pczt(1, false);
    sign_pq(&mut parts, &[0]);
    let signed = parts.pq_transparent.take().unwrap();
    let mut finalized = signed.clone();
    finalized.finalize_spends().unwrap();
    let input = &signed.inputs()[0];
    let script_sig = finalized.inputs()[0].script_sig().unwrap();
    let parse = |script_sig: Option<&Script>| {
        Input::parse(
            *input.prevout_txid().as_ref(),
            input.prevout_index(),
            input.sequence(),
            input.coin().value().into_u64(),
            input.coin().format(),
            input.coin().scheme(),
            *input.coin().commitment(),
            input.body().to_vec(),
            None,
            input.signature().map(<[u8]>::to_vec),
            script_sig.map(|script_sig| script_sig.0.0.clone()),
            BTreeMap::new(),
        )
    };
    assert!(parse(Some(script_sig)).is_ok());
    let other = other_script_sig(&finalized.inputs()[0]);
    assert_eq!(parse(Some(&other)), Err(ParseError::ScriptSigMismatch));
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
            input.coin().value().into_u64(),
            input.coin().format(),
            input.coin().scheme(),
            *input.coin().commitment(),
            input.body().to_vec(),
            None,
            None,
            None,
            BTreeMap::new(),
        )
    };
    assert_eq!(parse([0; 32], u32::MAX), Err(ParseError::NullPrevout));
    // Either half of the null outpoint alone names a coin.
    assert!(parse([0; 32], 0).is_ok());
    assert!(parse([2; 32], u32::MAX).is_ok());
}

/// A key origin names a ZIP 32 account and key index below 2^31, which the key derivation
/// uses as hardened child indices.
#[test]
fn parsing_checks_the_key_origin_ranges() {
    let (parts, _) = pczt(1, false);
    let bundle = parts.pq_transparent.unwrap();
    let input = &bundle.inputs()[0];
    let output = &bundle.outputs()[0];
    let parse = |key_origin: KeyOrigin| {
        let input = Input::parse(
            *input.prevout_txid().as_ref(),
            input.prevout_index(),
            input.sequence(),
            input.coin().value().into_u64(),
            input.coin().format(),
            input.coin().scheme(),
            *input.coin().commitment(),
            input.body().to_vec(),
            Some(key_origin.clone()),
            None,
            None,
            BTreeMap::new(),
        )
        .map(|_| ());
        let output = Output::parse(
            output.txout().value().into_u64(),
            output.txout().format(),
            output.txout().scheme(),
            *output.txout().commitment(),
            Some(key_origin),
            BTreeMap::new(),
        )
        .map(|_| ());
        assert_eq!(input, output);
        input
    };
    const LAST: u32 = (1 << 31) - 1;
    for (account, key_index) in [(0, 0), (LAST, LAST)] {
        assert_eq!(
            parse(KeyOrigin::new([0xf0; 32], account, 0, key_index, 0, 1)),
            Ok(())
        );
    }
    for (account, key_index) in [(LAST + 1, 0), (0, LAST + 1), (u32::MAX, u32::MAX)] {
        assert_eq!(
            parse(KeyOrigin::new([0xf0; 32], account, 0, key_index, 0, 1)),
            Err(ParseError::InvalidKeyOrigin)
        );
    }
}

/// A `scriptSig` must push the input's body last, minimally, as every spend of the coin
/// does.
#[test]
fn parsing_checks_that_a_script_sig_pushes_the_body_last() {
    let (parts, _) = pczt(2, false);
    let bundle = parts.pq_transparent.as_ref().unwrap();
    let input = &bundle.inputs()[0];
    let parse = |script_sig: Vec<u8>| {
        Input::parse(
            *input.prevout_txid().as_ref(),
            input.prevout_index(),
            input.sequence(),
            input.coin().value().into_u64(),
            input.coin().format(),
            input.coin().scheme(),
            *input.coin().commitment(),
            input.body().to_vec(),
            None,
            None,
            Some(script_sig),
            BTreeMap::new(),
        )
    };
    let signature = alloc::vec![0xaa; bonsai::SIGNATURE_BYTES];
    let script_sig = script_sig_of(input, &signature).0.0;
    assert!(parse(script_sig.clone()).is_ok());
    // `OP_1`, a script that pushes another input's body last, and a script that is not
    // push-only.
    let mut not_push_only = script_sig.clone();
    not_push_only.push(0xac);
    for script_sig in [
        alloc::vec![0x51],
        script_sig_of(&bundle.inputs()[1], &signature).0.0,
        not_push_only,
    ] {
        assert_eq!(parse(script_sig), Err(ParseError::InvalidScriptSig));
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
                input.coin().value().into_u64(),
                input.coin().format(),
                input.coin().scheme(),
                *input.coin().commitment(),
                input.body().to_vec(),
                input.key_origin().cloned(),
                input.signature().map(<[u8]>::to_vec),
                input.script_sig().map(|s| s.0.0.clone()),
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
                output.key_origin().cloned(),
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
    {
        let bundle = parts.pq_transparent.as_mut().unwrap();
        for (index, input) in bundle.inputs_mut().iter_mut().enumerate() {
            input.set_key_origin(key_origin(index as u32)).unwrap();
            input.set_proprietary("wallet:note".into(), alloc::vec![index as u8]);
        }
        // The scope is carried as written, whatever its value.
        bundle.outputs_mut()[0]
            .set_key_origin(KeyOrigin::new([0xf0; 32], 0, 1, 99, 0, 1))
            .unwrap();
        let reparsed = reparse(bundle);
        assert_eq!(reparsed.inputs()[1].key_origin().unwrap().scope(), 0);
        let output = reparsed.outputs()[0].key_origin().unwrap();
        assert_eq!((output.scope(), output.key_index()), (1, 99));
        states.push(bundle.clone());
    }
    sign_pq(&mut parts, &[1]);
    states.push(parts.pq_transparent.clone().unwrap());
    sign_pq(&mut parts, &[0]);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    bundle.finalize_spends().unwrap();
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
            .all(|input| input.signature().is_some())
    );
}

/// Value the transaction removes from circulation is neither an output nor fee, and the
/// summary still balances.
#[test]
fn the_payment_summary_shows_value_removed_from_circulation() {
    let (mut parts, _) = pczt(1, false);
    let mut fields = v7_fields(&parts);
    let removed = ZatBalance::const_from_i64(1_000);
    fields.value_deltas.fee = (fields.value_deltas.fee + removed).unwrap();
    fields.value_deltas.nsm = -removed;
    let full_fee = Zatoshis::try_from(-v7_fields(&parts).value_deltas.fee).unwrap();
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
            .and_then(Bundle::extract_effects),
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
        output.parameters(),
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
                coin.parameters(),
                *coin.commitment(),
            );
        }
        let output = &mut bundle.outputs[0].txout;
        *output = PqTxOut::new(
            Zatoshis::const_from_u64(first),
            output.parameters(),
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
        coin.parameters(),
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
        coin.parameters(),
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
fn key_origin_updates_preserve_the_previous_value_on_error() {
    let (mut parts, _) = pczt(1, false);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let last = (1 << 31) - 1;
    let valid = KeyOrigin::new([0; 32], last, 1, last, 0, 1);
    bundle.inputs_mut()[0]
        .set_key_origin(valid.clone())
        .unwrap();
    bundle.outputs_mut()[0]
        .set_key_origin(valid.clone())
        .unwrap();
    for (account, index) in [(last + 1, 0), (0, last + 1)] {
        let invalid = KeyOrigin::new([0; 32], account, 0, index, 0, 1);
        assert_eq!(
            bundle.inputs_mut()[0].set_key_origin(invalid.clone()),
            Err(ParseError::InvalidKeyOrigin)
        );
        assert_eq!(
            bundle.outputs_mut()[0].set_key_origin(invalid),
            Err(ParseError::InvalidKeyOrigin)
        );
        assert_eq!(bundle.inputs()[0].key_origin(), Some(&valid));
        assert_eq!(bundle.outputs()[0].key_origin(), Some(&valid));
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
            signed.finalize_spends().unwrap();
            Sections {
                unsigned,
                signatures: signatures.clone(),
                script_sigs: signed
                    .inputs()
                    .iter()
                    .map(|input| input.script_sig().unwrap().clone())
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
                input.signature = Some(sections.signatures[index].clone());
            }
            if holds(holders.script_sig) {
                input.script_sig = Some(sections.script_sigs[index].clone());
            }
            if holds(holders.key_origin) {
                input.set_key_origin(key_origin(index as u32)).unwrap();
            }
            if holds(holders.note) {
                input.set_proprietary("wallet:note".into(), alloc::vec![index as u8]);
            }
        }
        if holds(output_origin) {
            bundle.outputs[0].set_key_origin(key_origin(99)).unwrap();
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
