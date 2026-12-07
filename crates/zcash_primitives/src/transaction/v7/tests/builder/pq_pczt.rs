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
    consensus::{NetworkType, Parameters},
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
        Bundle, Input, KeyOrigin, Output, ParseError, SignerError, SpendFinalizerError,
        TxExtractorError,
    },
    sighash::{SignableInput, V7SignatureHashes},
    v7::{PqTxOut, TransactionRuleError, V7Fields, ValueDeltas},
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
        let (key, commitment) = pq_key(seed);
        let coin = PqTxOut::new(
            Zatoshis::const_from_u64(1_000_000 * (index as u64 + 1)),
            ParameterSet::Bonsai,
            commitment,
        );
        builder
            .add_transparent_pq_input_external::<Infallible>(
                &key.public_key(),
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
    let (_, change) = pq_key(CHANGE_SEED);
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
    effects_with(parts, v7_fields(parts))
}

/// The effects of [`effects`], with the v7 fields `fields` instead of those that the
/// parts give.
fn effects_with(parts: &PcztParts<LocalNetwork>, fields: V7Fields) -> TransactionData<PcztEffects> {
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
    let sighashes = V7SignatureHashes::new(&tx).unwrap();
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
        .sign(&tx, network().network_type(), signer(holds))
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
    KeyOrigin::new([0xf0; 32], 0, index, 0, 1)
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

/// The signer refuses a signature made under another network's context, or with a
/// trailing hash-type byte, and stores neither.
#[test]
fn the_signer_refuses_a_bad_signature() {
    let (mut parts, _) = pczt(1, false);
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let mut request = None;
    bundle
        .sign(&tx, network().network_type(), |r| {
            request = Some(r.clone());
            Ok::<_, Infallible>(None)
        })
        .unwrap();
    let request = request.unwrap();
    assert_matches!(
        bundle.sign(&tx, NetworkType::Main, |_| {
            Ok::<_, Infallible>(Some(bonsai_sign(SEEDS[0], &request)))
        }),
        Err(SignerError::Signature(PqSignatureError::Invalid(_)))
    );
    // With the hash-type byte that the Spend Finalizer appends.
    assert_matches!(
        bundle.sign(&tx, network().network_type(), |r| {
            let mut signature = bonsai_sign(SEEDS[0], r);
            signature.push(::transparent::sighash::SIGHASH_ALL);
            Ok::<_, Infallible>(Some(signature))
        }),
        Err(SignerError::Signature(PqSignatureError::Length { expected, .. }))
            if expected == bonsai::SIGNATURE_BYTES
    );
    assert_eq!(bundle.inputs()[0].signature(), None);
}

/// A batch that fails at its second input stores no signature, not even the valid one
/// the signer callback returned for the first input: the section is unchanged.
#[test]
fn a_refused_batch_leaves_every_input_unchanged() {
    let (mut parts, _) = pczt(2, false);
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let before = bundle.clone();
    // The second input gets a signature that does not verify, a signature with a
    // trailing byte, or a failing callback.
    for failure in 0..3 {
        let result = bundle.sign(&tx, network().network_type(), |request| {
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
            .sign(&tx, network().network_type(), signer(&[0, 1])),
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
            ::transparent::util::sha256::hash(&input.body),
        );
    }
    let tx = effects(&parts);
    let mut calls = 0;
    let bundle = parts.pq_transparent.as_mut().unwrap();
    assert_matches!(
        bundle.sign(&tx, network().network_type(), |request| {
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
            poisoned.sign(&tx, network().network_type(), |request| {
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
            .sign(&tx, network().network_type(), |request| {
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
    let mut signature = signature.to_vec();
    signature.push(::transparent::sighash::SIGHASH_ALL);
    crate::transaction::pq::single_key_script_sig(&signature, input.body())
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
            parse(KeyOrigin::new([0xf0; 32], account, key_index, 0, 1)),
            Ok(())
        );
    }
    for (account, key_index) in [(LAST + 1, 0), (0, LAST + 1), (u32::MAX, u32::MAX)] {
        assert_eq!(
            parse(KeyOrigin::new([0xf0; 32], account, key_index, 0, 1)),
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
        bundle.outputs_mut()[0]
            .set_key_origin(key_origin(99))
            .unwrap();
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

/// The conformance suite of the checked Signer, [`Bundle::checked_signer`]. Each hostile
/// section is refused before the signer callback runs, so it releases no signature.
mod checked_signer {
    use super::*;
    use crate::transaction::pq::pczt::{CheckedSigner, SignerReview};

    /// The seed fingerprint of the signer's wallet in these tests.
    const FINGERPRINT: [u8; 32] = [0xf0; 32];

    /// The seed of a key that the host controls.
    const ATTACKER_SEED: u8 = 66;

    /// The origin of the key of `seed` in the signer's wallet: key index `seed`.
    fn origin(seed: u8) -> KeyOrigin {
        KeyOrigin::new(FINGERPRINT, 0, u32::from(seed), 0, 1)
    }

    /// The key material of a signer that holds the keys of `seeds`. It derives the key at
    /// an origin of its wallet, and reports any other origin as not its own.
    fn public_key(
        seeds: &[u8],
    ) -> impl FnMut(&KeyOrigin, ParameterSet) -> Result<Option<Vec<u8>>, Infallible> + '_ {
        |origin, _| {
            Ok(
                (*origin.seed_fingerprint() == FINGERPRINT && origin.account() == 0)
                    .then(|| u8::try_from(origin.key_index()).ok())
                    .flatten()
                    .filter(|seed| seeds.contains(seed))
                    .map(|seed| pq_key(seed).0.public_key().to_vec()),
            )
        }
    }

    /// Writes the key origins that the wallet's Updater writes: one per PQ input, and one
    /// on the change output.
    fn label(parts: &mut PcztParts<LocalNetwork>) {
        let bundle = parts.pq_transparent.as_mut().unwrap();
        for (input, seed) in bundle.inputs_mut().iter_mut().zip(SEEDS) {
            input.set_key_origin(origin(seed)).unwrap();
        }
        bundle.outputs_mut()[0]
            .set_key_origin(origin(CHANGE_SEED))
            .unwrap();
    }

    /// The PCZT of [`pczt`], with the key origins of [`label`].
    fn labelled(pq_inputs: usize, with_transparent: bool) -> (PcztParts<LocalNetwork>, Spent) {
        let (mut parts, spent) = pczt(pq_inputs, with_transparent);
        label(&mut parts);
        (parts, spent)
    }

    /// Runs the checked Signer for the signer that holds `seeds` and returns its result.
    fn check<'a>(
        parts: &'a mut PcztParts<LocalNetwork>,
        tx: &TransactionData<PcztEffects>,
        seeds: &[u8],
    ) -> Result<CheckedSigner<'a>, SignerError<Infallible>> {
        parts.pq_transparent.as_mut().unwrap().checked_signer(
            tx,
            network().network_type(),
            public_key(seeds),
        )
    }

    /// Plays a device that holds the keys of `seeds`. It runs the checked Signer and, if
    /// the checks pass, approves the review and signs. Returns the review or the refusal,
    /// and the PQ inputs whose signatures the signer callback was asked for.
    fn device(
        parts: &mut PcztParts<LocalNetwork>,
        tx: &TransactionData<PcztEffects>,
        seeds: &[u8],
    ) -> (Result<SignerReview, SignerError<Infallible>>, Vec<usize>) {
        let mut asked = Vec::new();
        let result = check(parts, tx, seeds).and_then(|checked| {
            let review = checked.review().clone();
            checked.sign(|request| {
                asked.push(request.pq_input());
                Ok(Some(bonsai_sign(SEEDS[request.pq_input()], request)))
            })?;
            Ok(review)
        });
        (result, asked)
    }

    /// Asserts that no PQ input of `parts` has a signature.
    fn assert_unsigned(parts: &PcztParts<LocalNetwork>) {
        let bundle = parts.pq_transparent.as_ref().unwrap();
        assert!(
            bundle
                .inputs()
                .iter()
                .all(|input| input.signature().is_none())
        );
    }

    /// The committed fee of `parts`.
    fn fee(parts: &PcztParts<LocalNetwork>) -> ZatBalance {
        -v7_fields(parts).value_deltas.fee
    }

    /// Genuine change is the positive control. The transaction pays a legacy address and
    /// returns change to a fresh key of the signer, as the wallet does. The review shows
    /// the payment and the change, the signer signs its own inputs, and the transaction
    /// verifies.
    #[test]
    fn the_checked_signer_signs_a_section_with_genuine_change() {
        let payment = (
            TransparentAddress::PublicKeyHash([7; 20]),
            Zatoshis::const_from_u64(400_000),
        );
        let (mut parts, spent) = pczt_of(builder_paying(2, true, Some(payment)));
        label(&mut parts);
        let tx = effects(&parts);
        let change = *parts.pq_transparent.as_ref().unwrap().outputs()[0].txout();
        let fee = fee(&parts);
        let (review, asked) = device(&mut parts, &tx, &[SEEDS[0], SEEDS[1], CHANGE_SEED]);
        let review = review.unwrap();
        assert!(review.payments().is_empty());
        assert_eq!(
            review.legacy_payments(),
            [TxOut::new(payment.1, payment.0.script().into())]
        );
        assert_eq!(review.change(), [change]);
        assert_eq!(review.fee(), fee);
        assert!(review.fee().is_positive());
        assert_eq!(asked, [0, 1]);
        parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .finalize_spends()
            .unwrap();
        sign_transparent(&mut parts);
        assert_verifies(&round_trip(&extract(&parts)), &spent.transparent, &spent.pq);
    }

    /// An input or output under another seed's origin is not the signer's: the signer
    /// leaves the input to its own signer and shows the output as a payment.
    #[test]
    fn an_origin_of_another_seed_is_neither_signed_nor_change() {
        let (mut parts, _) = labelled(2, false);
        let foreign = KeyOrigin::new([0x0f; 32], 0, u32::from(SEEDS[1]), 0, 1);
        {
            let bundle = parts.pq_transparent.as_mut().unwrap();
            bundle.inputs_mut()[1]
                .set_key_origin(foreign.clone())
                .unwrap();
            bundle.outputs_mut()[0].set_key_origin(foreign).unwrap();
        }
        let tx = effects(&parts);
        let change = *parts.pq_transparent.as_ref().unwrap().outputs()[0].txout();
        let (review, asked) = device(&mut parts, &tx, &[SEEDS[0], SEEDS[1], CHANGE_SEED]);
        let review = review.unwrap();
        assert_eq!(review.payments(), [change]);
        assert!(review.change().is_empty());
        assert_eq!(asked, [0]);
    }

    /// The host replaces the change output's commitment with its own and keeps the
    /// change label. A Signer that trusted the label would show "change" for a payment of
    /// the whole coin to the host. The checked Signer refuses before it signs.
    #[test]
    fn the_checked_signer_refuses_a_forged_change_label() {
        let (mut parts, _) = labelled(1, false);
        let (_, attacker) = pq_key(ATTACKER_SEED);
        {
            let output = &mut parts.pq_transparent.as_mut().unwrap().outputs[0];
            output.txout = PqTxOut::new(output.txout.value(), ParameterSet::Bonsai, attacker);
        }
        let tx = effects(&parts);
        let (review, asked) = device(&mut parts, &tx, &[SEEDS[0], CHANGE_SEED]);
        assert_matches!(review, Err(SignerError::ForgedChange(0)));
        assert!(asked.is_empty());
        assert_unsigned(&parts);

        // Without the label, the host's output is a payment that the user sees.
        parts.pq_transparent.as_mut().unwrap().outputs[0].key_origin = None;
        let checked = check(&mut parts, &tx, &[SEEDS[0], CHANGE_SEED]).unwrap();
        assert_eq!(checked.review().payments()[0].commitment(), &attacker);
        assert!(checked.review().change().is_empty());
    }

    /// The host splits the change and labels its own part as change too. A Signer that
    /// trusted the labels would show the honest review. The checked Signer refuses.
    #[test]
    fn the_checked_signer_refuses_a_split_change() {
        let (mut parts, _) = labelled(1, false);
        let (_, attacker) = pq_key(ATTACKER_SEED);
        {
            let outputs = &mut parts.pq_transparent.as_mut().unwrap().outputs;
            let total = outputs[0].txout.value().into_u64();
            let mut theirs = outputs[0].clone();
            theirs.txout = PqTxOut::new(
                Zatoshis::from_u64(total - 1_000).unwrap(),
                ParameterSet::Bonsai,
                attacker,
            );
            outputs[0].txout = PqTxOut::new(
                Zatoshis::const_from_u64(1_000),
                ParameterSet::Bonsai,
                *outputs[0].txout.commitment(),
            );
            outputs.push(theirs);
        }
        let tx = effects(&parts);
        let (review, asked) = device(&mut parts, &tx, &[SEEDS[0], CHANGE_SEED]);
        assert_matches!(review, Err(SignerError::ForgedChange(1)));
        assert!(asked.is_empty());
        assert_unsigned(&parts);
    }

    /// A change label whose origin and commitment name two different keys of the signer.
    /// The output pays the signer, but not the key that the label names, so the review
    /// would show a key that the user cannot find at that origin. The checked Signer
    /// refuses both pairings: the change origin over an input key's commitment, and an
    /// input key's origin over the change commitment.
    #[test]
    fn the_checked_signer_refuses_change_labelled_with_another_of_its_keys() {
        let (_, input_commitment) = pq_key(SEEDS[0]);
        for swap_commitment in [true, false] {
            let (mut parts, _) = labelled(1, false);
            {
                let output = &mut parts.pq_transparent.as_mut().unwrap().outputs[0];
                if swap_commitment {
                    output.txout =
                        PqTxOut::new(output.txout.value(), ParameterSet::Bonsai, input_commitment);
                } else {
                    output.set_key_origin(origin(SEEDS[0])).unwrap();
                }
            }
            let tx = effects(&parts);
            let (review, asked) = device(&mut parts, &tx, &[SEEDS[0], CHANGE_SEED]);
            assert_matches!(review, Err(SignerError::ForgedChange(0)));
            assert!(asked.is_empty());
            assert_unsigned(&parts);
        }
    }

    /// A change label over an output that commits to a body other than the single-key
    /// body of the change key: here, the 1-of-2 threshold body
    /// `<change key> CHECKPQSIG <host key> CHECKPQSIGADD 1 NUMEQUAL`, which lets either
    /// key spend. The checked Signer refuses before it signs.
    #[test]
    fn the_checked_signer_refuses_a_labelled_output_that_is_not_single_key() {
        let (mut parts, _) = labelled(1, false);
        let change_key = pq_key(CHANGE_SEED).0.public_key();
        let attacker_key = pq_key(ATTACKER_SEED).0.public_key();
        let mut body = alloc::vec![change_key.len() as u8];
        body.extend_from_slice(&change_key);
        body.push(zcash_script::pq::OP_CHECKPQSIG);
        body.push(attacker_key.len() as u8);
        body.extend_from_slice(&attacker_key);
        // `OP_1 OP_NUMEQUAL` ends a valid PQ threshold body.
        body.extend_from_slice(&[zcash_script::pq::OP_CHECKPQSIGADD, 0x51, 0x9c]);
        {
            let output = &mut parts.pq_transparent.as_mut().unwrap().outputs[0];
            output.txout = PqTxOut::new(
                output.txout.value(),
                ParameterSet::Bonsai,
                ::transparent::util::sha256::hash(&body),
            );
        }
        let tx = effects(&parts);
        let (review, asked) = device(&mut parts, &tx, &[SEEDS[0], CHANGE_SEED]);
        assert_matches!(review, Err(SignerError::ForgedChange(0)));
        assert!(asked.is_empty());
        assert_unsigned(&parts);
    }

    /// An input that names one of the signer's origins over the coin of another key. The
    /// signer would be asked for a key it did not derive from the origin.
    #[test]
    fn the_checked_signer_refuses_an_input_origin_that_does_not_hold_its_coin() {
        let (mut parts, _) = labelled(2, false);
        parts.pq_transparent.as_mut().unwrap().inputs_mut()[0]
            .set_key_origin(origin(SEEDS[1]))
            .unwrap();
        let tx = effects(&parts);
        let (review, asked) = device(&mut parts, &tx, &[SEEDS[0], SEEDS[1], CHANGE_SEED]);
        assert_matches!(review, Err(SignerError::KeyOriginMismatch(0)));
        assert!(asked.is_empty());
        assert_unsigned(&parts);
    }

    /// The section overstates a coin's value against the delta that the transaction
    /// commits to. Every digest commits to the claimed value, so the signature would be
    /// invalid, and a fee computed from the claims would be wrong.
    #[test]
    fn the_checked_signer_refuses_claimed_values_that_do_not_match_the_delta() {
        let (mut parts, _) = labelled(1, true);
        let tx = effects(&parts);
        {
            let coin = &mut parts.pq_transparent.as_mut().unwrap().inputs[0].coin;
            *coin = PqTxOut::new(
                (coin.value() + Zatoshis::const_from_u64(50_000_000)).unwrap(),
                ParameterSet::Bonsai,
                *coin.commitment(),
            );
        }
        let (review, asked) = device(&mut parts, &tx, &[SEEDS[0], CHANGE_SEED]);
        assert_matches!(review, Err(SignerError::TransparentDeltaMismatch));
        assert!(asked.is_empty());
        assert_unsigned(&parts);
    }

    /// The transaction breaks a v7 rule, while the claimed values match its transparent
    /// delta. A fee delta of -1 that does not balance the value pool deltas would show a
    /// fee of one zatoshi, and a positive fee delta a negative fee. A legacy input at the
    /// null outpoint would show an honest review of a transaction that no block can
    /// include. A validator refuses each transaction, so the checked Signer refuses it
    /// before it derives a key, shows a review or signs.
    #[test]
    fn the_checked_signer_refuses_a_transaction_that_breaks_a_v7_rule() {
        let (mut parts, _) = labelled(1, true);
        for rule in [
            TransactionRuleError::Unbalanced,
            TransactionRuleError::FeePositive,
            TransactionRuleError::NullPrevout,
        ] {
            let mut fields = v7_fields(&parts);
            match rule {
                TransactionRuleError::Unbalanced => {
                    fields.value_deltas.fee = ZatBalance::from_i64(-1).unwrap()
                }
                TransactionRuleError::FeePositive => {
                    fields.value_deltas.fee = ZatBalance::from_i64(10_000).unwrap()
                }
                _ => {}
            }
            let mut tx = effects_with(&parts, fields);
            if rule == TransactionRuleError::NullPrevout {
                #[allow(deprecated)]
                let prevout = &mut tx.transparent_bundle.as_mut().unwrap().vin[0].prevout;
                *prevout = OutPoint::NULL;
            }
            let mut derived = 0;
            let mut keys = public_key(&[SEEDS[0], CHANGE_SEED]);
            let checked = parts.pq_transparent.as_mut().unwrap().checked_signer(
                &tx,
                network().network_type(),
                |origin, parameters| {
                    derived += 1;
                    keys(origin, parameters)
                },
            );
            assert_matches!(checked, Err(SignerError::TransactionRule(e)) if e == rule);
            assert_eq!(derived, 0, "{rule:?}");
            assert_unsigned(&parts);
        }
    }

    /// A PQ input that spends the outpoint of a legacy input. A validator refuses the
    /// transaction, so its signatures would be wasted.
    #[test]
    fn the_checked_signer_refuses_an_outpoint_that_a_legacy_input_spends() {
        let (mut parts, _) = labelled(1, true);
        let legacy = OutPoint::new([1; 32], 0);
        {
            let input = &mut parts.pq_transparent.as_mut().unwrap().inputs[0];
            input.prevout_txid = zcash_protocol::TxId::from_bytes(*legacy.hash());
            input.prevout_index = legacy.n();
        }
        let tx = effects(&parts);
        let (review, asked) = device(&mut parts, &tx, &[SEEDS[0], CHANGE_SEED]);
        assert_matches!(review, Err(SignerError::DuplicatePrevout(prevout)) if prevout == legacy);
        assert!(asked.is_empty());
        assert_unsigned(&parts);
    }

    /// The checked Signer applies the checks of [`Bundle::sign`] too: it verifies an
    /// existing signature before it returns.
    #[test]
    fn the_checked_signer_verifies_an_existing_signature() {
        let (mut parts, _) = labelled(2, false);
        parts.pq_transparent.as_mut().unwrap().inputs[1].signature =
            Some(alloc::vec![0xaa; bonsai::SIGNATURE_BYTES]);
        let tx = effects(&parts);
        let (review, asked) = device(&mut parts, &tx, &[SEEDS[0], CHANGE_SEED]);
        assert_matches!(review, Err(SignerError::InvalidExistingSignature(1)));
        assert!(asked.is_empty());
        assert_eq!(
            parts.pq_transparent.as_ref().unwrap().inputs()[0].signature(),
            None
        );
    }

    /// [`CheckedSigner::sign`] stores signatures as [`Bundle::sign`] does: a batch that
    /// fails at its last input stores no signature, not even the valid one that the signer
    /// callback returned for the first input.
    #[test]
    fn the_checked_signer_stores_no_signature_from_a_refused_batch() {
        let (mut parts, _) = labelled(2, false);
        let tx = effects(&parts);
        let before = parts.pq_transparent.clone().unwrap();
        let checked = check(&mut parts, &tx, &[SEEDS[0], SEEDS[1]]).unwrap();
        let mut asked = Vec::new();
        let signed = checked.sign(|request| {
            asked.push(request.pq_input());
            Ok::<_, Infallible>(Some(match request.pq_input() {
                0 => bonsai_sign(SEEDS[0], request),
                _ => alloc::vec![0xaa; bonsai::SIGNATURE_BYTES],
            }))
        });
        assert_matches!(
            signed,
            Err(SignerError::Signature(PqSignatureError::Invalid(_)))
        );
        assert_eq!(asked, [0, 1]);
        let bundle = parts.pq_transparent.as_ref().unwrap();
        assert!(
            bundle.inputs()[0].signature().is_none(),
            "the refused batch left input 0 signed"
        );
        assert_eq!(*bundle, before);
    }

    /// A valid signature that an earlier session made for one of the signer's own inputs
    /// passes the checks, and the signer is not asked to sign that input again.
    #[test]
    fn the_checked_signer_keeps_a_valid_existing_signature() {
        let (mut parts, spent) = labelled(2, false);
        sign_pq(&mut parts, &[1]);
        let tx = effects(&parts);
        let (review, asked) = device(&mut parts, &tx, &[SEEDS[0], SEEDS[1], CHANGE_SEED]);
        review.unwrap();
        assert_eq!(asked, [0]);
        parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .finalize_spends()
            .unwrap();
        assert_verifies(&round_trip(&extract(&parts)), &spent.transparent, &spent.pq);
    }

    /// A key origin names a ZIP 32 account and key index below 2^31, as the parsers
    /// require. The Updater refuses any other origin, so the checked Signer never asks its
    /// key material for a key at one.
    #[test]
    fn the_updater_refuses_a_key_origin_outside_the_hardened_range() {
        const LAST: u32 = (1 << 31) - 1;
        let (mut parts, _) = labelled(1, false);
        let bundle = parts.pq_transparent.as_mut().unwrap();
        let before = bundle.clone();
        for (account, key_index) in [(LAST + 1, 0), (0, LAST + 1), (u32::MAX, u32::MAX)] {
            let origin = KeyOrigin::new(FINGERPRINT, account, key_index, 0, 1);
            assert_eq!(
                bundle.inputs_mut()[0].set_key_origin(origin.clone()),
                Err(ParseError::InvalidKeyOrigin)
            );
            assert_eq!(
                bundle.outputs_mut()[0].set_key_origin(origin),
                Err(ParseError::InvalidKeyOrigin)
            );
        }
        let tx = effects(&parts);
        let mut asked_for = Vec::new();
        let mut keys = public_key(&[SEEDS[0], CHANGE_SEED]);
        let checked = parts.pq_transparent.as_mut().unwrap().checked_signer(
            &tx,
            network().network_type(),
            |origin, parameters| {
                asked_for.push((origin.account(), origin.key_index()));
                keys(origin, parameters)
            },
        );
        assert!(checked.is_ok());
        assert_eq!(
            asked_for,
            [(0, u32::from(SEEDS[0])), (0, u32::from(CHANGE_SEED))]
        );
        let bundle = parts.pq_transparent.as_mut().unwrap();
        assert_eq!(*bundle, before);

        // The last hardened index is in range.
        let origin = KeyOrigin::new(FINGERPRINT, LAST, LAST, 0, 1);
        bundle.inputs_mut()[0]
            .set_key_origin(origin.clone())
            .unwrap();
        bundle.outputs_mut()[0]
            .set_key_origin(origin.clone())
            .unwrap();
        assert_eq!(bundle.inputs()[0].key_origin(), Some(&origin));
        assert_eq!(bundle.outputs()[0].key_origin(), Some(&origin));
    }

    #[test]
    fn an_output_is_single_key_output_of_its_key_only() {
        let (parts, _) = pczt(1, false);
        let output = &parts.pq_transparent.as_ref().unwrap().outputs()[0];
        let change = pq_key(CHANGE_SEED).0.public_key();
        assert!(output.is_single_key_output_of(&change));
        assert!(!output.is_single_key_output_of(&pq_key(ATTACKER_SEED).0.public_key()));
        assert!(!output.is_single_key_output_of(&change[..32]));
    }
}
