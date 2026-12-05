//! Tests of the PCZT section of the post-quantum transparent inputs and outputs.
//!
//! The PCZT format itself lives outside Common. These tests play its roles over
//! [`PcztParts`] the way it would for a v7 transaction: they derive the transaction's
//! effects from the parts alone, sign the transparent and PQ inputs through the PCZT
//! sections, and extract the transaction. [`encoding`] mirrors a derived `postcard`
//! encoding of the PQ section, which gives its serialized size.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::convert::Infallible;

use assert_matches::assert_matches;
use rand::{SeedableRng, rngs::StdRng};

use ::transparent::{
    address::{Script, TransparentAddress},
    builder::TransparentSigningSet,
    bundle::{self as transparent, EffectsOnly, MapAuth, OutPoint, TxOut},
    pczt::Unbound,
    pq::{ParameterSet, bonsai},
};
use zcash_protocol::{
    consensus::{NetworkConstants, NetworkType, Parameters},
    local_consensus::LocalNetwork,
    value::{ZatBalance, Zatoshis},
};

use super::{NU7_1, network, pq_key, round_trip, standard};
use crate::transaction::{
    Authorization, Authorized, Transaction, TransactionData, TxVersion,
    builder::{Builder, PcztParts, PqSignatureError, PqSigningRequest},
    fees::zip317,
    pq::pczt::{
        Bundle, Input, KeyOrigin, ParseError, SignerError, SpendFinalizerError, TxExtractorError,
    },
    sighash::{SighashError, SignableInput, V7SignatureHashes},
    sighash_v7::PqSpentOutputs,
    v7::{PqTxOut, V7Fields, ValueDeltas},
};

/// The seeds of the PQ keys, one per input. Each key differs, so a signature by one is
/// foreign to another's input.
const SEEDS: [u8; 5] = [3, 6, 7, 8, 9];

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
    let mut signing_set = TransparentSigningSet::new();
    let mut builder = Builder::new(network(), NU7_1.into(), standard(None));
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
            Zatoshis::from_u64(spent_value - fee.into_u64()).unwrap(),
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
    let (builder, _, spent) = builder(pq_inputs, with_transparent);
    let parts = builder
        .build_for_pczt(StdRng::seed_from_u64(1), &zip317::FeeRule::standard())
        .unwrap()
        .pczt_parts;
    assert_eq!(parts.version, TxVersion::V7);
    (parts, spent)
}

/// The authorization of a transaction's effects, as a PCZT Signer sees them.
struct Effects;

impl Authorization for Effects {
    type TransparentAuth = EffectsOnly;
    type SaplingAuth = ::sapling::bundle::Authorized;
    type OrchardAuth = ::orchard::bundle::Authorized;
}

/// The v7 fields of a standard transaction with only a transparent bundle, whose legacy
/// and PQ inputs and outputs share one value pool delta. The delta follows from their
/// values, and the fee balances it.
fn v7_fields(parts: &PcztParts<LocalNetwork>) -> V7Fields {
    let legacy = parts.transparent.as_ref().map_or(ZatBalance::zero(), |b| {
        let sum = |values: Vec<Zatoshis>| {
            values
                .into_iter()
                .map(ZatBalance::from)
                .sum::<Option<ZatBalance>>()
                .unwrap()
        };
        (sum(b.inputs().iter().map(|i| *i.value()).collect())
            - sum(b.outputs().iter().map(|o| *o.value()).collect()))
        .unwrap()
    });
    let pq = parts
        .pq_transparent
        .as_ref()
        .map_or(ZatBalance::zero(), |b| b.value_balance().unwrap());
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
fn effects(parts: &PcztParts<LocalNetwork>) -> TransactionData<Effects> {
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
        v7_fields(parts),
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

/// The bare signature that `seed`'s key makes for `request`, as a hardware signer would.
fn bonsai_sign(seed: u8, request: &PqSigningRequest) -> Vec<u8> {
    pq_key(seed)
        .0
        .sign(request.digest(), request.signing_context())
        .unwrap()
}

/// A PQ signer that holds the keys of the inputs in `holds`, and leaves the others to
/// another signer.
fn signer(
    holds: &[usize],
) -> impl FnMut(&PqSigningRequest) -> Result<Option<Vec<u8>>, Infallible> + '_ {
    move |request| {
        let index = request.pq_inputs()[0];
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

/// Checks every PQ input of `tx` against what it spends.
fn verify_every_pq_input(tx: &Transaction, spent: &Spent) {
    let inputs = tx.pq_parts().unwrap().inputs().len();
    assert_eq!(inputs, spent.pq.len());
    let prepared = tx.prepare_pq_inputs(&spent.transparent, &spent.pq).unwrap();
    for index in 0..inputs {
        prepared
            .verify(tx, network().network_type(), index)
            .unwrap();
    }
}

/// The transaction that the external signing path of [`Builder::build_for_pq_signing`]
/// gives for the same inputs, with the same keys.
fn externally_signed(pq_inputs: usize, with_transparent: bool) -> (Transaction, Vec<[u8; 32]>) {
    let (builder, signing_set, _) = builder(pq_inputs, with_transparent);
    let mut unsigned = builder
        .mock_build_for_pq_signing(&signing_set, &[], &[], StdRng::seed_from_u64(1))
        .unwrap();
    let digests = unsigned
        .pq_signing_requests()
        .iter()
        .map(|request| *request.digest())
        .collect();
    let signatures = unsigned
        .pq_signing_requests()
        .iter()
        .map(|request| {
            (
                request.id(),
                bonsai_sign(SEEDS[request.pq_inputs()[0]], request),
            )
        })
        .collect::<Vec<_>>();
    unsigned.apply_pq_signatures(signatures).unwrap();
    (unsigned.finish().unwrap().transaction().clone(), digests)
}

fn tx_bytes(tx: &Transaction) -> Vec<u8> {
    let mut bytes = Vec::new();
    tx.write(&mut bytes).unwrap();
    bytes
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

/// A signer that has only the PCZT computes the digest that the builder computes with
/// everything it knows.
#[test]
fn a_signer_computes_every_digest_from_the_pczt_alone() {
    for with_transparent in [false, true] {
        let (mut parts, _) = pczt(3, with_transparent);
        let (_, expected) = externally_signed(3, with_transparent);
        let mut digests = Vec::new();
        let tx = effects(&parts);
        parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .sign(&tx, network().network_type(), |request| {
                digests.push(*request.digest());
                Ok::<_, Infallible>(None)
            })
            .unwrap();
        assert_eq!(digests, expected);
    }
}

/// The digest that a caller computes from the spent coins' digest, computed once, is
/// the digest of [`V7SignatureHashes::pq_signature_hash`] for every input.
#[test]
fn the_shared_spent_coins_digest_gives_the_same_pq_digests() {
    for with_transparent in [false, true] {
        let (parts, spent) = pczt(SEEDS.len(), with_transparent);
        let tx = effects(&parts);
        let sighashes = V7SignatureHashes::new(&tx).unwrap();
        let shared = PqSpentOutputs::new(&spent.pq);
        for index in 0..SEEDS.len() {
            let full = sighashes.pq_signature_hash(index, &spent.pq).unwrap();
            let split = sighashes.pq_signature_hash_with(index, &shared).unwrap();
            assert_eq!(split.as_ref(), full.as_ref(), "input {index}");
        }
        assert_matches!(
            sighashes.pq_signature_hash_with(SEEDS.len(), &shared).err(),
            Some(SighashError::IndexOutOfRange)
        );
        assert_matches!(
            sighashes
                .pq_signature_hash_with(0, &PqSpentOutputs::new(&spent.pq[1..]))
                .err(),
            Some(SighashError::SpentOutputMismatch)
        );
    }
}

/// The signer hashes the spent coins once per call, not once per input, even when the
/// callback declines every input.
#[cfg(feature = "std")]
#[test]
fn the_signer_hashes_the_spent_coins_once() {
    use crate::transaction::sighash_v7::PQ_SPENT_DIGESTS_COMPUTED;

    let (mut parts, _) = pczt(SEEDS.len(), false);
    let tx = effects(&parts);
    let mut requests = 0;
    let before = PQ_SPENT_DIGESTS_COMPUTED.get();
    parts
        .pq_transparent
        .as_mut()
        .unwrap()
        .sign(&tx, network().network_type(), |_| {
            requests += 1;
            Ok::<_, Infallible>(None)
        })
        .unwrap();
    assert_eq!(requests, SEEDS.len());
    assert_eq!(PQ_SPENT_DIGESTS_COMPUTED.get() - before, 1);
}

#[test]
fn signing_through_the_pczt_gives_spends_that_verify() {
    let (mut parts, spent) = pczt(2, true);
    sign_transparent(&mut parts);
    sign_pq(&mut parts, &[0, 1]);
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
    verify_every_pq_input(&tx, &spent);
}

#[test]
fn the_pczt_extracts_the_externally_signed_transaction() {
    for (pq_inputs, with_transparent) in [(1, false), (2, true), (5, true)] {
        let (mut parts, _) = pczt(pq_inputs, with_transparent);
        sign_transparent(&mut parts);
        sign_pq(&mut parts, &(0..pq_inputs).collect::<Vec<_>>());
        parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .finalize_spends()
            .unwrap();
        let (expected, _) = externally_signed(pq_inputs, with_transparent);
        assert_eq!(tx_bytes(&extract(&parts)), tx_bytes(&expected));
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
    verify_every_pq_input(&tx, &spent);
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
        verify_every_pq_input(&round_trip(&extract(&parts)), &spent);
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
                verify_every_pq_input(&round_trip(&extract(&parts)), &spent);
            }
        }
    }
}

#[test]
fn the_signer_refuses_a_signature_for_another_input() {
    let (mut parts, _) = pczt(2, false);
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    // Each input's request gets a valid signature by the other input's key.
    let result = bundle.sign(&tx, network().network_type(), |request| {
        let other = 1 - request.pq_inputs()[0];
        Ok::<_, Infallible>(Some(bonsai_sign(SEEDS[other], request)))
    });
    assert_matches!(
        result,
        Err(SignerError::Signature(PqSignatureError::Invalid(_)))
    );

    // Each input's request gets the signature of the other input's digest.
    let mut digests = Vec::new();
    bundle
        .sign(&tx, network().network_type(), |request| {
            digests.push((
                request.clone(),
                bonsai_sign(SEEDS[request.pq_inputs()[0]], request),
            ));
            Ok::<_, Infallible>(None)
        })
        .unwrap();
    let result = bundle.sign(&tx, network().network_type(), |request| {
        let (_, signature) = &digests[1 - request.pq_inputs()[0]];
        Ok::<_, Infallible>(Some(signature.clone()))
    });
    assert_matches!(
        result,
        Err(SignerError::Signature(PqSignatureError::Invalid(_)))
    );

    // A signature under this network's context does not verify for a Mainnet request.
    let result = bundle.sign(&tx, NetworkType::Main, |request| {
        let (regtest, _) = &digests[request.pq_inputs()[0]];
        Ok::<_, Infallible>(Some(bonsai_sign(SEEDS[request.pq_inputs()[0]], regtest)))
    });
    assert_matches!(
        result,
        Err(SignerError::Signature(PqSignatureError::Invalid(_)))
    );
    assert!(
        bundle
            .inputs()
            .iter()
            .all(|input| input.signature().is_none())
    );
}

#[test]
fn the_signer_refuses_a_signature_of_the_wrong_length() {
    let (mut parts, _) = pczt(1, false);
    let tx = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    let mut wrong_lengths: Vec<fn(&mut Vec<u8>)> = Vec::new();
    // With the hash-type byte that the Spend Finalizer appends.
    wrong_lengths.push(|signature| signature.push(::transparent::sighash::SIGHASH_ALL));
    wrong_lengths.push(|signature| {
        signature.pop();
    });
    wrong_lengths.push(Vec::clear);
    for change in wrong_lengths {
        let result = bundle.sign(&tx, network().network_type(), |request| {
            let mut signature = bonsai_sign(SEEDS[0], request);
            change(&mut signature);
            Ok::<_, Infallible>(Some(signature))
        });
        assert_matches!(
            result,
            Err(SignerError::Signature(PqSignatureError::Length { expected, .. }))
                if expected == bonsai::SIGNATURE_BYTES
        );
    }
    assert!(bundle.inputs()[0].signature().is_none());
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
fn parsing_checks_the_body_and_the_signature_length() {
    let (parts, _) = pczt(1, false);
    let input = &parts.pq_transparent.as_ref().unwrap().inputs()[0];
    let parse = |body: Vec<u8>, scheme: u8, signature: Option<Vec<u8>>| {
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
            None,
            BTreeMap::new(),
        )
    };
    let body = input.body().to_vec();
    assert_eq!(parse(body.clone(), 1, None).as_ref(), Ok(input));
    let mut other_body = body.clone();
    other_body[1] ^= 1;
    assert_eq!(parse(other_body, 1, None), Err(ParseError::BodyMismatch));
    assert_eq!(
        parse(body.clone(), 2, None),
        Err(ParseError::UnknownFormat {
            format: 0,
            scheme: 2
        })
    );
    assert_eq!(
        parse(body, 1, Some(alloc::vec![0; bonsai::SIGNATURE_BYTES + 1])),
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

/// A derived `postcard` encoding of the PQ section, as the PCZT format would give it.
mod encoding {
    use alloc::collections::BTreeMap;
    use alloc::string::String;
    use alloc::vec::Vec;

    use serde::{Deserialize, Serialize};

    use crate::transaction::pq::pczt;

    #[derive(Serialize, Deserialize)]
    pub(super) struct Bundle {
        inputs: Vec<Input>,
        outputs: Vec<Output>,
    }

    #[derive(Serialize, Deserialize)]
    struct Input {
        prevout_txid: [u8; 32],
        prevout_index: u32,
        sequence: Option<u32>,
        value: u64,
        format: u8,
        scheme: u8,
        commitment: [u8; 32],
        body: Vec<u8>,
        key_origin: Option<KeyOrigin>,
        signature: Option<Vec<u8>>,
        script_sig: Option<Vec<u8>>,
        proprietary: BTreeMap<String, Vec<u8>>,
    }

    #[derive(Serialize, Deserialize)]
    struct Output {
        value: u64,
        format: u8,
        scheme: u8,
        commitment: [u8; 32],
        key_origin: Option<KeyOrigin>,
        user_address: Option<String>,
        proprietary: BTreeMap<String, Vec<u8>>,
    }

    #[derive(Serialize, Deserialize)]
    struct KeyOrigin {
        seed_fingerprint: [u8; 32],
        account: u32,
        key_index: u32,
        profile: u8,
        derivation_version: u8,
    }

    impl From<&pczt::KeyOrigin> for KeyOrigin {
        fn from(origin: &pczt::KeyOrigin) -> Self {
            Self {
                seed_fingerprint: *origin.seed_fingerprint(),
                account: origin.account(),
                key_index: origin.key_index(),
                profile: origin.profile(),
                derivation_version: origin.derivation_version(),
            }
        }
    }

    impl From<KeyOrigin> for pczt::KeyOrigin {
        fn from(origin: KeyOrigin) -> Self {
            Self::new(
                origin.seed_fingerprint,
                origin.account,
                origin.key_index,
                origin.profile,
                origin.derivation_version,
            )
        }
    }

    impl From<&pczt::Bundle> for Bundle {
        fn from(bundle: &pczt::Bundle) -> Self {
            Self {
                inputs: bundle
                    .inputs()
                    .iter()
                    .map(|input| Input {
                        prevout_txid: *input.prevout_txid().as_ref(),
                        prevout_index: input.prevout_index(),
                        sequence: input.sequence(),
                        value: input.coin().value().into_u64(),
                        format: input.coin().format(),
                        scheme: input.coin().scheme(),
                        commitment: *input.coin().commitment(),
                        body: input.body().to_vec(),
                        key_origin: input.key_origin().map(KeyOrigin::from),
                        signature: input.signature().map(<[u8]>::to_vec),
                        script_sig: input.script_sig().map(|s| s.0.0.clone()),
                        proprietary: input.proprietary().clone(),
                    })
                    .collect(),
                outputs: bundle
                    .outputs()
                    .iter()
                    .map(|output| Output {
                        value: output.txout().value().into_u64(),
                        format: output.txout().format(),
                        scheme: output.txout().scheme(),
                        commitment: *output.txout().commitment(),
                        key_origin: output.key_origin().map(KeyOrigin::from),
                        user_address: output.user_address().map(String::from),
                        proprietary: output.proprietary().clone(),
                    })
                    .collect(),
            }
        }
    }

    impl Bundle {
        pub(super) fn into_parsed(self) -> Result<pczt::Bundle, pczt::ParseError> {
            let inputs = self
                .inputs
                .into_iter()
                .map(|input| {
                    pczt::Input::parse(
                        input.prevout_txid,
                        input.prevout_index,
                        input.sequence,
                        input.value,
                        input.format,
                        input.scheme,
                        input.commitment,
                        input.body,
                        input.key_origin.map(Into::into),
                        input.signature,
                        input.script_sig,
                        input.proprietary,
                    )
                })
                .collect::<Result<_, _>>()?;
            let outputs = self
                .outputs
                .into_iter()
                .map(|output| {
                    pczt::Output::parse(
                        output.value,
                        output.format,
                        output.scheme,
                        output.commitment,
                        output.key_origin.map(Into::into),
                        output.user_address,
                        output.proprietary,
                    )
                })
                .collect::<Result<_, _>>()?;
            pczt::Bundle::parse(inputs, outputs)
        }
    }

    /// The PCZT's global fields, as the PCZT format's `Global` encodes them.
    #[derive(Serialize)]
    pub(super) struct Global {
        pub(super) tx_version: u32,
        pub(super) version_group_id: u32,
        pub(super) consensus_branch_id: u32,
        pub(super) fallback_lock_time: Option<u32>,
        pub(super) expiry_height: u32,
        pub(super) coin_type: u32,
        pub(super) tx_modifiable: u8,
        pub(super) proprietary: BTreeMap<String, Vec<u8>>,
    }

    /// A PCZT with only PQ inputs and outputs: the PCZT format's v2 layout, which drops
    /// each empty bundle, plus a PQ section.
    #[derive(Serialize)]
    pub(super) struct PqOnlyPczt {
        pub(super) global: Global,
        pub(super) transparent: Option<()>,
        pub(super) sapling: Option<()>,
        pub(super) orchard: Option<()>,
        pub(super) ironwood: Option<()>,
        pub(super) pq_transparent: Option<Bundle>,
    }

    /// The 4-byte magic and 4-byte version that precede a PCZT's encoding.
    pub(super) const HEADER_BYTES: usize = 8;
}

fn encode(bundle: &Bundle) -> Vec<u8> {
    postcard::to_allocvec(&encoding::Bundle::from(bundle)).unwrap()
}

fn decode(bytes: &[u8]) -> Bundle {
    postcard::from_bytes::<encoding::Bundle>(bytes)
        .unwrap()
        .into_parsed()
        .unwrap()
}

#[test]
fn the_section_round_trips_through_its_encoding() {
    let (mut parts, _) = pczt(2, false);
    let mut states = Vec::new();
    {
        let bundle = parts.pq_transparent.as_mut().unwrap();
        for (index, input) in bundle.inputs_mut().iter_mut().enumerate() {
            input.set_key_origin(key_origin(index as u32));
            input.set_proprietary("wallet:note".into(), alloc::vec![index as u8]);
        }
        let output = &mut bundle.outputs_mut()[0];
        output.set_key_origin(key_origin(99));
        output.set_user_address("change".into());
        states.push(bundle.clone());
    }
    sign_pq(&mut parts, &[1]);
    states.push(parts.pq_transparent.clone().unwrap());
    sign_pq(&mut parts, &[0]);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    bundle.finalize_spends().unwrap();
    states.push(bundle.clone());
    for state in states {
        let bytes = encode(&state);
        let decoded = decode(&bytes);
        assert_eq!(decoded, state);
        assert_eq!(encode(&decoded), bytes);
    }
}

/// Reports the serialized size of a PCZT whose only section is a PQ section with 1, 2 and
/// 5 inputs and one change output, before signing, after signing, and after the Spend
/// Finalizer. Run with `--nocapture` to see the table.
#[test]
fn pq_pczt_sizes() {
    extern crate std;
    use std::println;

    /// Keystone's inbound limit for one `zcash-pczt` UR on the Cypherpunk build.
    const KEYSTONE_INBOUND: usize = 32 * 1024;

    println!("| PQ inputs | unsigned | signed | finalized | per signed input |");
    println!("|---:|---:|---:|---:|---:|");
    for pq_inputs in [1, 2, 5] {
        let (mut parts, _) = pczt(pq_inputs, false);
        for (index, input) in parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .inputs_mut()
            .iter_mut()
            .enumerate()
        {
            input.set_key_origin(key_origin(index as u32));
        }
        let size = |parts: &PcztParts<LocalNetwork>| {
            let pczt = encoding::PqOnlyPczt {
                global: encoding::Global {
                    // The PCZT format stores the version without the overwintered bit.
                    tx_version: zcash_protocol::constants::V7_TX_VERSION,
                    version_group_id: parts.version.version_group_id(),
                    consensus_branch_id: parts.consensus_branch_id.into(),
                    fallback_lock_time: Some(parts.lock_time),
                    expiry_height: parts.expiry_height.into(),
                    coin_type: parts.params.network_type().coin_type(),
                    tx_modifiable: 0,
                    proprietary: BTreeMap::new(),
                },
                transparent: None,
                sapling: None,
                orchard: None,
                ironwood: None,
                pq_transparent: parts.pq_transparent.as_ref().map(encoding::Bundle::from),
            };
            encoding::HEADER_BYTES + postcard::to_allocvec(&pczt).unwrap().len()
        };
        let unsigned = size(&parts);
        sign_pq(&mut parts, &(0..pq_inputs).collect::<Vec<_>>());
        let signed = size(&parts);
        parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .finalize_spends()
            .unwrap();
        let finalized = size(&parts);
        println!(
            "| {pq_inputs} | {unsigned} | {signed} | {finalized} | {} |",
            (signed - unsigned) / pq_inputs
        );
        assert!(unsigned < KEYSTONE_INBOUND);
    }
}
