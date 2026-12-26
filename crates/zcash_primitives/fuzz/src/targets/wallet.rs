//! `pq_wallet`: the wallet's paths that make and check PQ signatures.
//!
//! The harness builds a v7 transaction that spends 1 to 3 PQ coins, each locked to the
//! single-key script of one of the harness's keys, with the builder, through one of its two
//! external-signing paths:
//!
//! - `Builder::build_for_pq_signing`, then `PqUnsignedTransaction::apply_pq_signatures`
//!   and `finish`;
//! - `Builder::build_for_pczt`, then the PCZT section's Signer (`Bundle::sign`, run twice
//!   when the first pass leaves inputs to another signer), Spend Finalizer and Transaction
//!   Extractor.
//!
//! Each signature the harness hands over is good, or broken in one way: over another
//! message, by another key, a flipped bit, too short or too long, or for an unknown or
//! repeated request. Against the reference:
//!
//! - every signing request's digest is the reference's digest of that input in the
//!   finished transaction, its key the input's key, its context the reference's;
//! - a set of responses is accepted exactly when every returned signature is an unmodified
//!   signature for the requested key and message and no request is repeated;
//! - the finished transaction reads back, under the reference's decoder, as the same bytes,
//!   and both the production verifier and the reference accept every PQ input;
//! - a PCZT Signer given the finished section again verifies the existing `scriptSig`s
//!   (the `verify_spend` path): it accepts them for the same transaction, and refuses them
//!   for one with another lock time, which they were not signed for.
//!
//! When the first byte's second bit is set, the case is a shared spend from NU9: 2 or 3
//! coins of one key whose inputs share one authorization (sighash variant 1), so the
//! builder asks for the first input's signature alone, over the shared digest, and every
//! later input carries an empty script. On the PCZT path the harness also gives every role
//! the signed section with the shared authorization marker taken off some inputs, as a
//! wallet can by replacing an input through `Bundle::inputs_mut`, and checks that each
//! role refuses it.

use std::convert::Infallible;

use rand::{SeedableRng, rngs::StdRng};
use transparent::{
    address::{Script, TransparentAddress},
    builder::TransparentSigningSet,
    bundle::{self as tbundle, MapAuth, OutPoint},
    pczt::Unbound,
    pq::ParameterSet,
};
use zcash_primitives::transaction::{
    Authorized, Transaction, TransactionData, TxVersion,
    builder::{
        BuildConfig, Builder, BundlePadding, PcztParts, PqSigningRequest, PqSigningRequestId,
    },
    fees::zip317,
    pq::pczt::{Input as PqInput, SHARED_AUTHORIZATION_KEY, SHARED_AUTHORIZATION_VALUE},
    v7::{PqSighashVariant, PqTxOut, V7Fields, ValueDeltas},
};
use zcash_protocol::{
    consensus::BlockHeight,
    local_consensus::LocalNetwork,
    value::{ZatBalance, Zatoshis},
};

use crate::input::Input;
use crate::keys;
use crate::production as prod;
use crate::reference::script::{self as rs, Coin};
use crate::reference::tx::Tx;
use crate::soak::Stats;

pub static STATS: Stats = Stats::new(
    "pq_wallet",
    [
        "cases",
        "built",
        "signatures_accepted",
        "signatures_refused",
        "digest_compared",
        "finished_verified",
        "pczt_existing_checked",
    ],
);

/// The height at which [`network`] activates NU8.
const NU8: u32 = 12;

fn network() -> LocalNetwork {
    let at = |h: u32| Some(BlockHeight::from_u32(h));
    LocalNetwork {
        overwinter: at(1),
        sapling: at(2),
        blossom: at(3),
        heartwood: at(4),
        canopy: at(5),
        nu5: at(6),
        nu6: at(7),
        nu6_1: at(8),
        nu6_2: at(9),
        nu6_3: at(10),
        nu7: at(11),
        nu8: at(NU8),
        nu9: None,
    }
}

/// [`network`] with NU9 one block after NU8, for shared spends.
fn shared_network() -> LocalNetwork {
    LocalNetwork {
        nu9: Some(BlockHeight::from_u32(NU8 + 1)),
        ..network()
    }
}

/// How the harness answers one signing request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Answer {
    Good,
    OtherMessage,
    OtherKey,
    Flipped(u16),
    Short,
    Long,
    /// Leave the request to another signer (PCZT only).
    Skip,
}

fn answer(input: &mut Input<'_>) -> Answer {
    match input.below(16) {
        0 => Answer::OtherMessage,
        1 => Answer::OtherKey,
        2 => Answer::Flipped(input.u16()),
        3 => Answer::Short,
        4 => Answer::Long,
        5 | 6 => Answer::Skip,
        _ => Answer::Good,
    }
}

/// The signature for `request`, made with key `key`, as `answer` says.
fn signature(answer: Answer, key: usize, request: &PqSigningRequest) -> Vec<u8> {
    let context = rs::context();
    match answer {
        Answer::OtherMessage => keys::sign(key, &crate::build::other_message(), context),
        Answer::OtherKey => keys::sign(key + 1, request.digest(), context),
        _ => {
            let mut sig = keys::sign(key, request.digest(), context);
            match answer {
                Answer::Flipped(at) => {
                    let at = usize::from(at) % (sig.len() * 8);
                    sig[at / 8] ^= 1 << (at % 8);
                }
                Answer::Short => {
                    sig.pop();
                }
                Answer::Long => sig.push(0),
                _ => {}
            }
            sig
        }
    }
}

struct Case {
    builder: Builder<LocalNetwork, ()>,
    /// The key of each PQ input, in input order.
    keys: Vec<usize>,
    coins: Vec<Coin>,
    lock_time_shift: u32,
    /// Whether the inputs share one authorization.
    shared: bool,
}

/// A case of 1 to 3 coins, each of a key of its own choosing, or, if `shared`, of 2 or 3
/// coins of one key whose inputs share one authorization.
fn case(input: &mut Input<'_>, shared: bool) -> Option<Case> {
    let (network, height) = if shared {
        (shared_network(), NU8 + 1 + u32::from(input.u8()))
    } else {
        (network(), NU8 + u32::from(input.u8()))
    };
    let mut builder = Builder::new(
        network,
        height.into(),
        BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::DEFAULT,
            ironwood_padding: BundlePadding::DEFAULT,
        },
    );
    builder
        .propose_version::<Infallible>(TxVersion::V7)
        .expect("v7 is active at the generated height");
    let mut keys_used = Vec::new();
    let mut coins = Vec::new();
    let mut total = 0u64;
    let count = if shared {
        2 + input.below(2)
    } else {
        1 + input.below(3)
    };
    let shared_key = if shared {
        input.below(keys::KEY_COUNT)
    } else {
        0
    };
    for index in 0..count {
        let key = if shared {
            shared_key
        } else {
            input.below(keys::KEY_COUNT)
        };
        let commitment =
            rs::commitment(&rs::single_key_body(&keys::public_key(key)).expect("40 bytes"));
        let value = 100_000 + u64::from(input.u32() % 50_000_000);
        let mut txid = input.array::<32>();
        txid[0] = index as u8; // distinct and never the null outpoint
        let coin = Coin {
            value: value as i64,
            format: 0,
            scheme: 1,
            commitment,
        };
        builder
            .add_transparent_pq_input_external::<Infallible>(
                &keys::public_key(key),
                OutPoint::new(txid, u32::from(input.u8() % 3)),
                prod::pq_coin(&coin).expect("generated Bonsai coin with a bounded value"),
            )
            .expect("builder must accept a matching key and coin at a distinct outpoint");
        keys_used.push(key);
        coins.push(coin);
        total += value;
    }
    if shared {
        builder
            .share_pq_authorization()
            .expect("2 or 3 coins of one key may share from NU9");
    }
    let mut paid = 0;
    if input.one_in(3) {
        let value = u64::from(input.u16()) + 1_000;
        builder
            .add_transparent_output(
                &TransparentAddress::PublicKeyHash(input.array()),
                Zatoshis::from_u64(value).expect("generated payment is within the money range"),
            )
            .expect("builder must accept the generated transparent payment");
        paid += value;
    }
    #[allow(deprecated)]
    let fee = builder
        .get_fee(&zip317::FeeRule::standard())
        .expect("the standard fee is defined for these transparent inputs and outputs");
    let change = total.checked_sub(paid + fee.into_u64())?;
    let change_key = input.below(keys::KEY_COUNT);
    builder
        .add_transparent_pq_output::<Infallible>(
            ParameterSet::Bonsai,
            &rs::commitment(&rs::single_key_body(&keys::public_key(change_key)).expect("40 bytes")),
            Zatoshis::from_u64(change).expect("change is bounded by the generated input total"),
        )
        .expect("builder must accept the generated Bonsai change output");
    Some(Case {
        builder,
        keys: keys_used,
        coins,
        lock_time_shift: 1 + input.u32() % 1000,
        shared,
    })
}

fn bytes(tx: &Transaction) -> Vec<u8> {
    let mut out = Vec::new();
    tx.write(&mut out).expect("writing to a Vec");
    out
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Checks a finished transaction against the reference and the production verifier, and
/// each request digest the wallet signed against the reference's digest.
fn check_finished(tx: &Transaction, coins: &[Coin], digests: &[(usize, [u8; 32])], what: &str) {
    let encoded = bytes(tx);
    let Some(model) = Tx::decode(&encoded, &[], coins) else {
        panic!(
            "{what}: the reference cannot read the finished transaction {}",
            hex(&encoded)
        );
    };
    if model.encode() != encoded {
        panic!("{what}: the reference re-encodes the finished transaction differently");
    }
    for (index, digest) in digests {
        STATS.bump(4);
        let expected = model.pq_signature_digest(*index);
        if *digest != expected {
            panic!(
                "{what}: input {index} was signed over {}, the reference digest is {}",
                hex(digest),
                hex(&expected)
            );
        }
    }
    let pq: Vec<PqTxOut> = coins.iter().map(|c| prod::pq_coin(c).unwrap()).collect();
    let production = prod::verify_all(tx, &[], &pq, coins.len());
    for (index, verdict) in production.iter().enumerate() {
        let reference = model.verify_pq_input(index);
        if !verdict.accepted() || !reference.accepted() {
            panic!(
                "{what}: finished input {index}: production {verdict:?}, reference {}",
                reference.reason()
            );
        }
    }
    STATS.bump(5);
}

fn external(case: Case, input: &mut Input<'_>) {
    let Ok(mut unsigned) = case.builder.build_for_pq_signing(
        &TransparentSigningSet::new(),
        &[],
        &[],
        StdRng::seed_from_u64(1),
        &sapling::prover::mock::MockSpendProver,
        &sapling::prover::mock::MockOutputProver,
        #[allow(deprecated)]
        &zip317::FeeRule::standard(),
    ) else {
        panic!("build_for_pq_signing refused a balanced transaction");
    };
    STATS.bump(1);
    let requests = unsigned.pq_signing_requests().to_vec();
    // A shared authorization is signed for the first input alone.
    let signed = if case.shared { 1 } else { case.keys.len() };
    if requests.len() != signed {
        panic!("{} requests for {} inputs", requests.len(), case.keys.len());
    }
    for (index, request) in requests.iter().enumerate() {
        if request.pq_input() != index
            || request.public_key() != keys::public_key(case.keys[index])
            || request.signing_context() != rs::context()
            || request.parameters() != ParameterSet::Bonsai
        {
            panic!("request {index} names the wrong input, key, context or parameters");
        }
    }

    // One round of answers, possibly with an unknown or repeated request.
    let mut answers: Vec<(PqSigningRequestId, Vec<u8>)> = Vec::new();
    let mut expected = true;
    for (index, request) in requests.iter().enumerate() {
        let a = match answer(input) {
            Answer::Skip => Answer::Good,
            a => a,
        };
        let sig = signature(a, case.keys[index], request);
        expected &= a == Answer::Good;
        answers.push((request.id(), sig));
    }
    match input.below(16) {
        0 => {
            let (id, sig) = answers[input.below(answers.len())].clone();
            answers.push((id, sig));
            expected = false;
        }
        1 => {
            let last = answers.len() - 1;
            answers.swap(0, last);
        }
        _ => {}
    }
    let applied = unsigned.apply_pq_signatures(answers.clone());
    if applied.is_ok() != expected {
        panic!("apply_pq_signatures: production {applied:?}, reference accepts all: {expected}");
    }
    STATS.bump(if expected { 2 } else { 3 });
    if applied.is_err() {
        // Nothing was applied: the good signatures still go in.
        let good = requests
            .iter()
            .enumerate()
            .map(|(index, r)| (r.id(), signature(Answer::Good, case.keys[index], r)));
        if let Err(e) = unsigned.apply_pq_signatures(good) {
            panic!("apply_pq_signatures refused good signatures after a refused set: {e:?}");
        }
    }
    let tx = match unsigned.finish() {
        Ok(result) => result.transaction().clone(),
        Err(e) => panic!("finish refused a fully signed transaction: {e:?}"),
    };
    let digests: Vec<_> = requests
        .iter()
        .map(|r| (r.pq_input(), *r.digest()))
        .collect();
    check_finished(&tx, &case.coins, &digests, "builder");
}

/// The effects of a transaction without its authorization, as a PCZT role outside Common
/// names them.
struct Effects;

impl zcash_primitives::transaction::Authorization for Effects {
    type TransparentAuth = tbundle::EffectsOnly;
    type SaplingAuth = sapling::bundle::EffectsOnly;
    type OrchardAuth = orchard::bundle::EffectsOnly;
}

/// The transaction's effects, derived from the PCZT parts alone, as a PCZT role does.
fn effects(parts: &PcztParts<LocalNetwork>, lock_time: u32) -> TransactionData<Effects> {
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
    TransactionData::from_parts_v7_with_pq(
        parts.consensus_branch_id,
        lock_time,
        parts.expiry_height,
        parts
            .transparent
            .as_ref()
            .and_then(|b| b.extract_effects().unwrap()),
        None,
        None,
        None,
        {
            let mut deltas = ValueDeltas::default();
            deltas.transparent = transparent;
            deltas.fee = -transparent;
            let mut fields = V7Fields::default();
            fields.value_deltas = deltas;
            fields
        },
        parts
            .pq_transparent
            .as_ref()
            .and_then(|b| b.extract_effects().unwrap()),
    )
    .unwrap()
}

struct Bind;

impl MapAuth<Unbound, tbundle::Authorized> for Bind {
    fn map_script_sig(&self, script_sig: zcash_script::script::Sig) -> Script {
        Script::from(&script_sig)
    }
    fn map_authorization(&self, _: Unbound) -> tbundle::Authorized {
        tbundle::Authorized
    }
}

fn extract(parts: &PcztParts<LocalNetwork>, lock_time: u32) -> Transaction {
    TransactionData::<Authorized>::from_parts_v7_with_pq(
        parts.consensus_branch_id,
        lock_time,
        parts.expiry_height,
        parts
            .transparent
            .as_ref()
            .and_then(|b| b.extract().unwrap())
            .map(|b| b.map_authorization(Bind)),
        None,
        None,
        None,
        effects(parts, lock_time).v7_fields().unwrap().clone(),
        parts
            .pq_transparent
            .as_ref()
            .and_then(|b| b.extract().unwrap()),
    )
    .unwrap()
    .freeze()
    .unwrap()
}

fn pczt(case: Case, input: &mut Input<'_>) {
    let Ok(result) = case
        .builder
        .build_for_pczt(StdRng::seed_from_u64(1), &zip317::FeeRule::standard())
    else {
        panic!("build_for_pczt refused a balanced transaction");
    };
    STATS.bump(1);
    let mut parts = result.pczt_parts;
    let lock_time = parts.lock_time;
    let tx = effects(&parts, lock_time);
    let mut digests = Vec::new();

    // Signer passes until every input is signed: the first with fuzzed answers, the next
    // with good ones. A refused pass leaves the section unchanged.
    for pass in 0..3 {
        let mut expected = true;
        let mut seen = Vec::new();
        let result = parts.pq_transparent.as_mut().unwrap().sign(&tx, |request| {
            let index = request.pq_input();
            let key = case.keys[index];
            if request.public_key() != keys::public_key(key)
                || request.signing_context() != rs::context()
            {
                panic!("PCZT request {index} names the wrong key or context");
            }
            seen.push((index, *request.digest()));
            let a = if pass == 0 {
                answer(input)
            } else {
                Answer::Good
            };
            if let Answer::Skip = a {
                return Ok::<_, Infallible>(None);
            }
            let sig = signature(a, key, request);
            expected &= a == Answer::Good;
            Ok(Some(sig))
        });
        digests.extend(seen);
        if result.is_ok() != expected {
            panic!(
                "PCZT signer pass {pass}: production {result:?}, reference accepts all: {expected}"
            );
        }
        STATS.bump(if expected { 2 } else { 3 });
        let bundle = parts.pq_transparent.as_ref().unwrap();
        let signed = if case.shared { 1 } else { case.keys.len() };
        if bundle.inputs().iter().take(signed).all(|input| {
            input
                .single_key_public_key()
                .is_some_and(|key| input.partial_signatures().contains_key(key))
        }) {
            break;
        }
    }
    digests.sort();
    digests.dedup();
    if case.shared {
        check_marker_disagreement(&parts, &tx, input);
    }
    let bundle = parts.pq_transparent.as_mut().unwrap();
    if let Err(e) = bundle.finalize_spends(&tx) {
        panic!("the Spend Finalizer refused a fully signed section: {e:?}");
    }
    let finished = extract(&parts, lock_time);
    check_finished(&finished, &case.coins, &digests, "PCZT");

    // The finished section again: its scriptSigs verify for this transaction only.
    STATS.bump(6);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    if let Err(e) = bundle.prepare_signing::<_, Infallible>(&tx) {
        panic!("the PCZT Signer refused its own finished scriptSigs: {e:?}");
    }
    let other = effects(&parts, lock_time.wrapping_add(case.lock_time_shift));
    let bundle = parts.pq_transparent.as_mut().unwrap();
    if bundle.prepare_signing::<_, Infallible>(&other).is_ok() {
        panic!("the PCZT Signer accepted scriptSigs for a transaction with another lock time");
    }
}

/// `input` with the shared authorization marker if `marked`, and without it otherwise,
/// made through `Input::parse` as a wallet outside Common makes one.
fn with_marker(input: &PqInput, marked: bool) -> PqInput {
    let mut proprietary = input.proprietary().clone();
    proprietary.remove(SHARED_AUTHORIZATION_KEY);
    if marked {
        proprietary.insert(
            SHARED_AUTHORIZATION_KEY.into(),
            SHARED_AUTHORIZATION_VALUE.to_vec(),
        );
    }
    PqInput::parse(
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
        input.key_origins().clone(),
        proprietary,
    )
    .expect("an input of a valid section parses again")
}

/// Takes the shared authorization marker off one input of the signed shared section, or
/// off every input but one, and checks that every role refuses the result rather than
/// treating it as a section whose inputs each sign alone.
fn check_marker_disagreement(
    parts: &PcztParts<LocalNetwork>,
    tx: &TransactionData<Effects>,
    input: &mut Input<'_>,
) {
    let section = parts.pq_transparent.as_ref().unwrap();
    if section.sighash_variant() != Ok(PqSighashVariant::Shared) {
        panic!("a shared case gave a section that does not share");
    }
    let count = section.inputs().len();
    let index = input.below(count);
    let keep_only = input.bool();
    let mut tampered = section.clone();
    for (i, original) in section.inputs().iter().enumerate() {
        let marked = if keep_only { i == index } else { i != index };
        tampered.inputs_mut()[i] = with_marker(original, marked);
    }
    if tampered.sighash_variant().is_ok() {
        panic!("inputs that disagree on the marker gave a signing variant");
    }
    let signed = tampered.clone().sign::<_, Infallible>(tx, |_| {
        panic!("the Signer asked to sign a section whose inputs disagree")
    });
    if signed.is_ok() {
        panic!("the Signer accepted a section whose inputs disagree on the marker");
    }
    if tampered.clone().finalize_spends(tx).is_ok() {
        panic!("the Spend Finalizer accepted a section whose inputs disagree on the marker");
    }
    if section.clone().merge(tampered.clone()).is_some() {
        panic!("the Combiner merged a section whose inputs disagree on the marker");
    }
    if tampered.extract().is_ok() {
        panic!("the Transaction Extractor accepted a section whose inputs disagree on the marker");
    }
}

pub fn run(data: &[u8]) {
    replay(data);
}

/// Report the signing path only after the finished transaction has been checked.
pub fn replay(data: &[u8]) -> Option<&'static str> {
    let mut input = Input::new(data);
    let first = input.u8();
    let use_pczt = first & 1 == 1;
    let shared = first & 2 == 2;
    let case = case(&mut input, shared)?;
    if use_pczt {
        pczt(case, &mut input);
    } else {
        external(case, &mut input);
    }
    STATS.case_done();
    Some(match (shared, use_pczt) {
        (false, false) => "individual_external",
        (false, true) => "individual_pczt",
        (true, false) => "shared_external",
        (true, true) => "shared_pczt",
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn skips_a_wallet_case_that_cannot_pay_the_fee() {
        // One 100,000-zatoshi coin pays a 50,000-zatoshi fee. The payment starts
        // at 1,000 zatoshis, so the largest payment leaves too little for the fee.
        let mut bytes = vec![0; 3]; // height, one input, key
        bytes.extend([0; 4 + 32 + 1]); // minimum value, transaction ID, output index
        bytes.push(0); // include a payment
        assert!(case(&mut Input::new(&bytes), false).is_some());
        bytes.extend(u16::MAX.to_le_bytes());
        assert!(case(&mut Input::new(&bytes), false).is_none());
    }

    /// A shared case on each path: the builder asks for one signature, the roles refuse
    /// the section with the marker taken off some inputs, and the finished transaction
    /// verifies under the reference and the production verifier.
    #[test]
    fn a_shared_case_runs_on_both_paths() {
        for first in [2u8, 3] {
            for tamper in [0u8, 1] {
                // The first byte, a height, 2 inputs, a key, each coin's value, outpoint
                // and index, no payment, a change key, a lock-time shift, a good answer,
                // the input to tamper with and how, and answers to submit in order.
                let mut bytes = vec![first, 5, 0, 1];
                for _ in 0..2 {
                    bytes.extend([0xff; 4]);
                    bytes.extend([7; 32]);
                    bytes.push(0);
                }
                bytes.extend([1, 2, 0, 0, 0, 1, 0x0f, tamper, tamper, 2]);
                let mut input = Input::new(&bytes);
                input.u8();
                let built = case(&mut input, true).expect("the shared case pays the fee");
                assert!(built.shared && built.keys.len() == 2);
                run(&bytes);
            }
        }
    }

    #[test]
    fn shared_wallet_seeds_match_the_saved_examples() {
        let (_, seeds) = crate::corpus::seeds()
            .into_iter()
            .find(|(name, _)| *name == "pq_wallet")
            .unwrap();
        for (name, bytes) in seeds {
            if name.starts_with("shared-") {
                let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("seeds/pq_wallet")
                    .join(&name);
                assert_eq!(bytes, std::fs::read(path).unwrap(), "{name}");
            }
        }
    }

    #[test]
    fn wallet_seeds_reach_the_named_first_pass_answers() {
        let wallet = crate::corpus::seeds()
            .into_iter()
            .find(|(target, _)| *target == "pq_wallet")
            .unwrap()
            .1;
        for path in 0..2 {
            for count in 1..=3 {
                for (code, expected) in [
                    (0x00, Answer::OtherMessage),
                    (0x0f, Answer::Good),
                    (0x31, Answer::OtherKey),
                    (0x52, Answer::Flipped(7)),
                    (0x73, Answer::Short),
                    (0x94, Answer::Long),
                    (0x05, Answer::Skip),
                ] {
                    let name = format!("p{path}-i{}-a{code:02x}", count - 1);
                    let (_, generated) = wallet.iter().find(|(n, _)| n == &name).unwrap();
                    let committed = std::fs::read(
                        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                            .join("seeds/pq_wallet")
                            .join(&name),
                    )
                    .unwrap();
                    assert_eq!(generated, &committed, "{name}");
                    let mut input = Input::new(&committed);
                    assert_eq!(input.bool(), path == 1);
                    let built = case(&mut input, false).expect("seed pays the fee");
                    assert_eq!(built.coins.len(), count);
                    for _ in 0..count {
                        assert!(!input.is_empty(), "missing signing answer in {name}");
                        assert_eq!(answer(&mut input), expected, "{name}");
                    }
                    assert_eq!(input.u8(), 2, "submit in order for {name}");
                    assert!(input.is_empty());
                }
            }
        }
    }
}
