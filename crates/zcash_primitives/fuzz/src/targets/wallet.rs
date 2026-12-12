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
//! - a set of signatures is accepted exactly when the reference's Bonsai check accepts
//!   every one of them (and no request is unknown or repeated);
//! - the finished transaction reads back, under the reference's decoder, as the same bytes,
//!   and both the production verifier and the reference accept every PQ input;
//! - a PCZT Signer given the finished section again verifies the existing `scriptSig`s
//!   (the `verify_spend` path): it accepts them for the same transaction, and refuses them
//!   for one with another lock time, which they were not signed for.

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
    pq::pczt::Bundle,
    v7::{PqTxOut, V7Fields, ValueDeltas},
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

/// The reference's Bonsai check of a signature for `request` by key `key`.
fn reference_accepts(key: usize, request: &PqSigningRequest, sig: &[u8]) -> bool {
    sig.len() == rs::SIGNATURE_BYTES
        && zpq_blake2_160::verify(&keys::public_key(key), request.digest(), rs::context(), sig)
}

struct Case {
    builder: Builder<LocalNetwork, ()>,
    /// The key of each PQ input, in input order.
    keys: Vec<usize>,
    coins: Vec<Coin>,
    lock_time_shift: u32,
}

fn case(input: &mut Input<'_>) -> Option<Case> {
    let height = NU8 + u32::from(input.u8());
    let mut builder = Builder::new(
        network(),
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
    for index in 0..1 + input.below(3) {
        let key = input.below(keys::KEY_COUNT);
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
    if requests.len() != case.keys.len() {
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
        expected &= reference_accepts(case.keys[index], request, &sig);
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
            .and_then(Bundle::extract_effects),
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
    // with good ones. A refused pass may leave signatures accepted before the error.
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
            // The signer stops at the first refused signature.
            if expected {
                expected = reference_accepts(key, request, &sig);
            }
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
        if bundle.inputs().iter().all(|input| {
            input
                .single_key_public_key()
                .is_some_and(|key| input.partial_signatures().contains_key(key))
        }) {
            break;
        }
    }
    digests.sort();
    digests.dedup();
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

pub fn run(data: &[u8]) {
    let mut input = Input::new(data);
    let use_pczt = input.bool();
    let Some(case) = case(&mut input) else {
        return;
    };
    if use_pczt {
        pczt(case, &mut input);
    } else {
        external(case, &mut input);
    }
    STATS.case_done();
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn skips_a_wallet_case_that_cannot_pay_the_fee() {
        // An all-zero case supplies one minimum-value input and requests a payment.
        assert!(case(&mut Input::new(&[])).is_none());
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
                    let built = case(&mut input).expect("seed pays the fee");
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
