//! Every v7 signature digest commits to the post-quantum (PQ) coins that the
//! transaction's PQ inputs spend, through S.4b. A PQ signature's context no longer holds
//! a digest of those coins; it holds only the input's own coin.
//!
//! [`reference_digests`] computes each digest from the bytes that ZIP 248 and the draft
//! PQ transparent ZIP define, with S.4b between S.4 and S.5, without the production digest
//! code. Only the transaction identifier comes from the production code, and this change
//! leaves the identifier alone.

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use ::transparent::{
    address::Script,
    bundle::OutPoint,
    pq::ParameterSet,
    sighash::{SighashType, SignableInput as TransparentSignableInput},
};
use blake2b_simd::Params;
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::{Config, RngAlgorithm, TestRng, TestRunner},
};
use zcash_protocol::value::{ZatBalance, Zatoshis};

use super::transaction::{
    SpentOutputs, Verifying, all_signature_digests, arb_vector_parts, shaped_tx, standard_shape,
    with_spent_outputs,
};
use crate::transaction::{
    TransactionData, TxIdDigester,
    sighash::{SighashError, SignableInput, V7SignatureHashes, signature_hash},
    v7::{PqParts, PqTxIn, PqTxOut},
};

/// `BLAKE2b-256("ZTxPqSpentOutHsh", [])`, the S.4b digest of a transaction without PQ
/// inputs, computed outside this crate with Python's `hashlib.blake2b`.
const EMPTY_PQ_SPENT_OUTPUTS_DIGEST: &str =
    "a75ca9c4c29a38765ce37eeae16602daa650c1b1e89c2b08373602761da37aa9";

fn blake(personal: &[u8; 16], data: &[u8]) -> [u8; 32] {
    Params::new()
        .hash_length(32)
        .personal(personal)
        .hash(data)
        .as_bytes()
        .try_into()
        .unwrap()
}

fn coin(value: u64, commitment: u8) -> PqTxOut {
    PqTxOut::new(
        Zatoshis::const_from_u64(value),
        ParameterSet::Bonsai,
        [commitment; 32],
    )
}

/// The 42 bytes of a PQ coin as S.4b and the PQ signature context take them: the value
/// (8-byte little-endian), the format and scheme bytes, and the commitment.
fn coin_bytes(coin: &PqTxOut) -> Vec<u8> {
    [
        &coin.value().into_u64().to_le_bytes()[..],
        &[coin.format(), coin.scheme()],
        coin.commitment(),
    ]
    .concat()
}

/// S.4b from its definition.
fn reference_pq_spent_outputs_digest(pq: &[PqTxOut]) -> [u8; 32] {
    let coins: Vec<u8> = pq.iter().flat_map(coin_bytes).collect();
    blake(b"ZTxPqSpentOutHsh", &coins)
}

fn outpoint_bytes(outpoint: &OutPoint) -> Vec<u8> {
    [&outpoint.hash()[..], &outpoint.n().to_le_bytes()].concat()
}

/// Every signature digest of `tx`, labelled as [`all_signature_digests`] labels them,
/// with `pq` as the coins its PQ inputs spend.
fn reference_digests(tx: &TransactionData<Verifying>, pq: &[PqTxOut]) -> Vec<(String, [u8; 32])> {
    let txid = tx.digest(TxIdDigester);
    let txid = crate::transaction::txid::to_hash_v7(tx.consensus_branch_id(), &txid).unwrap();
    let (legacy_inputs, amounts, scripts) = match tx.transparent_bundle() {
        Some(bundle) => (
            bundle
                .vin
                .iter()
                .map(|txin| (txin.prevout().clone(), txin.sequence()))
                .collect(),
            bundle.authorization.amounts.clone(),
            bundle.authorization.script_pubkeys.clone(),
        ),
        None => (vec![], vec![], vec![]),
    };
    let script_field = |script: &Script| {
        let bytes = &script.0.0;
        assert!(bytes.len() < 0xfd, "a one-byte compactSize length");
        [&[bytes.len() as u8][..], bytes].concat()
    };
    // S.1 to S.4b.
    let amounts_bytes: Vec<u8> = amounts
        .iter()
        .flat_map(|a| a.into_u64().to_le_bytes())
        .collect();
    let scripts_bytes: Vec<u8> = scripts.iter().flat_map(script_field).collect();
    let prefix = [
        &[0x00][..],
        txid.as_bytes(),
        &blake(b"ZTxTrAmountsHash", &amounts_bytes),
        &blake(b"ZTxTrScriptsHash", &scripts_bytes),
        &reference_pq_spent_outputs_digest(pq),
    ]
    .concat();
    // S.5 and S.6 (each below 253, so one byte), then S.7.
    let digest = |bundle_type: u8, context: &[u8]| {
        blake(
            b"ZcashSigHash_v7_",
            &[&prefix[..], &[bundle_type, 0], context].concat(),
        )
    };

    let mut digests = Vec::new();
    for (index, (prevout, sequence)) in legacy_inputs.iter().enumerate() {
        let context = [
            &outpoint_bytes(prevout)[..],
            &amounts[index].into_u64().to_le_bytes(),
            &script_field(&scripts[index]),
            &sequence.to_le_bytes(),
            &u16::try_from(index).unwrap().to_le_bytes(),
        ]
        .concat();
        digests.push((alloc::format!("t {index}"), digest(0, &context)));
    }
    let shielded = [
        (2, tx.sapling_bundle().map(|b| b.shielded_spends().len())),
        (3, tx.orchard_bundle().map(|b| b.actions().len())),
        (4, tx.ironwood_bundle().map(|b| b.actions().len())),
    ];
    for (bundle_type, count) in shielded {
        let Some(count) = count else { continue };
        for index in 0..count {
            let context = u16::try_from(index).unwrap().to_le_bytes();
            digests.push((
                alloc::format!("s {bundle_type} {index}"),
                digest(bundle_type, &context),
            ));
        }
        digests.push((
            alloc::format!("s {bundle_type} b"),
            digest(bundle_type, &[]),
        ));
    }
    for (index, txin) in tx
        .pq_parts()
        .map_or(&[][..], |p| p.inputs())
        .iter()
        .enumerate()
    {
        // The tag, the previous output, the spent coin, the sequence number and the
        // position: 100 bytes, with no digest of the other PQ coins.
        let context = [
            &b"ZTxPqSigContext_"[..],
            &outpoint_bytes(txin.prevout()),
            &coin_bytes(&pq[index]),
            &txin.sequence().to_le_bytes(),
            &u16::try_from(index).unwrap().to_le_bytes(),
        ]
        .concat();
        assert_eq!(context.len(), 100);
        digests.push((alloc::format!("p {index}"), digest(0, &context)));
    }
    digests
}

/// The PQ inputs of the mixed and PQ-only transactions.
fn pq_inputs() -> Vec<PqTxIn<::transparent::bundle::Authorized>> {
    vec![
        PqTxIn::from_parts(OutPoint::new([2; 32], 5), Script::default(), 0xffff_fffe),
        PqTxIn::from_parts(OutPoint::new([3; 32], 1), Script::default(), 0),
    ]
}

/// The coins the mixed transaction's PQ inputs spend: 2,000 zatoshis locked to one
/// party's commitment, and 1 locked to another's.
fn mixed_coins() -> Vec<PqTxOut> {
    vec![coin(2_000, 0x33), coin(1, 0x44)]
}

/// The coins the PQ-only transaction's PQ inputs spend, worth what the legacy inputs
/// it replaces were worth.
fn pq_only_coins() -> Vec<PqTxOut> {
    vec![coin(2_000_000, 0x33), coin(500_000, 0x44)]
}

/// A transaction with every kind of signer: two legacy transparent inputs, two Sapling
/// spends, two Orchard actions and two Ironwood actions, changed by `edit` and paired
/// with the outputs its legacy inputs spend. Its proofs and signatures do not verify,
/// which the digests do not depend on.
fn every_signer(
    edit: impl FnOnce(&mut TransactionData<crate::transaction::Authorized>, &mut SpentOutputs),
) -> TransactionData<Verifying> {
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let parts = arb_vector_parts().new_tree(&mut runner).unwrap().current();
    let (tx, mut spent) = shaped_tx(&parts, standard_shape());
    let mut data = tx.into_data();
    edit(&mut data, &mut spent);
    with_spent_outputs(&data, spent)
}

/// [`every_signer`] with two PQ inputs, spending [`mixed_coins`], and one PQ output worth
/// as much, so the transparent delta stays as it was.
fn mixed() -> TransactionData<Verifying> {
    every_signer(|data, _| {
        data.pq = Some(PqParts::from_parts(pq_inputs(), vec![coin(2_001, 0x11)]));
    })
}

/// [`every_signer`] with one PQ output and no PQ input. The output takes its 10,000
/// zatoshis from the fee, which drops to 10,000.
fn pq_outputs_only() -> TransactionData<Verifying> {
    every_signer(|data, _| {
        data.pq = Some(PqParts::from_parts(vec![], vec![coin(10_000, 0x11)]));
        let deltas = &mut data.v7.as_mut().unwrap().value_deltas;
        deltas.transparent = (deltas.transparent - ZatBalance::const_from_i64(10_000)).unwrap();
        deltas.fee = (deltas.fee + ZatBalance::const_from_i64(10_000)).unwrap();
    })
}

/// [`every_signer`] with its legacy inputs replaced by two PQ inputs spending
/// [`pq_only_coins`].
fn pq_only() -> TransactionData<Verifying> {
    every_signer(|data, spent| {
        data.transparent_bundle.as_mut().unwrap().vin.clear();
        spent.amounts.clear();
        spent.script_pubkeys.clear();
        data.pq = Some(PqParts::from_parts(pq_inputs(), vec![]));
    })
}

fn production_digests(tx: &TransactionData<Verifying>, pq: &[PqTxOut]) -> Vec<(String, [u8; 32])> {
    all_signature_digests(tx, &tx.digest(TxIdDigester), pq)
}

#[test]
fn the_empty_pq_spent_outputs_digest_has_the_specified_value() {
    assert_eq!(
        hex::encode(reference_pq_spent_outputs_digest(&[])),
        EMPTY_PQ_SPENT_OUTPUTS_DIGEST
    );
}

/// The production digests of every signer equal the reference for a mixed transaction,
/// two transactions without PQ inputs, and a transaction whose only inputs are PQ.
#[test]
fn every_digest_matches_the_reference_with_and_without_pq_inputs() {
    let cases: [(&str, TransactionData<Verifying>, Vec<PqTxOut>, usize); 4] = [
        ("mixed", mixed(), mixed_coins(), 2),
        ("no PQ entries", every_signer(|_, _| ()), vec![], 2),
        ("PQ outputs only", pq_outputs_only(), vec![], 2),
        ("PQ inputs only", pq_only(), pq_only_coins(), 0),
    ];
    for (name, tx, pq, legacy_inputs) in cases {
        let production = production_digests(&tx, &pq);
        assert_eq!(production, reference_digests(&tx, &pq), "{name}");
        let count = |kind: &str| {
            production
                .iter()
                .filter(|(label, _)| label.starts_with(kind))
                .count()
        };
        assert_eq!(count("t "), legacy_inputs, "{name}");
        assert_eq!(count("s "), 9, "{name}");
        assert_eq!(count("p "), pq.len(), "{name}");
    }
}

/// A host that describes the spent PQ coins to two signers in two ways gets digests that
/// differ for every signer, legacy transparent, shielded and PQ alike, though the
/// transaction and its identifier are the same. Before S.4b, only the PQ signers'
/// digests differed.
#[test]
fn every_signer_commits_to_each_spent_pq_coin() {
    let tx = mixed();
    let truth = mixed_coins();
    let honest = production_digests(&tx, &truth);
    assert_eq!(honest.len(), 2 + 9 + 2);
    let stories = [
        // The same total split the other way, which the transparent delta cannot tell.
        ("values swapped", vec![coin(1, 0x33), coin(2_000, 0x44)]),
        // Coin 0 locked to another party.
        ("owner changed", vec![coin(2_000, 0x55), coin(1, 0x44)]),
        // The same coins in the other order.
        ("coins swapped", vec![coin(1, 0x44), coin(2_000, 0x33)]),
        ("value changed", vec![coin(2_001, 0x33), coin(1, 0x44)]),
    ];
    for (story, coins) in stories {
        let told = production_digests(&tx, &coins);
        for ((label, honest), (told_label, told)) in honest.iter().zip(&told) {
            assert_eq!(label, told_label);
            assert_ne!(
                honest, told,
                "{label} does not commit to the PQ coins: {story}"
            );
        }
        assert_eq!(told, reference_digests(&tx, &coins), "{story}");
    }
}

/// A digest needs one PQ coin per PQ input. The one-shot `signature_hash` takes none, so
/// it refuses a transaction with PQ inputs rather than commit to an empty list, and
/// agrees with the prepared digests of one without.
#[test]
fn a_digest_needs_one_coin_per_pq_input() {
    let tx = mixed();
    let coins = mixed_coins();
    let more = [coins.clone(), vec![coin(5, 0x66)]].concat();
    for wrong in [&[][..], &coins[..1], &more[..]] {
        assert_eq!(
            V7SignatureHashes::new(&tx, &tx.paired_with_prevouts(wrong)).err(),
            Some(SighashError::SpentOutputMismatch),
            "{} coins",
            wrong.len()
        );
    }
    // Each coin must also be at its input's previous output. Coins found out of order
    // are an error, not digests that commit to each coin in another input's place.
    let mut out_of_order = tx.paired_with_prevouts(&coins);
    out_of_order.swap(0, 1);
    assert_eq!(
        V7SignatureHashes::new(&tx, &out_of_order).err(),
        Some(SighashError::SpentOutputMismatch)
    );

    let legacy_input = |tx: &TransactionData<Verifying>| {
        let bundle = tx.transparent_bundle().unwrap();
        let (amount, script) = (
            bundle.authorization.amounts[0],
            bundle.authorization.script_pubkeys[0].clone(),
        );
        let input = TransparentSignableInput::from_parts(
            bundle,
            SighashType::ALL,
            0,
            &script,
            &script,
            amount,
        )
        .unwrap();
        signature_hash(
            tx,
            &SignableInput::Transparent(input),
            &tx.digest(TxIdDigester),
        )
        .map(|digest| *digest.as_ref())
    };
    assert_eq!(
        legacy_input(&tx).err(),
        Some(SighashError::SpentOutputMismatch)
    );

    let without = pq_outputs_only();
    let prepared = production_digests(&without, &[]);
    assert_eq!(prepared[0].0, "t 0");
    assert_eq!(legacy_input(&without).unwrap(), prepared[0].1);
}

/// No hash type gives a digest that leaves the PQ coins out, as `SIGHASH_ANYONECANPAY`
/// leaves the other inputs' coins out of ZIP 244's digests. A legacy input of a
/// transaction with PQ inputs has a digest for `SIGHASH_ALL` alone, and it commits to
/// S.4b. (A PQ signature implicitly uses `SIGHASH_ALL`, and a shielded signature has no hash
/// type.)
#[test]
fn only_sighash_all_has_a_digest_with_pq_inputs() {
    let tx = mixed();
    let coins = mixed_coins();
    let prepared = V7SignatureHashes::new(&tx, &tx.paired_with_prevouts(&coins)).unwrap();
    let bundle = tx.transparent_bundle().unwrap();
    let (amount, script) = (
        bundle.authorization.amounts[0],
        bundle.authorization.script_pubkeys[0].clone(),
    );
    let digest = |hash_type| {
        let input =
            TransparentSignableInput::from_parts(bundle, hash_type, 0, &script, &script, amount)
                .unwrap();
        prepared
            .signature_hash(&SignableInput::Transparent(input))
            .map(|digest| *digest.as_ref())
    };
    let reference = reference_digests(&tx, &coins);
    assert_eq!(reference[0].0, "t 0");
    assert_eq!(digest(SighashType::ALL), Ok(reference[0].1));
    for hash_type in [
        SighashType::NONE,
        SighashType::SINGLE,
        SighashType::ALL_ANYONECANPAY,
        SighashType::NONE_ANYONECANPAY,
        SighashType::SINGLE_ANYONECANPAY,
    ] {
        assert_eq!(
            digest(hash_type),
            Err(SighashError::UnsupportedHashType(hash_type.encode()))
        );
    }
}
