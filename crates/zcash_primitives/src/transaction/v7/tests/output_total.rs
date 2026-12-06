//! The v7 output total rule: the legacy and post-quantum transparent outputs of a
//! transaction are worth at most `MAX_MONEY` together. The rules sum them with checked
//! arithmetic, so no total wraps, and zero-value outputs stay valid.

use alloc::vec;
use alloc::vec::Vec;

use ::transparent::{
    address::Script,
    bundle::{Authorized, Bundle, OutPoint, TxIn, TxOut},
    pq::ParameterSet,
};
use zcash_protocol::{
    consensus::{BlockHeight, BranchId},
    value::{ZatBalance, Zatoshis},
};
use zcash_script::script::Code;

use crate::transaction::{
    Authorized as AuthorizedTransaction, TransactionData,
    v7::{CoinbaseBundle, PqParts, PqTxIn, PqTxOut, TransactionRuleError, V7Fields},
};

/// 21 million coins of 10^8 zatoshis. The tests use this number, not the implementation's
/// constant, so that a wrong constant fails them.
const MAX_MONEY: u64 = 2_100_000_000_000_000;

/// A v7 transaction with one legacy and one PQ input, and legacy and PQ outputs worth
/// `legacy` and `pq`. Its transparent and fee deltas are zero, which the delta rule
/// accepts for any outputs when the transaction has inputs.
fn with_outputs(legacy: &[u64], pq: &[u64]) -> TransactionData<AuthorizedTransaction> {
    let zat = |value| Zatoshis::from_u64(value).unwrap();
    let script = || Script(Code(vec![0x51]));
    let legacy = Bundle {
        vin: vec![TxIn::from_parts(OutPoint::new([1; 32], 0), script(), 0)],
        vout: legacy
            .iter()
            .map(|&v| TxOut::new(zat(v), script()))
            .collect(),
        authorization: Authorized,
    };
    let pq = PqParts::from_parts(
        vec![PqTxIn::from_parts(OutPoint::new([2; 32], 0), script(), 0)],
        pq.iter()
            .map(|&v| PqTxOut::new(zat(v), ParameterSet::Bonsai, [0x11; 32]))
            .collect(),
    );
    TransactionData::from_parts_v7_with_pq(
        BranchId::Nu8,
        0,
        100u32.into(),
        Some(legacy),
        None,
        None,
        None,
        V7Fields::default(),
        Some(pq),
    )
    .expect("construction checks only the bundle-local rules")
}

/// Totals up to `MAX_MONEY` pass, whichever list holds the value, and zero-value outputs
/// of both kinds pass.
#[test]
fn outputs_worth_at_most_max_money_together_pass() {
    let half = MAX_MONEY / 2;
    for (legacy, pq) in [
        (&[0][..], &[0][..]),
        (&[0, 0], &[0, 0]),
        (&[MAX_MONEY], &[0]),
        (&[0], &[MAX_MONEY]),
        (&[MAX_MONEY], &[]),
        (&[], &[MAX_MONEY]),
        (&[half], &[MAX_MONEY - half]),
        (&[MAX_MONEY - 1], &[1]),
        (&[half, 0], &[0, MAX_MONEY - half]),
    ] {
        assert_eq!(
            with_outputs(legacy, pq).check_v7_transaction_rules(),
            Ok(()),
            "legacy {legacy:?}, PQ {pq:?}"
        );
    }
}

/// One zatoshi above `MAX_MONEY` fails, including totals that neither list reaches alone.
#[test]
fn outputs_worth_more_than_max_money_together_fail() {
    let half = MAX_MONEY / 2;
    for (legacy, pq) in [
        (&[MAX_MONEY][..], &[1][..]),
        (&[1], &[MAX_MONEY]),
        (&[half + 1], &[MAX_MONEY - half]),
        (&[MAX_MONEY, 1], &[]),
        (&[], &[MAX_MONEY, 1]),
        (&[MAX_MONEY], &[MAX_MONEY]),
    ] {
        assert_eq!(
            with_outputs(legacy, pq).check_v7_transaction_rules(),
            Err(TransactionRuleError::TransparentOutputTotalTooLarge),
            "legacy {legacy:?}, PQ {pq:?}"
        );
    }
}

/// Totals past `i64::MAX` and past `u64::MAX` fail with the same error and do not wrap.
/// 4,393 outputs of `MAX_MONEY` exceed `i64::MAX`, and 8,785 exceed `u64::MAX`.
#[test]
fn totals_that_overflow_64_bits_fail_without_wrapping() {
    let past_i64 = 4_393;
    let past_u64 = 8_785;
    assert!(u128::from(MAX_MONEY) * past_i64 > i64::MAX as u128);
    assert!(u128::from(MAX_MONEY) * past_u64 > u128::from(u64::MAX));
    let all = |n: u128| vec![MAX_MONEY; usize::try_from(n).unwrap()];
    let split = |n: u128| {
        let legacy = usize::try_from(n / 2).unwrap();
        let pq = usize::try_from(n).unwrap() - legacy;
        (vec![MAX_MONEY; legacy], vec![MAX_MONEY; pq])
    };
    let mut cases: Vec<(Vec<u64>, Vec<u64>)> = vec![
        (all(past_i64), vec![]),
        (vec![], all(past_i64)),
        (all(past_u64), vec![]),
        (vec![], all(past_u64)),
    ];
    cases.push(split(past_i64));
    cases.push(split(past_u64));
    for (legacy, pq) in cases {
        assert_eq!(
            with_outputs(&legacy, &pq).check_v7_transaction_rules(),
            Err(TransactionRuleError::TransparentOutputTotalTooLarge),
            "{} legacy and {} PQ outputs of MAX_MONEY",
            legacy.len(),
            pq.len()
        );
    }
}

/// The block subsidy of the coinbase transactions below.
const SUBSIDY: u64 = 156_250_000;

/// A coinbase transaction with no lockbox deposits whose block has no other transactions,
/// so its coinbase delta is the subsidy, paying legacy and PQ outputs worth `legacy` and
/// `pq`. Its transparent delta is the negated subsidy, which the delta rule requires of
/// outputs worth exactly the subsidy.
fn coinbase_with_outputs(legacy: &[u64], pq: &[u64]) -> TransactionData<AuthorizedTransaction> {
    let zat = |value| Zatoshis::from_u64(value).unwrap();
    let subsidy = i64::try_from(SUBSIDY).unwrap();
    let height = BlockHeight::from_u32(3_000_001);
    let mut fields = V7Fields {
        coinbase_bundle: Some(
            CoinbaseBundle::new(height, zat(SUBSIDY), vec![], vec![], None).unwrap(),
        ),
        ..V7Fields::default()
    };
    fields.value_deltas.coinbase = ZatBalance::const_from_i64(subsidy);
    fields.value_deltas.transparent = ZatBalance::const_from_i64(-subsidy);
    let legacy = Bundle {
        vin: vec![],
        vout: legacy
            .iter()
            .map(|&v| TxOut::new(zat(v), Script(Code(vec![0x51]))))
            .collect(),
        authorization: Authorized,
    };
    let pq = PqParts::from_parts(
        vec![],
        pq.iter()
            .map(|&v| PqTxOut::new(zat(v), ParameterSet::Bonsai, [0x11; 32]))
            .collect(),
    );
    TransactionData::from_parts_v7_with_pq(
        BranchId::Nu8,
        0,
        height,
        Some(legacy),
        None,
        None,
        None,
        fields,
        Some(pq),
    )
    .expect("a coinbase transaction may pay legacy and PQ outputs")
}

/// Coinbase transactions keep their treatment. A coinbase transaction has no inputs, so
/// its transparent delta is the negated output total, and a delta is at least
/// `-MAX_MONEY`: the delta rule already held its outputs to the cap. Zero-value outputs of
/// both kinds stay valid beside the outputs that pay the subsidy. Outputs past the cap
/// still fail; before the output total rule, the delta rule rejected them.
#[test]
fn coinbase_transactions_keep_their_treatment() {
    for (legacy, pq) in [
        (&[SUBSIDY][..], &[][..]),
        (&[], &[SUBSIDY]),
        (&[SUBSIDY, 0], &[0]),
        (&[0], &[0, SUBSIDY]),
    ] {
        assert_eq!(
            coinbase_with_outputs(legacy, pq).check_v7_transaction_rules(),
            Ok(()),
            "legacy {legacy:?}, PQ {pq:?}"
        );
    }
    for (legacy, pq) in [
        (&[MAX_MONEY][..], &[SUBSIDY][..]),
        (&[MAX_MONEY, SUBSIDY], &[]),
    ] {
        assert_eq!(
            coinbase_with_outputs(legacy, pq).check_v7_transaction_rules(),
            Err(TransactionRuleError::TransparentOutputTotalTooLarge),
            "legacy {legacy:?}, PQ {pq:?}"
        );
    }
}
