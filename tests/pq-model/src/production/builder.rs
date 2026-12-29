use crate::{
    comparison::{Check, Disagreement, compare_results},
    reference::{Coins, Kind, Transaction, rules::TransactionRule},
};
use zcash_primitives::transaction::v7::pq_shielded::FeeInputs;

/// Compares the wallet's API with the model: it builds exactly the transactions that are
/// legal and that the coins fund.
pub(crate) fn compare_builder(
    model: crate::mutations::Evaluation,
    tx: &Transaction,
    coins: &Coins,
) -> Result<(), Disagreement> {
    let legal = model.broken_rules(tx).is_empty() && model.adds_up(tx, coins);
    // Production signs with a lock time of 0.
    let lock_time = tx.transparent.as_ref().map_or(0, |bundle| bundle.lock_time);
    let Some(built) = super::build(tx, coins) else {
        return match legal {
            false => Ok(()),
            true => Err(Disagreement::new(
                Check::WalletBuild,
                "the wallet cannot build it".into(),
            )),
        };
    };
    let bytes = super::write(&built.transaction);
    if !legal || lock_time != 0 {
        compare_results(Check::IllegalBuild, bytes == tx.encode(), false)?;
        return Ok(());
    }
    compare_results(Check::BuiltEncoding, bytes == tx.encode(), true)?;
    compare_results(Check::BuiltTxId, built.txid, model.txid(tx))?;
    if let Some(sighash) = built.sighash {
        compare_results(Check::WithdrawalDigest, sighash, model.sighash(tx, coins))?;
    }
    let signed = (tx.kind() == Kind::Payment).then(|| model.input_sighashes(tx, coins));
    compare_results(Check::InputDigests, built.input_sighashes, signed)?;
    compare_results(Check::OtherCoinDigest, built.signs_lies, false)?;
    if tx.kind() == Kind::Payment && tx.transparent.is_some() {
        let layout = model
            .transaction_rules(tx)
            .contains(&TransactionRule::Shared);
        let quote = built.quote.and_then(FeeInputs::minimum_fee).map(u64::from);
        compare_results(
            Check::FeeQuote,
            quote,
            (!layout).then(|| model.minimum_fee(tx)),
        )?;
        compare_results(Check::OtherInputsQuote, built.quotes_other_inputs, false)?;
    }
    Ok(())
}
