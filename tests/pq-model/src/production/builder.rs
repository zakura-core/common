use crate::{
    comparison::{Check, Disagreement, compare_results},
    reference::{Coins, Kind, Transaction, rules::TransactionRule},
};
use zcash_primitives::transaction::v7::pq_shielded::FeeInputs;

/// Compares the wallet's API with the model: it builds exactly the transactions that are
/// legal and that the coins fund.
pub(crate) fn compare_builder(tx: &Transaction, coins: &Coins) -> Result<(), Disagreement> {
    let legal = tx.broken_rules().is_empty() && tx.adds_up(coins);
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
    compare_results(Check::BuiltTxId, built.txid, tx.txid())?;
    if let Some(sighash) = built.sighash {
        compare_results(Check::WithdrawalDigest, sighash, tx.sighash(coins))?;
    }
    if tx.kind() == Kind::Payment && tx.transparent.is_some() {
        let layout = tx
            .broken_transaction_rules()
            .contains(&TransactionRule::Shared);
        let quote = built.quote.and_then(FeeInputs::minimum_fee).map(u64::from);
        compare_results(Check::FeeQuote, quote, (!layout).then(|| tx.minimum_fee()))?;
    }
    Ok(())
}
