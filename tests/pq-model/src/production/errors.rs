//! Match node errors to the rule that failed when the cause is unambiguous.
use crate::{
    comparison::{Check, Disagreement, compare_results},
    reference::{
        Transaction,
        rules::{Rule, TransactionRule},
    },
};
use corez::io;
use std::collections::BTreeSet;
use zcash_primitives::transaction::{
    Transaction as ProductionTransaction,
    v7::{SharedPqError, TransactionRuleError, ironwood_joinsplit::Error},
};
/// Whether production names the one rule that the transaction breaks.
pub(crate) fn check_reason(
    tx: &Transaction,
    rule: Rule,
    error: &io::Error,
) -> Result<(), Disagreement> {
    if tx.sapling.is_some() {
        // A withdrawal's errors have only text.
        return Ok(());
    }
    let reason = error
        .get_ref()
        .and_then(|error| error.downcast_ref::<Error>());
    let expected = match (rule, reason) {
        (Rule::Branch, Some(Error::Branch))
        | (Rule::Expiry, Some(Error::Expiry))
        | (Rule::Bundles, Some(Error::Bundles) | None)
        // Production calls an Orchard bundle without spends a wrong bundle.
        | (Rule::Shape, Some(Error::Size | Error::Bundles))
        | (Rule::DuplicateNullifier, Some(Error::DuplicateNullifier))
        | (Rule::NonCanonical, None)
        | (Rule::Amount, None)
        | (Rule::Balance, Some(Error::Balance))
        | (Rule::Proofs, Some(Error::Proofs)) => true,
        _ => false,
    };
    compare_results(Check::RejectionReason, expected, true)
        .map_err(|e| e.with_context(format!("{rule:?}, but the error is {error}")))
}

pub(crate) fn check_transaction_rules(
    model: crate::mutations::Evaluation,
    transaction: &ProductionTransaction,
    tx: &Transaction,
) -> Result<BTreeSet<TransactionRule>, Disagreement> {
    let mut broken = model.transaction_rules(tx);
    let error = transaction.check_v7_transaction_rules().err();
    match (error, broken.first()) {
        (None, None) => {}
        (
            Some(TransactionRuleError::SharedPqAuthorization(SharedPqError::MalformedFirstScript)),
            _,
        ) => {
            broken.insert(TransactionRule::UnreadableScript);
        }
        (Some(error), Some(rule)) if broken.len() == 1 => {
            use TransactionRuleError as E;
            let expected = matches!(
                (rule, &error),
                (TransactionRule::NullPrevout, E::NullPrevout)
                    | (TransactionRule::DuplicatePrevout, E::DuplicatePrevout)
                    | (
                        TransactionRule::OutputTotal,
                        E::TransparentOutputTotalTooLarge
                    )
                    | (TransactionRule::Delta, E::TransparentDeltaMismatch)
                    | (TransactionRule::ScriptSize, E::PqInputScriptTooLarge(_))
                    | (TransactionRule::Shared, E::SharedPqAuthorization(_))
            );
            compare_results(Check::TransactionRejectionReason, expected, true)
                .map_err(|e| e.with_context(format!("{rule:?}, but the error is {error}")))?;
        }
        (Some(_), Some(_)) => {}
        (error, _) => {
            return Err(Disagreement::new(
                Check::TransactionRules,
                format!("transaction rules: production says {error:?}, the model {broken:?}"),
            ));
        }
    }
    Ok(broken)
}
