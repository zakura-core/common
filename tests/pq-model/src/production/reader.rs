use super::errors::{check_reason, check_transaction_rules};
use crate::{
    comparison::{Check, Disagreement, Outcome, compare_results},
    reference::{Coins, Kind, Transaction, decode::Malformed},
};
use std::fmt;
use zcash_primitives::transaction::{
    Transaction as ProductionTransaction,
    v7::pq_shielded::{FeeInputs, Operation},
};

/// Compares what a node does with these bytes, and with the coins that it found for the
/// transparent inputs.
pub(crate) fn compare_reader(
    model: crate::mutations::Evaluation,
    bytes: &[u8],
    coins: &Coins,
) -> Result<Outcome, Disagreement> {
    let production = super::read(bytes);
    let tx = match model.decode(bytes) {
        Ok(tx) => tx,
        // Its rules are not in the model.
        Err(Malformed::OutOfScope) => return Ok(Outcome::OutOfScope),
        Err(reason) => {
            compare_results(Check::MalformedInput, production.is_ok(), false)
                .map_err(|e| e.with_context(format!("{reason:?}")))?;
            return Ok(Outcome::Malformed(reason));
        }
    };
    let broken = model.broken_rules(&tx);
    let (envelope, transaction) = match production {
        Err(error) if broken.is_empty() => {
            return Err(Disagreement::new(
                Check::UnexpectedRefusal,
                format!("production refuses a transaction that breaks no rule: {error}"),
            ));
        }
        Err(error) => {
            // With several broken rules, the order of the checks is production's choice.
            if let (Some(rule), true) = (broken.first(), broken.len() == 1) {
                check_reason(&tx, *rule, &error)?;
            }
            return Ok(Outcome::Refused(broken));
        }
        Ok(_) if !broken.is_empty() => {
            return Err(Disagreement::new(
                Check::UnexpectedAcceptance(broken.clone()),
                format!("production accepts {broken:?}"),
            ));
        }
        Ok(read) => read,
    };

    compare_results(Check::Encoding, super::write(&transaction) == bytes, true)?;
    compare_results(Check::ModelEncoding, tx.encode() == bytes, true)?;
    compare_results(Check::TxId, *transaction.txid().as_ref(), model.txid(&tx))?;
    let id = envelope.txid(|_| None).map_err(unhashed)?;
    compare_results(Check::EnvelopeTxId, *id.as_ref(), model.txid(&tx))?;
    let auth = model.auth_commitment(&tx);
    compare_results(
        Check::AuthDigest,
        transaction.auth_commitment().as_bytes(),
        &auth,
    )?;
    let envelope_auth = envelope.auth_digest(|_| None).map_err(unhashed)?;
    compare_results(Check::EnvelopeAuthDigest, envelope_auth.as_bytes(), &auth)?;
    check_operation(model, &transaction, &tx)?;
    let broken = check_transaction_rules(model, &transaction, &tx)?;
    let funded = check_coins(model, transaction, &tx, coins)?;
    Ok(Outcome::Read {
        tx: Box::new(tx),
        broken,
        funded,
    })
}

fn unhashed(error: impl fmt::Debug) -> Disagreement {
    Disagreement::new(
        Check::EnvelopeHash,
        format!("production cannot hash the envelope: {error:?}"),
    )
}

fn check_operation(
    model: crate::mutations::Evaluation,
    transaction: &ProductionTransaction,
    tx: &Transaction,
) -> Result<(), Disagreement> {
    let Some(operation) = transaction.pq_shielded() else {
        return Err(Disagreement::new(
            Check::Kind,
            "production sees an ordinary transaction".into(),
        ));
    };
    let bundle = tx.transparent.clone().unwrap_or_default();
    let kind = match operation {
        Operation::SaplingWithdrawal { withdrawal, output } => {
            let statement = withdrawal.statement();
            let sapling = tx.sapling.as_ref();
            let model = sapling.map(|b| (b.root, b.nullifiers, b.proof.as_slice()));
            let production = (statement.root, statement.nullifiers, withdrawal.proof());
            compare_results(Check::SaplingStatement, Some(production), model)?;
            compare_results(Check::SaplingBalance, statement.balance, tx.delta(2))?;
            let coin = (bundle.pq_outputs.first()).map(|coin| (coin.value, coin.commitment));
            let paid = (output.value().into_u64() as i64, *output.commitment());
            compare_results(Check::WithdrawnCoin, Some(paid), coin)?;
            Kind::Withdrawal
        }
        Operation::KeySwitch { ironwood, orchard } => {
            let spends = tx.orchard.as_ref().map(|b| (b.spends.len(), b.anchor));
            let production = orchard.map(|b| (b.spends().len(), b.anchor()));
            compare_results(Check::OrchardSpends, production, spends)?;
            let commitment = tx.ironwood.as_ref().and_then(|b| b.commitment);
            compare_results(
                Check::KeyCommitment,
                ironwood.commitment(),
                commitment.as_ref(),
            )?;
            Kind::KeySwitch
        }
        Operation::Payment { legacy, pq, .. } => {
            let production = (
                legacy.map_or((0, 0), |b| (b.vin.len(), b.vout.len())),
                pq.map_or((0, 0), |b| (b.inputs().len(), b.outputs().len())),
            );
            let model = (
                (bundle.inputs.len(), bundle.outputs.len()),
                (bundle.pq_inputs.len(), bundle.pq_outputs.len()),
            );
            compare_results(Check::TransparentCoins, production, model)?;
            Kind::Payment
        }
    };
    compare_results(Check::Kind, kind, tx.kind())?;
    if let (Some(production), Some(model)) = (transaction.ironwood_joinsplits(), &tx.ironwood) {
        compare_results(Check::Anchor, production.anchor(), model.anchor)?;
        // The scanner of a wallet and the node's trees take these lists.
        let nullifiers = production.nullifiers().map(|nf| nf.to_bytes());
        let expected = model.joinsplits.iter().flat_map(|js| js.nullifiers.clone());
        compare_results(Check::Nullifiers, nullifiers.eq(expected), true)?;
        let outputs = (production.outputs()).map(|o| {
            (
                o.output.cmx().to_bytes(),
                o.rho.to_bytes(),
                o.payload.as_bytes().to_vec(),
            )
        });
        let expected = (model.joinsplits.iter()).flat_map(|js| {
            (js.outputs.iter().zip(&js.nullifiers)).map(|(o, nf)| (o.cmx, *nf, o.payload.clone()))
        });
        compare_results(Check::Outputs, outputs.eq(expected), true)?;
    }
    let quote = operation.fee_inputs().and_then(FeeInputs::minimum_fee);
    compare_results(
        Check::MinimumFee,
        quote.map(u64::from),
        Some(model.minimum_fee(tx)),
    )
}

/// Compares whether these coins fund the transaction, and what its proofs then cover.
fn check_coins(
    model: crate::mutations::Evaluation,
    transaction: ProductionTransaction,
    tx: &Transaction,
    coins: &Coins,
) -> Result<bool, Disagreement> {
    let funded = model.funded(tx, coins);
    let prepared = super::prepare(transaction, coins);
    if tx.kind() != Kind::Payment {
        compare_results(Check::PaymentPreparation, prepared.is_some(), false)?;
        return Ok(funded);
    }
    let sighash = prepared.map(|prepared| prepared.sighash());
    compare_results(
        Check::PaymentDigest,
        sighash,
        funded.then(|| model.sighash(tx, coins)),
    )?;
    Ok(funded)
}
