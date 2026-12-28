//! The comparison of production with the model. FROZEN: see the crate documentation.

use std::{collections::BTreeSet, fmt};

use corez::io;
use zcash_primitives::transaction::{
    Transaction,
    v7::{
        SharedPqError, TransactionRuleError,
        ironwood_joinsplit::Error,
        pq_shielded::{FeeInputs, Operation},
    },
};

use crate::{
    adapter,
    spec::{
        Coins, Kind, Tx,
        decode::Malformed,
        rules::{Rule, TransactionRule},
    },
};

/// Where production and the model differ. One of them is wrong.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Disagreement(pub String);

impl fmt::Display for Disagreement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// What both of them say about a transaction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Malformed(Malformed),
    Refused(BTreeSet<Rule>),
    /// It reads. It may break rules that a node checks next, or lack the coins that it
    /// needs.
    Read {
        tx: Box<Tx>,
        broken: BTreeSet<TransactionRule>,
        funded: bool,
    },
}

fn agree<T: PartialEq + fmt::Debug>(
    what: &str,
    production: T,
    model: T,
) -> Result<(), Disagreement> {
    if production == model {
        return Ok(());
    }
    Err(Disagreement(format!(
        "{what}: production has {production:?}, the model {model:?}"
    )))
}

/// Compares what a node does with these bytes, and with the coins that it found for the
/// transparent inputs.
pub fn bytes(bytes: &[u8], coins: &Coins) -> Result<Outcome, Disagreement> {
    let production = adapter::read(bytes);
    let tx = match Tx::decode(bytes) {
        Ok(tx) => tx,
        // Its rules are not in the model.
        Err(Malformed::OutOfScope) => return Ok(Outcome::Malformed(Malformed::OutOfScope)),
        Err(reason) => {
            agree("reads malformed bytes", production.is_ok(), false)
                .map_err(|e| Disagreement(format!("{e} ({reason:?})")))?;
            return Ok(Outcome::Malformed(reason));
        }
    };
    let broken = tx.broken_rules();
    let (envelope, transaction) = match production {
        Err(error) if broken.is_empty() => {
            return Err(Disagreement(format!(
                "production refuses a transaction that breaks no rule: {error}"
            )));
        }
        Err(error) => {
            // With several broken rules, the order of the checks is production's choice.
            if let (Some(rule), true) = (broken.first(), broken.len() == 1) {
                check_reason(&tx, *rule, &error)?;
            }
            return Ok(Outcome::Refused(broken));
        }
        Ok(_) if !broken.is_empty() => {
            return Err(Disagreement(format!("production accepts {broken:?}")));
        }
        Ok(read) => read,
    };

    agree("encoding", adapter::write(&transaction) == bytes, true)?;
    agree("model encoding", tx.encode() == bytes, true)?;
    agree("txid", *transaction.txid().as_ref(), tx.txid())?;
    let id = envelope.txid(|_| None).map_err(unhashed)?;
    agree("envelope txid", *id.as_ref(), tx.txid())?;
    let auth = tx.auth_commitment();
    agree(
        "auth digest",
        transaction.auth_commitment().as_bytes(),
        &auth,
    )?;
    let envelope_auth = envelope.auth_digest(|_| None).map_err(unhashed)?;
    agree("envelope auth digest", envelope_auth.as_bytes(), &auth)?;
    check_operation(&transaction, &tx)?;
    let broken = check_transaction_rules(&transaction, &tx)?;
    let funded = check_coins(transaction, &tx, coins)?;
    Ok(Outcome::Read {
        tx: Box::new(tx),
        broken,
        funded,
    })
}

fn unhashed(error: impl fmt::Debug) -> Disagreement {
    Disagreement(format!("production cannot hash the envelope: {error:?}"))
}

/// Whether production names the one rule that the transaction breaks.
fn check_reason(tx: &Tx, rule: Rule, error: &io::Error) -> Result<(), Disagreement> {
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
    agree("names the broken rule", expected, true)
        .map_err(|e| Disagreement(format!("{e} ({rule:?}, but the error is {error})")))
}

fn check_operation(transaction: &Transaction, tx: &Tx) -> Result<(), Disagreement> {
    let Some(operation) = transaction.pq_shielded() else {
        return Err(Disagreement(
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
            agree("Sapling statement", Some(production), model)?;
            agree("Sapling balance", statement.balance, tx.delta(2))?;
            let coin = (bundle.pq_outputs.first()).map(|coin| (coin.value, coin.commitment));
            let paid = (output.value().into_u64() as i64, *output.commitment());
            agree("withdrawn coin", Some(paid), coin)?;
            Kind::Withdrawal
        }
        Operation::KeySwitch { ironwood, orchard } => {
            let spends = tx.orchard.as_ref().map(|b| (b.spends.len(), b.anchor));
            let production = orchard.map(|b| (b.spends().len(), b.anchor()));
            agree("Orchard spends", production, spends)?;
            let commitment = tx.ironwood.as_ref().and_then(|b| b.commitment);
            agree("key commitment", ironwood.commitment(), commitment.as_ref())?;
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
            agree("transparent coins", production, model)?;
            Kind::Payment
        }
    };
    agree("kind", kind, tx.kind())?;
    if let (Some(production), Some(model)) = (transaction.ironwood_joinsplits(), &tx.ironwood) {
        agree("anchor", production.anchor(), model.anchor)?;
        // The scanner of a wallet and the node's trees take these lists.
        let nullifiers = production.nullifiers().map(|nf| nf.to_bytes());
        let expected = model.joinsplits.iter().flat_map(|js| js.nullifiers.clone());
        agree("nullifiers", nullifiers.eq(expected), true)?;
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
        agree("outputs", outputs.eq(expected), true)?;
    }
    let quote = operation.fee_inputs().and_then(FeeInputs::minimum_fee);
    agree("minimum fee", quote.map(u64::from), Some(tx.minimum_fee()))
}

fn check_transaction_rules(
    transaction: &Transaction,
    tx: &Tx,
) -> Result<BTreeSet<TransactionRule>, Disagreement> {
    let mut broken = tx.broken_transaction_rules();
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
            agree("names the broken transaction rule", expected, true)
                .map_err(|e| Disagreement(format!("{e} ({rule:?}, but the error is {error})")))?;
        }
        (Some(_), Some(_)) => {}
        (error, _) => {
            return Err(Disagreement(format!(
                "transaction rules: production says {error:?}, the model {broken:?}"
            )));
        }
    }
    Ok(broken)
}

/// Compares whether these coins fund the transaction, and what its proofs then cover.
fn check_coins(transaction: Transaction, tx: &Tx, coins: &Coins) -> Result<bool, Disagreement> {
    let funded = tx.is_funded_by(coins);
    let prepared = adapter::prepare(transaction, coins);
    if tx.kind() != Kind::Payment {
        agree("prepares as a payment", prepared.is_some(), false)?;
        return Ok(funded);
    }
    let sighash = prepared.map(|prepared| prepared.sighash());
    agree("digest", sighash, funded.then(|| tx.sighash(coins)))?;
    Ok(funded)
}

/// Compares the wallet's API with the model: it builds exactly the transactions that are
/// legal and that the coins fund.
pub fn build(tx: &Tx, coins: &Coins) -> Result<bool, Disagreement> {
    let legal = tx.broken_rules().is_empty() && tx.adds_up(coins);
    // Production signs with a lock time of 0.
    let lock_time = tx.transparent.as_ref().map_or(0, |bundle| bundle.lock_time);
    let Some(built) = adapter::build(tx, coins) else {
        return match legal {
            false => Ok(false),
            true => Err(Disagreement("the wallet cannot build it".into())),
        };
    };
    let bytes = adapter::write(&built.transaction);
    if !legal || lock_time != 0 {
        agree(
            "the wallet builds what is not legal",
            bytes == tx.encode(),
            false,
        )?;
        return Ok(false);
    }
    agree("built encoding", bytes == tx.encode(), true)?;
    agree("built txid", built.txid, tx.txid())?;
    if let Some(sighash) = built.sighash {
        agree("digest for the Sapling proof", sighash, tx.sighash(coins))?;
    }
    if tx.kind() == Kind::Payment && tx.transparent.is_some() {
        let layout = tx
            .broken_transaction_rules()
            .contains(&TransactionRule::Shared);
        let quote = built.quote.and_then(FeeInputs::minimum_fee).map(u64::from);
        agree("quote", quote, (!layout).then(|| tx.minimum_fee()))?;
    }
    Ok(true)
}
