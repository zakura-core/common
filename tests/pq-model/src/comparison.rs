//! The comparison of production with the model.

use std::{collections::BTreeSet, fmt};

use crate::{
    cases::TransactionCase,
    production,
    reference::{
        self,
        decode::Malformed,
        rules::{Rule, TransactionRule},
    },
};
/// Identifies the failed comparison independently of its diagnostic text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Check {
    Shape,
    UnexpectedRefusal,
    UnexpectedAcceptance(BTreeSet<Rule>),
    TransactionRules,
    WalletBuild,
    EnvelopeHash,
    MalformedInput,
    Encoding,
    ModelEncoding,
    TxId,
    EnvelopeTxId,
    AuthDigest,
    EnvelopeAuthDigest,
    SaplingStatement,
    SaplingBalance,
    WithdrawnCoin,
    OrchardSpends,
    KeyCommitment,
    TransparentCoins,
    Kind,
    Anchor,
    Nullifiers,
    Outputs,
    Payloads,
    MinimumFee,
    /// The fee that a wallet learns from the shape alone.
    ShapeQuote,
    /// The fee of an operation that was put together wrongly.
    OtherKindQuote,
    PaymentPreparation,
    PaymentDigest,
    PqScripts,
    RejectionReason,
    TransactionRejectionReason,
    IllegalBuild,
    BuiltEncoding,
    BuiltTxId,
    WithdrawalDigest,
    /// What the transparent inputs sign.
    InputDigests,
    /// A signature for a coin that the transaction does not spend.
    OtherCoinDigest,
    FeeQuote,
    /// A fee for more inputs than there are.
    OtherInputsQuote,
    /// Something that must hold of every history.
    History,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Disagreement {
    pub check: Check,
    message: String,
}

impl Disagreement {
    pub(crate) fn new(check: Check, message: String) -> Self {
        Self { check, message }
    }

    pub(crate) fn with_context(self, context: String) -> Self {
        Self::new(self.check, format!("{} ({context})", self.message))
    }
}

impl fmt::Display for Disagreement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

/// What both of them say about a transaction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    OutOfScope,
    Malformed(Malformed),
    Refused(BTreeSet<Rule>),
    /// It reads. It may break rules that a node checks next, or lack the coins that it
    /// needs.
    Read {
        tx: Box<reference::Transaction>,
        broken: BTreeSet<TransactionRule>,
        funded: bool,
    },
}

pub(crate) fn compare_results<T: PartialEq + fmt::Debug>(
    check: Check,
    production: T,
    model: T,
) -> Result<(), Disagreement> {
    if production == model {
        return Ok(());
    }
    let message = format!("{check:?}: production has {production:?}, the model {model:?}");
    Err(Disagreement::new(check, message))
}

/// A case on which production and the model differ.
#[derive(Clone, Debug)]
pub struct Failure {
    pub disagreement: Disagreement,
    pub case: Box<TransactionCase>,
}

/// Shows the parts that tell cases apart. The bytes of the case have the rest.
impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let TransactionCase { tx, coins, edit } = &*self.case;
        // What was sent, if the change to the encoding left something that decodes.
        let sent = reference::Transaction::decode(&self.case.encode());
        let tx = sent.as_ref().unwrap_or(tx);
        writeln!(f, "{}", self.disagreement)?;
        writeln!(
            f,
            "  the model finds {:?} and {:?}",
            tx.broken_rules(),
            tx.broken_transaction_rules()
        )?;
        writeln!(f, "  change to the encoding: {edit:?}")?;
        writeln!(
            f,
            "  branch {:x}, expiry {}, deltas {:?}",
            tx.branch, tx.expiry, tx.deltas
        )?;
        let legacy: Vec<_> = coins.legacy.iter().map(|coin| coin.value).collect();
        let pq: Vec<_> = coins.pq.iter().map(|coin| coin.value).collect();
        writeln!(
            f,
            "  spends legacy coins of {legacy:?} and PQ coins of {pq:?}"
        )?;
        if let Some(b) = &tx.transparent {
            let scripts = |inputs: &[reference::Input]| -> Vec<_> {
                inputs
                    .iter()
                    .map(|input| (input.sequence, input.script.len()))
                    .collect()
            };
            let made: Vec<_> = b
                .outputs
                .iter()
                .map(|out| (out.value, out.script.len()))
                .collect();
            let pq: Vec<_> = b.pq_outputs.iter().map(|out| out.value).collect();
            writeln!(
                f,
                "  inputs {:?}, PQ inputs {:?} (shared: {}), outputs {made:?}, PQ outputs {pq:?}, \
                 lock time {}",
                scripts(&b.inputs),
                scripts(&b.pq_inputs),
                b.shared,
                b.lock_time,
            )?;
        }
        if let Some(b) = &tx.sapling {
            writeln!(f, "  Sapling proof of {} bytes", b.proof.len())?;
        }
        let lengths = |proofs: &[Vec<u8>]| proofs.iter().map(Vec::len).collect::<Vec<_>>();
        if let Some(b) = &tx.orchard {
            let balances: Vec<_> = b.spends.iter().map(|spend| spend.balance).collect();
            writeln!(f, "  Orchard {balances:?}, proofs {:?}", lengths(&b.proofs))?;
        }
        if let Some(b) = &tx.ironwood {
            let joinsplits: Vec<_> = (b.joinsplits.iter())
                .map(|js| (js.nullifiers.len(), js.outputs.len(), js.balance))
                .collect();
            writeln!(
                f,
                "  JoinSplits {joinsplits:?}, key switch: {}, proofs {:?}, approval {:?}",
                b.commitment.is_some(),
                lengths(&b.proofs),
                b.approval.as_ref().map(Vec::len),
            )?;
        }
        Ok(())
    }
}

pub(crate) fn compare(
    model: crate::mutations::Evaluation,
    case: &TransactionCase,
) -> Result<Outcome, Failure> {
    let compare = || {
        let outcome = production::compare_reader(model, &case.encode(), &case.coins)?;
        if case.edit.is_none() {
            production::compare_builder(model, &case.tx, &case.coins)?;
        }
        Ok(outcome)
    };
    compare().map_err(|disagreement| Failure {
        disagreement,
        case: Box::new(case.clone()),
    })
}
