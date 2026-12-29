//! Translate between model values and production APIs.
mod builder;
mod errors;
mod reader;
pub(crate) use builder::compare_builder;
pub(crate) use reader::compare_reader;

use std::sync::Arc;

use corez::io;
use orchard::{
    ClosedPoolStatement, Proof,
    bundle::opaque_payloads::OpaquePayload,
    note::{ExtractedNoteCommitment, Nullifier},
    note_encryption::JoinSplitOutput,
};
use transparent::{
    address::Script,
    bundle::{self as legacy, Bundle, OutPoint, TxIn, TxOut},
    pq::ParameterSet,
    sighash::TransparentAuthorizingContext,
};
use zcash_note_encryption::EphemeralKeyBytes;
use zcash_primitives::transaction::{
    Transaction as ProductionTransaction,
    v7::{
        Envelope, Header, PqParts, PqSighashVariant, PqTxIn, PqTxOut,
        ironwood_joinsplit::{
            Authorization, Effects, EncryptedJoinSplit, JoinSplit, JoinSplitKind,
            KeySwitchAuthorization, OrchardSpend, UnsignedTransparent,
        },
        pq_shielded::{FeeInputs, PreparedPayment},
        sapling_withdrawal,
    },
};
use zcash_protocol::value::{ZatBalance, Zatoshis};
use zcash_script::script::Code;

use crate::reference::{self, Coins, Kind, Transaction};

/// Reads a whole transaction as a node does.
pub(crate) fn read(mut bytes: &[u8]) -> io::Result<(Envelope, ProductionTransaction)> {
    let envelope = Envelope::read(&mut bytes)?;
    if !bytes.is_empty() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "bytes after the transaction",
        ));
    }
    let tx = ProductionTransaction::from_v7_envelope_with_pq_shielded(envelope.clone())?;
    Ok((envelope, tx))
}

pub(crate) fn write(tx: &ProductionTransaction) -> Vec<u8> {
    let mut bytes = vec![];
    tx.write(&mut bytes).expect("a vector takes every write");
    bytes
}

/// These coins, or `None` if one is worth no amount of money.
fn coins(coins: &Coins) -> Option<(Vec<TxOut>, Vec<PqTxOut>)> {
    let legacy = coins.legacy.iter().map(output).collect::<Option<_>>()?;
    let pq = coins.pq.iter().map(pq_output).collect::<Option<_>>()?;
    Some((legacy, pq))
}

pub(crate) fn script(bytes: &[u8]) -> Script {
    Script(Code(bytes.to_vec()))
}

pub(crate) fn value(value: i64) -> Option<Zatoshis> {
    Zatoshis::from_nonnegative_i64(value).ok()
}

fn output(output: &reference::LegacyOutput) -> Option<TxOut> {
    Some(TxOut::new(value(output.value)?, script(&output.script)))
}

pub(crate) fn pq_output(coin: &reference::PqCoin) -> Option<PqTxOut> {
    let value = value(coin.value)?;
    Some(PqTxOut::new(value, ParameterSet::Bonsai, coin.commitment))
}

fn outpoint(bytes: &[u8; 36]) -> OutPoint {
    let (hash, index) = bytes.split_first_chunk().expect("it is longer");
    let index = index.try_into().expect("four bytes are left");
    OutPoint::new(*hash, u32::from_le_bytes(index))
}

/// Prepares the proof and script checks of a payment, as a node does with the coins that it
/// found. `None` if production refuses, or if the coins cannot exist.
fn prepare(tx: ProductionTransaction, spent: &Coins) -> Option<PreparedPayment> {
    let (legacy, pq) = coins(spent)?;
    PreparedPayment::new(Arc::new(tx), &legacy, &pq)
}

/// The legacy coins that a wallet signs for.
#[derive(Clone, Debug)]
struct Spent(Vec<TxOut>);

impl legacy::Authorization for Spent {
    type ScriptSig = Script;
}

impl TransparentAuthorizingContext for Spent {
    fn input_amounts(&self) -> Vec<Zatoshis> {
        self.0.iter().map(TxOut::value).collect()
    }

    fn input_scriptpubkeys(&self) -> Vec<Script> {
        self.0.iter().map(|o| o.script_pubkey().clone()).collect()
    }
}

/// What a wallet learns before it makes proofs, and the transaction that it ends with.
struct Built {
    txid: [u8; 32],
    /// The digest for the Sapling proof. Production shows no other before proving.
    sighash: Option<[u8; 32]>,
    /// The quote for the fee of a payment with a transparent bundle.
    quote: Option<FeeInputs>,
    transaction: ProductionTransaction,
}

/// Builds a transaction through the wallet's API. `None` if its types cannot hold these
/// fields, or if production refuses them.
fn build(tx: &Transaction, spent: &Coins) -> Option<Built> {
    let header = Header {
        consensus_branch_id: tx.branch,
        expiry_height: tx.expiry,
    };
    let fee = value(tx.delta(reference::FEE.0).checked_neg()?)?;
    let takes_coins = tx.kind() == Kind::Payment && tx.transparent.is_some();
    if !takes_coins && *spent != Coins::default() {
        // The wallet has nowhere to state coins that no input spends.
        return None;
    }
    match tx.kind() {
        Kind::Withdrawal => build_withdrawal(tx, header, fee),
        Kind::KeySwitch | Kind::Payment => build_joinsplits(tx, spent, header, fee),
    }
}

fn build_withdrawal(tx: &Transaction, header: Header, fee: Zatoshis) -> Option<Built> {
    let bundle = tx.sapling.as_ref()?;
    let statement = ClosedPoolStatement {
        root: bundle.root,
        nullifiers: bundle.nullifiers,
        balance: tx.delta(reference::SAPLING.0),
    };
    let output = pq_output(tx.transparent.as_ref()?.pq_outputs.first()?)?;
    let effects = sapling_withdrawal::Effects::new(header, statement, output, fee).ok()?;
    Some(Built {
        txid: *effects.txid().as_ref(),
        sighash: Some(effects.sighash()),
        quote: None,
        transaction: effects.authorize(bundle.proof.clone()).ok()?,
    })
}

fn build_joinsplits(
    tx: &Transaction,
    spent: &Coins,
    header: Header,
    fee: Zatoshis,
) -> Option<Built> {
    let bundle = tx.ironwood.as_ref()?;
    let encrypted = (bundle.joinsplits.iter())
        .map(joinsplit)
        .collect::<Option<Vec<_>>>()?;
    let orchard = (tx.orchard.iter())
        .flat_map(|bundle| &bundle.spends)
        .map(orchard_spend)
        .collect::<Option<Vec<_>>>()?;
    let mut quote = None;
    let mut scripts = vec![];
    let effects = match (bundle.commitment, &tx.transparent) {
        (Some(commitment), _) => {
            let kind = JoinSplitKind::KeySwitch {
                commitment,
                orchard,
            };
            Effects::new(header, fee, kind, encrypted)
        }
        (None, None) => Effects::new(header, fee, JoinSplitKind::Payment, encrypted),
        (None, Some(coins)) => {
            let unsigned = unsigned(coins, spent)?;
            let lengths = |inputs: &[reference::Input]| {
                inputs
                    .iter()
                    .map(|input| input.script.len())
                    .collect::<Vec<_>>()
            };
            let of_inputs = |inputs| {
                let joinsplits = bundle.joinsplits.iter();
                joinsplits
                    .filter(|js| js.nullifiers.len() == inputs)
                    .count()
            };
            let (legacy, pq) = (lengths(&coins.inputs), lengths(&coins.pq_inputs));
            quote = unsigned.payment_fee_inputs(of_inputs(2), of_inputs(5), &legacy, &pq);
            let inputs = coins.inputs.iter().chain(&coins.pq_inputs);
            scripts = inputs.map(|input| script(&input.script)).collect();
            Effects::with_transparent(header, fee, encrypted, unsigned)
        }
    };
    let effects = effects.ok()?;
    let proofs = |proofs: &[Vec<u8>]| proofs.iter().cloned().map(Proof::new).collect();
    let authorization = Authorization {
        anchor: bundle.anchor,
        proofs: proofs(&bundle.proofs),
        key_switch: bundle.approval.clone().map(|proof| KeySwitchAuthorization {
            proof,
            orchard: (tx.orchard.as_ref()).map(|b| (b.anchor, proofs(&b.proofs))),
        }),
    };
    Some(Built {
        txid: *effects.txid().as_ref(),
        sighash: None,
        quote,
        transaction: (effects.authorize_with_transparent(authorization, scripts)).ok()?,
    })
}

fn nullifier(bytes: &[u8; 32]) -> Option<Nullifier> {
    Nullifier::from_bytes(bytes).into_option()
}

fn joinsplit(joinsplit: &reference::JoinSplit) -> Option<EncryptedJoinSplit> {
    let outputs = joinsplit.outputs.iter().map(|output| {
        Some(JoinSplitOutput::from_parts(
            ExtractedNoteCommitment::from_bytes(&output.cmx).into_option()?,
            EphemeralKeyBytes(output.epk),
            output.enc.as_slice().try_into().ok()?,
            output.out,
        ))
    });
    let payloads = (joinsplit.outputs.iter())
        .map(|output| OpaquePayload::from_bytes(output.payload.clone()).ok());
    let encrypted = JoinSplit {
        nullifiers: (joinsplit.nullifiers.iter())
            .map(nullifier)
            .collect::<Option<_>>()?,
        value_balance: ZatBalance::from_i64(joinsplit.balance).ok()?,
        outputs: outputs.collect::<Option<_>>()?,
    };
    EncryptedJoinSplit::new(encrypted, payloads.collect::<Option<_>>()?).ok()
}

fn orchard_spend(spend: &reference::Spend) -> Option<OrchardSpend> {
    let nullifiers = spend.nullifiers.iter().map(nullifier);
    Some(OrchardSpend {
        nullifiers: nullifiers.collect::<Option<Vec<_>>>()?.try_into().ok()?,
        value_balance: value(spend.balance)?,
    })
}

pub(crate) fn unsigned(
    bundle: &reference::Transparent,
    spent: &Coins,
) -> Option<UnsignedTransparent> {
    let (legacy_coins, pq_coins) = coins(spent)?;
    if legacy_coins.len() != bundle.inputs.len() {
        return None;
    }
    let legacy = Bundle {
        vin: (bundle.inputs.iter())
            .map(|i| TxIn::from_parts(outpoint(&i.prevout), Script::default(), i.sequence))
            .collect(),
        vout: bundle.outputs.iter().map(output).collect::<Option<_>>()?,
        authorization: Spent(legacy_coins),
    };
    let inputs = (bundle.pq_inputs.iter())
        .map(|i| PqTxIn::from_parts(outpoint(&i.prevout), Script::default(), i.sequence))
        .collect();
    let outputs = bundle.pq_outputs.iter().map(pq_output);
    let mut pq = PqParts::<Spent>::from_parts(inputs, outputs.collect::<Option<_>>()?);
    if bundle.shared {
        pq = pq.with_sighash_variant(PqSighashVariant::Shared);
    }
    let legacy = (!bundle.inputs.is_empty() || !bundle.outputs.is_empty()).then_some(legacy);
    let pq = (!bundle.pq_inputs.is_empty() || !bundle.pq_outputs.is_empty()).then_some(pq);
    UnsignedTransparent::new(legacy, pq, &pq_coins).ok()
}
