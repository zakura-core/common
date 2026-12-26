//! Thin adapters over the public API of the code under test, one function per entry point.
//! Nothing here reimplements a rule; each call goes straight to production code.

use std::{cell::Cell, num::NonZeroUsize};

use transparent::{
    address::Script,
    bundle::{self as tbundle, OutPoint, TxOut},
    pq::{
        ParameterSet,
        output::{self, PqOutput, SIGNING_CONTEXT},
        single_key,
    },
    sighash::TransparentAuthorizingContext,
};
use zcash_primitives::transaction::{
    Authorization, Authorized, Transaction, TransactionData, pq::PqInputError,
    sighash::V7SignatureHashes, v7::PqTxOut,
};
use zcash_protocol::{consensus::BranchId, value::Zatoshis};
use zcash_script::{
    interpreter::{self, CallbackTransactionSignatureChecker},
    pq,
    script::Code,
};

use crate::reference::script::Coin;

pub fn signing_context() -> &'static [u8] {
    SIGNING_CONTEXT
}

/// `PqOutput::verify_spend` with a fixed digest (or none).
pub fn verify_spend(
    script: &[u8],
    commitment: [u8; 32],
    digest: Option<[u8; 32]>,
    lock_time: u32,
    sequence: u32,
) -> Result<bool, output::Error> {
    let sighash = move |_: &Code, _: &zcash_script::signature::HashType| digest;
    PqOutput::new(ParameterSet::Bonsai, commitment).verify_spend(
        script,
        &CallbackTransactionSignatureChecker {
            sighash: &sighash,
            lock_time: i64::from(lock_time),
            is_final: sequence == u32::MAX,
        },
    )
}

/// Check the first script against a fixed shared digest.
pub fn verify_shared_spend(
    script: &[u8],
    commitment: [u8; 32],
    digest: Option<[u8; 32]>,
    lock_time: u32,
    sequence: u32,
) -> Result<bool, output::Error> {
    let sighash = move |_: &Code, _: &zcash_script::signature::HashType| digest;
    PqOutput::new(ParameterSet::Bonsai, commitment).verify_shared_spend(
        script,
        &CallbackTransactionSignatureChecker {
            sighash: &sighash,
            lock_time: i64::from(lock_time),
            is_final: sequence == u32::MAX,
        },
    )
}

/// The production signature-operation count of an authenticated spend, or `None` if
/// `authenticate_spend` refuses it.
pub fn authenticated_sig_op_count(script: &[u8], commitment: [u8; 32]) -> Option<u32> {
    PqOutput::new(ParameterSet::Bonsai, commitment)
        .authenticate_spend(script)
        .ok()
        .map(|spend| spend.sig_op_count())
}

/// `zcash_script::pq::check_body`.
pub fn check_body(body: &[u8]) -> bool {
    pq::check_body(&Code(body.to_vec())).is_ok()
}

/// `PqOutput::committing_to`: the commitment, if the wallet helper accepts the body.
pub fn committing_to(body: &[u8]) -> Option<[u8; 32]> {
    PqOutput::committing_to(ParameterSet::Bonsai, &Code(body.to_vec()))
        .ok()
        .map(|o| *o.commitment())
}

/// `single_key::body` and `single_key::commitment` for an encoded key.
pub fn single_key(public_key: &[u8]) -> (Option<Vec<u8>>, Option<[u8; 32]>) {
    (
        single_key::body(ParameterSet::Bonsai, public_key)
            .ok()
            .map(|c| c.0),
        single_key::commitment(ParameterSet::Bonsai, public_key).ok(),
    )
}

/// Runs the interpreter with an independent signature checker and a fixed digest
/// so the fuzzer can compare its verdict with `verify_spend`. Shared authorization
/// also requires at least one check with a nonempty signature.
pub fn interpreter_only(
    script: &[u8],
    commitment: [u8; 32],
    digest: [u8; 32],
    lock_time: u32,
    sequence: u32,
) -> Result<(bool, usize), String> {
    struct SpecChecker {
        checks: Cell<usize>,
        digest: [u8; 32],
        lock_time: u32,
        sequence: u32,
    }
    impl pq::SignatureChecker for SpecChecker {
        fn check_signature(
            &self,
            signature: &[u8],
            public_key: &[u8],
            _: &Code,
        ) -> Result<bool, interpreter::Error> {
            if public_key.len() != 40 {
                return Err(interpreter::Error::PubKeyType);
            }
            if signature.is_empty() {
                return Ok(false);
            }
            if signature.len() != 7812 {
                return Err(interpreter::Error::PqSignatureSize);
            }
            self.checks.set(self.checks.get() + 1);
            Ok(zpq_blake2_160::verify(
                public_key,
                &self.digest,
                crate::reference::script::CONTEXT,
                signature,
            ))
        }
        fn check_lock_time(&self, lock_time: i64) -> bool {
            // BIP 65, through the legacy checker the production code documents as the rule.
            let legacy = CallbackTransactionSignatureChecker {
                sighash: &|_, _| None,
                lock_time: i64::from(self.lock_time),
                is_final: self.sequence == u32::MAX,
            };
            interpreter::SignatureChecker::check_lock_time(&legacy, lock_time)
        }
    }
    let scanned = pq::SpendingInput::scan(script).map_err(|e| format!("scan: {e:?}"))?;
    if output::commitment_to(scanned.body()) != commitment {
        return Err("commitment".into());
    }
    let budget = pq::CheckBudget::new(scanned.input_bytes(), NonZeroUsize::new(7812).unwrap());
    let checker = SpecChecker {
        checks: Cell::new(0),
        digest,
        lock_time,
        sequence,
    };
    pq::eval_script(
        scanned.arguments(),
        &Code(scanned.body().to_vec()),
        &checker,
        budget,
    )
    .map(|success| (success, checker.checks.get()))
    .map_err(|e| format!("eval: {e:?}"))
}

/// Where production stopped a transaction-level verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TxStage {
    Parse(String),
    Prepare(String),
    Verify(String),
    Accepted,
}

impl TxStage {
    pub fn accepted(&self) -> bool {
        *self == TxStage::Accepted
    }
}

pub fn parse(bytes: &[u8]) -> Result<Transaction, String> {
    Transaction::read(bytes, BranchId::Nu8).map_err(|e| e.to_string())
}

pub fn legacy_coin(value: i64, script: &[u8]) -> Option<TxOut> {
    Some(TxOut::new(
        Zatoshis::from_nonnegative_i64(value).ok()?,
        Script(Code(script.to_vec())),
    ))
}

pub fn pq_coin(coin: &Coin) -> Option<PqTxOut> {
    if (coin.format, coin.scheme) != (0, 1) {
        return None;
    }
    Some(PqTxOut::new(
        Zatoshis::from_nonnegative_i64(coin.value).ok()?,
        ParameterSet::Bonsai,
        coin.commitment,
    ))
}

/// Pairs each of `coins` with the previous output of the PQ input at its position. The
/// targets look coins up by position, so this states that lookup to the production API. A
/// coin past the last PQ input keeps an outpoint no input spends, so a count mismatch
/// stays one.
fn paired<A: Authorization>(
    tx: &TransactionData<A>,
    coins: &[PqTxOut],
) -> Vec<(OutPoint, PqTxOut)> {
    let inputs = tx.pq_parts().map_or(&[][..], |parts| parts.inputs());
    coins
        .iter()
        .enumerate()
        .map(|(index, coin)| {
            let outpoint = inputs.get(index).map_or_else(
                || OutPoint::new([0xff; 32], u32::MAX),
                |input| input.prevout().clone(),
            );
            (outpoint, *coin)
        })
        .collect()
}

/// The verifier's path: `prepare_pq_inputs`, then `PreparedPqInputs::verify` for every PQ
/// input, each verdict in input order. A transaction that does not get as far as an input
/// has that one stage for all of them.
pub fn verify_all(
    tx: &Transaction,
    legacy_coins: &[TxOut],
    pq_coins: &[PqTxOut],
    count: usize,
) -> Vec<TxStage> {
    match tx.prepare_pq_inputs(legacy_coins, &paired(tx, pq_coins)) {
        Err(e) => vec![TxStage::Prepare(format!("{e:?}")); count],
        Ok(prepared) => (0..count)
            .map(|i| match prepared.verify(i) {
                Ok(()) => TxStage::Accepted,
                Err(e) => TxStage::Verify(stage_error(&e)),
            })
            .collect(),
    }
}

fn stage_error(e: &PqInputError) -> String {
    format!("{e:?}")
}

/// Legacy coins as a signer's authorizing context, so the signer's digest API can run on a
/// parsed transaction.
#[derive(Clone, Debug)]
pub struct Coins(pub Vec<TxOut>);

impl tbundle::Authorization for Coins {
    type ScriptSig = Script;
}

impl TransparentAuthorizingContext for Coins {
    fn input_amounts(&self) -> Vec<Zatoshis> {
        self.0.iter().map(TxOut::value).collect()
    }
    fn input_scriptpubkeys(&self) -> Vec<Script> {
        self.0.iter().map(|o| o.script_pubkey().clone()).collect()
    }
}

#[derive(Debug)]
pub struct WithCoins;

impl Authorization for WithCoins {
    type TransparentAuth = Coins;
    type SaplingAuth = <Authorized as Authorization>::SaplingAuth;
    type OrchardAuth = <Authorized as Authorization>::OrchardAuth;
}

struct AttachCoins(Vec<TxOut>);

impl tbundle::MapAuth<tbundle::Authorized, Coins> for AttachCoins {
    fn map_script_sig(&self, s: Script) -> Script {
        s
    }
    fn map_authorization(&self, _: tbundle::Authorized) -> Coins {
        Coins(self.0.clone())
    }
}

/// The signer's digest path: `V7SignatureHashes::pq_signature_hash` for every PQ input.
pub fn signer_digests(
    data: TransactionData<Authorized>,
    legacy_coins: &[TxOut],
    pq_coins: &[PqTxOut],
    count: usize,
) -> Result<Vec<[u8; 32]>, String> {
    let data: TransactionData<WithCoins> =
        data.map_authorization(AttachCoins(legacy_coins.to_vec()), (), ());
    let hashes =
        V7SignatureHashes::new(&data, &paired(&data, pq_coins)).map_err(|e| format!("{e:?}"))?;
    (0..count)
        .map(|i| {
            hashes
                .pq_signature_hash(i)
                .map(|h| *h.as_ref())
                .map_err(|e| format!("{e:?}"))
        })
        .collect()
}

pub fn outpoint(prevout: &[u8; 36]) -> OutPoint {
    OutPoint::new(
        prevout[..32].try_into().unwrap(),
        u32::from_le_bytes(prevout[32..].try_into().unwrap()),
    )
}
