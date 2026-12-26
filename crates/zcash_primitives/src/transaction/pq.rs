//! Transaction-aware verification of post-quantum transparent inputs.
//!
//! The inputs verified here are the post-quantum inputs of a v7 transaction's transparent
//! bundle ([`PqParts`](super::v7::PqParts)). Every one of them spends a PQ output, so
//! there is no fallback to legacy script verification: an input either satisfies the
//! script its previous output commits to, or the transaction is invalid.
//!
//! When PQ inputs share one authorization ([`PqSighashVariant::Shared`]), the first
//! script's verdict applies to every input. [`PreparedPqInputs::verify_all`] runs
//! that script once against the shared digest and skips the later empty scripts.

use alloc::vec::Vec;
use core::fmt;
use transparent::{
    address::Script,
    bundle::{self, TxOut},
    pq::output,
    sighash::TransparentAuthorizingContext,
};
use zcash_protocol::{
    consensus::{BlockHeight, Parameters},
    encoding::CompactSize,
    value::{BalanceError, Zatoshis},
};
use zcash_script::interpreter::CallbackTransactionSignatureChecker;

#[cfg(test)]
use super::sighash::V7SignatureHashes;
use super::{
    Authorization, TransactionData, TxIdDigester,
    sighash_v7::{SighashCommitments, SighashV0Prefix, SpentOutputs},
    v7::{PqSighashVariant, PqTxIn, PqTxOut, SharedPqError, pq_parameters_at},
};

#[cfg(feature = "pczt")]
pub mod pczt;

/// A PQ input could not be verified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PqInputError {
    /// The transaction has no PQ input at this index.
    MissingInput,
    /// Supply exactly one trusted previous output per legacy transparent input and one
    /// per PQ input, each in input order.
    PreviousOutputCount,
    /// The transparent value pool delta is not the value of every coin the legacy and PQ
    /// inputs spend less the value of every legacy and PQ output the transaction creates.
    TransparentDeltaMismatch,
    /// The committed script evaluated to false.
    ScriptFalse,
    /// No rules define the previous output's format and scheme pair at any height, so no
    /// spend of it is valid.
    UndefinedPair,
    /// The previous output or its spending script failed PQ validation.
    Output(output::Error),
    /// The PQ inputs share one authorization, and the transaction, its spent coins or the
    /// first input's evaluation breaks a condition for it.
    SharedAuthorization(SharedPqError),
}

impl fmt::Display for PqInputError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingInput => f.write_str("no PQ input at this index"),
            Self::PreviousOutputCount => {
                f.write_str("expected one previous output per transparent input and per PQ input")
            }
            Self::TransparentDeltaMismatch => f.write_str(
                "the transparent value pool delta does not match the coins spent and created",
            ),
            Self::ScriptFalse => f.write_str("the PQ spending script evaluated to false"),
            Self::UndefinedPair => {
                f.write_str("no rules define the format and scheme of the spent PQ coin")
            }
            Self::Output(e) => e.fmt(f),
            Self::SharedAuthorization(e) => e.fmt(f),
        }
    }
}

impl core::error::Error for PqInputError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Output(e) => Some(e),
            Self::SharedAuthorization(e) => Some(e),
            _ => None,
        }
    }
}

/// A PQ output or spent PQ coin carries a format and scheme pair that is not defined at
/// the height of the block; see [`pq_parameters_at`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PqPairError {
    /// The transaction's PQ output at this index carries the pair.
    Output(usize),
    /// The coin that the transaction's PQ input at this index spends carries the pair.
    SpentCoin(usize),
}

impl fmt::Display for PqPairError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Output(index) => write!(
                f,
                "PQ output {index} has a format and scheme that are not defined at this height"
            ),
            Self::SpentCoin(index) => write!(
                f,
                "PQ input {index} spends a coin whose format and scheme are not defined at this height"
            ),
        }
    }
}

impl core::error::Error for PqPairError {}

// A decoded transaction carries scripts and signatures. The UTXO set supplies their amounts
// and locking scripts to the same digest implementation that a signer uses.
#[derive(Debug)]
struct PreviousOutputs<'a>(&'a [TxOut]);
impl bundle::Authorization for PreviousOutputs<'_> {
    type ScriptSig = Script;
}
impl TransparentAuthorizingContext for PreviousOutputs<'_> {
    fn input_amounts(&self) -> Vec<Zatoshis> {
        self.0.iter().map(TxOut::value).collect()
    }
    fn input_scriptpubkeys(&self) -> Vec<Script> {
        self.0
            .iter()
            .map(|out| out.script_pubkey().clone())
            .collect()
    }
}

impl<A: Authorization> TransactionData<A>
where
    A::TransparentAuth: bundle::Authorization<ScriptSig = Script>,
{
    /// Checks the previous outputs and the transparent value pool delta, then prepares
    /// the signature digests for all PQ inputs. Use [`PreparedPqInputs::verify_all`]
    /// to check them together or [`PreparedPqInputs::verify`] to check one input.
    ///
    /// The caller resolves each outpoint and checks that PQ inputs and outputs are
    /// active. The caller also checks their format and scheme pairs at the block height
    /// with [`TransactionData::check_pq_pairs`]. Supply the spent coins in input order,
    /// separately for legacy inputs (`transparent_previous_outputs`) and PQ inputs
    /// (`pq_previous_outputs`).
    /// Variant 0 commits to both lists. Shared authorization commits to the PQ
    /// coins and requires the legacy list to be empty. See
    /// [`V7SignatureHashes::pq_signature_hash`].
    ///
    /// Returns [`PqInputError::MissingInput`] if the transaction has no PQ inputs or
    /// outputs, [`PqInputError::PreviousOutputCount`] if either slice does not have one
    /// output per input, and [`PqInputError::TransparentDeltaMismatch`] if the transparent
    /// value pool delta is not the value of every coin the legacy and PQ inputs spend less
    /// the value of every legacy and PQ output.
    ///
    /// That delta check is a convenience, not the validator's check: a validator must
    /// check the transparent delta against the coins spent and the outputs created, of
    /// both kinds, for every transaction, since this function is called only to verify PQ
    /// inputs and refuses a transaction with no PQ entries. A transaction whose legacy
    /// input funds PQ outputs, with no PQ inputs, is checked by nothing here unless the
    /// caller prepares it anyway. The caller also checks what one transaction cannot: that
    /// each PQ input spends a PQ output, and that each legacy input spends a legacy one.
    ///
    /// For shared authorization, this checks the NU9 branch, the input count and kind,
    /// equal sequences, and the placement of the input script. The spent coins must
    /// all be format 0 Bonsai coins with the same commitment. A violation returns
    /// [`PqInputError::SharedAuthorization`].
    ///
    /// A validator must also run [`TransactionData::check_v7_transaction_rules`] to
    /// reject duplicate outpoints and scan the first shared script before looking up
    /// coins. The caller must check the branch against the block height and obtain
    /// the spent coins from chain state before verifying signatures.
    ///
    /// [`V7SignatureHashes::pq_signature_hash`]: super::sighash::V7SignatureHashes::pq_signature_hash
    pub fn prepare_pq_inputs(
        &self,
        transparent_previous_outputs: &[TxOut],
        pq_previous_outputs: &[PqTxOut],
    ) -> Result<PreparedPqInputs, PqInputError> {
        let parts = self.pq_parts().ok_or(PqInputError::MissingInput)?;
        let transparent_inputs = self.transparent_bundle().map_or(0, |b| b.vin.len());
        if transparent_previous_outputs.len() != transparent_inputs
            || pq_previous_outputs.len() != parts.inputs().len()
        {
            return Err(PqInputError::PreviousOutputCount);
        }
        self.check_transparent_delta(transparent_previous_outputs, pq_previous_outputs)?;
        let inputs = parts.inputs();
        // Defer hashing until the selected authorization has passed its input checks.
        let commitments = || {
            SighashCommitments::new(self.branch, &self.digest(TxIdDigester), pq_previous_outputs)
        };
        if parts.sighash_variant() == PqSighashVariant::Shared {
            check_shared_spend(
                self.branch.rules(),
                transparent_inputs,
                inputs,
                pq_previous_outputs,
            )
            .map_err(PqInputError::SharedAuthorization)?;
            // The layout requires at least two inputs. The count check above pairs
            // each with a coin, and they all share the first coin's lock.
            let first = &inputs[0];
            // The shared check accepts only Bonsai coins, whose pair selects a parameter
            // set, so this lookup succeeds.
            let output = pq_previous_outputs[0]
                .pq_output()
                .ok_or(PqInputError::UndefinedPair)?;
            let shared = SharedAuthInputs {
                count: inputs.len(),
                script: first.script_sig().clone(),
                lock_time: self.lock_time(),
                is_final: first.sequence() == u32::MAX,
                output,
                digest: commitments().ok().map(|c| *c.shared_pq_digest().as_ref()),
                #[cfg(feature = "std")]
                verdict: std::sync::OnceLock::new(),
            };
            return Ok(PreparedPqInputs(PreparedAuthorization::Shared(shared)));
        }
        // An undefined digest fails a signature check, but the committed script
        // may succeed without checking any signatures.
        let prefix = SpentOutputs::from_context(
            transparent_inputs,
            &PreviousOutputs(transparent_previous_outputs),
            inputs.len(),
            pq_previous_outputs,
        )
        .and_then(|spent| commitments().map(|c| c.v0_prefix(&spent)))
        .ok();
        let inputs = inputs
            .iter()
            .zip(pq_previous_outputs)
            .map(|(input, &previous)| {
                let input = PqTxIn::from_parts(
                    input.prevout().clone(),
                    input.script_sig().clone(),
                    input.sequence(),
                );
                (input, previous)
            })
            .collect();
        let individual = IndividualAuthInputs {
            prefix,
            inputs,
            lock_time: self.lock_time(),
        };
        Ok(PreparedPqInputs(PreparedAuthorization::Individual(
            individual,
        )))
    }
}

/// Checks the conditions of a shared authorization that the transaction and its spent
/// coins decide, before any script runs.
fn check_shared_spend(
    branch: zcash_protocol::consensus::BranchId,
    legacy_inputs: usize,
    inputs: &[PqTxIn<impl bundle::Authorization<ScriptSig = Script>>],
    coins: &[PqTxOut],
) -> Result<(), SharedPqError> {
    super::v7::pq::check_shared_layout(
        branch,
        legacy_inputs,
        inputs
            .iter()
            .map(|input| (input.sequence(), Some(input.script_sig().0.0.len()))),
    )?;
    super::v7::pq::check_shared_coins(coins)
}

impl<A: Authorization> TransactionData<A> {
    /// Checks the consensus rule on format and scheme pairs for this transaction in a
    /// block at `height` on the network that `params` describes: every PQ output it
    /// creates, and every PQ coin it spends, carries a pair that [`pq_parameters_at`]
    /// defines at `height`. Returns the first output, then the first spent coin, that
    /// does not.
    ///
    /// `pq_previous_outputs` are the coins that the PQ inputs spend, one per PQ input in
    /// input order, as for [`Self::prepare_pq_inputs`]. This function does not check that
    /// count; [`Self::prepare_pq_inputs`] does.
    ///
    /// The caller chooses `height`, since nothing here tells a block from a mempool. A
    /// block validator passes the height of the block that contains the transaction, and
    /// a mempool the height of the next block.
    ///
    /// Decoding accepts every pair, so this is the consensus check on pairs.
    /// [`PreparedPqInputs::verify`] refuses only a coin whose pair no rules define at any
    /// height. A validator calls this for every transaction, coinbase included, before it
    /// accepts the transaction or stores its outputs. A transaction without PQ entries
    /// always passes.
    pub fn check_pq_pairs<P: Parameters>(
        &self,
        params: &P,
        height: BlockHeight,
        pq_previous_outputs: &[PqTxOut],
    ) -> Result<(), PqPairError> {
        let defined = |coin: &PqTxOut| {
            pq_parameters_at(params, height, coin.format(), coin.scheme()).is_some()
        };
        let outputs = self.pq_parts().map_or(&[][..], |parts| parts.outputs());
        if let Some(index) = outputs.iter().position(|output| !defined(output)) {
            return Err(PqPairError::Output(index));
        }
        // A coin's pair was defined at the height of the block that created it, and each
        // pair stays defined from its upgrade onward, so no coin of a valid chain fails
        // here today. Spends still go through the rule, so that a later pair whose
        // definition ends at some height binds spends with no other change.
        match pq_previous_outputs.iter().position(|coin| !defined(coin)) {
            Some(index) => Err(PqPairError::SpentCoin(index)),
            None => Ok(()),
        }
    }

    /// Checks that the transparent value pool delta is the value of the coins spent,
    /// `transparent_previous_outputs` and `pq_previous_outputs`, less the value of the
    /// legacy and PQ outputs created. A transaction without v7 fields has a delta of zero.
    fn check_transparent_delta(
        &self,
        transparent_previous_outputs: &[TxOut],
        pq_previous_outputs: &[PqTxOut],
    ) -> Result<(), PqInputError> {
        // At most a few hundred thousand values of at most 2^63 each, so no sum of them
        // overflows an i128.
        let total = |values: &mut dyn Iterator<Item = Zatoshis>| -> i128 {
            values.map(|v| i128::from(u64::from(v))).sum()
        };
        let spent = total(&mut transparent_previous_outputs.iter().map(TxOut::value))
            + total(&mut pq_previous_outputs.iter().map(PqTxOut::value));
        let created = total(
            &mut self
                .transparent_bundle()
                .into_iter()
                .flat_map(|b| b.vout.iter().map(TxOut::value)),
        ) + total(
            &mut self
                .pq_parts()
                .into_iter()
                .flat_map(|p| p.outputs().iter().map(PqTxOut::value)),
        );
        let delta = self
            .v7_fields()
            .map_or(0, |fields| i64::from(fields.value_deltas.transparent));
        if spent - created == i128::from(delta) {
            Ok(())
        } else {
            Err(PqInputError::TransparentDeltaMismatch)
        }
    }
}

/// What verifying a transaction's post-quantum inputs shares, computed once by
/// [`TransactionData::prepare_pq_inputs`] after it checked the number of previous
/// outputs and the transparent value pool delta against them.
///
/// Individual verification keeps each input and coin. Shared verification keeps
/// only the first script, the common lock and finality, the input count and the digest.
/// The transaction can be dropped after preparation. Prepare a new verifier whenever
/// the transaction changes, including when only an input script changes.
///
/// Threads may verify inputs in any order. With `std`, the first caller to verify
/// any input of a shared spend evaluates the first script and caches its verdict
/// for all callers. Without `std`, use [`Self::verify_all`] to run the script once.
///
/// # Signature operations
///
/// A shared authorization counts the signature operations of its first input only:
/// count it as an individual input is counted
/// ([`PqSpend::sig_op_count`](transparent::pq::output::PqSpend::sig_op_count)), and
/// count each later input as zero. A later input's empty script authenticates no spend,
/// so counting it that way also gives zero.
#[derive(Clone, Debug)]
pub struct PreparedPqInputs(PreparedAuthorization);

#[derive(Clone, Debug)]
enum PreparedAuthorization {
    Individual(IndividualAuthInputs),
    Shared(SharedAuthInputs),
}

#[derive(Clone, Debug)]
struct IndividualAuthInputs {
    prefix: Option<SighashV0Prefix>,
    inputs: Vec<(PqTxIn<bundle::Authorized>, PqTxOut)>,
    lock_time: u32,
}

#[derive(Clone, Debug)]
struct SharedAuthInputs {
    count: usize,
    script: Script,
    lock_time: u32,
    is_final: bool,
    output: output::PqOutput,
    // An undefined digest fails when the script checks a signature.
    digest: Option<[u8; 32]>,
    #[cfg(feature = "std")]
    verdict: std::sync::OnceLock<Result<(), PqInputError>>,
}

impl PreparedPqInputs {
    /// Checks the PQ input at `index` of the prepared transaction.
    /// Returns [`PqInputError::MissingInput`] for an out-of-range index.
    ///
    /// For individual authorization, the input's `scriptSig` must push the committed
    /// script last. That script must hash to the previous output's commitment and succeed.
    /// Returns [`PqInputError::UndefinedPair`] if no rules define the previous output's
    /// format and scheme pair at any height.
    ///
    /// For shared authorization, every index in range gets the first script's verdict.
    /// A successful script must also verify at least one nonempty signature over the
    /// shared digest ([`SharedPqError::NoSignatureCheck`] otherwise). With `std`, the verdict is
    /// computed once and kept, so verifying every input costs one evaluation. Without
    /// `std` nothing is kept, and each call evaluates the first input's script again.
    /// Call [`Self::verify_all`] to evaluate it once with or without `std`.
    ///
    /// A different transaction cannot supply the input for a cached signature digest.
    /// ```compile_fail,E0061
    /// use zcash_primitives::transaction::{Transaction, pq::PreparedPqInputs};
    /// fn substitute(prepared: &PreparedPqInputs, other: &Transaction) {
    ///     let _ = prepared.verify(other, 0);
    /// }
    /// ```
    pub fn verify(&self, index: usize) -> Result<(), PqInputError> {
        match &self.0 {
            PreparedAuthorization::Individual(individual) => individual.verify(index),
            PreparedAuthorization::Shared(shared) if index < shared.count => shared.verify(),
            PreparedAuthorization::Shared(_) => Err(PqInputError::MissingInput),
        }
    }

    /// Checks every PQ input of the prepared transaction, as [`Self::verify`] checks
    /// each, and returns the position and error of the first that fails.
    ///
    /// A shared authorization is evaluated once, with or without `std`, and its verdict
    /// applies to every input, so a failure names the first input.
    pub fn verify_all(&self) -> Result<(), (usize, PqInputError)> {
        match &self.0 {
            PreparedAuthorization::Individual(individual) => (0..individual.inputs.len())
                .try_for_each(|index| individual.verify(index).map_err(|e| (index, e))),
            PreparedAuthorization::Shared(shared) => shared.verify().map_err(|e| (0, e)),
        }
    }

    #[cfg(test)]
    pub(crate) fn input_digest(&self, index: usize) -> Option<[u8; 32]> {
        match &self.0 {
            PreparedAuthorization::Individual(individual) => individual.input_digest(index),
            PreparedAuthorization::Shared(shared) if index < shared.count => shared.digest,
            PreparedAuthorization::Shared(_) => None,
        }
    }
}

#[cfg(all(test, feature = "std"))]
std::thread_local! {
    pub(super) static SHARED_EVALUATIONS: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

impl SharedAuthInputs {
    fn verify(&self) -> Result<(), PqInputError> {
        #[cfg(feature = "std")]
        let result = self.verdict.get_or_init(|| self.evaluate()).clone();
        #[cfg(not(feature = "std"))]
        let result = self.evaluate();
        result
    }

    fn evaluate(&self) -> Result<(), PqInputError> {
        #[cfg(all(test, feature = "std"))]
        SHARED_EVALUATIONS.with(|count| count.set(count.get() + 1));
        let checker = CallbackTransactionSignatureChecker {
            sighash: &|_, _| self.digest,
            lock_time: i64::from(self.lock_time),
            is_final: self.is_final,
        };
        match self.output.verify_shared_spend(&self.script.0.0, &checker) {
            Ok(true) => Ok(()),
            Ok(false) => Err(PqInputError::ScriptFalse),
            Err(output::Error::NoSignatureCheck) => Err(PqInputError::SharedAuthorization(
                SharedPqError::NoSignatureCheck,
            )),
            Err(error) => Err(PqInputError::Output(error)),
        }
    }
}

impl IndividualAuthInputs {
    fn verify(&self, index: usize) -> Result<(), PqInputError> {
        let (input, previous) = self.inputs.get(index).ok_or(PqInputError::MissingInput)?;
        // A pair that no rules define selects no parameter set, so there are no spend
        // rules for it to satisfy. Whether a defined pair is active at the block height is
        // `TransactionData::check_pq_pairs`, which the validator calls with that height.
        let previous_output = previous.pq_output().ok_or(PqInputError::UndefinedPair)?;
        // Every PQ signature check in this input uses the same variant 0 digest.
        let digest = core::cell::OnceCell::new();
        let sighash = |_: &zcash_script::script::Code, _: &zcash_script::signature::HashType| {
            *digest.get_or_init(|| self.input_digest(index))
        };
        let valid = previous_output
            .verify_spend(
                &input.script_sig().0.0,
                &CallbackTransactionSignatureChecker {
                    sighash: &sighash,
                    lock_time: i64::from(self.lock_time),
                    is_final: input.sequence() == u32::MAX,
                },
            )
            .map_err(PqInputError::Output)?;
        if valid {
            Ok(())
        } else {
            Err(PqInputError::ScriptFalse)
        }
    }

    fn input_digest(&self, index: usize) -> Option<[u8; 32]> {
        let (input, previous) = self.inputs.get(index)?;
        let digest = self
            .prefix
            .as_ref()?
            .pq_digest(input.prevout(), previous, input.sequence(), index)
            .ok()?;
        Some(*digest.as_ref())
    }
}

/// The digest that the signatures of the PQ input at `index` sign, given the outputs the
/// transaction's transparent and PQ inputs spend, or `None` if it is undefined.
///
/// It computes every transaction-wide part again, through the signer's
/// [`V7SignatureHashes::pq_signature_hash`], so tests use it as the reference that
/// [`PreparedPqInputs`] must agree with.
#[cfg(test)]
pub(crate) fn pq_sighash<A: Authorization>(
    tx: &TransactionData<A>,
    index: usize,
    transparent_previous_outputs: &[TxOut],
    pq_previous_outputs: &[PqTxOut],
) -> Option<[u8; 32]> {
    let prepared = verifier_sighashes(tx, transparent_previous_outputs, pq_previous_outputs)?;
    Some(*prepared.pq_signature_hash(index).ok()?.as_ref())
}

/// The digest that a `SIGHASH_ALL` signature of the legacy transparent input at `index`
/// signs, given the outputs the transaction's legacy and PQ inputs spend.
#[cfg(test)]
pub(crate) fn transparent_sighash<A: Authorization>(
    tx: &TransactionData<A>,
    index: usize,
    transparent_previous_outputs: &[TxOut],
    pq_previous_outputs: &[PqTxOut],
) -> Option<[u8; 32]> {
    let prepared = verifier_sighashes(tx, transparent_previous_outputs, pq_previous_outputs)?;
    let coin = transparent_previous_outputs.get(index)?;
    let input = transparent::sighash::SignableInput::from_parts(
        tx.transparent_bundle()?,
        transparent::sighash::SighashType::ALL,
        index,
        coin.script_pubkey(),
        coin.script_pubkey(),
        coin.value(),
    )
    .ok()?;
    Some(
        *prepared
            .signature_hash(&super::sighash::SignableInput::Transparent(input))
            .ok()?
            .as_ref(),
    )
}

/// Prepares the digests of `tx` from the outputs its legacy and PQ inputs spend, as a
/// verifier supplies them, or `None` if they do not match its inputs.
#[cfg(test)]
fn verifier_sighashes<'a, A: Authorization>(
    tx: &'a TransactionData<A>,
    transparent_previous_outputs: &[TxOut],
    pq_previous_outputs: &[PqTxOut],
) -> Option<V7SignatureHashes<'a, A>> {
    let pq_inputs = tx.pq_parts().map_or(0, |parts| parts.inputs().len());
    let spent = SpentOutputs::from_context(
        transparent_previous_outputs.len(),
        &PreviousOutputs(transparent_previous_outputs),
        pq_inputs,
        pq_previous_outputs,
    )
    .ok()?;
    V7SignatureHashes::with_spent_outputs(tx, &tx.digest(TxIdDigester), spent).ok()
}

/// Builds a single-key PQ `scriptSig` by pushing the raw signature and then the committed script.
#[cfg(any(feature = "circuits", feature = "pczt"))]
pub(crate) fn single_key_script_sig(signature: &[u8], body: &[u8]) -> Script {
    let mut script_sig = Vec::with_capacity(signature.len() + body.len() + 8);
    push(&mut script_sig, signature);
    push(&mut script_sig, body);
    Script(zcash_script::script::Code(script_sig))
}

/// Appends the shortest push of `value`, which PQ inputs must use. The values pushed
/// here are a signature and a script, each longer than one byte.
#[cfg(any(feature = "circuits", feature = "pczt"))]
fn push(script: &mut Vec<u8>, value: &[u8]) {
    debug_assert!(value.len() > 1, "only multi-byte values are pushed here");
    if value.len() < 0x4c {
        script.push(value.len() as u8);
    } else if value.len() < 0x100 {
        script.extend_from_slice(&[0x4c, value.len() as u8]);
    } else {
        let len = u16::try_from(value.len()).expect("PQ pushes fit in two length bytes");
        script.push(0x4d);
        script.extend_from_slice(&len.to_le_bytes());
    }
    script.extend_from_slice(value);
}

/// The size of the `scriptSig` that spends a single-key output under `parameters`, whose
/// committed script is `body_len` bytes long: a push of the signature, then a push of the
/// script.
///
/// `body_len` is the length of
/// [`single_key::body`](transparent::pq::single_key::body) for the output's key, 42 bytes
/// for a Bonsai key, which gives a 7,858-byte `scriptSig`.
pub fn single_key_script_sig_len(
    parameters: transparent::pq::ParameterSet,
    body_len: usize,
) -> usize {
    let push_len = |len: usize| {
        len + if len < 0x4c {
            1
        } else if len < 0x100 {
            2
        } else {
            3
        }
    };
    push_len(parameters.signature_bytes()) + push_len(body_len)
}

// Previous output reference and sequence number in the transparent effects payload.
const PQ_INPUT_EFFECT_BYTES: usize = 36 + 4;

/// The serialized size of one post-quantum input whose `scriptSig` is `script_sig_len`
/// bytes long, as ZIP 317 counts it with the transparent inputs and as it adds to the
/// transaction's payloads: its 36-byte previous output, its 4-byte sequence number, its
/// `sighashInfo`, and the `scriptSig` with its CompactSize length.
///
/// A Bonsai single-key input, whose `scriptSig` is
/// [`single_key_script_sig_len`]`(ParameterSet::Bonsai, 42)` = 7,858 bytes, is 7,903 bytes.
///
/// # Relay limits
///
/// The node, not consensus, sets how large a relayed transaction may be. As of this
/// writing the Zakura node (`zakura-core/zakura`) relays a post-quantum input whose
/// `scriptSig` is at most 166,912 bytes (`MAX_STANDARD_PQ_SCRIPTSIG_SIZE` in
/// `crates/zakura-script/src/standard.rs`), so a single-key input is far inside it. Its
/// mempool accepts a transaction of at most `mempool.max_transaction_bytes` serialized
/// bytes, a setting of each node that defaults to 320,000, ZIP 273's limit on the whole
/// serialized transaction (`DEFAULT_MAX_TRANSACTION_BYTES` in
/// `crates/zakurad/src/components/mempool/config.rs`), and at most 4,000 signature
/// operations (`MAX_STANDARD_TX_SIGOPS` in `crates/zakura-script/src/standard.rs`), where a
/// single-key input counts one. A block holds at most 2,000,000 bytes and 20,000 signature
/// operations. Those figures can change, and the size limit differs between nodes, so this
/// crate does not copy them: a caller passes the limit it relays under to
/// [`max_pq_inputs`].
pub fn pq_input_size(script_sig_len: usize) -> usize {
    pq_input_overhead(script_sig_len) + script_sig_len
}

fn pq_input_overhead(script_sig_len: usize) -> usize {
    PQ_INPUT_EFFECT_BYTES
        + super::v7::SIGHASH_INFO_V0.len()
        + CompactSize::serialized_size(script_sig_len)
}

/// Fixed serialized bytes of a v7 transaction planned with one or more PQ inputs.
/// Each field excludes the PQ inputs themselves.
#[derive(Clone, Copy, Debug)]
pub struct PqSweepOverhead {
    /// All bytes outside the two transparent payloads, including both bundle IDs
    /// and all other envelope fields. Exclude both payload length prefixes.
    pub outside_payloads: usize,
    /// Bytes in the transparent effects payload, including lock time, outputs, and
    /// legacy inputs. Exclude the PQ input count and its entries.
    pub effects: usize,
    /// Bytes in the transparent authorization payload contributed by legacy inputs.
    /// Zero for a sweep spending only PQ coins.
    pub auth: usize,
}

/// The most identical PQ inputs that fit in `max_tx_bytes` serialized bytes alongside
/// `overhead`, capped at [the consensus input limit](super::v7::MAX_V7_INPUT_COUNT).
/// Returns zero when even one input cannot fit. The input count and both transparent
/// payload lengths are encoded separately, each at the width required by the candidate
/// transaction. Pass the size limit of the nodes the transaction must relay through
/// (see [`pq_input_size`]). A sweep must also pay its fee ([`zip317_pq_inputs_fee`]).
pub fn max_pq_inputs(
    script_sig_len: usize,
    overhead: PqSweepOverhead,
    max_tx_bytes: usize,
) -> usize {
    let available = max_tx_bytes
        .saturating_sub(overhead.outside_payloads)
        .saturating_sub(overhead.effects)
        .saturating_sub(overhead.auth);
    let Some(input_size) = script_sig_len.checked_add(pq_input_overhead(script_sig_len)) else {
        return 0;
    };
    let count = (available / input_size).min(super::v7::MAX_V7_INPUT_COUNT);
    if count == 0 {
        return 0;
    }

    let spare = available - count * input_size;
    let count_prefix = CompactSize::serialized_size(count);
    // Only add the count prefix to the effects length once we know it fits in the budget.
    if spare >= count_prefix {
        let effects = overhead.effects + count * PQ_INPUT_EFFECT_BYTES + count_prefix;
        let auth = overhead.auth + count * (input_size - PQ_INPUT_EFFECT_BYTES);
        let prefixes = count_prefix
            + CompactSize::serialized_size(effects)
            + CompactSize::serialized_size(auth);
        if spare >= prefixes {
            return count;
        }
    }

    // Removing one input frees at least 43 bytes, more than all three prefixes together.
    count - 1
}

/// The ZIP 317 fee of a transaction that spends `count` post-quantum inputs, each with a
/// `scriptSig` of `script_sig_len` bytes, and creates legacy transparent outputs of the
/// serialized sizes `transparent_output_sizes` and `pq_outputs` post-quantum outputs, with
/// no other inputs and no shielded parts.
///
/// The standard rule rounds the total PQ input size up to whole 800-byte actions.
pub fn zip317_pq_inputs_fee(
    fee_rule: &super::fees::zip317::FeeRule,
    count: usize,
    script_sig_len: usize,
    transparent_output_sizes: impl IntoIterator<Item = usize>,
    pq_outputs: usize,
) -> Result<Zatoshis, super::fees::zip317::FeeError> {
    // PQ spends are only valid from NU8 onward.
    fee_rule.fee_for_upgrade(
        true,
        [],
        core::iter::repeat_n(pq_input_size(script_sig_len), count),
        [],
        transparent_output_sizes
            .into_iter()
            .chain(core::iter::repeat_n(PqTxOut::SERIALIZED_SIZE, pq_outputs)),
        0,
        0,
        0,
        super::fees::IronwoodFeeInputs::default(),
    )
}

/// ZIP 317 weights the first input separately from all later inputs combined.
fn shared_pq_input_sizes(count: usize, script_sig_len: usize) -> Option<(usize, usize)> {
    if count == 0 {
        return Some((0, 0));
    }
    let first = script_sig_len.checked_add(pq_input_overhead(script_sig_len))?;
    let later = (count - 1).checked_mul(pq_input_size(0))?;
    Some((first, later))
}

/// The total serialized size of `count` post-quantum inputs that share one authorization,
/// whose first input has a `scriptSig` of `script_sig_len` bytes: the first input's
/// [`pq_input_size`], and 43 bytes for each later input. Returns `Some(0)` for no inputs
/// and `None` if the total size does not fit in a `usize`.
///
/// Three Bonsai single-key inputs (`scriptSig` 7,858 bytes) are 7,989 bytes, where they
/// are 23,709 bytes when each carries its own signature; ten are 8,290 bytes, where they
/// are 79,030; and 512 are 29,876 bytes.
pub fn shared_pq_inputs_size(count: usize, script_sig_len: usize) -> Option<usize> {
    let (first, later) = shared_pq_input_sizes(count, script_sig_len)?;
    first.checked_add(later)
}

/// The most post-quantum inputs that can share one authorization in a transaction of at
/// most `max_tx_bytes` serialized bytes alongside `overhead`, where the first input has a
/// `scriptSig` of `script_sig_len` bytes and every later one an empty `scriptSig`.
///
/// This is [`max_pq_inputs`] for shared authorization: it uses the general v7
/// input count limit, and returns zero when fewer than two inputs fit, since
/// sharing needs at least two. The input count and both transparent payload lengths are
/// encoded at the width the candidate transaction requires. A sweep must also pay its fee
/// ([`zip317_shared_pq_inputs_fee`]).
pub fn max_shared_pq_inputs(
    script_sig_len: usize,
    overhead: PqSweepOverhead,
    max_tx_bytes: usize,
) -> usize {
    let Some(first) = script_sig_len.checked_add(pq_input_overhead(script_sig_len)) else {
        return 0;
    };
    let later = pq_input_size(0);
    // The serialized size of the transaction with `count` inputs, length prefixes included.
    let size = |count: usize| -> Option<usize> {
        let effects = overhead
            .effects
            .checked_add(CompactSize::serialized_size(count))?
            .checked_add(count.checked_mul(PQ_INPUT_EFFECT_BYTES)?)?;
        let auth = overhead
            .auth
            .checked_add(first - PQ_INPUT_EFFECT_BYTES)?
            .checked_add((count - 1).checked_mul(later - PQ_INPUT_EFFECT_BYTES)?)?;
        overhead
            .outside_payloads
            .checked_add(CompactSize::serialized_size(effects))?
            .checked_add(effects)?
            .checked_add(CompactSize::serialized_size(auth))?
            .checked_add(auth)
    };
    // An upper bound that leaves out the length prefixes, then step down until they fit.
    let available = max_tx_bytes
        .saturating_sub(overhead.outside_payloads)
        .saturating_sub(overhead.effects)
        .saturating_sub(overhead.auth);
    let Some(after_first) = available.checked_sub(first) else {
        return 0;
    };
    let mut count = (1 + after_first / later).min(super::v7::MAX_V7_INPUT_COUNT);
    while count >= 2 && size(count).is_none_or(|size| size > max_tx_bytes) {
        count -= 1;
    }
    if count >= 2 { count } else { 0 }
}

/// The ZIP 317 fee of a transaction that spends `count` post-quantum inputs sharing one
/// authorization, whose first input has a `scriptSig` of `script_sig_len` bytes, and
/// creates legacy transparent outputs of the serialized sizes `transparent_output_sizes`
/// and `pq_outputs` post-quantum outputs, with no other inputs and no shielded parts.
///
/// This size-only estimate assumes NU9 is active. For a target height, use
/// [`super::fees::FeeRule::fee_required_with_shared_pq`].
/// Returns a balance overflow error if either input size contribution or the fee
/// cannot be represented.
/// The standard rule counts the first input at the PQ rate of 800 bytes per action and
/// each later input's 43 bytes at the legacy rate of 160 bytes per action, since it
/// carries no signature but still costs a coin lookup and a state update, and rounds the
/// total up once for the transaction (ZIP TBD, shared authorization of PQ transparent
/// inputs): ten single-key inputs count 13 input actions where they count 99 each signing
/// alone, and 512 count 148 where they would count 5,058.
pub fn zip317_shared_pq_inputs_fee(
    fee_rule: &super::fees::zip317::FeeRule,
    count: usize,
    script_sig_len: usize,
    transparent_output_sizes: impl IntoIterator<Item = usize>,
    pq_outputs: usize,
) -> Result<Zatoshis, super::fees::zip317::FeeError> {
    let (first, later) =
        shared_pq_input_sizes(count, script_sig_len).ok_or(BalanceError::Overflow)?;
    fee_rule.fee_for_upgrade(
        true,
        [],
        [first],
        [later],
        transparent_output_sizes
            .into_iter()
            .chain(core::iter::repeat_n(PqTxOut::SERIALIZED_SIZE, pq_outputs)),
        0,
        0,
        0,
        super::fees::IronwoodFeeInputs::default(),
    )
}
