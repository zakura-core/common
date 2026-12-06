//! Transaction-aware verification of post-quantum transparent inputs.
//!
//! The inputs verified here are the post-quantum inputs of a v7 transaction's transparent
//! bundle ([`PqParts`](super::v7::PqParts)). Every one of them spends a PQ output, so
//! there is no fallback to legacy script verification: an input either satisfies the
//! script its previous output commits to, or the transaction is invalid.

use alloc::vec::Vec;
use core::fmt;
use transparent::{
    address::Script,
    bundle::{self, TxOut},
    pq::output,
    sighash::TransparentAuthorizingContext,
};
use zcash_protocol::{
    consensus::{BlockHeight, NetworkType, Parameters},
    value::Zatoshis,
};
use zcash_script::interpreter::CallbackTransactionSignatureChecker;

#[cfg(test)]
use super::sighash::V7SignatureHashes;
use super::{
    Authorization, TransactionData, TxIdDigester,
    sighash_v7::{SighashPrefix, SpentOutputs, pq_spent_outputs_digest},
    v7::{PqTxIn, PqTxOut, pq_parameters_at},
};

#[cfg(feature = "pczt")]
pub mod pczt;

/// A PQ input could not be verified.
#[derive(Debug, PartialEq, Eq)]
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
        }
    }
}

impl core::error::Error for PqInputError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Output(e) => Some(e),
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
    /// Does the work that verifying the transaction's post-quantum inputs shares, once:
    /// checks the previous outputs and the transparent value pool delta, and computes the parts of every PQ
    /// signature digest that do not depend on the input. Verify each input with
    /// [`PreparedPqInputs::verify`], in time proportional to that input.
    ///
    /// The caller resolves every outpoint, decides whether post-quantum inputs and
    /// outputs are active, and checks their format and scheme pairs at the block height
    /// with [`TransactionData::check_pq_pairs`]. `transparent_previous_outputs` are the
    /// outputs the legacy transparent inputs spend, one per legacy input in input order
    /// (empty without any), and `pq_previous_outputs` the PQ outputs the PQ inputs spend,
    /// one per PQ input in input order. Every v7 signature digest commits to the former,
    /// and a PQ signature's digest also to the latter; see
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
        // An undefined digest fails a signature check, but the committed script
        // may succeed without checking any signatures.
        let prefix = SpentOutputs::from_context(
            transparent_previous_outputs.len(),
            &PreviousOutputs(transparent_previous_outputs),
        )
        .and_then(|spent| {
            SighashPrefix::new(self.consensus_branch_id, &self.digest(TxIdDigester), &spent)
        })
        .ok();
        Ok(PreparedPqInputs {
            prefix,
            spent_outputs_digest: pq_spent_outputs_digest(pq_previous_outputs),
            lock_time: self.lock_time(),
            inputs: parts
                .inputs()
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
                .collect(),
        })
    }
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
/// Owns the PQ inputs, their previous outputs and the lock time alongside the digests.
/// The transaction can be dropped after preparation. Prepare a new verifier whenever
/// the transaction changes, including when only an input script changes.
#[derive(Clone, Debug)]
pub struct PreparedPqInputs {
    /// The digest state that every signature digest of the transaction continues, or
    /// `None` if its digests are undefined.
    prefix: Option<SighashPrefix>,
    /// The digest of every PQ previous output, which each PQ signature's context
    /// commits to.
    spent_outputs_digest: blake2b_simd::Hash,
    lock_time: u32,
    inputs: Vec<(PqTxIn<bundle::Authorized>, PqTxOut)>,
}

impl PreparedPqInputs {
    /// Checks the PQ input at `index` of the prepared transaction, in time proportional
    /// to that input. Returns [`PqInputError::MissingInput`] for an out-of-range index.
    ///
    /// The input's `scriptSig` must push the committed script last, hashing to the
    /// previous output's commitment, and that script must then succeed. Returns
    /// [`PqInputError::UndefinedPair`] if no rules define the previous output's format and
    /// scheme pair at any height.
    ///
    /// A different transaction cannot supply the input for a cached signature digest.
    /// ```compile_fail,E0061
    /// use zcash_primitives::transaction::{Transaction, pq::PreparedPqInputs};
    /// use zcash_protocol::consensus::NetworkType;
    /// fn substitute(prepared: &PreparedPqInputs, other: &Transaction) {
    ///     let _ = prepared.verify(other, NetworkType::Main, 0);
    /// }
    /// ```
    pub fn verify(&self, network: NetworkType, index: usize) -> Result<(), PqInputError> {
        let (input, previous) = self.inputs.get(index).ok_or(PqInputError::MissingInput)?;
        // A pair that no rules define selects no parameter set, so there are no spend
        // rules for it to satisfy. Whether a defined pair is active at the block height is
        // `TransactionData::check_pq_pairs`, which the validator calls with that height.
        let previous_output = previous.pq_output().ok_or(PqInputError::UndefinedPair)?;
        // The variant 0 digest does not depend on the hash type, so one digest serves every
        // check in the script; the PQ rules refuse any hash type but `SIGHASH_ALL` first.
        let digest = core::cell::OnceCell::new();
        let sighash = |_: &zcash_script::script::Code, _: &zcash_script::signature::HashType| {
            *digest.get_or_init(|| self.input_digest(index))
        };
        let valid = previous_output
            .verify_spend(
                network,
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

    /// The digest that the signatures of the PQ input at `index` sign, or `None` if it
    /// is undefined.
    pub(crate) fn input_digest(&self, index: usize) -> Option<[u8; 32]> {
        let (input, previous) = self.inputs.get(index)?;
        let digest = self
            .prefix
            .as_ref()?
            .pq_digest(
                &self.spent_outputs_digest,
                input.prevout(),
                previous,
                input.sequence(),
                index,
            )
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
    let parts = tx.digest(TxIdDigester);
    let spent = SpentOutputs::from_context(
        transparent_previous_outputs.len(),
        &PreviousOutputs(transparent_previous_outputs),
    )
    .ok()?;
    let prepared = V7SignatureHashes::with_spent_outputs(tx, &parts, spent).ok()?;
    Some(
        *prepared
            .pq_signature_hash(index, pq_previous_outputs)
            .ok()?
            .as_ref(),
    )
}

/// The digest that a `SIGHASH_ALL` signature of the transparent input at `index` signs,
/// given the outputs the transaction's transparent inputs spend.
#[cfg(test)]
pub(crate) fn transparent_sighash<A: Authorization>(
    tx: &TransactionData<A>,
    index: usize,
    transparent_previous_outputs: &[TxOut],
) -> Option<[u8; 32]> {
    let parts = tx.digest(TxIdDigester);
    let spent = SpentOutputs::from_context(
        transparent_previous_outputs.len(),
        &PreviousOutputs(transparent_previous_outputs),
    )
    .ok()?;
    let prepared = V7SignatureHashes::with_spent_outputs(tx, &parts, spent).ok()?;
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

/// Builds the `scriptSig` that spends a PQ output paying a single Bonsai key: the
/// signature with its `SIGHASH_ALL` byte, then the committed script.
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
/// committed script is `body_len` bytes long.
pub(crate) fn single_key_script_sig_len(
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
    push_len(parameters.signature_bytes() + 1) + push_len(body_len)
}
