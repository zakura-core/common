//! Transaction-aware verification of post-quantum transparent inputs.
//!
//! The inputs verified here are the post-quantum inputs of a v7 transaction's transparent
//! bundle ([`PqParts`](super::v7::PqParts)). Every one of them spends a PQ output, so
//! there is no fallback to legacy script verification: an input either satisfies the
//! script its previous output commits to, or the transaction is invalid.
//!
//! When the PQ inputs share one authorization ([`PqSighashVariant::Shared`]), the first
//! input's script is evaluated once, against the one shared digest, and its verdict is
//! every input's. A later input's own empty script is never scanned or run.

use alloc::vec::Vec;
use core::fmt;
use transparent::{
    address::Script,
    bundle::{self, TxOut},
    pq::output,
    sighash::TransparentAuthorizingContext,
};
use zcash_protocol::{encoding::CompactSize, value::Zatoshis};
use zcash_script::interpreter::CallbackTransactionSignatureChecker;

#[cfg(test)]
use super::sighash::V7SignatureHashes;
use super::{
    Authorization, TransactionData, TxIdDigester,
    sighash_v7::{SighashPrefix, SpentOutputs, pq_sighash_variant},
    v7::{PqSighashVariant, PqTxIn, PqTxOut, SharedPqError},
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
    /// The caller resolves every outpoint and decides whether post-quantum inputs and
    /// outputs are active. `transparent_previous_outputs` are the outputs the legacy
    /// transparent inputs spend, one per legacy input in input order (empty without
    /// any), and `pq_previous_outputs` the PQ outputs the PQ inputs spend, one per PQ
    /// input in input order. Every v7 signature digest commits to both; see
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
    /// If the PQ inputs share one authorization, this also checks every condition for it
    /// that does not need the script to run, returning
    /// [`PqInputError::SharedAuthorization`] for the first it breaks: the transaction is
    /// in the NU9 branch, has 2 to [`MAX_SHARED_PQ_INPUTS`] PQ inputs and no legacy
    /// inputs, every PQ input has the first one's sequence number, the first input's
    /// script is not empty and every later one's is, and every spent coin is a format 0,
    /// Bonsai coin with the first coin's commitment. These repeat the checks of
    /// [`TransactionData::check_v7_transaction_rules`], so a caller that verifies inputs
    /// without calling it still enforces them.
    ///
    /// [`MAX_SHARED_PQ_INPUTS`]: super::v7::MAX_SHARED_PQ_INPUTS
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
        let sighash_variant = pq_sighash_variant(self);
        if sighash_variant == PqSighashVariant::Shared {
            check_shared_spend(
                self.branch.rules(),
                transparent_inputs,
                parts.inputs(),
                pq_previous_outputs,
            )
            .map_err(PqInputError::SharedAuthorization)?;
        }
        // An undefined digest fails a signature check, but the committed script
        // may succeed without checking any signatures.
        let prefix = SpentOutputs::from_context(
            transparent_inputs,
            &PreviousOutputs(transparent_previous_outputs),
            parts.inputs().len(),
            pq_previous_outputs,
        )
        .and_then(|spent| {
            SighashPrefix::new(
                sighash_variant,
                self.branch,
                &self.digest(TxIdDigester),
                &spent,
            )
        })
        .ok();
        Ok(PreparedPqInputs {
            prefix,
            sighash_variant,
            #[cfg(feature = "std")]
            shared_verdict: std::sync::OnceLock::new(),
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
///
/// It may be shared between threads, which may verify its inputs in any order. For a
/// shared authorization, the first verification of any input evaluates the first input's
/// script, and every other verification waits for and returns that verdict.
///
/// # Signature operations
///
/// A shared authorization counts the signature operations of its first input only:
/// count it as an individual input is counted
/// ([`PqSpend::sig_op_count`](transparent::pq::output::PqSpend::sig_op_count)), and
/// count each later input as zero. A later input's empty script authenticates no spend,
/// so counting it that way also gives zero.
#[derive(Clone, Debug)]
pub struct PreparedPqInputs {
    /// The digest state that every signature digest of the transaction continues, or
    /// `None` if its digests are undefined. It commits to every legacy and PQ previous
    /// output.
    prefix: Option<SighashPrefix>,
    /// How the PQ inputs are authorized.
    sighash_variant: PqSighashVariant,
    /// The verdict of a shared authorization, once some verification has computed it.
    #[cfg(feature = "std")]
    shared_verdict: std::sync::OnceLock<Result<(), PqInputError>>,
    lock_time: u32,
    inputs: Vec<(PqTxIn<bundle::Authorized>, PqTxOut)>,
}

impl PreparedPqInputs {
    /// Checks the PQ input at `index` of the prepared transaction, in time proportional
    /// to that input. Returns [`PqInputError::MissingInput`] for an out-of-range index.
    ///
    /// The input's `scriptSig` must push the committed script last, hashing to the
    /// previous output's commitment, and that script must then succeed.
    ///
    /// If the PQ inputs share one authorization, every index in range gets the verdict of
    /// the first input's script, evaluated once against the shared digest, which must also
    /// have run at least one signature check with a non-empty signature
    /// ([`SharedPqError::NoSignatureCheck`] otherwise). With `std`, the verdict is
    /// computed once and kept, so verifying every input costs one evaluation. Without
    /// `std` nothing is kept, and each call evaluates the first input's script again, up
    /// to 512 times for one transaction: call [`Self::verify_all`] instead, which
    /// evaluates it once with or without `std`.
    ///
    /// A different transaction cannot supply the input for a cached signature digest.
    /// ```compile_fail,E0061
    /// use zcash_primitives::transaction::{Transaction, pq::PreparedPqInputs};
    /// fn substitute(prepared: &PreparedPqInputs, other: &Transaction) {
    ///     let _ = prepared.verify(other, 0);
    /// }
    /// ```
    pub fn verify(&self, index: usize) -> Result<(), PqInputError> {
        if index >= self.inputs.len() {
            return Err(PqInputError::MissingInput);
        }
        match self.sighash_variant {
            PqSighashVariant::Individual => self.verify_individual(index),
            PqSighashVariant::Shared => self.shared_verdict(),
        }
    }

    /// Checks every PQ input of the prepared transaction, as [`Self::verify`] checks
    /// each, and returns the position and error of the first that fails.
    ///
    /// A shared authorization is evaluated once, with or without `std`, and its verdict
    /// applies to every input, so a failure names the first input.
    pub fn verify_all(&self) -> Result<(), (usize, PqInputError)> {
        match self.sighash_variant {
            PqSighashVariant::Individual => (0..self.inputs.len())
                .try_for_each(|index| self.verify_individual(index).map_err(|e| (index, e))),
            PqSighashVariant::Shared => self.shared_verdict().map_err(|e| (0, e)),
        }
    }

    /// The verdict of the shared authorization, computed by the first caller.
    #[cfg(feature = "std")]
    fn shared_verdict(&self) -> Result<(), PqInputError> {
        self.shared_verdict
            .get_or_init(|| self.verify_shared())
            .clone()
    }

    /// The verdict of the shared authorization. Without `std` there is no cache that
    /// threads can share, so each call evaluates the first input's script again.
    #[cfg(not(feature = "std"))]
    fn shared_verdict(&self) -> Result<(), PqInputError> {
        self.verify_shared()
    }

    /// Evaluates the first input's script against the shared digest. Its signatures
    /// authorize every PQ input, so at least one of them must have been checked.
    fn verify_shared(&self) -> Result<(), PqInputError> {
        let (input, previous) = &self.inputs[0];
        let digest = self
            .prefix
            .as_ref()
            .and_then(SighashPrefix::shared_digest)
            .map(|digest| *digest.as_ref());
        let sighash =
            |_: &zcash_script::script::Code, _: &zcash_script::signature::HashType| digest;
        // Every shared input has the same sequence number, so the first input's tells
        // whether all of them are final.
        let outcome = previous
            .pq_output()
            .verify_spend_counted(
                &input.script_sig().0.0,
                &CallbackTransactionSignatureChecker {
                    sighash: &sighash,
                    lock_time: i64::from(self.lock_time),
                    is_final: input.sequence() == u32::MAX,
                },
            )
            .map_err(PqInputError::Output)?;
        if !outcome.success {
            Err(PqInputError::ScriptFalse)
        } else if outcome.signature_checks == 0 {
            Err(PqInputError::SharedAuthorization(
                SharedPqError::NoSignatureCheck,
            ))
        } else {
            Ok(())
        }
    }

    /// Checks the individually authorized PQ input at `index`, which is in range.
    fn verify_individual(&self, index: usize) -> Result<(), PqInputError> {
        let (input, previous) = &self.inputs[index];
        // Every PQ signature check in this input uses the same variant 0 digest.
        let digest = core::cell::OnceCell::new();
        let sighash = |_: &zcash_script::script::Code, _: &zcash_script::signature::HashType| {
            *digest.get_or_init(|| self.input_digest(index))
        };
        let valid = previous
            .pq_output()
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

    /// The digest that the signatures of the PQ input at `index` sign, or `None` if it
    /// is undefined. For a shared authorization it is the shared digest, whatever the
    /// index.
    pub(crate) fn input_digest(&self, index: usize) -> Option<[u8; 32]> {
        let (input, previous) = self.inputs.get(index)?;
        let prefix = self.prefix.as_ref()?;
        let digest = match self.sighash_variant {
            PqSighashVariant::Shared => prefix.shared_digest()?,
            PqSighashVariant::Individual => prefix
                .pq_digest(input.prevout(), previous, input.sequence(), index)
                .ok()?,
        };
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
        0,
    )
}

/// The serialized sizes of `count` post-quantum inputs that share one authorization
/// ([`PqSighashVariant::Shared`]): the first input's, with a `scriptSig` of
/// `script_sig_len` bytes, and those of the later inputs, each [`pq_input_size`]`(0)` = 43
/// bytes since its `scriptSig` is empty. ZIP 317 weights the two apart.
///
/// [`PqSighashVariant::Shared`]: super::v7::PqSighashVariant::Shared
fn shared_pq_input_sizes(
    count: usize,
    script_sig_len: usize,
) -> (impl Iterator<Item = usize>, impl Iterator<Item = usize>) {
    (
        core::iter::repeat_n(pq_input_size(script_sig_len), count.min(1)),
        core::iter::repeat_n(pq_input_size(0), count.saturating_sub(1)),
    )
}

/// The total serialized size of `count` post-quantum inputs that share one authorization,
/// whose first input has a `scriptSig` of `script_sig_len` bytes: the first input's
/// [`pq_input_size`], and 43 bytes for each later input.
///
/// Three Bonsai single-key inputs (`scriptSig` 7,858 bytes) are 7,989 bytes, where they
/// are 23,709 bytes when each carries its own signature; ten are 8,290 bytes, where they
/// are 79,030; and 512, the most that may share, are 29,876 bytes.
pub fn shared_pq_inputs_size(count: usize, script_sig_len: usize) -> usize {
    let (first, later) = shared_pq_input_sizes(count, script_sig_len);
    first.chain(later).sum()
}

/// The most post-quantum inputs that can share one authorization in a transaction of at
/// most `max_tx_bytes` serialized bytes alongside `overhead`, where the first input has a
/// `scriptSig` of `script_sig_len` bytes and every later one an empty `scriptSig`.
///
/// This is [`max_pq_inputs`] for shared authorization: it is capped at
/// [`MAX_SHARED_PQ_INPUTS`], and returns zero when fewer than two inputs fit, since
/// sharing needs at least two. The input count and both transparent payload lengths are
/// encoded at the width the candidate transaction requires. A sweep must also pay its fee
/// ([`zip317_shared_pq_inputs_fee`]).
///
/// [`MAX_SHARED_PQ_INPUTS`]: super::v7::MAX_SHARED_PQ_INPUTS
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
    let mut count = (1 + after_first / later).min(super::v7::MAX_SHARED_PQ_INPUTS);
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
    let (first, later) = shared_pq_input_sizes(count, script_sig_len);
    fee_rule.fee_for_upgrade(
        true,
        [],
        first,
        later,
        transparent_output_sizes
            .into_iter()
            .chain(core::iter::repeat_n(PqTxOut::SERIALIZED_SIZE, pq_outputs)),
        0,
        0,
        0,
        0,
    )
}
