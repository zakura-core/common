//! Transaction-aware verification of post-quantum transparent inputs.
//!
//! The inputs verified here are those of a v7 transaction's post-quantum transparent
//! bundle ([`PqBundle`](super::v7::PqBundle)). Every one of them spends a PQ output, so there is no
//! fallback to legacy script verification: an input either satisfies the script its
//! previous output commits to, or the transaction is invalid.

use alloc::vec::Vec;
use core::fmt;
use transparent::{
    address::Script,
    bundle::{self, TxOut},
    pq::output,
    sighash::TransparentAuthorizingContext,
};
use zcash_protocol::{consensus::NetworkType, value::Zatoshis};
use zcash_script::interpreter::CallbackTransactionSignatureChecker;

use super::{
    Authorization, TransactionData, TxIdDigester, sighash::V7SignatureHashes,
    sighash_v7::SpentOutputs, v7::PqTxOut,
};

/// A PQ input could not be verified.
#[derive(Debug, PartialEq, Eq)]
pub enum PqInputError {
    /// The transaction has no PQ input at this index.
    MissingInput,
    /// Supply exactly one trusted previous output per transparent input and one per PQ
    /// input, each in input order.
    PreviousOutputCount,
    /// The PQ bundle's value pool delta is not the value of the PQ coins its inputs
    /// spend less the value of its outputs.
    DeltaMismatch,
    /// The committed script evaluated to false.
    ScriptFalse,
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
            Self::DeltaMismatch => {
                f.write_str("the PQ value pool delta does not match the PQ coins spent and created")
            }
            Self::ScriptFalse => f.write_str("the PQ spending script evaluated to false"),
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

impl<A: Authorization> TransactionData<A> {
    /// Checks that the post-quantum bundle's value pool delta is its value balance: the
    /// value of `pq_previous_outputs`, the PQ coins its inputs spend in input order, less
    /// the value of its outputs.
    ///
    /// One transaction cannot check this itself, since it does not carry the values of
    /// the coins it spends. [`TransactionData::verify_pq_input`] checks it for every
    /// input; a full validator that verifies the inputs another way must check it too.
    /// A transaction without a PQ bundle passes when its PQ delta is zero.
    pub fn check_pq_delta(&self, pq_previous_outputs: &[PqTxOut]) -> Result<(), PqInputError> {
        let delta = self
            .v7_fields()
            .map_or(zcash_protocol::value::ZatBalance::zero(), |fields| {
                fields.value_deltas.pq_transparent
            });
        let balance = match self.pq_bundle() {
            Some(bundle) => {
                if pq_previous_outputs.len() != bundle.inputs().len() {
                    return Err(PqInputError::PreviousOutputCount);
                }
                bundle
                    .value_balance(pq_previous_outputs)
                    .ok_or(PqInputError::DeltaMismatch)?
            }
            None if pq_previous_outputs.is_empty() => zcash_protocol::value::ZatBalance::zero(),
            None => return Err(PqInputError::PreviousOutputCount),
        };
        if balance == delta {
            Ok(())
        } else {
            Err(PqInputError::DeltaMismatch)
        }
    }
}

impl<A: Authorization> TransactionData<A>
where
    A::TransparentAuth: bundle::Authorization<ScriptSig = Script>,
{
    /// Checks the PQ input at `index` of the transaction's post-quantum transparent
    /// bundle against trusted previous outputs.
    ///
    /// The caller resolves every outpoint and decides whether the PQ bundle is active.
    /// `transparent_previous_outputs` are the outputs the transparent inputs spend, one per
    /// transparent input in input order (empty without a transparent bundle), and
    /// `pq_previous_outputs` the PQ outputs the PQ inputs spend, one per PQ input in input
    /// order. Every v7 signature digest commits to the former, and a PQ signature's
    /// digest also to the latter; see [`V7SignatureHashes::pq_signature_hash`].
    ///
    /// The input's `scriptSig` must push the committed script last, hashing to the
    /// previous output's commitment, and that script must then succeed. The transaction
    /// supplies the digest, the input script and the locktime.
    ///
    /// It also checks that the PQ value pool delta matches the PQ coins spent
    /// ([`TransactionData::check_pq_delta`]). The caller checks what one transaction
    /// cannot: that each PQ input spends a PQ output, and each transparent input a legacy
    /// one.
    pub fn verify_pq_input(
        &self,
        network: NetworkType,
        index: usize,
        transparent_previous_outputs: &[TxOut],
        pq_previous_outputs: &[PqTxOut],
    ) -> Result<(), PqInputError> {
        let bundle = self.pq_bundle().ok_or(PqInputError::MissingInput)?;
        let input = bundle
            .inputs()
            .get(index)
            .ok_or(PqInputError::MissingInput)?;
        let transparent_inputs = self.transparent_bundle().map_or(0, |b| b.vin.len());
        if transparent_previous_outputs.len() != transparent_inputs
            || pq_previous_outputs.len() != bundle.inputs().len()
        {
            return Err(PqInputError::PreviousOutputCount);
        }
        self.check_pq_delta(pq_previous_outputs)?;
        let previous = &pq_previous_outputs[index];
        // The variant 0 digest does not depend on the hash type, so one digest serves every
        // check in the script; the PQ rules refuse any hash type but `SIGHASH_ALL` first.
        let digest = core::cell::OnceCell::new();
        let sighash = |_: &zcash_script::script::Code, _: &zcash_script::signature::HashType| {
            *digest.get_or_init(|| {
                pq_sighash(
                    self,
                    index,
                    transparent_previous_outputs,
                    pq_previous_outputs,
                )
            })
        };
        let valid = previous
            .pq_output()
            .verify_spend(
                network,
                &input.script_sig().0.0,
                &CallbackTransactionSignatureChecker {
                    sighash: &sighash,
                    lock_time: i64::from(self.lock_time()),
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
}

/// The digest that the signatures of the PQ input at `index` sign, given the outputs the
/// transaction's transparent and PQ inputs spend, or `None` if it is undefined.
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
#[cfg(all(
    test,
    feature = "circuits",
    feature = "wallet",
    feature = "transparent-inputs",
    feature = "pq"
))]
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
pub(crate) fn single_key_script_sig(signature: &[u8], body: &[u8]) -> Script {
    let mut script_sig = Vec::with_capacity(signature.len() + body.len() + 8);
    push(&mut script_sig, signature);
    push(&mut script_sig, body);
    Script(zcash_script::script::Code(script_sig))
}

/// Appends the shortest push of `value`, which PQ inputs must use. The values pushed
/// here are a signature and a script, each longer than one byte.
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
