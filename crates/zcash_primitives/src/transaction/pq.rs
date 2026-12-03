//! Transaction-aware verification of post-quantum transparent inputs.

use alloc::vec::Vec;
use core::fmt;
use transparent::{
    address::Script,
    bundle::{self, TxOut},
    pq::output::{self, SignedHashTypes},
    sighash::{SighashType, TransparentAuthorizingContext},
};
use zcash_protocol::{consensus::NetworkType, value::Zatoshis};
use zcash_script::interpreter::CallbackTransactionSignatureChecker;

use super::{
    Authorization, TransactionData, TxIdDigester, TxVersion,
    sighash::{SignableInput, V7SignatureHashes},
    sighash_v5::v5_signature_hash_with_context,
    sighash_v6::v6_signature_hash_with_context,
    sighash_v7::SpentOutputs,
};

/// How the transaction verifier handled the input's previous output.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PqInputStatus {
    /// The previous output is outside the PQ namespace and needs ordinary script verification.
    NotPq,
    /// The input satisfied the PQ output's committed script.
    Verified,
}

/// A PQ input could not be verified.
#[derive(Debug, PartialEq, Eq)]
pub enum PqInputError {
    /// There is no transparent spend at this index.
    MissingInput,
    /// Supply exactly one trusted previous output per transparent input, in input order.
    PreviousOutputCount,
    /// This transaction version cannot spend a PQ output.
    UnsupportedVersion,
    /// The committed script evaluated to false.
    ScriptFalse,
    /// The previous output or its spending script failed PQ validation.
    Output(output::Error),
}

impl fmt::Display for PqInputError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingInput => f.write_str("no transparent spend at this input index"),
            Self::PreviousOutputCount => {
                f.write_str("expected one previous output per transparent input")
            }
            Self::UnsupportedVersion => {
                f.write_str("this transaction version cannot spend a PQ output")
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

/// ZIP 244 defines SINGLE only when this input has a corresponding output.
pub(super) fn zip244_input_hash_type(
    selector: u8,
    index: usize,
    outputs: usize,
) -> Option<SighashType> {
    let kind = SighashType::parse(selector)?;
    if matches!(kind, SighashType::SINGLE | SighashType::SINGLE_ANYONECANPAY) && index >= outputs {
        None
    } else {
        Some(kind)
    }
}

impl<A: Authorization> TransactionData<A>
where
    A::TransparentAuth: bundle::Authorization<ScriptSig = Script>,
{
    /// Checks the transparent input at `index` against trusted UTXOs in input order.
    /// The caller resolves every outpoint and decides whether PQ rules are active.
    /// The transaction supplies the signing modes, digest, input script and locktime.
    ///
    /// Only [`PqInputStatus::Verified`] authorizes a PQ spend. [`PqInputStatus::NotPq`]
    /// directs the caller to ordinary script verification. Every failure within the PQ
    /// namespace returns an error.
    pub fn verify_pq_input(
        &self,
        network: NetworkType,
        index: usize,
        previous_outputs: &[TxOut],
    ) -> Result<PqInputStatus, PqInputError> {
        let bundle = self
            .transparent_bundle()
            .ok_or(PqInputError::MissingInput)?;
        let input = bundle.vin.get(index).ok_or(PqInputError::MissingInput)?;
        if self.is_coinbase() || bundle.is_coinbase() {
            return Err(PqInputError::MissingInput);
        }
        if previous_outputs.len() != bundle.vin.len() {
            return Err(PqInputError::PreviousOutputCount);
        }
        let previous = &previous_outputs[index];
        let Some(output) =
            output::parse_output(&previous.script_pubkey().0).map_err(PqInputError::Output)?
        else {
            return Ok(PqInputStatus::NotPq);
        };
        let spent = PreviousOutputs(previous_outputs);
        let parts = core::cell::OnceCell::new();
        let parts = || parts.get_or_init(|| self.digest(TxIdDigester));
        let verify = |policy, sighash: zcash_script::interpreter::SighashCalculator<'_>| {
            let valid = output
                .verify_spend(
                    network,
                    policy,
                    &input.script_sig().0.0,
                    &CallbackTransactionSignatureChecker {
                        sighash,
                        lock_time: i64::from(self.lock_time()),
                        is_final: input.sequence() == u32::MAX,
                    },
                )
                .map_err(PqInputError::Output)?;
            if valid {
                Ok(PqInputStatus::Verified)
            } else {
                Err(PqInputError::ScriptFalse)
            }
        };
        let signable = |hash_type| {
            // Both supported digest formats commit to the previous locking script. Neither
            // uses the legacy script-code argument.
            transparent::sighash::SignableInput::from_parts(
                bundle,
                hash_type,
                index,
                previous.script_pubkey(),
                previous.script_pubkey(),
                previous.value(),
            )
            .map(SignableInput::Transparent)
        };
        match self.version() {
            TxVersion::V5 | TxVersion::V6 => verify(SignedHashTypes::Zip244, &|_, selector| {
                let kind = zip244_input_hash_type(
                    u8::try_from(selector.raw_bits()).ok()?,
                    index,
                    bundle.vout.len(),
                )?;
                let signed = signable(kind).ok()?;
                let digest = if self.version() == TxVersion::V5 {
                    v5_signature_hash_with_context(self, &signed, parts(), |_| &spent)
                } else {
                    v6_signature_hash_with_context(self, &signed, parts(), |_| &spent)
                };
                digest.as_bytes().try_into().ok()
            }),
            TxVersion::V7 => {
                let digest = core::cell::OnceCell::new();
                verify(SignedHashTypes::AllOnly, &|_, _| {
                    *digest.get_or_init(|| {
                        let spent = SpentOutputs::from_context(bundle.vin.len(), &spent).ok()?;
                        let prepared =
                            V7SignatureHashes::with_spent_outputs(self, parts(), spent).ok()?;
                        Some(
                            *prepared
                                .signature_hash(&signable(SighashType::ALL).ok()?)
                                .ok()?
                                .as_ref(),
                        )
                    })
                })
            }
            TxVersion::Sprout(_) | TxVersion::V3 | TxVersion::V4 => {
                Err(PqInputError::UnsupportedVersion)
            }
        }
    }
}
