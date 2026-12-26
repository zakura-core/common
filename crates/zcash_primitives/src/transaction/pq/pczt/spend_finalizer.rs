use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::fmt;

use transparent::{address::Script, sighash::TransparentAuthorizingContext};
use zcash_script::interpreter::CallbackTransactionSignatureChecker;

use super::{ParseError, script_spends};
use crate::transaction::{
    Authorization, TransactionData,
    builder::PqSigningRequest,
    sighash::{SighashError, V7SignatureHashes},
    v7::{PqSighashVariant, TransactionRuleError},
};

impl super::Bundle {
    /// Checks the section's shared authorization conditions, then that `tx` has its
    /// effects and passes the transaction-local v7 rules, and returns how the inputs are
    /// authorized.
    fn check_finalization_effects<A: Authorization>(
        &self,
        tx: &TransactionData<A>,
    ) -> Result<PqSighashVariant, SpendFinalizerError> {
        let variant = self
            .check_shared_section()
            .map_err(SpendFinalizerError::SharedSection)?;
        if !self.has_effects_of(tx, variant) {
            return Err(SpendFinalizerError::EffectsMismatch);
        }
        tx.check_v7_transaction_rules()
            .map_err(SpendFinalizerError::TransactionRule)?;
        Ok(variant)
    }

    /// Writes the `input_script` of each input. This is the Spend Finalizer role ([ZIP 374]).
    ///
    /// `tx` is the transaction's effects, extracted from the same PCZT, as for the Signer
    /// ([`Self::sign`]). The Spend Finalizer computes each input's PQ signature digest from
    /// it. Only partial signatures that verify and use the smallest qualifying Bonsai
    /// counters count toward the threshold. Existing scripts use ZIP 273 verification
    /// alone, which accepts any qualifying counter.
    ///
    /// Each input that has no `input_script` yet must carry its `body`, spend a single-key
    /// or threshold coin (`1 <= n <= 200`, `1 <= k <= min(n, 20)`), and have a valid
    /// signature from as many of its keys as the body requires. For a single-key coin the
    /// `input_script` pushes the signature, then the committed script. For a threshold coin
    /// it holds one argument per key in reverse key order: a valid signature for the `k`
    /// lowest signed positions, and `OP_0` for every other position, then the committed
    /// script. Before writing `input_script`, this verifies that the input satisfies ZIP 273
    /// ("Spending a PQ output").
    ///
    /// This then clears `body`, `partial_signatures`, and `key_origins`, which the
    /// `input_script` no longer needs, while keeping `sequence`, `required_time_lock_time`,
    /// `required_height_lock_time`, `coin`, and `proprietary` intact. An existing
    /// `input_script` is verified against ZIP 273 before keeping it and clearing metadata,
    /// so an invalid merged script cannot discard valid partial signatures.
    ///
    /// Returns an error, and changes nothing, if `tx` does not have this section's effects,
    /// it violates a transaction-local v7 rule, a digest cannot be computed, or an input lacks its `body`, spends a coin that is
    /// neither single-key nor a threshold, has too few valid signatures, or has an existing
    /// or assembled `input_script` that fails ZIP 273 spend verification.
    ///
    /// To finalize an input whose body has a custom form (neither single-key nor
    /// threshold), call [`Self::finalize_input_with_script`] before calling this method.
    ///
    /// When the inputs share one authorization ([`Self::sighash_variant`]), only the first
    /// input is assembled as above, over the shared digest, and its script must also run a
    /// signature check with a non-empty signature. Every later input gets an explicitly
    /// empty `input_script`. The first input's script is verified once, for all of them.
    /// A section that breaks a shared authorization condition, such as inputs that
    /// disagree on the marker or a later input with a signature or a non-empty script,
    /// returns [`SpendFinalizerError::SharedSection`].
    ///
    /// [ZIP 374]: https://zips.z.cash/zip-0374
    pub fn finalize_spends<A>(&mut self, tx: &TransactionData<A>) -> Result<(), SpendFinalizerError>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        let variant = self.check_finalization_effects(tx)?;
        let coins = self.coins();
        let sighashes = V7SignatureHashes::new(tx, &coins).map_err(SpendFinalizerError::Sighash)?;
        let shared = variant == PqSighashVariant::Shared;
        let mut input_scripts = Vec::with_capacity(self.inputs.len());
        for (index, input) in self.inputs.iter().enumerate() {
            // The section check has refused a later input with a signature or a
            // non-empty script.
            if shared && index > 0 {
                input_scripts.push(Some(Script::default()));
                continue;
            }
            let digest = *sighashes
                .pq_signature_hash(index)
                .map_err(SpendFinalizerError::Sighash)?
                .as_ref();
            let checker = CallbackTransactionSignatureChecker {
                sighash: &|_, _| Some(digest),
                lock_time: i64::from(tx.lock_time()),
                is_final: input.effective_sequence() == u32::MAX,
            };
            if let Some(existing) = &input.input_script {
                if !script_spends(&input.coin, existing, &checker, shared) {
                    return Err(SpendFinalizerError::InvalidInputScript(index));
                }
                input_scripts.push(None);
                continue;
            }
            let body = input
                .body
                .as_deref()
                .ok_or(SpendFinalizerError::MissingBody(index))?;
            // A coin whose pair no rules define has no standard body. Parsing and the
            // builder already refuse one.
            let parameters = input
                .coin
                .parameters()
                .ok_or(SpendFinalizerError::UnsupportedBody(index))?;
            if input.single_key_public_key().is_none()
                && super::standard_threshold(parameters, body).is_none()
            {
                return Err(SpendFinalizerError::UnsupportedBody(index));
            }
            let valid: BTreeMap<Vec<u8>, Vec<u8>> = input
                .partial_signatures
                .iter()
                .filter(|(public_key, signature)| {
                    PqSigningRequest::new(index, parameters, public_key.to_vec(), digest)
                        .check(signature)
                        .is_ok()
                })
                .map(|(public_key, signature)| (public_key.clone(), signature.clone()))
                .collect();
            let input_script = input
                .input_script_from(&valid)
                .ok_or(SpendFinalizerError::MissingSignature(index))?;
            // ZIP 374: a Spend Finalizer MUST NOT set `input_script` unless the input
            // satisfies every rule of ZIP 273, "Spending a PQ output".
            if !script_spends(&input.coin, &input_script, &checker, shared) {
                return Err(SpendFinalizerError::InvalidInputScript(index));
            }
            input_scripts.push(Some(input_script));
        }
        for (input, input_script) in self.inputs.iter_mut().zip(input_scripts) {
            if let Some(input_script) = input_script {
                input.input_script = Some(input_script);
            }
            input.body = None;
            input.partial_signatures.clear();
            input.key_origins.clear();
        }
        Ok(())
    }

    /// Finalizes a custom PQ input with a caller-assembled script ([ZIP 374]).
    /// For a single-key or standard sorted threshold body, use [`Self::finalize_spends`]
    /// to assemble the script from the input’s verified partial signatures.
    ///
    /// Verifies that `tx` has this section's effects, passes the transaction-local v7 rules, and that `input_script` satisfies
    /// every rule of ZIP 273 ("Spending a PQ output") against the input's coin and v7
    /// signature digest before setting `input_script` and clearing `body`,
    /// `partial_signatures`, and `key_origins`. Returns an error and changes nothing
    /// otherwise.
    ///
    /// When the inputs share one authorization, only the first input takes a script, which
    /// must also run a signature check with a non-empty signature; a later input returns
    /// [`SpendFinalizerError::SharedSection`] with [`ParseError::SharedLaterInput`], since
    /// [`Self::finalize_spends`] gives it its empty script.
    ///
    /// [ZIP 374]: https://zips.z.cash/zip-0374
    pub fn finalize_input_with_script<A>(
        &mut self,
        tx: &TransactionData<A>,
        index: usize,
        input_script: Script,
    ) -> Result<(), SpendFinalizerError>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        let variant = self.check_finalization_effects(tx)?;
        let input = self
            .inputs
            .get(index)
            .ok_or(SpendFinalizerError::InvalidIndex(index))?;
        let shared = variant == PqSighashVariant::Shared;
        if shared && index > 0 {
            return Err(SpendFinalizerError::SharedSection(
                ParseError::SharedLaterInput(index),
            ));
        }
        let coins = self.coins();
        let sighashes = V7SignatureHashes::new(tx, &coins).map_err(SpendFinalizerError::Sighash)?;
        let digest = *sighashes
            .pq_signature_hash(index)
            .map_err(SpendFinalizerError::Sighash)?
            .as_ref();
        let checker = CallbackTransactionSignatureChecker {
            sighash: &|_, _| Some(digest),
            lock_time: i64::from(tx.lock_time()),
            is_final: input.effective_sequence() == u32::MAX,
        };
        if !script_spends(&input.coin, &input_script, &checker, shared) {
            return Err(SpendFinalizerError::InvalidInputScript(index));
        }
        // The script reveals the committed body even when the separate PCZT field was redacted.
        let spend = zcash_script::pq::SpendingInput::scan(&input_script.0.0)
            .map_err(|_| SpendFinalizerError::InvalidInputScript(index))?;
        let parameters = input
            .coin
            .parameters()
            .ok_or(SpendFinalizerError::UnsupportedBody(index))?;
        if super::single_key_public_key_of(parameters, spend.body()).is_some()
            || super::standard_threshold(parameters, spend.body()).is_some()
        {
            return Err(SpendFinalizerError::StandardBody(index));
        }
        let input = &mut self.inputs[index];
        input.input_script = Some(input_script);
        input.body = None;
        input.partial_signatures.clear();
        input.key_origins.clear();
        Ok(())
    }
}

/// Errors that can occur while finalizing the PQ inputs of a PCZT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpendFinalizerError {
    /// The transaction's PQ inputs and outputs do not have this PCZT section's effects.
    EffectsMismatch,
    /// The transaction violates a transaction-local v7 rule.
    TransactionRule(TransactionRuleError),
    /// A signature digest could not be computed. The transaction is not v7, or its
    /// transparent previous outputs do not match its inputs.
    Sighash(SighashError),
    /// There is no PQ input at this index.
    InvalidIndex(usize),
    /// The input at this index has neither an `input_script` nor a `body`.
    MissingBody(usize),
    /// The input at this index has no `input_script`, and fewer of its keys have a valid
    /// signature than its body requires.
    MissingSignature(usize),
    /// The input at this index spends a coin that is neither single-key nor a threshold.
    UnsupportedBody(usize),
    /// The caller supplied a script for a body that requires standard assembly.
    StandardBody(usize),
    /// The existing, assembled, or supplied `input_script` for this input does not satisfy
    /// ZIP 273, or, for the first input of a shared authorization, runs no signature check
    /// with a non-empty signature.
    InvalidInputScript(usize),
    /// The section breaks a condition of shared authorization that it decides: its inputs
    /// disagree on the marker, or it shares and an input after the first carries a
    /// signature or a non-empty script or was given a script to finalize with
    /// ([`ParseError::SharedLaterInput`]). Only the first input of a shared section is
    /// signed; every later one gets an empty script.
    SharedSection(ParseError),
}

impl fmt::Display for SpendFinalizerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EffectsMismatch => {
                f.write_str("the transaction's PQ inputs and outputs do not match the PCZT's")
            }
            Self::TransactionRule(e) => e.fmt(f),
            Self::Sighash(e) => write!(f, "cannot compute a PQ signature digest: {e}"),
            Self::InvalidIndex(index) => write!(f, "no PQ input at index {index}"),
            Self::MissingBody(index) => {
                write!(f, "PQ input {index} has neither an input_script nor a body")
            }
            Self::MissingSignature(index) => {
                write!(
                    f,
                    "PQ input {index} has fewer valid signatures than it requires"
                )
            }
            Self::UnsupportedBody(index) => write!(
                f,
                "PQ input {index} spends a coin that is neither single-key nor a threshold"
            ),
            Self::StandardBody(index) => {
                write!(f, "PQ input {index} requires standard script assembly")
            }
            Self::InvalidInputScript(index) => write!(
                f,
                "the input_script for PQ input {index} does not satisfy ZIP 273"
            ),
            Self::SharedSection(e) => e.fmt(f),
        }
    }
}

impl core::error::Error for SpendFinalizerError {}
