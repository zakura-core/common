use alloc::vec::Vec;
use core::fmt;

impl super::Bundle {
    /// Writes the `scriptSig` of each input. This is the Spend Finalizer role.
    ///
    /// Each input that has no `scriptSig` yet must spend a single-key or threshold coin and
    /// have a signature from as many of its keys as the body requires. For a single-key
    /// coin the `scriptSig` pushes the signature, then the committed script. For a
    /// threshold coin it holds one argument per key in reverse key order: a signature for
    /// exactly as many keys as the threshold requires, taken in key order, and an empty
    /// item for every other key, then the committed script. One signature more than the
    /// threshold would make the count exceed it and fail the spend.
    ///
    /// This then clears the signatures and key origins, which the `scriptSig` no longer
    /// needs. The coin stays, so that a Transaction Extractor can verify the spend.
    ///
    /// This does not verify the signatures. A Signer checks each one it adds or finds,
    /// and [`PreparedPqInputs::verify`] checks the extracted transaction.
    ///
    /// Returns an error, and changes nothing, if an input has too few signatures or spends
    /// a coin that is neither single-key nor a threshold.
    ///
    /// [`PreparedPqInputs::verify`]: crate::transaction::pq::PreparedPqInputs::verify
    pub fn finalize_spends(&mut self) -> Result<(), SpendFinalizerError> {
        let mut script_sigs = Vec::with_capacity(self.inputs.len());
        for (index, input) in self.inputs.iter().enumerate() {
            if input.script_sig.is_some() {
                script_sigs.push(None);
                continue;
            }
            if input.signing_keys().is_none() {
                return Err(SpendFinalizerError::UnsupportedBody(index));
            }
            let script_sig = input
                .script_sig_from(&input.partial_signatures)
                .ok_or(SpendFinalizerError::MissingSignature(index))?;
            script_sigs.push(Some(script_sig));
        }
        for (input, script_sig) in self.inputs.iter_mut().zip(script_sigs) {
            if let Some(script_sig) = script_sig {
                input.script_sig = Some(script_sig);
            }
            input.partial_signatures.clear();
            input.key_origins.clear();
        }
        Ok(())
    }
}

/// Errors that can occur while finalizing the PQ inputs of a PCZT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpendFinalizerError {
    /// The input at this index has no `scriptSig`, and fewer of its keys have a signature
    /// than its body requires.
    MissingSignature(usize),
    /// The input at this index spends a coin that is neither single-key nor a threshold.
    UnsupportedBody(usize),
}

impl fmt::Display for SpendFinalizerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingSignature(index) => {
                write!(f, "PQ input {index} has fewer signatures than it requires")
            }
            Self::UnsupportedBody(index) => write!(
                f,
                "PQ input {index} spends a coin that is neither single-key nor a threshold"
            ),
        }
    }
}

impl core::error::Error for SpendFinalizerError {}
