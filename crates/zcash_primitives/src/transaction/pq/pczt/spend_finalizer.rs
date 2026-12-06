use core::fmt;

impl super::Bundle {
    /// Writes the `scriptSig` of each input. This is the Spend Finalizer role.
    ///
    /// A grouped follower carries an empty script. Each other input that
    /// has no `scriptSig` yet must have a signature and spend a
    /// single-key coin. Its `scriptSig` pushes the signature with `SIGHASH_ALL` appended,
    /// then the committed script. This then clears the signature and the key origin,
    /// which the `scriptSig` no longer needs. The coin stays, so that a Transaction
    /// Extractor can verify the spend.
    ///
    /// This does not verify the signatures. A Signer checks each one it adds, and
    /// [`PreparedPqInputs::verify`] checks the extracted transaction.
    ///
    /// Returns an error, and changes nothing, if an input lacks a signature or spends a
    /// coin that is not single-key.
    ///
    /// [`PreparedPqInputs::verify`]: crate::transaction::pq::PreparedPqInputs::verify
    pub fn finalize_spends(&mut self) -> Result<(), SpendFinalizerError> {
        self.groups()
            .map_err(|_| SpendFinalizerError::InvalidGroup)?;
        for (index, input) in self.inputs.iter().enumerate() {
            if input.script_sig.is_some() || input.is_follower(index) {
                continue;
            }
            if input.signature.is_none() {
                return Err(SpendFinalizerError::MissingSignature(index));
            }
            if input.single_key_public_key().is_none() {
                return Err(SpendFinalizerError::UnsupportedBody(index));
            }
        }
        for (index, input) in self.inputs.iter_mut().enumerate() {
            let signature = input.signature.take();
            if input.is_follower(index) {
                input.script_sig = Some(Default::default());
            } else if input.script_sig.is_none() {
                let signature = signature.expect("checked above");
                input.script_sig = Some(input.single_key_script_sig(&signature));
            }
            input.key_origin = None;
        }
        Ok(())
    }
}

/// Errors that can occur while finalizing the PQ inputs of a PCZT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpendFinalizerError {
    /// The authorization partition is inconsistent.
    InvalidGroup,
    /// The input at this index has neither a signature nor a `scriptSig`.
    MissingSignature(usize),
    /// The input at this index does not spend a single-key coin.
    UnsupportedBody(usize),
}

impl fmt::Display for SpendFinalizerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidGroup => f.write_str("invalid PQ authorization group"),
            Self::MissingSignature(index) => write!(f, "PQ input {index} has no signature"),
            Self::UnsupportedBody(index) => {
                write!(f, "PQ input {index} does not spend a single-key coin")
            }
        }
    }
}

impl core::error::Error for SpendFinalizerError {}
