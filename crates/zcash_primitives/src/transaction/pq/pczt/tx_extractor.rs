use alloc::vec::Vec;
use core::fmt;

use transparent::bundle::{Authorization, Authorized};

use crate::transaction::v7::{PqParts, PqTxIn};

impl super::Bundle {
    /// Extracts the effects of this PCZT section as [`PqParts`] without `input_script`s.
    ///
    /// The parts select the section's signing variant ([`Self::sighash_variant`]), which
    /// every PQ signature digest commits to.
    ///
    /// A Signer uses this to build the transaction whose digests it signs. `A` is the
    /// authorization of the transaction's transparent bundle, such as
    /// [`transparent::bundle::EffectsOnly`], since the PQ inputs belong to that bundle.
    ///
    /// Returns `None` if the section has neither inputs nor outputs, since a v7
    /// transaction then has no PQ parts.
    pub fn extract_effects<A: Authorization<ScriptSig = ()>>(&self) -> Option<PqParts<A>> {
        self.to_tx_data(|_| Ok::<_, TxExtractorError>(()))
            .expect("effects need no input_script")
    }

    /// Extracts the authorized [`PqParts`] from this PCZT section. This is used by the
    /// Transaction Extractor role.
    ///
    /// Returns `None` if the section has neither inputs nor outputs, and an error if an
    /// input has no `input_script`.
    ///
    /// When the inputs share one authorization, the parts select the shared variant, so
    /// the transaction's authorizing digest covers each input's `sighashInfo` of `01 01`
    /// and the later inputs' empty scripts, which the Spend Finalizer wrote.
    ///
    /// This does not verify the spends. A section received from elsewhere only claims
    /// its coins and signatures, so verify the extracted transaction with
    /// [`PreparedPqInputs::verify`] against the outputs at the inputs' outpoints.
    ///
    /// [`PreparedPqInputs::verify`]: crate::transaction::pq::PreparedPqInputs::verify
    pub fn extract(&self) -> Result<Option<PqParts<Authorized>>, TxExtractorError> {
        self.to_tx_data(|(index, input)| {
            input
                .input_script
                .clone()
                .ok_or(TxExtractorError::MissingInputScript(index))
        })
    }

    fn to_tx_data<A: Authorization, E>(
        &self,
        input_script: impl Fn((usize, &super::Input)) -> Result<A::ScriptSig, E>,
    ) -> Result<Option<PqParts<A>>, E> {
        let inputs = self
            .inputs
            .iter()
            .enumerate()
            .map(|(index, input)| {
                Ok(PqTxIn::from_parts(
                    input.outpoint(),
                    input_script((index, input))?,
                    input.effective_sequence(),
                ))
            })
            .collect::<Result<Vec<_>, E>>()?;
        let outputs = self
            .outputs
            .iter()
            .map(|output| output.txout)
            .collect::<Vec<_>>();
        let parts =
            PqParts::from_parts(inputs, outputs).with_sighash_variant(self.sighash_variant());
        Ok((!parts.is_empty()).then_some(parts))
    }
}

/// Errors that can occur while extracting [`PqParts`] from a PCZT section.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TxExtractorError {
    /// The input at this index has no `input_script`. Run the Spend Finalizer first.
    MissingInputScript(usize),
}

impl fmt::Display for TxExtractorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingInputScript(index) => {
                write!(f, "PQ input {index} has no input_script")
            }
        }
    }
}

impl core::error::Error for TxExtractorError {}
