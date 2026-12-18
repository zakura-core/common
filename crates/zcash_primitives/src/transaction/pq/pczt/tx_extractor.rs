use alloc::vec::Vec;
use core::fmt;

use transparent::bundle::{Authorization, Authorized};

use crate::transaction::v7::{PqParts, PqSighashVariant, PqTxIn};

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
    /// transaction then has no PQ parts, and [`TxExtractorError::SharedSection`] if the
    /// section breaks a condition of shared authorization that it decides, such as inputs
    /// that disagree on the marker, since its signing variant is then unknown.
    pub fn extract_effects<A: Authorization<ScriptSig = ()>>(
        &self,
    ) -> Result<Option<PqParts<A>>, TxExtractorError> {
        let variant = self
            .check_shared_section()
            .map_err(TxExtractorError::SharedSection)?;
        self.to_tx_data(variant, |_| Ok(()))
    }

    /// Extracts the authorized [`PqParts`] from this PCZT section. This is used by the
    /// Transaction Extractor role.
    ///
    /// Returns `None` if the section has neither inputs nor outputs, and an error if an
    /// input has no `input_script` or the section breaks a condition of shared
    /// authorization that it decides ([`TxExtractorError::SharedSection`]), such as inputs
    /// that disagree on the marker or a later input of a shared section with a non-empty
    /// script.
    ///
    /// When the inputs share one authorization, the parts select the shared variant, so
    /// the transaction's authorizing digest covers each input's `sighashInfo` of `01 01`
    /// and the later inputs' empty scripts, which the Spend Finalizer wrote.
    ///
    /// This checks only the conditions of shared authorization that the section decides.
    /// The consensus branch and the legacy transparent inputs lie outside it, so a caller
    /// extracting a shared section must also run [`Self::check_shared_authorization`]
    /// with the PCZT's `Global.consensus_branch_id` and its number of legacy inputs; the
    /// transaction rules refuse the transaction otherwise.
    ///
    /// This does not verify the spends. A section received from elsewhere only claims
    /// its coins and signatures, so verify the extracted transaction with
    /// [`PreparedPqInputs::verify`] against the outputs at the inputs' outpoints.
    ///
    /// [`PreparedPqInputs::verify`]: crate::transaction::pq::PreparedPqInputs::verify
    pub fn extract(&self) -> Result<Option<PqParts<Authorized>>, TxExtractorError> {
        let variant = self
            .check_shared_section()
            .map_err(TxExtractorError::SharedSection)?;
        self.to_tx_data(variant, |(index, input)| {
            input
                .input_script
                .clone()
                .ok_or(TxExtractorError::MissingInputScript(index))
        })
    }

    fn to_tx_data<A: Authorization, E>(
        &self,
        variant: PqSighashVariant,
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
        let parts = PqParts::from_parts(inputs, outputs).with_sighash_variant(variant);
        Ok((!parts.is_empty()).then_some(parts))
    }
}

/// Errors that can occur while extracting [`PqParts`] from a PCZT section.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TxExtractorError {
    /// The input at this index has no `input_script`. Run the Spend Finalizer first.
    MissingInputScript(usize),
    /// The section breaks a condition of shared authorization that it decides: its inputs
    /// disagree on the marker, or it shares and a later input carries a signature or a
    /// non-empty script.
    SharedSection(super::ParseError),
}

impl fmt::Display for TxExtractorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingInputScript(index) => {
                write!(f, "PQ input {index} has no input_script")
            }
            Self::SharedSection(e) => e.fmt(f),
        }
    }
}

impl core::error::Error for TxExtractorError {}
