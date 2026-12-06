use alloc::vec::Vec;
use core::fmt;

use transparent::bundle::{Authorization, Authorized};

use crate::transaction::v7::{PqParts, PqTxIn};

impl super::Bundle {
    /// Extracts the effects of this PCZT section as [`PqParts`] without `scriptSig`s.
    ///
    /// A Signer uses this to build the transaction whose digests it signs. `A` is the
    /// authorization of the transaction's transparent bundle, such as
    /// [`transparent::bundle::EffectsOnly`], since the PQ inputs belong to that bundle.
    ///
    /// Returns `None` if the section has neither inputs nor outputs, since a v7
    /// transaction then has no PQ parts.
    pub fn extract_effects<A: Authorization<ScriptSig = ()>>(&self) -> Option<PqParts<A>> {
        self.to_tx_data(|_| Ok::<_, TxExtractorError>(()))
            .expect("effects need no scriptSig")
    }

    /// Extracts the authorized [`PqParts`] from this PCZT section. This is used by the
    /// Transaction Extractor role.
    ///
    /// Returns `None` if the section has neither inputs nor outputs, and an error if an
    /// input has no `scriptSig`.
    ///
    /// This does not verify the spends. A section received from elsewhere only claims
    /// its coins and signatures, so verify the extracted transaction with
    /// [`PreparedPqInputs::verify`] against the outputs at the inputs' outpoints.
    ///
    /// [`PreparedPqInputs::verify`]: crate::transaction::pq::PreparedPqInputs::verify
    pub fn extract(&self) -> Result<Option<PqParts<Authorized>>, TxExtractorError> {
        self.groups().map_err(|_| TxExtractorError::InvalidGroup)?;
        self.to_tx_data(|(index, input)| {
            input
                .script_sig
                .clone()
                .ok_or(TxExtractorError::MissingScriptSig(index))
        })
    }

    fn to_tx_data<A: Authorization, E>(
        &self,
        script_sig: impl Fn((usize, &super::Input)) -> Result<A::ScriptSig, E>,
    ) -> Result<Option<PqParts<A>>, E> {
        let inputs = self
            .inputs
            .iter()
            .enumerate()
            .map(|(index, input)| {
                Ok(PqTxIn::from_parts(
                    input.outpoint(),
                    script_sig((index, input))?,
                    input.effective_sequence(),
                )
                .with_group(input.group_first()))
            })
            .collect::<Result<Vec<_>, E>>()?;
        let outputs = self
            .outputs
            .iter()
            .map(|output| output.txout)
            .collect::<Vec<_>>();
        let parts = PqParts::from_parts(inputs, outputs);
        Ok((!parts.is_empty()).then_some(parts))
    }
}

/// Errors that can occur while extracting [`PqParts`] from a PCZT section.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TxExtractorError {
    /// The authorization partition is inconsistent.
    InvalidGroup,
    /// The input at this index has no `scriptSig`. Run the Spend Finalizer first.
    MissingScriptSig(usize),
}

impl fmt::Display for TxExtractorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidGroup => f.write_str("invalid PQ authorization group"),
            Self::MissingScriptSig(index) => write!(f, "PQ input {index} has no scriptSig"),
        }
    }
}

impl core::error::Error for TxExtractorError {}
