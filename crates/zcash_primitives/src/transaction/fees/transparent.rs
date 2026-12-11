//! Types related to computation of fees and change related to the transparent components
//! of a transaction.

use core::convert::Infallible;

use transparent::{
    address::Script,
    bundle::{OutPoint, TxOut},
};
use zcash_protocol::value::Zatoshis;
use zcash_script::{script, solver};

#[cfg(feature = "transparent-inputs")]
use transparent::builder::{SpendInfo, TransparentInputInfo, p2sh_input_serialized_len};

/// The size of a transparent input, or the outpoint corresponding to the input
/// if the size of the script required to spend that input is unknown.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InputSize {
    /// The txin size is known.
    Known(usize),
    /// The size of the script required to spend this input (and therefore the txin size)
    /// is unknown.
    Unknown(OutPoint),
}

impl InputSize {
    /// An `InputSize` corresponding to the upper bound on the size of a P2PKH input used by ZIP 317.
    pub const STANDARD_P2PKH: InputSize =
        InputSize::Known(149 + crate::transaction::v7::SIGHASH_INFO_V0.len());
}

/// Upper bound used by wallet proposals and builders for a known P2SH redeem script.
/// The transaction version may still be undecided, so include the v7 sighash record.
#[cfg(feature = "transparent-inputs")]
pub fn p2sh_input_fee_size(redeem_script: &script::FromChain) -> Option<usize> {
    p2sh_input_serialized_len(redeem_script)
        .map(|size| size + crate::transaction::v7::SIGHASH_INFO_V0.len())
}

/// This trait provides a minimized view of a transparent input suitable for use in
/// fee and change computation.
pub trait InputView: core::fmt::Debug {
    /// The outpoint to which the input refers.
    fn outpoint(&self) -> &OutPoint;

    /// The previous output being spent.
    fn coin(&self) -> &TxOut;

    /// The size of this transparent input in a transaction, as used in [ZIP 317].
    ///
    /// [ZIP 317]: https://zips.z.cash/zip-0317#rationale-for-the-chosen-parameters
    fn serialized_size(&self) -> InputSize {
        match script::PubKey::parse(&self.coin().script_pubkey().0)
            .ok()
            .as_ref()
            .and_then(solver::standard)
        {
            Some(solver::ScriptKind::PubKeyHash { .. }) => InputSize::STANDARD_P2PKH,
            _ => InputSize::Unknown(self.outpoint().clone()),
        }
    }
}

#[cfg(feature = "transparent-inputs")]
impl InputView for TransparentInputInfo {
    fn outpoint(&self) -> &OutPoint {
        self.outpoint()
    }

    fn coin(&self) -> &TxOut {
        self.coin()
    }

    fn serialized_size(&self) -> InputSize {
        // Proposals and builders use the same upper bound for an unsigned P2PKH
        // input, including the v7 sighash record even before the version is known.
        match self.spend_info() {
            SpendInfo::P2pkh { .. } => InputSize::STANDARD_P2PKH,
            SpendInfo::P2sh { redeem_script } => p2sh_input_fee_size(redeem_script).map_or(
                InputSize::Unknown(self.outpoint().clone()),
                InputSize::Known,
            ),
        }
    }
}

impl InputView for Infallible {
    fn outpoint(&self) -> &OutPoint {
        unreachable!()
    }
    fn coin(&self) -> &TxOut {
        unreachable!()
    }
}

/// This trait provides a minimized view of a transparent output suitable for use in
/// fee and change computation.
pub trait OutputView: core::fmt::Debug {
    /// Returns the value of the output being created.
    fn value(&self) -> Zatoshis;

    /// Returns the script corresponding to the newly created output.
    fn script_pubkey(&self) -> &Script;

    /// Returns the serialized size of the txout.
    fn serialized_size(&self) -> usize {
        // The serialized size of a transparent `TxOut` is the serialized size of an amount
        // plus the serialized size of the script pubkey.
        8 + self.script_pubkey().serialized_size()
    }
}

impl OutputView for TxOut {
    fn value(&self) -> Zatoshis {
        self.value()
    }

    fn script_pubkey(&self) -> &Script {
        self.script_pubkey()
    }
}
