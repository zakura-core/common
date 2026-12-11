//! PCZT support for post-quantum transparent inputs and outputs.
//!
//! A v7 transaction carries its post-quantum (PQ) inputs and outputs in its transparent
//! bundle, as two lists after the legacy ones
//! ([`PqParts`](crate::transaction::v7::PqParts)). This is the PCZT section for those
//! lists, alongside the transparent, Sapling, Orchard and Ironwood sections of the PCZT format. The
//! transparent section, in `zakura-transparent`, cannot hold them, because their coins
//! ([`PqTxOut`]) are defined here. The section holds what each PCZT role needs:
//!
//! - the Constructor (`Builder::build_for_pczt`) adds each input with the PQ coin it
//!   spends and the script that coin commits to, and each output;
//! - an Updater adds the [`KeyOrigin`] that lets a signer find its key;
//! - a Signer computes each input's PQ signature digest from the transaction's effects
//!   and asks a signer callback for a signature. [`Bundle::prepare_signing`] lets a
//!   wallet review the validated section, and the [`PaymentSummary`] of what the
//!   transaction pays, before signing;
//! - the Combiner ([`Bundle::merge`]) merges the signatures of several signers;
//! - the Spend Finalizer ([`Bundle::finalize_spends`]) writes each input's `scriptSig`;
//! - the Transaction Extractor ([`Bundle::extract`]) gives the authorized PQ parts.
//!
//! A PQ signature digest is a digest in the transparent bundle. Its context begins with a
//! tag that keeps it apart from a legacy input's digest, and ends with the input's index
//! among the PQ inputs (see [`V7SignatureHashes::pq_signature_hash`]). Every v7 signature
//! digest, legacy transparent and shielded ones included, commits to the transaction
//! identifier, to the amounts and script public keys of the coins every legacy
//! transparent input spends, and to every PQ coin the PQ inputs spend. The transparent
//! section carries the former. This section carries the latter: each input's PQ coin
//! (value, format, scheme and commitment), which [`Bundle::coins`] lists for
//! [`V7SignatureHashes::new`], so a signer of any kind computes its digest itself instead
//! of trusting one.
//!
//! [`V7SignatureHashes::new`]: crate::transaction::sighash::V7SignatureHashes::new
//! [`V7SignatureHashes::pq_signature_hash`]: crate::transaction::sighash::V7SignatureHashes::pq_signature_hash

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use transparent::{address::Script, bundle::OutPoint};
use zcash_protocol::TxId;

use crate::transaction::v7::PqTxOut;

mod combiner;
mod parse;
mod signer;
mod spend_finalizer;
mod summary;
mod tx_extractor;

pub use parse::ParseError;
pub use signer::{PreparedSigner, SignerError};
pub use spend_finalizer::SpendFinalizerError;
pub use summary::{PaymentOutput, PaymentOutputKind, PaymentSummary};
pub use tx_extractor::TxExtractorError;

/// The PCZT section of a transaction's post-quantum transparent inputs and outputs.
///
/// This struct represents the PQ inputs and outputs of a partially created transaction.
/// A fully created transaction has [`PqParts`](crate::transaction::v7::PqParts) in its
/// transparent bundle instead.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bundle {
    /// The PQ inputs, in the order of the transaction's PQ input list. An input's index
    /// here is its index among the PQ inputs, which its signature digest commits to.
    ///
    /// The Constructor adds them. An Updater, Signer, Combiner or Spend Finalizer
    /// changes them.
    pub(crate) inputs: Vec<Input>,

    /// The PQ outputs, in the order of the transaction's PQ output list.
    ///
    /// The Constructor adds them. An Updater or Combiner changes them.
    pub(crate) outputs: Vec<Output>,
}

impl Bundle {
    /// The PQ inputs, in the order of the transaction's PQ input list.
    pub fn inputs(&self) -> &[Input] {
        &self.inputs
    }

    /// The PQ inputs, for an Updater to change.
    pub fn inputs_mut(&mut self) -> &mut [Input] {
        &mut self.inputs
    }

    /// The PQ outputs, in the order of the transaction's PQ output list.
    pub fn outputs(&self) -> &[Output] {
        &self.outputs
    }

    /// The PQ outputs, for an Updater to change.
    pub fn outputs_mut(&mut self) -> &mut [Output] {
        &mut self.outputs
    }

    /// The PQ coins that the inputs spend, in input order.
    ///
    /// Every v7 signature digest of the transaction commits to all of them. A signer
    /// passes them to [`V7SignatureHashes::new`]. A verifier passes them to
    /// [`TransactionData::prepare_pq_inputs`], then verifies each input with
    /// [`PreparedPqInputs::verify`]. In a section received from elsewhere they are only
    /// claims, so resolve each against the output at its outpoint first.
    ///
    /// [`V7SignatureHashes::new`]: crate::transaction::sighash::V7SignatureHashes::new
    /// [`TransactionData::prepare_pq_inputs`]: crate::transaction::TransactionData::prepare_pq_inputs
    /// [`PreparedPqInputs::verify`]: crate::transaction::pq::PreparedPqInputs::verify
    pub fn coins(&self) -> Vec<PqTxOut> {
        self.inputs.iter().map(|input| input.coin).collect()
    }
}

/// A PQ input of a partially created transaction.
///
/// A fully created transaction has a [`PqTxIn`](crate::transaction::v7::PqTxIn) instead.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    /// The ID of the transaction that created the PQ coin this input spends.
    pub(crate) prevout_txid: TxId,

    /// The index of the PQ coin within its transaction's outpoint space. PQ output `j` of
    /// a transaction with `n` legacy transparent outputs has index `n + j`.
    pub(crate) prevout_index: u32,

    /// The input's sequence number.
    ///
    /// - The Constructor may set this. `Builder::build_for_pczt` omits it.
    /// - If it is omitted, the sequence number is the final one (`0xffffffff`).
    pub(crate) sequence: Option<u32>,

    /// The PQ coin this input spends: its value, format, scheme and commitment.
    ///
    /// - The Constructor sets this.
    /// - Every PQ signature digest commits to the coin of every PQ input, so a Signer
    ///   needs all of them to compute any one digest.
    pub(crate) coin: PqTxOut,

    /// The script that the coin commits to, which the spend reveals.
    ///
    /// - The Constructor sets this.
    /// - Its format 0 commitment ([`transparent::pq::output::commitment_to`]) is the coin's
    ///   commitment; parsing checks this.
    /// - For a single-key coin this is `push(public key) ‖ OP_CHECKPQSIG`, so it names
    ///   the key that must sign.
    pub(crate) body: Vec<u8>,

    /// Where the signing key comes from.
    ///
    /// - The Constructor or an Updater sets this.
    /// - A Signer derives its key from it. The origin is the host's claim, so the Signer
    ///   MUST check that [`Self::body`] is the single-key script of the derived key.
    pub(crate) key_origin: Option<KeyOrigin>,

    /// The bare signature for this input: exactly the parameter set's signature length,
    /// without a hash-type byte.
    ///
    /// - A Signer sets this.
    /// - The Spend Finalizer writes the `scriptSig` and clears
    ///   this.
    pub(crate) signature: Option<Vec<u8>>,

    /// The input's `scriptSig`: the spend's arguments followed by the committed script.
    ///
    /// - The Spend Finalizer sets this.
    /// - The Transaction Extractor requires it.
    pub(crate) script_sig: Option<Script>,

    /// Proprietary fields related to the PQ coin being spent.
    pub(crate) proprietary: BTreeMap<String, Vec<u8>>,
}

impl Input {
    /// The ID of the transaction that created the PQ coin this input spends.
    pub fn prevout_txid(&self) -> &TxId {
        &self.prevout_txid
    }

    /// The index of the PQ coin within its transaction's outpoint space.
    pub fn prevout_index(&self) -> u32 {
        self.prevout_index
    }

    /// The PQ coin's outpoint.
    pub(crate) fn outpoint(&self) -> OutPoint {
        OutPoint::new(*self.prevout_txid.as_ref(), self.prevout_index)
    }

    /// The input's sequence number, or `None` for the final one.
    pub fn sequence(&self) -> Option<u32> {
        self.sequence
    }

    /// The sequence number that the transaction carries and every PQ signature digest
    /// commits to: [`Self::sequence`], or the final one (`0xffffffff`) if that is omitted.
    pub(crate) fn effective_sequence(&self) -> u32 {
        self.sequence.unwrap_or(u32::MAX)
    }

    /// The PQ coin this input spends.
    pub fn coin(&self) -> &PqTxOut {
        &self.coin
    }

    /// The script that the coin commits to.
    pub fn body(&self) -> &[u8] {
        &self.body
    }

    /// Where the signing key comes from, if an Updater recorded it.
    pub fn key_origin(&self) -> Option<&KeyOrigin> {
        self.key_origin.as_ref()
    }

    /// The bare signature, if a Signer added one and the Spend Finalizer has not yet
    /// used it.
    pub fn signature(&self) -> Option<&[u8]> {
        self.signature.as_deref()
    }

    /// The input's `scriptSig`, if the Spend Finalizer wrote it.
    pub fn script_sig(&self) -> Option<&Script> {
        self.script_sig.as_ref()
    }

    /// Proprietary fields related to the PQ coin being spent.
    pub fn proprietary(&self) -> &BTreeMap<String, Vec<u8>> {
        &self.proprietary
    }

    /// The public key that [`Self::body`] names, if it is the single-key script of a key
    /// under the coin's parameter set.
    pub fn single_key_public_key(&self) -> Option<&[u8]> {
        let public_key = self.body.get(1..self.body.len().checked_sub(1)?)?;
        let body = transparent::pq::single_key::body(self.coin.parameters(), public_key).ok()?;
        (body.0 == self.body).then_some(public_key)
    }

    /// Records where the signing key comes from. This is an Updater operation.
    ///
    /// Returns [`ParseError::InvalidKeyOrigin`], and keeps the current origin, if the
    /// origin's account or key index is 2^31 or more. [`Self::parse`] refuses such an
    /// origin too.
    pub fn set_key_origin(&mut self, key_origin: KeyOrigin) -> Result<(), ParseError> {
        parse::check_key_origin(Some(&key_origin))?;
        self.key_origin = Some(key_origin);
        Ok(())
    }

    /// Stores a proprietary value. This is an Updater operation.
    pub fn set_proprietary(&mut self, key: String, value: Vec<u8>) {
        self.proprietary.insert(key, value);
    }

    /// The `scriptSig` that the Spend Finalizer writes from `signature`: the signature
    /// followed by the committed script.
    fn single_key_script_sig(&self, signature: &[u8]) -> Script {
        super::single_key_script_sig(signature, &self.body)
    }

    /// Returns `false` if the input has both a signature and a `scriptSig`, and the
    /// `scriptSig` is not the one that the Spend Finalizer writes from that signature.
    ///
    /// The Spend Finalizer keeps an existing `scriptSig` and drops the signature, so
    /// parsing and merging keep the two in agreement. Otherwise an unrelated `scriptSig`
    /// would replace a valid signature.
    pub(crate) fn script_sig_agrees_with_signature(&self) -> bool {
        match (&self.signature, &self.script_sig) {
            (Some(signature), Some(script_sig)) => {
                self.single_key_public_key().is_some()
                    && *script_sig == self.single_key_script_sig(signature)
            }
            _ => true,
        }
    }
}

/// A PQ output of a partially created transaction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Output {
    /// The output: its value, format, scheme and commitment.
    pub(crate) txout: PqTxOut,

    /// Where the key of a wallet-controlled output comes from, such as change.
    ///
    /// - The Constructor or an Updater sets this.
    /// - The origin is the host's claim. A Signer MUST recompute the output's commitment
    ///   from the key that it derives at this origin before it treats the output as its
    ///   own ([`Output::is_single_key_output_of`]). A host can keep the label and replace
    ///   the commitment with its own.
    pub(crate) key_origin: Option<KeyOrigin>,

    /// Proprietary fields related to the PQ coin being created.
    pub(crate) proprietary: BTreeMap<String, Vec<u8>>,
}

impl Output {
    /// The output: its value, format, scheme and commitment.
    pub fn txout(&self) -> &PqTxOut {
        &self.txout
    }

    /// Where the key of a wallet-controlled output comes from, if an Updater recorded it.
    pub fn key_origin(&self) -> Option<&KeyOrigin> {
        self.key_origin.as_ref()
    }

    /// Proprietary fields related to the PQ coin being created.
    pub fn proprietary(&self) -> &BTreeMap<String, Vec<u8>> {
        &self.proprietary
    }

    /// Returns `true` if the output commits to the single-key script of `public_key`
    /// under the output's parameter set.
    ///
    /// A Signer calls this with the key that it derives at [`Self::key_origin`] before it
    /// treats the output as its change.
    pub fn is_single_key_output_of(&self, public_key: &[u8]) -> bool {
        transparent::pq::single_key::commitment(self.txout.parameters(), public_key)
            .is_ok_and(|commitment| commitment == *self.txout.commitment())
    }

    /// Records where the output's key comes from. This is an Updater operation.
    ///
    /// Returns [`ParseError::InvalidKeyOrigin`], and keeps the current origin, if the
    /// origin's account or key index is 2^31 or more. [`Self::parse`] refuses such an
    /// origin too.
    pub fn set_key_origin(&mut self, key_origin: KeyOrigin) -> Result<(), ParseError> {
        parse::check_key_origin(Some(&key_origin))?;
        self.key_origin = Some(key_origin);
        Ok(())
    }

    /// Stores a proprietary value. This is an Updater operation.
    pub fn set_proprietary(&mut self, key: String, value: Vec<u8>) {
        self.proprietary.insert(key, value);
    }
}

/// Where a PQ key comes from: enough for a signer that holds the wallet's seed to derive
/// the key, without trusting the host to name it.
///
/// The network is not part of the origin. A signer knows its own network.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyOrigin {
    seed_fingerprint: [u8; 32],
    account: u32,
    scope: u8,
    key_index: u32,
    profile: u8,
    derivation_version: u8,
}

impl KeyOrigin {
    /// Constructs a key origin.
    ///
    /// A section holds only a key origin whose account and key index are below 2^31:
    /// [`Input::set_key_origin`], [`Output::set_key_origin`] and the parsers refuse any
    /// other.
    pub fn new(
        seed_fingerprint: [u8; 32],
        account: u32,
        scope: u8,
        key_index: u32,
        profile: u8,
        derivation_version: u8,
    ) -> Self {
        Self {
            seed_fingerprint,
            account,
            scope,
            key_index,
            profile,
            derivation_version,
        }
    }

    /// The [ZIP 32 seed fingerprint](https://zips.z.cash/zip-0032#seed-fingerprints) of
    /// the seed the key derives from.
    pub fn seed_fingerprint(&self) -> &[u8; 32] {
        &self.seed_fingerprint
    }

    /// The ZIP 32 account index.
    pub fn account(&self) -> u32 {
        self.account
    }

    /// The key's scope code: the hardened level of the derivation path between the account
    /// and the key index. 0 is the external scope, whose receivers a wallet gives out, and
    /// the only scope defined so far. The level exists so that a later scope gets a
    /// sequence of keys of its own without changing any external key.
    pub fn scope(&self) -> u8 {
        self.scope
    }

    /// The key's index within the account and scope.
    pub fn key_index(&self) -> u32 {
        self.key_index
    }

    /// The key's profile code. For Bonsai this is the key mode byte: 0 for
    /// `KeyMode::Regular`, 1 for `KeyMode::Custody`. One seed gives a different key in each mode.
    pub fn profile(&self) -> u8 {
        self.profile
    }

    /// The version of the derivation that produced the key.
    pub fn derivation_version(&self) -> u8 {
        self.derivation_version
    }
}
