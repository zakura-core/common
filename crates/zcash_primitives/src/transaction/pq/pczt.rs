//! PCZT support for post-quantum transparent inputs and outputs.
//!
//! A v7 transaction carries its post-quantum (PQ) inputs and outputs in its transparent
//! bundle, as two lists after the legacy ones
//! ([`PqParts`](crate::transaction::v7::PqParts)). This is the PCZT section for those
//! lists, alongside the transparent, Sapling, Orchard and Ironwood sections of the PCZT format. The
//! transparent section, in `zakura-transparent`, cannot hold them, because their coins
//! ([`PqTxOut`]) are defined here. The section holds what each PCZT role needs ([ZIP 374]):
//!
//! - the Constructor (`Builder::build_for_pczt`) adds each input with the PQ coin it
//!   spends and the script that coin commits to, and each output;
//! - an Updater adds optional bodies, [`KeyOrigin`]s, lock-time requirements, and user
//!   addresses;
//! - a Redactor can remove bodies and [`KeyOrigin`]s from inputs and outputs for parties
//!   that do not need them;
//! - a Signer computes each input's PQ signature digest from the transaction's effects
//!   and asks a signer callback for a signature. [`Bundle::prepare_signing`] lets a
//!   wallet review the validated section, and the [`PaymentSummary`] of what the
//!   transaction pays, before signing;
//! - the Combiner ([`Bundle::merge`]) merges the signatures and metadata of several
//!   participants;
//! - the Spend Finalizer ([`Bundle::finalize_spends`], [`Bundle::finalize_input_with_script`])
//!   verifies candidate signatures, writes each input's `input_script`, and clears its
//!   body, partial signatures, and key origins;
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
//! [ZIP 374]: https://zips.z.cash/zip-0374

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use transparent::{
    address::Script,
    bundle::OutPoint,
    pq::{ParameterSet, output::commitment_to, threshold::Threshold},
};
use zcash_protocol::TxId;
use zcash_script::pq;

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
    /// The Constructor adds them. An Updater, Redactor, Signer, Combiner or Spend
    /// Finalizer changes them.
    pub(crate) inputs: Vec<Input>,

    /// The PQ outputs, in the order of the transaction's PQ output list.
    ///
    /// The Constructor adds them. An Updater, Redactor or Combiner changes them.
    pub(crate) outputs: Vec<Output>,
}

impl Bundle {
    /// The PQ inputs, in the order of the transaction's PQ input list.
    pub fn inputs(&self) -> &[Input] {
        &self.inputs
    }

    /// The PQ inputs, for an Updater or Redactor to change.
    pub fn inputs_mut(&mut self) -> &mut [Input] {
        &mut self.inputs
    }

    /// The PQ outputs, in the order of the transaction's PQ output list.
    pub fn outputs(&self) -> &[Output] {
        &self.outputs
    }

    /// The PQ outputs, for an Updater or Redactor to change.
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

    /// Returns `true` if the output at `index` is change to `threshold`: it pays
    /// `threshold`'s parameter set and commitment, and one of the inputs spends a coin of
    /// that same address.
    ///
    /// A threshold wallet's cosigners cannot each derive a fresh address for change, since
    /// every address needs a key from each of them. Until they agree on change addresses in
    /// advance, change goes back to an address being spent, and each cosigner's wallet
    /// checks this for every output it treats as change before it signs, and shows every
    /// other output as a payment.
    ///
    /// `threshold` MUST be one the wallet computed from its own policy, at an index whose
    /// key it has checked is its own. It must not come from this section: the host chooses
    /// the inputs, so it can add a coin of an address it alone controls, such as a 1-of-2
    /// over one of the cosigner's keys and its own, and pay the "change" back to it.
    pub fn output_is_change_to(&self, index: usize, threshold: &Threshold) -> bool {
        let parameters = threshold.parameters();
        let commitment = threshold.commitment();
        let pays =
            |coin: &PqTxOut| coin.parameters() == parameters && *coin.commitment() == commitment;
        self.outputs
            .get(index)
            .is_some_and(|output| pays(&output.txout))
            && self.inputs.iter().any(|input| pays(&input.coin))
    }
}

/// A PQ input of a partially created transaction (`PqTransparentInput` in [ZIP 374]).
///
/// A fully created transaction has a [`PqTxIn`](crate::transaction::v7::PqTxIn) instead.
///
/// [ZIP 374]: https://zips.z.cash/zip-0374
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

    /// The minimum Unix timestamp that this input requires to be set as the transaction's
    /// lock time. Must be at least 500,000,000 when present.
    pub(crate) required_time_lock_time: Option<u32>,

    /// The minimum block height that this input requires to be set as the transaction's
    /// lock time. Must be in `1..=499_999_999` when present.
    pub(crate) required_height_lock_time: Option<u32>,

    /// The input's `input_script`: the spend's arguments followed by the committed script.
    ///
    /// - The Spend Finalizer sets this.
    /// - The Transaction Extractor requires it.
    pub(crate) input_script: Option<Script>,

    /// The PQ coin this input spends: its value, format, scheme and commitment.
    ///
    /// - The Constructor sets this.
    /// - Every PQ signature digest commits to the coin of every PQ input, so a Signer
    ///   needs all of them to compute any one digest.
    pub(crate) coin: PqTxOut,

    /// The script that the coin commits to, which the spend reveals.
    ///
    /// - The Constructor or an Updater sets this.
    /// - A Redactor or the Spend Finalizer may remove it.
    /// - When present, its format 0 commitment ([`commitment_to`]) is the coin's
    ///   commitment; parsing and the Updater check this.
    /// - For a single-key coin this is `push(public key) ‖ OP_CHECKPQSIG`, so it names
    ///   the key that must sign.
    /// - For a threshold coin this is the template of
    ///   [`transparent::pq::threshold`], which names every key that may sign and how
    ///   many must.
    pub(crate) body: Option<Vec<u8>>,

    /// The bare signatures for this input, keyed by the public key that made each:
    /// exactly the parameter set's signature length, without a hash-type byte.
    ///
    /// - A Signer adds one for each key it holds.
    /// - The Combiner merges the signatures of several Signers.
    /// - The Spend Finalizer verifies each signature, writes `input_script` from as many
    ///   valid ones as the body requires, and clears these.
    pub(crate) partial_signatures: BTreeMap<Vec<u8>, Vec<u8>>,

    /// Where each signing key comes from, keyed by the public key that [`Self::body`]
    /// names.
    ///
    /// - An Updater sets these; a Redactor or Spend Finalizer may remove them.
    /// - A Signer derives its key from one. The origin is the host's claim, so the Signer
    ///   MUST check that the derived key is the one the entry is keyed by and that
    ///   `coin_type` equals `Global.coin_type`.
    /// - When [`Self::body`] is present and recognized as single-key or threshold,
    ///   parsing and the Updater check that every key is named by `body`.
    pub(crate) key_origins: BTreeMap<Vec<u8>, KeyOrigin>,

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

    /// The minimum Unix timestamp that this input requires to be set as the transaction's
    /// lock time, if any.
    pub fn required_time_lock_time(&self) -> Option<u32> {
        self.required_time_lock_time
    }

    /// The minimum block height that this input requires to be set as the transaction's
    /// lock time, if any.
    pub fn required_height_lock_time(&self) -> Option<u32> {
        self.required_height_lock_time
    }

    /// Returns `true` if `lock_time` satisfies this input's `required_time_lock_time` and
    /// `required_height_lock_time` constraints ([ZIP 374]).
    ///
    /// - Neither set: any `lock_time` satisfies it.
    /// - Only time set: `lock_time` must be a Unix timestamp `>= required_time_lock_time`.
    /// - Only height set: `lock_time` must be a block height in
    ///   `required_height_lock_time..500_000_000`.
    /// - Both set: `lock_time` must satisfy at least one of the two.
    ///
    /// [ZIP 374]: https://zips.z.cash/zip-0374
    pub(crate) fn satisfies_lock_time(&self, lock_time: u32) -> bool {
        let time_ok = |required: u32| lock_time >= required;
        let height_ok =
            |required: u32| lock_time >= required && lock_time < parse::LOCK_TIME_THRESHOLD;
        match (self.required_time_lock_time, self.required_height_lock_time) {
            (None, None) => true,
            (Some(t), None) => time_ok(t),
            (None, Some(h)) => height_ok(h),
            (Some(t), Some(h)) => height_ok(h) || time_ok(t),
        }
    }

    /// The input's `input_script`, if the Spend Finalizer wrote it.
    pub fn input_script(&self) -> Option<&Script> {
        self.input_script.as_ref()
    }

    /// The PQ coin this input spends.
    pub fn coin(&self) -> &PqTxOut {
        &self.coin
    }

    /// The script that the coin commits to, if present.
    pub fn body(&self) -> Option<&[u8]> {
        self.body.as_deref()
    }

    /// The bare signatures keyed by public key, that Signers added and the Spend Finalizer
    /// has not yet used.
    pub fn partial_signatures(&self) -> &BTreeMap<Vec<u8>, Vec<u8>> {
        &self.partial_signatures
    }

    /// Where each signing key comes from, keyed by public key, as an Updater recorded them.
    pub fn key_origins(&self) -> &BTreeMap<Vec<u8>, KeyOrigin> {
        &self.key_origins
    }

    /// Proprietary fields related to the PQ coin being spent.
    pub fn proprietary(&self) -> &BTreeMap<String, Vec<u8>> {
        &self.proprietary
    }

    /// The public key that [`Self::body`] names, if `body` is present and is the
    /// single-key script of a key under the coin's parameter set.
    pub fn single_key_public_key(&self) -> Option<&[u8]> {
        single_key_public_key_of(self.coin.parameters(), self.body.as_deref()?)
    }

    /// The keys that may sign this input, in the order [`Self::body`] names them, and how
    /// many of them must: one of one for a single-key body, k of n for a threshold body.
    ///
    /// Returns `None` if `body` is absent or has another form, which no Signer or standard
    /// Spend Finalizer here handles.
    pub fn signing_keys(&self) -> Option<(usize, Vec<Vec<u8>>)> {
        signing_keys_of(self.coin.parameters(), self.body.as_deref()?)
    }

    /// Sets the minimum Unix timestamp lock time required by this input.
    ///
    /// Returns [`ParseError::InvalidRequiredTimeLockTime`] and leaves the input unchanged
    /// if `lock_time < 500_000_000`.
    pub fn set_required_time_lock_time(&mut self, lock_time: u32) -> Result<(), ParseError> {
        parse::check_required_time_lock_time(Some(lock_time))?;
        self.required_time_lock_time = Some(lock_time);
        Ok(())
    }

    /// Sets the minimum block height lock time required by this input.
    ///
    /// Returns [`ParseError::InvalidRequiredHeightLockTime`] and leaves the input
    /// unchanged if `lock_time` is 0 or at least 500,000,000.
    pub fn set_required_height_lock_time(&mut self, lock_time: u32) -> Result<(), ParseError> {
        parse::check_required_height_lock_time(Some(lock_time))?;
        self.required_height_lock_time = Some(lock_time);
        Ok(())
    }

    /// Sets the body that the spent coin commits to. This is an Updater operation.
    ///
    /// Changes nothing and returns an error if `body` is longer than [`pq::MAX_BODY_BYTES`],
    /// does not hash to the spent coin's commitment, disagrees with an existing
    /// `input_script`, or conflicts with keys already recorded in
    /// `partial_signatures` or `key_origins`.
    pub fn set_body(&mut self, body: Vec<u8>) -> Result<(), ParseError> {
        parse::check_body(Some(&body), self.coin.commitment())?;
        if self.input_script.as_ref().is_some_and(|script| {
            !pq::SpendingInput::scan(&script.0.0)
                .is_ok_and(|scanned| scanned.body() == body.as_slice())
        }) {
            return Err(ParseError::InvalidInputScript);
        }
        parse::check_body_keys(
            self.coin.parameters(),
            Some(&body),
            self.key_origins
                .keys()
                .chain(self.partial_signatures.keys())
                .map(Vec::as_slice),
        )?;
        self.body = Some(body);
        Ok(())
    }

    /// Removes the body from this input. This is a Redactor operation.
    pub fn clear_body(&mut self) {
        self.body = None;
    }

    /// Records where the signing key `public_key` comes from. This is an Updater
    /// operation.
    ///
    /// Changes nothing and returns an error if:
    /// - `key_origin` violates field constraints ([`ParseError::InvalidKeyOrigin`]) or
    ///   names a different scheme from the coin;
    /// - `public_key` is not the coin's public-key length, or (when `body` is present and
    ///   is single-key or threshold) `body` does not name `public_key`
    ///   ([`ParseError::UnknownKey`]).
    ///
    /// Parsing preserves origin values supplied by other parties.
    pub fn set_key_origin(
        &mut self,
        public_key: &[u8],
        key_origin: KeyOrigin,
    ) -> Result<(), ParseError> {
        parse::check_key_origin(&key_origin, self.coin.scheme())?;
        if public_key.len() != self.coin.parameters().public_key_bytes() {
            return Err(ParseError::UnknownKey);
        }
        parse::check_body_keys(
            self.coin.parameters(),
            self.body.as_deref(),
            core::iter::once(public_key),
        )?;
        self.key_origins.insert(public_key.to_vec(), key_origin);
        Ok(())
    }

    /// Removes the key origin for `public_key`, if present. This is a Redactor operation.
    pub fn remove_key_origin(&mut self, public_key: &[u8]) {
        self.key_origins.remove(public_key);
    }

    /// Removes every key origin from this input. This is a Redactor operation.
    pub fn clear_key_origins(&mut self) {
        self.key_origins.clear();
    }

    /// Stores a proprietary value. This is an Updater operation.
    pub fn set_proprietary(&mut self, key: String, value: Vec<u8>) {
        self.proprietary.insert(key, value);
    }

    /// The `input_script` that the Spend Finalizer writes from `signatures`, or `None` if
    /// `body` is absent or neither single-key nor a threshold, or too few of its keys have
    /// a signature.
    ///
    /// For a single-key body this is the signature followed by the committed script. For a
    /// threshold body it is the threshold's input script, with exactly as many signatures
    /// as it requires.
    pub(crate) fn input_script_from(
        &self,
        signatures: &BTreeMap<Vec<u8>, Vec<u8>>,
    ) -> Option<Script> {
        let body = self.body.as_deref()?;
        if let Some(public_key) = single_key_public_key_of(self.coin.parameters(), body) {
            let signature = signatures.get(public_key)?;
            return Some(super::single_key_script_sig(signature, body));
        }
        let threshold = standard_threshold(self.coin.parameters(), body)?;
        threshold
            .script_sig(|key| signatures.get(key).map(Vec::as_slice))
            .ok()
            .map(Script)
    }
}

/// A PQ output of a partially created transaction (`PqTransparentOutput` in [ZIP 374]).
///
/// [ZIP 374]: https://zips.z.cash/zip-0374
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Output {
    /// The output: its value, format, scheme and commitment.
    pub(crate) txout: PqTxOut,

    /// The script that `txout`'s commitment commits to, if the Updater knows it (for
    /// example, for a change output).
    ///
    /// - An Updater sets this; a Redactor may remove it.
    /// - When present, its format 0 commitment ([`commitment_to`]) MUST equal `txout`'s
    ///   commitment.
    pub(crate) body: Option<Vec<u8>>,

    /// Where the keys of a wallet-controlled output come from, keyed by public key.
    ///
    /// - An Updater sets these; a Redactor may remove them.
    /// - Each origin is the host's claim. A Signer MUST recompute the output's commitment
    ///   from the key that it derives at the origin before treating the output as its own
    ///   ([`Output::is_single_key_output_of`]).
    pub(crate) key_origins: BTreeMap<Vec<u8>, KeyOrigin>,

    /// The user-facing address to which this output is being sent, if any.
    ///
    /// - An Updater sets this.
    /// - Signers MUST parse this address (if present) and confirm that it contains a PQ
    ///   receiver whose scheme and commitment match `txout`.
    pub(crate) user_address: Option<String>,

    /// Proprietary fields related to the PQ coin being created.
    pub(crate) proprietary: BTreeMap<String, Vec<u8>>,
}

impl Output {
    /// The output: its value, format, scheme and commitment.
    pub fn txout(&self) -> &PqTxOut {
        &self.txout
    }

    /// The body that the output's commitment commits to, if an Updater recorded it.
    pub fn body(&self) -> Option<&[u8]> {
        self.body.as_deref()
    }

    /// Where the keys of a wallet-controlled output come from, keyed by public key.
    pub fn key_origins(&self) -> &BTreeMap<Vec<u8>, KeyOrigin> {
        &self.key_origins
    }

    /// The user-facing address to which this output is being sent, if any.
    pub fn user_address(&self) -> Option<&str> {
        self.user_address.as_deref()
    }

    /// Proprietary fields related to the PQ coin being created.
    pub fn proprietary(&self) -> &BTreeMap<String, Vec<u8>> {
        &self.proprietary
    }

    /// Returns `true` if the output commits to the single-key script of `public_key`
    /// under the output's parameter set.
    ///
    /// A Signer calls this with the key that it derives from an entry in
    /// [`Self::key_origins`] before it treats the output as its change.
    pub fn is_single_key_output_of(&self, public_key: &[u8]) -> bool {
        transparent::pq::single_key::commitment(self.txout.parameters(), public_key)
            .is_ok_and(|commitment| commitment == *self.txout.commitment())
    }

    /// Sets the body that the output's commitment commits to. This is an Updater
    /// operation.
    ///
    /// Changes nothing and returns an error if `body` is longer than [`pq::MAX_BODY_BYTES`],
    /// does not hash to the output's commitment, or conflicts with keys
    /// already recorded in `key_origins`.
    pub fn set_body(&mut self, body: Vec<u8>) -> Result<(), ParseError> {
        parse::check_body(Some(&body), self.txout.commitment())?;
        parse::check_body_keys(
            self.txout.parameters(),
            Some(&body),
            self.key_origins.keys().map(Vec::as_slice),
        )?;
        self.body = Some(body);
        Ok(())
    }

    /// Removes the body from this output. This is a Redactor operation.
    pub fn clear_body(&mut self) {
        self.body = None;
    }

    /// Records where `public_key` in this output comes from. This is an Updater operation.
    ///
    /// Changes nothing and returns an error if `key_origin` violates field constraints
    /// ([`ParseError::InvalidKeyOrigin`]) or names a different scheme from the output, if
    /// `public_key` is not the output's public-key length, or (when `body` is present and
    /// is single-key or threshold) if `body` does not name `public_key`
    /// ([`ParseError::UnknownKey`]).
    pub fn set_key_origin(
        &mut self,
        public_key: &[u8],
        key_origin: KeyOrigin,
    ) -> Result<(), ParseError> {
        parse::check_key_origin(&key_origin, self.txout.scheme())?;
        if public_key.len() != self.txout.parameters().public_key_bytes() {
            return Err(ParseError::UnknownKey);
        }
        parse::check_body_keys(
            self.txout.parameters(),
            self.body.as_deref(),
            core::iter::once(public_key),
        )?;
        self.key_origins.insert(public_key.to_vec(), key_origin);
        Ok(())
    }

    /// Removes the key origin for `public_key`, if present. This is a Redactor operation.
    pub fn remove_key_origin(&mut self, public_key: &[u8]) {
        self.key_origins.remove(public_key);
    }

    /// Removes every key origin from this output. This is a Redactor operation.
    pub fn clear_key_origins(&mut self) {
        self.key_origins.clear();
    }

    /// Records the user-facing address to which this output is sent. This is an Updater
    /// operation.
    pub fn set_user_address(&mut self, user_address: String) {
        self.user_address = Some(user_address);
    }

    /// Removes the user-facing address from this output. This is a Redactor operation.
    pub fn clear_user_address(&mut self) {
        self.user_address = None;
    }

    /// Stores a proprietary value. This is an Updater operation.
    pub fn set_proprietary(&mut self, key: String, value: Vec<u8>) {
        self.proprietary.insert(key, value);
    }
}

/// The ZIP 48 Revision 1 script type of a post-quantum threshold key: the hardened level
/// after the account in `m_pq / 48' / coin_type' / account' / script_type' / 0' / (index', tag)`.
///
/// Revision 1 fixes the change level at hardened zero. Signers insert it after the
/// script type when deriving the key. The PCZT carries only the script type in `branch`.
pub const PQ_THRESHOLD_SCRIPT_TYPE: u32 = 133_273;

/// The key tree and the first path component after the account.
///
/// A script may contain keys from several derivation ZIPs. Each map entry names its own tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyTree {
    /// A ZIP 333 key, at `m_pq / 333' / coin_type' / account' / scope' / (index', tag)`.
    SingleKey {
        /// The key's scope code: 0 for external, or 1 for internal (change).
        scope: u32,
    },
    /// A ZIP 48 Revision 1 threshold cosigner key, at
    /// `m_pq / 48' / coin_type' / account' / script_type' / 0' / (index', tag)`.
    Threshold {
        /// The script type. Signing by origin supports only [`PQ_THRESHOLD_SCRIPT_TYPE`].
        script_type: u32,
    },
    /// A derivation registered under a different ZIP.
    Other {
        /// The registered derivation ZIP number.
        zip_number: u32,
        /// The unhardened path element between the account and index.
        branch: u32,
    },
}

impl KeyTree {
    /// Decodes the ZIP and branch fields of a PCZT key origin.
    pub fn from_parts(zip_number: u32, branch: u32) -> Self {
        match zip_number {
            333 => Self::SingleKey { scope: branch },
            48 => Self::Threshold {
                script_type: branch,
            },
            _ => Self::Other { zip_number, branch },
        }
    }

    /// The first child number after the account, without the hardened bit. For ZIP 48
    /// this is the script type, followed by an implicit hardened zero.
    pub fn branch(&self) -> u32 {
        match *self {
            Self::SingleKey { scope } => scope,
            Self::Threshold { script_type } => script_type,
            Self::Other { branch, .. } => branch,
        }
    }

    /// The tree of a ZIP 48 threshold cosigner key, with the script type that ZIP 48
    /// Revision 1 defines.
    pub const THRESHOLD: Self = Self::Threshold {
        script_type: PQ_THRESHOLD_SCRIPT_TYPE,
    };

    /// The number of the ZIP that defines the tree: the first level of the key's path.
    pub fn zip_number(&self) -> u32 {
        match self {
            Self::SingleKey { .. } => 333,
            Self::Threshold { .. } => 48,
            Self::Other { zip_number, .. } => *zip_number,
        }
    }
}

/// Where a PQ key comes from (`PqKeyOrigin` in [ZIP 374], generalized with [`KeyTree`] for
/// ZIP 48 Revision 1 threshold keys): enough for a signer that holds the wallet's seed to
/// derive the key without trusting the host to name it.
///
/// The key's path is `m_pq / zip' / coin_type' / account' / level' / (index', [scheme, mode])`,
/// where [`Self::tree`] gives the ZIP number and the level.
///
/// [ZIP 374]: https://zips.z.cash/zip-0374
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyOrigin {
    seed_fingerprint: [u8; 32],
    coin_type: u32,
    account: u32,
    tree: KeyTree,
    index: u32,
    scheme: u8,
    mode: u8,
}

impl KeyOrigin {
    /// Constructs a key origin.
    ///
    /// Updaters accept a key origin whose `coin_type`, `account`, and `index` are below 2^31, whose
    /// `tree` has `scope` in `{0, 1}` (ZIP 333) or `script_type == PQ_THRESHOLD_SCRIPT_TYPE`
    /// (ZIP 48), or an unhardened branch under another ZIP. The `scheme` must be
    /// `1` (Bonsai) and `mode` must be in `{0, 1}`.
    /// Parsers preserve other values so a signer can skip unusable origins.
    pub fn new(
        seed_fingerprint: [u8; 32],
        coin_type: u32,
        account: u32,
        tree: KeyTree,
        index: u32,
        scheme: u8,
        mode: u8,
    ) -> Self {
        Self {
            seed_fingerprint,
            coin_type,
            account,
            tree: KeyTree::from_parts(tree.zip_number(), tree.branch()),
            index,
            scheme,
            mode,
        }
    }

    /// The [ZIP 32 seed fingerprint](https://zips.z.cash/zip-0032#seed-fingerprints) of
    /// the seed the key derives from.
    pub fn seed_fingerprint(&self) -> &[u8; 32] {
        &self.seed_fingerprint
    }

    /// The SLIP 44 coin type of the key origin's network (133 on Mainnet, 1 on Testnet
    /// and Regtest). A Signer MUST verify that this equals `Global.coin_type`.
    pub fn coin_type(&self) -> u32 {
        self.coin_type
    }

    /// The ZIP 32 account index (unhardened value, below 2^31).
    pub fn account(&self) -> u32 {
        self.account
    }

    /// The key tree and the first level after the account: the
    /// scope of a single key, or the script type of a threshold cosigner key.
    pub fn tree(&self) -> KeyTree {
        self.tree
    }

    /// The key's index within the account and the level that [`Self::tree`] gives
    /// (unhardened value, below 2^31).
    pub fn index(&self) -> u32 {
        self.index
    }

    /// The signature scheme byte (1 for Bonsai).
    pub fn scheme(&self) -> u8 {
        self.scheme
    }

    /// The Bonsai key mode byte: 0 for regular, or 1 for high-volume.
    pub fn mode(&self) -> u8 {
        self.mode
    }
}

/// The public key named by `body`, if `body` is the canonical single-key script under
/// `parameters`.
pub(crate) fn single_key_public_key_of(parameters: ParameterSet, body: &[u8]) -> Option<&[u8]> {
    let public_key = body.get(1..body.len().checked_sub(1)?)?;
    let expected = transparent::pq::single_key::body(parameters, public_key).ok()?;
    (expected.0 == body).then_some(public_key)
}

/// ZIP 374 defines automatic threshold assembly only for keys in ascending byte order.
fn standard_threshold(parameters: ParameterSet, body: &[u8]) -> Option<Threshold> {
    let threshold = Threshold::from_body(parameters, body)?;
    threshold.keys().is_sorted().then_some(threshold)
}

/// The keys named by `body` and the required signature count, if `body` is a single-key or
/// threshold body under `parameters`.
pub(crate) fn signing_keys_of(
    parameters: ParameterSet,
    body: &[u8],
) -> Option<(usize, Vec<Vec<u8>>)> {
    if let Some(public_key) = single_key_public_key_of(parameters, body) {
        return Some((1, alloc::vec![public_key.to_vec()]));
    }
    let threshold = Threshold::from_body(parameters, body)?;
    Some((
        threshold.required(),
        threshold.keys().map(<[u8]>::to_vec).collect(),
    ))
}

/// Checks that `body` has format 0 commitment equal to `commitment`.
pub(crate) fn body_matches_commitment(body: &[u8], commitment: &[u8; 32]) -> bool {
    commitment_to(body) == *commitment
}
