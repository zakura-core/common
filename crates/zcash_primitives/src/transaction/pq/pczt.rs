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

use transparent::{address::Script, bundle::OutPoint, pq::threshold::Threshold};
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
    /// - For a threshold coin this is the template of
    ///   [`transparent::pq::threshold`], which names every key that may sign and how
    ///   many must.
    pub(crate) body: Vec<u8>,

    /// Where each signing key comes from, keyed by the public key that [`Self::body`]
    /// names.
    ///
    /// - The Constructor or an Updater sets these.
    /// - A Signer derives its key from one. The origin is the host's claim, so the Signer
    ///   MUST check that the derived key is the one the entry is keyed by.
    /// - Parsing checks that every key is one the body names, and that its origin is in
    ///   the tree of the body's kind: ZIP 333 for a single-key body, ZIP 48 for a threshold
    ///   body ([`KeyTree`]).
    pub(crate) key_origins: BTreeMap<Vec<u8>, KeyOrigin>,

    /// The bare signatures for this input, keyed by the public key that made each:
    /// exactly the parameter set's signature length, without a hash-type byte.
    ///
    /// - A Signer adds one for each key it holds.
    /// - The Combiner merges the signatures of several Signers.
    /// - The Spend Finalizer writes the `scriptSig` from as many valid ones as the body
    ///   requires, and clears these.
    pub(crate) partial_signatures: BTreeMap<Vec<u8>, Vec<u8>>,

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

    /// Where each signing key comes from, keyed by public key, as an Updater recorded them.
    pub fn key_origins(&self) -> &BTreeMap<Vec<u8>, KeyOrigin> {
        &self.key_origins
    }

    /// The bare signatures keyed by public key, that Signers added and the Spend Finalizer
    /// has not yet used.
    pub fn partial_signatures(&self) -> &BTreeMap<Vec<u8>, Vec<u8>> {
        &self.partial_signatures
    }

    /// The keys that may sign this input, in the order the body names them, and how many
    /// of them must: one of one for a single-key body, k of n for a threshold body.
    ///
    /// Returns `None` for any other body, which no Signer or Spend Finalizer here handles.
    pub fn signing_keys(&self) -> Option<(usize, Vec<Vec<u8>>)> {
        if let Some(public_key) = self.single_key_public_key() {
            return Some((1, alloc::vec![public_key.to_vec()]));
        }
        let threshold = Threshold::from_body(self.coin.parameters(), &self.body)?;
        Some((
            threshold.required(),
            threshold.keys().map(<[u8]>::to_vec).collect(),
        ))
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

    /// Records where the signing key `public_key` comes from. This is an Updater
    /// operation.
    ///
    /// Changes nothing and returns an error if:
    /// - the origin's account or key index is 2^31 or more ([`ParseError::InvalidKeyOrigin`]);
    /// - the body does not name `public_key` ([`ParseError::UnknownKey`]);
    /// - `key_origin` is not in the tree of the body's kind ([`ParseError::KeyTreeMismatch`]):
    ///   a single-key body's key comes from ZIP 333 ([`KeyTree::SingleKey`]), and each key of
    ///   a threshold body from ZIP 48 with the script type [`PQ_THRESHOLD_SCRIPT_TYPE`]
    ///   ([`KeyTree::THRESHOLD`]).
    ///
    /// [`Self::parse`] refuses such an origin too.
    pub fn set_key_origin(
        &mut self,
        public_key: &[u8],
        key_origin: KeyOrigin,
    ) -> Result<(), ParseError> {
        parse::check_key_origin(Some(&key_origin))?;
        if !self.names_key(public_key) {
            return Err(ParseError::UnknownKey);
        }
        if !self.uses_tree_of(&key_origin) {
            return Err(ParseError::KeyTreeMismatch);
        }
        self.key_origins.insert(public_key.to_vec(), key_origin);
        Ok(())
    }

    /// Stores a proprietary value. This is an Updater operation.
    pub fn set_proprietary(&mut self, key: String, value: Vec<u8>) {
        self.proprietary.insert(key, value);
    }

    /// Returns `true` if the body's kind derives its keys in the tree of `key_origin`: a
    /// single-key body in ZIP 333, a threshold body in ZIP 48 under the script type
    /// [`PQ_THRESHOLD_SCRIPT_TYPE`].
    ///
    /// A signer derives at the origin and compares the key with the body's, so an origin in
    /// the other tree can never give a key of this input. Refusing it here says so before
    /// any signer derives. ZIP 48 also forbids deriving a threshold key under any other
    /// script type, so no signer is handed such an origin.
    pub(crate) fn uses_tree_of(&self, key_origin: &KeyOrigin) -> bool {
        match key_origin.tree() {
            KeyTree::SingleKey { .. } => self.single_key_public_key().is_some(),
            KeyTree::Threshold { script_type } => {
                script_type == PQ_THRESHOLD_SCRIPT_TYPE
                    && self.single_key_public_key().is_none()
                    && Threshold::from_body(self.coin.parameters(), &self.body).is_some()
            }
        }
    }

    /// Returns `true` if `public_key` is one of the keys that may sign this input.
    pub(crate) fn names_key(&self, public_key: &[u8]) -> bool {
        self.signing_keys()
            .is_some_and(|(_, keys)| keys.iter().any(|key| key == public_key))
    }

    /// The `scriptSig` that the Spend Finalizer writes from `signatures`, or `None` if the
    /// body is neither single-key nor a threshold, or too few of its keys have a signature.
    ///
    /// For a single-key body this is the signature followed by the committed script. For a
    /// threshold body it is the threshold's input script, with exactly as many signatures
    /// as it requires.
    pub(crate) fn script_sig_from(
        &self,
        signatures: &BTreeMap<Vec<u8>, Vec<u8>>,
    ) -> Option<Script> {
        if let Some(public_key) = self.single_key_public_key() {
            let signature = signatures.get(public_key)?;
            return Some(super::single_key_script_sig(signature, &self.body));
        }
        let threshold = Threshold::from_body(self.coin.parameters(), &self.body)?;
        threshold
            .script_sig(|key| signatures.get(key).map(Vec::as_slice))
            .ok()
            .map(Script)
    }

    /// Returns `false` if the input has both signatures and a `scriptSig`, and the
    /// `scriptSig` is not the one that the Spend Finalizer writes from those signatures.
    ///
    /// The Spend Finalizer keeps an existing `scriptSig` and drops the signatures, so
    /// parsing and merging keep the two in agreement. Otherwise an unrelated `scriptSig`
    /// would replace valid signatures. A threshold section is therefore combined before
    /// any copy of it is finalized.
    pub(crate) fn script_sig_agrees_with_signatures(&self) -> bool {
        match &self.script_sig {
            Some(script_sig) if !self.partial_signatures.is_empty() => self
                .script_sig_from(&self.partial_signatures)
                .is_some_and(|written| written.0.0 == script_sig.0.0),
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
    /// - It is always a ZIP 333 key ([`KeyTree::SingleKey`]); parsing and
    ///   [`Self::set_key_origin`] refuse a ZIP 48 one. One cosigner's key does not give a
    ///   threshold output's commitment, which needs every key of the body. Threshold change
    ///   is recognized from the wallet's own policy instead ([`Bundle::output_is_change_to`]).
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
    /// Changes nothing and returns an error if the origin's account or key index is 2^31 or
    /// more ([`ParseError::InvalidKeyOrigin`]), or if `key_origin` is not a ZIP 333 key
    /// ([`KeyTree::SingleKey`], else [`ParseError::KeyTreeMismatch`]). A ZIP 48 cosigner key
    /// is never the key of a single-key output, so a signer that derived at such an origin
    /// and found the output pays it would be accepting a payment to one cosigner's threshold
    /// key as change. [`Self::parse`] refuses such an origin too.
    pub fn set_key_origin(&mut self, key_origin: KeyOrigin) -> Result<(), ParseError> {
        parse::check_key_origin(Some(&key_origin))?;
        if !matches!(key_origin.tree(), KeyTree::SingleKey { .. }) {
            return Err(ParseError::KeyTreeMismatch);
        }
        self.key_origin = Some(key_origin);
        Ok(())
    }

    /// Stores a proprietary value. This is an Updater operation.
    pub fn set_proprietary(&mut self, key: String, value: Vec<u8>) {
        self.proprietary.insert(key, value);
    }
}

/// The ZIP 48 Revision 1 script type of a post-quantum threshold key: the hardened level
/// after the account in `m_pq / 48' / coin_type' / account' / script_type' / (index', tag)`.
///
/// The value is provisional in the draft that defines it, and may change before the draft
/// is adopted.
pub const PQ_THRESHOLD_SCRIPT_TYPE: u32 = 133_273;

/// The key tree a PQ key is derived in, with the level of the path between the account and
/// the key index.
///
/// A single-key coin spends a key of ZIP 333. Each key of a threshold coin is a cosigner's
/// key of ZIP 48 Revision 1. The two trees use different ZIP numbers, so one seed never
/// gives the same key in both.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyTree {
    /// A ZIP 333 key, at `m_pq / 333' / coin_type' / account' / scope' / (index', tag)`.
    SingleKey {
        /// The key's scope code: the hardened level of the derivation path between the
        /// account and the key index. 0 is the external scope, whose receivers a wallet
        /// gives out, and the only scope defined so far. The level exists so that a later
        /// scope gets a sequence of keys of its own without changing any external key.
        scope: u8,
    },
    /// A ZIP 48 Revision 1 threshold cosigner key, at
    /// `m_pq / 48' / coin_type' / account' / script_type' / (index', tag)`.
    Threshold {
        /// The script type. Parsing accepts only [`PQ_THRESHOLD_SCRIPT_TYPE`].
        script_type: u32,
    },
}

impl KeyTree {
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
        }
    }
}

/// Where a PQ key comes from: enough for a signer that holds the wallet's seed to derive
/// the key, without trusting the host to name it.
///
/// The key's path is `m_pq / zip' / coin_type' / account' / level' / (index', tag)`, where
/// [`Self::tree`] gives the ZIP number and the level, and the tag is the scheme and
/// [`Self::profile`].
///
/// The network is not part of the origin. A signer knows its own network, and with it the
/// coin type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyOrigin {
    seed_fingerprint: [u8; 32],
    account: u32,
    tree: KeyTree,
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
        tree: KeyTree,
        key_index: u32,
        profile: u8,
        derivation_version: u8,
    ) -> Self {
        Self {
            seed_fingerprint,
            account,
            tree,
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

    /// The key tree, and the level of the path between the account and the key index: the
    /// scope of a single key, or the script type of a threshold cosigner key.
    pub fn tree(&self) -> KeyTree {
        self.tree
    }

    /// The key's index within the account and the level that [`Self::tree`] gives.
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
