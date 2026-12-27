//! PQ transparent inputs and outputs in the v7 transparent bundle (type 0, variant 0).
//!
//! A post-quantum (PQ) output is not a script. It is a value, an output format, a
//! signature scheme within that format, and a 32-byte commitment to the script that a
//! spend must reveal and satisfy. Because it is never a legacy script, a node that does
//! not know the PQ rules cannot treat it as anyone-can-spend. PQ entries parse wherever v7
//! does, so a node that enables PQ spends later than v7 has to reject them itself until
//! then.
//!
//! An output's format and scheme decode whatever their values, and the output keeps them
//! as encoded. Whether a pair is valid depends on the height of the block that contains
//! the transaction: see [`pq_parameters_at`].
//!
//! # Encoding
//!
//! The transparent bundle's effecting data is its legacy inputs and outputs followed by
//! two more lists, and its authorizing data the legacy inputs' authorization followed by
//! the PQ inputs'; see [`super::transparent`]. This module holds the PQ lists:
//!
//! - effecting data: a `compactSize` PQ input count, then per input its previous output
//!   (32-byte txid and 4-byte little-endian index) and its 4-byte little-endian
//!   `nSequence`; then a `compactSize` PQ output count, then per output its 8-byte
//!   little-endian value, its format byte, its scheme byte and its 32-byte commitment.
//! - authorizing data: per PQ input, in order, a `sighashInfo` and a
//!   `compactSize`-prefixed `scriptSig`: the spend's arguments followed by the committed
//!   script, as [`PqOutput::verify_spend`] consumes them. No count precedes them, since
//!   the effecting data fixes it. Every PQ input of a transaction selects the same
//!   sighash variant, [`PqSighashVariant`]: `01 00` for individual authorization, or
//!   `01 01` for shared authorization, where only the first input carries a script and
//!   every later input an empty one (see [Shared authorization](#shared-authorization)).
//! - value: PQ coins are transparent value. The transparent bundle's one
//!   `mValuePoolDeltas` entry is the value of every coin its legacy and PQ inputs spend,
//!   less the value of every legacy and PQ output it creates.
//!
//! The PQ effects digest is the BLAKE2b-256 hash, personalized with `ZTxIdPqTrnspHash`,
//! of the PQ lists' effecting encoding (from the PQ input count to the last PQ output),
//! and the PQ auth digest the BLAKE2b-256 hash, personalized with `ZTxAuthPqTrnHash`, of
//! the PQ inputs' authorizing encoding. The transparent effects digest takes the PQ
//! effects digest just before the lock time, and the transparent auth digest ends with the
//! PQ auth digest.
//!
//! # One set of unspent outputs
//!
//! PQ outputs share the transparent outpoint space: PQ output `j` of a transaction with
//! identifier `T` is the outpoint `(T, n + j)`, where `n` is the number of legacy outputs
//! of the transaction's transparent bundle (zero without any). See [`pq_output_index`].
//! A legacy transparent input may spend only a legacy output, and a PQ input only a PQ
//! output; the node enforces this from the kind of coin it stores with each unspent
//! output, since one transaction cannot tell.
//!
//! # Shared authorization
//!
//! By default each PQ input carries its own script and signatures, which sign a digest
//! naming that input (sighash variant 0). From NU9 a transaction may instead authorize
//! all of its PQ inputs together (sighash variant 1). This requires at least two PQ
//! inputs, no legacy transparent inputs and the same sequence number on every input.
//! All spent PQ coins must have the same format, scheme and commitment.
//!
//! The first input carries the script and its signatures. Each later script is empty.
//! The validator runs the first script once. It must succeed and verify at least one
//! nonempty signature over a digest that covers the transaction and every spent PQ coin.
//!
//! [`PqOutput::verify_spend`]: ::transparent::pq::output::PqOutput::verify_spend

use alloc::vec::Vec;
use corez::io::{self, Read, Write};

use blake2b_simd::Hash as Blake2bHash;

use ::transparent::{
    bundle::{self as transparent, OutPoint},
    pq::{ParameterSet, output::PqOutput},
};
use zcash_protocol::{
    TxId,
    consensus::{BlockHeight, BranchId, NetworkUpgrade, Parameters},
    encoding::{Array, CompactSize, Vector},
    value::Zatoshis,
};

use super::{
    digest::hasher,
    sighash_info,
    transparent::{
        InputAuth, PQ_AUTH_PERSONALIZATION, PQ_EFFECTS_PERSONALIZATION, read_input_count,
    },
};
use crate::encoding::{ReadBytesExt, WriteBytesExt};

/// The only output format defined so far, in which the commitment is the personalized
/// BLAKE2b-256 hash of the committed script.
pub const PQ_FORMAT_0: u8 = 0;

/// A defined `(format, scheme)` pair: the parameter set it selects, and the network
/// upgrade from whose activation height a PQ output may carry it.
struct DefinedPair {
    format: u8,
    /// The parameter set the pair selects. [`ParameterSet::scheme`] gives the pair's
    /// scheme byte.
    parameters: ParameterSet,
    /// The network upgrade from which the pair is defined, on every network.
    activation: NetworkUpgrade,
}

/// Every defined `(format, scheme)` pair. This table is the only definition of which
/// pairs exist and from which height each is valid.
///
/// Decoding consults none of it: every pair has the same 42-byte encoding, so a PQ
/// output with any pair decodes and keeps its two bytes. [`pq_parameters_at`] applies
/// the table at a block height, which is the consensus rule, and [`pq_parameters`]
/// reads it without one. A later scheme or format is one more row, and its network
/// upgrade gives the height on each network from which it is valid. A node that does
/// not know the row then rejects a block that uses the pair as invalid at its height,
/// not as malformed.
const DEFINED_PAIRS: [DefinedPair; 1] = [DefinedPair {
    format: PQ_FORMAT_0,
    parameters: ParameterSet::Bonsai,
    activation: NetworkUpgrade::Nu8,
}];

fn defined_pair(format: u8, scheme: u8) -> Option<&'static DefinedPair> {
    DEFINED_PAIRS
        .iter()
        .find(|pair| pair.format == format && pair.parameters.scheme() == scheme)
}

/// How the PQ inputs of a v7 transaction are authorized: the sighash variant that every
/// PQ input's `sighashInfo` selects. Every PQ input of a transaction selects the same one.
///
/// A later upgrade may define another variant, so a match on it outside this crate needs
/// a wildcard arm.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum PqSighashVariant {
    /// Each PQ input carries its own script and signs a digest identifying that
    /// input (variant 0). This remains the default after NU9 activation.
    #[default]
    Individual,
    /// From NU9, all PQ inputs can share a single authorization (variant 1).
    /// The first input carries the script and signatures. Later scripts are empty.
    /// The digest covers all inputs and spent coins. See [`SharedPqError`] for the
    /// requirements.
    Shared,
}

impl PqSighashVariant {
    /// The `sighashVariant` byte for individual (`00`) or shared (`01`) authorization.
    pub const fn variant_byte(self) -> u8 {
        match self {
            Self::Individual => sighash_info::SIGHASH_INFO_V0[1],
            Self::Shared => 1,
        }
    }

    /// The field encoding of each PQ input's `sighashInfo` under this variant: a length of
    /// one, then the variant byte, with no associated data.
    pub(crate) fn sighash_info(self) -> &'static [u8; 2] {
        match self {
            Self::Individual => &sighash_info::SIGHASH_INFO_V0,
            Self::Shared => &sighash_info::SIGHASH_INFO_SHARED,
        }
    }
}

/// A transaction whose PQ inputs share one authorization breaks one of the conditions for
/// it. Positions count among the PQ inputs, from zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SharedPqError {
    /// The transaction's consensus branch is not NU9, the first upgrade that allows
    /// shared authorization.
    InactiveBranch(BranchId),
    /// The transaction has fewer than two PQ inputs.
    InputCount(usize),
    /// The transaction has a legacy transparent input. Every transparent input of a
    /// shared spend is a PQ input.
    LegacyInputs,
    /// The PQ input at this position has a sequence number other than the first input's.
    SequenceMismatch(usize),
    /// The first PQ input's script is empty, so it reveals no script to run.
    EmptyFirstScript,
    /// The first PQ input is nonempty but fails the bounded scan of its pushes and body.
    MalformedFirstScript,
    /// The PQ input at this position, after the first, has a script that is not empty.
    /// A later input carries an empty script, which encodes as the single byte `00`; a
    /// script holding `OP_0` (`01 00`) is not empty.
    LaterScriptNotEmpty(usize),
    /// The coin the PQ input at this position spends is not a format 0, Bonsai coin.
    UnsupportedCoin(usize),
    /// The coin the PQ input at this position spends has a format, scheme or commitment
    /// other than that of the coin the first input spends.
    CoinMismatch(usize),
    /// The first input's script succeeded without running any signature check with a
    /// non-empty signature, so nothing bound it to the transaction.
    NoSignatureCheck,
}

impl core::fmt::Display for SharedPqError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::InactiveBranch(branch) => write!(
                f,
                "shared PQ authorization is not valid in consensus branch {branch:?}"
            ),
            Self::InputCount(count) => write!(
                f,
                "shared PQ authorization needs at least two PQ inputs, got {count}"
            ),
            Self::LegacyInputs => {
                f.write_str("a transaction with shared PQ authorization has a legacy input")
            }
            Self::SequenceMismatch(index) => write!(
                f,
                "PQ input {index} has a sequence number other than the first input's"
            ),
            Self::EmptyFirstScript => {
                f.write_str("the first input of a shared PQ authorization has no script")
            }
            Self::MalformedFirstScript => {
                f.write_str("the first input of a shared PQ authorization has a malformed script")
            }
            Self::LaterScriptNotEmpty(index) => write!(
                f,
                "PQ input {index} of a shared PQ authorization has a script that is not empty"
            ),
            Self::UnsupportedCoin(index) => write!(
                f,
                "PQ input {index} spends a coin that shared authorization does not support"
            ),
            Self::CoinMismatch(index) => write!(
                f,
                "PQ input {index} spends a coin locked differently from the first input's"
            ),
            Self::NoSignatureCheck => f.write_str(
                "the shared PQ authorization ran no signature check with a non-empty signature",
            ),
        }
    }
}

impl core::error::Error for SharedPqError {}

/// Whether transactions of `branch` may share one authorization across their PQ inputs:
/// from NU9 on.
///
/// The match lists every branch, so that adding a later network upgrade fails to compile
/// here until it decides whether to keep shared authorization, as later upgrades keep
/// the rules of earlier ones unless they say otherwise.
pub(crate) fn shares_pq_authorization(branch: BranchId) -> bool {
    use BranchId::*;
    match branch {
        Sprout | Overwinter | Sapling | Blossom | Heartwood | Canopy | Nu5 | Nu6 | Nu6_1
        | Nu6_2 | Nu6_3 | Nu7 | Nu8 => false,
        Nu9 => true,
    }
}

/// Checks the conditions of shared authorization that the transaction alone decides, in
/// a transaction of consensus branch `branch` with `legacy_inputs` legacy transparent
/// inputs, and these PQ inputs: each one's sequence number and, where known, the length
/// of its script without its length prefix.
///
/// The coins spent and the script's evaluation are checked when the inputs are verified.
pub(crate) fn check_shared_layout(
    branch: BranchId,
    legacy_inputs: usize,
    inputs: impl ExactSizeIterator<Item = (u32, Option<usize>)>,
) -> Result<(), SharedPqError> {
    if !shares_pq_authorization(branch) {
        return Err(SharedPqError::InactiveBranch(branch));
    }
    if legacy_inputs != 0 {
        return Err(SharedPqError::LegacyInputs);
    }
    check_shared_inputs(inputs)
}

/// The conditions of [`check_shared_layout`] that the PQ inputs alone decide, without the
/// consensus branch or the legacy inputs: at least two inputs, one
/// sequence number, and a script only on the first input, where script lengths are known.
pub(crate) fn check_shared_inputs(
    inputs: impl ExactSizeIterator<Item = (u32, Option<usize>)>,
) -> Result<(), SharedPqError> {
    let count = inputs.len();
    if count < 2 {
        return Err(SharedPqError::InputCount(count));
    }
    let mut first_sequence = None;
    for (index, (sequence, script_len)) in inputs.enumerate() {
        if *first_sequence.get_or_insert(sequence) != sequence {
            return Err(SharedPqError::SequenceMismatch(index));
        }
        match script_len {
            Some(0) if index == 0 => return Err(SharedPqError::EmptyFirstScript),
            Some(len) if index > 0 && len != 0 => {
                return Err(SharedPqError::LaterScriptNotEmpty(index));
            }
            _ => {}
        }
    }
    Ok(())
}

/// Checks the coins that the PQ inputs of a shared authorization spend, in input order:
/// each must be a format 0, Bonsai coin locked exactly as the first one is (the same
/// format, scheme and commitment). Their values may differ. With no coins this passes;
/// the input count is [`check_shared_layout`]'s to check.
pub(crate) fn check_shared_coins<'a>(
    coins: impl IntoIterator<Item = &'a PqTxOut>,
) -> Result<(), SharedPqError> {
    let mut first = None;
    for (index, coin) in coins.into_iter().enumerate() {
        if coin.format() != PQ_FORMAT_0 || coin.parameters() != Some(ParameterSet::Bonsai) {
            return Err(SharedPqError::UnsupportedCoin(index));
        }
        let first = first.get_or_insert(coin);
        if coin.parameters() != first.parameters() || coin.commitment() != first.commitment() {
            return Err(SharedPqError::CoinMismatch(index));
        }
    }
    Ok(())
}

/// Returns the parameter set that an output's format and scheme bytes select, or `None`
/// if no rules define the pair at any height.
///
/// This ignores activation heights, so it is not the consensus rule; that is
/// [`pq_parameters_at`]. A spend uses it to find the rules its coin selects, and a
/// wallet to refuse a pair that no rules define.
pub fn pq_parameters(format: u8, scheme: u8) -> Option<ParameterSet> {
    defined_pair(format, scheme).map(|pair| pair.parameters)
}

/// The first height at which the rules of `upgrade` apply on the network that `params`
/// describes.
///
/// A local network can schedule NU9 without NU8. NU8's rules then start with NU9, as
/// they do for the builder and the fee rules
/// ([`nu8_activation_height`](zcash_protocol::consensus::nu8_activation_height)).
fn rules_start<P: Parameters>(params: &P, upgrade: NetworkUpgrade) -> Option<BlockHeight> {
    match upgrade {
        NetworkUpgrade::Nu8 => zcash_protocol::consensus::nu8_activation_height(params),
        other => params.activation_height(other),
    }
}

/// Returns the parameter set that an output's format and scheme bytes select in a block
/// at `height` on the network that `params` describes, or `None` if the pair is not
/// defined there.
///
/// This is the consensus rule on pairs. A transaction in a block at `height` is invalid
/// if a PQ output it creates, or a PQ coin one of its PQ inputs spends, carries a pair
/// for which this returns `None`. A block validator passes the height of the block that
/// contains the transaction, and a mempool the height of the next block.
/// [`TransactionData::check_pq_pairs`] applies it to a whole transaction.
///
/// Format 0 with scheme 1 (Bonsai) is defined from the activation height of NU8 on each
/// network, or of NU9 on a local network that schedules NU9 without NU8. No other pair is
/// defined at any height.
///
/// [`TransactionData::check_pq_pairs`]: crate::transaction::TransactionData::check_pq_pairs
pub fn pq_parameters_at<P: Parameters>(
    params: &P,
    height: BlockHeight,
    format: u8,
    scheme: u8,
) -> Option<ParameterSet> {
    defined_pair(format, scheme)
        .filter(|pair| rules_start(params, pair.activation).is_some_and(|start| start <= height))
        .map(|pair| pair.parameters)
}

/// The index within its transaction's outpoint space of PQ output `j`, in a transaction
/// whose transparent bundle has `legacy_output_count` legacy outputs.
///
/// Returns `None` if the index does not fit in an outpoint's 32 bits, which no
/// transaction that fits in a block reaches.
pub fn pq_output_index(legacy_output_count: usize, j: usize) -> Option<u32> {
    legacy_output_count
        .checked_add(j)
        .and_then(|index| u32::try_from(index).ok())
}

/// The outpoint of PQ output `j` of the transaction `txid`, whose transparent bundle has
/// `legacy_output_count` legacy outputs. See [`pq_output_index`].
pub fn pq_outpoint(txid: TxId, legacy_output_count: usize, j: usize) -> Option<OutPoint> {
    pq_output_index(legacy_output_count, j).map(|index| OutPoint::new(*txid.as_ref(), index))
}

/// A PQ output: a value locked to the script that `commitment` commits to, under the
/// output's format and scheme.
///
/// This is also what a PQ input's previous output is: a node supplies one for each PQ
/// input it verifies, from its set of unspent outputs.
///
/// The output holds its format and scheme as the two bytes it encodes, whether or not
/// any rules define the pair. Decoding then re-encodes every output to the same bytes,
/// so a transaction keeps its identifier and its authorizing data commitment.
/// [`pq_parameters_at`] decides whether the pair is valid at a height.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PqTxOut {
    value: Zatoshis,
    format: u8,
    scheme: u8,
    commitment: [u8; 32],
}

impl PqTxOut {
    /// Constructs a PQ output of the pair that `parameters` selects: format 0 and the
    /// parameter set's scheme, since a parameter set is a scheme of format 0
    /// ([`ParameterSet::scheme`]).
    pub fn new(value: Zatoshis, parameters: ParameterSet, commitment: [u8; 32]) -> Self {
        Self::from_parts(value, PQ_FORMAT_0, parameters.scheme(), commitment)
    }

    /// Constructs a PQ output from the fields it encodes, whether or not any rules
    /// define its format and scheme pair.
    ///
    /// A node uses this for a coin it reads back from its set of unspent outputs, so
    /// that a coin with any pair reaches [`pq_parameters_at`] instead of failing to
    /// load.
    pub fn from_parts(value: Zatoshis, format: u8, scheme: u8, commitment: [u8; 32]) -> Self {
        Self {
            value,
            format,
            scheme,
            commitment,
        }
    }

    /// The value of the output.
    pub fn value(&self) -> Zatoshis {
        self.value
    }

    /// The parameter set the output's format and scheme select, or `None` if no rules
    /// define the pair at any height. See [`pq_parameters`].
    pub fn parameters(&self) -> Option<ParameterSet> {
        pq_parameters(self.format, self.scheme)
    }

    /// The output's format byte.
    pub fn format(&self) -> u8 {
        self.format
    }

    /// The output's scheme byte, within its format.
    pub fn scheme(&self) -> u8 {
        self.scheme
    }

    /// The commitment to the script that a spend must reveal and satisfy.
    pub fn commitment(&self) -> &[u8; 32] {
        &self.commitment
    }

    /// The output as the PQ spend rules check it, or `None` if no rules define its pair,
    /// in which case no spend of it is valid.
    pub fn pq_output(&self) -> Option<PqOutput> {
        self.parameters()
            .map(|parameters| PqOutput::new(parameters, self.commitment))
    }

    /// Reads an output, rejecting a value above `MAX_MONEY`.
    ///
    /// Any format and scheme pair decodes. The output is 42 bytes whatever its pair, so
    /// the pair cannot affect where the next field starts, and whether the pair is valid
    /// depends on the height of the block, which [`pq_parameters_at`] checks. A
    /// transaction with an undefined pair is well-formed and invalid, not malformed.
    pub fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        let value = Zatoshis::from_u64(reader.read_u64_le()?)
            .map_err(|_| invalid("PQ output value is out of range"))?;
        let format = reader.read_u8()?;
        let scheme = reader.read_u8()?;
        let mut commitment = [0; 32];
        reader.read_exact(&mut commitment)?;
        Ok(Self::from_parts(value, format, scheme, commitment))
    }

    /// Writes the output, with the format and scheme bytes it was constructed or read
    /// with.
    pub fn write<W: Write>(&self, mut writer: W) -> io::Result<()> {
        writer.write_u64_le(self.value.into_u64())?;
        writer.write_u8(self.format)?;
        writer.write_u8(self.scheme)?;
        writer.write_all(&self.commitment)
    }

    /// The `8 + 1 + 1 + 32` bytes of an encoded output, for every format and scheme.
    pub const SERIALIZED_SIZE: usize = 42;
}

/// A PQ input: the PQ output it spends, its sequence number, and its `scriptSig` in the
/// form that the authorization state `A` gives it.
#[derive(Debug)]
pub struct PqTxIn<A: transparent::Authorization> {
    prevout: OutPoint,
    sequence: u32,
    script_sig: A::ScriptSig,
}

impl<A: transparent::Authorization> Clone for PqTxIn<A> {
    fn clone(&self) -> Self {
        Self {
            prevout: self.prevout.clone(),
            sequence: self.sequence,
            script_sig: self.script_sig.clone(),
        }
    }
}

impl<A: transparent::Authorization> PartialEq for PqTxIn<A> {
    fn eq(&self, other: &Self) -> bool {
        self.prevout == other.prevout
            && self.sequence == other.sequence
            && self.script_sig == other.script_sig
    }
}

impl<A: transparent::Authorization> PqTxIn<A> {
    /// Constructs a PQ input.
    pub fn from_parts(prevout: OutPoint, script_sig: A::ScriptSig, sequence: u32) -> Self {
        Self {
            prevout,
            sequence,
            script_sig,
        }
    }

    /// The PQ output this input spends.
    pub fn prevout(&self) -> &OutPoint {
        &self.prevout
    }

    /// The input's sequence number.
    pub fn sequence(&self) -> u32 {
        self.sequence
    }

    /// The input's `scriptSig`: for an authorized input, the spend's arguments followed by
    /// the committed script.
    pub fn script_sig(&self) -> &A::ScriptSig {
        &self.script_sig
    }
}

/// The post-quantum inputs and outputs of a v7 transaction's transparent bundle.
///
/// The `scriptSig` of each input takes the transparent bundle's authorization state, so a
/// transaction's legacy and PQ inputs are authorized together.
#[derive(Debug)]
pub struct PqParts<A: transparent::Authorization> {
    inputs: Vec<PqTxIn<A>>,
    outputs: Vec<PqTxOut>,
    sighash_variant: PqSighashVariant,
}

impl<A: transparent::Authorization> Clone for PqParts<A> {
    fn clone(&self) -> Self {
        Self {
            inputs: self.inputs.clone(),
            outputs: self.outputs.clone(),
            sighash_variant: self.sighash_variant,
        }
    }
}

impl<A: transparent::Authorization> PartialEq for PqParts<A> {
    fn eq(&self, other: &Self) -> bool {
        self.inputs == other.inputs
            && self.outputs == other.outputs
            && self.sighash_variant == other.sighash_variant
    }
}

impl<A: transparent::Authorization> PqParts<A> {
    /// Constructs the PQ inputs and outputs, with individual authorization. A v7
    /// transaction drops them when there are neither inputs nor outputs, since the
    /// encoding then holds two zero counts.
    pub fn from_parts(inputs: Vec<PqTxIn<A>>, outputs: Vec<PqTxOut>) -> Self {
        Self {
            inputs,
            outputs,
            sighash_variant: PqSighashVariant::Individual,
        }
    }

    /// These parts with every PQ input authorized under `sighash_variant`.
    ///
    /// The encoding carries the variant only on PQ inputs, so parts with none are always
    /// [`PqSighashVariant::Individual`]: choosing [`PqSighashVariant::Shared`] for them
    /// has no effect, and they read back as they were written.
    ///
    /// Choosing [`PqSighashVariant::Shared`] here does not check its conditions:
    /// [`TransactionData::check_v7_transaction_rules`] checks those that the transaction
    /// alone decides, and
    /// [`TransactionData::prepare_pq_inputs`] checks them again with the spent coins.
    ///
    /// [`TransactionData::check_v7_transaction_rules`]: crate::transaction::TransactionData::check_v7_transaction_rules
    /// [`TransactionData::prepare_pq_inputs`]: crate::transaction::TransactionData::prepare_pq_inputs
    pub fn with_sighash_variant(mut self, sighash_variant: PqSighashVariant) -> Self {
        if !self.inputs.is_empty() {
            self.sighash_variant = sighash_variant;
        }
        self
    }

    /// The sighash variant every PQ input is authorized under.
    pub fn sighash_variant(&self) -> PqSighashVariant {
        self.sighash_variant
    }

    /// The PQ inputs.
    pub fn inputs(&self) -> &[PqTxIn<A>] {
        &self.inputs
    }

    /// The PQ inputs, to change in tests.
    #[cfg(test)]
    pub(crate) fn inputs_mut(&mut self) -> &mut Vec<PqTxIn<A>> {
        &mut self.inputs
    }

    /// The PQ outputs.
    pub fn outputs(&self) -> &[PqTxOut] {
        &self.outputs
    }

    /// Returns `true` if there are neither inputs nor outputs.
    pub fn is_empty(&self) -> bool {
        self.inputs.is_empty() && self.outputs.is_empty()
    }

    /// Maps each input's `scriptSig` to another authorization state.
    pub fn map_script_sigs<B: transparent::Authorization>(
        self,
        mut f: impl FnMut(A::ScriptSig) -> B::ScriptSig,
    ) -> PqParts<B> {
        PqParts {
            inputs: self
                .inputs
                .into_iter()
                .map(|input| PqTxIn {
                    prevout: input.prevout,
                    sequence: input.sequence,
                    script_sig: f(input.script_sig),
                })
                .collect(),
            outputs: self.outputs,
            sighash_variant: self.sighash_variant,
        }
    }
}

/// The PQ lists of a transparent bundle's effecting data, as decoded from a payload:
/// each input's previous output and sequence number, and the outputs.
pub(crate) struct Effects {
    inputs: Vec<(OutPoint, u32)>,
    outputs: Vec<PqTxOut>,
}

impl Effects {
    /// Reads the PQ lists, which may both be empty.
    pub(crate) fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        let input_count = read_input_count(&mut reader)?;
        let inputs = Array::read(&mut reader, input_count, |r| {
            let prevout = OutPoint::read(&mut *r)?;
            Ok((prevout, r.read_u32_le()?))
        })?;
        let outputs = Vector::read(&mut reader, |r| PqTxOut::read(r))?;
        Ok(Self { inputs, outputs })
    }

    /// The number of PQ inputs, each of which has authorizing data.
    pub(crate) fn input_count(&self) -> usize {
        self.inputs.len()
    }

    /// Returns `true` if there are neither PQ inputs nor PQ outputs.
    pub(crate) fn is_empty(&self) -> bool {
        self.inputs.is_empty() && self.outputs.is_empty()
    }

    /// The PQ effects digest.
    pub(crate) fn effects_digest(&self) -> Blake2bHash {
        effects_digest_of(
            self.inputs
                .iter()
                .map(|(prevout, sequence)| (prevout, *sequence)),
            &self.outputs,
        )
    }

    /// Assembles the PQ parts from these effects and the authorizing data of each PQ
    /// input. Every input must select the same sighash variant, 0 or 1, with no
    /// associated data. Returns `None` if there are neither inputs nor outputs.
    pub(crate) fn into_parts(
        self,
        auth: Vec<InputAuth>,
    ) -> io::Result<Option<PqParts<transparent::Authorized>>> {
        assert_eq!(
            self.inputs.len(),
            auth.len(),
            "the authorizing data was read with one scriptSig per PQ input"
        );
        if self.is_empty() {
            return Ok(None);
        }
        let mut sighash_variant = None;
        let inputs = self
            .inputs
            .into_iter()
            .zip(auth)
            .map(|((prevout, sequence), auth)| {
                let (sighash_info, script_sig) = auth.into_parts();
                let variant = sighash_info.pq_variant()?;
                if *sighash_variant.get_or_insert(variant) != variant {
                    return Err(invalid(
                        "the PQ inputs of a transaction must all use the same sighash variant",
                    ));
                }
                Ok(PqTxIn::from_parts(prevout, script_sig, sequence))
            })
            .collect::<io::Result<_>>()?;
        Ok(Some(PqParts {
            inputs,
            outputs: self.outputs,
            sighash_variant: sighash_variant.unwrap_or_default(),
        }))
    }
}

/// Reads the authorizing data of `count` PQ inputs.
pub(crate) fn read_auth<R: Read>(reader: R, count: usize) -> io::Result<Vec<InputAuth>> {
    Array::read(reader, count, |r| InputAuth::read(r))
}

/// The PQ auth digest, from the authorizing data of each PQ input.
pub(crate) fn auth_digest(auth: &[InputAuth]) -> Blake2bHash {
    auth_digest_of(auth.iter().map(InputAuth::fields))
}

/// The PQ effects digest of typed PQ parts; with none, that of two zero counts.
pub(crate) fn parts_effects_digest<A: transparent::Authorization>(
    parts: Option<&PqParts<A>>,
) -> Blake2bHash {
    match parts {
        Some(parts) => effects_digest_of(
            parts
                .inputs
                .iter()
                .map(|input| (&input.prevout, input.sequence)),
            &parts.outputs,
        ),
        None => effects_digest_of(core::iter::empty(), &[]),
    }
}

/// The PQ auth digest of typed, authorized PQ parts; with none, that of no inputs.
pub(crate) fn parts_auth_digest(parts: Option<&PqParts<transparent::Authorized>>) -> Blake2bHash {
    auth_digest_of(parts.into_iter().flat_map(|parts| {
        let sighash_info = &parts.sighash_variant.sighash_info()[..];
        parts
            .inputs
            .iter()
            .map(move |input| (sighash_info, &input.script_sig))
    }))
}

fn effects_digest_of<'a>(
    inputs: impl ExactSizeIterator<Item = (&'a OutPoint, u32)>,
    outputs: &[PqTxOut],
) -> Blake2bHash {
    let mut h = hasher(PQ_EFFECTS_PERSONALIZATION);
    write_effects_parts(&mut h, inputs, outputs).expect("hashing does not fail");
    h.finalize()
}

fn auth_digest_of<'a>(
    inputs: impl Iterator<Item = (&'a [u8], &'a ::transparent::address::Script)>,
) -> Blake2bHash {
    let mut h = hasher(PQ_AUTH_PERSONALIZATION);
    for (sighash_info, script_sig) in inputs {
        h.write_all(sighash_info).unwrap();
        script_sig.write(&mut h).unwrap();
    }
    h.finalize()
}

fn write_effects_parts<'a, W: Write>(
    mut writer: W,
    inputs: impl ExactSizeIterator<Item = (&'a OutPoint, u32)>,
    outputs: &[PqTxOut],
) -> io::Result<()> {
    CompactSize::write(&mut writer, inputs.len())?;
    for (prevout, sequence) in inputs {
        prevout.write(&mut writer)?;
        writer.write_u32_le(sequence)?;
    }
    Vector::write(&mut writer, outputs, |w, out| out.write(w))
}

/// Writes the PQ lists of the effecting data; with no PQ parts, two zero counts.
pub(crate) fn write_effects<W: Write, A: transparent::Authorization>(
    writer: W,
    parts: Option<&PqParts<A>>,
) -> io::Result<()> {
    match parts {
        Some(parts) => write_effects_parts(
            writer,
            parts
                .inputs
                .iter()
                .map(|input| (&input.prevout, input.sequence)),
            &parts.outputs,
        ),
        None => write_effects_parts(writer, core::iter::empty(), &[]),
    }
}

/// Writes the authorizing data of the PQ inputs.
pub(crate) fn write_auth<W: Write>(
    mut writer: W,
    parts: Option<&PqParts<transparent::Authorized>>,
) -> io::Result<()> {
    if let Some(parts) = parts {
        let sighash_info = parts.sighash_variant.sighash_info();
        for input in &parts.inputs {
            writer.write_all(sighash_info)?;
            input.script_sig.write(&mut writer)?;
        }
    }
    Ok(())
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}
