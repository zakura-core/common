//! Structs for building transactions.

use alloc::vec::Vec;
use core::fmt;

use ::sapling::{Note, PaymentAddress, builder::SaplingMetadata};
use ::transparent::{
    address::TransparentAddress,
    builder::TransparentBuilder,
    bundle::TxOut,
    coinbase,
    pq::{ParameterSet, bonsai, threshold::Threshold},
};
use zcash_protocol::{
    PoolType,
    consensus::{self, BlockHeight, BranchId},
    memo::MemoBytes,
    value::{BalanceError, ZatBalance, Zatoshis},
};
use zcash_script::opcode::PushValue;

use crate::transaction::{
    Transaction, TxVersion,
    components::orchard::bundle_version_for_branch,
    fees::{
        FeeRule, IronwoodFeeInputs,
        transparent::{InputView, OutputView},
    },
    sighash::SighashError,
    v7,
};

#[cfg(feature = "std")]
use std::sync::mpsc::Sender;

#[cfg(any(feature = "circuits", feature = "pczt"))]
use {
    crate::transaction::{Authorization, TransactionData},
    core::cmp::Ordering,
    rand_core::{CryptoRng, Rng},
};

#[cfg(feature = "circuits")]
use {
    crate::transaction::{
        Coinbase,
        sighash::{SignableInput, V7SignatureHashes, signature_hash},
        txid::TxIdDigester,
    },
    ::sapling::prover::{OutputProver, SpendProver},
};

#[cfg(all(feature = "circuits", feature = "wallet"))]
use {crate::transaction::Unauthorized, ::transparent::builder::TransparentSigningSet};

#[cfg(feature = "transparent-inputs")]
use {::transparent::builder::TransparentInputInfo, zcash_script::script};

use core::convert::Infallible;

use super::components::sapling::zip212_enforcement;

mod pq_signing;
#[cfg(feature = "circuits")]
pub use pq_signing::PqUnsignedTransaction;
pub use pq_signing::encoding as pq_signing_encoding;
pub use pq_signing::{PqSignatureError, PqSigningRequest, PqSigningRequestId};

/// The default transaction expiry delta before NU7.
/// Use [`default_tx_expiry_delta`] for height-aware construction.
/// <https://zips.z.cash/zip-0203#changes-for-blossom>
pub const PRE_NU7_DEFAULT_TX_EXPIRY_DELTA: u32 = 40;

/// The default expiry delta from NU7, scaled by the block-spacing ratio to preserve
/// approximately 50 minutes.
pub const NU7_DEFAULT_TX_EXPIRY_DELTA: u32 =
    consensus::NU7_POW_TARGET_SPACING_RATIO * PRE_NU7_DEFAULT_TX_EXPIRY_DELTA;

/// The default expiry delta from NU8: NU7's delta, because NU8 keeps NU7's 25-second
/// spacing.
pub const NU8_DEFAULT_TX_EXPIRY_DELTA: u32 = NU7_DEFAULT_TX_EXPIRY_DELTA;

/// Returns the ordinary transaction expiry delta at the candidate inclusion height.
/// Explicit expiry overrides and coinbase expiry are independent of this default.
pub fn default_tx_expiry_delta<P: consensus::Parameters>(
    params: &P,
    target_height: BlockHeight,
) -> u32 {
    if consensus::nu7_activation_height(params).is_some_and(|h| h <= target_height) {
        NU7_DEFAULT_TX_EXPIRY_DELTA
    } else {
        PRE_NU7_DEFAULT_TX_EXPIRY_DELTA
    }
}

/// Checks final, padded bundle counts against the shielded block limits at the target height.
/// Each Sapling spend/output and each Orchard/Ironwood action costs one unit.
/// This construction policy prevents transactions that cannot fit in any NU7 block.
pub fn check_shielded_budget<P: consensus::Parameters>(
    params: &P,
    target_height: BlockHeight,
    sapling_spends: usize,
    sapling_outputs: usize,
    orchard_actions: usize,
    ironwood_actions: usize,
) -> Result<(), &'static str> {
    if consensus::nu7_activation_height(params).is_none_or(|h| target_height < h) {
        return Ok(());
    }
    let sapling = sapling_spends
        .checked_add(sapling_outputs)
        .ok_or("Sapling count overflow")?;
    if sapling > consensus::NU7_SAPLING_BLOCK_IO_LIMIT {
        return Err("NU7 Sapling spends plus outputs exceed the per-pool limit");
    }
    if orchard_actions > consensus::NU7_ORCHARD_PROTOCOL_BLOCK_ACTION_LIMIT
        || ironwood_actions > consensus::NU7_ORCHARD_PROTOCOL_BLOCK_ACTION_LIMIT
    {
        return Err("NU7 Orchard or Ironwood actions exceed the per-pool limit");
    }
    if sapling
        .checked_add(orchard_actions)
        .and_then(|n| n.checked_add(ironwood_actions))
        .is_none_or(|n| n > consensus::NU7_GLOBAL_SHIELDED_BUDGET)
    {
        return Err("NU7 combined shielded budget exceeds the block limit");
    }
    Ok(())
}

/// Errors that can occur during fee calculation.
#[derive(Debug)]
pub enum FeeError<FE> {
    FeeRule(FE),
    Bundle(&'static str),
}

impl<FE: fmt::Display> fmt::Display for FeeError<FE> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            FeeError::FeeRule(e) => write!(f, "An error occurred in fee calculation: {e}"),
            FeeError::Bundle(b) => write!(f, "Bundle structure invalid in fee calculation: {b}"),
        }
    }
}

/// Errors that can occur during transaction construction.
#[derive(Debug)]
pub enum Error<FE> {
    /// Insufficient funds were provided to the transaction builder; the given
    /// additional amount is required in order to construct the transaction.
    InsufficientFunds(ZatBalance),
    /// The transaction has inputs in excess of outputs and fees; the user must
    /// add a change output.
    ChangeRequired(ZatBalance),
    /// An error occurred in computing the fees for a transaction.
    Fee(FeeError<FE>),
    /// An overflow or underflow occurred when computing value balances
    Balance(BalanceError),
    /// An error occurred in constructing the transparent parts of a transaction.
    TransparentBuild(transparent::builder::Error),
    /// An error occurred in constructing the Sapling parts of a transaction.
    SaplingBuild(sapling::builder::Error),
    /// An error occurred in constructing the Orchard parts of a transaction.
    OrchardBuild(orchard::builder::BuildError),
    /// An error occurred in constructing the Ironwood parts of a transaction.
    IronwoodBuild(orchard::builder::BuildError),
    /// An error occurred in adding an Orchard Spend to a transaction.
    OrchardSpend(orchard::builder::SpendError),
    /// An error occurred in adding an Orchard Output to a transaction.
    OrchardRecipient(orchard::builder::OutputError),
    /// An error occurred in adding an Ironwood Spend to a transaction.
    IronwoodSpend(orchard::builder::SpendError),
    /// An Ironwood spend note used an unsupported note plaintext version.
    IronwoodSpendUnsupportedNoteVersion(orchard::NoteVersion),
    /// An error occurred in adding an Ironwood Output to a transaction.
    IronwoodRecipient(orchard::builder::OutputError),
    /// The builder was constructed without support for the Sapling pool, but a Sapling
    /// spend or output was added. A coinbase builder has no Sapling support from NU8
    /// (ZIP 219).
    SaplingBuilderNotAvailable,
    /// The Sapling outputs are worth more than the Sapling spends, which moves value
    /// into the Sapling pool. From NU8 that pool takes no deposits (ZIP 219).
    SaplingDeposit,
    /// The builder was constructed with a target height before NU6.3 activation, but an Orchard
    /// spend or output was added.
    OrchardBuilderNotAvailable,
    /// The builder was constructed with a target height before NU6.3 activation,
    /// or without an Ironwood anchor, but an Ironwood spend or output was added.
    IronwoodBuilderNotAvailable,
    /// Anchors can be deferred to proving time only under a transaction version whose
    /// txid and sighash exclude shielded anchors (V6, NU6.3 onward); this version commits
    /// its signatures to the anchors, so they must be supplied at build time (use
    /// [`Builder`]).
    AnchorDeferralUnsupported(TxVersion),
    /// An error occurred in constructing a coinbase transaction.
    Coinbase(coinbase::Error),
    /// A coinbase transaction's expiry height does not match its target block height.
    CoinbaseExpiryHeightMismatch {
        target_height: BlockHeight,
        expiry_height: BlockHeight,
    },
    /// A v7 transaction that is not a coinbase transaction has an expiry height above
    /// [ZIP 203]'s limit of 499999999.
    ///
    /// [ZIP 203]: https://zips.z.cash/zip-0203
    InvalidExpiryHeight { expiry_height: BlockHeight },
    /// The proposed transaction version or the consensus branch id for the target height does not
    /// support a feature required by the transaction under construction, or the proposed
    /// transaction version is not supported on the given consensus branch.
    TargetIncompatible(BranchId, TxVersion, Option<PoolType>),
    /// The coinbase configuration does not allow the proposed transaction version: a v7
    /// coinbase transaction needs [`BuildConfig::V7Coinbase`], and an earlier one
    /// [`BuildConfig::Coinbase`].
    CoinbaseVersionMismatch(TxVersion),
    /// The transaction pays or spends a post-quantum output, which only a v7 transaction
    /// can do, and the proposed version is another one.
    PqRequiresV7(TxVersion),
    /// The transaction removes value from circulation (ZIP 233), which only a v7
    /// transaction can do, and the proposed version is another one.
    Zip233RequiresV7(TxVersion),
    /// A post-quantum input's signing key does not hold the output it spends: the output
    /// does not commit to the single-key script of that key under its parameter set.
    PqInputKeyMismatch,
    /// A post-quantum input spends the null outpoint, which only a coinbase input names.
    PqInputNullPrevout,
    /// A post-quantum threshold input's cosigners sign it in a PCZT, so only
    /// `Builder::build_for_pczt` can build a transaction with one.
    PqThresholdInputNeedsPczt,
    /// A post-quantum input spends an outpoint that a legacy or post-quantum input of the
    /// transaction already spends.
    PqInputDuplicatePrevout(transparent::bundle::OutPoint),
    /// A post-quantum input could not be signed.
    PqSigning,
    /// A post-quantum input's external signature is missing or was refused. `Builder::build`
    /// returns this when a required signature must come from an external signer.
    PqSignature(PqSignatureError),
    /// The caller asked for the post-quantum inputs to share one authorization
    /// (`Builder::share_pq_authorization`), and the transaction no longer allows it, for
    /// example because an input added since breaks a condition. The builder does not fall
    /// back to separate authorizations on its own.
    SharedPqAuthorization(v7::SharedPqError),
    /// The coinbase bundle of a v7 coinbase transaction is invalid.
    V7Coinbase(v7::CoinbaseError),
    /// The v7 transaction parts violate a bundle-local rule, such as matching Sapling anchors.
    V7Bundle(v7::BundleRuleError),
    /// The assembled v7 transaction violates a transaction-wide consensus rule.
    V7Transaction(v7::TransactionRuleError),
    /// A signature digest could not be computed. For a v7 transaction this means it has
    /// more transparent inputs, or a shielded bundle more spends, than a v7 signature
    /// context can address.
    Sighash(SighashError),
    /// Partially created transactions (PCZTs) do not support this transaction at its
    /// version. A v7 PCZT cannot represent a coinbase transaction or a removal from
    /// circulation (ZIP 233).
    PcztUnsupported(TxVersion),
    /// The transaction cannot have an Ironwood bundle of the opaque payload variant
    /// ([`Builder::enable_ironwood_opaque_payloads`]).
    IronwoodOpaquePayloads(IronwoodOpaquePayloadError),
}

/// Why a transaction cannot have an Ironwood bundle of the opaque payload variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum IronwoodOpaquePayloadError {
    /// Only a v7 transaction can encode the opaque payload variant, and the proposed version is
    /// another one.
    RequiresV7(TxVersion),
    /// The consensus branch does not activate the opaque payload variant.
    Inactive(BranchId),
    /// Partially created transactions (PCZTs) cannot carry opaque payloads.
    Pczt,
}

impl fmt::Display for IronwoodOpaquePayloadError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::RequiresV7(version) => write!(
                f,
                "The Ironwood opaque payload variant needs a v7 transaction, not {version:?}"
            ),
            Self::Inactive(branch) => write!(
                f,
                "The Ironwood opaque payload variant is not active in consensus branch {branch:?}"
            ),
            Self::Pczt => write!(
                f,
                "Partially created transactions cannot carry Ironwood opaque payloads"
            ),
        }
    }
}

impl<FE: fmt::Display> fmt::Display for Error<FE> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::InsufficientFunds(amount) => write!(
                f,
                "Insufficient funds for transaction construction; need an additional {amount:?} zatoshis"
            ),
            Error::ChangeRequired(amount) => write!(
                f,
                "The transaction requires an additional change output of {amount:?} zatoshis"
            ),
            Error::Balance(e) => write!(f, "Invalid amount {e:?}"),
            Error::Fee(e) => write!(f, "An error occurred in fee calculation: {e}"),
            Error::TransparentBuild(err) => err.fmt(f),
            Error::SaplingBuild(err) => err.fmt(f),
            Error::OrchardBuild(err) => write!(f, "{err:?}"),
            Error::IronwoodBuild(err) => write!(f, "{err:?}"),
            Error::OrchardSpend(err) => write!(f, "Could not add Orchard spend: {err}"),
            Error::OrchardRecipient(err) => write!(f, "Could not add Orchard recipient: {err}"),
            Error::IronwoodSpend(err) => write!(f, "Could not add Ironwood spend: {err}"),
            Error::IronwoodSpendUnsupportedNoteVersion(version) => write!(
                f,
                "Could not add Ironwood spend: note version {version:?} is unsupported"
            ),
            Error::IronwoodRecipient(err) => {
                write!(f, "Could not add Ironwood recipient: {err}")
            }
            Error::SaplingBuilderNotAvailable => write!(
                f,
                "Cannot create Sapling transactions without a Sapling anchor, or Sapling coinbase outputs from NU8"
            ),
            Error::SaplingDeposit => write!(f, "Cannot move value into the Sapling pool from NU8"),
            Error::OrchardBuilderNotAvailable => write!(
                f,
                "Cannot create Orchard transactions without an Orchard anchor, or before NU6.3 activation"
            ),
            Error::IronwoodBuilderNotAvailable => write!(
                f,
                "Cannot create Ironwood transactions without an Ironwood anchor, or before NU6.3 activation"
            ),
            Error::AnchorDeferralUnsupported(version) => write!(
                f,
                "Transaction version {version:?} commits its signatures to shielded anchors, so anchors cannot be deferred to proving time"
            ),
            Error::Coinbase(err) => write!(
                f,
                "An error occurred in constructing a coinbase transaction: {err}"
            ),
            Error::CoinbaseExpiryHeightMismatch {
                target_height,
                expiry_height,
            } => write!(
                f,
                "Coinbase transaction expiry height {expiry_height} does not match target block height {target_height}"
            ),
            Error::InvalidExpiryHeight { expiry_height } => write!(
                f,
                "Transaction expiry height {expiry_height} is above the limit of {}",
                v7::MAX_V7_EXPIRY_HEIGHT
            ),
            Error::CoinbaseVersionMismatch(version) => write!(
                f,
                "The coinbase configuration cannot build transaction version {version:?}"
            ),
            Error::PqRequiresV7(version) => write!(
                f,
                "A post-quantum input or output needs a v7 transaction, not {version:?}"
            ),
            Error::Zip233RequiresV7(version) => write!(
                f,
                "Removing value from circulation needs a v7 transaction, not {version:?}"
            ),
            Error::PqInputKeyMismatch => {
                write!(f, "The post-quantum input's key does not hold its output")
            }
            Error::PqInputNullPrevout => {
                write!(f, "A post-quantum input cannot spend the null outpoint")
            }
            Error::PqThresholdInputNeedsPczt => write!(
                f,
                "A post-quantum threshold input is signed by its cosigners in a PCZT"
            ),
            Error::PqInputDuplicatePrevout(prevout) => write!(
                f,
                "Another input of the transaction already spends outpoint {prevout:?}"
            ),
            Error::PqSigning => write!(f, "A post-quantum input could not be signed"),
            Error::PqSignature(err) => err.fmt(f),
            Error::SharedPqAuthorization(err) => {
                write!(
                    f,
                    "The post-quantum inputs cannot share one authorization: {err}"
                )
            }
            Error::V7Coinbase(err) => write!(f, "Invalid v7 coinbase bundle: {err}"),
            Error::V7Bundle(err) => write!(f, "Invalid v7 bundle: {err}"),
            Error::V7Transaction(err) => write!(f, "Invalid v7 transaction: {err}"),
            Error::Sighash(err) => write!(f, "Could not compute a signature digest: {err}"),
            Error::PcztUnsupported(version) => write!(
                f,
                "Partially created transactions do not support this transaction at version {version:?}"
            ),
            Error::IronwoodOpaquePayloads(err) => err.fmt(f),
            Error::TargetIncompatible(branch_id, version, pool_type) => match pool_type {
                None => write!(
                    f,
                    "Proposed transaction version {version:?} is not valid for consensus branch {branch_id:?}"
                ),
                Some(t) => write!(
                    f,
                    "{t} is not supported for proposed transaction version {version:?} or consensus branch {branch_id:?}"
                ),
            },
        }
    }
}

#[cfg(feature = "std")]
impl<FE: fmt::Debug + fmt::Display> std::error::Error for Error<FE> {}

impl<FE> From<BalanceError> for Error<FE> {
    fn from(e: BalanceError) -> Self {
        Error::Balance(e)
    }
}

impl<FE> From<FeeError<FE>> for Error<FE> {
    fn from(e: FeeError<FE>) -> Self {
        Error::Fee(e)
    }
}

impl<FE> From<sapling::builder::Error> for Error<FE> {
    fn from(e: sapling::builder::Error) -> Self {
        Error::SaplingBuild(e)
    }
}

impl<FE> From<orchard::builder::SpendError> for Error<FE> {
    fn from(e: orchard::builder::SpendError) -> Self {
        Error::OrchardSpend(e)
    }
}

impl<FE> From<coinbase::Error> for Error<FE> {
    fn from(e: coinbase::Error) -> Self {
        Error::Coinbase(e)
    }
}

/// Reports on the progress made by the builder towards building a transaction.
pub struct Progress {
    /// The number of steps completed.
    cur: u32,
    /// The expected total number of steps (as of this progress update), if known.
    end: Option<u32>,
}

impl From<(u32, u32)> for Progress {
    fn from((cur, end): (u32, u32)) -> Self {
        Self {
            cur,
            end: Some(end),
        }
    }
}

impl Progress {
    /// Returns the number of steps completed so far while building the transaction.
    ///
    /// Note that each step may not be of the same complexity/duration.
    pub fn cur(&self) -> u32 {
        self.cur
    }

    /// Returns the total expected number of steps before this transaction will be ready,
    /// or `None` if the end is unknown as of this progress update.
    ///
    /// Note that each step may not be of the same complexity/duration.
    pub fn end(&self) -> Option<u32> {
        self.end
    }
}

/// The padding policy for a transactional Orchard-family (Orchard or Ironwood) bundle.
///
/// This selects only the parameters that vary between transactional bundles: whether a
/// bundle is produced even when empty, and the minimum action count it is padded to. It
/// deliberately cannot express an [`orchard::builder::BundleType::Coinbase`] bundle:
/// coinbase construction is a property of the whole transaction, selected by
/// [`BuildConfig::Coinbase`], never of an individual pool. Storing padding here rather
/// than a full `BundleType` keeps the per-pool coinbase state unrepresentable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BundlePadding {
    /// Produce a bundle even when no spends or outputs have been added; the resulting
    /// bundle then consists entirely of dummy actions.
    pub bundle_required: bool,
    /// The minimum number of actions to pad the bundle to. `None` uses the orchard
    /// builder's default 2-action minimum; `Some(1)` leaves the bundle unpadded, so its
    /// action count reveals the transaction shape (acceptable when that shape is already
    /// public, e.g. pool migrations).
    pub pad_to_minimum: Option<u8>,
}

impl BundlePadding {
    /// The default padding, matching [`orchard::builder::BundleType::DEFAULT`]: an empty
    /// bundle is not produced, and a non-empty bundle is padded to the default minimum.
    pub const DEFAULT: BundlePadding = BundlePadding {
        bundle_required: false,
        pad_to_minimum: None,
    };

    /// Unpadded transactional padding, matching [`orchard::builder::BundleType::UNPADDED`]:
    /// the bundle is padded only to the one-action consensus minimum, so it contains
    /// exactly the requested actions.
    pub const UNPADDED: BundlePadding = BundlePadding {
        bundle_required: false,
        pad_to_minimum: Some(1),
    };

    /// Returns the orchard [`BundleType`](orchard::builder::BundleType) selecting this
    /// padding. The result is always a `Transactional` bundle type.
    pub fn bundle_type(self) -> orchard::builder::BundleType {
        orchard::builder::BundleType::Transactional {
            bundle_required: self.bundle_required,
            pad_to_minimum: self.pad_to_minimum,
        }
    }
}

/// Rules for how the builder should be configured for each shielded pool or coinbase tx.
#[derive(Clone)]
pub enum BuildConfig {
    Standard {
        sapling_anchor: Option<sapling::Anchor>,
        orchard_anchor: Option<orchard::Anchor>,
        ironwood_anchor: Option<orchard::Anchor>,
        orchard_padding: BundlePadding,
        ironwood_padding: BundlePadding,
    },
    /// A coinbase transaction before v7, which identifies itself with a coinbase input
    /// carrying the block height and `miner_data`.
    Coinbase { miner_data: Option<PushValue> },
    /// A v7 coinbase transaction ([ZIP 248]), whose coinbase bundle states the block
    /// height and the block's issuance. The builder builds it in the v7 format.
    ///
    /// [ZIP 248]: https://zips.z.cash/zip-0248
    V7Coinbase(V7CoinbaseConfig),
}

/// What a v7 coinbase transaction states about its block, besides its outputs.
///
/// The builder derives the coinbase bundle and the value pool deltas from it, and
/// requires the outputs to pay exactly the subsidy left after the lockbox deposits, plus
/// the fees left after the ZIP 235 contribution.
///
/// The builder derives the ZIP 235 contribution from the supplied gross fees. Full validators
/// also check the subsidy, lockbox deposits, and fees against the block.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct V7CoinbaseConfig {
    /// The block subsidy.
    pub block_subsidy: Zatoshis,
    /// The parts of the block subsidy that funding streams deposit into lockboxes, in
    /// strictly ascending order of lockbox identifier, leaving out zero deposits.
    pub lockbox_deposits: alloc::vec::Vec<v7::LockboxDeposit>,
    /// The fees paid by the other transactions in the block, before ZIP 235 removes a
    /// part of them from circulation.
    pub fees: Zatoshis,
    /// Data chosen by the miner, at most [`v7::MAX_COINBASE_DATA_LEN`] bytes.
    pub coinbase_data: alloc::vec::Vec<u8>,
    /// The miner's response to a poll.
    pub miner_poll: Option<v7::MinerPoll>,
}

impl V7CoinbaseConfig {
    /// Describes a block's issuance and fees, with no coinbase data and no poll response.
    pub fn new(
        block_subsidy: Zatoshis,
        lockbox_deposits: alloc::vec::Vec<v7::LockboxDeposit>,
        fees: Zatoshis,
    ) -> Self {
        Self {
            block_subsidy,
            lockbox_deposits,
            fees,
            coinbase_data: alloc::vec::Vec::new(),
            miner_poll: None,
        }
    }
}

impl BuildConfig {
    /// Returns the Sapling bundle type and anchor for this configuration.
    pub fn sapling_builder_config(
        &self,
    ) -> Option<(sapling::builder::BundleType, sapling::Anchor)> {
        match self {
            BuildConfig::Standard { sapling_anchor, .. } => sapling_anchor
                .as_ref()
                .map(|a| (sapling::builder::BundleType::DEFAULT, *a)),
            BuildConfig::Coinbase { .. } | BuildConfig::V7Coinbase(_) => Some((
                sapling::builder::BundleType::Coinbase,
                sapling::Anchor::empty_tree(),
            )),
        }
    }

    /// Returns the Orchard builder for this configuration.
    fn orchard_builder(
        &self,
        bundle_version: orchard::bundle::BundleVersion,
    ) -> Option<orchard::builder::Builder> {
        if !bundle_version.protocol_version().supports_proving() {
            return None;
        }
        match self {
            BuildConfig::Standard {
                orchard_anchor,
                orchard_padding,
                ..
            } => orchard_anchor.as_ref().map(|a| {
                orchard::builder::Builder::new(
                    orchard_padding.bundle_type(),
                    bundle_version,
                    bundle_version.default_flags(),
                    *a,
                )
                .expect("a transactional bundle type with default flags is always representable")
            }),
            // Current Orchard requires spends; coinbase outputs can use Ironwood.
            BuildConfig::Coinbase { .. } | BuildConfig::V7Coinbase(_) => None,
        }
    }

    /// Returns the Ironwood builder for this configuration.
    fn ironwood_builder(&self) -> Option<orchard::builder::Builder> {
        let bundle_version = orchard::bundle::BundleVersion::ironwood_v3();
        match self {
            BuildConfig::Standard {
                ironwood_anchor,
                ironwood_padding,
                ..
            } => ironwood_anchor.as_ref().map(|a| {
                orchard::builder::Builder::new(
                    ironwood_padding.bundle_type(),
                    bundle_version,
                    bundle_version.default_flags(),
                    *a,
                )
                .expect("a transactional bundle type with default flags is always representable")
            }),
            BuildConfig::Coinbase { .. } | BuildConfig::V7Coinbase(_) => Some(
                orchard::builder::Builder::new(
                    orchard::builder::BundleType::Coinbase,
                    bundle_version,
                    orchard::bundle::Flags::SPENDS_DISABLED,
                    orchard::Anchor::empty_tree(),
                )
                .expect("spends-disabled flags are valid for an Ironwood coinbase bundle"),
            ),
        }
    }

    /// Returns `true` if this configuration is for building a coinbase transaction.
    pub fn is_coinbase(&self) -> bool {
        matches!(
            self,
            BuildConfig::Coinbase { .. } | BuildConfig::V7Coinbase(_)
        )
    }
}

fn orchard_action_count(
    builder: Option<&orchard::builder::Builder>,
) -> Result<usize, &'static str> {
    builder.map_or(Ok(0), orchard::builder::Builder::num_actions)
}

/// A builder for V6 (NU6.3 onward) transactions constructed as PCZTs with their
/// Orchard-family anchors DEFERRED to proving time, per [ZIP 374].
///
/// [`Builder`] requires each shielded pool's anchor in its [`BuildConfig`] and a Merkle
/// witness rooting to it for every spend it adds. This builder takes no anchors at all:
/// spends are added as bare `(fvk, note)` pairs through the `orchard` crate's own
/// deferred-anchor support ([`orchard::builder::Builder::new_with_anchor_deferred`]), and the
/// emitted PCZT carries ABSENT anchor and witness fields, which the PCZT Updater role
/// (`set_{orchard,ironwood}_anchor` / `set_*_spend_witnesses`) fills in at proving time,
/// after the transaction has been finalized and SIGNED. This is sound exactly for the V6
/// transaction format, whose txid and sighash exclude shielded anchors (they are
/// committed only by the authorizing-data digest), so neither the transaction id nor any
/// signature commits to the deferred values; [`Self::new`] refuses any earlier format.
/// The witness-to-anchor consistency check that [`Builder`] performs per spend at
/// add-spend time is performed instead by the PCZT Prover role, once the real anchor and
/// witnesses are present.
///
/// The builder is deliberately restricted to the two Orchard-family pools (Orchard and
/// Ironwood): their nullifiers are derived from the note alone, so a spend can be signed
/// before its witness is known. A Sapling nullifier commits to the note's tree position,
/// so Sapling spends can never defer their witnesses, and transparent inputs are out of
/// scope for the pre-signing flows this builder serves; use [`Builder`] for those.
///
/// [ZIP 374]: https://zips.z.cash/zip-0374
#[cfg(feature = "pczt")]
pub struct DeferredPcztBuilder<P> {
    params: P,
    tx_version: TxVersion,
    consensus_branch_id: BranchId,
    target_height: BlockHeight,
    expiry_height: BlockHeight,
    orchard_builder: orchard::builder::Builder,
    ironwood_builder: orchard::builder::Builder,
}

#[cfg(feature = "pczt")]
impl<P: consensus::Parameters> DeferredPcztBuilder<P> {
    /// Creates a builder targeting the block at `target_height`, with the given
    /// transactional bundle padding for each Orchard-family pool.
    ///
    /// The expiry height defaults to `target_height` plus the default transaction expiry
    /// delta; override it with [`Self::with_expiry_height`].
    ///
    /// Returns [`Error::AnchorDeferralUnsupported`] if the consensus branch in effect at
    /// `target_height` does not use the V6 transaction format, whose txid and sighash
    /// exclude shielded anchors; under any earlier format the anchors cannot outlive
    /// signing.
    pub fn new<FE>(
        params: P,
        target_height: BlockHeight,
        orchard_padding: BundlePadding,
        ironwood_padding: BundlePadding,
    ) -> Result<Self, Error<FE>> {
        let consensus_branch_id = BranchId::for_height(&params, target_height);
        let tx_version = TxVersion::suggested_for_branch(consensus_branch_id);
        if !tx_version.has_ironwood() {
            return Err(Error::AnchorDeferralUnsupported(tx_version));
        }
        let orchard_bundle_version =
            bundle_version_for_branch(consensus_branch_id, orchard::ValuePool::Orchard)
                .expect("a branch with the V6 format supports the Orchard pool");
        let orchard_builder = orchard::builder::Builder::new_with_anchor_deferred(
            orchard_padding.bundle_type(),
            orchard_bundle_version,
            orchard_bundle_version.default_flags(),
            orchard::bundle::TxVersion::V6,
        )
        .map_err(Error::OrchardBuild)?;
        let ironwood_bundle_version = orchard::bundle::BundleVersion::ironwood_v3();
        let ironwood_builder = orchard::builder::Builder::new_with_anchor_deferred(
            ironwood_padding.bundle_type(),
            ironwood_bundle_version,
            ironwood_bundle_version.default_flags(),
            orchard::bundle::TxVersion::V6,
        )
        .map_err(Error::IronwoodBuild)?;
        let expiry_height = target_height + default_tx_expiry_delta(&params, target_height);
        Ok(DeferredPcztBuilder {
            params,
            tx_version,
            consensus_branch_id,
            target_height,
            expiry_height,
            orchard_builder,
            ironwood_builder,
        })
    }

    /// Overrides the expiry height for the transaction under construction.
    ///
    /// A pre-signed transaction is often broadcast well after it is built, so the caller
    /// typically sets an expiry derived from the intended broadcast schedule rather than
    /// the build height; the signatures commit to it.
    pub fn with_expiry_height(mut self, expiry_height: BlockHeight) -> Self {
        self.expiry_height = expiry_height;
        self
    }

    /// Adds an Orchard note to be spent in this bundle, WITHOUT a witness: the witness,
    /// like the bundle's anchor, is installed at proving time through the PCZT Updater
    /// role.
    pub fn add_orchard_spend<FE>(
        &mut self,
        fvk: orchard::keys::FullViewingKey,
        note: orchard::Note,
    ) -> Result<(), Error<FE>> {
        self.orchard_builder.add_spend_unwitnessed(fvk, note)?;
        Ok(())
    }

    /// Adds an Orchard recipient to the transaction.
    pub fn add_orchard_output<FE>(
        &mut self,
        ovk: Option<orchard::keys::OutgoingViewingKey>,
        recipient: orchard::Address,
        value: Zatoshis,
        memo: MemoBytes,
    ) -> Result<(), Error<FE>> {
        self.orchard_builder
            .add_output(
                ovk,
                recipient,
                orchard::value::NoteValue::from_raw(value.into()),
                memo.into_bytes(),
            )
            .map_err(Error::OrchardRecipient)
    }

    /// Adds a wallet-controlled Orchard change output to the transaction.
    pub fn add_orchard_change_output<FE>(
        &mut self,
        fvk: orchard::keys::FullViewingKey,
        ovk: Option<orchard::keys::OutgoingViewingKey>,
        recipient: orchard::Address,
        value: Zatoshis,
        memo: MemoBytes,
    ) -> Result<(), Error<FE>> {
        self.orchard_builder
            .add_change_output(
                fvk,
                ovk,
                recipient,
                orchard::value::NoteValue::from_raw(value.into()),
                memo.into_bytes(),
            )
            .map_err(Error::OrchardRecipient)
    }

    /// Adds an Ironwood note to be spent in this bundle, WITHOUT a witness (see
    /// [`Self::add_orchard_spend`]).
    ///
    /// The note must use [`orchard::note::NoteVersion::V3`], the Ironwood note plaintext
    /// format.
    pub fn add_ironwood_spend<FE>(
        &mut self,
        fvk: orchard::keys::FullViewingKey,
        note: orchard::Note,
    ) -> Result<(), Error<FE>> {
        if note.version() != orchard::note::NoteVersion::V3 {
            return Err(Error::IronwoodSpendUnsupportedNoteVersion(note.version()));
        }
        self.ironwood_builder
            .add_spend_unwitnessed(fvk, note)
            .map_err(Error::IronwoodSpend)
    }

    /// Adds an Ironwood recipient to the transaction.
    ///
    /// This uses [`orchard::note::NoteVersion::V3`], the Ironwood note plaintext format.
    pub fn add_ironwood_output<FE>(
        &mut self,
        ovk: Option<orchard::keys::OutgoingViewingKey>,
        recipient: orchard::Address,
        value: Zatoshis,
        memo: MemoBytes,
    ) -> Result<(), Error<FE>> {
        self.ironwood_builder
            .add_output(
                ovk,
                recipient,
                orchard::value::NoteValue::from_raw(value.into()),
                memo.into_bytes(),
            )
            .map_err(Error::IronwoodRecipient)
    }

    /// Reports the calculated fee given the specified fee rule, as a function of the
    /// spends and outputs added so far (each pool's action count includes the padding its
    /// bundle type prescribes).
    pub fn get_fee<FR: FeeRule>(&self, fee_rule: &FR) -> Result<Zatoshis, FeeError<FR::Error>> {
        let orchard_actions = self
            .orchard_builder
            .num_actions()
            .map_err(FeeError::Bundle)?;
        let ironwood_actions = self
            .ironwood_builder
            .num_actions()
            .map_err(FeeError::Bundle)?;
        check_shielded_budget(
            &self.params,
            self.target_height,
            // This builder supports only Orchard and Ironwood, so both Sapling counts are zero.
            0,
            0,
            orchard_actions,
            ironwood_actions,
        )
        .map_err(FeeError::Bundle)?;
        fee_rule
            .fee_required(
                &self.params,
                self.target_height,
                core::iter::empty::<crate::transaction::fees::transparent::InputSize>(),
                core::iter::empty::<usize>(),
                0,
                0,
                orchard_actions,
                IronwoodFeeInputs::without_payloads(ironwood_actions),
            )
            .map_err(FeeError::FeeRule)
    }

    /// Builds the added spends and outputs into the parts of an unproven PCZT whose
    /// anchors and real-spend witnesses are ABSENT, deferred to proving time: pass the
    /// result to the PCZT Creator (`build_from_parts`), then finalize, sign, and — at
    /// proving time — install the real anchor and witnesses through the PCZT Updater
    /// role before proving.
    pub fn build_for_pczt<R: Rng + CryptoRng, FR: FeeRule>(
        self,
        mut rng: R,
        fee_rule: &FR,
    ) -> Result<PcztResult<P>, Error<FR::Error>> {
        let fee = self.get_fee(fee_rule).map_err(Error::Fee)?;

        // After fees are accounted for, the value balance of the transaction must be zero.
        let value_balance = [
            self.orchard_builder
                .value_balance::<ZatBalance>()
                .map_err(|_| BalanceError::Overflow)?,
            self.ironwood_builder
                .value_balance::<ZatBalance>()
                .map_err(|_| BalanceError::Overflow)?,
        ]
        .into_iter()
        .sum::<Option<ZatBalance>>()
        .ok_or(BalanceError::Overflow)?;
        let balance_after_fees = (value_balance - fee).ok_or(BalanceError::Underflow)?;
        match balance_after_fees.cmp(&ZatBalance::zero()) {
            Ordering::Less => {
                return Err(Error::InsufficientFunds(-balance_after_fees));
            }
            Ordering::Greater => {
                return Err(Error::ChangeRequired(balance_after_fees));
            }
            Ordering::Equal => (),
        };

        let (orchard_bundle, orchard_meta) = if self
            .orchard_builder
            .num_actions()
            .map_err(|e| Error::Fee(FeeError::Bundle(e)))?
            > 0
        {
            let (bundle, meta) = self
                .orchard_builder
                .build_for_pczt(&mut rng)
                .map_err(Error::OrchardBuild)?;
            (Some(bundle), meta)
        } else {
            (None, orchard::builder::BundleMetadata::empty())
        };
        let (ironwood_bundle, ironwood_meta) = if self
            .ironwood_builder
            .num_actions()
            .map_err(|e| Error::Fee(FeeError::Bundle(e)))?
            > 0
        {
            let (bundle, meta) = self
                .ironwood_builder
                .build_for_pczt(&mut rng)
                .map_err(Error::IronwoodBuild)?;
            (Some(bundle), meta)
        } else {
            (None, orchard::builder::BundleMetadata::empty())
        };

        Ok(PcztResult {
            pczt_parts: PcztParts {
                params: self.params,
                version: self.tx_version,
                consensus_branch_id: self.consensus_branch_id,
                lock_time: 0,
                expiry_height: self.expiry_height,
                fee,
                zip233_amount: Zatoshis::ZERO,
                transparent: None,
                sapling: None,
                orchard: orchard_bundle,
                ironwood: ironwood_bundle,
                pq_transparent: None,
            },
            sapling_meta: SaplingMetadata::empty(),
            orchard_meta,
            ironwood_meta,
        })
    }
}

/// The result of a transaction build operation, which includes the resulting transaction along
/// with metadata describing how spends and outputs were shuffled in creating the transaction's
/// shielded bundles.
#[derive(Debug)]
pub struct BuildResult {
    transaction: Transaction,
    sapling_meta: SaplingMetadata,
    orchard_meta: orchard::builder::BundleMetadata,
    ironwood_meta: orchard::builder::BundleMetadata,
}

impl BuildResult {
    /// Returns the transaction that was constructed by the builder.
    pub fn transaction(&self) -> &Transaction {
        &self.transaction
    }

    /// Returns the mapping from Sapling inputs and outputs to their randomized positions in the
    /// Sapling bundle in the newly constructed transaction.
    pub fn sapling_meta(&self) -> &SaplingMetadata {
        &self.sapling_meta
    }

    /// Returns the mapping from Orchard inputs and outputs to the randomized positions of the
    /// Actions that contain them in the Orchard bundle in the newly constructed transaction.
    pub fn orchard_meta(&self) -> &orchard::builder::BundleMetadata {
        &self.orchard_meta
    }

    /// Returns the mapping from Ironwood inputs and outputs to the randomized
    /// positions of the Actions that contain them in the Ironwood bundle in
    /// the newly constructed transaction.
    pub fn ironwood_meta(&self) -> &orchard::builder::BundleMetadata {
        &self.ironwood_meta
    }
}

/// The result of [`Builder::build_for_pczt`].
///
/// It includes the PCZT components along with metadata describing how spends and outputs
/// were shuffled in creating the transaction's shielded bundles.
#[cfg(feature = "pczt")]
#[derive(Debug)]
pub struct PcztResult<P: consensus::Parameters> {
    pub pczt_parts: PcztParts<P>,
    pub sapling_meta: SaplingMetadata,
    pub orchard_meta: orchard::builder::BundleMetadata,
    pub ironwood_meta: orchard::builder::BundleMetadata,
}

/// The components of a PCZT.
#[cfg(feature = "pczt")]
#[derive(Debug)]
pub struct PcztParts<P: consensus::Parameters> {
    pub params: P,
    pub version: TxVersion,
    pub consensus_branch_id: BranchId,
    pub lock_time: u32,
    pub expiry_height: BlockHeight,
    /// The explicit transaction fee in zatoshis.
    ///
    /// A v7 PCZT encodes this in `Global.fee` and carries its negation as the fee
    /// bundle's entry in `mValuePoolDeltas` ([ZIP 2002], [ZIP 374]).
    ///
    /// [ZIP 2002]: https://zips.z.cash/zip-2002
    /// [ZIP 374]: https://zips.z.cash/zip-0374
    pub fee: Zatoshis,
    /// The amount in zatoshis that the transaction removes from circulation under
    /// [ZIP 233]. Always zero before v7; a v7 PCZT encodes this in `Global.zip233_amount`
    /// and carries its negation as the NSM entry in `mValuePoolDeltas`.
    ///
    /// [ZIP 233]: https://zips.z.cash/zip-0233
    pub zip233_amount: Zatoshis,
    pub transparent: Option<transparent::pczt::Bundle>,
    pub sapling: Option<sapling::pczt::Bundle>,
    pub orchard: Option<orchard::pczt::Bundle>,
    pub ironwood: Option<orchard::pczt::Bundle>,
    /// The post-quantum inputs and outputs of the transparent bundle, which only a v7
    /// transaction carries.
    pub pq_transparent: Option<crate::transaction::pq::pczt::Bundle>,
}

/// Generates a [`Transaction`] from its inputs and outputs.
pub struct Builder<P, U> {
    params: P,
    proposed_version: Option<TxVersion>,
    branch: super::TransactionBranch,
    build_config: BuildConfig,
    target_height: BlockHeight,
    expiry_height: BlockHeight,
    transparent_builder: TransparentBuilder,
    sapling_builder: Option<sapling::builder::Builder>,
    orchard_builder: Option<orchard::builder::Builder>,
    ironwood_builder: Option<orchard::builder::Builder>,
    pq_builder: PqBuilder,
    zip233_amount: Zatoshis,
    _progress_notifier: U,
}

/// The post-quantum transparent inputs and outputs of a transaction under construction.
#[derive(Default)]
struct PqBuilder {
    inputs: Vec<PqInputInfo>,
    outputs: Vec<v7::PqTxOut>,
    /// Whether the caller asked for the inputs to share one authorization
    /// ([`Builder::share_pq_authorization`]). The builder never sets or clears this itself.
    shared: bool,
}

/// A post-quantum input to be signed by a single Bonsai key, or by the cosigners of a
/// threshold in a PCZT.
struct PqInputInfo {
    prevout: ::transparent::bundle::OutPoint,
    coin: v7::PqTxOut,
    spend: PqSpend,
    /// The spending script checked against the coin's commitment at insertion.
    body: Vec<u8>,
}

/// How the builder obtains authorization to spend a PQ coin.
enum PqSpend {
    Local(bonsai::SigningKey),
    External([u8; bonsai::PUBLIC_KEY_BYTES]),
    Threshold(Threshold),
}

impl PqSpend {
    fn body<FE>(&self, parameters: ParameterSet) -> Result<Vec<u8>, Error<FE>> {
        use ::transparent::pq::single_key;

        let body = match self {
            Self::Local(key) => single_key::body(parameters, &key.public_key()),
            Self::External(public_key) => single_key::body(parameters, public_key),
            Self::Threshold(threshold) => {
                if threshold.parameters() != parameters {
                    return Err(Error::PqInputKeyMismatch);
                }
                return Ok(threshold.body().0);
            }
        };
        body.map(|body| body.0)
            .map_err(|_| Error::PqInputKeyMismatch)
    }

    fn script_sig_len(&self, parameters: ParameterSet, body_len: usize) -> usize {
        match self {
            Self::Local(_) | Self::External(_) => {
                crate::transaction::pq::single_key_script_sig_len(parameters, body_len)
            }
            Self::Threshold(threshold) => threshold.script_sig_len(),
        }
    }
}

impl PqBuilder {
    fn is_empty(&self) -> bool {
        self.inputs.is_empty() && self.outputs.is_empty()
    }

    /// Records the input only after checking that its spend policy matches the coin.
    fn add_input<FE>(
        &mut self,
        spend: PqSpend,
        prevout: ::transparent::bundle::OutPoint,
        coin: v7::PqTxOut,
    ) -> Result<(), Error<FE>> {
        let body = spend.body(coin.parameters())?;
        if ::transparent::pq::output::commitment_to(&body) != *coin.commitment() {
            return Err(Error::PqInputKeyMismatch);
        }
        self.inputs.push(PqInputInfo {
            prevout,
            coin,
            spend,
            body,
        });
        Ok(())
    }

    /// Returns `true` if an input commits to a threshold, which only a PCZT can sign.
    #[cfg(all(feature = "circuits", feature = "wallet"))]
    fn has_threshold_input(&self) -> bool {
        self.inputs
            .iter()
            .any(|input| matches!(input.spend, PqSpend::Threshold(_)))
    }

    /// Builds the PCZT section of the bundle, or `None` if it has neither inputs nor
    /// outputs. When the inputs share one authorization, every input carries the shared
    /// authorization marker.
    #[cfg(feature = "pczt")]
    fn build_for_pczt(self) -> Option<crate::transaction::pq::pczt::Bundle> {
        use crate::transaction::pq::pczt::{
            Bundle, Input, Output, SHARED_AUTHORIZATION_KEY, SHARED_AUTHORIZATION_VALUE,
        };
        if self.is_empty() {
            return None;
        }
        let proprietary = || {
            let mut proprietary = alloc::collections::BTreeMap::new();
            if self.shared {
                proprietary.insert(
                    SHARED_AUTHORIZATION_KEY.into(),
                    SHARED_AUTHORIZATION_VALUE.to_vec(),
                );
            }
            proprietary
        };
        let inputs = self
            .inputs
            .into_iter()
            .map(|input| Input {
                prevout_txid: zcash_protocol::TxId::from_bytes(*input.prevout.hash()),
                prevout_index: input.prevout.n(),
                sequence: None,
                required_time_lock_time: None,
                required_height_lock_time: None,
                input_script: None,
                coin: input.coin,
                body: Some(input.body),
                partial_signatures: Default::default(),
                key_origins: Default::default(),
                proprietary: proprietary(),
            })
            .collect();
        let outputs = self
            .outputs
            .into_iter()
            .map(|txout| Output {
                txout,
                body: None,
                key_origins: Default::default(),
                user_address: None,
                proprietary: Default::default(),
            })
            .collect();
        Some(Bundle { inputs, outputs })
    }

    /// The position of the first input that the caller must sign, if any. When the inputs
    /// share one authorization only the first input is signed, so only its key counts.
    #[cfg(all(feature = "circuits", feature = "wallet"))]
    fn first_external_input(&self) -> Option<usize> {
        let signed = if self.shared { 1 } else { self.inputs.len() };
        self.inputs
            .iter()
            .take(signed)
            .position(|input| matches!(input.spend, PqSpend::External(_)))
    }

    /// The PQ inputs' and outputs' share of the transparent value balance: the value of
    /// the coins they spend less the value of the outputs.
    #[cfg(any(feature = "circuits", feature = "pczt"))]
    fn value_balance(&self) -> Result<ZatBalance, BalanceError> {
        let sum = |values: &mut dyn Iterator<Item = Zatoshis>| {
            values
                .map(ZatBalance::from)
                .sum::<Option<ZatBalance>>()
                .ok_or(BalanceError::Overflow)
        };
        (sum(&mut self.inputs.iter().map(|i| i.coin.value()))?
            - sum(&mut self.outputs.iter().map(|o| o.value()))?)
        .ok_or(BalanceError::Underflow)
    }

    /// The serialized size of each input that carries a `scriptSig`, as ZIP 317 counts it
    /// with the transparent inputs: its previous output, sequence number, `sighashInfo`
    /// and `scriptSig`. That is every input, or only the first when the inputs share one
    /// authorization.
    fn input_sizes(&self) -> impl Iterator<Item = usize> + '_ {
        let signed = if self.shared { 1 } else { self.inputs.len() };
        self.inputs.iter().take(signed).map(|input| {
            crate::transaction::pq::pq_input_size(
                input
                    .spend
                    .script_sig_len(input.coin.parameters(), input.body.len()),
            )
        })
    }

    /// The serialized size of each later input of a shared authorization, 43 bytes since
    /// its `scriptSig` is empty, which ZIP 317 counts at the legacy rate. Empty when the
    /// inputs do not share.
    fn shared_input_sizes(&self) -> impl Iterator<Item = usize> + '_ {
        let later = if self.shared {
            self.inputs.len().saturating_sub(1)
        } else {
            0
        };
        core::iter::repeat_n(crate::transaction::pq::pq_input_size(0), later)
    }

    /// The signing variant that the inputs select.
    #[cfg(feature = "circuits")]
    fn sighash_variant(&self) -> v7::PqSighashVariant {
        if self.shared {
            v7::PqSighashVariant::Shared
        } else {
            v7::PqSighashVariant::Individual
        }
    }

    /// Checks that the inputs can share one authorization in a transaction of consensus
    /// branch `branch` with `legacy_inputs` legacy transparent inputs. The builder gives
    /// every PQ input the final sequence number, so their sequence numbers always agree.
    fn check_shared(
        &self,
        branch: BranchId,
        legacy_inputs: usize,
    ) -> Result<(), v7::SharedPqError> {
        v7::pq::check_shared_layout(
            branch,
            legacy_inputs,
            self.inputs.iter().map(|_| (u32::MAX, None)),
        )?;
        v7::pq::check_shared_coins(self.inputs.iter().map(|input| &input.coin))
    }
}

/// The `scriptSig` an unsigned post-quantum input carries in the transparent
/// authorization state of a builder, if that state can have PQ inputs.
#[cfg(feature = "circuits")]
trait PqUnsigned: ::transparent::bundle::Authorization {
    fn unsigned_script_sig() -> Option<Self::ScriptSig>;
}

#[cfg(feature = "circuits")]
impl PqUnsigned for ::transparent::builder::Unauthorized {
    fn unsigned_script_sig() -> Option<Self::ScriptSig> {
        Some(())
    }
}

#[cfg(feature = "circuits")]
impl PqUnsigned for ::transparent::builder::Coinbase {
    fn unsigned_script_sig() -> Option<Self::ScriptSig> {
        // A coinbase transaction spends nothing.
        None
    }
}

impl<P, U> Builder<P, U> {
    /// Returns the network parameters that the builder has been configured for.
    pub fn params(&self) -> &P {
        &self.params
    }

    /// Returns the target height of the transaction under construction.
    pub fn target_height(&self) -> BlockHeight {
        self.target_height
    }

    /// Returns the set of transparent inputs currently committed to be consumed
    /// by the transaction.
    #[cfg(feature = "transparent-inputs")]
    pub fn transparent_inputs(&self) -> &[TransparentInputInfo] {
        self.transparent_builder.inputs()
    }

    /// Returns the set of transparent outputs currently set to be produced by
    /// the transaction.
    pub fn transparent_outputs(&self) -> &[TxOut] {
        self.transparent_builder.outputs()
    }

    /// Returns the set of Sapling inputs currently committed to be consumed
    /// by the transaction.
    pub fn sapling_inputs(&self) -> &[sapling::builder::SpendInfo] {
        self.sapling_builder
            .as_ref()
            .map_or_else(|| &[][..], |b| b.inputs())
    }

    /// Returns the set of Sapling outputs currently set to be produced by
    /// the transaction.
    pub fn sapling_outputs(&self) -> &[sapling::builder::OutputInfo] {
        self.sapling_builder
            .as_ref()
            .map_or_else(|| &[][..], |b| b.outputs())
    }

    /// From NU8 a wallet can send v5 unless the transaction needs Ironwood, or has a
    /// post-quantum input or output or a ZIP 233 removal, which need v7.
    #[cfg(any(feature = "circuits", feature = "pczt"))]
    fn transaction_version<FE>(&self) -> Result<TxVersion, Error<FE>> {
        if let Some(version) = self.proposed_version {
            Ok(version)
        } else if self.has_pq_parts()
            || !self.zip233_amount.is_zero()
            || self.has_ironwood_opaque_payloads()
        {
            Ok(TxVersion::V7)
        } else if matches!(self.branch.rules(), BranchId::Nu8 | BranchId::Nu9)
            && !self.build_config.is_coinbase()
            && orchard_action_count(self.ironwood_builder.as_ref())
                .map_err(|e| Error::Fee(FeeError::Bundle(e)))?
                == 0
        {
            Ok(TxVersion::V5)
        } else {
            Ok(TxVersion::suggested_for_branch(self.branch.rules()))
        }
    }

    /// Whether the transaction has a post-quantum transparent input or output. Only a v7
    /// transaction can carry one.
    fn has_pq_parts(&self) -> bool {
        !self.pq_builder.is_empty()
    }

    /// Whether the Ironwood bundle is of the opaque payload variant
    /// ([`Self::enable_ironwood_opaque_payloads`]). Only a v7 transaction can carry one.
    fn has_ironwood_opaque_payloads(&self) -> bool {
        self.ironwood_builder
            .as_ref()
            .is_some_and(|builder| builder.has_opaque_payloads())
    }

    /// Checks the rules for an Ironwood bundle of the opaque payload variant in a transaction of
    /// `version`: v7 in a consensus branch that
    /// activates the variant.
    fn check_ironwood_opaque_payloads(
        &self,
        version: Option<TxVersion>,
    ) -> Result<(), IronwoodOpaquePayloadError> {
        // The variant is allowed by the consensus rules in force, never by the wire branch
        // ID: a wallet-selected branch ID that is unknown here signs under NU8 rules.
        let rules = self.branch.rules();
        if !v7::BundleId::IRONWOOD_OPAQUE_PAYLOADS.is_active_in(rules) {
            return Err(IronwoodOpaquePayloadError::Inactive(rules));
        }
        match version {
            Some(version) if version != TxVersion::V7 => {
                Err(IronwoodOpaquePayloadError::RequiresV7(version))
            }
            _ => Ok(()),
        }
    }

    /// Checks that the given version supports all features required by the inputs and
    /// outputs already added to the builder.
    fn check_version_compatibility<FE>(&self, version: TxVersion) -> Result<(), Error<FE>> {
        // A v7 coinbase transaction states its height in a coinbase bundle, and an earlier
        // one in a coinbase input, so the coinbase configuration fixes the version.
        let coinbase_version_mismatch = match self.build_config {
            BuildConfig::Coinbase { .. } => version == TxVersion::V7,
            BuildConfig::V7Coinbase(_) => version != TxVersion::V7,
            BuildConfig::Standard { .. } => false,
        };
        if coinbase_version_mismatch {
            return Err(Error::CoinbaseVersionMismatch(version));
        }
        if !version.valid_in_branch(self.branch.rules()) {
            return Err(Error::TargetIncompatible(
                self.branch.rules(),
                version,
                None,
            ));
        }
        if version != TxVersion::V7 && self.has_pq_parts() {
            return Err(Error::PqRequiresV7(version));
        }
        if version != TxVersion::V7 && !self.zip233_amount.is_zero() {
            return Err(Error::Zip233RequiresV7(version));
        }
        if self.has_ironwood_opaque_payloads() {
            self.check_ironwood_opaque_payloads(Some(version))
                .map_err(Error::IronwoodOpaquePayloads)?;
        }
        if version == TxVersion::V7
            && !self.build_config.is_coinbase()
            && u32::from(self.expiry_height) > v7::MAX_V7_EXPIRY_HEIGHT
        {
            return Err(Error::InvalidExpiryHeight {
                expiry_height: self.expiry_height,
            });
        }

        let sapling_available = version.has_sapling() && self.branch.rules().has_sapling();
        if !sapling_available
            && (!self.sapling_inputs().is_empty() || !self.sapling_outputs().is_empty())
        {
            return Err(Error::TargetIncompatible(
                self.branch.rules(),
                version,
                Some(PoolType::SAPLING),
            ));
        }

        let orchard_available = version.has_orchard() && self.branch.rules().has_orchard();
        if !orchard_available
            && orchard_action_count(self.orchard_builder.as_ref())
                .map_err(|e| Error::Fee(FeeError::Bundle(e)))?
                > 0
        {
            return Err(Error::TargetIncompatible(
                self.branch.rules(),
                version,
                Some(PoolType::ORCHARD),
            ));
        }

        {
            // Ironwood is available only when the target version carries an Ironwood bundle
            // and the consensus branch is one in which Ironwood is active.
            let ironwood_branch =
                bundle_version_for_branch(self.branch.rules(), orchard::ValuePool::Ironwood)
                    .is_some();
            let ironwood_available = version.has_ironwood() && ironwood_branch;
            if !ironwood_available
                && orchard_action_count(self.ironwood_builder.as_ref())
                    .map_err(|e| Error::Fee(FeeError::Bundle(e)))?
                    > 0
            {
                return Err(Error::TargetIncompatible(
                    self.branch.rules(),
                    version,
                    None,
                ));
            }
        }

        Ok(())
    }

    /// Proposes a specific transaction version.
    ///
    /// Validates that the proposed version supports all features required by
    /// the inputs and outputs already added to the builder. Returns
    /// [`Error::TargetIncompatible`] if validation fails,
    /// [`Error::CoinbaseVersionMismatch`] if the coinbase configuration fixes another
    /// version, [`Error::PqRequiresV7`] if the transaction has a post-quantum input
    /// or output and the version is not v7, or [`Error::Zip233RequiresV7`] if it
    /// removes value from circulation and the version is not v7.
    ///
    /// The same validation is performed at build time to catch inputs/outputs
    /// added after this call.
    pub fn propose_version<FE>(&mut self, version: TxVersion) -> Result<(), Error<FE>> {
        self.check_version_compatibility(version)?;
        self.proposed_version = Some(version);
        Ok(())
    }
}

impl<P: consensus::Parameters> Builder<P, ()> {
    /// Creates a new `Builder` targeted for inclusion in the block with the given height,
    /// using default values for general transaction fields.
    ///
    /// # Default values
    ///
    /// The expiry height will be set to the given height plus the default transaction
    /// expiry delta (40 blocks before NU7 and 120 from NU7).
    pub fn new(params: P, target_height: BlockHeight, build_config: BuildConfig) -> Self {
        let consensus_branch_id = BranchId::for_height(&params, target_height);
        // Historical bundle versions remain available to readers; construction
        // is enabled only for the current proving protocol (NU6.3 onward).
        let bundle_version =
            bundle_version_for_branch(consensus_branch_id, orchard::ValuePool::Orchard);
        // Default transaction version for the branch (V6 from NU6.3 onward), except that a
        // v7 coinbase configuration is v7.
        let tx_version = match build_config {
            BuildConfig::V7Coinbase(_) => TxVersion::V7,
            _ => TxVersion::suggested_for_branch(consensus_branch_id),
        };

        let orchard_builder = bundle_version.and_then(|v| build_config.orchard_builder(v));

        // The Ironwood builder exists exactly when the branch's transaction version
        // carries an Ironwood bundle (V6, i.e. NU6.3 onward).
        let ironwood_builder = if tx_version.has_ironwood() {
            build_config.ironwood_builder()
        } else {
            None
        };

        // > [NU8 onward] A coinbase transaction MUST NOT contain any Sapling Output
        // > descriptions.
        let sapling_closed_to_coinbase = build_config.is_coinbase()
            && consensus::nu8_activation_height(&params).is_some_and(|h| h <= target_height);
        let sapling_builder = build_config
            .sapling_builder_config()
            .filter(|_| !sapling_closed_to_coinbase)
            .map(|(bundle_type, anchor)| {
                sapling::builder::Builder::new(
                    zip212_enforcement(&params, target_height),
                    bundle_type,
                    anchor,
                )
            });

        // # Consensus Rules
        //
        // > [NU5 onward] The `nExpiryHeight` field of a coinbase transaction MUST be equal to its
        // > block height.
        //
        // ## Notes
        //
        // We set the expiry height for coinbase txs to the block height regardless of the network
        // upgrade.
        let expiry_height = if build_config.is_coinbase() {
            target_height
        } else {
            target_height + default_tx_expiry_delta(&params, target_height)
        };

        Builder {
            params,
            proposed_version: matches!(build_config, BuildConfig::V7Coinbase(_))
                .then_some(TxVersion::V7),
            branch: consensus_branch_id.into(),
            build_config,
            target_height,
            expiry_height,
            transparent_builder: TransparentBuilder::empty(),
            sapling_builder,
            orchard_builder,
            ironwood_builder,
            pq_builder: PqBuilder::default(),
            zip233_amount: Zatoshis::ZERO,
            _progress_notifier: (),
        }
    }

    /// Sets the notifier channel, where progress of building the transaction is sent.
    ///
    /// An update is sent after every Sapling Spend or Output is computed, and the `u32`
    /// sent represents the total steps completed so far. It will eventually send number
    /// of spends + outputs. If there's an error building the transaction, the channel is
    /// closed.
    #[cfg(feature = "std")]
    pub fn with_progress_notifier(
        self,
        _progress_notifier: Sender<Progress>,
    ) -> Builder<P, Sender<Progress>> {
        Builder {
            params: self.params,
            proposed_version: self.proposed_version,
            branch: self.branch,
            build_config: self.build_config,
            target_height: self.target_height,
            expiry_height: self.expiry_height,
            transparent_builder: self.transparent_builder,
            sapling_builder: self.sapling_builder,
            orchard_builder: self.orchard_builder,
            ironwood_builder: self.ironwood_builder,
            pq_builder: self.pq_builder,
            zip233_amount: self.zip233_amount,
            _progress_notifier,
        }
    }
}

impl<P: consensus::Parameters, U> Builder<P, U> {
    /// Overrides the expiry height for the transaction under construction.
    ///
    /// For non-coinbase transactions, setting this to `BlockHeight::from(0)`
    /// disables transaction expiry. Coinbase builders reject overridden expiry
    /// heights that do not match the target block height.
    ///
    /// Disabling expiry by setting the height to `BlockHeight::from(0)` is not
    /// recommended: non-expiring transactions are not yet well tested
    /// end-to-end and are known to cause bugs elsewhere in the stack. Callers
    /// should avoid a zero expiry height unless they specifically need it.
    pub fn with_expiry_height(mut self, expiry_height: BlockHeight) -> Self {
        self.expiry_height = expiry_height;
        self
    }

    /// Verifies that a coinbase transaction's expiry height matches its target
    /// block height, as required for coinbase transactions.
    #[cfg(any(feature = "circuits", feature = "pczt"))]
    fn check_coinbase_expiry_height<FE>(&self) -> Result<(), Error<FE>> {
        if self.build_config.is_coinbase() && self.expiry_height != self.target_height {
            Err(Error::CoinbaseExpiryHeightMismatch {
                target_height: self.target_height,
                expiry_height: self.expiry_height,
            })
        } else {
            Ok(())
        }
    }

    /// Refuses Sapling outputs worth more than the Sapling spends from NU8, where
    /// ZIP 219 closes the Sapling pool to deposits in every transaction version.
    #[cfg(any(feature = "circuits", feature = "pczt"))]
    fn check_sapling_deposits<FE>(&self) -> Result<(), Error<FE>> {
        // > [NU8 onward] v^SaplingPoolBalance MUST be nonnegative.
        let sapling_balance = self
            .sapling_builder
            .as_ref()
            .map_or(Ok(0), |builder| builder.try_value_balance::<i64>())?;
        if sapling_balance < 0
            && consensus::nu8_activation_height(&self.params)
                .is_some_and(|h| h <= self.target_height)
        {
            Err(Error::SaplingDeposit)
        } else {
            Ok(())
        }
    }

    /// Adds an Orchard note to be spent in this bundle.
    ///
    /// Returns an error if the given Merkle path does not have the required anchor for
    /// the given note.
    pub fn add_orchard_spend<FE>(
        &mut self,
        fvk: orchard::keys::FullViewingKey,
        note: orchard::Note,
        merkle_path: orchard::tree::MerklePath,
    ) -> Result<(), Error<FE>> {
        if let Some(builder) = self.orchard_builder.as_mut() {
            builder.add_spend(fvk, note, merkle_path)?;
            Ok(())
        } else {
            Err(Error::OrchardBuilderNotAvailable)
        }
    }

    /// Adds an Orchard recipient to the transaction.
    pub fn add_orchard_output<FE>(
        &mut self,
        ovk: Option<orchard::keys::OutgoingViewingKey>,
        recipient: orchard::Address,
        value: Zatoshis,
        memo: MemoBytes,
    ) -> Result<(), Error<FE>> {
        self.orchard_builder
            .as_mut()
            .ok_or(Error::OrchardBuilderNotAvailable)?
            .add_output(
                ovk,
                recipient,
                orchard::value::NoteValue::from_raw(value.into()),
                memo.into_bytes(),
            )
            .map_err(Error::OrchardRecipient)
    }

    /// Adds a wallet-controlled Orchard change output to the transaction.
    ///
    /// Returns [`Error::OrchardBuilderNotAvailable`] if this builder is not
    /// configured with an Orchard bundle builder. Returns
    /// [`Error::OrchardRecipient`] if the Orchard builder rejects the recipient
    /// or cannot construct the output.
    pub fn add_orchard_change_output<FE>(
        &mut self,
        fvk: orchard::keys::FullViewingKey,
        ovk: Option<orchard::keys::OutgoingViewingKey>,
        recipient: orchard::Address,
        value: Zatoshis,
        memo: MemoBytes,
    ) -> Result<(), Error<FE>> {
        self.orchard_builder
            .as_mut()
            .ok_or(Error::OrchardBuilderNotAvailable)?
            .add_change_output(
                fvk,
                ovk,
                recipient,
                orchard::value::NoteValue::from_raw(value.into()),
                memo.into_bytes(),
            )
            .map_err(Error::OrchardRecipient)
    }

    /// Adds an Ironwood note to be spent in this bundle.
    ///
    /// The note must use [`orchard::note::NoteVersion::V3`], the Ironwood
    /// note plaintext format.
    ///
    /// Returns an error if the given note has an unsupported version, or if
    /// the given Merkle path does not have the required Ironwood anchor for the
    /// note.
    pub fn add_ironwood_spend<FE>(
        &mut self,
        fvk: orchard::keys::FullViewingKey,
        note: orchard::Note,
        merkle_path: orchard::tree::MerklePath,
    ) -> Result<(), Error<FE>> {
        let builder = self
            .ironwood_builder
            .as_mut()
            .ok_or(Error::IronwoodBuilderNotAvailable)?;

        if note.version() != orchard::note::NoteVersion::V3 {
            return Err(Error::IronwoodSpendUnsupportedNoteVersion(note.version()));
        }

        builder
            .add_spend(fvk, note, merkle_path)
            .map_err(Error::IronwoodSpend)?;
        Ok(())
    }

    /// Adds an Ironwood recipient to the transaction.
    ///
    /// This uses [`orchard::note::NoteVersion::V3`], the Ironwood note
    /// plaintext format.
    ///
    /// Coinbase outputs always use the all-zero outgoing viewing key required by ZIP 213.
    pub fn add_ironwood_output<FE>(
        &mut self,
        ovk: Option<orchard::keys::OutgoingViewingKey>,
        recipient: orchard::Address,
        value: Zatoshis,
        memo: MemoBytes,
    ) -> Result<(), Error<FE>> {
        let ovk = if self.build_config.is_coinbase() {
            Some(orchard::keys::OutgoingViewingKey::from([0; 32]))
        } else {
            ovk
        };
        self.ironwood_builder
            .as_mut()
            .ok_or(Error::IronwoodBuilderNotAvailable)?
            .add_output(
                ovk,
                recipient,
                orchard::value::NoteValue::from_raw(value.into()),
                memo.into_bytes(),
            )
            .map_err(Error::IronwoodRecipient)
    }

    /// Adds an Ironwood recipient whose `encCiphertext` and `outCiphertext` are
    /// encrypted under hybrid keys bound to its action's opaque payload, `contribution`,
    /// and `context`.
    ///
    /// The caller must also call [`Self::enable_ironwood_opaque_payloads`] supplying the
    /// corresponding opaque payload at this output's insertion index (before change
    /// outputs).
    ///
    /// Coinbase outputs always use the all-zero outgoing viewing key required by ZIP 213.
    pub fn add_ironwood_hybrid_output<FE>(
        &mut self,
        ovk: Option<orchard::keys::OutgoingViewingKey>,
        recipient: orchard::Address,
        value: Zatoshis,
        memo: MemoBytes,
        contribution: orchard::note_encryption::HybridContribution,
        context: orchard::note_encryption::HybridContext,
    ) -> Result<(), Error<FE>> {
        let ovk = if self.build_config.is_coinbase() {
            Some(orchard::keys::OutgoingViewingKey::from([0; 32]))
        } else {
            ovk
        };
        self.ironwood_builder
            .as_mut()
            .ok_or(Error::IronwoodBuilderNotAvailable)?
            .add_hybrid_output(
                ovk,
                recipient,
                orchard::value::NoteValue::from_raw(value.into()),
                memo.into_bytes(),
                contribution,
                context,
            )
            .map_err(Error::IronwoodRecipient)
    }

    /// Adds a wallet-controlled Ironwood change output whose `encCiphertext` and
    /// `outCiphertext` are encrypted under hybrid keys bound to its action's opaque
    /// payload, `contribution`, and `context`.
    ///
    /// The caller must also call [`Self::enable_ironwood_opaque_payloads`] supplying the
    /// corresponding opaque payload at this change output's insertion index (after plain
    /// outputs).
    #[allow(clippy::too_many_arguments)]
    pub fn add_ironwood_hybrid_change_output<FE>(
        &mut self,
        fvk: orchard::keys::FullViewingKey,
        ovk: Option<orchard::keys::OutgoingViewingKey>,
        recipient: orchard::Address,
        value: Zatoshis,
        memo: MemoBytes,
        contribution: orchard::note_encryption::HybridContribution,
        context: orchard::note_encryption::HybridContext,
    ) -> Result<(), Error<FE>> {
        self.ironwood_builder
            .as_mut()
            .ok_or(Error::IronwoodBuilderNotAvailable)?
            .add_hybrid_change_output(
                fvk,
                ovk,
                recipient,
                orchard::value::NoteValue::from_raw(value.into()),
                memo.into_bytes(),
                contribution,
                context,
            )
            .map_err(Error::IronwoodRecipient)
    }

    /// Enables Ironwood variant 2 in a v7 transaction ([ZIP 248] bundle type 4).
    /// [`orchard::builder::opaque_payloads::OutputPayloads`] assigns caller-supplied
    /// payloads to requested outputs and fills the remaining actions.
    ///
    /// Under ZIP 317 each action pays one extra logical action
    /// per started 500 bytes of its opaque payload
    /// ([`crate::transaction::fees::zip317::ironwood_logical_actions`]).
    ///
    /// The transaction is then built as v7. Requested outputs are numbered as
    /// [`orchard::builder::BundleMetadata::output_action_index`] numbers them, which maps
    /// each to its action in the built bundle.
    ///
    /// # Errors
    ///
    /// Returns [`Error::IronwoodOpaquePayloads`] for a consensus branch
    /// that does not activate the variant, or a proposed version other than v7 (here or
    /// at build time), and [`Error::IronwoodBuilderNotAvailable`] if the transaction can
    /// have no Ironwood bundle. `Builder::build_for_pczt` refuses a transaction with
    /// opaque payloads.
    ///
    /// [ZIP 248]: https://zips.z.cash/zip-0248
    pub fn enable_ironwood_opaque_payloads<FE>(
        &mut self,
        payloads: orchard::builder::opaque_payloads::OutputPayloads,
    ) -> Result<(), Error<FE>> {
        self.check_ironwood_opaque_payloads(self.proposed_version)
            .map_err(Error::IronwoodOpaquePayloads)?;
        self.ironwood_builder
            .as_mut()
            .ok_or(Error::IronwoodBuilderNotAvailable)?
            .enable_opaque_payloads(payloads)
            .map_err(Error::IronwoodBuild)
    }

    /// Adds a Sapling note to be spent in this transaction.
    ///
    /// Returns an error if the given Merkle path does not have the same anchor as the
    /// paths for previous Sapling notes.
    pub fn add_sapling_spend<FE>(
        &mut self,
        fvk: sapling::keys::FullViewingKey,
        note: Note,
        merkle_path: sapling::MerklePath,
    ) -> Result<(), Error<FE>> {
        if let Some(builder) = self.sapling_builder.as_mut() {
            builder.add_spend(fvk, note, merkle_path)?;
            Ok(())
        } else {
            Err(Error::SaplingBuilderNotAvailable)
        }
    }

    /// Adds a Sapling address to send funds to.
    ///
    /// Coinbase outputs always use the all-zero outgoing viewing key required by ZIP 213.
    pub fn add_sapling_output<FE>(
        &mut self,
        ovk: Option<sapling::keys::OutgoingViewingKey>,
        to: PaymentAddress,
        value: Zatoshis,
        memo: MemoBytes,
    ) -> Result<(), Error<FE>> {
        let ovk = if self.build_config.is_coinbase() {
            Some(sapling::keys::OutgoingViewingKey([0; 32]))
        } else {
            ovk
        };
        self.sapling_builder
            .as_mut()
            .ok_or(Error::SaplingBuilderNotAvailable)?
            .add_output(
                ovk,
                to,
                sapling::value::NoteValue::from_raw(u64::from(value)),
                memo.into_bytes(),
            )
            .map_err(Error::SaplingBuild)
    }

    /// Adds a transparent coin to be spent in this transaction.
    ///
    /// This cannot refuse an input. If a post-quantum input spends the same outpoint, the
    /// build returns [`Error::PqInputDuplicatePrevout`].
    #[cfg(feature = "transparent-inputs")]
    pub fn add_transparent_input(&mut self, input: TransparentInputInfo) {
        self.transparent_builder.add_input(input)
    }

    /// Adds a transparent P2PKH coin to be spent in this transaction.
    ///
    /// Returns [`transparent::builder::Error::DuplicatePrevout`] if a post-quantum input
    /// added before spends `utxo`.
    #[cfg(feature = "transparent-inputs")]
    pub fn add_transparent_p2pkh_input(
        &mut self,
        pubkey: secp256k1::PublicKey,
        utxo: transparent::bundle::OutPoint,
        coin: TxOut,
    ) -> Result<(), transparent::builder::Error> {
        self.check_legacy_prevout(&utxo)?;
        self.transparent_builder.add_p2pkh_input(pubkey, utxo, coin)
    }

    /// Adds a transparent P2SH coin to be spent in this transaction.
    ///
    /// Returns [`transparent::builder::Error::DuplicatePrevout`] if a post-quantum input
    /// added before spends `utxo`.
    #[cfg(feature = "transparent-inputs")]
    pub fn add_transparent_p2sh_input(
        &mut self,
        redeem_script: script::FromChain,
        utxo: transparent::bundle::OutPoint,
        coin: TxOut,
    ) -> Result<(), transparent::builder::Error> {
        self.check_legacy_prevout(&utxo)?;
        self.transparent_builder
            .add_p2sh_input(redeem_script, utxo, coin)
    }

    /// Checks that no post-quantum input added before spends `prevout`, the outpoint of a
    /// new transparent input. [`Self::check_pq_prevout`] covers the other order.
    #[cfg(feature = "transparent-inputs")]
    fn check_legacy_prevout(
        &self,
        prevout: &transparent::bundle::OutPoint,
    ) -> Result<(), transparent::builder::Error> {
        if self
            .pq_builder
            .inputs
            .iter()
            .any(|input| input.prevout == *prevout)
        {
            return Err(transparent::builder::Error::DuplicatePrevout(
                prevout.clone(),
            ));
        }
        Ok(())
    }

    /// Adds a transparent address to send funds to.
    pub fn add_transparent_output(
        &mut self,
        to: &TransparentAddress,
        value: Zatoshis,
    ) -> Result<(), transparent::builder::Error> {
        self.transparent_builder.add_output(to, value)
    }

    /// Adds a post-quantum output committing to `commitment` under `parameters`, to the
    /// post-quantum output list of the transaction's transparent bundle.
    ///
    /// Only a v7 transaction can carry one, so the builder then selects v7 by default and
    /// refuses another proposed version with [`Error::PqRequiresV7`]. A v7 coinbase
    /// transaction may pay one.
    pub fn add_transparent_pq_output<FE>(
        &mut self,
        parameters: transparent::pq::ParameterSet,
        commitment: &[u8; 32],
        value: Zatoshis,
    ) -> Result<(), Error<FE>> {
        self.pq_builder
            .outputs
            .push(v7::PqTxOut::new(value, parameters, *commitment));
        Ok(())
    }

    /// Sets the value the transaction removes from circulation under ZIP 233, replacing
    /// any value set before. The transaction's inputs pay for it as they pay for an
    /// output.
    ///
    /// Only a v7 transaction can remove value, so a nonzero amount makes the builder
    /// select v7 by default and refuse another proposed version with
    /// [`Error::Zip233RequiresV7`]. A v7 PCZT can't carry a removal.
    pub fn set_zip233_amount(&mut self, amount: Zatoshis) {
        self.zip233_amount = amount;
    }

    /// Adds a post-quantum input spending `coin`, the PQ output at `utxo`, to the
    /// post-quantum input list of the transaction's transparent bundle. The coin must commit
    /// to the single-key script of `signing_key`. With [`Self::share_pq_authorization`],
    /// the builder uses only the first post-quantum input's key.
    ///
    /// Only a v7 transaction can carry one, as for [`Self::add_transparent_pq_output`], and
    /// a coinbase transaction cannot. Returns [`Error::PqInputKeyMismatch`] if the coin
    /// does not commit to the key's single-key script under its parameter set,
    /// [`Error::PqInputNullPrevout`] if `utxo` is the null outpoint, and
    /// [`Error::PqInputDuplicatePrevout`] if an input added before spends `utxo`.
    pub fn add_transparent_pq_input<FE>(
        &mut self,
        signing_key: transparent::pq::bonsai::SigningKey,
        utxo: transparent::bundle::OutPoint,
        coin: v7::PqTxOut,
    ) -> Result<(), Error<FE>> {
        self.check_pq_prevout(&utxo)?;
        self.pq_builder
            .add_input(PqSpend::Local(signing_key), utxo, coin)
    }

    /// Adds a post-quantum input spending `coin`, the PQ output at `utxo`, by public key
    /// alone, for example when using a hardware signer. The coin must commit to the
    /// single-key script of `public_key`, as for [`Self::add_transparent_pq_input`].
    ///
    /// By default, `Self::build_for_pq_signing` returns a [`PqSigningRequest`] for each
    /// input added this way. With [`Self::share_pq_authorization`], only the first
    /// post-quantum input needs a signature. If you supplied its signing key, `Self::build`
    /// can sign even when you added later inputs by public key alone.
    ///
    /// Returns [`Error::PqInputKeyMismatch`] if the coin does not commit to the
    /// key's single-key script under its parameter set, or if `public_key` is not that
    /// parameter set's public-key length. Returns
    /// [`Error::PqInputNullPrevout`] and [`Error::PqInputDuplicatePrevout`] as
    /// [`Self::add_transparent_pq_input`] does.
    pub fn add_transparent_pq_input_external<FE>(
        &mut self,
        public_key: &[u8],
        utxo: transparent::bundle::OutPoint,
        coin: v7::PqTxOut,
    ) -> Result<(), Error<FE>> {
        self.check_pq_prevout(&utxo)?;
        let public_key = public_key
            .try_into()
            .map_err(|_| Error::PqInputKeyMismatch)?;
        self.pq_builder
            .add_input(PqSpend::External(public_key), utxo, coin)
    }

    /// Adds a post-quantum input spending `coin`, the PQ output at `utxo`, which must
    /// commit to `threshold`'s body under its parameter set.
    ///
    /// The cosigners of the threshold each sign a copy of the PCZT, and the Combiner and
    /// Spend Finalizer put their signatures together, so only `Self::build_for_pczt` can
    /// build a transaction with such an input: `Self::build` and
    /// `Self::build_for_pq_signing` return [`Error::PqThresholdInputNeedsPczt`]. The fee
    /// pays for an input script with as many signatures as the threshold requires.
    ///
    /// Returns [`Error::PqInputKeyMismatch`] if the coin does not commit to the
    /// threshold's body under its parameter set, and [`Error::PqInputNullPrevout`] and
    /// [`Error::PqInputDuplicatePrevout`] as [`Self::add_transparent_pq_input`] does.
    pub fn add_transparent_pq_threshold_input<FE>(
        &mut self,
        threshold: &transparent::pq::threshold::Threshold,
        utxo: transparent::bundle::OutPoint,
        coin: v7::PqTxOut,
    ) -> Result<(), Error<FE>> {
        self.check_pq_prevout(&utxo)?;
        self.pq_builder
            .add_input(PqSpend::Threshold(threshold.clone()), utxo, coin)
    }

    /// Checks that a post-quantum input may spend `prevout`: it is not the null outpoint,
    /// and no legacy or post-quantum input added before spends it.
    ///
    /// A transaction that spends one outpoint twice is invalid, so each signature made for
    /// it would spend part of a key's signing budget for nothing. A legacy input added
    /// after this one is outside this check: [`Self::check_legacy_prevout`] and
    /// [`Self::check_pq_prevouts`] cover it.
    fn check_pq_prevout<FE>(
        &self,
        prevout: &transparent::bundle::OutPoint,
    ) -> Result<(), Error<FE>> {
        if *prevout == transparent::bundle::OutPoint::NULL {
            return Err(Error::PqInputNullPrevout);
        }
        #[cfg(feature = "transparent-inputs")]
        let legacy = self
            .transparent_builder
            .inputs()
            .iter()
            .map(|input| input.outpoint());
        #[cfg(not(feature = "transparent-inputs"))]
        let legacy = core::iter::empty();
        if legacy
            .chain(self.pq_builder.inputs.iter().map(|input| &input.prevout))
            .any(|spent| spent == prevout)
        {
            return Err(Error::PqInputDuplicatePrevout(prevout.clone()));
        }
        Ok(())
    }

    /// Checks, before the build signs anything, that no two inputs of which one is
    /// post-quantum spend one outpoint. `Self::add_transparent_input` cannot refuse a
    /// legacy input at the outpoint of a post-quantum input added before it.
    #[cfg(any(feature = "circuits", feature = "pczt"))]
    fn check_pq_prevouts<FE>(&self) -> Result<(), Error<FE>> {
        if self.pq_builder.inputs.is_empty() {
            return Ok(());
        }
        let mut spent = alloc::collections::BTreeSet::new();
        #[cfg(feature = "transparent-inputs")]
        spent.extend(
            self.transparent_builder
                .inputs()
                .iter()
                .map(|input| input.outpoint()),
        );
        match self
            .pq_builder
            .inputs
            .iter()
            .find(|input| !spent.insert(&input.prevout))
        {
            Some(input) => Err(Error::PqInputDuplicatePrevout(input.prevout.clone())),
            None => Ok(()),
        }
    }

    /// Asks for the post-quantum inputs to share one authorization (sighash variant 1).
    ///
    /// The first PQ input then carries the only `scriptSig`, whose signatures sign one
    /// digest that commits to every input, and every later input carries an empty
    /// `scriptSig`. The fee counts the first input at its full size and each later one at
    /// 43 bytes ([`shared_pq_inputs_size`] gives their total size), and ZIP 317 counts
    /// those later bytes at the legacy input rate, so call this after adding every input
    /// and before computing the fee.
    ///
    /// A single-key spend needs one signature over the shared digest
    /// ([`V7SignatureHashes::shared_pq_signature_hash`]). A threshold spend still needs
    /// the required number of cosigners to sign that digest through a PCZT.
    ///
    /// Returns an error, and leaves the builder as it was, if the transaction cannot share
    /// one authorization: [`v7::SharedPqError::InactiveBranch`] if the target height's
    /// consensus branch is not NU9, [`v7::SharedPqError::InputCount`] unless it has at least
    /// two PQ inputs, [`v7::SharedPqError::LegacyInputs`] if it
    /// has a legacy transparent input, [`v7::SharedPqError::UnsupportedCoin`] for a coin
    /// that is not a format 0, Bonsai coin, and [`v7::SharedPqError::CoinMismatch`] for a
    /// coin locked differently from the first input's. The builder never falls back to
    /// separate authorizations on its own: after an error the caller decides whether to
    /// build without sharing.
    ///
    /// The builder checks this again when it computes the fee and when it builds, so an
    /// input added afterwards that breaks a condition makes [`Self::get_fee`] fail and
    /// every build return [`Error::SharedPqAuthorization`].
    ///
    /// [`shared_pq_inputs_size`]: crate::transaction::pq::shared_pq_inputs_size
    /// [`V7SignatureHashes::shared_pq_signature_hash`]: crate::transaction::sighash::V7SignatureHashes::shared_pq_signature_hash
    pub fn share_pq_authorization(&mut self) -> Result<(), v7::SharedPqError> {
        self.check_shared_pq_authorization()?;
        self.pq_builder.shared = true;
        Ok(())
    }

    /// Whether [`Self::share_pq_authorization`] asked for the post-quantum inputs to share
    /// one authorization.
    pub fn shares_pq_authorization(&self) -> bool {
        self.pq_builder.shared
    }

    /// Checks that the post-quantum inputs added so far can share one authorization.
    fn check_shared_pq_authorization(&self) -> Result<(), v7::SharedPqError> {
        #[cfg(feature = "transparent-inputs")]
        let legacy_inputs = self.transparent_builder.inputs().len();
        #[cfg(not(feature = "transparent-inputs"))]
        let legacy_inputs = 0;
        self.pq_builder
            .check_shared(self.branch.rules(), legacy_inputs)
    }

    /// If the caller asked for shared authorization, checks that the transaction still
    /// allows it.
    #[cfg(any(feature = "circuits", feature = "pczt"))]
    fn check_requested_sharing<FE>(&self) -> Result<(), Error<FE>> {
        if self.pq_builder.shared {
            self.check_shared_pq_authorization()
                .map_err(Error::SharedPqAuthorization)?;
        }
        Ok(())
    }

    /// Adds a transparent "null data" (OP_RETURN) output with the given data payload.
    pub fn add_transparent_null_data_output<FE>(&mut self, data: &[u8]) -> Result<(), Error<FE>> {
        self.transparent_builder
            .add_null_data_output(data)
            .map_err(Error::TransparentBuild)
    }

    fn check_shielded_budget(&self) -> Result<(), &'static str> {
        let (spends, outputs) = self
            .sapling_builder
            .as_ref()
            .zip(self.build_config.sapling_builder_config())
            .map_or(Ok::<_, &'static str>((0, 0)), |(b, (kind, _))| {
                Ok((
                    kind.num_spends(b.inputs().len())?,
                    kind.num_outputs(b.inputs().len(), b.outputs().len())?,
                ))
            })?;
        check_shielded_budget(
            &self.params,
            self.target_height,
            spends,
            outputs,
            orchard_action_count(self.orchard_builder.as_ref())?,
            orchard_action_count(self.ironwood_builder.as_ref())?,
        )
    }

    /// Derives the parts of a v7 transaction that earlier versions lack: the value pool
    /// deltas that no bundle carries as its value balance, and the coinbase bundle.
    ///
    /// For a coinbase transaction this also checks that its outputs pay exactly what its
    /// coinbase and fee bundles contribute, so that the deltas balance.
    #[cfg(any(feature = "circuits", feature = "pczt"))]
    fn v7_fields<FE>(&self, fee: Option<Zatoshis>) -> Result<v7::V7Fields, Error<FE>> {
        #[cfg(feature = "transparent-inputs")]
        {
            let inputs = self.transparent_builder.inputs().len();
            // A v7 coinbase transaction spends nothing: its coinbase bundle replaces the
            // coinbase input.
            if matches!(self.build_config, BuildConfig::V7Coinbase(_)) && inputs > 0 {
                return Err(Error::Coinbase(coinbase::Error::UnexpectedInputs));
            }
            // Each v7 signature commits to its input's position in two bytes.
            if inputs > usize::from(u16::MAX) + 1 {
                return Err(Error::Sighash(SighashError::IndexOutOfRange));
            }
        }
        let pq_inputs = self.pq_builder.inputs.len();
        // A v7 coinbase transaction spends nothing.
        if matches!(self.build_config, BuildConfig::V7Coinbase(_)) && pq_inputs > 0 {
            return Err(Error::Coinbase(coinbase::Error::UnexpectedInputs));
        }
        // Each PQ signature also commits to its input's position in two bytes.
        if pq_inputs > usize::from(u16::MAX) + 1 {
            return Err(Error::Sighash(SighashError::IndexOutOfRange));
        }
        // Legacy and post-quantum inputs and outputs share the transparent delta.
        let transparent = (self.transparent_builder.value_balance()?
            + self.pq_builder.value_balance()?)
        .ok_or(BalanceError::Overflow)?;
        match &self.build_config {
            BuildConfig::Standard { .. } => Ok(v7::V7Fields {
                value_deltas: v7::ValueDeltas {
                    transparent,
                    fee: -ZatBalance::from(fee.expect("a standard transaction pays a fee")),
                    nsm: -ZatBalance::from(self.zip233_amount),
                    ..v7::ValueDeltas::default()
                },
                coinbase_bundle: None,
            }),
            BuildConfig::V7Coinbase(config) => {
                let coinbase_bundle = v7::CoinbaseBundle::new(
                    self.target_height,
                    config.block_subsidy,
                    config.lockbox_deposits.clone(),
                    config.coinbase_data.clone(),
                    config.miner_poll.clone(),
                )
                .map_err(Error::V7Coinbase)?;
                // ZIP 248: the coinbase bundle contributes the subsidy less the lockbox
                // deposits and the ZIP 235 fee contribution, and the fee bundle the gross
                // fees.
                let coinbase = (ZatBalance::from(config.block_subsidy)
                    - ZatBalance::from(coinbase_bundle.lockbox_total())
                    - ZatBalance::from(v7::nsm_fee_contribution(config.fees)))
                .ok_or(BalanceError::Underflow)?;
                let fee = ZatBalance::from(config.fees);
                let balance =
                    (self.value_balance()? + coinbase + fee).ok_or(BalanceError::Overflow)?;
                match balance.cmp(&ZatBalance::zero()) {
                    Ordering::Less => return Err(Error::InsufficientFunds(-balance)),
                    Ordering::Greater => return Err(Error::ChangeRequired(balance)),
                    Ordering::Equal => (),
                }
                Ok(v7::V7Fields {
                    value_deltas: v7::ValueDeltas {
                        transparent,
                        coinbase,
                        fee,
                        nsm: -ZatBalance::from(self.zip233_amount),
                        ..v7::ValueDeltas::default()
                    },
                    coinbase_bundle: Some(coinbase_bundle),
                })
            }
            BuildConfig::Coinbase { .. } => Err(Error::CoinbaseVersionMismatch(TxVersion::V7)),
        }
    }

    /// Returns the sum of the transparent, post-quantum, Sapling, Orchard, and Ironwood
    /// value balances, less the value the transaction removes from circulation.
    #[cfg(any(feature = "circuits", feature = "pczt"))]
    fn value_balance<FE>(&self) -> Result<ZatBalance, Error<FE>> {
        let value_balances = [
            -ZatBalance::from(self.zip233_amount),
            self.transparent_builder.value_balance()?,
            self.pq_builder.value_balance()?,
            ZatBalance::from_i64(
                self.sapling_builder
                    .as_ref()
                    .map_or(Ok(0), |builder| builder.try_value_balance::<i64>())?,
            )?,
            self.orchard_builder.as_ref().map_or_else(
                || Ok(ZatBalance::zero()),
                |builder| {
                    builder
                        .value_balance::<ZatBalance>()
                        .map_err(|_| BalanceError::Overflow)
                },
            )?,
            self.ironwood_builder.as_ref().map_or_else(
                || Ok(ZatBalance::zero()),
                |builder| {
                    builder
                        .value_balance::<ZatBalance>()
                        .map_err(|_| BalanceError::Overflow)
                },
            )?,
        ];

        value_balances
            .into_iter()
            .sum::<Option<_>>()
            .ok_or(Error::Balance(BalanceError::Overflow))
    }

    /// Reports the calculated fee given the specified fee rule.
    ///
    /// This fee is a function of the spends and outputs that have been added to the builder,
    /// pursuant to the specified [`FeeRule`].
    ///
    /// When the caller asked for the post-quantum inputs to share one authorization
    /// ([`Self::share_pq_authorization`]), the fee counts the first input at its full size
    /// and each later one at 43 bytes, which ZIP 317 weights as legacy input bytes
    /// ([`FeeRule::fee_required_with_shared_pq`]). If the transaction no longer allows
    /// sharing, this returns [`FeeError::Bundle`] rather than the fee of separate
    /// authorizations; the builds name the broken condition
    /// ([`Error::SharedPqAuthorization`]).
    pub fn get_fee<FR: FeeRule>(&self, fee_rule: &FR) -> Result<Zatoshis, FeeError<FR::Error>> {
        self.check_shielded_budget().map_err(FeeError::Bundle)?;
        if self.pq_builder.shared && self.check_shared_pq_authorization().is_err() {
            return Err(FeeError::Bundle(
                "the post-quantum inputs cannot share one authorization",
            ));
        }
        #[cfg(feature = "transparent-inputs")]
        let transparent_inputs = self.transparent_builder.inputs();

        #[cfg(not(feature = "transparent-inputs"))]
        let transparent_inputs: &[Infallible] = &[];

        let sapling_spends = self
            .sapling_builder
            .as_ref()
            .map_or(0, |builder| builder.inputs().len());

        fee_rule
            .fee_required_with_shared_pq(
                &self.params,
                self.target_height,
                transparent_inputs.iter().map(|i| {
                    i.serialized_size()
                        .for_legacy_spend_at(&self.params, self.target_height)
                }),
                self.pq_builder.input_sizes(),
                self.pq_builder.shared_input_sizes(),
                self.transparent_builder
                    .outputs()
                    .iter()
                    .map(|i| i.serialized_size())
                    .chain(core::iter::repeat_n(
                        v7::PqTxOut::SERIALIZED_SIZE,
                        self.pq_builder.outputs.len(),
                    )),
                sapling_spends,
                self.sapling_builder
                    .as_ref()
                    .zip(self.build_config.sapling_builder_config())
                    .map_or(Ok(0), |(builder, (bundle_type, _))| {
                        bundle_type
                            .num_outputs(sapling_spends, builder.outputs().len())
                            .map_err(FeeError::Bundle)
                    })?,
                orchard_action_count(self.orchard_builder.as_ref()).map_err(FeeError::Bundle)?,
                IronwoodFeeInputs {
                    action_count: orchard_action_count(self.ironwood_builder.as_ref())
                        .map_err(FeeError::Bundle)?,
                    has_opaque_payloads: self
                        .ironwood_builder
                        .as_ref()
                        .is_some_and(orchard::builder::Builder::has_opaque_payloads),
                },
            )
            .map_err(FeeError::FeeRule)
    }
}

impl<P: consensus::Parameters, U: sapling::builder::ProverProgress> Builder<P, U> {
    /// Builds a transaction from the configured spends and outputs.
    ///
    /// Upon success, returns a [`BuildResult`] containing:
    ///
    /// - the [final transaction],
    /// - the [Sapling metadata], and
    /// - the [Orchard metadata]
    ///
    /// generated during the build process.
    ///
    /// For single-key spends, the builder needs each post-quantum input's signing key
    /// by default. With [`Self::share_pq_authorization`], it needs only the first
    /// post-quantum input's key. If a required key is missing, this returns
    /// [`Error::PqSignature`]. Use [`Self::build_for_pq_signing`] to collect the signature.
    ///
    /// [Sapling metadata]: ::sapling::builder::SaplingMetadata
    /// [Orchard metadata]: ::orchard::builder::BundleMetadata
    /// [final transaction]: Transaction
    #[allow(clippy::too_many_arguments)]
    #[cfg(all(feature = "circuits", feature = "wallet"))]
    pub fn build<R: Rng + CryptoRng, SP: SpendProver, OP: OutputProver, FR: FeeRule>(
        self,
        transparent_signing_set: &TransparentSigningSet,
        sapling_extsks: &[sapling::zip32::ExtendedSpendingKey],
        orchard_saks: &[orchard::keys::SpendAuthorizingKey],
        rng: R,
        spend_prover: &SP,
        output_prover: &OP,
        fee_rule: &FR,
    ) -> Result<BuildResult, Error<FR::Error>> {
        // A transaction that no longer allows the requested sharing is refused for that,
        // before the inputs' signature sources are looked at.
        self.check_requested_sharing()?;
        if self.pq_builder.has_threshold_input() {
            return Err(Error::PqThresholdInputNeedsPczt);
        }
        if let Some(index) = self.pq_builder.first_external_input() {
            return Err(Error::PqSignature(PqSignatureError::Missing(
                PqSigningRequestId::for_pq_input(index),
            )));
        }
        self.build_for_pq_signing(
            transparent_signing_set,
            sapling_extsks,
            orchard_saks,
            rng,
            spend_prover,
            output_prover,
            fee_rule,
        )
        .and_then(finish_build)
    }

    /// Sign a wallet payment for a selected branch under the target height's
    /// installed rules. Only standard payments can opt into an unfamiliar ID.
    #[allow(clippy::too_many_arguments)]
    #[cfg(all(feature = "circuits", feature = "wallet"))]
    pub fn build_on_branch<R: Rng + CryptoRng, SP: SpendProver, OP: OutputProver, FR: FeeRule>(
        mut self,
        branch: super::TransactionBranch,
        transparent_signing_set: &TransparentSigningSet,
        sapling_extsks: &[sapling::zip32::ExtendedSpendingKey],
        orchard_saks: &[orchard::keys::SpendAuthorizingKey],
        rng: R,
        spend_prover: &SP,
        output_prover: &OP,
        fee_rule: &FR,
    ) -> Result<BuildResult, Error<FR::Error>> {
        if branch.rules() != self.branch.rules()
            || (self.build_config.is_coinbase() && branch != self.branch)
        {
            return Err(Error::TargetIncompatible(
                branch.rules(),
                self.transaction_version()?,
                None,
            ));
        }
        self.branch = branch;
        self.build(
            transparent_signing_set,
            sapling_extsks,
            orchard_saks,
            rng,
            spend_prover,
            output_prover,
            fee_rule,
        )
    }

    /// Builds a transaction up to the post-quantum signatures the caller must supply.
    ///
    /// With [`Self::share_pq_authorization`], the builder requests a signature only if
    /// you added the first post-quantum input with [`Self::add_transparent_pq_input_external`].
    /// Everything else is proven and signed as by [`Self::build`]. The returned
    /// [`PqUnsignedTransaction`] lists a [`PqSigningRequest`] for each missing signature.
    /// Apply the signatures with [`PqUnsignedTransaction::apply_pq_signatures`], then
    /// call [`PqUnsignedTransaction::finish`] for the [`BuildResult`].
    #[allow(clippy::too_many_arguments)]
    #[cfg(all(feature = "circuits", feature = "wallet"))]
    pub fn build_for_pq_signing<
        R: Rng + CryptoRng,
        SP: SpendProver,
        OP: OutputProver,
        FR: FeeRule,
    >(
        self,
        transparent_signing_set: &TransparentSigningSet,
        sapling_extsks: &[sapling::zip32::ExtendedSpendingKey],
        orchard_saks: &[orchard::keys::SpendAuthorizingKey],
        rng: R,
        spend_prover: &SP,
        output_prover: &OP,
        fee_rule: &FR,
    ) -> Result<PqUnsignedTransaction, Error<FR::Error>> {
        self.check_requested_sharing()?;
        if self.pq_builder.has_threshold_input() {
            return Err(Error::PqThresholdInputNeedsPczt);
        }
        match &self.build_config {
            BuildConfig::Coinbase { .. } | BuildConfig::V7Coinbase(_) => {
                self.build_coinbase_internal(rng, spend_prover, output_prover)
            }
            BuildConfig::Standard { .. } => {
                let fee = self.get_fee(fee_rule).map_err(Error::Fee)?;

                self.build_internal::<Unauthorized, _, _, _, _>(
                    |b| Ok(b.build()),
                    |b, sighash| b.clone().apply_signatures(sighash, transparent_signing_set),
                    sapling_extsks,
                    orchard_saks,
                    rng,
                    spend_prover,
                    output_prover,
                    Some(fee),
                )
            }
        }
    }

    /// Builds a coinbase transaction without wallet spending keys or fee calculation.
    ///
    /// The builder must have been constructed with [`BuildConfig::Coinbase`] or
    /// [`BuildConfig::V7Coinbase`]. Other configurations return
    /// [`coinbase::Error::InvalidBuilderConfiguration`]. All version, expiry-height, proof,
    /// and signature checks are shared with the wallet transaction builder.
    #[cfg(feature = "circuits")]
    pub fn build_coinbase<R: Rng + CryptoRng, SP: SpendProver, OP: OutputProver>(
        self,
        rng: R,
        spend_prover: &SP,
        output_prover: &OP,
    ) -> Result<BuildResult, Error<Infallible>> {
        self.build_coinbase_internal(rng, spend_prover, output_prover)
            .and_then(finish_build)
    }

    #[cfg(feature = "circuits")]
    fn build_coinbase_internal<R: Rng + CryptoRng, SP: SpendProver, OP: OutputProver, FE>(
        self,
        rng: R,
        spend_prover: &SP,
        output_prover: &OP,
    ) -> Result<PqUnsignedTransaction, Error<FE>> {
        // Before v7, the coinbase input carries the height and the miner's data; a v7
        // coinbase transaction states them in its coinbase bundle instead.
        let coinbase_input_miner_data = match &self.build_config {
            BuildConfig::Coinbase { miner_data } => Some(miner_data.clone()),
            BuildConfig::V7Coinbase(_) => None,
            BuildConfig::Standard { .. } => {
                return Err(Error::Coinbase(
                    coinbase::Error::InvalidBuilderConfiguration,
                ));
            }
        };
        let target_height = self.target_height;
        self.build_internal::<Coinbase, _, _, _, _>(
            move |b| match coinbase_input_miner_data {
                Some(miner_data) => b
                    .build_coinbase(target_height, miner_data)
                    .map(Some)
                    .map_err(Error::Coinbase),
                None => b.build_v7_coinbase().map_err(Error::Coinbase),
            },
            |b, _| Ok(b.clone().map_authorization(transparent::builder::Coinbase)),
            #[cfg(feature = "wallet")]
            &[],
            &[],
            rng,
            spend_prover,
            output_prover,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[cfg(feature = "circuits")]
    fn build_internal<A, R, SP, OP, FE>(
        self,
        build_transparent: impl FnOnce(
            TransparentBuilder,
        ) -> Result<
            Option<transparent::bundle::Bundle<A::TransparentAuth>>,
            Error<FE>,
        >,
        authorize_transparent: impl FnOnce(
            &transparent::bundle::Bundle<A::TransparentAuth>,
            &dyn Fn(transparent::sighash::SignableInput<'_>) -> [u8; 32],
        ) -> Result<
            transparent::bundle::Bundle<transparent::bundle::Authorized>,
            transparent::builder::Error,
        >,
        #[cfg(feature = "wallet")] sapling_extsks: &[sapling::zip32::ExtendedSpendingKey],
        orchard_saks: &[orchard::keys::SpendAuthorizingKey],
        mut rng: R,
        spend_prover: &SP,
        output_prover: &OP,
        fee: Option<Zatoshis>,
    ) -> Result<PqUnsignedTransaction, Error<FE>>
    where
        A: Authorization<
                SaplingAuth = sapling::builder::InProgress<
                    sapling::builder::Proven,
                    sapling::builder::Unsigned,
                >,
                OrchardAuth = orchard::builder::InProgress<
                    orchard::builder::Unproven,
                    orchard::builder::Unauthorized,
                >,
            >,
        A::TransparentAuth: transparent::sighash::TransparentAuthorizingContext + PqUnsigned,
        R: Rng + CryptoRng,
        SP: SpendProver,
        OP: OutputProver,
    {
        let version = self.transaction_version()?;
        self.check_version_compatibility::<FE>(version)?;
        self.check_coinbase_expiry_height::<FE>()?;
        self.check_sapling_deposits::<FE>()?;
        self.check_pq_prevouts::<FE>()?;
        self.check_requested_sharing::<FE>()?;
        self.check_shielded_budget()
            .map_err(|e| Error::Fee(FeeError::Bundle(e)))?;

        //
        // Consistency checks
        //

        assert_eq!(self.build_config.is_coinbase(), fee.is_none());
        if let Some(fee) = fee {
            // After fees are accounted for, the value balance of the transaction must be zero.
            let balance_after_fees =
                (self.value_balance()? - fee).ok_or(BalanceError::Underflow)?;

            match balance_after_fees.cmp(&ZatBalance::zero()) {
                Ordering::Less => {
                    return Err(Error::InsufficientFunds(-balance_after_fees));
                }
                Ordering::Greater => {
                    return Err(Error::ChangeRequired(balance_after_fees));
                }
                Ordering::Equal => (),
            };
        }

        let v7_fields = (version == TxVersion::V7)
            .then(|| self.v7_fields(fee))
            .transpose()?;

        // The signers of the post-quantum inputs, and the unsigned PQ inputs and outputs.
        let sighash_variant = self.pq_builder.sighash_variant();
        let (pq, pq_signers) = {
            let PqBuilder {
                inputs, outputs, ..
            } = self.pq_builder;
            let unsigned = inputs
                .iter()
                .map(|input| {
                    <A::TransparentAuth as PqUnsigned>::unsigned_script_sig()
                        .map(|script_sig| {
                            v7::PqTxIn::from_parts(input.prevout.clone(), script_sig, u32::MAX)
                        })
                        .ok_or(Error::Coinbase(coinbase::Error::UnexpectedInputs))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let parts = v7::PqParts::<A::TransparentAuth>::from_parts(unsigned, outputs)
                .with_sighash_variant(sighash_variant);
            ((!parts.is_empty()).then_some(parts), inputs)
        };

        let transparent_bundle = build_transparent(self.transparent_builder)?;

        let (sapling_bundle, sapling_meta) = match self
            .sapling_builder
            .and_then(|builder| {
                #[cfg(feature = "wallet")]
                let bundle = builder.build::<SP, OP, _, _>(sapling_extsks, &mut rng);
                #[cfg(not(feature = "wallet"))]
                let bundle = builder.build_coinbase::<SP, OP, _, _>(&mut rng);
                bundle.map_err(Error::SaplingBuild).transpose().map(|res| {
                    res.map(|(bundle, sapling_meta)| {
                        // We need to create proofs before signatures, because we still support
                        // creating V4 transactions, which commit to the Sapling proofs in the
                        // transaction digest.
                        (
                            bundle.create_proofs(
                                spend_prover,
                                output_prover,
                                &mut rng,
                                self._progress_notifier,
                            ),
                            sapling_meta,
                        )
                    })
                })
            })
            .transpose()?
        {
            Some((bundle, meta)) => (Some(bundle), meta),
            None => (None, SaplingMetadata::empty()),
        };

        let (orchard_bundle, orchard_meta) = match self
            .orchard_builder
            .and_then(|builder| {
                builder
                    .build(&mut rng)
                    .map_err(Error::OrchardBuild)
                    .transpose()
            })
            .transpose()?
        {
            Some((bundle, meta)) => (Some(bundle), meta),
            None => (None, orchard::builder::BundleMetadata::empty()),
        };

        let (ironwood_bundle, ironwood_meta) = match self
            .ironwood_builder
            .and_then(|builder| {
                builder
                    .build(&mut rng)
                    .map_err(Error::IronwoodBuild)
                    .transpose()
            })
            .transpose()?
        {
            Some((bundle, meta)) => (Some(bundle), meta),
            None => (None, orchard::builder::BundleMetadata::empty()),
        };

        let unauthed_tx: TransactionData<A> = match v7_fields {
            Some(fields) => TransactionData::from_parts_v7_with_pq(
                self.branch,
                0,
                self.expiry_height,
                transparent_bundle,
                sapling_bundle,
                orchard_bundle,
                ironwood_bundle,
                fields,
                pq,
            )
            .map_err(Error::V7Bundle)?,
            None => TransactionData {
                version,
                branch: self.branch,
                lock_time: 0,
                expiry_height: self.expiry_height,
                transparent_bundle,
                // We don't support constructing Sprout bundles.
                //
                // # Consensus
                //
                // > A coinbase transaction MUST NOT have any JoinSplit descriptions.
                //
                // > A coinbase transaction MUST NOT have any Spend descriptions.
                //
                // <https://zips.z.cash/protocol/protocol.pdf#txnconsensus>
                sprout_bundle: None,
                sapling_bundle,
                orchard_bundle,
                ironwood_bundle,
                v7: None,
                pq: None,
            },
        };

        //
        // Signatures -- everything but the signatures must already have been added.
        //
        unauthed_tx
            .check_v7_transaction_rules()
            .map_err(Error::V7Transaction)?;
        // The PQ coins spent, in the order of the PQ inputs. Every v7 digest commits to
        // them, the legacy transparent and shielded ones included.
        let pq_spent = pq_signers
            .iter()
            .map(|signer| signer.coin)
            .collect::<Vec<_>>();
        let prepared = (version == TxVersion::V7)
            .then(|| V7SignatureHashes::new(&unauthed_tx, &pq_spent))
            .transpose()
            .map_err(Error::Sighash)?;
        // Preparing v7 already computed the txid. Only earlier formats need its parts here.
        let legacy_txid = core::cell::LazyCell::new(|| unauthed_tx.digest(TxIdDigester));
        let transparent_sighash = |input: transparent::sighash::SignableInput<'_>| {
            let input = SignableInput::Transparent(input);
            *match &prepared {
                Some(prepared) => prepared.signature_hash(&input),
                None => signature_hash(&unauthed_tx, &input, &legacy_txid),
            }
            .expect(
                "the builder signs its own inputs with SIGHASH_ALL and checks the v7 index limit",
            )
            .as_ref()
        };
        let transparent_bundle = unauthed_tx
            .transparent_bundle
            .as_ref()
            .map(|b| authorize_transparent(b, &transparent_sighash))
            .transpose()
            .map_err(Error::TransparentBuild)?;

        // Every post-quantum digest is fixed now. Each input gets a signing request for its
        // single key; when the inputs share one authorization, only the first input does,
        // over the shared digest, and every later input gets an empty script.
        let (pq_inputs, pq_outputs, pq_keys) = match unauthed_tx.pq.as_ref() {
            None => (Vec::new(), Vec::new(), Vec::new()),
            Some(parts) => {
                let prepared = prepared
                    .as_ref()
                    .expect("only a v7 transaction has post-quantum inputs or outputs");
                let mut inputs = Vec::with_capacity(pq_signers.len());
                let mut keys = Vec::new();
                for (index, (input, signer)) in parts.inputs().iter().zip(pq_signers).enumerate() {
                    if sighash_variant == v7::PqSighashVariant::Shared && index > 0 {
                        inputs.push(pq_signing::PendingPqInput {
                            prevout: input.prevout().clone(),
                            sequence: input.sequence(),
                            body: signer.body,
                            request: None,
                            external: false,
                        });
                        continue;
                    }
                    let digest = prepared.pq_signature_hash(index).map_err(Error::Sighash)?;
                    let parameters = signer.coin.parameters();
                    let (public_key, external) = match signer.spend {
                        PqSpend::Local(key) => {
                            let public_key = key.public_key().to_vec();
                            keys.push((index, key));
                            (public_key, false)
                        }
                        PqSpend::External(public_key) => (public_key.to_vec(), true),
                        PqSpend::Threshold(_) => return Err(Error::PqThresholdInputNeedsPczt),
                    };
                    inputs.push(pq_signing::PendingPqInput {
                        prevout: input.prevout().clone(),
                        sequence: input.sequence(),
                        body: signer.body,
                        request: Some(PqSigningRequest::new(
                            index,
                            parameters,
                            public_key,
                            *digest.as_ref(),
                        )),
                        external,
                    });
                }
                (inputs, parts.outputs().to_vec(), keys)
            }
        };

        // Every shielded pool signs the same digest before v7.
        let legacy_shielded = core::cell::LazyCell::new(|| {
            signature_hash(&unauthed_tx, &SignableInput::Shielded, &legacy_txid)
                .map(|hash| *hash.as_ref())
        });
        let sapling_sighashes = unauthed_tx
            .sapling_bundle
            .as_ref()
            .map(|_| match prepared.as_ref() {
                Some(prepared) => prepared
                    .shielded_sighashes(v7::ShieldedBundleType::Sapling)?
                    .into_sapling_digests(),
                None => legacy_shielded.map(sapling::bundle::SignatureDigests::shared),
            })
            .transpose()
            .map_err(Error::Sighash)?;
        let orchard_sighashes = unauthed_tx
            .orchard_bundle
            .as_ref()
            .map(|_| {
                orchard_digests(prepared.as_ref(), orchard::ValuePool::Orchard, || {
                    *legacy_shielded
                })
            })
            .transpose()
            .map_err(Error::Sighash)?;
        let ironwood_sighashes = unauthed_tx
            .ironwood_bundle
            .as_ref()
            .map(|_| {
                orchard_digests(prepared.as_ref(), orchard::ValuePool::Ironwood, || {
                    *legacy_shielded
                })
            })
            .transpose()
            .map_err(Error::Sighash)?;

        #[cfg(feature = "wallet")]
        let sapling_asks = sapling_extsks
            .iter()
            .map(|extsk| extsk.expsk.ask.clone())
            .collect::<Vec<_>>();
        #[cfg(not(feature = "wallet"))]
        let sapling_asks = Vec::new();
        let sapling_bundle = unauthed_tx
            .sapling_bundle
            .zip(sapling_sighashes)
            .map(|(b, sighashes)| b.apply_signatures(&mut rng, sighashes, &sapling_asks))
            .transpose()
            .map_err(Error::SaplingBuild)?;

        // The Orchard and Ironwood circuit version is fixed by the transaction's
        // consensus branch (both pools share the post-NU6.3 circuit), so derive it
        // once from the branch rather than from a bundle. Only obtain the key when
        // an Orchard or Ironwood bundle is actually present.
        let orchard_circuit_version = {
            let build_proving_key =
                unauthed_tx.orchard_bundle.is_some() || unauthed_tx.ironwood_bundle.is_some();
            build_proving_key.then(|| {
                bundle_version_for_branch(unauthed_tx.branch.rules(), orchard::ValuePool::Orchard)
                    .expect("an Orchard or Ironwood bundle implies an NU5+ consensus branch")
                    .circuit_version()
            })
        };

        // Reuse a process-wide cached proving key rather than reconstructing it on
        // every `build` call. See `cached_orchard_proving_key`.
        #[cfg(feature = "std")]
        let orchard_proving_key: Option<&orchard::circuit::ProvingKey> = orchard_circuit_version
            .map(|version| {
                cached_orchard_proving_key(version)
                    .expect("bundle construction requires the current proving circuit")
            });
        // Without `std` there is no thread-safe cache; build the key once for this
        // transaction. (Proving requires `std` in practice, so this path does not
        // run when actually creating proofs.)
        #[cfg(not(feature = "std"))]
        let orchard_proving_key_storage = orchard_circuit_version.map(|version| {
            orchard::circuit::ProvingKey::build(version)
                .expect("bundle construction requires the current proving circuit")
        });
        #[cfg(not(feature = "std"))]
        let orchard_proving_key: Option<&orchard::circuit::ProvingKey> =
            orchard_proving_key_storage.as_ref();

        let orchard_bundle = unauthed_tx
            .orchard_bundle
            .zip(orchard_sighashes)
            .map(|(b, sighashes)| {
                b.create_proof(
                    orchard_proving_key
                        .expect("proving key is built when an Orchard bundle is present"),
                    &mut rng,
                )
                .and_then(|b| b.apply_signatures(&mut rng, sighashes, orchard_saks))
            })
            .transpose()
            .map_err(Error::OrchardBuild)?;

        let ironwood_bundle = unauthed_tx
            .ironwood_bundle
            .zip(ironwood_sighashes)
            .map(|(b, sighashes)| {
                b.create_proof(
                    orchard_proving_key
                        .expect("proving key is built when an Ironwood bundle is present"),
                    &mut rng,
                )
                .and_then(|b| {
                    // Ironwood actions use the Orchard bundle type and the same
                    // Orchard spend authority. The `IronwoodNu6_3Onward` pool
                    // restrictions select the Ironwood circuit and flag rules;
                    // `apply_signatures` only signs actions whose `ak` matches
                    // a supplied spend authorizing key.
                    b.apply_signatures(&mut rng, sighashes, orchard_saks)
                })
            })
            .transpose()
            .map_err(Error::IronwoodBuild)?;

        let authorized_tx = TransactionData {
            version: unauthed_tx.version,
            branch: unauthed_tx.branch,
            lock_time: unauthed_tx.lock_time,
            expiry_height: unauthed_tx.expiry_height,
            transparent_bundle,
            sprout_bundle: unauthed_tx.sprout_bundle,
            sapling_bundle,
            orchard_bundle,
            ironwood_bundle,
            v7: unauthed_tx.v7,
            // The post-quantum inputs and outputs join once the inputs are signed.
            pq: None,
        };

        let mut unsigned = PqUnsignedTransaction::new(
            authorized_tx,
            pq_inputs,
            pq_outputs,
            sighash_variant,
            sapling_meta,
            orchard_meta,
            ironwood_meta,
        );
        // The builder answers its own keys' requests, and `finish` writes them as it
        // writes external ones.
        for (index, key) in pq_keys {
            unsigned
                .sign_internally(index, |request| {
                    key.sign(request.digest(), request.signing_context())
                })
                .map_err(|()| Error::PqSigning)?;
        }
        Ok(unsigned)
    }
}

/// Finishes a transaction whose post-quantum inputs the builder signed itself.
#[cfg(feature = "circuits")]
fn finish_build<FE>(built: PqUnsignedTransaction) -> Result<BuildResult, Error<FE>> {
    built.finish().map_err(Error::PqSignature)
}

/// The effects of a v7 PCZT's transparent, post-quantum and shielded bundles before authorization.
#[cfg(feature = "pczt")]
pub(crate) struct PcztEffects;

#[cfg(feature = "pczt")]
impl Authorization for PcztEffects {
    type TransparentAuth = ::transparent::bundle::EffectsOnly;
    type SaplingAuth = ::sapling::bundle::EffectsOnly;
    type OrchardAuth = ::orchard::bundle::EffectsOnly;
}

#[cfg(feature = "pczt")]
impl<P: consensus::Parameters, U> Builder<P, U> {
    /// Builds a PCZT from the configured spends and outputs.
    ///
    /// Upon success, returns a struct containing the PCZT components, and the
    /// [`SaplingMetadata`] and [`orchard::builder::BundleMetadata`] generated during the
    /// build process.
    ///
    /// A v7 PCZT may carry legacy and post-quantum transparent inputs and outputs beside
    /// Sapling, Orchard and Ironwood bundles, together with the explicit `fee` (ZIP 2002)
    /// and any `zip233_amount` removal from circulation (ZIP 233), but must not be a
    /// coinbase transaction. A v7 coinbase transaction returns [`Error::PcztUnsupported`],
    /// and a transaction that breaks a v7 transaction rule, such as one without outputs,
    /// returns [`Error::V7Transaction`].
    ///
    /// Each shielded signature of a v7 transaction signs its own digest ([ZIP 248]),
    /// which [`V7SignatureHashes::shielded_sighashes`] computes from the transaction's
    /// effects. The PCZT roles of the Sapling and Orchard bundles take those digests in
    /// place of the one digest that every shielded signature of a v5 or v6 transaction
    /// shares.
    ///
    /// [ZIP 248]: https://zips.z.cash/zip-0248
    /// [`V7SignatureHashes::shielded_sighashes`]: crate::transaction::sighash::V7SignatureHashes::shielded_sighashes
    ///
    /// The PCZT carries public keys and leaves signing to the Signer role. It never
    /// includes signing keys held by the builder.
    /// With [`Self::share_pq_authorization`], each participating signer signs only the
    /// first post-quantum input.
    pub fn build_for_pczt<R: Rng + CryptoRng, FR: FeeRule>(
        self,
        mut rng: R,
        fee_rule: &FR,
    ) -> Result<PcztResult<P>, Error<FR::Error>> {
        let version = self.transaction_version()?;
        // A v7 coinbase transaction has a coinbase bundle, which PCZTs do not represent.
        if version == TxVersion::V7 && !matches!(self.build_config, BuildConfig::Standard { .. }) {
            return Err(Error::PcztUnsupported(version));
        }
        // PCZTs have no field for Ironwood opaque payloads.
        if self.has_ironwood_opaque_payloads() {
            return Err(Error::IronwoodOpaquePayloads(
                IronwoodOpaquePayloadError::Pczt,
            ));
        }
        self.check_requested_sharing()?;
        let fee = self.get_fee(fee_rule).map_err(Error::Fee)?;
        self.check_version_compatibility::<FR::Error>(version)?;
        self.check_coinbase_expiry_height::<FR::Error>()?;
        self.check_sapling_deposits::<FR::Error>()?;
        self.check_pq_prevouts::<FR::Error>()?;

        //
        // Consistency checks
        //

        // After fees are accounted for, the value balance of the transaction must be zero.
        let balance_after_fees = (self.value_balance()? - fee).ok_or(BalanceError::Underflow)?;

        match balance_after_fees.cmp(&ZatBalance::zero()) {
            Ordering::Less => {
                return Err(Error::InsufficientFunds(-balance_after_fees));
            }
            Ordering::Greater => {
                return Err(Error::ChangeRequired(balance_after_fees));
            }
            Ordering::Equal => (),
        };

        let v7_fields = (version == TxVersion::V7)
            .then(|| self.v7_fields(Some(fee)))
            .transpose()?;

        let transparent_bundle = self.transparent_builder.build_for_pczt();
        let pq_bundle = self.pq_builder.build_for_pczt();

        // A v7 PCZT leaves out a shielded pool with nothing to build, as v7 encodes an
        // empty bundle by omitting it. Required Orchard or Ironwood padding builds
        // actions, so it keeps its pool.
        let v7 = version == TxVersion::V7;
        let (sapling_bundle, sapling_meta) = match self
            .sapling_builder
            .filter(|b| !v7 || !(b.inputs().is_empty() && b.outputs().is_empty()))
            .map(|builder| {
                builder
                    .build_for_pczt(&mut rng)
                    .map_err(Error::SaplingBuild)
            })
            .transpose()?
        {
            Some((bundle, meta)) => (Some(bundle), meta),
            None => (None, SaplingMetadata::empty()),
        };

        let (orchard_bundle, orchard_meta) = match self
            .orchard_builder
            .filter(|b| !v7 || orchard_action_count(Some(b)) != Ok(0))
            .map(|builder| {
                builder
                    .build_for_pczt(&mut rng)
                    .map_err(Error::OrchardBuild)
            })
            .transpose()?
        {
            Some((bundle, meta)) => (Some(bundle), meta),
            None => (None, orchard::builder::BundleMetadata::empty()),
        };

        // Only v6 and v7 transactions carry an Ironwood bundle; for any other version it
        // is left empty (and `check_version_compatibility` above rejects an in-use
        // Ironwood builder paired with such a version).
        let (ironwood_bundle, ironwood_meta) = if version.has_ironwood() {
            match self
                .ironwood_builder
                .filter(|b| !v7 || orchard_action_count(Some(b)) != Ok(0))
                .map(|builder| {
                    builder
                        .build_for_pczt(&mut rng)
                        .map_err(Error::IronwoodBuild)
                })
                .transpose()?
            {
                Some((bundle, meta)) => (Some(bundle), meta),
                None => (None, orchard::builder::BundleMetadata::empty()),
            }
        } else {
            (None, orchard::builder::BundleMetadata::empty())
        };

        // A v7 PCZT must meet the rules that `build` checks, such as having an output.
        if let Some(fields) = v7_fields {
            TransactionData::<PcztEffects>::from_parts_v7_with_pq(
                self.branch,
                0,
                self.expiry_height,
                transparent_bundle
                    .as_ref()
                    .and_then(|b| b.extract_effects().expect("effects need no scriptSig")),
                sapling_bundle
                    .as_ref()
                    .and_then(|b| b.extract_effects().expect("a built bundle has effects")),
                orchard_bundle
                    .as_ref()
                    .and_then(|b| b.extract_effects().expect("a built bundle has effects")),
                ironwood_bundle
                    .as_ref()
                    .and_then(|b| b.extract_effects().expect("a built bundle has effects")),
                fields,
                pq_bundle.as_ref().and_then(|b| {
                    // The sharing conditions were checked before the section was built.
                    b.extract_effects().expect("a built section has effects")
                }),
            )
            .map_err(Error::V7Bundle)?
            .check_v7_transaction_rules()
            .map_err(Error::V7Transaction)?;
        }

        Ok(PcztResult {
            pczt_parts: PcztParts {
                params: self.params,
                version,
                consensus_branch_id: self.branch.rules(),
                lock_time: 0,
                expiry_height: self.expiry_height,
                fee,
                zip233_amount: if v7 {
                    self.zip233_amount
                } else {
                    Zatoshis::ZERO
                },
                transparent: transparent_bundle,
                sapling: sapling_bundle,
                orchard: orchard_bundle,
                ironwood: ironwood_bundle,
                pq_transparent: pq_bundle,
            },
            sapling_meta,
            orchard_meta,
            ironwood_meta,
        })
    }
}

/// Returns the digests that the signatures of the Orchard or Ironwood bundle of `pool`
/// sign.
///
/// A v7 transaction (`prepared`) has one digest per signature. Earlier formats have one
/// digest that every shielded signature shares, which `legacy` supplies on demand.
#[cfg(feature = "circuits")]
fn orchard_digests<A>(
    prepared: Option<&V7SignatureHashes<'_, A>>,
    pool: orchard::ValuePool,
    legacy: impl FnOnce() -> Result<[u8; 32], SighashError>,
) -> Result<orchard::bundle::SignatureDigests, SighashError>
where
    A: Authorization,
    A::TransparentAuth: transparent::sighash::TransparentAuthorizingContext,
{
    match prepared {
        Some(prepared) => prepared
            .shielded_sighashes(pool.into())?
            .into_orchard_digests(pool),
        None => legacy().map(orchard::bundle::SignatureDigests::shared),
    }
}

#[cfg(all(feature = "circuits", feature = "std"))]
/// Returns the shared proving key for the current Orchard and Ironwood circuit.
///
/// Historical versions return an error before any key is built or cached.
pub fn cached_orchard_proving_key(
    circuit_version: orchard::circuit::OrchardCircuitVersion,
) -> Result<&'static orchard::circuit::ProvingKey, orchard::circuit::UnsupportedCircuitVersion> {
    use orchard::circuit::{OrchardCircuitVersion, ProvingKey};
    use std::sync::OnceLock;

    circuit_version.check_proving_support()?;
    static CURRENT: OnceLock<ProvingKey> = OnceLock::new();
    Ok(CURRENT.get_or_init(|| {
        ProvingKey::build(OrchardCircuitVersion::PostNu6_3)
            .expect("current circuit supports proving")
    }))
}

#[cfg(all(
    any(test, feature = "test-dependencies"),
    feature = "circuits",
    feature = "wallet"
))]
mod testing {
    use core::convert::Infallible;

    use rand_core::{Rng, TryCryptoRng, TryRng};

    use ::sapling::prover::mock::{MockOutputProver, MockSpendProver};
    use ::transparent::builder::TransparentSigningSet;
    use zcash_protocol::consensus;

    use super::{BuildResult, Builder, Error};
    use crate::transaction::fees::zip317;

    impl<P: consensus::Parameters, U: sapling::builder::ProverProgress> Builder<P, U> {
        /// Build the transaction using mocked randomness and proving capabilities.
        /// DO NOT USE EXCEPT FOR UNIT TESTING.
        pub fn mock_build<R: Rng>(
            self,
            transparent_signing_set: &TransparentSigningSet,
            sapling_extsks: &[sapling::zip32::ExtendedSpendingKey],
            orchard_saks: &[orchard::keys::SpendAuthorizingKey],
            rng: R,
        ) -> Result<BuildResult, Error<zip317::FeeError>> {
            struct FakeCryptoRng<R: Rng>(R);
            impl<R: Rng> TryCryptoRng for FakeCryptoRng<R> {}
            impl<R: Rng> TryRng for FakeCryptoRng<R> {
                type Error = Infallible;

                fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
                    Ok(self.0.next_u32())
                }

                fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
                    Ok(self.0.next_u64())
                }

                fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), Self::Error> {
                    self.0.fill_bytes(dest);
                    Ok(())
                }
            }

            self.build(
                transparent_signing_set,
                sapling_extsks,
                orchard_saks,
                FakeCryptoRng(rng),
                &MockSpendProver,
                &MockOutputProver,
                #[allow(deprecated)]
                &zip317::FeeRule::standard(),
            )
        }
    }
}

#[cfg(all(test, feature = "wallet"))]
mod tests {
    #[cfg(feature = "circuits")]
    use {
        super::{Builder, Error},
        crate::transaction::{
            TxVersion,
            builder::{BuildConfig, BundlePadding},
        },
        ::sapling::{Node, Rseed, zip32::ExtendedSpendingKey},
        ::transparent::{address::TransparentAddress, builder::TransparentSigningSet},
        assert_matches::assert_matches,
        core::convert::Infallible,
        ff::Field,
        incrementalmerkletree::{frontier::CommitmentTree, witness::IncrementalWitness},
        rand::rng as thread_rng,
        zcash_protocol::{
            consensus::{NetworkUpgrade, Parameters, TEST_NETWORK},
            memo::MemoBytes,
            value::{BalanceError, ZatBalance, Zatoshis},
        },
    };

    #[cfg(feature = "transparent-inputs")]
    use {
        crate::transaction::{OutPoint, TxOut, builder::PRE_NU7_DEFAULT_TX_EXPIRY_DELTA},
        ::transparent::keys::{AccountPrivKey, IncomingViewingKey},
        zcash_protocol::consensus::BranchId,
        zip32::AccountId,
    };

    #[cfg(all(
        feature = "circuits",
        feature = "pczt",
        not(feature = "transparent-inputs")
    ))]
    use zcash_protocol::consensus::BranchId;

    #[test]
    #[cfg(feature = "circuits")]
    fn nu8_keeps_nu7_wallet_policy_even_when_local_upgrades_coincide() {
        use zcash_protocol::zip318::BlockSpacing;
        for (nu7, nu8) in [(None, 12), (Some(12), 12), (Some(13), 12), (Some(12), 13)] {
            let mut network = nu7_test_network();
            network.nu7 = nu7.map(Into::into);
            network.nu8 = Some(nu8.into());
            let spacing = BlockSpacing::for_network(&network);
            for (height, expiry, seconds) in [(11, 40, 75), (12, 120, 25), (13, 120, 25)] {
                let height = height.into();
                assert_eq!(super::default_tx_expiry_delta(&network, height), expiry);
                assert_eq!(spacing.target_spacing_seconds(height), seconds);
                assert_eq!(
                    super::check_shielded_budget(&network, height, 0, 0, 331, 0).is_ok(),
                    seconds == 75
                );
                assert!(super::check_shielded_budget(&network, height, 0, 0, 330, 0).is_ok());
            }
        }
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn nu8_keeps_nu7_shielded_limits() {
        let mut network = nu7_test_network();
        network.nu8 = Some(20u32.into());
        for (spends, outputs, orchard, ironwood, allowed) in [
            (299, 1, 30, 0, true),
            (300, 1, 0, 0, false),
            (0, 0, 330, 0, true),
            (0, 0, 331, 0, false),
            (0, 0, 0, 330, true),
            (0, 0, 0, 331, false),
            (0, 0, 165, 165, true),
            (0, 0, 165, 166, false),
        ] {
            for height in [19u32, 20, 21] {
                let result = super::check_shielded_budget(
                    &network,
                    height.into(),
                    spends,
                    outputs,
                    orchard,
                    ironwood,
                );
                assert_eq!(result.is_ok(), allowed);
            }
        }
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn nu7_shielded_budget_boundaries() {
        // Pin the ZIP 218 limits independently of the constants used by the checker.
        assert_eq!(zcash_protocol::consensus::NU7_SAPLING_BLOCK_IO_LIMIT, 300);
        assert_eq!(
            zcash_protocol::consensus::NU7_ORCHARD_PROTOCOL_BLOCK_ACTION_LIMIT,
            330
        );
        assert_eq!(zcash_protocol::consensus::NU7_GLOBAL_SHIELDED_BUDGET, 330);
        let params = nu7_test_network();
        let activation = params.activation_height(NetworkUpgrade::Nu7).unwrap();
        for counts in [
            (298, 2, 30, 0),
            (0, 0, 330, 0),
            (0, 0, 0, 330),
            (0, 0, 165, 165),
        ] {
            assert!(
                super::check_shielded_budget(
                    &params, activation, counts.0, counts.1, counts.2, counts.3
                )
                .is_ok()
            );
        }
        for counts in [
            (299, 2, 0, 0),
            (0, 0, 331, 0),
            (0, 0, 0, 331),
            (0, 0, 200, 200),
            (298, 2, 30, 1),
            (usize::MAX, 1, 0, 0),
        ] {
            assert!(
                super::check_shielded_budget(
                    &params, activation, counts.0, counts.1, counts.2, counts.3
                )
                .is_err()
            );
            assert!(
                super::check_shielded_budget(
                    &params,
                    activation - 1,
                    counts.0,
                    counts.1,
                    counts.2,
                    counts.3
                )
                .is_ok()
            );
        }
    }

    #[test]
    #[cfg(all(feature = "circuits", feature = "pczt", feature = "non-standard-fees"))]
    fn deferred_pczt_emits_required_padding_in_each_pool() {
        let required = BundlePadding {
            bundle_required: true,
            pad_to_minimum: Some(3),
        };
        for (orchard, ironwood) in [
            (required, BundlePadding::DEFAULT),
            (BundlePadding::DEFAULT, required),
        ] {
            let builder = super::DeferredPcztBuilder::new::<Infallible>(
                nu6_3_test_network(),
                10u32.into(),
                orchard,
                ironwood,
            )
            .unwrap();
            let fee = crate::transaction::fees::zip317::FeeRule::standard();
            assert_eq!(
                builder.get_fee(&fee).unwrap(),
                Zatoshis::const_from_u64(15_000)
            );
            let zero_fee = crate::transaction::fees::fixed::FeeRule::non_standard(Zatoshis::ZERO);
            let parts = builder
                .build_for_pczt(thread_rng(), &zero_fee)
                .unwrap()
                .pczt_parts;
            assert_eq!(
                parts.orchard.map(|b| b.actions().len()),
                orchard.bundle_required.then_some(3)
            );
            assert_eq!(
                parts.ironwood.map(|b| b.actions().len()),
                ironwood.bundle_required.then_some(3)
            );
        }
    }

    #[test]
    #[cfg(all(feature = "circuits", feature = "pczt"))]
    fn nu7_budget_rejects_real_padded_builders_before_funding_or_proofs() {
        let params = nu7_test_network();
        let height = params.activation_height(NetworkUpgrade::Nu7).unwrap();
        let recipient = orchard::keys::FullViewingKey::from(
            &orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
        )
        .address_at(0u32, orchard::keys::Scope::External);
        let config = BuildConfig::Standard {
            sapling_anchor: Some(sapling::Anchor::empty_tree()),
            orchard_anchor: Some(orchard::Anchor::empty_tree()),
            ironwood_anchor: Some(orchard::Anchor::empty_tree()),
            orchard_padding: BundlePadding::DEFAULT,
            ironwood_padding: BundlePadding::DEFAULT,
        };
        let mut builder = Builder::new(params, height, config);
        let mut deferred = super::DeferredPcztBuilder::new::<Infallible>(
            params,
            height,
            BundlePadding::DEFAULT,
            BundlePadding::DEFAULT,
        )
        .unwrap();
        for _ in 0..329 {
            builder
                .add_ironwood_output::<Infallible>(
                    None,
                    recipient,
                    Zatoshis::ZERO,
                    MemoBytes::empty(),
                )
                .unwrap();
            deferred
                .add_ironwood_output::<Infallible>(
                    None,
                    recipient,
                    Zatoshis::ZERO,
                    MemoBytes::empty(),
                )
                .unwrap();
        }
        assert!(builder.check_shielded_budget().is_ok());
        // One real Orchard output pads to two actions: 329 + 2 exceeds 330.
        // V3 Orchard outputs cannot create value, so use a zero-valued change output.
        let fvk = orchard::keys::FullViewingKey::from(
            &orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
        );
        builder
            .add_orchard_change_output::<Infallible>(
                fvk,
                None,
                recipient,
                Zatoshis::ZERO,
                MemoBytes::empty(),
            )
            .unwrap();
        // A second Ironwood output takes the deferred builder past its limit.
        for _ in 0..2 {
            deferred
                .add_ironwood_output::<Infallible>(
                    None,
                    recipient,
                    Zatoshis::ZERO,
                    MemoBytes::empty(),
                )
                .unwrap();
        }
        assert!(builder.check_shielded_budget().is_err());
        let fee = crate::transaction::fees::zip317::FeeRule::standard();
        assert!(matches!(
            builder.build_for_pczt(thread_rng(), &fee),
            Err(Error::Fee(super::FeeError::Bundle(_)))
        ));
        assert!(matches!(
            deferred.build_for_pczt(thread_rng(), &fee),
            Err(Error::Fee(super::FeeError::Bundle(_)))
        ));
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn nu7_sapling_budget_rejects_ordinary_coinbase_before_proving() {
        let params = nu7_test_network();
        let height = params.activation_height(NetworkUpgrade::Nu7).unwrap();
        let mut builder = Builder::new(params, height, BuildConfig::Coinbase { miner_data: None });
        let recipient = ExtendedSpendingKey::master(&[0; 32]).default_address().1;
        for _ in 0..300 {
            builder
                .add_sapling_output::<Infallible>(
                    None,
                    recipient,
                    Zatoshis::ZERO,
                    MemoBytes::empty(),
                )
                .unwrap();
        }
        assert!(builder.check_shielded_budget().is_ok());
        builder
            .add_sapling_output::<Infallible>(None, recipient, Zatoshis::ZERO, MemoBytes::empty())
            .unwrap();
        assert!(matches!(
            builder.mock_build(&TransparentSigningSet::new(), &[], &[], thread_rng()),
            Err(Error::Fee(super::FeeError::Bundle(_)))
        ));
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn ordinary_and_deferred_expiry_use_the_target_height() {
        let mut params = nu7_test_network();
        let activation = params.activation_height(NetworkUpgrade::Nu7).unwrap();
        let nu8 = activation + 10;
        params.nu8 = Some(nu8);
        for (target, delta) in [
            (activation - 1, 40),
            (activation, 120),
            (nu8 - 1, 120),
            (nu8, 120),
            (nu8 + 1, 120),
        ] {
            let builder = Builder::new(
                params,
                target,
                BuildConfig::Standard {
                    sapling_anchor: None,
                    orchard_anchor: None,
                    ironwood_anchor: None,
                    orchard_padding: BundlePadding::DEFAULT,
                    ironwood_padding: BundlePadding::DEFAULT,
                },
            );
            assert_eq!(builder.expiry_height, target + delta);
            let explicit = builder.with_expiry_height(target + 7);
            assert_eq!(explicit.expiry_height, target + 7);
            #[cfg(feature = "pczt")]
            {
                let deferred = super::DeferredPcztBuilder::new::<Infallible>(
                    params,
                    target,
                    BundlePadding::DEFAULT,
                    BundlePadding::DEFAULT,
                )
                .unwrap();
                assert_eq!(deferred.expiry_height, target + delta);
                assert_eq!(
                    deferred.with_expiry_height(target + 9).expiry_height,
                    target + 9
                );
            }
            let coinbase = Builder::new(params, target, BuildConfig::Coinbase { miner_data: None });
            assert_eq!(coinbase.expiry_height, target);
        }
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn nu7_default_expiry_without_activation() {
        use zcash_protocol::consensus::BlockHeight;

        let params = nu6_3_test_network();
        assert_eq!(params.activation_height(NetworkUpgrade::Nu7), None);
        assert_eq!(
            super::default_tx_expiry_delta(&params, BlockHeight::from_u32(u32::MAX)),
            40
        );
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn nu7_default_expiry_at_testnet_boundary() {
        let activation = TEST_NETWORK.activation_height(NetworkUpgrade::Nu7).unwrap();
        for (target, expected_delta) in [
            (activation - 1, 40),
            (activation, 120),
            (activation + 1, 120),
        ] {
            assert_eq!(
                super::default_tx_expiry_delta(&TEST_NETWORK, target),
                expected_delta
            );
        }
    }

    #[cfg(feature = "circuits")]
    fn nu6_3_test_network() -> zcash_protocol::local_consensus::LocalNetwork {
        use zcash_protocol::consensus::BlockHeight;

        zcash_protocol::local_consensus::LocalNetwork {
            overwinter: Some(BlockHeight::from_u32(1)),
            sapling: Some(BlockHeight::from_u32(2)),
            blossom: Some(BlockHeight::from_u32(3)),
            heartwood: Some(BlockHeight::from_u32(4)),
            canopy: Some(BlockHeight::from_u32(5)),
            nu5: Some(BlockHeight::from_u32(6)),
            nu6: Some(BlockHeight::from_u32(7)),
            nu6_1: Some(BlockHeight::from_u32(8)),
            nu6_2: Some(BlockHeight::from_u32(9)),
            nu6_3: Some(BlockHeight::from_u32(10)),
            nu7: None,
            nu8: None,
            nu9: None,
        }
    }

    #[cfg(feature = "circuits")]
    fn nu7_test_network() -> zcash_protocol::local_consensus::LocalNetwork {
        use zcash_protocol::consensus::BlockHeight;

        zcash_protocol::local_consensus::LocalNetwork {
            overwinter: Some(BlockHeight::from_u32(1)),
            sapling: Some(BlockHeight::from_u32(2)),
            blossom: Some(BlockHeight::from_u32(3)),
            heartwood: Some(BlockHeight::from_u32(4)),
            canopy: Some(BlockHeight::from_u32(5)),
            nu5: Some(BlockHeight::from_u32(6)),
            nu6: Some(BlockHeight::from_u32(7)),
            nu6_1: Some(BlockHeight::from_u32(8)),
            nu6_2: Some(BlockHeight::from_u32(9)),
            nu6_3: Some(BlockHeight::from_u32(10)),
            nu7: Some(BlockHeight::from_u32(11)),
            nu8: None,
            nu9: None,
        }
    }

    #[cfg(feature = "circuits")]
    proptest::proptest! {
        #[test]
        fn historical_transaction_builders_disable_orchard(
            (sk, note, path, anchor) in orchard::builder::testing::arb_spendable_note(
                orchard::value::NoteValue::ZERO,
                orchard::note::NoteVersion::V2,
            ),
        ) {
            let params = nu6_3_test_network();
            let fvk = orchard::keys::FullViewingKey::from(&sk);
            for upgrade in [NetworkUpgrade::Nu5, NetworkUpgrade::Nu6_2] {
                for config in [
                    BuildConfig::Standard {
                        sapling_anchor: Some(sapling::Anchor::empty_tree()),
                        orchard_anchor: Some(anchor),
                        ironwood_anchor: None,
                        orchard_padding: BundlePadding::DEFAULT,
                        ironwood_padding: BundlePadding::DEFAULT,
                    },
                    BuildConfig::Coinbase { miner_data: None },
                ] {
                    let mut builder = Builder::new(params, params.activation_height(upgrade).unwrap(), config);
                    proptest::prop_assert!(builder.orchard_builder.is_none());
                    proptest::prop_assert!(builder.sapling_builder.is_some());
                    proptest::prop_assert!(matches!(builder.add_orchard_spend::<Infallible>(fvk.clone(), note, path.clone()), Err(Error::OrchardBuilderNotAvailable)));
                    proptest::prop_assert!(matches!(builder.add_orchard_output::<Infallible>(None, note.recipient(), Zatoshis::ZERO, MemoBytes::empty()), Err(Error::OrchardBuilderNotAvailable)));
                    proptest::prop_assert!(matches!(builder.add_orchard_change_output::<Infallible>(fvk.clone(), None, note.recipient(), Zatoshis::ZERO, MemoBytes::empty()), Err(Error::OrchardBuilderNotAvailable)));
                }
            }
        }
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn nu6_3_standard_builder_uses_v6_orchard_protocol() {
        let builder = Builder::new(
            nu6_3_test_network(),
            zcash_protocol::consensus::BlockHeight::from_u32(10),
            BuildConfig::Standard {
                sapling_anchor: None,
                orchard_anchor: Some(orchard::Anchor::empty_tree()),
                ironwood_anchor: None,
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            },
        );

        assert_eq!(
            builder.transaction_version::<Infallible>().unwrap(),
            crate::transaction::TxVersion::V6
        );
        assert_eq!(
            builder.orchard_builder.as_ref().map(|b| b.bundle_version()),
            Some(orchard::bundle::BundleVersion::orchard_v3())
        );
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn nu6_3_standard_builder_preserves_branch_orchard_protocol_for_explicit_v5() {
        let mut builder = Builder::new(
            nu6_3_test_network(),
            zcash_protocol::consensus::BlockHeight::from_u32(10),
            BuildConfig::Standard {
                sapling_anchor: None,
                orchard_anchor: Some(orchard::Anchor::empty_tree()),
                ironwood_anchor: None,
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            },
        );

        builder
            .propose_version::<Infallible>(crate::transaction::TxVersion::V5)
            .unwrap();

        assert_eq!(
            builder.orchard_builder.as_ref().map(|b| b.bundle_version()),
            Some(orchard::bundle::BundleVersion::orchard_v3())
        );
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn nu6_3_coinbase_builder_does_not_expose_orchard() {
        let builder = Builder::new(
            nu6_3_test_network(),
            zcash_protocol::consensus::BlockHeight::from_u32(10),
            BuildConfig::Coinbase { miner_data: None },
        );

        assert!(builder.orchard_builder.is_none());
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn nu7_coinbase_builder_does_not_expose_orchard() {
        let builder = Builder::new(
            nu7_test_network(),
            zcash_protocol::consensus::BlockHeight::from_u32(11),
            BuildConfig::Coinbase { miner_data: None },
        );

        assert!(builder.orchard_builder.is_none());
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn nu6_3_coinbase_builder_uses_ironwood_not_orchard() {
        let builder = Builder::new(
            nu6_3_test_network(),
            zcash_protocol::consensus::BlockHeight::from_u32(10),
            BuildConfig::Coinbase { miner_data: None },
        );

        assert!(builder.orchard_builder.is_none());
        assert_eq!(
            builder
                .ironwood_builder
                .as_ref()
                .map(|_| orchard::bundle::BundleVersion::ironwood_v3()),
            Some(orchard::bundle::BundleVersion::ironwood_v3())
        );
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn nu6_3_coinbase_builder_has_ironwood_output_option() {
        let recipient = orchard::keys::FullViewingKey::from(
            &orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
        )
        .address_at(0u32, orchard::keys::Scope::External);
        let mut builder = Builder::new(
            nu6_3_test_network(),
            10u32.into(),
            BuildConfig::Coinbase { miner_data: None },
        );

        assert_matches!(
            builder.add_orchard_output::<Infallible>(
                None,
                recipient,
                Zatoshis::const_from_u64(10_000),
                MemoBytes::empty(),
            ),
            Err(Error::OrchardBuilderNotAvailable)
        );

        builder
            .add_ironwood_output::<Infallible>(
                None,
                recipient,
                Zatoshis::const_from_u64(10_000),
                MemoBytes::empty(),
            )
            .unwrap();
        assert_eq!(
            builder.ironwood_builder.as_ref().map(|b| b.outputs().len()),
            Some(1)
        );
        assert_eq!(
            builder
                .ironwood_builder
                .as_ref()
                .unwrap()
                .num_actions()
                .unwrap(),
            1
        );
    }

    #[test]
    #[cfg(all(feature = "circuits", feature = "transparent-inputs"))]
    fn nu8_transparent_pczt_uses_v5_unless_v6_is_requested() {
        use ::transparent::keys::NonHardenedChildIndex;

        let mut network = nu7_test_network();
        network.nu8 = Some(12u32.into());
        for explicit_version in [None, Some(TxVersion::V6)] {
            let mut builder = Builder::new(
                network,
                12u32.into(),
                BuildConfig::Standard {
                    sapling_anchor: None,
                    orchard_anchor: None,
                    ironwood_anchor: None,
                    orchard_padding: BundlePadding::DEFAULT,
                    ironwood_padding: BundlePadding::DEFAULT,
                },
            );
            if let Some(version) = explicit_version {
                builder.propose_version::<Infallible>(version).unwrap();
            }

            let mut transparent_signing_set = TransparentSigningSet::new();
            let tsk =
                AccountPrivKey::from_seed(&TEST_NETWORK, &[0u8; 32], AccountId::ZERO).unwrap();
            let sk = tsk
                .derive_external_secret_key(NonHardenedChildIndex::ZERO)
                .unwrap();
            let pubkey = transparent_signing_set.add_key(sk);
            let prev_coin = TxOut::new(
                Zatoshis::const_from_u64(50000),
                tsk.to_account_pubkey()
                    .derive_external_ivk()
                    .unwrap()
                    .derive_address(NonHardenedChildIndex::ZERO)
                    .unwrap()
                    .script()
                    .into(),
            );

            builder
                .add_transparent_p2pkh_input(pubkey, OutPoint::fake(), prev_coin)
                .unwrap();
            builder
                .add_transparent_output(
                    &TransparentAddress::PublicKeyHash([0; 20]),
                    Zatoshis::const_from_u64(40000),
                )
                .unwrap();

            let res = builder
                .build_for_pczt(
                    thread_rng(),
                    &crate::transaction::fees::zip317::FeeRule::standard(),
                )
                .unwrap();
            assert_eq!(
                res.pczt_parts.version,
                explicit_version.unwrap_or(TxVersion::V5)
            );
            assert_eq!(
                res.pczt_parts.consensus_branch_id,
                zcash_protocol::consensus::BranchId::Nu8
            );
        }
    }

    #[test]
    #[cfg(all(feature = "circuits", feature = "pczt"))]
    fn build_for_pczt_accepts_v6_when_ironwood_is_used() {
        let mut builder = Builder::new(
            nu6_3_test_network(),
            10u32.into(),
            BuildConfig::Standard {
                sapling_anchor: None,
                orchard_anchor: None,
                ironwood_anchor: Some(orchard::Anchor::empty_tree()),
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            },
        );
        let recipient = orchard::keys::FullViewingKey::from(
            &orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
        )
        .address_at(0u32, orchard::keys::Scope::External);
        builder
            .add_ironwood_output::<crate::transaction::fees::zip317::FeeRule>(
                None,
                recipient,
                Zatoshis::const_from_u64(10_000),
                MemoBytes::empty(),
            )
            .unwrap();

        assert_matches!(
            builder.build_for_pczt(
                thread_rng(),
                &crate::transaction::fees::zip317::FeeRule::standard(),
            ),
            Err(Error::InsufficientFunds(_))
        );
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn required_ironwood_padding_needs_v6_at_nu8() {
        let mut network = nu7_test_network();
        network.nu8 = Some(12u32.into());
        let mut builder = Builder::new(
            network,
            12u32.into(),
            BuildConfig::Standard {
                sapling_anchor: None,
                orchard_anchor: None,
                ironwood_anchor: Some(orchard::Anchor::empty_tree()),
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding {
                    bundle_required: true,
                    ..BundlePadding::DEFAULT
                },
            },
        );
        assert_eq!(
            builder.transaction_version::<Infallible>().unwrap(),
            TxVersion::V6
        );
        assert!(
            builder
                .propose_version::<Infallible>(TxVersion::V5)
                .is_err()
        );
    }

    #[test]
    #[cfg(all(feature = "circuits", feature = "pczt"))]
    fn build_for_pczt_accepts_ironwood_under_nu8() {
        let mut network = nu7_test_network();
        network.nu8 = Some(12u32.into());
        let mut builder = Builder::new(
            network,
            12u32.into(),
            BuildConfig::Standard {
                sapling_anchor: None,
                orchard_anchor: None,
                ironwood_anchor: Some(orchard::Anchor::empty_tree()),
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            },
        );
        let recipient = orchard::keys::FullViewingKey::from(
            &orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
        )
        .address_at(0u32, orchard::keys::Scope::External);
        builder
            .add_ironwood_output::<crate::transaction::fees::zip317::FeeRule>(
                None,
                recipient,
                Zatoshis::const_from_u64(10_000),
                MemoBytes::empty(),
            )
            .unwrap();

        assert_eq!(
            builder.transaction_version::<Infallible>().unwrap(),
            TxVersion::V6
        );
        // The Ironwood output is accepted; only the missing funds stop the build.
        assert_matches!(
            builder.build_for_pczt(
                thread_rng(),
                &crate::transaction::fees::zip317::FeeRule::standard(),
            ),
            Err(Error::InsufficientFunds(_))
        );
    }

    /// From NU8 the builder refuses Sapling outputs worth more than the Sapling spends
    /// (ZIP 219), before it checks that the inputs cover the outputs.
    #[test]
    #[cfg(all(feature = "circuits", feature = "pczt"))]
    fn build_for_pczt_refuses_sapling_deposits_from_nu8() {
        let mut network = nu7_test_network();
        network.nu8 = Some(12u32.into());
        let recipient = ExtendedSpendingKey::master(&[0; 32]).default_address().1;
        let build = |height: u32| {
            let mut builder = Builder::new(
                network,
                height.into(),
                BuildConfig::Standard {
                    sapling_anchor: Some(sapling::Anchor::empty_tree()),
                    orchard_anchor: None,
                    ironwood_anchor: None,
                    orchard_padding: BundlePadding::DEFAULT,
                    ironwood_padding: BundlePadding::DEFAULT,
                },
            );
            builder
                .add_sapling_output::<crate::transaction::fees::zip317::FeeRule>(
                    None,
                    recipient,
                    Zatoshis::const_from_u64(10_000),
                    MemoBytes::empty(),
                )
                .unwrap();
            builder
                .build_for_pczt(
                    thread_rng(),
                    &crate::transaction::fees::zip317::FeeRule::standard(),
                )
                .err()
        };
        assert_matches!(build(12), Some(Error::SaplingDeposit));
        assert_matches!(build(11), Some(Error::InsufficientFunds(_)));
    }

    #[test]
    #[cfg(all(feature = "circuits", feature = "pczt"))]
    fn build_for_pczt_rejects_explicit_v5_when_ironwood_is_used() {
        let mut builder = Builder::new(
            nu6_3_test_network(),
            10u32.into(),
            BuildConfig::Standard {
                sapling_anchor: None,
                orchard_anchor: None,
                ironwood_anchor: Some(orchard::Anchor::empty_tree()),
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            },
        );
        builder
            .propose_version::<Infallible>(TxVersion::V5)
            .unwrap();

        let recipient = orchard::keys::FullViewingKey::from(
            &orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
        )
        .address_at(0u32, orchard::keys::Scope::External);
        builder
            .add_ironwood_output::<crate::transaction::fees::zip317::FeeRule>(
                None,
                recipient,
                Zatoshis::const_from_u64(10_000),
                MemoBytes::empty(),
            )
            .unwrap();

        assert_matches!(
            builder.build_for_pczt(
                thread_rng(),
                &crate::transaction::fees::zip317::FeeRule::standard(),
            ),
            Err(Error::TargetIncompatible(
                BranchId::Nu6_3,
                TxVersion::V5,
                None
            ))
        );
    }

    /// Test helper: returns a full viewing key, an Orchard note carrying the given
    /// note plaintext `version`, and a dummy Merkle path, for exercising the
    /// Ironwood builder's note-version handling.
    #[cfg(feature = "circuits")]
    fn ironwood_note_with_version(
        version: orchard::note::NoteVersion,
    ) -> (
        orchard::keys::FullViewingKey,
        orchard::Note,
        orchard::tree::MerklePath,
    ) {
        let sk = orchard::keys::SpendingKey::from_bytes([7; 32]).unwrap();
        let fvk = orchard::keys::FullViewingKey::from(&sk);
        let recipient = fvk.address_at(0u32, orchard::keys::Scope::External);
        let value = orchard::value::NoteValue::from_raw(99);
        let rho = orchard::note::Rho::from_bytes(&[1; 32]).unwrap();
        let rseed = (0u8..=255)
            .find_map(|b| orchard::note::RandomSeed::from_bytes([b; 32], &rho).into_option())
            .expect("at least one test rseed is valid");
        let note = orchard::Note::from_parts(recipient, value, rho, rseed, version).unwrap();
        let zero = orchard::tree::MerkleHashOrchard::from_bytes(&[0; 32]).unwrap();
        let merkle_path = orchard::tree::MerklePath::from_parts(0, [zero; 32]);

        (fvk, note, merkle_path)
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn note_commitment_and_nullifier_depend_on_note_version() {
        let (fvk, v2_note, _) = ironwood_note_with_version(orchard::note::NoteVersion::V2);
        let (_, v3_note, _) = ironwood_note_with_version(orchard::note::NoteVersion::V3);

        // The notes share every field except the note plaintext version (lead byte
        // 0x02 vs 0x03), which must domain-separate both the commitment and the
        // nullifier.
        assert_ne!(
            orchard::note::ExtractedNoteCommitment::from(v2_note.commitment()).to_bytes(),
            orchard::note::ExtractedNoteCommitment::from(v3_note.commitment()).to_bytes(),
        );
        assert_ne!(
            v2_note.nullifier(&fvk).to_bytes(),
            v3_note.nullifier(&fvk).to_bytes(),
        );
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn add_ironwood_spend_rejects_v2_note_version() {
        let mut builder = Builder::new(
            nu6_3_test_network(),
            10u32.into(),
            BuildConfig::Standard {
                sapling_anchor: None,
                orchard_anchor: None,
                ironwood_anchor: Some(orchard::Anchor::empty_tree()),
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            },
        );
        let (fvk, note, merkle_path) = ironwood_note_with_version(orchard::note::NoteVersion::V2);

        assert_matches!(
            builder.add_ironwood_spend::<Infallible>(fvk, note, merkle_path),
            Err(Error::IronwoodSpendUnsupportedNoteVersion(
                orchard::note::NoteVersion::V2
            ))
        );
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn orchard_action_count_uses_cross_address_disabled_count() {
        let spend_sk = orchard::keys::SpendingKey::from_bytes([7; 32]).unwrap();
        let spend_fvk = orchard::keys::FullViewingKey::from(&spend_sk);
        let spend_recipient = spend_fvk.address_at(0u32, orchard::keys::Scope::External);
        let rho = orchard::note::Rho::from_bytes(&[1; 32]).unwrap();
        let rseed = (0u8..=255)
            .find_map(|b| orchard::note::RandomSeed::from_bytes([b; 32], &rho).into_option())
            .expect("at least one test rseed is valid");
        let note = orchard::Note::from_parts(
            spend_recipient,
            orchard::value::NoteValue::from_raw(10_000),
            rho,
            rseed,
            orchard::note::NoteVersion::V2,
        )
        .unwrap();
        let leaf = orchard::tree::MerkleHashOrchard::from_cmx(&note.commitment().into());
        let mut tree = CommitmentTree::<orchard::tree::MerkleHashOrchard, 32>::empty();
        tree.append(leaf).unwrap();
        let witness = IncrementalWitness::from_tree(tree).unwrap();
        let anchor = witness.root().into();
        let merkle_path = witness.path().unwrap().into();

        let mut builder = orchard::builder::Builder::new(
            orchard::builder::BundleType::DEFAULT,
            orchard::bundle::BundleVersion::orchard_v3(),
            orchard::bundle::BundleVersion::orchard_v3().default_flags(),
            anchor,
        )
        .unwrap();

        builder.add_spend(spend_fvk, note, merkle_path).unwrap();

        for seed in [[8u8; 32], [9u8; 32]] {
            let change_fvk = orchard::keys::FullViewingKey::from(
                &orchard::keys::SpendingKey::from_bytes(seed).unwrap(),
            );
            let recipient = change_fvk.address_at(0u32, orchard::keys::Scope::Internal);
            builder
                .add_change_output(
                    change_fvk,
                    None,
                    recipient,
                    orchard::value::NoteValue::from_raw(1_000),
                    [0u8; 512],
                )
                .unwrap();
        }

        assert_eq!(builder.spends().len(), 1);
        assert_eq!(builder.changes().len(), 2);
        let predicted = builder.num_actions().unwrap();
        assert_eq!(predicted, 3);
        let (bundle, _) = builder.build_for_pczt(rand::rng()).unwrap();
        assert_eq!(bundle.actions().len(), predicted);
    }

    /// `BuildConfig::Standard`'s `orchard_padding` controls padding: the
    /// padded default counts a single-output bundle as 2 actions, while
    /// `UNPADDED` counts exactly the requested single action.
    #[test]
    #[cfg(feature = "circuits")]
    fn orchard_padding_controls_padding() {
        let recipient = orchard::keys::FullViewingKey::from(
            &orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
        )
        .address_at(0u32, orchard::keys::Scope::External);

        let config_with = |padding| BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: Some(orchard::Anchor::empty_tree()),
            ironwood_anchor: Some(orchard::Anchor::empty_tree()),
            orchard_padding: padding,
            ironwood_padding: BundlePadding::DEFAULT,
        };

        let count_for = |padding| {
            let config = config_with(padding);
            let mut builder = config
                .orchard_builder(orchard::bundle::BundleVersion::orchard_v3())
                .unwrap();
            builder
                .add_change_output(
                    orchard::keys::FullViewingKey::from(
                        &orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
                    ),
                    None,
                    recipient,
                    orchard::value::NoteValue::from_raw(10_000),
                    [0u8; 512],
                )
                .unwrap();
            builder.num_actions().unwrap()
        };

        assert_eq!(count_for(BundlePadding::DEFAULT), 2);
        assert_eq!(count_for(BundlePadding::UNPADDED), 1);
    }

    /// Each Orchard protocol value pool's builder takes its padding from its
    /// own `BuildConfig::Standard` field.
    #[test]
    #[cfg(feature = "circuits")]
    fn orchard_protocol_padding_is_per_pool() {
        let bundle_types = |orchard_padding, ironwood_padding| {
            let builder = Builder::new(
                nu6_3_test_network(),
                zcash_protocol::consensus::BlockHeight::from_u32(10),
                BuildConfig::Standard {
                    sapling_anchor: None,
                    orchard_anchor: Some(orchard::Anchor::empty_tree()),
                    ironwood_anchor: Some(orchard::Anchor::empty_tree()),
                    orchard_padding,
                    ironwood_padding,
                },
            );

            (
                builder.orchard_builder.as_ref().unwrap().bundle_type(),
                builder.ironwood_builder.as_ref().unwrap().bundle_type(),
            )
        };

        for (orchard_padding, ironwood_padding) in [
            (BundlePadding::DEFAULT, BundlePadding::DEFAULT),
            (BundlePadding::UNPADDED, BundlePadding::DEFAULT),
            (BundlePadding::DEFAULT, BundlePadding::UNPADDED),
        ] {
            assert_eq!(
                bundle_types(orchard_padding, ironwood_padding),
                (
                    orchard_padding.bundle_type(),
                    ironwood_padding.bundle_type()
                ),
            );
        }
    }

    /// A padded Orchard bundle and an unpadded Ironwood bundle can be combined in
    /// one transaction: one real Orchard spend pads to 2 actions while the single
    /// Ironwood output stays at 1.
    #[test]
    #[cfg(all(feature = "circuits", feature = "pczt"))]
    fn per_pool_bundle_types_build_two_plus_one_pczt() {
        let spend_fvk = orchard::keys::FullViewingKey::from(
            &orchard::keys::SpendingKey::from_bytes([7; 32]).unwrap(),
        );
        let recipient = spend_fvk.address_at(0u32, orchard::keys::Scope::External);
        let rho = orchard::note::Rho::from_bytes(&[1; 32]).unwrap();
        let rseed = (0u8..=255)
            .find_map(|b| orchard::note::RandomSeed::from_bytes([b; 32], &rho).into_option())
            .expect("at least one test rseed is valid");
        let note = orchard::Note::from_parts(
            recipient,
            orchard::value::NoteValue::from_raw(100_000),
            rho,
            rseed,
            orchard::note::NoteVersion::V2,
        )
        .unwrap();
        let zero = orchard::tree::MerkleHashOrchard::from_bytes(&[0; 32]).unwrap();
        let merkle_path = orchard::tree::MerklePath::from_parts(0, [zero; 32]);
        let orchard_anchor = merkle_path.root(note.commitment().into());

        let mut builder = Builder::new(
            nu6_3_test_network(),
            zcash_protocol::consensus::BlockHeight::from_u32(10),
            BuildConfig::Standard {
                sapling_anchor: None,
                orchard_anchor: Some(orchard_anchor),
                ironwood_anchor: Some(orchard::Anchor::empty_tree()),
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::UNPADDED,
            },
        );
        builder
            .add_orchard_spend::<crate::transaction::fees::zip317::FeeRule>(
                spend_fvk,
                note,
                merkle_path,
            )
            .unwrap();
        builder
            .add_ironwood_output::<crate::transaction::fees::zip317::FeeRule>(
                None,
                recipient,
                Zatoshis::const_from_u64(85_000),
                MemoBytes::empty(),
            )
            .unwrap();

        let result = builder
            .build_for_pczt(
                thread_rng(),
                &crate::transaction::fees::zip317::FeeRule::standard(),
            )
            .unwrap();
        assert_eq!(
            result.pczt_parts.orchard.as_ref().unwrap().actions().len(),
            2
        );
        assert_eq!(
            result.pczt_parts.ironwood.as_ref().unwrap().actions().len(),
            1
        );
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn add_orchard_change_output_records_change() {
        let target_height = TEST_NETWORK
            .activation_height(NetworkUpgrade::Nu6_3)
            .unwrap();
        let mut builder = Builder::new(
            TEST_NETWORK,
            target_height,
            BuildConfig::Standard {
                sapling_anchor: None,
                orchard_anchor: Some(orchard::Anchor::empty_tree()),
                ironwood_anchor: None,
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            },
        );
        let fvk = orchard::keys::FullViewingKey::from(
            &orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
        );
        let recipient = fvk.address_at(0u32, orchard::keys::Scope::Internal);

        builder
            .add_orchard_change_output::<Infallible>(
                fvk,
                None,
                recipient,
                Zatoshis::const_from_u64(5_000),
                MemoBytes::empty(),
            )
            .unwrap();

        assert_eq!(
            builder.orchard_builder.as_ref().map(|b| b.changes().len()),
            Some(1)
        );
    }

    // This test only works with the transparent_inputs feature because we have to
    // be able to create a tx with a valid balance, without using Sapling inputs.
    #[test]
    #[cfg(feature = "transparent-inputs")]
    fn binding_sig_absent_if_no_shielded_spend_or_output() {
        use crate::transaction::builder::{self, TransparentBuilder};
        use ::transparent::{builder::TransparentSigningSet, keys::NonHardenedChildIndex};
        use zcash_protocol::consensus::NetworkUpgrade;

        let sapling_activation_height = TEST_NETWORK
            .activation_height(NetworkUpgrade::Sapling)
            .unwrap();

        // Create a builder with 0 fee, so we can construct t outputs
        let consensus_branch_id = BranchId::for_height(&TEST_NETWORK, sapling_activation_height);
        let mut builder = builder::Builder {
            params: TEST_NETWORK,
            proposed_version: None,
            branch: consensus_branch_id.into(),
            build_config: BuildConfig::Standard {
                sapling_anchor: Some(sapling::Anchor::empty_tree()),
                orchard_anchor: Some(orchard::Anchor::empty_tree()),
                ironwood_anchor: None,
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            },
            target_height: sapling_activation_height,
            expiry_height: sapling_activation_height + PRE_NU7_DEFAULT_TX_EXPIRY_DELTA,
            transparent_builder: TransparentBuilder::empty(),
            sapling_builder: None,
            orchard_builder: None,
            ironwood_builder: None,
            pq_builder: Default::default(),
            zip233_amount: Zatoshis::ZERO,
            _progress_notifier: (),
        };

        let mut transparent_signing_set = TransparentSigningSet::new();
        let tsk = AccountPrivKey::from_seed(&TEST_NETWORK, &[0u8; 32], AccountId::ZERO).unwrap();
        let sk = tsk
            .derive_external_secret_key(NonHardenedChildIndex::ZERO)
            .unwrap();
        let pubkey = transparent_signing_set.add_key(sk);
        let prev_coin = TxOut::new(
            Zatoshis::const_from_u64(50000),
            tsk.to_account_pubkey()
                .derive_external_ivk()
                .unwrap()
                .derive_address(NonHardenedChildIndex::ZERO)
                .unwrap()
                .script()
                .into(),
        );
        builder
            .add_transparent_p2pkh_input(pubkey, OutPoint::fake(), prev_coin)
            .unwrap();

        // Create a tx with only t output. No binding_sig should be present
        builder
            .add_transparent_output(
                &TransparentAddress::PublicKeyHash([0; 20]),
                Zatoshis::const_from_u64(40000),
            )
            .unwrap();

        let res = builder
            .mock_build(&transparent_signing_set, &[], &[], thread_rng())
            .unwrap();
        // No binding signature, because only t input and outputs
        assert!(res.transaction().sapling_bundle.is_none());
    }

    #[test]
    #[cfg(all(feature = "circuits", feature = "transparent-inputs"))]
    fn build_uses_overridden_expiry_height() {
        use ::transparent::keys::NonHardenedChildIndex;

        let tx_height = TEST_NETWORK
            .activation_height(NetworkUpgrade::Sapling)
            .unwrap();
        let build_config = BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::DEFAULT,
            ironwood_padding: BundlePadding::DEFAULT,
        };
        let mut builder =
            Builder::new(TEST_NETWORK, tx_height, build_config).with_expiry_height(0u32.into());

        let mut transparent_signing_set = TransparentSigningSet::new();
        let tsk = AccountPrivKey::from_seed(&TEST_NETWORK, &[0u8; 32], AccountId::ZERO).unwrap();
        let sk = tsk
            .derive_external_secret_key(NonHardenedChildIndex::ZERO)
            .unwrap();
        let pubkey = transparent_signing_set.add_key(sk);
        let prev_coin = TxOut::new(
            Zatoshis::const_from_u64(50_000),
            tsk.to_account_pubkey()
                .derive_external_ivk()
                .unwrap()
                .derive_address(NonHardenedChildIndex::ZERO)
                .unwrap()
                .script()
                .into(),
        );
        builder
            .add_transparent_p2pkh_input(pubkey, OutPoint::fake(), prev_coin)
            .unwrap();
        builder
            .add_transparent_output(
                &TransparentAddress::PublicKeyHash([0; 20]),
                Zatoshis::const_from_u64(40_000),
            )
            .unwrap();

        let res = builder
            .mock_build(&transparent_signing_set, &[], &[], thread_rng())
            .unwrap();
        assert_eq!(res.transaction().expiry_height(), 0u32.into());
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn build_rejects_mismatched_coinbase_expiry_height() {
        let tx_height = TEST_NETWORK
            .activation_height(NetworkUpgrade::Sapling)
            .unwrap();
        let build_config = BuildConfig::Coinbase { miner_data: None };
        let mut builder =
            Builder::new(TEST_NETWORK, tx_height, build_config).with_expiry_height(0u32.into());

        builder
            .add_transparent_output(
                &TransparentAddress::PublicKeyHash([0; 20]),
                Zatoshis::const_from_u64(50_000),
            )
            .unwrap();

        assert_matches!(
            builder.mock_build(&TransparentSigningSet::new(), &[], &[], thread_rng()),
            Err(Error::CoinbaseExpiryHeightMismatch {
                target_height,
                expiry_height,
            }) if target_height == tx_height && expiry_height == 0u32.into()
        );
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn binding_sig_present_if_shielded_spend() {
        let extsk = ExtendedSpendingKey::master(&[]);
        let dfvk = extsk.to_diversifiable_full_viewing_key();
        let to = dfvk.default_address().1;

        let mut rng = thread_rng();

        let note1 = to.create_note(
            sapling::value::NoteValue::from_raw(50000),
            Rseed::BeforeZip212(jubjub::Fr::random(&mut rng)),
        );
        let cmu1 = Node::from_cmu(&note1.cmu());
        let mut tree = CommitmentTree::<Node, 32>::empty();
        tree.append(cmu1).unwrap();
        let witness1 = IncrementalWitness::from_tree(tree).unwrap();

        let tx_height = TEST_NETWORK
            .activation_height(NetworkUpgrade::Sapling)
            .unwrap();

        let build_config = BuildConfig::Standard {
            sapling_anchor: Some(witness1.root().into()),
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::DEFAULT,
            ironwood_padding: BundlePadding::DEFAULT,
        };
        let mut builder = Builder::new(TEST_NETWORK, tx_height, build_config);

        // Create a tx with a sapling spend. binding_sig should be present
        builder
            .add_sapling_spend::<Infallible>(dfvk.fvk().clone(), note1, witness1.path().unwrap())
            .unwrap();

        builder
            .add_transparent_output(
                &TransparentAddress::PublicKeyHash([0; 20]),
                Zatoshis::const_from_u64(35000),
            )
            .unwrap();

        // A binding signature (and bundle) is present because there is a Sapling spend.
        let res = builder
            .mock_build(&TransparentSigningSet::new(), &[extsk], &[], thread_rng())
            .unwrap();
        assert!(res.transaction().sapling_bundle().is_some());
    }

    #[test]
    #[cfg(feature = "circuits")]
    fn fails_on_negative_change() {
        use crate::transaction::fees::zip317::MINIMUM_FEE;

        let mut rng = thread_rng();

        // Just use the master key as the ExtendedSpendingKey for this test
        let extsk = ExtendedSpendingKey::master(&[]);
        let tx_height = TEST_NETWORK
            .activation_height(NetworkUpgrade::Sapling)
            .unwrap();

        // Fails with no inputs or outputs
        // 0.0001 t-ZEC fee
        {
            let build_config = BuildConfig::Standard {
                sapling_anchor: None,
                orchard_anchor: None,
                ironwood_anchor: None,
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            };
            let builder = Builder::new(TEST_NETWORK, tx_height, build_config);
            assert_matches!(
                builder.mock_build(&TransparentSigningSet::new(), &[], &[], thread_rng()),
                Err(Error::InsufficientFunds(expected)) if expected == MINIMUM_FEE.into()
            );
        }

        let dfvk = extsk.to_diversifiable_full_viewing_key();
        let ovk = Some(dfvk.fvk().ovk);
        let to = dfvk.default_address().1;

        let extsks = &[extsk];

        // Fail if there is only a Sapling output
        // 0.0005 z-ZEC out, 0.0001 t-ZEC fee
        {
            let build_config = BuildConfig::Standard {
                sapling_anchor: Some(sapling::Anchor::empty_tree()),
                orchard_anchor: Some(orchard::Anchor::empty_tree()),
                ironwood_anchor: None,
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            };
            let mut builder = Builder::new(TEST_NETWORK, tx_height, build_config);
            builder
                .add_sapling_output::<Infallible>(
                    ovk,
                    to,
                    Zatoshis::const_from_u64(50000),
                    MemoBytes::empty(),
                )
                .unwrap();
            assert_matches!(
                builder.mock_build(&TransparentSigningSet::new(), extsks, &[], thread_rng()),
                Err(Error::InsufficientFunds(expected)) if
                    expected == (Zatoshis::const_from_u64(50000) + MINIMUM_FEE).unwrap().into()
            );
        }

        // Fail if there is only a transparent output
        // 0.0005 t-ZEC out, 0.0001 t-ZEC fee
        {
            let build_config = BuildConfig::Standard {
                sapling_anchor: Some(sapling::Anchor::empty_tree()),
                orchard_anchor: Some(orchard::Anchor::empty_tree()),
                ironwood_anchor: None,
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            };
            let mut builder = Builder::new(TEST_NETWORK, tx_height, build_config);
            builder
                .add_transparent_output(
                    &TransparentAddress::PublicKeyHash([0; 20]),
                    Zatoshis::const_from_u64(50000),
                )
                .unwrap();
            assert_matches!(
                builder.mock_build(&TransparentSigningSet::new(), extsks, &[], thread_rng()),
                Err(Error::InsufficientFunds(expected)) if expected ==
                    (Zatoshis::const_from_u64(50000) + MINIMUM_FEE).unwrap().into()
            );
        }

        let note1 = to.create_note(
            sapling::value::NoteValue::from_raw(59999),
            Rseed::BeforeZip212(jubjub::Fr::random(&mut rng)),
        );
        let cmu1 = Node::from_cmu(&note1.cmu());
        let mut tree = CommitmentTree::<Node, 32>::empty();
        tree.append(cmu1).unwrap();
        let mut witness1 = IncrementalWitness::from_tree(tree.clone()).unwrap();

        // Fail if there is insufficient input
        // 0.0003 z-ZEC out, 0.00015 t-ZEC out, 0.00015 t-ZEC fee, 0.00059999 z-ZEC in
        {
            let build_config = BuildConfig::Standard {
                sapling_anchor: Some(witness1.root().into()),
                orchard_anchor: Some(orchard::Anchor::empty_tree()),
                ironwood_anchor: None,
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            };
            let mut builder = Builder::new(TEST_NETWORK, tx_height, build_config);
            builder
                .add_sapling_spend::<Infallible>(
                    dfvk.fvk().clone(),
                    note1.clone(),
                    witness1.path().unwrap(),
                )
                .unwrap();
            builder
                .add_sapling_output::<Infallible>(
                    ovk,
                    to,
                    Zatoshis::const_from_u64(30000),
                    MemoBytes::empty(),
                )
                .unwrap();
            builder
                .add_transparent_output(
                    &TransparentAddress::PublicKeyHash([0; 20]),
                    Zatoshis::const_from_u64(15000),
                )
                .unwrap();
            assert_matches!(
                builder.mock_build(&TransparentSigningSet::new(), extsks, &[], thread_rng()),
                Err(Error::InsufficientFunds(expected)) if expected == ZatBalance::const_from_i64(1)
            );
        }

        let note2 = to.create_note(
            sapling::value::NoteValue::from_raw(1),
            Rseed::BeforeZip212(jubjub::Fr::random(&mut rng)),
        );
        let cmu2 = Node::from_cmu(&note2.cmu());
        tree.append(cmu2).unwrap();
        witness1.append(cmu2).unwrap();
        let witness2 = IncrementalWitness::from_tree(tree).unwrap();

        // Succeeds if there is sufficient input
        // 0.0003 z-ZEC out, 0.00015 t-ZEC out, 0.00015 t-ZEC fee, 0.0006 z-ZEC in
        {
            let build_config = BuildConfig::Standard {
                sapling_anchor: Some(witness1.root().into()),
                orchard_anchor: Some(orchard::Anchor::empty_tree()),
                ironwood_anchor: None,
                orchard_padding: BundlePadding::DEFAULT,
                ironwood_padding: BundlePadding::DEFAULT,
            };
            let mut builder = Builder::new(TEST_NETWORK, tx_height, build_config);
            builder
                .add_sapling_spend::<Infallible>(
                    dfvk.fvk().clone(),
                    note1.clone(),
                    witness1.path().unwrap(),
                )
                .unwrap();
            builder
                .add_sapling_spend::<Infallible>(
                    dfvk.fvk().clone(),
                    note2.clone(),
                    witness2.path().unwrap(),
                )
                .unwrap();
            builder
                .add_sapling_output::<Infallible>(
                    ovk,
                    to,
                    Zatoshis::const_from_u64(30000),
                    MemoBytes::empty(),
                )
                .unwrap();
            builder
                .add_transparent_output(
                    &TransparentAddress::PublicKeyHash([0; 20]),
                    Zatoshis::const_from_u64(15000),
                )
                .unwrap();
            let res = builder
                .mock_build(&TransparentSigningSet::new(), extsks, &[], thread_rng())
                .unwrap();
            assert_eq!(
                res.transaction()
                    .fee_paid(|_| Err(BalanceError::Overflow))
                    .unwrap(),
                Some(Zatoshis::const_from_u64(15_000))
            );
        }
    }

    #[cfg(all(feature = "circuits", feature = "std"))]
    #[test]
    fn cached_orchard_proving_key_reuses_current_and_rejects_historical() {
        use core::ptr;
        use orchard::circuit::OrchardCircuitVersion;

        use super::cached_orchard_proving_key;

        let version = OrchardCircuitVersion::PostNu6_3;
        assert!(ptr::eq(
            cached_orchard_proving_key(version).unwrap(),
            cached_orchard_proving_key(version).unwrap()
        ));
        for version in [
            OrchardCircuitVersion::InsecurePreNu6_2,
            OrchardCircuitVersion::FixedPostNu6_2,
        ] {
            assert_eq!(
                cached_orchard_proving_key(version)
                    .unwrap_err()
                    .circuit_version(),
                version
            );
        }
    }

    /// `Builder::build_on_branch` signs Sapling, Orchard, and Ironwood spends and binding
    /// signatures under an unfamiliar compatible NU8 branch ID (in both v6 and v7), and
    /// rejects those signatures under the compiled `BranchId::Nu8` sighash.
    #[test]
    #[cfg(all(feature = "circuits", feature = "wallet"))]
    fn build_on_branch_signs_and_verifies_sapling_orchard_and_ironwood() {
        use alloc::{vec, vec::Vec};
        use orchard::{
            ValuePool,
            bundle::{BatchValidator, SignatureDigests as OrchardDigests},
            circuit::VerifyingKey,
            keys::{FullViewingKey, Scope, SpendAuthorizingKey, SpendingKey},
            note::{NoteVersion, RandomSeed, Rho},
            tree::{MerkleHashOrchard, MerklePath},
        };
        use rand::{SeedableRng, rngs::StdRng};
        use sapling::{
            prover::mock::{MockOutputProver, MockSpendProver},
            value::CommitmentSum,
        };
        use zcash_protocol::consensus::BranchId;

        use crate::transaction::{
            Authorization, Transaction, TransactionBranch, TransactionData,
            components::orchard::bundle_version_for_branch,
            fees::zip317,
            sighash::{SignableInput, V7SignatureHashes, signature_hash},
            txid::TxIdDigester,
            v7::ShieldedBundleType,
        };

        struct Verifying;
        impl Authorization for Verifying {
            type TransparentAuth = ::transparent::builder::Unauthorized;
            type SaplingAuth = ::sapling::bundle::Authorized;
            type OrchardAuth = orchard::bundle::Authorized;
        }

        let orchard_note = |seed: [u8; 32], version: NoteVersion, rho_byte: u8| {
            let sk = SpendingKey::from_bytes(seed).unwrap();
            let fvk = FullViewingKey::from(&sk);
            let rho = Rho::from_bytes(&[rho_byte; 32]).unwrap();
            let rseed = (0u8..=255)
                .find_map(|b| RandomSeed::from_bytes([b; 32], &rho).into_option())
                .expect("at least one test rseed is valid");
            let note = orchard::Note::from_parts(
                fvk.address_at(0u32, Scope::External),
                orchard::value::NoteValue::from_raw(50_000),
                rho,
                rseed,
                version,
            )
            .unwrap();
            let path =
                MerklePath::from_parts(0, [MerkleHashOrchard::from_bytes(&[0; 32]).unwrap(); 32]);
            let anchor = path.root(note.commitment().into());
            (SpendAuthorizingKey::from(&sk), fvk, note, path, anchor)
        };

        let mut network = nu7_test_network();
        network.nu8 = Some(12u32.into());
        let raw = 0x1234_5678;
        let future = TransactionBranch::compatible_nu8(raw).unwrap();
        let compiled_nu8: TransactionBranch = BranchId::Nu8.into();

        let sapling_extsk = ExtendedSpendingKey::master(&[1; 32]);
        let sapling_dfvk = sapling_extsk.to_diversifiable_full_viewing_key();
        let sapling_note = sapling_dfvk.default_address().1.create_note(
            ::sapling::value::NoteValue::from_raw(50_000),
            Rseed::AfterZip212([1; 32]),
        );
        let mut sapling_tree = CommitmentTree::<Node, 32>::empty();
        sapling_tree
            .append(Node::from_cmu(&sapling_note.cmu()))
            .unwrap();
        let sapling_witness = IncrementalWitness::from_tree(sapling_tree).unwrap();
        let sapling_anchor = sapling_witness.root().into();
        let sapling_path = sapling_witness.path().unwrap();

        let (orchard_sak, orchard_fvk, orchard_note_v2, orchard_path, orchard_anchor) =
            orchard_note([2; 32], NoteVersion::V2, 1);
        let (ironwood_sak, ironwood_fvk, ironwood_note_v3, ironwood_path, ironwood_anchor) =
            orchard_note([3; 32], NoteVersion::V3, 2);
        let orchard_saks = [orchard_sak, ironwood_sak];
        let ironwood_recipient = ironwood_fvk.address_at(0u32, Scope::External);

        let vk = VerifyingKey::build(
            bundle_version_for_branch(BranchId::Nu8, ValuePool::Orchard)
                .unwrap()
                .circuit_version(),
        );
        let fee_rule = zip317::FeeRule::standard();

        for version in [TxVersion::V6, TxVersion::V7] {
            let mut builder = Builder::new(
                network,
                12u32.into(),
                BuildConfig::Standard {
                    sapling_anchor: Some(sapling_anchor),
                    orchard_anchor: Some(orchard_anchor),
                    ironwood_anchor: Some(ironwood_anchor),
                    orchard_padding: BundlePadding::UNPADDED,
                    ironwood_padding: BundlePadding::UNPADDED,
                },
            );
            if version == TxVersion::V7 {
                builder
                    .propose_version::<Infallible>(TxVersion::V7)
                    .unwrap();
            }
            builder
                .add_sapling_spend::<Infallible>(
                    sapling_dfvk.fvk().clone(),
                    sapling_note.clone(),
                    sapling_path.clone(),
                )
                .unwrap();
            builder
                .add_orchard_spend::<Infallible>(
                    orchard_fvk.clone(),
                    orchard_note_v2,
                    orchard_path.clone(),
                )
                .unwrap();
            builder
                .add_ironwood_spend::<Infallible>(
                    ironwood_fvk.clone(),
                    ironwood_note_v3,
                    ironwood_path.clone(),
                )
                .unwrap();
            let fee = builder.get_fee(&fee_rule).unwrap();
            builder
                .add_ironwood_output::<Infallible>(
                    None,
                    ironwood_recipient,
                    (Zatoshis::const_from_u64(150_000) - fee).unwrap(),
                    MemoBytes::empty(),
                )
                .unwrap();
            assert_eq!(builder.get_fee(&fee_rule).unwrap(), fee);

            let built = builder
                .build_on_branch(
                    future,
                    &TransparentSigningSet::new(),
                    core::slice::from_ref(&sapling_extsk),
                    &orchard_saks,
                    StdRng::from_seed([9; 32]),
                    &MockSpendProver,
                    &MockOutputProver,
                    &fee_rule,
                )
                .unwrap();
            let tx = built.transaction();
            assert_eq!(tx.version(), version);
            assert_eq!(tx.transaction_branch(), future);

            // Round-trip over the wire: ordinary reads fail, explicit branch reads match.
            let mut wire = Vec::new();
            tx.write(&mut wire).unwrap();
            assert!(Transaction::read(&wire[..], BranchId::Nu8).is_err());
            assert!(
                Transaction::read_for_branch(
                    &wire[..],
                    TransactionBranch::compatible_nu8(raw + 1).unwrap(),
                )
                .is_err()
            );
            let parsed = Transaction::read_for_branch(&wire[..], future).unwrap();
            assert_eq!(parsed.version(), version);
            assert_eq!(parsed.transaction_branch(), future);
            assert_eq!(parsed.transaction_branch().raw(), raw);
            assert_eq!(parsed.consensus_branch_id(), BranchId::Nu8);
            assert_eq!(parsed.txid(), tx.txid());
            assert_eq!(parsed.auth_commitment(), tx.auth_commitment());

            let sapling = parsed.sapling_bundle().unwrap();
            let orchard_bundle = parsed.orchard_bundle().unwrap();
            let ironwood_bundle = parsed.ironwood_bundle().unwrap();
            assert_eq!(sapling.shielded_spends().len(), 1);
            assert_eq!(orchard_bundle.actions().len(), 1);
            assert_eq!(ironwood_bundle.actions().len(), 1);

            let verify_all = |branch: TransactionBranch, expected_ok: bool| {
                let verifying = TransactionData::<Verifying> {
                    version: parsed.version(),
                    branch,
                    lock_time: parsed.lock_time(),
                    expiry_height: parsed.expiry_height(),
                    transparent_bundle: None,
                    sprout_bundle: None,
                    sapling_bundle: Some(sapling.clone()),
                    orchard_bundle: Some(orchard_bundle.clone()),
                    ironwood_bundle: Some(ironwood_bundle.clone()),
                    v7: parsed.v7_fields().cloned(),
                    pq: None,
                };

                let shared_v6 = (version == TxVersion::V6).then(|| {
                    let txid_parts = verifying.digest(TxIdDigester);
                    *signature_hash(&verifying, &SignableInput::Shielded, &txid_parts)
                        .unwrap()
                        .as_ref()
                });
                let v7_hashes = (version == TxVersion::V7)
                    .then(|| V7SignatureHashes::new(&verifying, &[]).unwrap());

                // Sapling spend auth + binding signatures.
                let (sapling_spends, sapling_binding) = match (shared_v6, &v7_hashes) {
                    (Some(h), None) => (vec![h; sapling.shielded_spends().len()], h),
                    (None, Some(prepared)) => {
                        let d = prepared
                            .shielded_sighashes(ShieldedBundleType::Sapling)
                            .unwrap();
                        (d.spend_auth().to_vec(), d.binding())
                    }
                    _ => unreachable!(),
                };
                for (spend, digest) in sapling.shielded_spends().iter().zip(&sapling_spends) {
                    assert_eq!(
                        spend.rk().verify(digest, spend.spend_auth_sig()).is_ok(),
                        expected_ok,
                        "{version:?} sapling spend auth on {branch:?}"
                    );
                }
                let sapling_bvk =
                    (CommitmentSum::try_sum(sapling.shielded_spends().iter().map(|s| s.cv()))
                        .unwrap()
                        - CommitmentSum::try_sum(
                            sapling.shielded_outputs().iter().map(|o| o.cv()),
                        )
                        .unwrap())
                    .into_bvk(*sapling.value_balance());
                assert_eq!(
                    sapling_bvk
                        .verify(&sapling_binding, &sapling.authorization().binding_sig)
                        .is_ok(),
                    expected_ok,
                    "{version:?} sapling binding on {branch:?}"
                );

                // Orchard and Ironwood spend auth + binding signatures + batch proof validation.
                for (pool, bundle) in [
                    (ValuePool::Orchard, orchard_bundle),
                    (ValuePool::Ironwood, ironwood_bundle),
                ] {
                    let (spend_digests, binding_digest, batch_digests) =
                        match (shared_v6, &v7_hashes) {
                            (Some(h), None) => {
                                (vec![h; bundle.actions().len()], h, OrchardDigests::from(h))
                            }
                            (None, Some(prepared)) => {
                                let d = prepared.shielded_sighashes(pool.into()).unwrap();
                                (
                                    d.spend_auth().to_vec(),
                                    d.binding(),
                                    d.into_orchard_digests(pool).unwrap(),
                                )
                            }
                            _ => unreachable!(),
                        };
                    for (action, digest) in bundle.actions().iter().zip(&spend_digests) {
                        assert_eq!(
                            action.rk().verify(digest, action.authorization()).is_ok(),
                            expected_ok,
                            "{version:?} {pool:?} spend auth on {branch:?}"
                        );
                    }
                    assert_eq!(
                        bundle
                            .binding_validating_key()
                            .verify(&binding_digest, bundle.authorization().binding_signature())
                            .is_ok(),
                        expected_ok,
                        "{version:?} {pool:?} binding on {branch:?}"
                    );
                    let mut validator = BatchValidator::new(&vk);
                    validator.add_bundle(bundle, batch_digests).unwrap();
                    assert_eq!(
                        validator.validate(StdRng::from_seed([10; 32])),
                        expected_ok,
                        "{version:?} {pool:?} batch validate on {branch:?}"
                    );
                }
            };

            verify_all(future, true);
            verify_all(compiled_nu8, false);
        }
    }
}

#[cfg(all(test, feature = "circuits"))]
mod coinbase_tests {
    use super::{BuildConfig, Builder, Error};
    #[cfg(feature = "wallet")]
    use crate::transaction::fees::zip317;
    use alloc::{string::ToString, vec::Vec};
    use rand::{SeedableRng, rngs::StdRng};
    use rand_core::Rng;
    use sapling::prover::mock::{MockOutputProver, MockSpendProver};
    use transparent::address::TransparentAddress;
    use zcash_protocol::{
        consensus::{NetworkUpgrade, Parameters, TEST_NETWORK},
        value::Zatoshis,
    };

    fn builder() -> Builder<zcash_protocol::consensus::TestNetwork, ()> {
        let height = TEST_NETWORK
            .activation_height(NetworkUpgrade::Sapling)
            .unwrap();
        let mut builder = Builder::new(
            TEST_NETWORK,
            height,
            BuildConfig::Coinbase { miner_data: None },
        );
        builder
            .add_transparent_output(
                &TransparentAddress::PublicKeyHash([7; 20]),
                Zatoshis::const_from_u64(50_000),
            )
            .unwrap();
        builder
    }

    #[test]
    fn coinbase_entry_point_builds_without_wallet_keys() {
        let result = builder()
            .build_coinbase(
                StdRng::from_seed([3; 32]),
                &MockSpendProver,
                &MockOutputProver,
            )
            .unwrap();
        assert_eq!(
            result.transaction().transparent_bundle().unwrap().vin.len(),
            1
        );
    }

    #[test]
    fn coinbase_entry_point_checks_expiry_height() {
        assert!(matches!(
            builder().with_expiry_height(0u32.into()).build_coinbase(
                StdRng::from_seed([3; 32]),
                &MockSpendProver,
                &MockOutputProver
            ),
            Err(Error::CoinbaseExpiryHeightMismatch { .. })
        ));
    }

    #[test]
    fn coinbase_entry_point_rejects_standard_configuration() {
        let height = TEST_NETWORK
            .activation_height(NetworkUpgrade::Sapling)
            .unwrap();
        let builder = Builder::new(
            TEST_NETWORK,
            height,
            BuildConfig::Standard {
                sapling_anchor: None,
                orchard_anchor: None,
                ironwood_anchor: None,
                orchard_padding: super::BundlePadding::DEFAULT,
                ironwood_padding: super::BundlePadding::DEFAULT,
            },
        );
        let error = builder
            .build_coinbase(
                StdRng::from_seed([3; 32]),
                &MockSpendProver,
                &MockOutputProver,
            )
            .unwrap_err();
        assert!(matches!(
            error,
            Error::Coinbase(transparent::coinbase::Error::InvalidBuilderConfiguration)
        ));
        assert_eq!(
            error.to_string(),
            "An error occurred in constructing a coinbase transaction: coinbase construction requires a coinbase builder configuration"
        );
    }

    /// These expectations were captured from the existing wallet-enabled `build` path.
    /// The raw address keeps this test available when wallet derivation is disabled.
    #[test]
    fn coinbase_without_wallet_keys_matches_recorded_bytes_and_randomness() {
        let recipient = sapling::PaymentAddress::from_bytes(&[
            35, 152, 134, 175, 171, 126, 51, 179, 80, 154, 204, 131, 202, 59, 161, 197, 12, 169,
            63, 15, 58, 75, 252, 230, 41, 105, 97, 167, 49, 154, 155, 252, 87, 82, 97, 248, 234,
            112, 79, 62, 139, 181, 7,
        ])
        .unwrap();
        for (sapling_output, expected_digest, expected_length, expected_next) in [
            (
                false,
                [
                    254, 152, 165, 92, 10, 7, 35, 29, 182, 189, 204, 232, 80, 16, 237, 32, 67, 91,
                    198, 194, 143, 194, 177, 44, 113, 24, 99, 27, 114, 14, 209, 32,
                ],
                108,
                18405794169770496134,
            ),
            (
                true,
                [
                    166, 192, 146, 101, 195, 169, 91, 132, 32, 107, 138, 164, 58, 177, 54, 121,
                    180, 183, 152, 182, 181, 165, 1, 253, 0, 71, 128, 33, 90, 0, 87, 74,
                ],
                1120,
                9618448918181517992,
            ),
        ] {
            let mut builder = builder();
            if sapling_output {
                builder
                    .add_sapling_output::<core::convert::Infallible>(
                        None,
                        recipient,
                        Zatoshis::const_from_u64(10_000),
                        zcash_protocol::memo::MemoBytes::empty(),
                    )
                    .unwrap();
            }
            let mut rng = StdRng::from_seed([3; 32]);
            let result = builder
                .build_coinbase(&mut rng, &MockSpendProver, &MockOutputProver)
                .unwrap();
            let mut bytes = Vec::new();
            result.transaction().write(&mut bytes).unwrap();
            assert_eq!(bytes.len(), expected_length);
            assert_eq!(
                blake2b_simd::Params::new()
                    .hash_length(32)
                    .hash(&bytes)
                    .as_bytes(),
                expected_digest
            );
            assert_eq!(rng.next_u64(), expected_next);
        }
    }

    #[cfg(feature = "wallet")]
    #[test]
    fn coinbase_entry_points_preserve_bytes_and_randomness() {
        for sapling_output in [false, true] {
            let make_builder = || {
                let mut b = builder();
                if sapling_output {
                    let to = sapling::zip32::ExtendedSpendingKey::master(&[4; 32])
                        .default_address()
                        .1;
                    b.add_sapling_output::<core::convert::Infallible>(
                        None,
                        to,
                        Zatoshis::const_from_u64(10_000),
                        zcash_protocol::memo::MemoBytes::empty(),
                    )
                    .unwrap();
                }
                b
            };
            let mut old_rng = StdRng::from_seed([3; 32]);
            let mut new_rng = StdRng::from_seed([3; 32]);
            let old = make_builder()
                .build(
                    &transparent::builder::TransparentSigningSet::new(),
                    &[],
                    &[],
                    &mut old_rng,
                    &MockSpendProver,
                    &MockOutputProver,
                    &zip317::FeeRule::standard(),
                )
                .unwrap();
            let new = make_builder()
                .build_coinbase(&mut new_rng, &MockSpendProver, &MockOutputProver)
                .unwrap();
            let mut old_bytes = Vec::new();
            let mut new_bytes = Vec::new();
            old.transaction().write(&mut old_bytes).unwrap();
            new.transaction().write(&mut new_bytes).unwrap();
            assert_eq!(old_bytes, new_bytes);
            assert_eq!(old_rng.next_u64(), new_rng.next_u64());
        }
    }
}
