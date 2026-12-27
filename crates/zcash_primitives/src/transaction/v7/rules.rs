//! The ZIP 248 bundle-local rules that relate the typed parts of a v7 transaction.
//!
//! Every v7 [`Transaction`](crate::transaction::Transaction) satisfies them:
//! [`TransactionData::from_parts_v7`] checks them when it constructs v7 data, which
//! decoding does with it, and [`TransactionData::freeze`] checks them again, since
//! [`TransactionData::map_bundles`] can replace the bundles of checked data. The rules
//! that only constrain one bundle's own fields are held by that bundle's type or checked
//! when it is decoded. The rule that every signature a transparent input supplies to a
//! checksig operation uses `SIGHASH_ALL` can only be checked by running its scripts: under
//! `zcash_script`'s `Flags::SigHashAllOnly` for a legacy script, and under the
//! post-quantum rules, which allow `SIGHASH_ALL` alone, for a post-quantum output.
//!
//! Most other consensus rules are not bundle-local: a transaction that breaks one is
//! well-formed, and still decodes. The exception is an unregistered pair, which typed
//! data cannot hold, so decoding rejects it.
//! [`TransactionData::check_v7_transaction_rules`] checks the rules it lists, each of
//! which one transaction decides by itself. Full validators call it before the checks
//! that need the block or the spent outputs.

use alloc::vec::Vec;
use core::fmt;

use zcash_protocol::{
    consensus::BranchId,
    value::{ZatBalance, Zatoshis},
};

use super::{
    LockboxId,
    fields::value_pool_deltas,
    registry::{BundleId, BundleType},
    transparent,
};
use crate::transaction::{
    Authorization, TransactionData, components::orchard::bundle_version_for_branch,
    sealed::Token as SealedToken,
};

/// A violation of a ZIP 248 bundle-local rule or a bundle that the version cannot encode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum BundleRuleError {
    /// A mapping added an ordinary bundle to a recovery transaction.
    MixedRecovery,
    /// Only v7 can encode PQ inputs and outputs.
    PqBeforeV7,
    /// The transaction version is unavailable in this consensus branch.
    UnsupportedBranch(BranchId),
    /// A transaction that is not a coinbase transaction has an expiry height above
    /// 499,999,999 ([ZIP 203]).
    ///
    /// [ZIP 203]: https://zips.z.cash/zip-0203
    ExpiryHeightOutOfRange,
    /// Sapling spends have different anchors, but v7 encodes a single shared anchor.
    MixedSaplingAnchors,
    /// A value pool delta has no effecting bundle of its type.
    DeltaWithoutBundle(BundleType),
    /// A coinbase transaction spends from the pool of this bundle type: it has
    /// transparent inputs, Sapling spends, or an Orchard or Ironwood bundle with spends
    /// enabled.
    CoinbaseSpends(BundleType),
    /// An Orchard or Ironwood bundle has the version of another pool or consensus
    /// branch. The version fixes the bundle's flag rules, such as the Orchard pool's
    /// `enableCrossAddress = 0`, and its circuit.
    WrongBundleVersion(BundleType),
    /// A v7 transaction has a bundle of a variant that is not active in its consensus
    /// branch, such as the Ironwood opaque payload variant before NU9.
    InactiveBundleVariant {
        /// The bundle of the inactive variant.
        bundle: BundleId,
        /// The consensus branch of the transaction.
        branch: BranchId,
    },
    /// A transaction before v7 has a bundle that only the v7 format can encode: an
    /// Ironwood bundle with opaque payloads.
    BundleVariantBeforeV7(BundleId),
}

impl fmt::Display for BundleRuleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MixedRecovery => f.write_str("recovery cannot include ordinary bundles"),
            Self::PqBeforeV7 => f.write_str("PQ inputs and outputs require a v7 transaction"),
            Self::ExpiryHeightOutOfRange => f.write_str("v7 expiry height is out of range"),
            Self::MixedSaplingAnchors => f.write_str("v7 Sapling spends must share an anchor"),
            Self::UnsupportedBranch(branch) => write!(
                f,
                "v7 transactions are not valid in consensus branch {branch:?}"
            ),
            Self::DeltaWithoutBundle(t) => {
                write!(
                    f,
                    "the value pool delta of bundle type {t} has no effecting bundle"
                )
            }
            Self::CoinbaseSpends(t) => {
                write!(f, "a coinbase transaction spends from bundle type {t}")
            }
            Self::WrongBundleVersion(t) => write!(
                f,
                "the bundle of type {t} has the version of another pool or branch"
            ),
            Self::InactiveBundleVariant { bundle, branch } => write!(
                f,
                "bundle {bundle} is not active in consensus branch {branch:?}"
            ),
            Self::BundleVariantBeforeV7(bundle) => {
                write!(f, "only a v7 transaction can have bundle {bundle}")
            }
        }
    }
}

impl core::error::Error for BundleRuleError {}

/// Brings v7 transaction data into its canonical form and checks the ZIP 248
/// bundle-local rules that relate its parts. Earlier versions cannot carry PQ parts.
///
/// A v7 transparent bundle with neither legacy inputs nor legacy outputs is dropped, as
/// are post-quantum parts with neither inputs nor outputs, since the encoding then holds
/// zero counts. Without legacy or post-quantum inputs, the lock time is set to 0: the
/// encoding has no lock time then, and ZIP 248 takes it to be 0.
pub(crate) fn conform<A: Authorization>(
    mut tx: TransactionData<A>,
) -> Result<TransactionData<A>, BundleRuleError> {
    tx.pq = tx.pq.filter(|parts| !parts.is_empty());
    if tx.v7.is_some() {
        tx.transparent_bundle = tx
            .transparent_bundle
            .filter(transparent::has_legacy_effects);
        if !transparent::has_auth(&tx) {
            tx.lock_time = 0;
        }
    }
    check_bundle_local_rules(&tx)?;
    Ok(tx)
}

/// Checks the ZIP 248 bundle-local rules that relate the parts of a v7 transaction.
/// Earlier versions must not carry PQ inputs or outputs added by bundle mapping.
///
/// The Sapling, Orchard, and Ironwood deltas are their bundles' value balances, so they
/// cannot lack their bundles here; decoding rejects such a delta when it has no bundle to
/// carry it.
pub(crate) fn check_bundle_local_rules<A: Authorization>(
    tx: &TransactionData<A>,
) -> Result<(), BundleRuleError> {
    let ironwood_bundle = tx.ironwood_bundle().map(BundleId::of_ironwood_bundle);
    let Some(fields) = &tx.v7 else {
        if tx.pq.is_some() {
            return Err(BundleRuleError::PqBeforeV7);
        }
        if let Some(bundle @ BundleId::IRONWOOD_OPAQUE_PAYLOADS) = ironwood_bundle {
            return Err(BundleRuleError::BundleVariantBeforeV7(bundle));
        }
        // Only an Ironwood bundle can carry opaque payloads, so one in the Orchard slot is
        // an Ironwood opaque payload bundle too.
        if tx
            .orchard_bundle()
            .is_some_and(|b| b.opaque_payloads().is_some())
        {
            return Err(BundleRuleError::BundleVariantBeforeV7(
                BundleId::IRONWOOD_OPAQUE_PAYLOADS,
            ));
        }
        return Ok(());
    };
    // Recovery slots can only enter through the checked NU9 reader.
    // Authorization mapping can still add ordinary bundles to vacant slots.
    if tx.ironwood_bundle.recovery().is_some()
        && (tx.sapling_bundle().is_some()
            || tx.orchard_bundle().is_some()
            || transparent::has_effects(tx)
            || fields.coinbase_bundle.is_some())
    {
        return Err(BundleRuleError::MixedRecovery);
    }
    if !tx.version.valid_in_branch(tx.branch.rules()) {
        return Err(BundleRuleError::UnsupportedBranch(tx.branch.rules()));
    }
    if let Some(bundle) = ironwood_bundle
        && !bundle.is_active_in(tx.branch.rules())
    {
        return Err(BundleRuleError::InactiveBundleVariant {
            bundle,
            branch: tx.branch.rules(),
        });
    }
    if fields.coinbase_bundle.is_none()
        && u32::from(tx.expiry_height()) > super::MAX_V7_EXPIRY_HEIGHT
    {
        return Err(BundleRuleError::ExpiryHeightOutOfRange);
    }
    if tx.sapling_bundle().is_some_and(|bundle| {
        bundle
            .shielded_spends()
            .windows(2)
            .any(|pair| pair[0].anchor() != pair[1].anchor())
    }) {
        return Err(BundleRuleError::MixedSaplingAnchors);
    }
    let deltas = &fields.value_deltas;
    if deltas.transparent != ZatBalance::zero() && !transparent::has_effects(tx) {
        return Err(BundleRuleError::DeltaWithoutBundle(BundleType::TRANSPARENT));
    }
    if deltas.coinbase != ZatBalance::zero() && fields.coinbase_bundle.is_none() {
        return Err(BundleRuleError::DeltaWithoutBundle(BundleType::COINBASE));
    }
    for (bundle_type, pool, bundle) in [
        (
            BundleType::ORCHARD,
            orchard::ValuePool::Orchard,
            tx.orchard_bundle(),
        ),
        (
            BundleType::IRONWOOD,
            orchard::ValuePool::Ironwood,
            tx.ironwood_bundle(),
        ),
    ] {
        if bundle.is_some_and(|b| {
            Some(b.bundle_version()) != bundle_version_for_branch(tx.branch.rules(), pool)
        }) {
            return Err(BundleRuleError::WrongBundleVersion(bundle_type));
        }
    }
    match spent_pool(tx) {
        Some(pool) if fields.coinbase_bundle.is_some() => {
            Err(BundleRuleError::CoinbaseSpends(pool))
        }
        _ => Ok(()),
    }
}

/// Returns the first pool that the transaction spends from, if any.
fn spent_pool<A: Authorization>(tx: &TransactionData<A>) -> Option<BundleType> {
    if tx.ironwood_bundle.recovery().is_some() {
        return Some(BundleType::IRONWOOD);
    }
    let orchard_spends = |b: Option<&orchard::Bundle<A::OrchardAuth, ZatBalance>>| {
        b.is_some_and(|b| b.flags().spends_enabled())
    };
    [
        // Legacy and post-quantum inputs both spend from the transparent pool.
        (BundleType::TRANSPARENT, transparent::has_auth(tx)),
        (
            BundleType::SAPLING,
            tx.sapling_bundle()
                .is_some_and(|b| !b.shielded_spends().is_empty()),
        ),
        (BundleType::ORCHARD, orchard_spends(tx.orchard_bundle())),
        (BundleType::IRONWOOD, orchard_spends(tx.ironwood_bundle())),
    ]
    .into_iter()
    .find_map(|(pool, spends)| spends.then_some(pool))
}

/// A violation of one of the consensus rules that
/// [`TransactionData::check_v7_transaction_rules`] checks, each of which one v7
/// transaction decides by itself.
///
/// A transaction that breaks one of these rules is well-formed but invalid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum TransactionRuleError {
    /// A coinbase transaction has a negative fee delta. It collects the fees of the other
    /// transactions in its block, so the delta is zero or positive.
    CoinbaseFeeNegative,
    /// A transaction that is not a coinbase transaction has a positive fee delta. It pays
    /// its fee out of the transparent transaction value pool, so the delta is zero or
    /// negative.
    FeePositive,
    /// The coinbase delta is not the block subsidy less the lockbox deposits and the
    /// ZIP 235 fee contribution, which is 60% of the collected fees, rounded down.
    CoinbaseDeltaMismatch,
    /// A coinbase bundle deposits into a lockbox identifier that the ZIP 248 Lockbox
    /// Identifier Registry does not assign.
    UnassignedLockbox(LockboxId),
    /// The expiry height of a coinbase transaction is not the block height in its
    /// coinbase bundle.
    CoinbaseExpiryMismatch,
    /// A coinbase transaction has an Orchard bundle. From NU6.3 a coinbase transaction
    /// has no Orchard actions; its shielded outputs go to the Ironwood pool.
    CoinbaseOrchardActions,
    /// A coinbase transaction has Sapling outputs. From NU8 a coinbase transaction has
    /// no Sapling outputs (ZIP 219).
    CoinbaseSaplingOutputs,
    /// The Orchard or Ironwood bundle of this type has neither spends nor outputs
    /// enabled. A bundle with actions enables at least one of the two.
    NoSpendsOrOutputs(BundleType),
    /// The Orchard pool balance is negative: the transaction moves value into the Orchard
    /// pool, which has been closed to deposits since NU6.3.
    OrchardBalanceNegative,
    /// The Sapling pool balance is negative: the transaction moves value into the Sapling
    /// pool, which is closed to deposits from NU8 (ZIP 219).
    SaplingBalanceNegative,
    /// The ZIP 233 NSM delta is positive. It is the negated amount the transaction
    /// removes from circulation, so it can only take value out of the transaction.
    NsmDeltaPositive,
    /// The legacy or the post-quantum input list has more than
    /// [`MAX_V7_INPUT_COUNT`](super::MAX_V7_INPUT_COUNT) entries. The same limit
    /// applies to both signing variants and is also enforced during decoding.
    TooManyInputs,
    /// The script of the post-quantum input at this position in the post-quantum input
    /// list is longer than
    /// [`MAX_INPUT_SCRIPT_BYTES`](zcash_script::pq::MAX_INPUT_SCRIPT_BYTES), counting its
    /// push encodings but not its length prefix (ZIP 273). Verifying the spend rejects it
    /// too; this rejects it without the spent coins.
    PqInputScriptTooLarge(usize),
    /// A transparent input has a null previous output. Only the coinbase transactions of
    /// earlier versions have one; a v7 coinbase transaction has no transparent inputs.
    NullPrevout,
    /// Two transparent inputs, legacy or post-quantum, have the same previous output, so
    /// the transaction spends one coin twice.
    DuplicatePrevout,
    /// The legacy and post-quantum transparent outputs are worth more than `MAX_MONEY`
    /// in total.
    TransparentOutputTotalTooLarge,
    /// The transparent delta is below the negated total of the legacy and post-quantum
    /// transparent outputs, which no spent outputs can produce, or a transaction without
    /// legacy or post-quantum inputs has a transparent delta that is not that negated
    /// total.
    TransparentDeltaMismatch,
    /// The transaction has no input: no coinbase bundle, transparent input, or Sapling
    /// spend, and no Orchard or Ironwood bundle with spends enabled.
    NoInputs,
    /// The transaction has no output: no transparent or Sapling output, no Orchard or
    /// Ironwood bundle with outputs enabled, and no ZIP 233 removal from circulation.
    NoOutputs,
    /// The value pool deltas do not sum to zero, so the transaction would create or
    /// destroy value.
    Unbalanced,
    /// The PQ inputs share one authorization (sighash variant 1), but the transaction
    /// breaks one of the conditions for it that it decides by itself.
    SharedPqAuthorization(super::SharedPqError),
}

impl fmt::Display for TransactionRuleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::NoSpendsOrOutputs(t) => {
                return write!(
                    f,
                    "the bundle of type {t} has neither spends nor outputs enabled"
                );
            }
            Self::UnassignedLockbox(id) => {
                return write!(f, "lockbox identifier {} is not assigned", id.id());
            }
            Self::SharedPqAuthorization(error) => return error.fmt(f),
            Self::PqInputScriptTooLarge(index) => {
                return write!(
                    f,
                    "the script of post-quantum input {index} is longer than {} bytes",
                    zcash_script::pq::MAX_INPUT_SCRIPT_BYTES
                );
            }
            Self::CoinbaseOrchardActions => "a coinbase transaction has Orchard actions",
            Self::CoinbaseSaplingOutputs => "a coinbase transaction has Sapling outputs",
            Self::TooManyInputs => "a transparent input list has more than 65,536 entries",
            Self::NullPrevout => "a transparent input has a null previous output",
            Self::DuplicatePrevout => "two transparent inputs have the same previous output",
            Self::CoinbaseFeeNegative => "a coinbase transaction has a negative fee delta",
            Self::FeePositive => "a non-coinbase transaction has a positive fee delta",
            Self::CoinbaseDeltaMismatch => {
                "the coinbase delta does not match the block subsidy, lockbox deposits and fees"
            }
            Self::CoinbaseExpiryMismatch => {
                "a coinbase transaction does not expire at its block height"
            }
            Self::OrchardBalanceNegative => "the Orchard pool balance is negative",
            Self::SaplingBalanceNegative => "the Sapling pool balance is negative",
            Self::NsmDeltaPositive => "the ZIP 233 NSM delta is positive",
            Self::TransparentOutputTotalTooLarge => {
                "the transparent outputs are worth more than MAX_MONEY in total"
            }
            Self::TransparentDeltaMismatch => {
                "the transparent delta does not match the transparent outputs"
            }
            Self::NoInputs => "the transaction has no inputs",
            Self::NoOutputs => "the transaction has no outputs",
            Self::Unbalanced => "the value pool deltas do not sum to zero",
        })
    }
}

impl core::error::Error for TransactionRuleError {}

/// Checks the consensus rules listed below, each of which one v7 transaction decides by
/// itself, beyond the bundle-local rules that every v7 transaction already satisfies.
/// Transactions of earlier versions have no such rules here.
///
/// These are the ZIP 248 cross-bundle rules that need neither the block nor the spent
/// outputs, with transaction consensus rules of the protocol specification that ZIP 248
/// re-encodes or leaves unchanged for v7:
///
/// - the fee delta is not negative in a coinbase transaction, and not positive otherwise;
/// - in a coinbase transaction, every lockbox deposit has an assigned lockbox identifier,
///   the coinbase delta is the block subsidy less the lockbox deposits and the fee
///   contribution ZIP 235 removes from circulation, which is 60% of the fee delta,
///   rounded down, and the expiry height is the block height;
/// - a coinbase transaction has no Orchard actions or Sapling outputs;
/// - an Orchard or Ironwood bundle has spends or outputs enabled;
/// - the Orchard and Sapling pool balances are not negative;
/// - the ZIP 233 NSM delta is not positive;
/// - the legacy and the post-quantum input lists each have at most
///   [`MAX_V7_INPUT_COUNT`](super::MAX_V7_INPUT_COUNT) entries;
/// - for [`Authorized`](crate::transaction::Authorized) only, each post-quantum input
///   script is at most
///   [`MAX_INPUT_SCRIPT_BYTES`](zcash_script::pq::MAX_INPUT_SCRIPT_BYTES) bytes long;
/// - if the post-quantum inputs share one authorization (sighash variant 1), the
///   transaction is in the NU9 branch, has at least two post-quantum inputs and no
///   legacy inputs, every post-quantum input has the first one's sequence number, and,
///   for [`Authorized`](crate::transaction::Authorized) only, the first input's script
///   passes the bounded push scan and every later input's script is empty;
/// - no transparent or post-quantum input has a null previous output;
/// - no previous output appears twice among the legacy and post-quantum inputs;
/// - the legacy and post-quantum transparent outputs are worth at most `MAX_MONEY` in
///   total;
/// - the transparent delta is at least the negated total of the legacy and
///   post-quantum transparent outputs, and equal to it without legacy or post-quantum
///   inputs;
/// - the transaction has an input and an output, where removing value from circulation
///   (ZIP 233) counts as an output;
/// - the value pool deltas sum to zero.
///
/// It does not verify proofs or signatures, or any rule on the contents of a shielded
/// bundle, and it does not check the limit of 65,535 Sapling spends, Sapling outputs,
/// and Orchard or Ironwood actions, which a transaction that fits in a block cannot
/// exceed. It leaves double spends across transactions, and a nullifier that the
/// transaction itself repeats, to the validator's sets of spent outputs and nullifiers.
/// Full validators also check what needs more context: that the coinbase bundle's height
/// and subsidy and the fee delta match the block, that its lockbox deposits are exactly
/// the nonzero deposits that the block's funding streams make into each lockbox, and
/// that the transparent delta of a transaction with legacy or
/// post-quantum inputs is the value of every coin those inputs spend less the value of
/// every legacy and post-quantum output. They also check that each legacy input spends a
/// legacy coin and each post-quantum input a post-quantum coin, and they count the
/// sequence numbers of post-quantum inputs with the legacy ones when deciding whether
/// the lock time is final.
///
/// The coinbase delta follows ZIP 248's formula, which has no term for the value that
/// ZIP 271 pays out of the lockbox, so a v7 coinbase transaction that makes that payout
/// cannot balance. On the public networks the payout's height comes before v7 is valid.
pub(crate) fn check_transaction_local_rules<A: Authorization>(
    tx: &TransactionData<A>,
) -> Result<(), TransactionRuleError> {
    let Some(fields) = &tx.v7 else {
        return Ok(());
    };
    let zat = |value: ZatBalance| i128::from(i64::from(value));
    let deltas = &fields.value_deltas;
    let shielded = tx.shielded_balances();
    let fee = zat(deltas.fee);

    match &fields.coinbase_bundle {
        Some(coinbase) => {
            let gross_fees = Zatoshis::try_from(deltas.fee)
                .map_err(|_| TransactionRuleError::CoinbaseFeeNegative)?;
            if let Some(deposit) = coinbase
                .lockbox_deposits()
                .iter()
                .find(|d| !d.lockbox_id.is_assigned())
            {
                return Err(TransactionRuleError::UnassignedLockbox(deposit.lockbox_id));
            }
            let expected = i128::from(coinbase.block_subsidy().into_u64())
                - i128::from(coinbase.lockbox_total().into_u64())
                - i128::from(super::nsm_fee_contribution(gross_fees).into_u64());
            if zat(deltas.coinbase) != expected {
                return Err(TransactionRuleError::CoinbaseDeltaMismatch);
            }
            if tx.expiry_height != coinbase.block_height() {
                return Err(TransactionRuleError::CoinbaseExpiryMismatch);
            }
            // > [NU6.3 onward] A coinbase transaction MUST NOT have any Orchard action
            // > descriptions.
            //
            // An Orchard bundle always has an action.
            if tx.orchard_bundle().is_some() {
                return Err(TransactionRuleError::CoinbaseOrchardActions);
            }
            // > [NU8 onward] A coinbase transaction MUST NOT contain any Sapling Output
            // > descriptions.
            if tx
                .sapling_bundle()
                .is_some_and(|b| !b.shielded_outputs().is_empty())
            {
                return Err(TransactionRuleError::CoinbaseSaplingOutputs);
            }
        }
        None if fee > 0 => return Err(TransactionRuleError::FeePositive),
        None => {}
    }

    // > If nActionsOrchard > 0, then at least one of enableSpendsOrchard and
    // > enableOutputsOrchard MUST be 1.
    //
    // The same holds for Ironwood, and a bundle always has an action.
    for (bundle_type, bundle) in [
        (BundleType::ORCHARD, tx.orchard_bundle()),
        (BundleType::IRONWOOD, tx.ironwood_bundle()),
    ] {
        if bundle.is_some_and(|b| {
            let flags = b.flags();
            !flags.spends_enabled() && !flags.outputs_enabled()
        }) {
            return Err(TransactionRuleError::NoSpendsOrOutputs(bundle_type));
        }
    }

    if zat(shielded.orchard) < 0 {
        return Err(TransactionRuleError::OrchardBalanceNegative);
    }
    // > [NU8 onward] v^SaplingPoolBalance MUST be nonnegative.
    //
    // ZIP 219 applies this to every transaction version from NU8, and v7 is only valid
    // from NU8.
    if zat(shielded.sapling) < 0 {
        return Err(TransactionRuleError::SaplingBalanceNegative);
    }
    // > The value of mValuePoolDeltas[NSMBundleId], if present, MUST be nonpositive.
    if zat(deltas.nsm) > 0 {
        return Err(TransactionRuleError::NsmDeltaPositive);
    }

    let (transparent_inputs, transparent_outputs) = tx
        .transparent_bundle
        .as_ref()
        .map_or((&[][..], &[][..]), |bundle| {
            (&bundle.vin[..], &bundle.vout[..])
        });
    let (pq_inputs, pq_outputs) = tx.pq.as_ref().map_or((&[][..], &[][..]), |parts| {
        (parts.inputs(), parts.outputs())
    });
    // Both signing variants use the same list limit, even though only variant 0
    // encodes the input position explicitly. Decoding enforces this limit too.
    if transparent_inputs.len() > super::MAX_V7_INPUT_COUNT
        || pq_inputs.len() > super::MAX_V7_INPUT_COUNT
    {
        return Err(TransactionRuleError::TooManyInputs);
    }
    // > The encoded script, including all push encodings and excluding its `compactSize`
    // > length prefix, MUST be at most MaxInputScriptBytes bytes.
    //
    // Verifying the spend checks this as well. Checking it here rejects an oversize
    // script without the spent coins, so a caller can refuse it before looking them up.
    // Only the built-in Authorized state exposes the script bytes.
    if let Some(index) = pq_inputs.iter().position(|input| {
        A::pq_input_script(SealedToken, input.script_sig())
            .is_some_and(|script| script.len() > zcash_script::pq::MAX_INPUT_SCRIPT_BYTES)
    }) {
        return Err(TransactionRuleError::PqInputScriptTooLarge(index));
    }
    if tx
        .pq
        .as_ref()
        .is_some_and(|parts| parts.sighash_variant() == super::PqSighashVariant::Shared)
    {
        super::pq::check_shared_layout(
            tx.branch.rules(),
            transparent_inputs.len(),
            pq_inputs.iter().map(|input| {
                (
                    input.sequence(),
                    A::pq_input_script(SealedToken, input.script_sig()).map(<[u8]>::len),
                )
            }),
        )
        .map_err(TransactionRuleError::SharedPqAuthorization)?;
        // The layout guarantees a first input. Scan its pushes before coin lookup.
        // Authenticating the body and executing it still require the spent coin.
        if let Some(script) = A::pq_input_script(SealedToken, pq_inputs[0].script_sig()) {
            zcash_script::pq::SpendingInput::scan(script).map_err(|_| {
                TransactionRuleError::SharedPqAuthorization(
                    super::SharedPqError::MalformedFirstScript,
                )
            })?;
        }
    }
    // > A transparent input in a non-coinbase transaction MUST NOT have a null prevout.
    //
    // A v7 coinbase transaction has no transparent inputs, so no v7 input, legacy or
    // post-quantum, may have one.
    if transparent_inputs
        .iter()
        .map(|input| input.prevout())
        .chain(pq_inputs.iter().map(|input| input.prevout()))
        .any(|prevout| *prevout == ::transparent::bundle::OutPoint::NULL)
    {
        return Err(TransactionRuleError::NullPrevout);
    }
    // No previous output may appear twice among the legacy and post-quantum inputs.
    // Both kinds spend from one set of coins, so a repeat within either list or across
    // the two spends one coin twice. zcashd's `CheckTransaction` rejects a repeat among
    // legacy inputs ("bad-txns-inputs-duplicate"); v7 extends that to the PQ list.
    let mut prevouts: Vec<&::transparent::bundle::OutPoint> = transparent_inputs
        .iter()
        .map(|input| input.prevout())
        .chain(pq_inputs.iter().map(|input| input.prevout()))
        .collect();
    prevouts.sort_unstable();
    if prevouts.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(TransactionRuleError::DuplicatePrevout);
    }
    // Legacy and post-quantum outputs are both transparent outputs, so the cap applies
    // to their combined total, not to each list's. `Zatoshis` addition is checked and
    // fails past MAX_MONEY, so no number of outputs can wrap the total. A transaction
    // without inputs, such as a coinbase transaction, already met the cap through the
    // next rule: its delta is the negated total, and a delta is at least -MAX_MONEY.
    let output_total: Option<Zatoshis> = transparent_outputs
        .iter()
        .map(|output| output.value())
        .chain(pq_outputs.iter().map(|output| output.value()))
        .sum();
    let output_total = i128::from(
        output_total
            .ok_or(TransactionRuleError::TransparentOutputTotalTooLarge)?
            .into_u64(),
    );
    // The delta is the value of the spent outputs, legacy and post-quantum, which is not
    // negative, less the value of the created outputs.
    let transparent_delta = zat(deltas.transparent);
    if transparent_delta < -output_total
        || (!transparent::has_auth(tx) && transparent_delta != -output_total)
    {
        return Err(TransactionRuleError::TransparentDeltaMismatch);
    }

    if fields.coinbase_bundle.is_none() && spent_pool(tx).is_none() {
        return Err(TransactionRuleError::NoInputs);
    }
    let orchard_outputs = |bundle: Option<&orchard::Bundle<A::OrchardAuth, ZatBalance>>| {
        bundle.is_some_and(|b| b.flags().outputs_enabled())
    };
    let has_outputs = tx.ironwood_bundle.recovery().is_some() || !transparent_outputs.is_empty()
        || !pq_outputs.is_empty()
        || tx.sapling_bundle()
            .is_some_and(|b| !b.shielded_outputs().is_empty())
        || orchard_outputs(tx.orchard_bundle())
        || orchard_outputs(tx.ironwood_bundle())
        // > zip233_amount > 0, as defined in ZIP 233.
        || zat(deltas.nsm) < 0;
    if !has_outputs {
        return Err(TransactionRuleError::NoOutputs);
    }

    let total: i128 = value_pool_deltas(deltas, &shielded)
        .iter()
        .map(|delta| i128::from(delta.value.get()))
        .sum();
    if total != 0 {
        return Err(TransactionRuleError::Unbalanced);
    }
    Ok(())
}
