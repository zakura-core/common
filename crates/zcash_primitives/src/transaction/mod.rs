//! Structs and methods for handling Zcash transactions.
mod branch;
pub use branch::TransactionBranch;
pub mod builder;
pub mod components;
pub mod fees;
pub mod pq;
pub mod sighash;
pub mod sighash_v4;
mod sighash_v5;
mod sighash_v6;
mod sighash_v7;

pub mod txid;
pub mod v7;

#[cfg(any(test, feature = "test-dependencies"))]
pub mod tests;

use crate::encoding::{ReadBytesExt, WriteBytesExt};
use alloc::vec::Vec;
use blake2b_simd::Hash as Blake2bHash;
use core::convert::TryFrom;
use core::fmt::Debug;
use core::ops::Deref;
use corez::io::{self, Read, Write};

use ::transparent::bundle::{self as transparent, OutPoint, TxIn, TxOut};
use zcash_protocol::encoding::{CompactSize, Vector};
use zcash_protocol::{
    consensus::{BlockHeight, BranchId},
    value::{BalanceError, ZatBalance, Zatoshis},
};

use self::{
    components::{
        orchard as orchard_serialization, sapling as sapling_serialization,
        sprout::{self, JsDescription},
    },
    txid::{BlockTxCommitmentDigester, TxIdDigester, to_txid},
};
use ::transparent::util::sha256d::{HashReader, HashWriter};

#[cfg(feature = "circuits")]
use ::sapling::builder as sapling_builder;

use zcash_protocol::constants::{
    V3_TX_VERSION, V3_VERSION_GROUP_ID, V4_TX_VERSION, V4_VERSION_GROUP_ID, V5_TX_VERSION,
    V5_VERSION_GROUP_ID,
};

use zcash_protocol::constants::{
    V6_TX_VERSION, V6_VERSION_GROUP_ID, V7_TX_VERSION, V7_VERSION_GROUP_ID,
};

pub use zcash_protocol::TxId;

/// The set of defined transaction format versions.
///
/// This is serialized in the first four or eight bytes of the transaction format, and
/// represents valid combinations of the `(overwintered, version, version_group_id)`
/// transaction fields. Note that this is not dependent on epoch, only on transaction encoding.
/// For example, if a particular epoch defines a new transaction version but also allows the
/// previous version, then only the new version would be added to this enum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TxVersion {
    /// Transaction versions allowed prior to Overwinter activation. The argument MUST be
    /// in the range `1..=0x7FFFFFFF`. Only versions 1 and 2 are defined; `3..=0x7FFFFFFF`
    /// was allowed by consensus but considered equivalent to 2. This is specified in
    /// [§ 7.1 Transaction Encoding and Consensus](https://zips.z.cash/protocol/protocol.pdf#txnencoding).
    Sprout(u32),
    /// Transaction version 3, which was introduced by the Overwinter network upgrade
    /// and allowed until Sapling activation. It is specified in
    /// [§ 7.1 Transaction Encoding and Consensus](https://zips.z.cash/protocol/protocol.pdf#txnencoding).
    V3,
    /// Transaction version 4, which was introduced by the Sapling network upgrade.
    /// It is specified in [§ 7.1 Transaction Encoding and Consensus](https://zips.z.cash/protocol/protocol.pdf#txnencoding).
    V4,
    /// Transaction version 5, which was introduced by the NU5 network upgrade.
    /// It is specified in [§ 7.1 Transaction Encoding and Consensus](https://zips.z.cash/protocol/protocol.pdf#txnencoding)
    /// and [ZIP 225](https://zips.z.cash/zip-0225).
    V5,
    /// Transaction version 6, specified in [ZIP 229](https://zips.z.cash/zip-0229).
    V6,
    /// Transaction version 7, the extensible transaction format specified in
    /// [ZIP 248](https://zips.z.cash/zip-0248).
    V7,
}

impl TxVersion {
    pub fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        let header = reader.read_u32_le()?;
        let overwintered = (header >> 31) == 1;
        let version = header & 0x7FFFFFFF;

        if overwintered {
            match (version, reader.read_u32_le()?) {
                (V3_TX_VERSION, V3_VERSION_GROUP_ID) => Ok(TxVersion::V3),
                (V4_TX_VERSION, V4_VERSION_GROUP_ID) => Ok(TxVersion::V4),
                (V5_TX_VERSION, V5_VERSION_GROUP_ID) => Ok(TxVersion::V5),
                (V6_TX_VERSION, V6_VERSION_GROUP_ID) => Ok(TxVersion::V6),
                (V7_TX_VERSION, V7_VERSION_GROUP_ID) => Ok(TxVersion::V7),
                _ => Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Unknown transaction format",
                )),
            }
        } else if version >= 1 {
            Ok(TxVersion::Sprout(version))
        } else {
            Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Unknown transaction format",
            ))
        }
    }

    pub fn header(&self) -> u32 {
        // After Sprout, the overwintered bit is always set.
        let overwintered = match self {
            TxVersion::Sprout(_) => 0,
            _ => 1 << 31,
        };

        overwintered
            | match self {
                TxVersion::Sprout(v) => *v,
                TxVersion::V3 => V3_TX_VERSION,
                TxVersion::V4 => V4_TX_VERSION,
                TxVersion::V5 => V5_TX_VERSION,
                TxVersion::V6 => V6_TX_VERSION,
                TxVersion::V7 => V7_TX_VERSION,
            }
    }

    pub fn version_group_id(&self) -> u32 {
        match self {
            TxVersion::Sprout(_) => 0,
            TxVersion::V3 => V3_VERSION_GROUP_ID,
            TxVersion::V4 => V4_VERSION_GROUP_ID,
            TxVersion::V5 => V5_VERSION_GROUP_ID,
            TxVersion::V6 => V6_VERSION_GROUP_ID,
            TxVersion::V7 => V7_VERSION_GROUP_ID,
        }
    }

    pub fn write<W: Write>(&self, mut writer: W) -> io::Result<()> {
        writer.write_u32_le(self.header())?;
        match self {
            TxVersion::Sprout(_) => Ok(()),
            _ => writer.write_u32_le(self.version_group_id()),
        }
    }

    /// Returns `true` if this transaction version supports the Sprout protocol.
    pub fn has_sprout(&self) -> bool {
        match self {
            TxVersion::Sprout(v) => *v >= 2u32,
            TxVersion::V3 | TxVersion::V4 => true,
            TxVersion::V5 | TxVersion::V6 | TxVersion::V7 => false,
        }
    }

    pub fn has_overwinter(&self) -> bool {
        !matches!(self, TxVersion::Sprout(_))
    }

    /// Returns `true` if this transaction version supports the Sapling protocol.
    pub fn has_sapling(&self) -> bool {
        match self {
            TxVersion::Sprout(_) | TxVersion::V3 => false,
            TxVersion::V4 | TxVersion::V5 | TxVersion::V6 | TxVersion::V7 => true,
        }
    }

    /// Returns `true` if this transaction version supports the Orchard protocol.
    pub fn has_orchard(&self) -> bool {
        match self {
            TxVersion::Sprout(_) | TxVersion::V3 | TxVersion::V4 => false,
            TxVersion::V5 | TxVersion::V6 | TxVersion::V7 => true,
        }
    }

    /// Returns `true` if this transaction version supports the Ironwood protocol.
    pub fn has_ironwood(&self) -> bool {
        match self {
            TxVersion::Sprout(_) | TxVersion::V3 | TxVersion::V4 | TxVersion::V5 => false,
            TxVersion::V6 | TxVersion::V7 => true,
        }
    }

    /// Suggests the transaction version that should be used in the given Zcash epoch.
    ///
    /// This is the oldest format that the epoch accepts and that supports every pool active
    /// in it. In particular it never suggests v7: ZIP 248 asks wallets to use v7 only for
    /// transactions that need a feature no older valid format supports, so that more
    /// receivers can parse them.
    pub fn suggested_for_branch(consensus_branch_id: BranchId) -> Self {
        match consensus_branch_id {
            BranchId::Sprout => TxVersion::Sprout(2),
            BranchId::Overwinter => TxVersion::V3,
            BranchId::Sapling | BranchId::Blossom | BranchId::Heartwood | BranchId::Canopy => {
                TxVersion::V4
            }
            BranchId::Nu5 => TxVersion::V5,
            BranchId::Nu6 => TxVersion::V5,
            BranchId::Nu6_1 => TxVersion::V5,
            BranchId::Nu6_2 => TxVersion::V5,
            BranchId::Nu6_3 => TxVersion::V6,
            BranchId::Nu7 | BranchId::Nu8 | BranchId::Nu9 => TxVersion::V6,
        }
    }

    /// Returns `true` if this transaction version is valid for us in the specified consensus
    /// branch, `false` otherwise.
    pub fn valid_in_branch(&self, consensus_branch_id: BranchId) -> bool {
        use BranchId::*;
        // Note: we intentionally use `match` expressions instead of the `matches!`
        // macro below because we want exhaustivity.
        match self {
            TxVersion::Sprout(_) => consensus_branch_id == Sprout,
            TxVersion::V3 => consensus_branch_id == Overwinter,
            TxVersion::V4 => match consensus_branch_id {
                Sprout | Overwinter => false,
                Sapling | Blossom | Heartwood | Canopy | Nu5 | Nu6 | Nu6_1 | Nu6_2 => true,
                Nu6_3 => true,
                Nu7 | Nu8 | Nu9 => false, // ZIP 2003
            },
            TxVersion::V5 => match consensus_branch_id {
                Sprout | Overwinter | Sapling | Blossom | Heartwood | Canopy => false,
                Nu5 | Nu6 | Nu6_1 | Nu6_2 => true,
                Nu6_3 => true,
                Nu7 | Nu8 | Nu9 => true,
            },
            TxVersion::V6 => match consensus_branch_id {
                Sprout | Overwinter | Sapling | Blossom | Heartwood | Canopy | Nu5 | Nu6
                | Nu6_1 | Nu6_2 => false,
                Nu6_3 => true,           // Ironwood / NU6.3
                Nu7 | Nu8 | Nu9 => true, // later upgrades keep v6
            },
            TxVersion::V7 => match consensus_branch_id {
                Sprout | Overwinter | Sapling | Blossom | Heartwood | Canopy | Nu5 | Nu6
                | Nu6_1 | Nu6_2 | Nu6_3 | Nu7 => false,
                Nu8 | Nu9 => true, // ZIP 248
            },
        }
    }
}

/// Authorization state for a bundle of transaction data.
pub trait Authorization {
    type TransparentAuth: transparent::Authorization;
    type SaplingAuth: sapling::bundle::Authorization;
    type OrchardAuth: orchard::bundle::Authorization;

    /// Borrows the encoded PQ input script for [`Authorized`] so transaction rules
    /// can check it before resolving spent coins. Other states return `None`.
    /// The sealed token keeps this hook internal to the crate.
    #[doc(hidden)]
    fn pq_input_script(
        _: sealed::Token,
        _script_sig: &<Self::TransparentAuth as transparent::Authorization>::ScriptSig,
    ) -> Option<&[u8]>
    where
        Self: Sized,
    {
        None
    }
}

mod sealed {
    /// Keeps [`super::Authorization::pq_input_script`] inside this crate.
    pub struct Token;
}

/// [`Authorization`] marker type for fully-authorized transactions.
#[derive(Clone, Debug)]
pub struct Authorized;

impl Authorization for Authorized {
    type TransparentAuth = transparent::Authorized;
    type SaplingAuth = sapling::bundle::Authorized;
    type OrchardAuth = orchard::bundle::Authorized;

    fn pq_input_script(
        _: sealed::Token,
        script_sig: &::transparent::address::Script,
    ) -> Option<&[u8]> {
        Some(&script_sig.0.0)
    }
}

/// [`Authorization`] marker type for non-coinbase transactions without authorization data.
///
/// Currently this includes Sapling proofs because the types in this crate support v4
/// transactions, which commit to the Sapling proofs in the transaction digest.
pub struct Unauthorized;

#[cfg(feature = "circuits")]
impl Authorization for Unauthorized {
    type TransparentAuth = ::transparent::builder::Unauthorized;
    type SaplingAuth =
        sapling_builder::InProgress<sapling_builder::Proven, sapling_builder::Unsigned>;
    type OrchardAuth =
        orchard::builder::InProgress<orchard::builder::Unproven, orchard::builder::Unauthorized>;
}

/// [`Authorization`] marker type for coinbase transactions without authorization data.
#[cfg(feature = "circuits")]
struct Coinbase;

#[cfg(feature = "circuits")]
impl Authorization for Coinbase {
    type TransparentAuth = ::transparent::builder::Coinbase;
    type SaplingAuth =
        sapling_builder::InProgress<sapling_builder::Proven, sapling_builder::Unsigned>;
    type OrchardAuth =
        orchard::builder::InProgress<orchard::builder::Unproven, orchard::builder::Unauthorized>;
}

/// A Zcash transaction.
#[derive(Debug)]
pub struct Transaction {
    txid: TxId,
    data: TransactionData<Authorized>,
}

impl Deref for Transaction {
    type Target = TransactionData<Authorized>;

    fn deref(&self) -> &TransactionData<Authorized> {
        &self.data
    }
}

impl PartialEq for Transaction {
    fn eq(&self, other: &Transaction) -> bool {
        self.txid == other.txid
    }
}

/// The information contained in a Zcash transaction.
#[derive(Debug)]
pub struct TransactionData<A: Authorization> {
    version: TxVersion,
    branch: TransactionBranch,
    lock_time: u32,
    expiry_height: BlockHeight,
    transparent_bundle: Option<transparent::Bundle<A::TransparentAuth>>,
    sprout_bundle: Option<sprout::Bundle>,
    sapling_bundle: Option<v7::SaplingBundle<sapling::Bundle<A::SaplingAuth, ZatBalance>>>,
    orchard_bundle: Option<v7::OrchardBundle<orchard::bundle::Bundle<A::OrchardAuth, ZatBalance>>>,
    ironwood_bundle:
        Option<v7::IronwoodBundle<orchard::bundle::Bundle<A::OrchardAuth, ZatBalance>>>,
    /// The parts only a v7 transaction has; `Some` exactly when `version` is v7.
    v7: Option<v7::V7Fields>,
    /// The post-quantum inputs and outputs of the transparent bundle, which only a v7
    /// transaction has, and which are `None` when there are neither. Their inputs'
    /// `scriptSig`s take the transparent bundle's authorization state.
    pq: Option<v7::PqParts<A::TransparentAuth>>,
}

impl Clone for TransactionData<Authorized> {
    fn clone(&self) -> Self {
        TransactionData {
            version: self.version,
            branch: self.branch,
            lock_time: self.lock_time,
            expiry_height: self.expiry_height,
            transparent_bundle: self.transparent_bundle.clone(),
            sprout_bundle: self.sprout_bundle.clone(),
            sapling_bundle: self.sapling_bundle.clone(),
            orchard_bundle: self.orchard_bundle.clone(),
            ironwood_bundle: self.ironwood_bundle.clone(),
            v7: self.v7.clone(),
            pq: self.pq.clone(),
        }
    }
}

impl Clone for Transaction {
    fn clone(&self) -> Self {
        // SAFETY: We're reconstructing the Transaction from its data.
        // The txid is deterministic from the data, so cloning data and
        // re-computing txid would be equivalent.
        Transaction {
            txid: self.txid,
            data: self.data.clone(),
        }
    }
}

impl<A: Authorization> TransactionData<A> {
    /// Constructs a `TransactionData` from its constituent parts.
    ///
    /// # Panics
    ///
    /// Panics if `version` is v7, whose transactions have parts this constructor does not
    /// take: use [`TransactionData::from_parts_v7`]. Panics if `orchard_bundle` carries
    /// opaque payloads.
    #[allow(clippy::too_many_arguments)]
    pub fn from_parts(
        version: TxVersion,
        consensus_branch_id: BranchId,
        lock_time: u32,
        expiry_height: BlockHeight,
        transparent_bundle: Option<transparent::Bundle<A::TransparentAuth>>,
        sprout_bundle: Option<sprout::Bundle>,
        sapling_bundle: Option<sapling::Bundle<A::SaplingAuth, ZatBalance>>,
        orchard_bundle: Option<orchard::Bundle<A::OrchardAuth, ZatBalance>>,
    ) -> Self {
        assert!(
            version != TxVersion::V7,
            "v7 transaction data is constructed with from_parts_v7"
        );
        assert!(
            orchard_bundle
                .as_ref()
                .is_none_or(|b| b.opaque_payloads().is_none()),
            "opaque payloads require an Ironwood JoinSplit"
        );
        TransactionData {
            version,
            branch: consensus_branch_id.into(),
            lock_time,
            expiry_height,
            transparent_bundle,
            sprout_bundle,
            sapling_bundle: sapling_bundle.map(v7::SaplingBundle::Standard),
            orchard_bundle: orchard_bundle.map(v7::OrchardBundle::Standard),
            ironwood_bundle: None,
            v7: None,
            pq: None,
        }
    }

    /// Assemble V5 or V6 wallet transaction data using the exact branch selected
    /// before signing. The caller must independently establish branch activation.
    /// Returns `None` if the version is incompatible, V5 carries Ironwood, or either
    /// Orchard-family bundle carries opaque payloads.
    /// The other bundle requirements of [`Self::from_parts_v6`] still apply to V6.
    #[allow(clippy::too_many_arguments)]
    pub fn from_parts_on_branch(
        version: TxVersion,
        branch: TransactionBranch,
        lock_time: u32,
        expiry_height: BlockHeight,
        transparent_bundle: Option<transparent::Bundle<A::TransparentAuth>>,
        sapling_bundle: Option<sapling::Bundle<A::SaplingAuth, ZatBalance>>,
        orchard_bundle: Option<orchard::Bundle<A::OrchardAuth, ZatBalance>>,
        ironwood_bundle: Option<orchard::Bundle<A::OrchardAuth, ZatBalance>>,
    ) -> Option<Self> {
        if !matches!(version, TxVersion::V5 | TxVersion::V6)
            || !version.valid_in_branch(branch.rules())
            || (version == TxVersion::V5 && ironwood_bundle.is_some())
        {
            return None;
        }
        let tx = Self {
            version,
            branch,
            lock_time,
            expiry_height,
            transparent_bundle,
            sprout_bundle: None,
            sapling_bundle: sapling_bundle.map(v7::SaplingBundle::Standard),
            orchard_bundle: orchard_bundle.map(v7::OrchardBundle::Standard),
            ironwood_bundle: ironwood_bundle.map(v7::IronwoodBundle::Standard),
            v7: None,
            pq: None,
        };
        // Before v7 these rules refuse only opaque payloads (and post-quantum parts, which
        // this constructor cannot set): the same refusal `from_parts_v6` makes.
        v7::check_bundle_local_rules(&tx).ok()?;
        Some(tx)
    }

    /// Constructs a V6 [`TransactionData`] from its constituent parts,
    /// including the Ironwood bundle.
    ///
    /// Both the Orchard and Ironwood bundle fields use [`orchard::Bundle`], but
    /// they are distinct V6 transaction fields with distinct bundle versions.
    /// The `orchard_bundle` argument must contain a bundle constructed for
    /// [`orchard::bundle::BundleVersion::orchard_v3`], while `ironwood_bundle`
    /// must contain a bundle constructed for
    /// [`orchard::bundle::BundleVersion::ironwood_v3`]. Supplying a bundle for
    /// the wrong field is invalid and can be rejected by later serialization or
    /// commitment construction because the bundle flags and domains are protocol
    /// specific.
    ///
    /// # Errors
    ///
    /// Returns an error for opaque action payloads.
    #[allow(clippy::too_many_arguments)]
    pub fn from_parts_v6(
        consensus_branch_id: BranchId,
        lock_time: u32,
        expiry_height: BlockHeight,
        transparent_bundle: Option<transparent::Bundle<A::TransparentAuth>>,
        sapling_bundle: Option<sapling::Bundle<A::SaplingAuth, ZatBalance>>,
        orchard_bundle: Option<orchard::Bundle<A::OrchardAuth, ZatBalance>>,
        ironwood_bundle: Option<orchard::Bundle<A::OrchardAuth, ZatBalance>>,
    ) -> Result<Self, v7::BundleRuleError> {
        let tx = TransactionData {
            version: TxVersion::V6,
            branch: consensus_branch_id.into(),
            lock_time,
            expiry_height,
            transparent_bundle,
            sprout_bundle: None,
            sapling_bundle: sapling_bundle.map(v7::SaplingBundle::Standard),
            orchard_bundle: orchard_bundle.map(v7::OrchardBundle::Standard),
            ironwood_bundle: ironwood_bundle.map(v7::IronwoodBundle::Standard),
            v7: None,
            pq: None,
        };
        v7::check_bundle_local_rules(&tx)?;
        Ok(tx)
    }

    /// Constructs a v7 [`TransactionData`] whose transparent bundle has post-quantum
    /// inputs or outputs.
    ///
    /// This is [`TransactionData::from_parts_v7`] with the PQ inputs and outputs of the
    /// transparent bundle as well. They share the transparent bundle's one value pool
    /// delta, [`v7::ValueDeltas::transparent`] in `fields`: the value of every coin the
    /// legacy and PQ inputs spend, less the value of every legacy and PQ output. PQ parts
    /// with neither inputs nor outputs are dropped, since the encoding then holds two zero
    /// counts. Beyond the rules [`TransactionData::from_parts_v7`] checks, a coinbase
    /// transaction has no PQ inputs.
    #[allow(clippy::too_many_arguments)]
    pub fn from_parts_v7_with_pq(
        consensus_branch_id: impl Into<TransactionBranch>,
        lock_time: u32,
        expiry_height: BlockHeight,
        transparent_bundle: Option<transparent::Bundle<A::TransparentAuth>>,
        sapling_bundle: Option<sapling::Bundle<A::SaplingAuth, ZatBalance>>,
        orchard_bundle: Option<orchard::Bundle<A::OrchardAuth, ZatBalance>>,
        ironwood_bundle: Option<orchard::Bundle<A::OrchardAuth, ZatBalance>>,
        fields: v7::V7Fields,
        pq: Option<v7::PqParts<A::TransparentAuth>>,
    ) -> Result<Self, v7::BundleRuleError> {
        v7::conform(TransactionData {
            version: TxVersion::V7,
            branch: consensus_branch_id.into(),
            lock_time,
            expiry_height,
            transparent_bundle,
            sprout_bundle: None,
            sapling_bundle: sapling_bundle.map(v7::SaplingBundle::Standard),
            orchard_bundle: orchard_bundle.map(v7::OrchardBundle::Standard),
            ironwood_bundle: ironwood_bundle.map(v7::IronwoodBundle::Standard),
            v7: Some(fields),
            pq,
        })
    }

    /// Constructs a v7 [`TransactionData`] ([ZIP 248]) from its constituent parts.
    ///
    /// The Sapling, Orchard and Ironwood bundles carry their balancing values as their
    /// value balances; `fields` carries every other value pool delta and the coinbase
    /// bundle. The Orchard and Ironwood bundles must be constructed for their own pools,
    /// as for [`TransactionData::from_parts_v6`]. A transparent bundle with neither inputs
    /// nor outputs is dropped, since v7 encodes it by omitting it. Without legacy or
    /// post-quantum transparent inputs, `lock_time` is set to 0, since v7 encodes it only
    /// in a transparent bundle with inputs and it has no effect otherwise.
    ///
    /// Returns an error if v7 is unavailable in the consensus branch, the expiry height of a
    /// transaction that is not a coinbase transaction exceeds 499,999,999, or the parts
    /// violate a ZIP 248 bundle-local rule: a transparent or coinbase value pool delta
    /// without its bundle, a coinbase transaction that spends, Sapling spends with
    /// different anchors, an Orchard or Ironwood bundle with the wrong version for this
    /// consensus branch, or an action with opaque payloads.
    /// Full validators check rules relating bundle values to each other or to the
    /// chain, such as the balance of the value pool deltas.
    /// [`TransactionData::check_v7_transaction_rules`] checks those that need only the
    /// transaction.
    ///
    /// [ZIP 248]: https://zips.z.cash/zip-0248
    #[allow(clippy::too_many_arguments)]
    pub fn from_parts_v7(
        consensus_branch_id: BranchId,
        lock_time: u32,
        expiry_height: BlockHeight,
        transparent_bundle: Option<transparent::Bundle<A::TransparentAuth>>,
        sapling_bundle: Option<sapling::Bundle<A::SaplingAuth, ZatBalance>>,
        orchard_bundle: Option<orchard::Bundle<A::OrchardAuth, ZatBalance>>,
        ironwood_bundle: Option<orchard::Bundle<A::OrchardAuth, ZatBalance>>,
        fields: v7::V7Fields,
    ) -> Result<Self, v7::BundleRuleError> {
        Self::from_parts_v7_with_pq(
            consensus_branch_id,
            lock_time,
            expiry_height,
            transparent_bundle,
            sapling_bundle,
            orchard_bundle,
            ironwood_bundle,
            fields,
            None,
        )
    }

    /// Returns the transaction version.
    pub fn version(&self) -> TxVersion {
        self.version
    }

    /// The known branch whose rules apply. For wallet-selected branches use
    /// [`Self::transaction_branch`] to obtain the exact ID committed on the wire.
    pub fn consensus_branch_id(&self) -> BranchId {
        self.branch.rules()
    }

    /// The transaction rules and the exact branch ID used by every commitment.
    pub fn transaction_branch(&self) -> TransactionBranch {
        self.branch
    }

    pub fn lock_time(&self) -> u32 {
        self.lock_time
    }

    pub fn expiry_height(&self) -> BlockHeight {
        self.expiry_height
    }

    pub fn transparent_bundle(&self) -> Option<&transparent::Bundle<A::TransparentAuth>> {
        self.transparent_bundle.as_ref()
    }

    pub fn sprout_bundle(&self) -> Option<&sprout::Bundle> {
        self.sprout_bundle.as_ref()
    }

    /// Ordinary Sapling only. Use [Self::recovery_bundles] for withdrawals.
    pub fn sapling_bundle(&self) -> Option<&sapling::Bundle<A::SaplingAuth, ZatBalance>> {
        self.sapling_bundle
            .as_ref()
            .and_then(v7::SaplingBundle::standard)
    }

    /// Ordinary Orchard only. Use [Self::recovery_bundles] for withdrawals and
    /// [Self::orchard_key_switch] for key switches.
    pub fn orchard_bundle(&self) -> Option<&orchard::Bundle<A::OrchardAuth, ZatBalance>> {
        self.orchard_bundle
            .as_ref()
            .and_then(v7::OrchardBundle::standard)
    }

    /// Standard Ironwood. Use [Self::recovery_bundles] or [Self::bonsai_joinsplits] for
    /// JoinSplits.
    pub fn ironwood_bundle(&self) -> Option<&orchard::Bundle<A::OrchardAuth, ZatBalance>> {
        self.ironwood_bundle
            .as_ref()
            .and_then(v7::IronwoodBundle::standard)
    }

    pub(crate) fn has_joinsplit(&self) -> bool {
        matches!(
            self.ironwood_bundle,
            Some(v7::IronwoodBundle::JoinSplit(_) | v7::IronwoodBundle::Bonsai(_))
        )
    }

    /// Trailing payloads in output order, including padding. Standard actions have none.
    pub fn ironwood_opaque_payloads(&self) -> impl Iterator<Item = &[u8]> {
        let bonsai = self.bonsai_joinsplits().into_iter();
        self.recovery_bundles()
            .into_iter()
            .flat_map(|r| r.joinsplit().opaque_payloads())
            .chain(bonsai.flat_map(|b| b.payloads()).map(|p| p.as_bytes()))
    }

    fn has_action_payloads(&self) -> bool {
        [self.orchard_bundle(), self.ironwood_bundle()]
            .into_iter()
            .flatten()
            .any(|b| b.opaque_payloads().is_some())
    }

    /// Checks these consensus rules, each of which a v7 transaction decides by itself:
    /// the sign of the fee, that the value pool deltas sum to zero, that the transaction
    /// has an input and an output, that an Orchard or Ironwood bundle has spends or
    /// outputs enabled, that the Orchard and Sapling pool balances are not negative, that
    /// the ZIP 233 NSM delta is not positive, that the legacy and post-quantum input lists
    /// each have at most [`v7::MAX_V7_INPUT_COUNT`] entries, that, for [`Authorized`] only,
    /// each post-quantum input script is at most
    /// [`MAX_INPUT_SCRIPT_BYTES`](zcash_script::pq::MAX_INPUT_SCRIPT_BYTES) bytes long,
    /// that no transparent input has a null previous output, that no previous output appears twice among the legacy
    /// and post-quantum inputs, that the legacy and post-quantum transparent outputs are
    /// worth at most `MAX_MONEY` in total, that the transparent delta is consistent with
    /// the transparent outputs, and that a coinbase transaction has no Orchard actions or
    /// Sapling outputs, expires at its block height, deposits only into assigned
    /// lockboxes, and has a coinbase delta equal to the block subsidy less the lockbox
    /// deposits and the ZIP 235 fee contribution.
    ///
    /// Shared authorization requires the NU9 branch, at least two PQ inputs with
    /// equal sequence numbers and no legacy transparent inputs. For [`Authorized`]
    /// transactions, this scans the first PQ input's script for minimal pushes,
    /// push count and body size before coin lookup. Later scripts must be empty.
    /// Verification checks the body's commitment and executes the script.
    ///
    /// It does not verify proofs or signatures, or any rule on the contents of a shielded
    /// bundle, and it does not check the limit of 65,535 Sapling spends, Sapling outputs,
    /// and Orchard or Ironwood actions, or a nullifier that the transaction repeats.
    /// Decoding checks the input count rule as well. It does not check the other rules,
    /// because a transaction that breaks one is well-formed. Full validators call this, and
    /// then check the rules that need the block or the spent outputs. Transactions of
    /// earlier versions always pass.
    pub fn check_v7_transaction_rules(&self) -> Result<(), v7::TransactionRuleError> {
        v7::check_transaction_local_rules(self)
    }

    /// Returns the parts that only a v7 transaction has, or `None` for earlier versions.
    pub fn v7_fields(&self) -> Option<&v7::V7Fields> {
        self.v7.as_ref()
    }

    /// Returns the post-quantum inputs and outputs of a v7 transaction's transparent
    /// bundle, or `None` if it has neither.
    pub fn pq_parts(&self) -> Option<&v7::PqParts<A::TransparentAuth>> {
        self.v7.as_ref()?;
        self.pq.as_ref()
    }

    /// Returns `true` if this is a coinbase transaction.
    ///
    /// A v7 transaction is a coinbase transaction exactly when it has a coinbase bundle.
    /// An earlier transaction is one when its transparent bundle has a single input whose
    /// previous output is null.
    pub fn is_coinbase(&self) -> bool {
        match &self.v7 {
            Some(fields) => fields.coinbase_bundle.is_some(),
            None => self
                .transparent_bundle
                .as_ref()
                .is_some_and(|b| b.is_coinbase()),
        }
    }

    /// Returns the coinbase bundle of a v7 coinbase transaction.
    pub fn coinbase_bundle(&self) -> Option<&v7::CoinbaseBundle> {
        self.v7.as_ref()?.coinbase_bundle.as_ref()
    }

    /// Returns the `mValuePoolDeltas` map of a v7 transaction in encoding order, or
    /// `None` for earlier versions.
    pub fn value_pool_deltas(&self) -> Option<Vec<v7::ValuePoolDelta>> {
        let fields = self.v7.as_ref()?;
        Some(v7::value_pool_deltas(
            &fields.value_deltas,
            &self.shielded_balances(),
        ))
    }

    fn ironwood_id(&self) -> Option<v7::BundleId> {
        self.ironwood_bundle.as_ref().map(|bundle| match bundle {
            v7::IronwoodBundle::JoinSplit(_) => v7::BundleId::IRONWOOD_JOINSPLIT,
            v7::IronwoodBundle::Bonsai(_) => v7::BundleId::BONSAI_JOINSPLIT,
            v7::IronwoodBundle::Standard(_) => v7::BundleId::IRONWOOD,
        })
    }

    fn shielded_balances(&self) -> v7::ShieldedBalances {
        v7::ShieldedBalances {
            withdrawal: self
                .recovery_bundles()
                .and_then(|r| r.withdrawal())
                .map(|w| w.source()),
            sapling: self.sapling_value_balance(),
            orchard: self.orchard_value_balance(),
            ironwood: self.ironwood_value_balance(),
            ironwood_bundle: self.ironwood_id().unwrap_or(v7::BundleId::IRONWOOD),
        }
    }

    /// Returns the total fees paid by the transaction, given a function that can be used to
    /// retrieve the value of previous transactions' transparent outputs that are being spent in
    /// this transaction.
    ///
    /// A v7 transaction states its fee explicitly (ZIP 2002), so its fee is returned
    /// without looking up any previous outputs. A v7 coinbase transaction pays no fee:
    /// its fee bundle collects the fees of the other transactions in its block.
    pub fn fee_paid<E, F>(&self, get_prevout: F) -> Result<Option<Zatoshis>, E>
    where
        E: From<BalanceError>,
        F: FnMut(&OutPoint) -> Result<Option<Zatoshis>, E>,
    {
        if let Some(fields) = &self.v7 {
            if fields.coinbase_bundle.is_some() {
                return Ok(Some(Zatoshis::ZERO));
            }
            let fee = -fields.value_deltas.fee;
            return Zatoshis::try_from(fee)
                .map(Some)
                .map_err(|_| E::from(BalanceError::Underflow));
        }

        let transparent_balance = self.transparent_bundle.as_ref().map_or_else(
            || Ok(Some(ZatBalance::zero())),
            |b| b.value_balance(get_prevout),
        )?;

        transparent_balance
            .map(|transparent_balance| {
                let value_balances = [
                    transparent_balance,
                    self.sprout_bundle.as_ref().map_or_else(
                        || Ok(ZatBalance::zero()),
                        |b| b.value_balance().ok_or(BalanceError::Overflow),
                    )?,
                    self.sapling_bundle()
                        .map_or_else(ZatBalance::zero, |b| *b.value_balance()),
                    self.orchard_bundle()
                        .map_or_else(ZatBalance::zero, |b| *b.value_balance()),
                    self.ironwood_bundle()
                        .map_or_else(ZatBalance::zero, |b| *b.value_balance()),
                ];

                let overall_balance = value_balances
                    .iter()
                    .sum::<Option<_>>()
                    .ok_or(BalanceError::Overflow)?;

                Zatoshis::try_from(overall_balance).map_err(|_| BalanceError::Underflow)
            })
            .transpose()
            .map_err(E::from)
    }

    /// Computes a digest of the current fields without validating mapped bundles.
    /// Use the signing API to prepare signatures and freeze the transaction before sending it.
    ///
    /// Version 6 transactions include the Ironwood bundle digest as a separate
    /// Orchard-shaped digest with Ironwood personalization. Earlier transaction
    /// versions do not include Ironwood in their digest. Version 7 transactions also
    /// digest their value pool delta map and coinbase bundle.
    pub fn digest<D: TransactionDigest<A>>(&self, digester: D) -> D::Digest {
        let v7_digests = self.v7.as_ref().map(|fields| {
            digester.digest_v7(
                &v7::value_pool_deltas(&fields.value_deltas, &self.shielded_balances()),
                fields.coinbase_bundle.as_ref(),
                v7::transparent::has_auth(self).then_some(self.lock_time),
                self.pq.as_ref(),
                self.ironwood_id(),
            )
        });
        let (sapling, orchard, ironwood) = if let Some(bundles) = self.recovery_bundles() {
            let (sapling, orchard, ironwood) = digester.digest_recovery(bundles);
            // Mapping can fill an ordinary slot before freeze rejects the mixture.
            // Digest every occupied slot even on that intermediate transaction.
            (
                self.sapling_bundle()
                    .map_or(sapling, |b| digester.digest_sapling(self.version, Some(b))),
                self.orchard_bundle()
                    .map_or(orchard, |b| digester.digest_orchard(self.version, Some(b))),
                ironwood,
            )
        } else if let Some(joinsplits) = self.bonsai_joinsplits() {
            let (orchard, ironwood) = digester.digest_bonsai(self.orchard_key_switch(), joinsplits);
            (
                digester.digest_sapling(self.version, self.sapling_bundle()),
                self.orchard_bundle()
                    .map_or(orchard, |b| digester.digest_orchard(self.version, Some(b))),
                ironwood,
            )
        } else {
            (
                digester.digest_sapling(self.version, self.sapling_bundle()),
                digester.digest_orchard(self.version, self.orchard_bundle()),
                digester.digest_ironwood(self.version, self.ironwood_bundle()),
            )
        };
        digester.combine(
            digester.digest_header(
                self.version,
                self.branch,
                self.lock_time,
                self.expiry_height,
            ),
            digester.digest_transparent(self.version, self.transparent_bundle.as_ref()),
            sapling,
            orchard,
            ironwood,
            v7_digests,
        )
    }

    /// Changes the consensus branch ID stored in this transaction for pre-v5 transactions.
    ///
    /// This can be used to fix an incorrect value passed to [`Transaction::read`]. Just
    /// like that method, this method does nothing for v5+ transactions.
    pub(crate) fn fix_consensus_branch_id(mut self, consensus_branch_id: BranchId) -> Self {
        match self.version() {
            TxVersion::Sprout(_) | TxVersion::V3 | TxVersion::V4 => {
                self.branch = consensus_branch_id.into();
            }
            // All later tx versions directly commit to the consensus branch ID, so what
            // we parse is what we trust.
            _ => (),
        }
        self
    }

    /// Maps the bundles from one type to another.
    ///
    /// This shouldn't be necessary for most use cases; it is provided for handling the
    /// cross-FFI builder logic in `zcashd`.
    ///
    /// `f_orchard` is also applied to the Ironwood bundle because Ironwood is
    /// represented with the Orchard bundle type. Recovery slots keep their proofs
    /// and skip the ordinary callback. The v7 fields are kept, so the new
    /// bundles of v7 data must still satisfy the ZIP 248 bundle-local rules, which
    /// [`TransactionData::freeze`] checks.
    ///
    /// `f_pq` maps the post-quantum inputs and outputs of the
    /// transparent bundle, whose inputs' `scriptSig`s take the transparent authorization
    /// state. Adding nonempty PQ parts to an earlier version makes freezing fail.
    pub fn map_bundles<B: Authorization>(
        self,
        f_transparent: impl FnOnce(
            Option<transparent::Bundle<A::TransparentAuth>>,
        ) -> Option<transparent::Bundle<B::TransparentAuth>>,
        f_sapling: impl FnOnce(
            Option<sapling::Bundle<A::SaplingAuth, ZatBalance>>,
        ) -> Option<sapling::Bundle<B::SaplingAuth, ZatBalance>>,
        mut f_orchard: impl FnMut(
            Option<orchard::bundle::Bundle<A::OrchardAuth, ZatBalance>>,
        )
            -> Option<orchard::bundle::Bundle<B::OrchardAuth, ZatBalance>>,
        f_pq: impl FnOnce(
            Option<v7::PqParts<A::TransparentAuth>>,
        ) -> Option<v7::PqParts<B::TransparentAuth>>,
    ) -> TransactionData<B> {
        TransactionData {
            version: self.version,
            branch: self.branch,
            lock_time: self.lock_time,
            expiry_height: self.expiry_height,
            transparent_bundle: f_transparent(self.transparent_bundle),
            sprout_bundle: self.sprout_bundle,
            sapling_bundle: v7::SaplingBundle::map_standard(self.sapling_bundle, f_sapling),
            orchard_bundle: v7::OrchardBundle::map_standard(self.orchard_bundle, &mut f_orchard),
            ironwood_bundle: v7::IronwoodBundle::map_standard(self.ironwood_bundle, f_orchard),
            v7: self.v7,
            pq: f_pq(self.pq),
        }
    }

    /// Maps the bundles from one type to another with fallible closures.
    ///
    /// This shouldn't be necessary for most use cases; it is provided for handling the
    /// transaction extraction logic in the `pczt` crate.
    ///
    /// `f_orchard` is also applied to the Ironwood bundle because Ironwood is
    /// represented with the Orchard bundle type. Recovery slots keep their proofs
    /// and skip the ordinary callback. The v7 fields are kept, so the new
    /// bundles of v7 data must still satisfy the ZIP 248 bundle-local rules, which
    /// [`TransactionData::freeze`] checks.
    ///
    /// `f_pq` maps the post-quantum inputs and outputs of the
    /// transparent bundle, whose inputs' `scriptSig`s take the transparent authorization
    /// state. Adding nonempty PQ parts to an earlier version makes freezing fail.
    pub fn try_map_bundles<B: Authorization, E>(
        self,
        f_transparent: impl FnOnce(
            Option<transparent::Bundle<A::TransparentAuth>>,
        )
            -> Result<Option<transparent::Bundle<B::TransparentAuth>>, E>,
        f_sapling: impl FnOnce(
            Option<sapling::Bundle<A::SaplingAuth, ZatBalance>>,
        )
            -> Result<Option<sapling::Bundle<B::SaplingAuth, ZatBalance>>, E>,
        mut f_orchard: impl FnMut(
            Option<orchard::bundle::Bundle<A::OrchardAuth, ZatBalance>>,
        ) -> Result<
            Option<orchard::bundle::Bundle<B::OrchardAuth, ZatBalance>>,
            E,
        >,
        f_pq: impl FnOnce(
            Option<v7::PqParts<A::TransparentAuth>>,
        ) -> Result<Option<v7::PqParts<B::TransparentAuth>>, E>,
    ) -> Result<TransactionData<B>, E> {
        Ok(TransactionData {
            version: self.version,
            branch: self.branch,
            lock_time: self.lock_time,
            expiry_height: self.expiry_height,
            transparent_bundle: f_transparent(self.transparent_bundle)?,
            sprout_bundle: self.sprout_bundle,
            sapling_bundle: v7::SaplingBundle::try_map_standard(self.sapling_bundle, f_sapling)?,
            orchard_bundle: v7::OrchardBundle::try_map_standard(
                self.orchard_bundle,
                &mut f_orchard,
            )?,
            ironwood_bundle: v7::IronwoodBundle::try_map_standard(self.ironwood_bundle, f_orchard)?,
            v7: self.v7,
            pq: f_pq(self.pq)?,
        })
    }

    pub fn map_authorization<B: Authorization>(
        self,
        f_transparent: impl transparent::MapAuth<A::TransparentAuth, B::TransparentAuth>,
        mut f_sapling: impl sapling_serialization::MapAuth<A::SaplingAuth, B::SaplingAuth>,
        mut f_orchard: impl orchard_serialization::MapAuth<A::OrchardAuth, B::OrchardAuth>,
    ) -> TransactionData<B> {
        // A PQ input's scriptSig takes the transparent authorization state.
        let pq = self
            .pq
            .map(|b| b.map_script_sigs(|s| f_transparent.map_script_sig(s)));
        TransactionData {
            version: self.version,
            branch: self.branch,
            lock_time: self.lock_time,
            expiry_height: self.expiry_height,
            transparent_bundle: self
                .transparent_bundle
                .map(|b| b.map_authorization(f_transparent)),
            sprout_bundle: self.sprout_bundle,
            sapling_bundle: v7::SaplingBundle::map_standard(self.sapling_bundle, |bundle| {
                bundle.map(|b| {
                    b.map_authorization(
                        &mut f_sapling,
                        |f, p| f.map_spend_proof(p),
                        |f, p| f.map_output_proof(p),
                        |f, s| f.map_auth_sig(s),
                        |f, a| f.map_authorization(a),
                    )
                })
            }),
            orchard_bundle: v7::OrchardBundle::map_standard(self.orchard_bundle, |bundle| {
                bundle.map(|b| {
                    b.map_authorization(
                        &mut f_orchard,
                        |f, _, s| f.map_spend_auth(s),
                        |f, a| f.map_authorization(a),
                    )
                })
            }),
            ironwood_bundle: v7::IronwoodBundle::map_standard(self.ironwood_bundle, |bundle| {
                bundle.map(|b| {
                    b.map_authorization(
                        &mut f_orchard,
                        |f, _, s| f.map_spend_auth(s),
                        |f, a| f.map_authorization(a),
                    )
                })
            }),
            v7: self.v7,
            pq,
        }
    }
}

impl<A: Authorization> TransactionData<A> {
    /// The Sapling balance, including a closed-pool withdrawal when present.
    pub fn sapling_value_balance(&self) -> ZatBalance {
        match &self.sapling_bundle {
            Some(v7::SaplingBundle::Standard(bundle)) => *bundle.value_balance(),
            Some(v7::SaplingBundle::Withdrawal(data)) => data.balance,
            None => ZatBalance::zero(),
        }
    }

    fn orchard_value_balance(&self) -> ZatBalance {
        match &self.orchard_bundle {
            Some(v7::OrchardBundle::Standard(bundle)) => *bundle.value_balance(),
            Some(v7::OrchardBundle::Withdrawal(data)) => data.balance,
            Some(v7::OrchardBundle::KeySwitch(bundle)) => bundle.balance,
            None => ZatBalance::zero(),
        }
    }

    fn ironwood_value_balance(&self) -> ZatBalance {
        match &self.ironwood_bundle {
            Some(v7::IronwoodBundle::Standard(bundle)) => *bundle.value_balance(),
            Some(v7::IronwoodBundle::JoinSplit(data)) => data.balance,
            Some(v7::IronwoodBundle::Bonsai(bundle)) => bundle.balance,
            None => ZatBalance::zero(),
        }
    }
}

impl TransactionData<Authorized> {
    /// Computes the transaction identifier, and returns the transaction.
    ///
    /// After bundle mapping, rejects PQ inputs or outputs on versions before v7
    /// and rechecks the ZIP 248 bundle-local rules for v7.
    pub fn freeze(self) -> io::Result<Transaction> {
        Transaction::from_data(self)
    }

    /// Reads a transaction's data without computing its transaction ID.
    ///
    /// This parses exactly what [`Transaction::read`] parses. Use it when the caller already
    /// knows the ID, or does not need it, to skip hashing the transaction while reading it.
    pub fn read<R: Read>(mut reader: R, consensus_branch_id: BranchId) -> io::Result<Self> {
        let version = TxVersion::read(&mut reader)?;
        match version {
            TxVersion::Sprout(_) | TxVersion::V3 | TxVersion::V4 => {
                Transaction::read_v4_data(reader, version, consensus_branch_id)
            }
            TxVersion::V5 => Transaction::read_v5_data(reader, version, None),
            TxVersion::V6 => Transaction::read_v6_data(reader, version, None),
            TxVersion::V7 => v7::transaction::read(reader, None),
        }
    }
}

struct V6HeaderFragment {
    branch: TransactionBranch,
    lock_time: u32,
    expiry_height: BlockHeight,
}

impl Transaction {
    /// Computes the transaction identifier of `data`, which [`TransactionData::map_bundles`]
    /// may have changed since it was constructed. For v7 data this checks the ZIP 248
    /// bundle-local rules again, so that no transaction violates them.
    fn from_data(data: TransactionData<Authorized>) -> io::Result<Self> {
        let data = v7::conform(data).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        match data.version {
            TxVersion::Sprout(_) | TxVersion::V3 | TxVersion::V4 => Self::from_data_v4(data),
            TxVersion::V5 | TxVersion::V6 | TxVersion::V7 => Ok(Self::from_data_v5(data)),
        }
    }

    fn from_data_v4(data: TransactionData<Authorized>) -> io::Result<Self> {
        let mut tx = Transaction {
            txid: TxId::from_bytes([0; 32]),
            data,
        };
        let mut writer = HashWriter::default();
        tx.write(&mut writer)?;
        tx.txid = TxId::from_bytes(writer.into_hash().into());
        Ok(tx)
    }

    /// Computes the identifier of a v5 or later transaction from its digest tree.
    fn from_data_v5(data: TransactionData<Authorized>) -> Self {
        let txid = to_txid(data.version, data.branch, &data.digest(TxIdDigester));

        Transaction { txid, data }
    }

    pub fn into_data(self) -> TransactionData<Authorized> {
        self.data
    }

    pub fn txid(&self) -> TxId {
        self.txid
    }

    pub fn read<R: Read>(reader: R, consensus_branch_id: BranchId) -> io::Result<Self> {
        Self::read_inner(reader, consensus_branch_id, None)
    }

    /// Read a wallet transaction only if its encoded branch matches the
    /// selected branch. An unfamiliar ID requires a v5 or later header.
    pub fn read_for_branch<R: Read>(reader: R, branch: TransactionBranch) -> io::Result<Self> {
        Self::read_inner(reader, branch.rules(), Some(branch))
    }

    fn read_inner<R: Read>(
        reader: R,
        consensus_branch_id: BranchId,
        expected: Option<TransactionBranch>,
    ) -> io::Result<Self> {
        let mut reader = HashReader::new(reader);

        let version = TxVersion::read(&mut reader)?;
        if expected.is_some_and(|b| !version.valid_in_branch(b.rules())) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "transaction version is not supported on the selected branch",
            ));
        }
        match version {
            TxVersion::Sprout(_) | TxVersion::V3 | TxVersion::V4 => {
                let data = Self::read_v4_data(&mut reader, version, consensus_branch_id)?;
                let mut txid = [0; 32];
                txid.copy_from_slice(&reader.into_hash());
                Ok(Transaction {
                    txid: TxId::from_bytes(txid),
                    data,
                })
            }
            TxVersion::V5 => Ok(Self::from_data_v5(Self::read_v5_data(
                reader.into_base_reader(),
                version,
                expected,
            )?)),
            TxVersion::V6 => Ok(Self::from_data_v5(Self::read_v6_data(
                reader.into_base_reader(),
                version,
                expected,
            )?)),
            TxVersion::V7 => Ok(Self::from_data_v5(v7::transaction::read(
                reader.into_base_reader(),
                expected,
            )?)),
        }
    }

    #[allow(clippy::redundant_closure)]
    fn read_v4_data<R: Read>(
        mut reader: R,
        version: TxVersion,
        consensus_branch_id: BranchId,
    ) -> io::Result<TransactionData<Authorized>> {
        let transparent_bundle = Self::read_transparent(&mut reader)?;

        let lock_time = reader.read_u32_le()?;
        let expiry_height: BlockHeight = if version.has_overwinter() {
            reader.read_u32_le()?.into()
        } else {
            0u32.into()
        };

        let (value_balance, shielded_spends, shielded_outputs) =
            sapling_serialization::read_v4_components(&mut reader, version.has_sapling())?;

        let sprout_bundle = if version.has_sprout() {
            let joinsplits = Vector::read(&mut reader, |r| {
                JsDescription::read(r, version.has_sapling())
            })?;

            if !joinsplits.is_empty() {
                let mut bundle = sprout::Bundle {
                    joinsplits,
                    joinsplit_pubkey: [0; 32],
                    joinsplit_sig: [0; 64],
                };
                reader.read_exact(&mut bundle.joinsplit_pubkey)?;
                reader.read_exact(&mut bundle.joinsplit_sig)?;
                Some(bundle)
            } else {
                None
            }
        } else {
            None
        };

        let binding_sig = if version.has_sapling()
            && !(shielded_spends.is_empty() && shielded_outputs.is_empty())
        {
            let mut sig = [0; 64];
            reader.read_exact(&mut sig)?;
            Some(redjubjub::Signature::from(sig))
        } else {
            None
        };

        Ok(TransactionData {
            version,
            branch: consensus_branch_id.into(),
            lock_time,
            expiry_height,
            transparent_bundle,
            sprout_bundle,
            sapling_bundle: binding_sig
                .and_then(|binding_sig| {
                    sapling::Bundle::from_parts(
                        shielded_spends,
                        shielded_outputs,
                        value_balance,
                        sapling::bundle::Authorized { binding_sig },
                    )
                })
                .map(v7::SaplingBundle::Standard),
            orchard_bundle: None,
            ironwood_bundle: None,
            v7: None,
            pq: None,
        })
    }

    fn read_transparent<R: Read>(
        mut reader: R,
    ) -> io::Result<Option<transparent::Bundle<transparent::Authorized>>> {
        let vin = Vector::read(&mut reader, TxIn::read)?;
        let vout = Vector::read(&mut reader, TxOut::read)?;
        Ok(if vin.is_empty() && vout.is_empty() {
            None
        } else {
            Some(transparent::Bundle {
                vin,
                vout,
                authorization: transparent::Authorized,
            })
        })
    }

    fn read_amount<R: Read>(mut reader: R) -> io::Result<ZatBalance> {
        let mut tmp = [0; 8];
        reader.read_exact(&mut tmp)?;
        ZatBalance::from_i64_le_bytes(tmp)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "valueBalance out of range"))
    }

    fn read_v5_data<R: Read>(
        mut reader: R,
        version: TxVersion,
        expected: Option<TransactionBranch>,
    ) -> io::Result<TransactionData<Authorized>> {
        let (branch, lock_time, expiry_height) = Self::read_header_fragment(&mut reader, expected)?;

        let transparent_bundle = Self::read_transparent(&mut reader)?;
        let sapling_bundle = sapling_serialization::read_v5_bundle(&mut reader)?;
        let orchard_bundle = orchard_serialization::read_v5_bundle(&mut reader, branch.rules())?;

        let data = TransactionData {
            version,
            branch,
            lock_time,
            expiry_height,
            transparent_bundle,
            sprout_bundle: None,
            sapling_bundle: sapling_bundle.map(v7::SaplingBundle::Standard),
            orchard_bundle: orchard_bundle.map(v7::OrchardBundle::Standard),
            ironwood_bundle: None,
            v7: None,
            pq: None,
        };

        Ok(data)
    }

    fn read_v6_data<R: Read>(
        mut reader: R,
        version: TxVersion,
        expected: Option<TransactionBranch>,
    ) -> io::Result<TransactionData<Authorized>> {
        let header_fragment = Self::read_v6_header_fragment(&mut reader, expected)?;

        let transparent_bundle = Self::read_transparent(&mut reader)?;
        let sapling_bundle = sapling_serialization::read_v5_bundle(&mut reader)?;
        let orchard_bundle = orchard_serialization::read_v6_bundle(
            &mut reader,
            header_fragment.branch.rules(),
            orchard::ValuePool::Orchard,
        )?;
        let ironwood_bundle = orchard_serialization::read_v6_bundle(
            &mut reader,
            header_fragment.branch.rules(),
            orchard::ValuePool::Ironwood,
        )?;

        let data = TransactionData {
            version,
            branch: header_fragment.branch,
            lock_time: header_fragment.lock_time,
            expiry_height: header_fragment.expiry_height,
            transparent_bundle,
            sprout_bundle: None,
            sapling_bundle: sapling_bundle.map(v7::SaplingBundle::Standard),
            orchard_bundle: orchard_bundle.map(v7::OrchardBundle::Standard),
            ironwood_bundle: ironwood_bundle.map(v7::IronwoodBundle::Standard),
            v7: None,
            pq: None,
        };

        Ok(data)
    }

    /// Utility function for reading header data common to v5 and v6 transactions.
    fn read_header_fragment<R: Read>(
        mut reader: R,
        expected: Option<TransactionBranch>,
    ) -> io::Result<(TransactionBranch, u32, BlockHeight)> {
        let consensus_branch_id = reader.read_u32_le().and_then(|value| {
            TransactionBranch::decode(value, expected).map_err(|_e| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    #[cfg(not(feature = "std"))]
                    "invalid consensus branch id",
                    #[cfg(feature = "std")]
                    format!(
                        "invalid consensus branch id 0x{}",
                        hex::encode(value.to_be_bytes())
                    ),
                )
            })
        })?;
        let lock_time = reader.read_u32_le()?;
        let expiry_height: BlockHeight = reader.read_u32_le()?.into();
        Ok((consensus_branch_id, lock_time, expiry_height))
    }

    fn read_v6_header_fragment<R: Read>(
        mut reader: R,
        expected: Option<TransactionBranch>,
    ) -> io::Result<V6HeaderFragment> {
        let (branch, lock_time, expiry_height) = Self::read_header_fragment(&mut reader, expected)?;

        Ok(V6HeaderFragment {
            branch,
            lock_time,
            expiry_height,
        })
    }

    #[cfg(feature = "temporary-zcashd")]
    pub fn temporary_zcashd_read_v5_sapling<R: Read>(
        reader: R,
    ) -> io::Result<Option<sapling::Bundle<sapling::bundle::Authorized, ZatBalance>>> {
        sapling_serialization::read_v5_bundle(reader)
    }

    pub fn write<W: Write>(&self, writer: W) -> io::Result<()> {
        match self.version {
            TxVersion::Sprout(_) | TxVersion::V3 | TxVersion::V4 => self.write_v4(writer),
            TxVersion::V5 => self.write_v5(writer),
            TxVersion::V6 => self.write_v6(writer),
            TxVersion::V7 => v7::transaction::write(self, writer),
        }
    }

    fn check_legacy_writer_version(&self) -> io::Result<()> {
        if self.version == TxVersion::V7 {
            Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "v7 transactions require the v7 envelope encoding",
            ))
        } else {
            Ok(())
        }
    }

    /// Rejects v7 before writing any bytes. Use [`Self::write`] to select the format automatically.
    pub fn write_v4<W: Write>(&self, mut writer: W) -> io::Result<()> {
        self.check_legacy_writer_version()?;
        if self.orchard_bundle().is_some() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "Orchard components cannot be present when serializing to the V4 transaction format.",
            ));
        }

        self.version.write(&mut writer)?;

        self.write_transparent(&mut writer)?;
        writer.write_u32_le(self.lock_time)?;
        if self.version.has_overwinter() {
            writer.write_u32_le(u32::from(self.expiry_height))?;
        }

        sapling_serialization::write_v4_components(
            &mut writer,
            self.sapling_bundle(),
            self.version.has_sapling(),
        )?;

        if self.version.has_sprout() {
            if let Some(bundle) = self.sprout_bundle.as_ref() {
                Vector::write(&mut writer, &bundle.joinsplits, |w, e| e.write(w))?;
                writer.write_all(&bundle.joinsplit_pubkey)?;
                writer.write_all(&bundle.joinsplit_sig)?;
            } else {
                CompactSize::write(&mut writer, 0)?;
            }
        }

        if self.version.has_sapling()
            && let Some(bundle) = self.sapling_bundle()
        {
            writer.write_all(&<[u8; 64]>::from(bundle.authorization().binding_sig))?;
        }

        Ok(())
    }

    pub fn write_transparent<W: Write>(&self, mut writer: W) -> io::Result<()> {
        if let Some(bundle) = &self.transparent_bundle {
            Vector::write(&mut writer, &bundle.vin, |w, e| e.write(w))?;
            Vector::write(&mut writer, &bundle.vout, |w, e| e.write(w))?;
        } else {
            CompactSize::write(&mut writer, 0)?;
            CompactSize::write(&mut writer, 0)?;
        }

        Ok(())
    }

    /// Rejects v7 before writing any bytes. Use [`Self::write`] to select the format automatically.
    pub fn write_v5<W: Write>(&self, mut writer: W) -> io::Result<()> {
        self.check_legacy_writer_version()?;
        if self.sprout_bundle.is_some() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "Sprout components cannot be present when serializing to the V5 transaction format.",
            ));
        }
        self.write_v5_header(&mut writer)?;
        self.write_transparent(&mut writer)?;
        self.write_v5_sapling(&mut writer)?;
        orchard_serialization::write_v5_bundle(self.orchard_bundle(), &mut writer)?;

        Ok(())
    }

    /// Rejects v7 before writing any bytes. Use [`Self::write`] to select the format automatically.
    pub fn write_v6<W: Write>(&self, mut writer: W) -> io::Result<()> {
        self.check_legacy_writer_version()?;
        if self.sprout_bundle.is_some() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "Sprout components cannot be present when serializing to the V6 transaction format.",
            ));
        }
        self.write_v6_header(&mut writer)?;

        self.write_transparent(&mut writer)?;
        self.write_v5_sapling(&mut writer)?;
        orchard_serialization::write_v6_bundle(self.orchard_bundle(), &mut writer)?;
        orchard_serialization::write_v6_bundle(self.ironwood_bundle(), &mut writer)?;

        Ok(())
    }

    pub fn write_v5_header<W: Write>(&self, mut writer: W) -> io::Result<()> {
        self.version.write(&mut writer)?;
        writer.write_u32_le(self.branch.raw())?;
        writer.write_u32_le(self.lock_time)?;
        writer.write_u32_le(u32::from(self.expiry_height))?;
        Ok(())
    }

    pub fn write_v6_header<W: Write>(&self, mut writer: W) -> io::Result<()> {
        self.version.write(&mut writer)?;
        writer.write_u32_le(self.branch.raw())?;
        writer.write_u32_le(self.lock_time)?;
        writer.write_u32_le(u32::from(self.expiry_height))?;

        Ok(())
    }

    #[cfg(feature = "temporary-zcashd")]
    pub fn temporary_zcashd_write_v5_sapling<W: Write>(
        sapling_bundle: Option<&sapling::Bundle<sapling::bundle::Authorized, ZatBalance>>,
        writer: W,
    ) -> io::Result<()> {
        sapling_serialization::write_v5_bundle(writer, sapling_bundle)
    }

    pub fn write_v5_sapling<W: Write>(&self, writer: W) -> io::Result<()> {
        sapling_serialization::write_v5_bundle(writer, self.sapling_bundle())
    }

    // TODO: should this be moved to `from_data` and stored?
    pub fn auth_commitment(&self) -> Blake2bHash {
        self.data.digest(BlockTxCommitmentDigester)
    }
}

#[derive(Clone, Debug)]
pub struct TransparentDigests<A> {
    pub prevouts_digest: A,
    pub sequence_digest: A,
    pub outputs_digest: A,
}

#[derive(Clone, Debug)]
pub struct TxDigests<A> {
    pub header_digest: A,
    /// The digests of the legacy transparent inputs and outputs. For a v7 transaction
    /// this is `None` when the transaction has no legacy transparent input or output,
    /// even if its transparent bundle has PQ entries.
    pub transparent_digests: Option<TransparentDigests<A>>,
    /// The Sapling digest: for a v7 transaction, the `sapling_effects_digest` of
    /// ZIP 248, which does not commit to the value balance.
    pub sapling_digest: Option<A>,
    /// The Orchard digest: for a v7 transaction, the `orchard_effects_digest` of ZIP 248.
    pub orchard_digest: Option<A>,
    /// The digest of the Ironwood bundle used by version 6 and 7 transactions.
    ///
    /// This is `None` when the transaction has no Ironwood bundle. When a version 6 transaction
    /// ID is derived from these digests, `None` is combined as the empty Ironwood bundle digest
    /// using the Ironwood bundle personalization; a version 7 transaction ID omits the bundle.
    pub ironwood_digest: Option<A>,
    /// The digests of the parts only v7 transactions have; `Some` exactly for v7.
    pub v7_digests: Option<V7TxIdDigests<A>>,
}

/// The transaction identifier digests of the parts only v7 transactions have.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct V7TxIdDigests<A> {
    withdrawal: Option<v7::WithdrawalSource>,
    /// T.2 `value_pool_deltas_digest`.
    pub value_pool_deltas_digest: A,
    /// T.3.1 `coinbase_effects_digest`, present exactly for a coinbase transaction.
    pub coinbase_digest: Option<A>,
    /// The digest of the post-quantum inputs and outputs of the transparent bundle,
    /// present exactly when it has one. The transparent bundle's
    /// `transparent_effects_digest` takes it, or the digest of two zero counts when it is
    /// absent, just before the lock time.
    pub pq_effects_digest: Option<A>,
    /// The lock time that the transparent bundle's `transparent_effects_digest` ends
    /// with, present exactly when the bundle has a legacy or post-quantum input.
    pub transparent_lock_time: Option<u32>,
    /// The identifier of the Ironwood bundle, which names its variant in the effecting
    /// bundle map, present exactly when the transaction has one.
    pub ironwood_bundle: Option<v7::BundleId>,
}

pub trait TransactionDigest<A: Authorization> {
    type HeaderDigest;
    type TransparentDigest;
    type SaplingDigest;
    type OrchardDigest;
    /// The digest type produced for the Ironwood bundle in version 6 and 7 transactions.
    type IronwoodDigest;
    /// The digest type produced for the parts only version 7 transactions have.
    type V7Digest;

    type Digest;

    fn digest_header(
        &self,
        version: TxVersion,
        branch: TransactionBranch,
        lock_time: u32,
        expiry_height: BlockHeight,
    ) -> Self::HeaderDigest;

    fn digest_transparent(
        &self,
        version: TxVersion,
        transparent_bundle: Option<&transparent::Bundle<A::TransparentAuth>>,
    ) -> Self::TransparentDigest;

    fn digest_sapling(
        &self,
        version: TxVersion,
        sapling_bundle: Option<&sapling::Bundle<A::SaplingAuth, ZatBalance>>,
    ) -> Self::SaplingDigest;

    fn digest_orchard(
        &self,
        version: TxVersion,
        orchard_bundle: Option<&orchard::Bundle<A::OrchardAuth, ZatBalance>>,
    ) -> Self::OrchardDigest;

    /// Computes the digest for the Ironwood bundle.
    ///
    /// Ironwood bundles are Orchard-shaped, but they use a distinct bundle personalization.
    /// Transaction ID digesters should return `None` when no Ironwood bundle is present;
    /// version 6 transaction ID combination substitutes the empty Ironwood bundle digest for
    /// `None`. Transaction commitment digesters may instead return an empty authorizing data
    /// digest when no Ironwood bundle is present, and may use a different anchor commitment
    /// policy than transaction ID digesters.
    fn digest_ironwood(
        &self,
        version: TxVersion,
        ironwood_bundle: Option<&orchard::Bundle<A::OrchardAuth, ZatBalance>>,
    ) -> Self::IronwoodDigest;

    /// Digests the selected recovery variants in Sapling, Orchard, Ironwood order.
    /// Use [v7::Withdrawal::effects] and [v7::JoinSplit::effects] for the transaction
    /// ID, and [v7::Withdrawal::proof] and [v7::JoinSplit::proof] for the
    /// authorization commitment. On mapped data, ordinary Sapling and
    /// Orchard bundles supply their own digests for the slots they occupy.
    fn digest_recovery(
        &self,
        bundles: v7::RecoveryBundles<'_>,
    ) -> (
        Self::SaplingDigest,
        Self::OrchardDigest,
        Self::IronwoodDigest,
    );

    /// Digests the bundles of a key switch or a Bonsai payment in Orchard, Ironwood order.
    /// Use their `effects_digest` for the transaction ID, and their `auth_digest` for the
    /// authorization commitment. As for [`Self::digest_recovery`], an ordinary Orchard
    /// bundle in mapped data supplies its own digest.
    fn digest_bonsai(
        &self,
        orchard: Option<&v7::bonsai_joinsplit::OrchardKeySwitch>,
        joinsplits: &v7::bonsai_joinsplit::BonsaiJoinSplits,
    ) -> (Self::OrchardDigest, Self::IronwoodDigest);

    /// Computes the digest of the parts only version 7 transactions have: the value pool
    /// delta map in encoding order, the coinbase bundle, the lock time the transparent
    /// bundle encodes, which is `Some` exactly when it has a legacy or post-quantum input,
    /// the transparent bundle's post-quantum inputs and outputs, and the identifier of
    /// the Ironwood bundle, which is `Some` exactly when there is one and names its
    /// variant. It is called only for version 7 transactions.
    fn digest_v7(
        &self,
        value_pool_deltas: &[v7::ValuePoolDelta],
        coinbase_bundle: Option<&v7::CoinbaseBundle>,
        transparent_lock_time: Option<u32>,
        pq: Option<&v7::PqParts<A::TransparentAuth>>,
        ironwood_bundle: Option<v7::BundleId>,
    ) -> Self::V7Digest;

    /// Combines the digests. `v7_digests` is `Some` exactly for version 7 transactions.
    fn combine(
        &self,
        header_digest: Self::HeaderDigest,
        transparent_digest: Self::TransparentDigest,
        sapling_digest: Self::SaplingDigest,
        orchard_digest: Self::OrchardDigest,
        ironwood_digest: Self::IronwoodDigest,
        v7_digests: Option<Self::V7Digest>,
    ) -> Self::Digest;
}

pub enum DigestError {
    NotSigned,
}

#[cfg(any(test, feature = "test-dependencies"))]
pub mod testing {
    use proptest::prelude::*;

    use ::transparent::bundle::testing::{self as transparent};
    use zcash_protocol::consensus::BranchId;

    use super::{
        Authorized, Transaction, TransactionData, TxId, TxVersion,
        components::{
            orchard::testing::{self as orchard},
            sapling::testing::{self as sapling},
        },
        v7,
    };

    pub fn arb_txid() -> impl Strategy<Value = TxId> {
        prop::array::uniform32(any::<u8>()).prop_map(TxId::from_bytes)
    }

    pub fn arb_tx_version(branch_id: BranchId) -> impl Strategy<Value = TxVersion> {
        match branch_id {
            BranchId::Sprout => (1..=2u32).prop_map(TxVersion::Sprout).boxed(),
            BranchId::Overwinter => Just(TxVersion::V3).boxed(),
            BranchId::Sapling | BranchId::Blossom | BranchId::Heartwood | BranchId::Canopy => {
                Just(TxVersion::V4).boxed()
            }
            BranchId::Nu5 => Just(TxVersion::V5).boxed(),
            BranchId::Nu6 => Just(TxVersion::V5).boxed(),
            BranchId::Nu6_1 => Just(TxVersion::V5).boxed(),
            BranchId::Nu6_2 => Just(TxVersion::V5).boxed(),
            BranchId::Nu6_3 => Just(TxVersion::V6).boxed(),
            BranchId::Nu7 => Just(TxVersion::V6).boxed(),
            BranchId::Nu8 | BranchId::Nu9 => {
                prop_oneof![Just(TxVersion::V6), Just(TxVersion::V7)].boxed()
            }
        }
    }

    prop_compose! {
        pub fn arb_txdata(consensus_branch_id: BranchId)(
            version in arb_tx_version(consensus_branch_id)
        )(
            lock_time in any::<u32>(),
            expiry_height in 0..=if version == TxVersion::V7 { super::v7::MAX_V7_EXPIRY_HEIGHT } else { u32::MAX },
            transparent_bundle in transparent::arb_bundle(),
            sapling_bundle in sapling::arb_bundle_for_version(version),
            orchard_bundle in orchard::arb_bundle_for_version(version),
            ironwood_bundle in orchard::arb_ironwood_bundle_for_version(version),
            v7 in v7::testing::arb_v7_fields_for_version(version),
            version in Just(version),
        ) -> TransactionData<Authorized> {
            let mut tx = TransactionData {
                version,
                branch: consensus_branch_id.into(),
                lock_time,
                expiry_height: expiry_height.into(),
                // A v7 transparent bundle without inputs or outputs is encoded by omitting
                // it, so it does not survive a round trip.
                transparent_bundle: transparent_bundle.filter(|b| {
                    version != TxVersion::V7 || super::v7::transparent::has_legacy_effects(b)
                }),
                sprout_bundle: None,
                sapling_bundle: sapling_bundle.map(v7::SaplingBundle::Standard),
                orchard_bundle: orchard_bundle.map(v7::OrchardBundle::Standard),
                ironwood_bundle: ironwood_bundle.map(v7::IronwoodBundle::Standard),
                v7,
                pq: None,
            };
            v7::testing::fit_v7_fields(&mut tx);
            tx
        }
    }

    prop_compose! {
        pub fn arb_tx(branch_id: BranchId)(tx_data in arb_txdata(branch_id)) -> Transaction {
            Transaction::from_data(tx_data).unwrap()
        }
    }
}
