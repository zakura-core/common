//! Bundle identifiers and the v7 bundle type registry.

use core::fmt;

use zcash_protocol::consensus::BranchId;

/// Spending determines the permitted source pools. Payloads describe outputs.
/// The wire format still selects both properties with one Ironwood identifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IronwoodSpending {
    Standard,
    JoinSplit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct IronwoodFormat {
    spending: IronwoodSpending,
    opaque_payloads: bool,
}

/// A ZIP 248 `bundleType`: the protocol or value pool that a bundle operates on.
///
/// Encoded as a `compactSize`, so every value fits in a `u32`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BundleType(u32);

impl BundleType {
    /// The transparent bundle.
    pub const TRANSPARENT: Self = Self(0);
    /// The coinbase bundle.
    pub const COINBASE: Self = Self(1);
    /// The Sapling bundle.
    pub const SAPLING: Self = Self(2);
    /// The Orchard bundle, acting on the Orchard pool.
    pub const ORCHARD: Self = Self(3);
    /// The Ironwood bundle, acting on the Ironwood pool.
    pub const IRONWOOD: Self = Self(4);
    /// The transaction fee bundle of ZIP 2002.
    pub const FEE: Self = Self(5);
    /// The NSM field of ZIP 233.
    pub const NSM: Self = Self(6);

    /// Constructs a bundle type from its identifier.
    pub const fn new(id: u32) -> Self {
        Self(id)
    }

    /// Returns the identifier of this bundle type.
    pub const fn id(self) -> u32 {
        self.0
    }
}

impl fmt::Display for BundleType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// A ZIP 248 `bundleVariant`: a variant of the protocol identified by a [`BundleType`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BundleVariant(u32);

impl BundleVariant {
    /// Variant 0, registered for each bundle type in v7.
    pub const V0: Self = Self(0);
    /// Variant 2 of the Ironwood bundle type: the Ironwood bundle with opaque payloads
    /// ([`BundleId::IRONWOOD_OPAQUE_PAYLOADS`]).
    ///
    /// The number is a prototype placeholder pending its assignment in ZIP 248's
    /// registry; variant 1 is provisionally ZIP 231's.
    pub const V2: Self = Self(2);

    /// Experimental closed-pool recovery and Ironwood JoinSplit.
    pub const V3: Self = Self(3);

    /// Constructs a bundle variant from its identifier.
    pub const fn new(id: u32) -> Self {
        Self(id)
    }

    /// Returns the identifier of this bundle variant.
    pub const fn id(self) -> u32 {
        self.0
    }
}

/// A `(bundleType, bundleVariant)` pair identifying one kind of bundle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BundleId {
    /// The bundle type.
    pub bundle_type: BundleType,
    /// The variant of the bundle type.
    pub variant: BundleVariant,
}

impl BundleId {
    /// Transparent, variant 0.
    pub const TRANSPARENT: Self = Self::v0(BundleType::TRANSPARENT);
    /// Coinbase, variant 0.
    pub const COINBASE: Self = Self::v0(BundleType::COINBASE);
    /// Sapling, variant 0.
    pub const SAPLING: Self = Self::v0(BundleType::SAPLING);
    /// Orchard, variant 0.
    pub const ORCHARD: Self = Self::v0(BundleType::ORCHARD);
    /// Ironwood, variant 0.
    pub const IRONWOOD: Self = Self::v0(BundleType::IRONWOOD);
    /// Ironwood, variant 2. The flags are followed by one 1,600-byte opaque payload
    /// per Action in Action order, with no length prefix. Consensus commits to the
    /// bytes without interpreting them. All other fields and the authorizing data
    /// match [`BundleId::IRONWOOD`]. This variant is active from NU9.
    ///
    /// The variant number is a prototype placeholder pending its assignment in ZIP
    /// 248's registry.
    pub const IRONWOOD_OPAQUE_PAYLOADS: Self = Self::new(BundleType::IRONWOOD, BundleVariant::V2);
    /// Experimental Sapling withdrawal.
    pub const SAPLING_RECOVERY: Self = Self::new(BundleType::SAPLING, BundleVariant::V3);
    /// Experimental Orchard withdrawal.
    pub const ORCHARD_RECOVERY: Self = Self::new(BundleType::ORCHARD, BundleVariant::V3);
    /// Experimental spending-key JoinSplit.
    pub const IRONWOOD_JOINSPLIT: Self = Self::new(BundleType::IRONWOOD, BundleVariant::V3);

    /// Whether this bundle requires explicit recovery support.
    pub const fn is_recovery(self) -> bool {
        matches!(
            self,
            Self::SAPLING_RECOVERY | Self::ORCHARD_RECOVERY | Self::IRONWOOD_JOINSPLIT
        )
    }

    /// Transaction fee, variant 0.
    pub const FEE: Self = Self::v0(BundleType::FEE);
    /// ZIP 233 NSM field, variant 0.
    pub const NSM: Self = Self::v0(BundleType::NSM);

    /// Constructs a bundle identifier.
    pub const fn new(bundle_type: BundleType, variant: BundleVariant) -> Self {
        Self {
            bundle_type,
            variant,
        }
    }

    const fn v0(bundle_type: BundleType) -> Self {
        Self::new(bundle_type, BundleVariant::V0)
    }

    /// Returns which maps of a v7 transaction may contain an entry for this pair, or
    /// `None` if the pair is not registered for v7.
    ///
    /// Registration alone does not activate a pair: full validators separately check
    /// that it is active in the consensus epoch of the block.
    pub fn registration(self) -> Option<Registration> {
        const ALL: Registration = Registration {
            value_pool_delta: true,
            effecting: true,
            authorizing: true,
        };
        const DELTA_ONLY: Registration = Registration {
            value_pool_delta: true,
            effecting: false,
            authorizing: false,
        };
        match self {
            Self::TRANSPARENT
            | Self::SAPLING
            | Self::ORCHARD
            | Self::IRONWOOD
            | Self::IRONWOOD_OPAQUE_PAYLOADS
            | Self::SAPLING_RECOVERY
            | Self::ORCHARD_RECOVERY
            | Self::IRONWOOD_JOINSPLIT => Some(ALL),
            Self::COINBASE => Some(Registration {
                authorizing: false,
                ..ALL
            }),
            Self::FEE | Self::NSM => Some(DELTA_ONLY),
            _ => None,
        }
    }

    /// Returns whether this pair may appear in a v7 transaction of the consensus
    /// branch `branch`, if it is registered.
    ///
    /// Every variant 0 pair is active wherever v7 transactions are valid.
    /// [`BundleId::IRONWOOD_OPAQUE_PAYLOADS`] is active from NU9.
    /// Recovery has no branch-only activation. A node also needs explicit
    /// Regtest activation and must check the candidate height independently.
    pub fn is_active_in(self, branch: BranchId) -> bool {
        match self {
            Self::TRANSPARENT
            | Self::COINBASE
            | Self::SAPLING
            | Self::ORCHARD
            | Self::IRONWOOD
            | Self::FEE
            | Self::NSM => return true,
            Self::IRONWOOD_OPAQUE_PAYLOADS => (),
            _ => return false,
        }
        // Each new branch decides whether it keeps the opaque payload variant.
        match branch {
            BranchId::Sprout
            | BranchId::Overwinter
            | BranchId::Sapling
            | BranchId::Blossom
            | BranchId::Heartwood
            | BranchId::Canopy
            | BranchId::Nu5
            | BranchId::Nu6
            | BranchId::Nu6_1
            | BranchId::Nu6_2
            | BranchId::Nu6_3
            | BranchId::Nu7
            | BranchId::Nu8 => false,
            BranchId::Nu9 => true,
        }
    }

    // Only registered combinations have a wire encoding. A JoinSplit with
    // opaque outputs would need its own encoding and authorization rules.
    fn ironwood_format(self) -> Option<IronwoodFormat> {
        let (spending, opaque_payloads) = match self {
            Self::IRONWOOD => (IronwoodSpending::Standard, false),
            Self::IRONWOOD_OPAQUE_PAYLOADS => (IronwoodSpending::Standard, true),
            Self::IRONWOOD_JOINSPLIT => (IronwoodSpending::JoinSplit, false),
            _ => return None,
        };
        Some(IronwoodFormat {
            spending,
            opaque_payloads,
        })
    }

    pub(in crate::transaction) fn has_opaque_payloads(self) -> bool {
        self.ironwood_format()
            .is_some_and(|format| format.opaque_payloads)
    }

    // A JoinSplit admits only recovery sources, regardless of output format.
    pub(in crate::transaction) fn source_ids(self) -> (Self, Self) {
        match self.ironwood_format().map(|format| format.spending) {
            Some(IronwoodSpending::JoinSplit) => (Self::SAPLING_RECOVERY, Self::ORCHARD_RECOVERY),
            Some(IronwoodSpending::Standard) | None => (Self::SAPLING, Self::ORCHARD),
        }
    }

    /// Returns the identifier of an Ironwood bundle: [`BundleId::IRONWOOD_OPAQUE_PAYLOADS`] if
    /// it carries opaque payloads, and [`BundleId::IRONWOOD`] otherwise.
    pub fn of_ironwood_bundle<A: orchard::bundle::Authorization, V>(
        bundle: &orchard::Bundle<A, V>,
    ) -> Self {
        if bundle.opaque_payloads().is_some() {
            Self::IRONWOOD_OPAQUE_PAYLOADS
        } else {
            Self::IRONWOOD
        }
    }
}

impl fmt::Display for BundleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({}, {})", self.bundle_type.0, self.variant.0)
    }
}

/// The maps of a v7 transaction in which a registered bundle may have an entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Registration {
    /// Whether the bundle may have an entry in `mValuePoolDeltas`.
    pub value_pool_delta: bool,
    /// Whether the bundle may have an entry in `mEffectBundles`.
    pub effecting: bool,
    /// Whether the bundle may have an entry in `mAuthBundles`.
    pub authorizing: bool,
}

#[cfg(test)]
mod tests {
    use super::{BundleId, BundleType, BundleVariant};

    #[test]
    fn registry_matches_zip_248() {
        // (type, delta, effect, auth), from the v7 Transaction Bundle Type Registry.
        let expected = [
            (0, true, true, true),
            (1, true, true, false),
            (2, true, true, true),
            (3, true, true, true),
            (4, true, true, true),
            (5, true, false, false),
            (6, true, false, false),
        ];
        for (id, delta, effect, auth) in expected {
            let reg = BundleId::new(BundleType::new(id), BundleVariant::V0)
                .registration()
                .expect("registered");
            assert_eq!(
                (reg.value_pool_delta, reg.effecting, reg.authorizing),
                (delta, effect, auth),
                "bundle type {id}"
            );
        }
        assert_eq!(
            BundleId::new(BundleType::new(7), BundleVariant::V0).registration(),
            None
        );
        assert_eq!(
            BundleId::new(BundleType::SAPLING, BundleVariant::new(1)).registration(),
            None
        );
    }

    #[test]
    fn ironwood_payloads_do_not_select_the_source_pools() {
        let ordinary = (BundleId::SAPLING, BundleId::ORCHARD);
        let recovery = (BundleId::SAPLING_RECOVERY, BundleId::ORCHARD_RECOVERY);
        for (id, opaque, sources) in [
            (BundleId::IRONWOOD, false, ordinary),
            (BundleId::IRONWOOD_OPAQUE_PAYLOADS, true, ordinary),
            (BundleId::IRONWOOD_JOINSPLIT, false, recovery),
        ] {
            assert_eq!(id.has_opaque_payloads(), opaque);
            assert_eq!(id.source_ids(), sources);
        }
        let unknown = BundleId::new(BundleType::IRONWOOD, BundleVariant::new(4));
        assert_eq!(unknown.ironwood_format(), None);
        assert_eq!(unknown.registration(), None);
    }

    /// The Ironwood opaque payload variant is registered in every map, like variant 0.
    #[test]
    fn ironwood_variant_registration() {
        assert_eq!(
            BundleId::IRONWOOD_OPAQUE_PAYLOADS,
            BundleId::new(BundleType::IRONWOOD, BundleVariant::V2)
        );
        assert_eq!(
            BundleId::IRONWOOD_OPAQUE_PAYLOADS.registration(),
            BundleId::IRONWOOD.registration()
        );
        for unregistered in [1, 4] {
            assert_eq!(
                BundleId::new(BundleType::IRONWOOD, BundleVariant::new(unregistered))
                    .registration(),
                None,
                "Ironwood variant {unregistered}"
            );
        }
    }

    #[test]
    fn ironwood_opaque_payloads_are_active_from_nu9() {
        use zcash_protocol::consensus::BranchId;

        assert!(!BundleId::IRONWOOD_OPAQUE_PAYLOADS.is_active_in(BranchId::Nu8));
        assert!(BundleId::IRONWOOD_OPAQUE_PAYLOADS.is_active_in(BranchId::Nu9));
        assert!(BundleId::IRONWOOD.is_active_in(BranchId::Nu8));
        assert!(BundleId::IRONWOOD.is_active_in(BranchId::Nu9));
    }
}
