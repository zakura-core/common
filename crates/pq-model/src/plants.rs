//! Planted bugs: mistakes in the model, never in the code under test. FROZEN.
//!
//! With one of them on, the checks must report a disagreement. That shows that they would
//! also report it if production made the mistake. Several are bugs that this code has had.

use std::cell::Cell;

macro_rules! plants {
    ($($(#[$doc:meta])* $plant:ident = $name:literal,)+) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
        pub enum Plant {
            $($(#[$doc])* $plant,)+
        }

        impl Plant {
            pub const ALL: &[Self] = &[$(Self::$plant),+];

            pub fn name(self) -> &'static str {
                match self {
                    $(Self::$plant => $name,)+
                }
            }
        }
    };
}

plants! {
    /// A payment may spend notes of the closed Orchard pool, which no proof of it covers.
    PaymentSpendsOrchard = "payment_spends_orchard",
    /// The coins need not be worth what the transaction says that they add. Production
    /// once left this to its caller, which made money from nothing.
    UnfundedDelta = "unfunded_delta",
    /// A statement may come with a proof of no bytes.
    EmptyProof = "empty_proof",
    /// A nullifier may repeat in another JoinSplit of the transaction.
    NullifiersPerJoinSplit = "nullifiers_per_joinsplit",
    /// A nullifier of one pool may not appear in another.
    OneNullifierSet = "one_nullifier_set",
    /// A nullifier need not be the encoding of a field element.
    AnyNullifier = "any_nullifier",
    ExpiryPlusOne = "expiry_plus_one",
    /// The branch before NU9 has these bundles too.
    AnyBranch = "any_branch",
    /// Every odd tag byte that is not a key switch's marks a payment.
    AnyOddTag = "any_odd_tag",
    /// A key switch may have a transparent bundle.
    SwitchTakesCoins = "switch_takes_coins",
    /// JoinSplits of a key switch and of a payment may appear together.
    MixedShapes = "mixed_shapes",
    WithdrawalWithoutFee = "withdrawal_without_fee",
    /// A withdrawal may pay a legacy output beside its PQ one.
    WithdrawalPaysLegacyToo = "withdrawal_pays_legacy_too",
    /// An Orchard spend may put value into the closed pool.
    NegativeOrchard = "negative_orchard",
    /// A delta that no bundle explains is ignored.
    ExtraDelta = "extra_delta",
    /// Inputs that share an authorization may each have a script.
    LaterSharedScript = "later_shared_script",
    IdDropsMemos = "id_drops_memos",
    IdIgnoresPayloadOrder = "id_ignores_payload_order",
    AuthDropsAnchor = "auth_drops_anchor",
    AuthDropsApproval = "auth_drops_approval",
    /// The proofs do not cover the coins that the transaction spends.
    SighashDropsCoins = "sighash_drops_coins",
    /// The digest that the proofs cover names variant 0 of the bundle.
    SighashNamesOldBundle = "sighash_names_old_bundle",
    /// Legacy and PQ inputs round up to whole actions apart.
    FeeRoundsEachPool = "fee_rounds_each_pool",
}

/// The variable that turns one on for a whole process.
pub const VARIABLE: &str = "PQ_MODEL_PLANT";

thread_local! {
    static ACTIVE: Cell<Option<Plant>> = Cell::new(from_environment());
}

/// An unknown name stops the process, so that a typing mistake cannot pass for a run in
/// which the bug was not found.
fn from_environment() -> Option<Plant> {
    let name = std::env::var(VARIABLE)
        .ok()
        .filter(|name| !name.is_empty())?;
    let plant = Plant::ALL.iter().find(|plant| plant.name() == name);
    Some(*plant.unwrap_or_else(|| panic!("unknown {VARIABLE} {name:?}")))
}

pub(crate) fn planted(plant: Plant) -> bool {
    ACTIVE.get() == Some(plant)
}

/// Runs `check` on this thread with `plant` on.
pub fn with<T>(plant: Plant, check: impl FnOnce() -> T) -> T {
    struct Restore(Option<Plant>);
    impl Drop for Restore {
        fn drop(&mut self) {
            ACTIVE.set(self.0);
        }
    }
    let _restore = Restore(ACTIVE.replace(Some(plant)));
    check()
}
