//! Deliberate mistakes for checking the sensitivity of the comparison suite.
//! Input generation and the reference rules never depend on this module.
mod digests;
mod rules;
use crate::reference::{Kind, Transaction, decode::Malformed, fees};

macro_rules! mutations {
    ($($(#[$doc:meta])* $mutation:ident = $name:literal,)+) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
        pub enum RuleMutation {
            $($(#[$doc])* $mutation,)+
        }

        impl RuleMutation {
            pub const ALL: &[Self] = &[$(Self::$mutation),+];

            pub fn name(self) -> &'static str {
                match self {
                    $(Self::$mutation => $name,)+
                }
            }
        }
    };
}

mutations! {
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
    /// The signature of a transparent input does not say which input it is for.
    SignatureOmitsPosition = "signature_omits_position",
    /// Inputs that share an authorization sign as if each had its own.
    SharedSignsAlone = "shared_signs_alone",
    /// Legacy and PQ inputs round up to whole actions apart.
    FeeRoundsEachPool = "fee_rounds_each_pool",
}

/// The test or fuzzer chooses one mistake explicitly at the start of a run.
impl RuleMutation {
    pub fn from_environment() -> Option<Self> {
        let name = std::env::var("PQ_MODEL_PLANT")
            .ok()
            .filter(|s| !s.is_empty())?;
        Some(
            *Self::ALL
                .iter()
                .find(|item| item.name() == name)
                .unwrap_or_else(|| panic!("unknown PQ_MODEL_PLANT {name:?}")),
        )
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Evaluation(pub(crate) Option<RuleMutation>);

impl Evaluation {
    pub(crate) fn decode(self, bytes: &[u8]) -> Result<Transaction, Malformed> {
        if self.0 == Some(RuleMutation::AnyOddTag) {
            return Transaction::decode_with_tags(bytes, |tag| match tag {
                3 => Ok(true),
                odd if odd % 2 == 1 => Ok(false),
                _ => Err(Malformed::Tag),
            });
        }
        Transaction::decode(bytes)
    }

    pub(crate) fn minimum_fee(self, tx: &Transaction) -> u64 {
        let fee = tx.minimum_fee();
        if self.0 != Some(RuleMutation::FeeRoundsEachPool) || tx.kind() != Kind::Payment {
            return fee;
        }
        let Some(bundle) = &tx.transparent else {
            return fee;
        };
        let (legacy, pq, outputs) = bundle.fee_weights();
        let separate = (legacy.div_ceil(800) + pq.div_ceil(800)).max(outputs);
        fee + fees::PER_ACTION * (separate - bundle.actions()) as u64
    }
}

#[cfg(test)]
mod wallet_tests;
