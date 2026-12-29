//! Deliberate mistakes in the chain's rules or in a proof's, which the histories must catch.
//! A run asks for at most one, and says so: nothing here is on by itself.

macro_rules! mutations {
    ($($(#[$doc:meta])* $mutation:ident = $name:literal,)+) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
        pub enum HistoryMutation {
            $($(#[$doc])* $mutation,)+
        }

        impl HistoryMutation {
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
    /// A nullifier is compared only with others of its transaction.
    RespentAcrossTransactions = "respent_across_transactions",
    /// A withdrawal or a key switch does not record the nullifiers of its closed pool.
    ClosedSpendsUnrecorded = "closed_spends_unrecorded",
    /// Any root is an anchor.
    AnyAnchor = "any_anchor",
    /// A spent coin can be spent again.
    CoinsStay = "coins_stay",
    /// The roots of removed blocks are still anchors.
    AnchorsSurviveReorg = "anchors_survive_reorg",
    /// The notes that removed blocks spent stay spent.
    NullifiersSurviveReorg = "nullifiers_survive_reorg",
    /// A proof holds in another transaction with the same notes.
    ProofsOmitDigest = "proofs_omit_digest",
    /// A payment proof does not compare its spending key with the inputs' addresses.
    AnySpendingKey = "any_spending_key",
    /// A payment proof does not check its signature.
    AnySignature = "any_signature",
    /// A payment proof does not compare its inputs with those that were signed.
    SignatureCoversAnyInput = "signature_covers_any_input",
    /// A key switch may move the notes of keys that its owner did not approve.
    SwitchMovesOtherKeys = "switch_moves_other_keys",
    /// A proof does not compare its balance with its notes.
    UnprovedBalance = "unproved_balance",
    /// An input with value need not be in the tree.
    InputsAnywhere = "inputs_anywhere",
    /// An output need not take the nullifier of its input as its `rho`.
    OutputsAnyRho = "outputs_any_rho",
}

/// The mistake of a run, or none.
#[derive(Clone, Copy, Debug, Default)]
pub struct Mistake(pub Option<HistoryMutation>);

impl Mistake {
    pub(super) fn is(self, mutation: HistoryMutation) -> bool {
        self.0 == Some(mutation)
    }
}
