//! Hooks for building Ironwood bundles of the v7 delivery variant.
//!
//! A bundle of the delivery variant carries one opaque entry per action
//! ([`DeliveryEntry`]), every entry of the bundle with the same length
//! ([`DeliveryLen`]). [`Builder::enable_delivery`](super::Builder::enable_delivery)
//! makes the builder ask a [`DeliveryScheme`] for each action's entry while it encrypts
//! that action's output note. The scheme declares the length of its entries up front
//! ([`DeliveryScheme::entry_len`]), so that the fee can count them before the bundle is
//! built, and the builder refuses an entry of another length
//! ([`BuildError::DeliveryEntryLength`](super::BuildError::DeliveryEntryLength)).
//!
//! The builder calls the scheme once for every action, in action order: for each output
//! the caller requested ([`OutputRole::Requested`], numbered as
//! [`BundleMetadata::output_action_index`](super::BundleMetadata::output_action_index)
//! numbers them) and for each output the builder adds itself
//! ([`OutputRole::NonPayment`]: padding, and the zero-valued outputs paired with spends).
//! The scheme decides what every non-payment entry contains: consensus requires one entry
//! per action, and an observer must not be able to tell payment entries from the others.
//!
//! # Hybrid encryption
//!
//! Besides the entry, a scheme may contribute a 32-byte secret ([`HybridContribution`])
//! and a public context ([`HybridContext`]) for an output, such as a shared secret it
//! sends to the recipient in the entry and the scheme's name. The builder then encrypts
//! the note under keys it derives itself from the native note key, the secret, the
//! entry, the context and the output's ephemeral key and note commitment (see
//! [`crate::note_encryption`](crate::note_encryption#hybrid-encryption) for the derivation): the recipient needs the
//! secret as well as its incoming viewing key to decrypt the note
//! ([`try_hybrid_note_decryption`]), and the sender's outgoing viewing key still
//! recovers it ([`try_hybrid_output_recovery`]). A scheme never sees or chooses a key,
//! and each derived key is unique to its output even when the scheme contributes the
//! same secret, entry and context to every output.
//!
//! An output without a contribution is encrypted as normal note encryption encrypts
//! it. A contribution for a [`NonPayment`](OutputRole::NonPayment) output is used like
//! any other: a padding output's zero-valued note is encrypted under the hybrid keys to
//! its random address, whose keys nobody holds, so it stays as unreadable as before. An
//! output whose ciphertext the builder randomizes
//! ([`DeliveryContext::ciphertext_randomized`]) ignores a contribution: there is no note
//! to protect.
//!
//! # Finding notes
//!
//! Compact (light-client) trial decryption cannot find a hybrid note: it decrypts the
//! compact ciphertext under the native note key, and compact blocks carry no delivery
//! data. A light client finds such a note only from full transactions. Recovery with
//! the outgoing viewing key alone (such as
//! `zcash_note_encryption::try_output_recovery_with_ovk`) fails for a hybrid note; use
//! [`try_hybrid_output_recovery`].
//!
//! [`try_hybrid_note_decryption`]: crate::note_encryption::try_hybrid_note_decryption
//! [`try_hybrid_output_recovery`]: crate::note_encryption::try_hybrid_output_recovery

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use rand::Rng;
use zcash_note_encryption::EphemeralKeyBytes;

use crate::{
    Address,
    bundle::delivery::{DeliveryEntry, DeliveryError, DeliveryLen},
    note::ExtractedNoteCommitment,
    note_encryption::{HybridContext, HybridContribution},
};

/// What an action's output is to the caller of the builder.
///
/// Every output the caller added is [`Requested`](Self::Requested), whether it was added
/// with [`Builder::add_output`](super::Builder::add_output) or as change with
/// [`Builder::add_change_output`](super::Builder::add_change_output), and whether or not
/// the bundle disables cross-address transfers. In a bundle that disables them, a change
/// output shares its action with a zero-valued spend the builder makes, and is still
/// `Requested`. Every output the builder makes itself is
/// [`NonPayment`](Self::NonPayment): the output of a padding action, and, in a bundle
/// that disables cross-address transfers, the zero-valued output paired with each spend
/// the caller added.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutputRole {
    /// The output the caller requested as its `index`-th output: plain outputs in the
    /// order they were added, then change outputs in the order they were added, as
    /// [`BundleMetadata::output_action_index`](super::BundleMetadata::output_action_index)
    /// numbers them.
    Requested {
        /// The output's number among the requested outputs.
        index: usize,
    },
    /// An output the builder added: a padding action's output, or the zero-valued output
    /// paired with a spend in a bundle that disables cross-address transfers.
    NonPayment,
}

/// What a [`DeliveryScheme`] sees of the output it makes an entry for. It is all public
/// once the bundle is, except the recipient.
#[derive(Debug)]
#[non_exhaustive]
pub struct DeliveryContext<'a> {
    /// What the output is to the caller.
    pub role: OutputRole,
    /// The output's ephemeral key, as published in the action.
    pub ephemeral_key: &'a EphemeralKeyBytes,
    /// The output's note commitment, as published in the action.
    pub cmx: &'a ExtractedNoteCommitment,
    /// The output note's recipient.
    pub recipient: &'a Address,
    /// Whether the builder publishes random bytes in place of `encCiphertext`, as it does
    /// for the zero-valued [`NonPayment`](OutputRole::NonPayment) output paired with an
    /// external-scope spend in a bundle that disables cross-address transfers. Such an
    /// output has no outgoing viewing key, and a contribution for it is ignored.
    pub ciphertext_randomized: bool,
    /// Whether the output has an outgoing viewing key, with which its sender can recover
    /// it. Without one, `outCiphertext` is random.
    pub has_ovk: bool,
}

/// What a [`DeliveryScheme`] returns for one output: its delivery entry, and optionally
/// a secret and context that the builder binds into the output's note encryption.
#[derive(Debug)]
pub struct DeliveryOutput {
    entry: DeliveryEntry,
    contribution: Option<(HybridContribution, HybridContext)>,
}

impl DeliveryOutput {
    /// Delivery data alone: the note is encrypted as normal note encryption encrypts it.
    pub fn entry_only(entry: DeliveryEntry) -> Self {
        Self {
            entry,
            contribution: None,
        }
    }

    /// Delivery data with a secret and context that the note's encryption keys bind (see
    /// the [module documentation](self)). The recipient needs `contribution` to decrypt
    /// the note.
    pub fn hybrid(
        entry: DeliveryEntry,
        contribution: HybridContribution,
        context: HybridContext,
    ) -> Self {
        Self {
            entry,
            contribution: Some((contribution, context)),
        }
    }

    /// Returns the action's delivery entry, which must have the scheme's
    /// [`entry_len`](DeliveryScheme::entry_len).
    pub fn entry(&self) -> &DeliveryEntry {
        &self.entry
    }

    /// Returns the secret and context bound into the note's encryption, if any.
    pub fn contribution(&self) -> Option<(&HybridContribution, &HybridContext)> {
        self.contribution
            .as_ref()
            .map(|(contribution, context)| (contribution, context))
    }

    pub(crate) fn into_entry(self) -> DeliveryEntry {
        self.entry
    }
}

/// A failure of a [`DeliveryScheme`], which stops the build.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DeliverySchemeError {
    /// The scheme could not make a valid delivery entry, such as an empty one.
    InvalidEntry(DeliveryError),
    /// The scheme failed for a reason of its own, which the description gives.
    Failed(String),
}

impl DeliverySchemeError {
    /// An error with a description of what failed.
    pub fn new(description: impl Into<String>) -> Self {
        Self::Failed(description.into())
    }
}

impl From<DeliveryError> for DeliverySchemeError {
    fn from(e: DeliveryError) -> Self {
        Self::InvalidEntry(e)
    }
}

impl fmt::Display for DeliverySchemeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidEntry(e) => write!(f, "invalid delivery entry: {e}"),
            Self::Failed(description) => f.write_str(description),
        }
    }
}

impl core::error::Error for DeliverySchemeError {}

/// Produces each action's delivery data, and optionally a secret its note encryption
/// binds, while a [`Builder`](super::Builder) builds an Ironwood bundle of the delivery
/// variant.
///
/// See the [module documentation](self) for when it is called and how to use it safely.
///
/// A scheme is `Send + Sync`, so that a [`Builder`](super::Builder) holding one stays
/// `Send + Sync`.
pub trait DeliveryScheme: fmt::Debug + Send + Sync {
    /// Returns the length of every entry the scheme makes.
    ///
    /// Every entry of a bundle has this length, and the fee of the transaction depends
    /// on it, so it is fixed before the bundle is built.
    fn entry_len(&self) -> DeliveryLen;

    /// Returns the delivery data for the output `ctx` describes, and any secret and
    /// context its note encryption binds.
    ///
    /// `rng` is the builder's random number generator.
    fn deliver(
        &mut self,
        ctx: &DeliveryContext<'_>,
        rng: &mut dyn Rng,
    ) -> Result<DeliveryOutput, DeliverySchemeError>;
}

/// The delivery entry [`FixedEntries`] gives each non-payment action.
///
/// Only [`Random`](Self::Random) entries can look like payment entries. With
/// [`Fixed`](Self::Fixed) filler, anyone who sees the bundle can tell which actions pay
/// a requested output unless every requested output gets the filler's bytes too.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum NonPaymentEntry {
    /// The same bytes for every non-payment action. Payment actions are distinguishable
    /// unless their entries are these bytes too.
    Fixed(DeliveryEntry),
    /// Fresh random bytes of the scheme's entry length for each non-payment action.
    Random,
}

/// A [`DeliveryScheme`] that gives each requested output a caller-supplied entry and each
/// non-payment action the caller's chosen filler, leaving note encryption unchanged.
///
/// # Privacy
///
/// The entries are public. Every entry has the same length, but filler that differs in
/// content from the requested entries tells anyone who sees the bundle which actions are
/// payments. Choose [`NonPaymentEntry::Random`] filler, and requested entries that look
/// random, to keep them indistinguishable.
#[derive(Clone, Debug)]
pub struct FixedEntries {
    entry_len: DeliveryLen,
    requested: Vec<DeliveryEntry>,
    non_payment: NonPaymentEntry,
}

impl FixedEntries {
    /// Gives the `n`-th requested output `requested[n]`, and every non-payment action
    /// `non_payment`; every entry is `entry_len` bytes long.
    ///
    /// Returns [`DeliveryError::LengthMismatch`] for the first requested entry, or fixed
    /// filler, of another length. Building fails if an output is requested beyond the
    /// end of `requested`.
    pub fn new(
        entry_len: DeliveryLen,
        requested: Vec<DeliveryEntry>,
        non_payment: NonPaymentEntry,
    ) -> Result<Self, DeliveryError> {
        let filler = match &non_payment {
            NonPaymentEntry::Fixed(entry) => Some(entry),
            NonPaymentEntry::Random => None,
        };
        if let Some(found) = requested
            .iter()
            .chain(filler)
            .map(DeliveryEntry::entry_len)
            .find(|found| *found != entry_len)
        {
            return Err(DeliveryError::LengthMismatch {
                expected: entry_len,
                found,
            });
        }
        Ok(Self {
            entry_len,
            requested,
            non_payment,
        })
    }
}

impl DeliveryScheme for FixedEntries {
    fn entry_len(&self) -> DeliveryLen {
        self.entry_len
    }

    fn deliver(
        &mut self,
        ctx: &DeliveryContext<'_>,
        rng: &mut dyn Rng,
    ) -> Result<DeliveryOutput, DeliverySchemeError> {
        let entry = match ctx.role {
            OutputRole::Requested { index } => {
                self.requested.get(index).cloned().ok_or_else(|| {
                    DeliverySchemeError::new(alloc::format!(
                        "no delivery data was supplied for requested output {index}"
                    ))
                })?
            }
            OutputRole::NonPayment => match &self.non_payment {
                NonPaymentEntry::Fixed(entry) => entry.clone(),
                NonPaymentEntry::Random => {
                    let mut bytes = alloc::vec![0; self.entry_len.get()];
                    rng.fill_bytes(&mut bytes);
                    DeliveryEntry::from_bytes(bytes)?
                }
            },
        };
        Ok(DeliveryOutput::entry_only(entry))
    }
}

#[cfg(all(test, feature = "prover", feature = "test-dependencies"))]
mod tests {
    use alloc::{boxed::Box, vec, vec::Vec};
    use core::sync::atomic::{AtomicUsize, Ordering};

    use rand::{SeedableRng, rngs::StdRng};
    use zcash_note_encryption::{
        EphemeralKeyBytes, try_note_decryption, try_output_recovery_with_ovk,
    };

    use super::{
        DeliveryContext, DeliveryOutput, DeliveryScheme, DeliverySchemeError, FixedEntries,
        NonPaymentEntry, OutputRole,
    };
    use crate::{
        Address,
        builder::{BuildError, Builder, BundleMetadata, BundleType, UnauthorizedBundle},
        bundle::{
            BundleVersion, Flags,
            delivery::{DeliveryEntry, DeliveryError, DeliveryLen},
        },
        keys::{FullViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
        note_encryption::{
            HybridContext, HybridContribution, IronwoodDomain, hybrid, try_hybrid_note_decryption,
            try_hybrid_output_recovery,
        },
        tree::Anchor,
        value::NoteValue,
    };

    /// The length of a [`role_entry`]: its tag, the requested output's index, and whether
    /// the ciphertext is randomized.
    const ROLE_ENTRY_LEN: usize = 3;
    /// The first byte of a [`role_entry`] for a requested output.
    const REQUESTED_TAG: u8 = 1;
    /// The first byte of a [`role_entry`] for a non-payment action.
    const NON_PAYMENT_TAG: u8 = 0;
    /// The fill byte of a [`same_entry`].
    const SAME_ENTRY_FILL: u8 = 0x5a;
    /// The secret every contributing test scheme contributes, to every output.
    const CONTRIBUTION: [u8; 32] = [0x33; 32];
    /// The context of every contributing test scheme.
    const CONTEXT: &[u8] = b"builder test scheme";
    /// The value of each note the tests spend.
    const SPENT_VALUE: u64 = 10_000;
    /// The value of each output the tests request.
    const PAID_VALUE: u64 = 5_000;
    /// The number of outputs [`outputs`] requests.
    const REQUESTED_OUTPUTS: u8 = 3;

    /// Delivery data recording the role and ciphertext randomization the scheme saw.
    fn role_entry(ctx: &DeliveryContext<'_>) -> DeliveryEntry {
        let (tag, index) = match ctx.role {
            OutputRole::Requested { index } => (REQUESTED_TAG, index),
            OutputRole::NonPayment => (NON_PAYMENT_TAG, 0),
        };
        DeliveryEntry::from_bytes(vec![
            tag,
            u8::try_from(index).unwrap(),
            u8::from(ctx.ciphertext_randomized),
        ])
        .unwrap()
    }

    /// The same delivery data for every output.
    fn same_entry(_: &DeliveryContext<'_>) -> DeliveryEntry {
        DeliveryEntry::from_bytes(vec![SAME_ENTRY_FILL; ROLE_ENTRY_LEN]).unwrap()
    }

    /// The role and ciphertext randomization a [`role_entry`] records.
    fn seen(bytes: &[u8]) -> (OutputRole, bool) {
        let role = match bytes[0] {
            REQUESTED_TAG => OutputRole::Requested {
                index: usize::from(bytes[1]),
            },
            _ => OutputRole::NonPayment,
        };
        (role, bytes[2] == 1)
    }

    fn contribution() -> HybridContribution {
        HybridContribution::from_bytes(CONTRIBUTION)
    }

    fn context() -> HybridContext {
        HybridContext::new(CONTEXT.to_vec()).unwrap()
    }

    /// A scheme that makes each entry with `entry` and, if `contributes`, contributes
    /// [`CONTRIBUTION`] and [`CONTEXT`] to every output.
    #[derive(Debug)]
    struct TestScheme {
        entry: fn(&DeliveryContext<'_>) -> DeliveryEntry,
        contributes: bool,
    }

    impl DeliveryScheme for TestScheme {
        fn entry_len(&self) -> DeliveryLen {
            DeliveryLen::new(ROLE_ENTRY_LEN).unwrap()
        }

        fn deliver(
            &mut self,
            ctx: &DeliveryContext<'_>,
            _: &mut dyn rand::Rng,
        ) -> Result<DeliveryOutput, DeliverySchemeError> {
            let entry = (self.entry)(ctx);
            Ok(if self.contributes {
                DeliveryOutput::hybrid(entry, contribution(), context())
            } else {
                DeliveryOutput::entry_only(entry)
            })
        }
    }

    fn rng() -> StdRng {
        StdRng::from_seed([7; 32])
    }

    fn fvk(seed: u8) -> FullViewingKey {
        FullViewingKey::from(&SpendingKey::from_bytes([seed; 32]).unwrap())
    }

    fn ironwood_builder(flags: Flags, anchor: Anchor) -> Builder {
        Builder::new(
            BundleType::DEFAULT,
            BundleVersion::ironwood_v3(),
            flags,
            anchor,
        )
        .unwrap()
    }

    /// The sender of [`outputs`].
    const SENDER: u8 = 1;

    /// The recipient of the `index`-th output of [`outputs`].
    fn recipient(index: usize) -> FullViewingKey {
        fvk(SENDER + 1 + u8::try_from(index).unwrap())
    }

    /// An Ironwood builder with [`REQUESTED_OUTPUTS`] outputs from [`SENDER`], each to its
    /// own [`recipient`], and no spends.
    fn outputs() -> Builder {
        let version = BundleVersion::ironwood_v3();
        let mut builder = ironwood_builder(version.default_flags(), Anchor::empty_tree());
        let sender = fvk(SENDER);
        for index in 0..usize::from(REQUESTED_OUTPUTS) {
            builder
                .add_output(
                    Some(sender.to_ovk(Scope::External)),
                    recipient(index).address(
                        crate::keys::Diversifier::from_bytes(Default::default()),
                        Scope::External,
                    ),
                    NoteValue::from_raw(PAID_VALUE),
                    [0; 512],
                )
                .unwrap();
        }
        builder
    }

    fn build_with(
        mut builder: Builder,
        scheme: TestScheme,
    ) -> Result<(UnauthorizedBundle<i64>, BundleMetadata), BuildError> {
        builder.enable_delivery(Box::new(scheme)).unwrap();
        builder.build::<i64>(rng()).map(Option::unwrap)
    }

    /// A scheme that contributes the same entry, secret and context to every output
    /// still gets a distinct note key and outgoing cipher key for every output, and no
    /// note key equals an outgoing cipher key: each key encrypts one plaintext.
    #[test]
    fn same_contribution_never_shares_a_key() {
        let (bundle, meta) = build_with(
            outputs(),
            TestScheme {
                entry: same_entry,
                contributes: true,
            },
        )
        .unwrap();
        let delivery = bundle.delivery().unwrap();
        let ovk = fvk(SENDER).to_ovk(Scope::External);

        let mut keys = Vec::new();
        for index in 0..usize::from(REQUESTED_OUTPUTS) {
            let position = meta.output_action_index(index).unwrap();
            let action = &bundle.actions()[position];
            let entry = delivery.entry(position).unwrap();
            let ivk = PreparedIncomingViewingKey::new(&recipient(index).to_ivk(Scope::External));
            let binding = hybrid::Binding::new(entry, &context());

            let ephemeral_key = EphemeralKeyBytes(action.encrypted_note().epk_bytes);
            let note_key = hybrid::note_key(
                &hybrid::recipient_native_key(&ivk, &ephemeral_key).unwrap(),
                &ephemeral_key,
                &contribution(),
                action.cmx(),
                &binding,
            );
            // The recipient opens the note under the key this derivation gives.
            assert!(
                try_hybrid_note_decryption(&ivk, action, entry, &contribution(), &context())
                    .is_some()
            );
            let ock = hybrid::ock(
                &hybrid::native_ock(&ovk, action.cv_net(), action.cmx(), &ephemeral_key),
                &binding,
            );
            keys.extend([*note_key.as_bytes(), *ock.as_bytes()]);
        }

        assert_eq!(keys.len(), usize::from(REQUESTED_OUTPUTS) * 2);
        keys.sort_unstable();
        keys.dedup();
        assert_eq!(keys.len(), usize::from(REQUESTED_OUTPUTS) * 2);
    }

    /// An output with a contribution opens only with it, for the recipient, and with the
    /// outgoing viewing key for the sender; an output without one is encrypted as normal
    /// note encryption encrypts it.
    #[test]
    fn contributions_choose_the_encryption() {
        let ovk = fvk(SENDER).to_ovk(Scope::External);
        for contributes in [true, false] {
            let (bundle, meta) = build_with(
                outputs(),
                TestScheme {
                    entry: role_entry,
                    contributes,
                },
            )
            .unwrap();
            let delivery = bundle.delivery().unwrap();
            for index in 0..usize::from(REQUESTED_OUTPUTS) {
                let position = meta.output_action_index(index).unwrap();
                let action = &bundle.actions()[position];
                let entry = delivery.entry(position).unwrap();
                let ivk =
                    PreparedIncomingViewingKey::new(&recipient(index).to_ivk(Scope::External));
                let domain = IronwoodDomain::for_action(action);

                let native = try_note_decryption(&domain, &ivk, action);
                let native_recovery = try_output_recovery_with_ovk(
                    &domain,
                    &ovk,
                    action,
                    action.cv_net(),
                    &action.encrypted_note().out_ciphertext,
                );
                let hybrid =
                    try_hybrid_note_decryption(&ivk, action, entry, &contribution(), &context());
                let hybrid_recovery = try_hybrid_output_recovery(&ovk, action, entry, &context());
                let (opened, recovered) = if contributes {
                    assert!(native.is_none() && native_recovery.is_none());
                    (hybrid, hybrid_recovery)
                } else {
                    assert!(hybrid.is_none() && hybrid_recovery.is_none());
                    (native, native_recovery)
                };
                let (note, address, _) = opened.unwrap();
                assert_eq!(
                    address,
                    recipient(index).address(
                        crate::keys::Diversifier::from_bytes(Default::default()),
                        Scope::External
                    )
                );
                assert_eq!(note.value(), NoteValue::from_raw(PAID_VALUE));
                assert_eq!(recovered.unwrap().0, note);
            }
        }
    }

    /// A contribution for a padding output is used like any other: the zero-valued note
    /// is encrypted under the hybrid keys to the padding address, and its random
    /// `outCiphertext` recovers nothing. (The test gives the padding output an address
    /// whose keys it knows; a real padding address has keys nobody holds.)
    #[test]
    fn padding_outputs_use_a_contribution() {
        use crate::{
            action::Action,
            builder::OutputInfo,
            note::{NoteVersion, Nullifier},
            primitives::redpallas,
            value::{ValueCommitTrapdoor, ValueCommitment, ValueSum},
        };

        let padding_keys = fvk(SENDER + 1);
        let padding = OutputInfo::new(
            None,
            padding_keys.address(
                crate::keys::Diversifier::from_bytes(Default::default()),
                Scope::External,
            ),
            NoteValue::ZERO,
            NoteVersion::V3,
            [0; 512],
        );
        let mut rng = rng();
        let nf_old = Nullifier::dummy(&mut rng);
        let cv_net = ValueCommitment::derive(ValueSum::zero(), ValueCommitTrapdoor::zero());
        let mut scheme = TestScheme {
            entry: role_entry,
            contributes: true,
        };
        let entry_len = scheme.entry_len();
        let (note, cmx, encrypted_note, entry) = padding
            .build(
                &cv_net,
                nf_old,
                &mut rng,
                Some((&mut scheme, entry_len, OutputRole::NonPayment)),
            )
            .unwrap();
        let entry = entry.unwrap();
        assert_eq!(seen(entry.as_bytes()), (OutputRole::NonPayment, false));
        let action = Action::from_parts(
            nf_old,
            redpallas::VerificationKey::dummy(),
            cmx,
            encrypted_note,
            cv_net,
            (),
        )
        .unwrap();

        let ivk = PreparedIncomingViewingKey::new(&padding_keys.to_ivk(Scope::External));
        let (opened, _, _) = try_hybrid_note_decryption(
            &ivk,
            &action,
            entry.as_bytes(),
            &contribution(),
            &context(),
        )
        .unwrap();
        assert_eq!(opened, note);
        assert!(try_note_decryption(&IronwoodDomain::for_action(&action), &ivk, &action).is_none());
        let ovk = padding_keys.to_ovk(Scope::External);
        assert!(try_hybrid_output_recovery(&ovk, &action, entry.as_bytes(), &context()).is_none());
    }

    /// Delivery data attaches to an unsigned bundle that has none, and is refused for one
    /// that already has some, whose hybrid notes are bound to the entries it has.
    #[test]
    fn delivery_data_is_attached_once() {
        use crate::bundle::{BundleError, delivery::DeliveryData};
        use nonempty::NonEmpty;

        let replacement = |num_actions: usize| {
            let entries = (0..num_actions)
                .map(|_| DeliveryEntry::from_bytes(vec![SAME_ENTRY_FILL; ROLE_ENTRY_LEN]).unwrap())
                .collect();
            DeliveryData::from_entries(NonEmpty::from_vec(entries).unwrap()).unwrap()
        };

        let (plain, _) = outputs().build::<i64>(rng()).unwrap().unwrap();
        let data = replacement(plain.actions().len());
        let attached = plain.with_delivery(data.clone()).unwrap();
        assert_eq!(attached.delivery(), Some(&data));
        assert_eq!(
            attached.with_delivery(data.clone()).err(),
            Some(BundleError::DeliveryAlreadySet)
        );

        let (hybrid, _) = build_with(
            outputs(),
            TestScheme {
                entry: role_entry,
                contributes: true,
            },
        )
        .unwrap();
        let built = hybrid.delivery().unwrap().clone();
        let data = replacement(hybrid.actions().len());
        assert_ne!(built, data);
        assert_eq!(
            hybrid.with_delivery(data).err(),
            Some(BundleError::DeliveryAlreadySet)
        );
    }

    /// With more spends than requested outputs, the requested outputs, change included,
    /// keep their numbers and every other action is non-payment.
    #[test]
    fn roles_with_more_spends_than_outputs_and_change() {
        let version = BundleVersion::ironwood_v3();
        let owner = fvk(1);
        let (_, notes, anchor) = crate::builder::testing::shared_anchor_notes(
            SpendingKey::from_bytes([1; 32]).unwrap(),
            &[NoteValue::from_raw(SPENT_VALUE); 3],
            version.note_version(),
            [9; 32],
        );
        let mut builder = ironwood_builder(version.default_flags(), anchor);
        for (note, path) in notes {
            builder.add_spend(owner.clone(), note, path).unwrap();
        }
        builder
            .add_output(
                None,
                fvk(2).address(
                    crate::keys::Diversifier::from_bytes(Default::default()),
                    Scope::External,
                ),
                NoteValue::from_raw(PAID_VALUE),
                [0; 512],
            )
            .unwrap();
        builder
            .add_change_output(
                owner.clone(),
                None,
                owner.address(
                    crate::keys::Diversifier::from_bytes(Default::default()),
                    Scope::Internal,
                ),
                NoteValue::from_raw(PAID_VALUE),
                [0; 512],
            )
            .unwrap();
        let (bundle, meta) = build_with(
            builder,
            TestScheme {
                entry: role_entry,
                contributes: false,
            },
        )
        .unwrap();

        let delivery = bundle.delivery().unwrap();
        assert_eq!(delivery.num_entries(), 3);
        let mut roles = delivery.entries().map(seen).collect::<Vec<_>>();
        for index in 0..2 {
            let action = meta.output_action_index(index).unwrap();
            assert_eq!(roles[action], (OutputRole::Requested { index }, false));
            roles[action] = (OutputRole::NonPayment, false);
        }
        assert!(
            roles
                .iter()
                .all(|role| *role == (OutputRole::NonPayment, false))
        );
    }

    /// In a bundle that disables cross-address transfers, a change output is a requested
    /// output and the zero-valued output paired with an external-scope spend is a
    /// non-payment output with a randomized ciphertext, for which a contribution is
    /// ignored.
    #[test]
    fn roles_when_spends_and_outputs_are_paired() {
        let version = BundleVersion::ironwood_v3();
        let owner = fvk(1);
        let (_, notes, anchor) = crate::builder::testing::shared_anchor_notes(
            SpendingKey::from_bytes([1; 32]).unwrap(),
            &[NoteValue::from_raw(SPENT_VALUE)],
            version.note_version(),
            [9; 32],
        );
        let mut builder = ironwood_builder(Flags::CROSS_ADDRESS_DISABLED, anchor);
        for (note, path) in notes {
            builder.add_spend(owner.clone(), note, path).unwrap();
        }
        let change_address: Address = owner.address(
            crate::keys::Diversifier::from_bytes(Default::default()),
            Scope::Internal,
        );
        builder
            .add_change_output(
                owner.clone(),
                None,
                change_address,
                NoteValue::from_raw(PAID_VALUE),
                [0; 512],
            )
            .unwrap();
        let (bundle, meta) = build_with(
            builder,
            TestScheme {
                entry: role_entry,
                contributes: true,
            },
        )
        .unwrap();
        let delivery = bundle.delivery().unwrap();
        assert_eq!(delivery.num_entries(), 2);

        let change = meta.output_action_index(0).unwrap();
        assert_eq!(
            seen(delivery.entry(change).unwrap()),
            (OutputRole::Requested { index: 0 }, false)
        );
        let paired = meta.spend_action_index(0).unwrap();
        assert_ne!(paired, change);
        assert_eq!(
            seen(delivery.entry(paired).unwrap()),
            (OutputRole::NonPayment, true)
        );

        // The change output opens only with the contribution.
        let internal = PreparedIncomingViewingKey::new(&owner.to_ivk(Scope::Internal));
        let action = &bundle.actions()[change];
        let entry = delivery.entry(change).unwrap();
        let (note, address, _) =
            try_hybrid_note_decryption(&internal, action, entry, &contribution(), &context())
                .unwrap();
        assert_eq!(address, change_address);
        assert_eq!(note.value(), NoteValue::from_raw(PAID_VALUE));
        assert!(
            try_note_decryption(&IronwoodDomain::for_action(action), &internal, action).is_none()
        );

        // The paired output's ciphertext is random: neither the hybrid keys nor the native
        // key decrypt it.
        let external = PreparedIncomingViewingKey::new(&owner.to_ivk(Scope::External));
        let action = &bundle.actions()[paired];
        let entry = delivery.entry(paired).unwrap();
        assert!(
            try_hybrid_note_decryption(&external, action, entry, &contribution(), &context())
                .is_none()
        );
        assert!(
            try_note_decryption(&IronwoodDomain::for_action(action), &external, action).is_none()
        );
    }

    /// A scheme that declares a length one byte longer each time it is asked, and returns
    /// entries of the length it declares as it makes them if `follows`, or of the first
    /// length it declared otherwise.
    #[derive(Debug)]
    struct ShiftingScheme {
        next_len: AtomicUsize,
        first_len: usize,
        follows: bool,
    }

    impl ShiftingScheme {
        fn new(first_len: usize, follows: bool) -> Self {
            Self {
                next_len: AtomicUsize::new(first_len),
                first_len,
                follows,
            }
        }
    }

    impl DeliveryScheme for ShiftingScheme {
        fn entry_len(&self) -> DeliveryLen {
            DeliveryLen::new(self.next_len.fetch_add(1, Ordering::Relaxed)).unwrap()
        }

        fn deliver(
            &mut self,
            _: &DeliveryContext<'_>,
            _: &mut dyn rand::Rng,
        ) -> Result<DeliveryOutput, DeliverySchemeError> {
            let len = if self.follows {
                self.entry_len().get()
            } else {
                self.first_len
            };
            Ok(DeliveryOutput::entry_only(DeliveryEntry::from_bytes(
                vec![NON_PAYMENT_TAG; len],
            )?))
        }
    }

    /// The builder reads a scheme's entry length once, when the scheme is enabled: a
    /// scheme whose entries change length during the build fails it with an error, and a
    /// bundle that builds has the length the fee counted.
    #[test]
    fn entry_length_is_read_once() {
        /// The first length the scheme declares.
        const FIRST_LEN: usize = 17;
        let first_len = DeliveryLen::new(FIRST_LEN).unwrap();

        let mut builder = outputs();
        builder
            .enable_delivery(Box::new(ShiftingScheme::new(FIRST_LEN, true)))
            .unwrap();
        assert_eq!(builder.delivery_entry_len(), Some(first_len));
        assert_eq!(builder.delivery_entry_len(), Some(first_len));
        assert!(matches!(
            builder.build::<i64>(rng()),
            Err(BuildError::DeliveryEntryLength { expected, .. }) if expected == first_len
        ));

        let mut builder = outputs();
        builder
            .enable_delivery(Box::new(ShiftingScheme::new(FIRST_LEN, false)))
            .unwrap();
        let fee_len = builder.delivery_entry_len().unwrap();
        let (bundle, _) = builder.build::<i64>(rng()).unwrap().unwrap();
        assert_eq!(bundle.delivery().unwrap().entry_len(), fee_len);
        assert_eq!(fee_len, first_len);
    }

    /// A scheme that declares one length and returns entries of `lengths`, in turn.
    #[derive(Debug)]
    struct LengthScheme {
        declared: DeliveryLen,
        lengths: Vec<usize>,
        next: usize,
    }

    impl DeliveryScheme for LengthScheme {
        fn entry_len(&self) -> DeliveryLen {
            self.declared
        }

        fn deliver(
            &mut self,
            _: &DeliveryContext<'_>,
            _: &mut dyn rand::Rng,
        ) -> Result<DeliveryOutput, DeliverySchemeError> {
            let len = self.lengths[self.next % self.lengths.len()];
            self.next += 1;
            Ok(DeliveryOutput::entry_only(DeliveryEntry::from_bytes(
                vec![NON_PAYMENT_TAG; len],
            )?))
        }
    }

    fn build_lengths(declared: usize, lengths: Vec<usize>) -> Result<(), BuildError> {
        let mut builder = outputs();
        builder
            .enable_delivery(Box::new(LengthScheme {
                declared: DeliveryLen::new(declared).unwrap(),
                lengths,
                next: 0,
            }))
            .unwrap();
        builder.build::<i64>(rng()).map(|_| ())
    }

    /// Every entry of a bundle has the length its scheme declared: a scheme whose entries
    /// differ in length, or differ from what it declared, fails the build, and a scheme
    /// that tries to make an empty entry fails it too.
    #[test]
    fn builder_refuses_entries_of_another_length() {
        const DECLARED: usize = 16;
        let declared = DeliveryLen::new(DECLARED).unwrap();
        let refused_as = |lengths: Vec<usize>, found: usize| {
            let found = DeliveryLen::new(found).unwrap();
            matches!(
                build_lengths(DECLARED, lengths),
                Err(BuildError::DeliveryEntryLength { expected, found: f })
                    if expected == declared && f == found
            )
        };
        assert!(build_lengths(DECLARED, vec![DECLARED]).is_ok());
        assert!(refused_as(vec![DECLARED, DECLARED + 1], DECLARED + 1));
        assert!(refused_as(vec![DECLARED - 1], DECLARED - 1));
        assert!(matches!(
            build_lengths(DECLARED, vec![0]),
            Err(BuildError::DeliveryScheme(
                DeliverySchemeError::InvalidEntry(DeliveryError::Empty)
            ))
        ));
    }

    /// The fixed-entries scheme takes entries and filler only of its declared length,
    /// and fills each non-payment action with random bytes of that length.
    #[test]
    fn fixed_entries_have_the_declared_length() {
        const LEN: usize = 24;
        const FILL: u8 = 0x5c;
        let len = DeliveryLen::new(LEN).unwrap();
        let entry = |len| DeliveryEntry::from_bytes(vec![FILL; len]).unwrap();
        let mismatch = Some(DeliveryError::LengthMismatch {
            expected: len,
            found: DeliveryLen::new(LEN + 1).unwrap(),
        });
        assert_eq!(
            FixedEntries::new(
                len,
                vec![entry(LEN), entry(LEN + 1)],
                NonPaymentEntry::Random
            )
            .err(),
            mismatch
        );
        assert_eq!(
            FixedEntries::new(
                len,
                vec![entry(LEN)],
                NonPaymentEntry::Fixed(entry(LEN + 1))
            )
            .err(),
            mismatch
        );

        let mut builder = ironwood_builder(
            BundleVersion::ironwood_v3().default_flags(),
            Anchor::empty_tree(),
        );
        builder
            .add_output(
                None,
                fvk(2).address(
                    crate::keys::Diversifier::from_bytes(Default::default()),
                    Scope::External,
                ),
                NoteValue::ZERO,
                [0; 512],
            )
            .unwrap();
        builder
            .enable_delivery(Box::new(
                FixedEntries::new(len, vec![entry(LEN)], NonPaymentEntry::Random).unwrap(),
            ))
            .unwrap();
        assert_eq!(builder.delivery_entry_len(), Some(len));
        let (bundle, meta) = builder.build::<i64>(rng()).unwrap().unwrap();
        let delivery = bundle.delivery().unwrap();
        assert_eq!(delivery.entry_len(), len);
        let paid = meta.output_action_index(0).unwrap();
        for (index, bytes) in delivery.entries().enumerate() {
            if index == paid {
                assert_eq!(bytes, entry(LEN).as_bytes());
            } else {
                assert_ne!(bytes, entry(LEN).as_bytes(), "action {index}");
            }
        }
    }
}
