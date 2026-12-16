//! Hooks for building Ironwood bundles of the v7 delivery variant.
//!
//! A bundle of the delivery variant carries one opaque entry per action
//! ([`DeliveryEntry`]), every entry of the bundle with the same length
//! ([`DeliveryLen`]). [`Builder::enable_delivery`](super::Builder::enable_delivery)
//! makes the builder ask a [`DeliveryScheme`] for each action's entry while it encrypts
//! that action's output note. The scheme declares the length of its entries up front
//! ([`DeliveryScheme::entry_len`]), so that the fee can count them before the bundle is
//! built, and the builder refuses an entry of another length
//! ([`BuildError::DeliveryEntryLength`](super::BuildError::DeliveryEntryLength)). The scheme sees what a hybrid encryption scheme needs to
//! bind its own secrets into the note encryption (the native note key, the outgoing
//! cipher key, the ephemeral key, the note commitment and the recipient), and may
//! replace the keys and plaintexts that encrypt the note.
//!
//! The builder calls the scheme once for every action, in action order: for each output
//! the caller requested ([`OutputRole::Requested`], numbered as
//! [`BundleMetadata::output_action_index`](super::BundleMetadata::output_action_index)
//! numbers them) and for each output the builder adds itself
//! ([`OutputRole::NonPayment`]: padding, and the zero-valued outputs paired with spends).
//! The scheme decides what every non-payment entry contains: consensus requires one entry
//! per action, and an observer must not be able to tell payment entries from the others.
//!
//! # Misuse
//!
//! This is a low-level interface. A scheme that returns a note key the recipient cannot
//! derive loses the note; one that returns a key or outgoing plaintext that others can
//! derive discloses it.
//!
//! Each key a scheme returns must encrypt exactly one plaintext, ever. Note encryption
//! uses ChaCha20-Poly1305 with a fixed all-zero nonce, so two plaintexts under one key
//! reveal their XOR and let anyone who knows one of them forge ciphertexts under that
//! key. A replacement outgoing cipher key must therefore differ from the note key of
//! the same output, and from every key of every other output. Bind
//! [`DeliveryContext::native_key`], which is unique to the output's ephemeral key, into
//! every key the scheme derives (for example `key = H(native key, scheme secret,
//! context)`), and derive the outgoing key separately (with another personalization, or
//! from [`DeliveryContext::ock`]). The builder refuses a bundle in which the scheme
//! returned the same key twice
//! ([`BuildError::DeliveryKeyReused`](super::BuildError::DeliveryKeyReused)), but cannot
//! detect reuse across bundles.
//!
//! # Finding notes
//!
//! Wallets should know what a replaced key costs them:
//!
//! - Compact (light-client) trial decryption cannot find a note encrypted under a
//!   replaced note key. It decrypts the compact ciphertext under the native note key,
//!   has no variant that takes another key, and compact blocks carry no delivery data
//!   to derive one from. A light client finds such a note only from full transactions.
//! - Recovery with the outgoing viewing key alone (such as
//!   `zcash_note_encryption::try_output_recovery_with_ovk`) fails for such a note unless
//!   the scheme also replaces the outgoing ciphertext with one its own recovery can open;
//!   the native outgoing ciphertext holds `esk`, which re-derives only the native key.
//!
//! The receiving side is in [`crate::note_encryption`]
//! ([`native_note_key`](crate::note_encryption::native_note_key),
//! [`try_note_decryption_with_key`](crate::note_encryption::try_note_decryption_with_key)
//! and [`try_output_recovery_with_key`](crate::note_encryption::try_output_recovery_with_key)).

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use rand::Rng;
use zcash_note_encryption::{
    EphemeralKeyBytes, NoteCipherKey, OutPlaintextBytes, OutgoingCipherKey,
};
use zeroize::{Zeroize, ZeroizeOnDrop};

use crate::{
    Address,
    bundle::delivery::{DeliveryEntry, DeliveryError, DeliveryLen},
    note::ExtractedNoteCommitment,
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

/// What a [`DeliveryScheme`] sees of the output it makes an entry for.
///
/// Its secrets are borrowed from the builder, which clears them when the output is built.
#[non_exhaustive]
pub struct DeliveryContext<'a> {
    /// What the output is to the caller.
    pub role: OutputRole,
    /// The key normal note encryption encrypts `encCiphertext` under:
    /// `KDF(KA.Agree(esk, pk_d), epk)`. The recipient derives it with
    /// [`native_note_key`](crate::note_encryption::native_note_key).
    pub native_key: &'a NoteCipherKey,
    /// The outgoing cipher key `ock` that normal note encryption encrypts `outCiphertext`
    /// under, if the output has an outgoing viewing key.
    pub ock: Option<&'a OutgoingCipherKey>,
    /// The output's ephemeral key, as published in the action.
    pub ephemeral_key: &'a EphemeralKeyBytes,
    /// The output's note commitment, as published in the action.
    pub cmx: &'a ExtractedNoteCommitment,
    /// The output note's recipient.
    pub recipient: &'a Address,
    /// Whether the builder publishes random bytes in place of `encCiphertext`, as it does
    /// for the zero-valued [`NonPayment`](OutputRole::NonPayment) output paired with an
    /// external-scope spend in a bundle that disables cross-address transfers. A note key
    /// the scheme returns for such an output is ignored and `encCiphertext` stays random;
    /// a returned [`OutgoingReplacement`] is still used. Such an output has no outgoing
    /// viewing key, so [`ock`](Self::ock) is `None`.
    pub ciphertext_randomized: bool,
}

impl fmt::Debug for DeliveryContext<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeliveryContext")
            .field("role", &self.role)
            .field("ephemeral_key", self.ephemeral_key)
            .field("cmx", self.cmx)
            .field("recipient", self.recipient)
            .field("ciphertext_randomized", &self.ciphertext_randomized)
            .finish_non_exhaustive()
    }
}

/// A replacement for an output's `outCiphertext`: the plaintext and the key to encrypt it
/// under, with the AEAD normal note encryption uses.
pub struct OutgoingReplacement {
    /// The key to encrypt `plaintext` under.
    pub ock: OutgoingCipherKey,
    /// The plaintext, which takes the place of `pk_d ‖ esk`.
    pub plaintext: OutPlaintextBytes,
}

impl fmt::Debug for OutgoingReplacement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("OutgoingReplacement(..)")
    }
}

/// Clears the key and the plaintext, which typically holds key material, from memory.
impl Drop for OutgoingReplacement {
    fn drop(&mut self) {
        self.ock.0.zeroize();
        self.plaintext.0.zeroize();
    }
}

impl ZeroizeOnDrop for OutgoingReplacement {}

/// What a [`DeliveryScheme`] returns for one output.
#[derive(Debug)]
pub struct DeliveryOutput {
    /// The action's delivery entry, which must have the scheme's
    /// [`entry_len`](DeliveryScheme::entry_len).
    pub entry: DeliveryEntry,
    /// A key to encrypt `encCiphertext` under in place of the native note key. It must
    /// encrypt nothing else, ever (see the [module documentation](self)).
    pub note_key: Option<NoteCipherKey>,
    /// A replacement for `outCiphertext`. Its key must encrypt nothing else, ever, and so
    /// must differ from `note_key` (see the [module documentation](self)).
    pub outgoing: Option<OutgoingReplacement>,
}

impl DeliveryOutput {
    /// Delivery data alone, leaving the note encryption as it is.
    pub fn entry_only(entry: DeliveryEntry) -> Self {
        Self {
            entry,
            note_key: None,
            outgoing: None,
        }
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

/// Produces each action's delivery data, and optionally its note encryption keys, while
/// a [`Builder`](super::Builder) builds an Ironwood bundle of the delivery variant.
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

    /// Returns the delivery data for the output `ctx` describes, and any keys and
    /// plaintext that replace its native note encryption.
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

    use rand::{SeedableRng, rngs::StdRng};
    use zcash_note_encryption::{
        NOTE_CIPHER_KEY_SIZE, NoteCipherKey, OUT_PLAINTEXT_SIZE, OutPlaintextBytes,
        OutgoingCipherKey, try_note_decryption,
    };

    use super::{
        DeliveryContext, DeliveryOutput, DeliveryScheme, DeliverySchemeError, FixedEntries,
        NonPaymentEntry, OutgoingReplacement, OutputRole,
    };
    use crate::{
        Address,
        builder::{BuildError, Builder, BundleMetadata, BundleType, UnauthorizedBundle},
        bundle::{
            BundleVersion, Flags,
            delivery::{DeliveryEntry, DeliveryError, DeliveryLen},
        },
        keys::{FullViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
        note_encryption::{IronwoodDomain, native_note_key, try_note_decryption_with_key},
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
    /// The personalization of [`test_key`].
    const TEST_KEY_PERSONALIZATION: &[u8; 16] = b"OrchardDlvTest__";
    /// The [`test_key`] domain of note keys.
    const NOTE_KEY_DOMAIN: u8 = 0;
    /// The [`test_key`] domain of replacement outgoing cipher keys.
    const OUTGOING_KEY_DOMAIN: u8 = 1;
    /// The value of each note the tests spend.
    const SPENT_VALUE: u64 = 10_000;
    /// The value of each output the tests request.
    const PAID_VALUE: u64 = 5_000;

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

    /// `BLAKE2b(domain ‖ native key)`, unique per output for each domain.
    fn test_key(domain: u8, native: &NoteCipherKey) -> [u8; NOTE_CIPHER_KEY_SIZE] {
        blake2b_simd::Params::new()
            .hash_length(NOTE_CIPHER_KEY_SIZE)
            .personal(TEST_KEY_PERSONALIZATION)
            .to_state()
            .update(&[domain])
            .update(native.as_ref())
            .finalize()
            .as_bytes()
            .try_into()
            .unwrap()
    }

    /// Makes the note key and replacement outgoing cipher key of an output.
    type KeyFn = fn(&DeliveryContext<'_>) -> Option<[u8; NOTE_CIPHER_KEY_SIZE]>;

    /// A scheme that records each action's role in its entry and returns the keys its
    /// functions make.
    #[derive(Debug)]
    struct KeyScheme {
        note_key: KeyFn,
        outgoing_key: KeyFn,
    }

    impl DeliveryScheme for KeyScheme {
        fn entry_len(&self) -> DeliveryLen {
            DeliveryLen::new(ROLE_ENTRY_LEN).unwrap()
        }

        fn deliver(
            &mut self,
            ctx: &DeliveryContext<'_>,
            _: &mut dyn rand::Rng,
        ) -> Result<DeliveryOutput, DeliverySchemeError> {
            Ok(DeliveryOutput {
                entry: role_entry(ctx),
                note_key: (self.note_key)(ctx).map(NoteCipherKey),
                outgoing: (self.outgoing_key)(ctx).map(|key| OutgoingReplacement {
                    ock: OutgoingCipherKey(key),
                    plaintext: OutPlaintextBytes([0; OUT_PLAINTEXT_SIZE]),
                }),
            })
        }
    }

    fn no_key(_: &DeliveryContext<'_>) -> Option<[u8; NOTE_CIPHER_KEY_SIZE]> {
        None
    }

    fn unique_note_key(ctx: &DeliveryContext<'_>) -> Option<[u8; NOTE_CIPHER_KEY_SIZE]> {
        Some(test_key(NOTE_KEY_DOMAIN, ctx.native_key))
    }

    fn unique_outgoing_key(ctx: &DeliveryContext<'_>) -> Option<[u8; NOTE_CIPHER_KEY_SIZE]> {
        Some(test_key(OUTGOING_KEY_DOMAIN, ctx.native_key))
    }

    fn fixed_key(_: &DeliveryContext<'_>) -> Option<[u8; NOTE_CIPHER_KEY_SIZE]> {
        Some([0x42; NOTE_CIPHER_KEY_SIZE])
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

    /// An Ironwood builder with two outputs and no spends.
    fn two_outputs() -> Builder {
        let version = BundleVersion::ironwood_v3();
        let mut builder = ironwood_builder(version.default_flags(), Anchor::empty_tree());
        let sender = fvk(1);
        for seed in [2, 3] {
            builder
                .add_output(
                    Some(sender.to_ovk(Scope::External)),
                    fvk(seed).address_at(0u32, Scope::External),
                    NoteValue::ZERO,
                    [0; 512],
                )
                .unwrap();
        }
        builder
    }

    fn build_with(
        mut builder: Builder,
        scheme: KeyScheme,
    ) -> Result<(UnauthorizedBundle<i64>, BundleMetadata), BuildError> {
        builder.enable_delivery(Box::new(scheme)).unwrap();
        builder.build::<i64>(rng()).map(Option::unwrap)
    }

    /// An outgoing replacement clears its key and plaintext when dropped.
    #[test]
    fn outgoing_replacement_is_cleared_on_drop() {
        fn assert_cleanup<T: zeroize::ZeroizeOnDrop>() {}
        assert_cleanup::<OutgoingReplacement>();
    }

    /// A scheme may not return a key twice in a bundle, as a note key, as an outgoing
    /// cipher key, or as both.
    #[test]
    fn builder_refuses_reused_delivery_keys() {
        let refused = |note_key, outgoing_key| {
            matches!(
                build_with(
                    two_outputs(),
                    KeyScheme {
                        note_key,
                        outgoing_key
                    }
                ),
                Err(BuildError::DeliveryKeyReused)
            )
        };
        // The same note key for two actions.
        assert!(refused(fixed_key, no_key));
        // The same outgoing cipher key for two actions.
        assert!(refused(no_key, fixed_key));
        // A note key that is also an outgoing cipher key.
        assert!(refused(unique_note_key, unique_note_key));

        // Keys that are all different build.
        build_with(
            two_outputs(),
            KeyScheme {
                note_key: unique_note_key,
                outgoing_key: unique_outgoing_key,
            },
        )
        .unwrap();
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
                fvk(2).address_at(0u32, Scope::External),
                NoteValue::from_raw(PAID_VALUE),
                [0; 512],
            )
            .unwrap();
        builder
            .add_change_output(
                owner.clone(),
                None,
                owner.address_at(0u32, Scope::Internal),
                NoteValue::from_raw(PAID_VALUE),
                [0; 512],
            )
            .unwrap();
        let (bundle, meta) = build_with(
            builder,
            KeyScheme {
                note_key: no_key,
                outgoing_key: no_key,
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
    /// non-payment output with a randomized ciphertext, for which a returned note key is
    /// not used.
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
        let change_address: Address = owner.address_at(0u32, Scope::Internal);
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
            KeyScheme {
                note_key: unique_note_key,
                outgoing_key: no_key,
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

        // The change output is encrypted under the scheme's key alone.
        let internal = PreparedIncomingViewingKey::new(&owner.to_ivk(Scope::Internal));
        let action = &bundle.actions()[change];
        let key = NoteCipherKey(test_key(
            NOTE_KEY_DOMAIN,
            &native_note_key(&internal, action).unwrap(),
        ));
        let (note, address, _) = try_note_decryption_with_key(&internal, action, &key).unwrap();
        assert_eq!(address, change_address);
        assert_eq!(note.value(), NoteValue::from_raw(PAID_VALUE));
        assert!(
            try_note_decryption(&IronwoodDomain::for_action(action), &internal, action).is_none()
        );

        // The paired output's ciphertext is random: neither the scheme's key nor the
        // native key decrypts it.
        let external = PreparedIncomingViewingKey::new(&owner.to_ivk(Scope::External));
        let action = &bundle.actions()[paired];
        let key = NoteCipherKey(test_key(
            NOTE_KEY_DOMAIN,
            &native_note_key(&external, action).unwrap(),
        ));
        assert!(try_note_decryption_with_key(&external, action, &key).is_none());
        assert!(
            try_note_decryption(&IronwoodDomain::for_action(action), &external, action).is_none()
        );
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
        let mut builder = two_outputs();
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
                fvk(2).address_at(0u32, Scope::External),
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
