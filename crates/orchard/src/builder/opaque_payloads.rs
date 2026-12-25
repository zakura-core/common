//! Opaque bytes for requested Ironwood outputs and for actions added by the builder.
//! Payloads are public. Distinctive padding can reveal which outputs are payments.

use crate::bundle::opaque_payloads::OpaquePayload;
use alloc::{sync::Arc, vec::Vec};
use core::fmt;

/// A wallet callback that creates one padding payload using the builder's RNG.
pub type FillerGenerator = dyn Fn(&mut dyn rand::Rng) -> OpaquePayload + Send + Sync;

/// Caller-selected payloads for actions without a requested output.
#[derive(Clone)]
#[non_exhaustive]
pub enum FillerPayload {
    /// Reuse these bytes for every filler. Distinctive filler can reveal which
    /// outputs the caller requested.
    Fixed(OpaquePayload),
    /// Generate fresh random bytes for each Action without a requested output.
    /// Use only when the wallet's public payloads look like uniform random bytes.
    Random,
    /// Generate a fresh payload for each Action without a requested output.
    /// The wallet should match the format of its real payloads, including any
    /// public metadata. The builder supplies its RNG.
    Generator(Arc<FillerGenerator>),
}

impl fmt::Debug for FillerPayload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fixed(payload) => f.debug_tuple("Fixed").field(payload).finish(),
            Self::Random => f.write_str("Random"),
            Self::Generator(_) => f.write_str("Generator"),
        }
    }
}

/// Payloads for requested outputs in insertion order, followed by change outputs.
/// The caller chooses how to fill the remaining actions. Note encryption is unchanged.
#[derive(Clone, Debug)]
pub struct OutputPayloads {
    pub(super) requested_outputs: Vec<OpaquePayload>,
    filler: FillerPayload,
    filler_only: bool,
}

impl OutputPayloads {
    /// Assigns `requested_outputs` to payments and then change in insertion order.
    /// Actions without a requested output use `filler`.
    pub fn new(requested_outputs: Vec<OpaquePayload>, filler: FillerPayload) -> Self {
        Self {
            requested_outputs,
            filler,
            filler_only: false,
        }
    }

    /// Creates a payload plan with no separate positional output list.
    /// Hybrid outputs carry their own bound payload; any remaining action uses `filler`.
    /// Requires a [`FillerPayload::Generator`] so every action carries uniform payloads
    /// even in bundles without hybrid outputs.
    pub fn filler_only(filler: FillerPayload) -> Self {
        Self {
            requested_outputs: Vec::new(),
            filler,
            filler_only: true,
        }
    }

    pub(super) fn requested_outputs(&self) -> &[OpaquePayload] {
        &self.requested_outputs
    }

    pub(super) fn is_generator(&self) -> bool {
        matches!(self.filler, FillerPayload::Generator(_))
    }

    pub(super) fn is_filler_only(&self) -> bool {
        self.filler_only
    }

    #[cfg(feature = "prover")]
    pub(super) fn in_action_order(
        self,
        count: usize,
        metadata: &super::BundleMetadata,
        bound_payloads: &[Option<OpaquePayload>],
        rng: &mut impl rand::Rng,
    ) -> super::OpaquePayloads {
        let mut entries = alloc::vec![None; count];
        for (index, payload) in self.requested_outputs.into_iter().enumerate() {
            entries[metadata.output_indices[index]] = Some(payload);
        }
        for (action_idx, bound) in bound_payloads.iter().enumerate() {
            if let Some(payload) = bound {
                entries[action_idx] = Some(payload.clone());
            }
        }
        let entries = entries
            .into_iter()
            .map(|entry| match (entry, &self.filler) {
                (Some(payload), _) => payload,
                (None, FillerPayload::Fixed(payload)) => payload.clone(),
                (None, FillerPayload::Random) => {
                    let mut bytes =
                        alloc::vec![0; crate::bundle::opaque_payloads::OPAQUE_PAYLOAD_LEN];
                    rng.fill_bytes(&mut bytes);
                    OpaquePayload::from_bytes(bytes).expect("fixed payload size")
                }
                (None, FillerPayload::Generator(generate)) => generate(rng),
            })
            .collect();
        super::OpaquePayloads::from_payloads(
            nonempty::NonEmpty::from_vec(entries).expect("a built bundle contains actions"),
        )
    }
}

#[cfg(all(test, feature = "prover", feature = "test-dependencies"))]
mod tests {
    use super::{FillerPayload, OutputPayloads};
    use crate::{
        Address,
        builder::{BuildError, Builder, BundleType},
        bundle::{
            BundleVersion, Flags,
            opaque_payloads::{OPAQUE_PAYLOAD_LEN, OpaquePayload},
        },
        keys::{FullViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
        note_encryption::IronwoodDomain,
        tree::Anchor,
        value::NoteValue,
    };
    use alloc::{sync::Arc, vec, vec::Vec};
    use core::sync::atomic::{AtomicUsize, Ordering};
    use rand::{SeedableRng, rngs::StdRng};
    use zcash_note_encryption::try_note_decryption;
    const SPENT_VALUE: u64 = 10_000;
    const PAID_VALUE: u64 = 5_000;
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

    fn payload(byte: u8) -> OpaquePayload {
        OpaquePayload::from_bytes(vec![byte; OPAQUE_PAYLOAD_LEN]).unwrap()
    }

    fn with_padding(requested_outputs: Vec<OpaquePayload>) -> OutputPayloads {
        OutputPayloads::new(requested_outputs, FillerPayload::Fixed(payload(0)))
    }

    /// With more spends than requested outputs, the requested outputs, change included,
    /// keep their numbers and every other Action receives filler.
    #[test]
    fn roles_with_more_spends_than_outputs_and_change() {
        let version = BundleVersion::ironwood_v3();
        let owner = fvk(1);
        let (_, notes, anchor) = crate::builder::testing::shared_anchor_notes(
            SpendingKey::from_bytes([1; 32]).unwrap(),
            &[NoteValue::from_raw(SPENT_VALUE); 4],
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
        // The recipient and change keep their payloads alongside two distinct fillers.
        let requested = vec![payload(1), payload(2)];
        let fillers = [payload(3), payload(4)];
        let calls = Arc::new(AtomicUsize::new(0));
        let counter = Arc::clone(&calls);
        let filler = FillerPayload::Generator(Arc::new(move |_| {
            fillers[counter.fetch_add(1, Ordering::Relaxed)].clone()
        }));
        let payloads = OutputPayloads::new(requested, filler);
        builder.enable_opaque_payloads(payloads).unwrap();
        let (bundle, meta) = builder.build::<i64>(rng()).unwrap().unwrap();
        assert_eq!(calls.load(Ordering::Relaxed), 2);
        let entries = bundle.opaque_payloads().unwrap();
        assert_eq!(entries.payload_count(), 4);
        let paid = meta.output_action_index(0).unwrap();
        let change = meta.output_action_index(1).unwrap();
        assert_eq!(entries.payload(paid).unwrap(), &[1; OPAQUE_PAYLOAD_LEN]);
        assert_eq!(entries.payload(change).unwrap(), &[2; OPAQUE_PAYLOAD_LEN]);
        let padding: Vec<_> = entries
            .payloads()
            .enumerate()
            .filter_map(|(i, bytes)| (i != paid && i != change).then_some(bytes))
            .collect();
        assert_eq!(
            padding,
            [&[3; OPAQUE_PAYLOAD_LEN], &[4; OPAQUE_PAYLOAD_LEN]]
        );
        assert_eq!(
            bundle.clone().with_opaque_payloads(entries.clone()).err(),
            Some(crate::bundle::BundleError::OpaquePayloadsAlreadySet)
        );
    }

    /// The output paired with a spend gets padding even when change is shuffled.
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
        builder
            .enable_opaque_payloads(with_padding(vec![payload(1)]))
            .unwrap();
        let (bundle, meta) = builder.build::<i64>(rng()).unwrap().unwrap();
        let entries = bundle.opaque_payloads().unwrap();
        let change = meta.output_action_index(0).unwrap();
        let paired = meta.spend_action_index(0).unwrap();
        assert_eq!(entries.payload(change).unwrap(), &[1; OPAQUE_PAYLOAD_LEN]);
        assert_eq!(entries.payload(paired).unwrap(), &[0; OPAQUE_PAYLOAD_LEN]);
        let internal = PreparedIncomingViewingKey::new(&owner.to_ivk(Scope::Internal));
        let action = &bundle.actions()[change];
        let (note, address, _) =
            try_note_decryption(&IronwoodDomain::for_action(action), &internal, action).unwrap();
        assert_eq!(address, change_address);
        assert_eq!(note.value(), NoteValue::from_raw(PAID_VALUE));
    }

    #[test]
    fn filler_only_requires_generator_for_classical_bundles() {
        let mut bad = ironwood_builder(
            BundleVersion::ironwood_v3().default_flags(),
            Anchor::empty_tree(),
        );
        bad.add_output(
            None,
            fvk(2).address(
                crate::keys::Diversifier::from_bytes(Default::default()),
                Scope::External,
            ),
            NoteValue::ZERO,
            [0; 512],
        )
        .unwrap();
        bad.enable_opaque_payloads(OutputPayloads::filler_only(FillerPayload::Random))
            .unwrap();
        assert!(matches!(
            bad.build::<i64>(rng()),
            Err(BuildError::HybridRequiresGeneratorFiller)
        ));

        let mut good = ironwood_builder(
            BundleVersion::ironwood_v3().default_flags(),
            Anchor::empty_tree(),
        );
        good.add_output(
            None,
            fvk(2).address(
                crate::keys::Diversifier::from_bytes(Default::default()),
                Scope::External,
            ),
            NoteValue::ZERO,
            [0; 512],
        )
        .unwrap();
        good.enable_opaque_payloads(OutputPayloads::filler_only(FillerPayload::Generator(
            alloc::sync::Arc::new(|r| {
                let mut bytes = alloc::vec![0x7a; 1600];
                r.fill_bytes(&mut bytes[1568..]);
                OpaquePayload::from_bytes(bytes).unwrap()
            }),
        )))
        .unwrap();
        let (bundle, _) = good.build::<i64>(rng()).unwrap().unwrap();
        let entries = bundle.opaque_payloads().unwrap();
        assert_eq!(entries.payloads().count(), 2);
        for bytes in entries.payloads() {
            assert_eq!(bytes.len(), 1600);
            assert_eq!(&bytes[..1568], &[0x7a; 1568]);
        }
    }

    #[test]
    fn unused_payloads_are_rejected() {
        let mut builder = ironwood_builder(
            BundleVersion::ironwood_v3().default_flags(),
            Anchor::empty_tree(),
        );
        builder
            .enable_opaque_payloads(with_padding(vec![payload(1)]))
            .unwrap();
        assert!(matches!(
            builder.build::<i64>(rng()),
            Err(BuildError::PayloadCountMismatch {
                outputs: 0,
                payloads: 1
            })
        ));
    }

    #[test]
    fn random_padding_preserves_requested_entries() {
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
            .enable_opaque_payloads(OutputPayloads::new(vec![payload(9)], FillerPayload::Random))
            .unwrap();
        let (bundle, meta) = builder.build::<i64>(rng()).unwrap().unwrap();
        let opaque_payloads = bundle.opaque_payloads().unwrap();
        let paid = meta.output_action_index(0).unwrap();
        for (index, bytes) in opaque_payloads.payloads().enumerate() {
            if index == paid {
                assert_eq!(bytes, payload(9).as_bytes());
            } else {
                assert_ne!(bytes, payload(9).as_bytes(), "action {index}");
            }
        }
    }
}
