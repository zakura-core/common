//! Opaque bytes for requested Ironwood outputs and for actions added by the builder.
//! Payloads are public. Distinctive padding can reveal which outputs are payments.

use crate::bundle::opaque_payloads::{OpaquePayload, OpaquePayloadError, OpaquePayloadLen};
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
    /// public metadata. The builder supplies its RNG and checks each result
    /// against the length declared in [`OutputPayloads::new`].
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
    pub(super) payload_len: OpaquePayloadLen,
    pub(super) requested_outputs: Vec<OpaquePayload>,
    filler: FillerPayload,
}

impl OutputPayloads {
    /// Assigns `requested_outputs` to payments and then change in insertion order.
    /// Actions without a requested output use `filler`. All payloads are `payload_len` bytes long.
    ///
    /// Returns [`OpaquePayloadError::LengthMismatch`] for the first requested payload, or fixed
    /// filler, of another length. The number of payloads must match the number of requested outputs at build time.
    pub fn new(
        payload_len: OpaquePayloadLen,
        requested_outputs: Vec<OpaquePayload>,
        filler: FillerPayload,
    ) -> Result<Self, OpaquePayloadError> {
        let fixed_filler = match &filler {
            FillerPayload::Fixed(payload) => Some(payload),
            FillerPayload::Random | FillerPayload::Generator(_) => None,
        };
        if let Some(found) = requested_outputs
            .iter()
            .chain(fixed_filler)
            .map(OpaquePayload::payload_len)
            .find(|found| *found != payload_len)
        {
            return Err(OpaquePayloadError::LengthMismatch {
                expected: payload_len,
                found,
            });
        }
        Ok(Self {
            payload_len,
            requested_outputs,
            filler,
        })
    }

    #[cfg(feature = "prover")]
    pub(super) fn in_action_order(
        self,
        count: usize,
        metadata: &super::BundleMetadata,
        rng: &mut impl rand::Rng,
    ) -> Result<super::OpaquePayloads, OpaquePayloadError> {
        let mut entries = alloc::vec![None; count];
        for (index, payload) in self.requested_outputs.into_iter().enumerate() {
            entries[metadata.output_indices[index]] = Some(payload);
        }
        let entries = entries
            .into_iter()
            .map(|entry| match (entry, &self.filler) {
                (Some(payload), _) => Ok(payload),
                (None, FillerPayload::Fixed(payload)) => Ok(payload.clone()),
                (None, FillerPayload::Random) => {
                    let mut bytes = alloc::vec![0; self.payload_len.get()];
                    rng.fill_bytes(&mut bytes);
                    OpaquePayload::from_bytes(bytes)
                }
                (None, FillerPayload::Generator(generate)) => {
                    let payload = generate(rng);
                    let found = payload.payload_len();
                    if found != self.payload_len {
                        return Err(OpaquePayloadError::LengthMismatch {
                            expected: self.payload_len,
                            found,
                        });
                    }
                    Ok(payload)
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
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
            opaque_payloads::{OpaquePayload, OpaquePayloadError, OpaquePayloadLen},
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
        OpaquePayload::from_bytes(vec![byte]).unwrap()
    }

    fn with_padding(requested_outputs: Vec<OpaquePayload>) -> OutputPayloads {
        OutputPayloads::new(
            OpaquePayloadLen::new(1).unwrap(),
            requested_outputs,
            FillerPayload::Fixed(payload(0)),
        )
        .unwrap()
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
        let payloads = OutputPayloads::new(requested[0].payload_len(), requested, filler).unwrap();
        builder.enable_opaque_payloads(payloads).unwrap();
        let (bundle, meta) = builder.build::<i64>(rng()).unwrap().unwrap();
        assert_eq!(calls.load(Ordering::Relaxed), 2);
        let entries = bundle.opaque_payloads().unwrap();
        assert_eq!(entries.payload_count(), 4);
        let paid = meta.output_action_index(0).unwrap();
        let change = meta.output_action_index(1).unwrap();
        assert_eq!(entries.payload(paid).unwrap(), &[1]);
        assert_eq!(entries.payload(change).unwrap(), &[2]);
        let padding: Vec<_> = entries
            .payloads()
            .enumerate()
            .filter_map(|(i, bytes)| (i != paid && i != change).then_some(bytes))
            .collect();
        assert_eq!(padding, [&[3], &[4]]);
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
        assert_eq!(entries.payload(change).unwrap(), &[1]);
        assert_eq!(entries.payload(paired).unwrap(), &[0]);
        let internal = PreparedIncomingViewingKey::new(&owner.to_ivk(Scope::Internal));
        let action = &bundle.actions()[change];
        let (note, address, _) =
            try_note_decryption(&IronwoodDomain::for_action(action), &internal, action).unwrap();
        assert_eq!(address, change_address);
        assert_eq!(note.value(), NoteValue::from_raw(PAID_VALUE));
    }

    #[test]
    fn generated_filler_must_match_declared_length_even_without_payments() {
        let version = BundleVersion::ironwood_v3();
        let mut builder = Builder::new(
            BundleType::Transactional {
                bundle_required: true,
                pad_to_minimum: None,
            },
            version,
            version.default_flags(),
            Anchor::empty_tree(),
        )
        .unwrap();
        let filler = FillerPayload::Generator(Arc::new(|_| payload(1)));
        let declared = OpaquePayloadLen::MIN;
        builder
            .enable_opaque_payloads(OutputPayloads::new(declared, vec![], filler).unwrap())
            .unwrap();
        assert!(matches!(
            builder.build::<i64>(rng()),
            Err(BuildError::InvalidFillerPayload(OpaquePayloadError::LengthMismatch {expected, found}))
                if expected == declared && found == payload(1).payload_len()
        ));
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
    fn fixed_entries_have_the_declared_length() {
        const LEN: usize = 24;
        const FILL: u8 = 0x5c;
        let len = OpaquePayloadLen::new(LEN).unwrap();
        let payload = |len| OpaquePayload::from_bytes(vec![FILL; len]).unwrap();
        let mismatch = Some(OpaquePayloadError::LengthMismatch {
            expected: len,
            found: OpaquePayloadLen::new(LEN + 1).unwrap(),
        });
        assert_eq!(
            OutputPayloads::new(
                len,
                vec![payload(LEN), payload(LEN + 1)],
                FillerPayload::Random
            )
            .err(),
            mismatch
        );
        assert_eq!(
            OutputPayloads::new(
                len,
                vec![payload(LEN)],
                FillerPayload::Fixed(payload(LEN + 1))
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
            .enable_opaque_payloads(
                OutputPayloads::new(len, vec![payload(LEN)], FillerPayload::Random).unwrap(),
            )
            .unwrap();
        assert_eq!(builder.opaque_payload_len(), Some(len));
        let (bundle, meta) = builder.build::<i64>(rng()).unwrap().unwrap();
        let opaque_payloads = bundle.opaque_payloads().unwrap();
        assert_eq!(opaque_payloads.payload_len(), len);
        let paid = meta.output_action_index(0).unwrap();
        for (index, bytes) in opaque_payloads.payloads().enumerate() {
            if index == paid {
                assert_eq!(bytes, payload(LEN).as_bytes());
            } else {
                assert_ne!(bytes, payload(LEN).as_bytes(), "action {index}");
            }
        }
    }
}
