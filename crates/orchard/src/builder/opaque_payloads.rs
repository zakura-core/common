//! Opaque bytes for requested Ironwood outputs and for actions added by the builder.
//! Payloads are public. Distinctive padding can reveal which outputs are payments.

use crate::bundle::opaque_payloads::{OpaquePayload, OpaquePayloadError, OpaquePayloadLen};
use alloc::vec::Vec;

/// Caller-selected payloads for actions without a requested output.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum NonPaymentPayload {
    /// The same bytes for every non-payment action. Payment actions are distinguishable
    /// unless their payloads are these bytes too.
    Fixed(OpaquePayload),
    /// Fresh random bytes of the bundle's payload length for each non-payment action.
    Random,
}

/// Payloads for requested outputs in insertion order, followed by change outputs.
/// The caller chooses how to fill the remaining actions. Note encryption is unchanged.
#[derive(Clone, Debug)]
pub struct FixedPayloads {
    pub(super) payload_len: OpaquePayloadLen,
    pub(super) requested: Vec<OpaquePayload>,
    non_payment: NonPaymentPayload,
}

impl FixedPayloads {
    /// Gives the `n`-th requested output `requested[n]`, and every non-payment action
    /// `non_payment`. Every payload is `payload_len` bytes long.
    ///
    /// Returns [`OpaquePayloadError::LengthMismatch`] for the first requested payload, or fixed
    /// filler, of another length. The number of payloads must match the number of requested outputs at build time.
    pub fn new(
        payload_len: OpaquePayloadLen,
        requested: Vec<OpaquePayload>,
        non_payment: NonPaymentPayload,
    ) -> Result<Self, OpaquePayloadError> {
        let filler = match &non_payment {
            NonPaymentPayload::Fixed(payload) => Some(payload),
            NonPaymentPayload::Random => None,
        };
        if let Some(found) = requested
            .iter()
            .chain(filler)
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
            requested,
            non_payment,
        })
    }

    #[cfg(feature = "prover")]
    pub(super) fn in_action_order(
        self,
        count: usize,
        metadata: &super::BundleMetadata,
        rng: &mut impl rand::Rng,
    ) -> super::OpaquePayloads {
        let mut entries = alloc::vec![None; count];
        for (index, payload) in self.requested.into_iter().enumerate() {
            entries[metadata.output_indices[index]] = Some(payload);
        }
        let entries = entries
            .into_iter()
            .map(|entry| {
                entry.unwrap_or_else(|| match &self.non_payment {
                    NonPaymentPayload::Fixed(payload) => payload.clone(),
                    NonPaymentPayload::Random => {
                        let mut bytes = alloc::vec![0; self.payload_len.get()];
                        rng.fill_bytes(&mut bytes);
                        OpaquePayload::from_bytes(bytes).expect("the declared length is valid")
                    }
                })
            })
            .collect();
        super::OpaquePayloads::from_payloads(
            nonempty::NonEmpty::from_vec(entries).expect("a built bundle contains actions"),
        )
        .expect("requested and padding payloads have the declared length")
    }
}

#[cfg(all(test, feature = "prover", feature = "test-dependencies"))]
mod tests {
    use super::{FixedPayloads, NonPaymentPayload};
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
    use alloc::{vec, vec::Vec};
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

    fn with_padding(requested: Vec<OpaquePayload>) -> FixedPayloads {
        FixedPayloads::new(
            OpaquePayloadLen::new(1).unwrap(),
            requested,
            NonPaymentPayload::Fixed(payload(0)),
        )
        .unwrap()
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
        builder
            .enable_opaque_payloads(with_padding(vec![payload(1), payload(2)]))
            .unwrap();
        let (bundle, meta) = builder.build::<i64>(rng()).unwrap().unwrap();
        let entries = bundle.opaque_payloads().unwrap();
        let mut expected = [0u8; 3];
        expected[meta.output_action_index(0).unwrap()] = 1;
        expected[meta.output_action_index(1).unwrap()] = 2;
        assert_eq!(entries.payload_count(), 3);
        for (index, byte) in expected.iter().enumerate() {
            assert_eq!(entries.payload(index).unwrap(), &[*byte]);
        }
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
            FixedPayloads::new(
                len,
                vec![payload(LEN), payload(LEN + 1)],
                NonPaymentPayload::Random
            )
            .err(),
            mismatch
        );
        assert_eq!(
            FixedPayloads::new(
                len,
                vec![payload(LEN)],
                NonPaymentPayload::Fixed(payload(LEN + 1))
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
                FixedPayloads::new(len, vec![payload(LEN)], NonPaymentPayload::Random).unwrap(),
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
