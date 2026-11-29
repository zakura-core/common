#![cfg(feature = "circuit")]

use incrementalmerkletree::{Hashable, Marking, Retention};
use orchard::{
    Address, Bundle, ValuePool,
    builder::{Builder, BundleType},
    bundle::{Authorized, BatchValidator, BundleVersion, Flags, SignatureDigests, TxVersion},
    circuit::{OrchardCircuitVersion, ProvingKey, VerifyingKey},
    keys::{FullViewingKey, PreparedIncomingViewingKey, Scope, SpendAuthorizingKey, SpendingKey},
    note::{ExtractedNoteCommitment, NoteVersion},
    note_encryption::{IronwoodDomain, OrchardDomain},
    tree::{MerkleHashOrchard, MerklePath},
    value::NoteValue,
};
use rand::rng;
use shardtree::{ShardTree, store::memory::MemoryShardStore};
use std::sync::OnceLock;
use zcash_note_encryption::try_note_decryption;

// Integration tests run in a separate process from the library tests, so they
// need their own cache of immutable circuit keys.
struct CachedTestKeys {
    circuit_version: OrchardCircuitVersion,
    verifying_key: OnceLock<VerifyingKey>,
}

impl CachedTestKeys {
    const fn new(circuit_version: OrchardCircuitVersion) -> Self {
        Self {
            circuit_version,
            verifying_key: OnceLock::new(),
        }
    }

    fn proving_key(&self) -> &ProvingKey {
        assert!(
            self.circuit_version.supports_proving(),
            "historical tests must use frozen proofs"
        );
        static CURRENT: std::sync::OnceLock<ProvingKey> = std::sync::OnceLock::new();
        CURRENT.get_or_init(|| {
            ProvingKey::build(OrchardCircuitVersion::PostNu6_3)
                .expect("current circuit supports proving")
        })
    }

    fn verifying_key(&self) -> &VerifyingKey {
        self.verifying_key
            .get_or_init(|| VerifyingKey::build(self.circuit_version))
    }
}

fn cached_test_keys(circuit_version: OrchardCircuitVersion) -> &'static CachedTestKeys {
    static INSECURE: CachedTestKeys = CachedTestKeys::new(OrchardCircuitVersion::InsecurePreNu6_2);
    static FIXED: CachedTestKeys = CachedTestKeys::new(OrchardCircuitVersion::FixedPostNu6_2);
    static POST_NU6_3: CachedTestKeys = CachedTestKeys::new(OrchardCircuitVersion::PostNu6_3);

    match circuit_version {
        OrchardCircuitVersion::InsecurePreNu6_2 => &INSECURE,
        OrchardCircuitVersion::FixedPostNu6_2 => &FIXED,
        OrchardCircuitVersion::PostNu6_3 => &POST_NU6_3,
    }
}

/// Builds a single-leaf note commitment tree containing `cmx`, returning the tree
/// root and a witness for the leaf.
fn single_leaf_witness(cmx: &ExtractedNoteCommitment) -> (MerkleHashOrchard, MerklePath) {
    let leaf = MerkleHashOrchard::from_cmx(cmx);
    let mut tree: ShardTree<MemoryShardStore<MerkleHashOrchard, u32>, 32, 16> =
        ShardTree::new(MemoryShardStore::empty(), 100);
    tree.append(
        leaf,
        Retention::Checkpoint {
            id: 0,
            marking: Marking::Marked,
        },
    )
    .unwrap();
    let root = tree.root_at_checkpoint_id(&0).unwrap().unwrap();
    let position = tree.max_leaf_position(None).unwrap().unwrap();
    let merkle_path = tree
        .witness_at_checkpoint_id(position, &0)
        .unwrap()
        .unwrap();
    assert_eq!(root, merkle_path.root(leaf));
    (root, merkle_path.into())
}

fn verify_bundle(bundle: &Bundle<Authorized, i64>, vk: &VerifyingKey, tx_version: TxVersion) {
    assert!(matches!(bundle.verify_proof(vk), Ok(())));
    let sighash: [u8; 32] = bundle
        .commitment(tx_version)
        .expect("bundle flags are representable in this format")
        .into();
    let bvk = bundle.binding_validating_key();
    for action in bundle.actions() {
        assert_eq!(action.rk().verify(&sighash, action.authorization()), Ok(()));
    }
    assert_eq!(
        bvk.verify(&sighash, bundle.authorization().binding_signature()),
        Ok(())
    );
}

/// The flags used by the output-only (shielding and coinbase) steps of these tests: spends
/// disabled, outputs enabled, cross-address transfers enabled. Every output-only bundle here
/// targets Ironwood, which permits cross-address transfers.
const SHIELDING_FLAGS: Flags = Flags::SPENDS_DISABLED;

/// Creates a builder of the given `bundle_version` and `bundle_type` over the
/// empty-tree anchor, with a single 5000-zat output to `recipient`. The builder disables
/// spends, since these helpers build output-only (shielding or coinbase) bundles.
fn output_only_builder(
    bundle_version: BundleVersion,
    bundle_type: BundleType,
    recipient: Address,
) -> Builder {
    let anchor = MerkleHashOrchard::empty_root(32.into()).into();
    let mut builder = Builder::new(bundle_type, bundle_version, SHIELDING_FLAGS, anchor)
        .expect("shielding flags are valid for the bundle version");
    assert_eq!(
        builder.add_output(None, recipient, NoteValue::from_raw(5000), [0u8; 512]),
        Ok(())
    );
    builder
}

#[test]
fn bundle_chain() {
    let mut rng = rng();
    let keys = cached_test_keys(OrchardCircuitVersion::PostNu6_3);
    let pk = keys.proving_key();
    let vk = keys.verifying_key();

    let sk = SpendingKey::from_bytes([0; 32]).unwrap();
    let fvk = FullViewingKey::from(&sk);
    let recipient = fvk.address(
        orchard::keys::Diversifier::from_bytes(Default::default()),
        Scope::External,
    );

    // Create a shielding bundle.
    let shielding_bundle: Bundle<_, i64> = {
        let builder =
            output_only_builder(BundleVersion::ironwood_v3(), BundleType::DEFAULT, recipient);
        let (unauthorized, bundle_meta) = builder.build(&mut rng).unwrap().unwrap();

        assert_eq!(
            unauthorized
                .decrypt_output_with_key(
                    bundle_meta
                        .output_action_index(0)
                        .expect("Output 0 can be found"),
                    &fvk.to_ivk(Scope::External)
                )
                .map(|(note, _, _)| note.value()),
            Some(NoteValue::from_raw(5000))
        );

        let sighash: [u8; 32] = unauthorized
            .commitment(TxVersion::V6)
            .expect("bundle flags are representable in this format")
            .into();
        let proven = unauthorized.create_proof(pk, &mut rng).unwrap();
        proven.apply_signatures(&mut rng, sighash, &[]).unwrap()
    };

    // Verify the shielding bundle.
    verify_bundle(&shielding_bundle, vk, TxVersion::V6);

    // Create a shielded bundle spending the previous output.
    let shielded_bundle: Bundle<_, i64> = {
        let ivk = PreparedIncomingViewingKey::new(&fvk.to_ivk(Scope::External));
        let (note, _, _) = shielding_bundle
            .actions()
            .iter()
            .find_map(|action| {
                let domain = IronwoodDomain::for_action(action);
                try_note_decryption(&domain, &ivk, action)
            })
            .unwrap();

        // Use the tree with a single leaf.
        let cmx: ExtractedNoteCommitment = note.commitment().into();
        let (root, merkle_path) = single_leaf_witness(&cmx);

        let mut builder = Builder::new(
            BundleType::DEFAULT,
            BundleVersion::ironwood_v3(),
            BundleVersion::ironwood_v3().default_flags(),
            root.into(),
        )
        .unwrap();
        assert_eq!(builder.add_spend(fvk, note, merkle_path), Ok(()));
        assert_eq!(
            builder.add_output(None, recipient, NoteValue::from_raw(5000), [0u8; 512]),
            Ok(())
        );
        let (unauthorized, _) = builder.build(&mut rng).unwrap().unwrap();
        let sighash: [u8; 32] = unauthorized
            .commitment(TxVersion::V6)
            .expect("bundle flags are representable in this format")
            .into();
        let proven = unauthorized.create_proof(pk, &mut rng).unwrap();
        proven
            .apply_signatures(&mut rng, sighash, &[SpendAuthorizingKey::from(&sk)])
            .unwrap()
    };

    // Verify the shielded bundle.
    verify_bundle(&shielded_bundle, vk, TxVersion::V6);
}

#[test]
fn builder_rejects_historical_versions() {
    for version in [
        BundleVersion::orchard_insecure_v1(),
        BundleVersion::orchard_v2(),
    ] {
        assert!(
            matches!(Builder::new(BundleType::DEFAULT, version, version.default_flags(), orchard::Anchor::empty_tree()), Err(orchard::builder::BuildError::UnsupportedProtocolVersion(v)) if v == version.protocol_version())
        );
    }
}

#[test]
fn ironwood_builder_outputs_decrypt_with_ironwood_domain() {
    let mut rng = rng();
    let sk = SpendingKey::from_bytes([0; 32]).unwrap();
    let fvk = FullViewingKey::from(&sk);
    let recipient = fvk.address(
        orchard::keys::Diversifier::from_bytes(Default::default()),
        Scope::External,
    );
    let ivk = PreparedIncomingViewingKey::new(&fvk.to_ivk(Scope::External));

    let builder = output_only_builder(BundleVersion::ironwood_v3(), BundleType::DEFAULT, recipient);
    let (bundle, bundle_meta) = builder.build::<i64>(&mut rng).unwrap().unwrap();
    let action = &bundle.actions()[bundle_meta
        .output_action_index(0)
        .expect("Output 0 can be found")];

    let orchard_domain = OrchardDomain::for_action(action);
    assert!(try_note_decryption(&orchard_domain, &ivk, action).is_none());

    let ironwood_domain = IronwoodDomain::for_action(action);
    let (note, decrypted_to, memo) =
        try_note_decryption(&ironwood_domain, &ivk, action).expect("V3 output decrypts");

    assert_eq!(note.version(), NoteVersion::V3);
    assert_eq!(note.value(), NoteValue::from_raw(5000));
    assert_eq!(decrypted_to, recipient);
    assert_eq!(memo, [0u8; 512]);
}

#[test]
fn ironwood_bundle_helpers_decrypt_and_recover_outputs() {
    let mut rng = rng();
    let sk = SpendingKey::from_bytes([0; 32]).unwrap();
    let fvk = FullViewingKey::from(&sk);
    let recipient = fvk.address(
        orchard::keys::Diversifier::from_bytes(Default::default()),
        Scope::External,
    );
    let ivk = fvk.to_ivk(Scope::External);
    let ovk = fvk.to_ovk(Scope::External);
    let bundle_version = BundleVersion::ironwood_v3();
    let anchor = MerkleHashOrchard::empty_root(32.into()).into();

    let mut builder = Builder::new(BundleType::DEFAULT, bundle_version, SHIELDING_FLAGS, anchor)
        .expect("shielding flags are valid for the bundle version");
    assert_eq!(
        builder.add_output(
            Some(ovk.clone()),
            recipient,
            NoteValue::from_raw(5000),
            [0u8; 512],
        ),
        Ok(())
    );
    let (bundle, bundle_meta) = builder.build::<i64>(&mut rng).unwrap().unwrap();
    let action_idx = bundle_meta
        .output_action_index(0)
        .expect("Output 0 can be found");

    let (note, decrypted_to, memo) = bundle
        .decrypt_output_with_key(action_idx, &ivk)
        .expect("V3 output decrypts through the bundle helper");
    assert_eq!(note.version(), NoteVersion::V3);
    assert_eq!(note.value(), NoteValue::from_raw(5000));
    assert_eq!(decrypted_to, recipient);
    assert_eq!(memo, [0u8; 512]);

    let decrypted = bundle.decrypt_outputs_with_keys(&[ivk]);
    assert_eq!(decrypted.len(), 1);
    assert_eq!(decrypted[0].0, action_idx);
    assert_eq!(decrypted[0].2.version(), NoteVersion::V3);
    assert_eq!(decrypted[0].2.value(), NoteValue::from_raw(5000));
    assert_eq!(decrypted[0].3, recipient);
    assert_eq!(decrypted[0].4, [0u8; 512]);

    let (note, recovered_to, memo) = bundle
        .recover_output_with_ovk(action_idx, &ovk)
        .expect("V3 output recovers through the bundle helper");
    assert_eq!(note.version(), NoteVersion::V3);
    assert_eq!(note.value(), NoteValue::from_raw(5000));
    assert_eq!(recovered_to, recipient);
    assert_eq!(memo, [0u8; 512]);

    let recovered = bundle.recover_outputs_with_ovks(&[ovk]);
    assert_eq!(recovered.len(), 1);
    assert_eq!(recovered[0].0, action_idx);
    assert_eq!(recovered[0].2.version(), NoteVersion::V3);
    assert_eq!(recovered[0].2.value(), NoteValue::from_raw(5000));
    assert_eq!(recovered[0].3, recipient);
    assert_eq!(recovered[0].4, [0u8; 512]);
}

// Coinbase bundles disable nonzero-valued spends. From NU6.3, consensus requires
// nActionsOrchard = 0 in a v5+ coinbase transaction (v4, still valid after NU6.3,
// has no Orchard bundle). So a post-NU6.3 coinbase bundle built by this crate must
// be an Ironwood bundle. There the builder leaves cross-address enabled by default,
// and therefore ordinary outputs build normally.
#[test]
fn post_nu6_3_coinbase_bundle_proves_and_verifies() {
    let mut rng = rng();
    let post_nu6_3_keys = cached_test_keys(OrchardCircuitVersion::PostNu6_3);
    let post_nu6_3_pk = post_nu6_3_keys.proving_key();
    let post_nu6_3_vk = post_nu6_3_keys.verifying_key();

    let sk = SpendingKey::from_bytes([0; 32]).unwrap();
    let fvk = FullViewingKey::from(&sk);
    let recipient = fvk.address(
        orchard::keys::Diversifier::from_bytes(Default::default()),
        Scope::External,
    );

    let builder = output_only_builder(
        BundleVersion::ironwood_v3(),
        BundleType::Coinbase,
        recipient,
    );

    let (unauthorized, _) = builder.build::<i64>(&mut rng).unwrap().unwrap();
    assert_eq!(unauthorized.actions().len(), 1);
    assert!(!unauthorized.flags().spends_enabled());
    assert!(unauthorized.flags().cross_address_enabled());

    let sighash: [u8; 32] = unauthorized
        .commitment(TxVersion::V6)
        .expect("bundle flags are representable in this format")
        .into();
    let proven = unauthorized.create_proof(post_nu6_3_pk, &mut rng).unwrap();
    let bundle = proven.apply_signatures(&mut rng, sighash, &[]).unwrap();

    verify_bundle(&bundle, post_nu6_3_vk, TxVersion::V6);
}

// An explicitly unpadded transactional bundle builds exactly the requested
// single action instead of padding to the 2-action minimum. The coinbase test
// above already proves and verifies a one-action bundle on the same circuit.
#[test]
fn unpadded_ironwood_bundle_builds_single_action() {
    let mut rng = rng();

    let sk = SpendingKey::from_bytes([0; 32]).unwrap();
    let fvk = FullViewingKey::from(&sk);
    let recipient = fvk.address(
        orchard::keys::Diversifier::from_bytes(Default::default()),
        Scope::External,
    );

    let builder = output_only_builder(
        BundleVersion::ironwood_v3(),
        BundleType::UNPADDED,
        recipient,
    );
    assert_eq!(builder.bundle_type(), BundleType::UNPADDED);

    let (unauthorized, bundle_meta) = builder.build::<i64>(&mut rng).unwrap().unwrap();
    assert_eq!(unauthorized.actions().len(), 1);
    assert_eq!(bundle_meta.output_action_index(0), Some(0));
}

// A post-NU 6.3 restricted bundle chain: an ordinary shielding bundle, followed by a bundle
// that disables cross-address transfers, withdraws part of the shielded value,
// and retains the rest as wallet-controlled change.
#[test]
fn post_nu6_3_restricted_bundle_chain() {
    let mut rng = rng();
    let post_nu6_3_keys = cached_test_keys(OrchardCircuitVersion::PostNu6_3);
    let post_nu6_3_pk = post_nu6_3_keys.proving_key();
    let post_nu6_3_vk = post_nu6_3_keys.verifying_key();
    let fixed_vk = cached_test_keys(OrchardCircuitVersion::FixedPostNu6_2).verifying_key();

    let sk = SpendingKey::from_bytes([0; 32]).unwrap();
    let fvk = FullViewingKey::from(&sk);
    let recipient = fvk.address(
        orchard::keys::Diversifier::from_bytes(Default::default()),
        Scope::External,
    );

    // A historical V2 note remains spendable under the current Orchard rules.
    // Construct its note data directly; this test must not create a historical proof.
    /// Deterministic note randomness for the historical spend fixture.
    const HISTORICAL_RHO: [u8; 32] = [0; 32];
    /// A valid seed for the fixed rho above.
    const HISTORICAL_SEED: [u8; 32] = [1; 32];
    /// Enough value for the change output and the bundle's positive value balance.
    const HISTORICAL_VALUE: u64 = 5000;
    let rho = orchard::note::Rho::from_bytes(&HISTORICAL_RHO).unwrap();
    let seed = orchard::note::RandomSeed::from_bytes(HISTORICAL_SEED, &rho).unwrap();
    let note = orchard::Note::from_parts(
        recipient,
        NoteValue::from_raw(HISTORICAL_VALUE),
        rho,
        seed,
        NoteVersion::V2,
    )
    .unwrap();
    let change_addr = fvk.address(
        orchard::keys::Diversifier::from_bytes(Default::default()),
        Scope::Internal,
    );
    let restricted_bundle: Bundle<_, i64> = {
        let cmx: ExtractedNoteCommitment = note.commitment().into();
        let (root, merkle_path) = single_leaf_witness(&cmx);

        let mut builder = Builder::new(
            BundleType::DEFAULT,
            BundleVersion::orchard_v3(),
            BundleVersion::orchard_v3().default_flags(),
            root.into(),
        )
        .unwrap();
        assert_eq!(builder.add_spend(fvk.clone(), note, merkle_path), Ok(()));
        assert_eq!(
            builder.add_change_output(
                fvk.clone(),
                Some(fvk.to_ovk(Scope::Internal)),
                change_addr,
                NoteValue::from_raw(3000),
                [0u8; 512],
            ),
            Ok(())
        );
        let (unauthorized, bundle_meta) = builder.build(&mut rng).unwrap().unwrap();

        assert_eq!(unauthorized.actions().len(), 2);
        assert_ne!(
            bundle_meta.spend_action_index(0),
            bundle_meta.output_action_index(0)
        );
        assert_eq!(
            unauthorized
                .decrypt_output_with_key(
                    bundle_meta
                        .output_action_index(0)
                        .expect("Output 0 can be found"),
                    &fvk.to_ivk(Scope::Internal),
                )
                .map(|(note, recipient, _)| (note.value(), recipient)),
            Some((NoteValue::from_raw(3000), change_addr))
        );

        // The fabricated zero-valued output paired with the real spend is addressed to the spent
        // note's own (external) receiver, but its ciphertext is randomized, so even the owning
        // wallet's external ivk cannot trial-decrypt it -- which is what keeps the spend hidden
        // from anyone (including a quantum adversary) who recovers that ivk from the address.
        assert!(
            unauthorized
                .decrypt_output_with_key(
                    bundle_meta
                        .spend_action_index(0)
                        .expect("Spend 0 can be found"),
                    &fvk.to_ivk(Scope::External),
                )
                .is_none()
        );

        let sighash: [u8; 32] = unauthorized
            .commitment(TxVersion::V5)
            .expect("bundle flags are representable in this format")
            .into();
        let proven = unauthorized.create_proof(post_nu6_3_pk, &mut rng).unwrap();
        proven
            .apply_signatures(&mut rng, sighash, &[SpendAuthorizingKey::from(&sk)])
            .unwrap()
    };

    assert_eq!(restricted_bundle.value_balance(), &2000);
    verify_bundle(&restricted_bundle, post_nu6_3_vk, TxVersion::V5);
    assert!(restricted_bundle.verify_proof(fixed_vk).is_err());

    let mut validator = BatchValidator::new(post_nu6_3_vk);
    validator
        .add_bundle(
            &restricted_bundle,
            <[u8; 32]>::from(
                restricted_bundle
                    .commitment(TxVersion::V5)
                    .expect("bundle flags are representable in this format"),
            ),
        )
        .unwrap();
    assert!(validator.validate(&mut rng));

    // A validator backed by a key that cannot constrain the cross-address restriction
    // rejects the restricted bundle at insertion, rather than deferring the failure.
    let mut validator = BatchValidator::new(fixed_vk);
    assert!(
        validator
            .add_bundle(
                &restricted_bundle,
                <[u8; 32]>::from(
                    restricted_bundle
                        .commitment(TxVersion::V5)
                        .expect("bundle flags are representable in this format"),
                ),
            )
            .is_err()
    );
}

// `BundleVersion::ironwood_v3()` is the post-NU6.3 Ironwood bundle version, which allows
// any choice of the `enableCrossAddress` flag. It shares the post-NU6.3 circuit with
// `BundleVersion::orchard_v3()`, and uses V3 note plaintexts. A transactional
// Ironwood bundle is therefore an ordinary spend+output bundle on the post-NU6.3 circuit
// whose NU6.3 flag byte sets bit 2.
#[test]
fn ironwood_post_nu6_3_unrestricted_bundle_proves_and_verifies() {
    let mut rng = rng();
    let post_nu6_3_keys = cached_test_keys(BundleVersion::ironwood_v3().circuit_version());
    let post_nu6_3_pk = post_nu6_3_keys.proving_key();
    let post_nu6_3_vk = post_nu6_3_keys.verifying_key();

    let sk = SpendingKey::from_bytes([0; 32]).unwrap();
    let fvk = FullViewingKey::from(&sk);
    let recipient = fvk.address(
        orchard::keys::Diversifier::from_bytes(Default::default()),
        Scope::External,
    );

    // Shield a note to spend (an unrestricted, output-only post-NU6.3 bundle).
    let shielding_bundle: Bundle<_, i64> = {
        let builder =
            output_only_builder(BundleVersion::ironwood_v3(), BundleType::DEFAULT, recipient);
        builder.build(&mut rng).unwrap().unwrap().0
    };

    let ivk = PreparedIncomingViewingKey::new(&fvk.to_ivk(Scope::External));
    let (note, _, _) = shielding_bundle
        .actions()
        .iter()
        .find_map(|action| {
            let orchard_domain = OrchardDomain::for_action(action);
            assert!(try_note_decryption(&orchard_domain, &ivk, action).is_none());

            let ironwood_domain = IronwoodDomain::for_action(action);
            try_note_decryption(&ironwood_domain, &ivk, action)
        })
        .unwrap();
    let cmx: ExtractedNoteCommitment = note.commitment().into();
    let (root, merkle_path) = single_leaf_witness(&cmx);

    // Spend the external-address note and send to a different (internal) address: a
    // cross-address transfer, which Ironwood permits but post-NU6.3 Orchard would forbid.
    let change_addr = fvk.address(
        orchard::keys::Diversifier::from_bytes(Default::default()),
        Scope::Internal,
    );
    let mut builder = Builder::new(
        BundleType::DEFAULT,
        BundleVersion::ironwood_v3(),
        BundleVersion::ironwood_v3().default_flags(),
        root.into(),
    )
    .unwrap();
    assert_eq!(builder.add_spend(fvk.clone(), note, merkle_path), Ok(()));
    assert_eq!(
        builder.add_output(None, change_addr, NoteValue::from_raw(5000), [0u8; 512]),
        Ok(())
    );
    let (unauthorized, _) = builder.build(&mut rng).unwrap().unwrap();

    assert_eq!(
        unauthorized.circuit_version(),
        OrchardCircuitVersion::PostNu6_3
    );
    // Cross-address transfers are enabled, so bit 2 of the NU6.3 flag byte is set.
    assert!(unauthorized.flags().cross_address_enabled());
    let flag_byte = unauthorized
        .flags()
        .to_byte(BundleVersion::ironwood_v3())
        .expect("flags are representable under Ironwood");
    assert_eq!(flag_byte & 0b100, 0b100);

    let sighash: [u8; 32] = unauthorized
        .commitment(TxVersion::V6)
        .expect("bundle flags are representable in this format")
        .into();
    let proven = unauthorized.create_proof(post_nu6_3_pk, &mut rng).unwrap();
    let bundle = proven
        .apply_signatures(&mut rng, sighash, &[SpendAuthorizingKey::from(&sk)])
        .unwrap();

    verify_bundle(&bundle, post_nu6_3_vk, TxVersion::V6);
}

/// The digest the spend authorization signature at `position` signs in the per-signature
/// test: distinct for every position, as in a v7 transaction.
fn position_digest(position: usize) -> [u8; 32] {
    [u8::try_from(position).unwrap() + 1; 32]
}

/// The digest the binding signature signs in the per-signature test: distinct from every
/// [`position_digest`].
const BINDING_DIGEST: [u8; 32] = [0xbb; 32];

/// Per-signature digests that give each action, in order, the digest for one of
/// `positions`.
fn digests_for(positions: impl IntoIterator<Item = usize>) -> SignatureDigests {
    SignatureDigests::per_signature(
        positions.into_iter().map(position_digest).collect(),
        BINDING_DIGEST,
    )
}

fn validates(
    bundle: &Bundle<Authorized, i64>,
    vk: &VerifyingKey,
    digests: impl Into<SignatureDigests>,
) -> bool {
    let mut validator = BatchValidator::new(vk);
    validator.add_bundle(bundle, digests).unwrap();
    validator.validate(rng())
}

/// Asserts that the action at `index` is signed over the digest for its own position, and
/// not over the digest for any other position.
fn signed_at_own_position(bundle: &Bundle<Authorized, i64>, index: usize) {
    let action = &bundle.actions()[index];
    for position in 0..bundle.actions().len() {
        let digest = position_digest(position);
        assert_eq!(
            action.rk().verify(&digest, action.authorization()).is_ok(),
            position == index,
            "action {index} checked against the digest for position {position}"
        );
    }
}

/// Asserts that the binding signature is signed over the binding digest, and not over the
/// digest for any action's position.
fn binding_signed_over_binding_digest(bundle: &Bundle<Authorized, i64>) {
    let bvk = bundle.binding_validating_key();
    let signature = bundle.authorization().binding_signature();
    assert!(bvk.verify(&BINDING_DIGEST, signature).is_ok());
    for position in 0..bundle.actions().len() {
        assert!(bvk.verify(&position_digest(position), signature).is_err());
    }
}

/// Each signature signs the digest for its own position, both for the dummy spends that
/// `prepare` signs and for the real spend that `sign` or `append_signatures` adds, the
/// binding signature signs the binding digest, and the batch validator checks each
/// signature against its own digest.
#[test]
fn per_signature_digests_sign_and_verify() {
    let mut rng = rng();
    let keys = cached_test_keys(OrchardCircuitVersion::PostNu6_3);
    let pk = keys.proving_key();
    let vk = keys.verifying_key();

    let sk = SpendingKey::from_bytes([0; 32]).unwrap();
    let ask = SpendAuthorizingKey::from(&sk);
    let fvk = FullViewingKey::from(&sk);
    let recipient = fvk.address(
        orchard::keys::Diversifier::from_bytes(Default::default()),
        Scope::External,
    );

    // Both bundles below are padded to two actions.
    let actions = 2;
    let swapped = || digests_for([1, 0]);
    // The right digest for every action, with another position's digest for the binding
    // signature.
    let wrong_binding = || {
        SignatureDigests::per_signature(
            (0..actions).map(position_digest).collect(),
            position_digest(0),
        )
    };

    let orchard_digests = || {
        SignatureDigests::per_signature_for_pool(
            ValuePool::Orchard,
            (0..actions).map(position_digest).collect(),
            [0; 32],
        )
    };

    // Every action of a shielding bundle spends a dummy note, which `prepare` signs.
    let shielding_bundle: Bundle<_, i64> = {
        let builder =
            output_only_builder(BundleVersion::ironwood_v3(), BundleType::DEFAULT, recipient);
        let (unauthorized, _) = builder.build(&mut rng).unwrap().unwrap();
        let proven = unauthorized.create_proof(pk, &mut rng).unwrap();
        assert_eq!(proven.actions().len(), actions);
        assert!(matches!(
            proven.clone().prepare(&mut rng, orchard_digests()),
            Err(orchard::builder::BuildError::SignatureDigestPool {
                expected: ValuePool::Ironwood,
                actual: ValuePool::Orchard,
            })
        ));
        // Digests for a smaller or a larger bundle are rejected before anything is signed.
        for supplied in [actions - 1, actions + 1] {
            assert!(matches!(
                proven.clone().prepare(&mut rng, digests_for(0..supplied)),
                Err(orchard::builder::BuildError::SignatureDigestCount { expected, actual })
                    if expected == actions && actual == supplied
            ));
            assert!(matches!(
                proven
                    .clone()
                    .apply_signatures(&mut rng, digests_for(0..supplied), &[]),
                Err(orchard::builder::BuildError::SignatureDigestCount { expected, actual })
                    if expected == actions && actual == supplied
            ));
        }
        proven
            .apply_signatures(&mut rng, digests_for(0..actions), &[])
            .unwrap()
    };
    for index in 0..shielding_bundle.actions().len() {
        signed_at_own_position(&shielding_bundle, index);
    }
    binding_signed_over_binding_digest(&shielding_bundle);
    assert!(validates(&shielding_bundle, vk, digests_for(0..actions)));
    assert!(!validates(&shielding_bundle, vk, BINDING_DIGEST));
    assert!(!validates(&shielding_bundle, vk, swapped()));
    assert!(!validates(&shielding_bundle, vk, wrong_binding()));
    for supplied in [actions - 1, actions + 1] {
        let mut validator = BatchValidator::new(vk);
        assert_eq!(
            validator.add_bundle(&shielding_bundle, digests_for(0..supplied)),
            Err(orchard::bundle::BatchError::SignatureDigestCount {
                expected: actions,
                actual: supplied,
            })
        );
    }

    let mut validator = BatchValidator::new(vk);
    assert_eq!(
        validator.add_bundle(&shielding_bundle, orchard_digests()),
        Err(orchard::bundle::BatchError::SignatureDigestPool {
            expected: ValuePool::Ironwood,
            actual: ValuePool::Orchard,
        })
    );
    validator
        .add_bundle(
            &shielding_bundle,
            SignatureDigests::per_signature_for_pool(
                ValuePool::Ironwood,
                (0..actions).map(position_digest).collect(),
                BINDING_DIGEST,
            ),
        )
        .unwrap();
    assert!(validator.validate(&mut rng));

    // A bundle spending a real note, which `sign` or `append_signatures` signs.
    let ivk = PreparedIncomingViewingKey::new(&fvk.to_ivk(Scope::External));
    let (note, _, _) = shielding_bundle
        .actions()
        .iter()
        .find_map(|action| try_note_decryption(&IronwoodDomain::for_action(action), &ivk, action))
        .unwrap();
    let (root, merkle_path) = single_leaf_witness(&note.commitment().into());
    let mut builder = Builder::new(
        BundleType::DEFAULT,
        BundleVersion::ironwood_v3(),
        BundleVersion::ironwood_v3().default_flags(),
        root.into(),
    )
    .unwrap();
    builder.add_spend(fvk, note, merkle_path).unwrap();
    builder
        .add_output(None, recipient, NoteValue::from_raw(5000), [0u8; 512])
        .unwrap();
    let (unauthorized, meta) = builder.build(&mut rng).unwrap().unwrap();
    let real_spend = meta.spend_action_index(0).unwrap();
    let proven = unauthorized.create_proof(pk, &mut rng).unwrap();
    assert_eq!(proven.actions().len(), actions);

    let signed: Bundle<_, i64> = proven
        .clone()
        .apply_signatures(&mut rng, digests_for(0..actions), &[ask])
        .unwrap();
    for index in 0..signed.actions().len() {
        signed_at_own_position(&signed, index);
    }
    binding_signed_over_binding_digest(&signed);
    assert!(validates(&signed, vk, digests_for(0..actions)));
    assert!(!validates(&signed, vk, swapped()));
    assert!(!validates(&signed, vk, wrong_binding()));

    // An external signature is accepted at the position whose digest it signs.
    let external = signed.actions()[real_spend].authorization().clone();
    let appended: Bundle<_, i64> = proven
        .clone()
        .prepare(&mut rng, digests_for(0..actions))
        .unwrap()
        .append_signatures(core::slice::from_ref(&external))
        .unwrap()
        .finalize()
        .unwrap();
    signed_at_own_position(&appended, real_spend);
    assert!(validates(&appended, vk, digests_for(0..actions)));
    assert!(matches!(
        proven
            .prepare(&mut rng, swapped())
            .unwrap()
            .append_signatures(&[external]),
        Err(orchard::builder::BuildError::InvalidExternalSignature)
    ));
}
