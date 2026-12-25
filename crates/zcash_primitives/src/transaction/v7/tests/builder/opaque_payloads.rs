//! Building v7 transactions with an Ironwood bundle of the opaque payload variant ([ZIP 248]
//! bundle `(4, 2)`), and checking them as a full node does: decode the bytes, verify the
//! proof and every signature against the v7 signature digests, and check the rules.
//!
//! [ZIP 248]: https://zips.z.cash/zip-0248

use alloc::vec;
use alloc::vec::Vec;
use core::convert::Infallible;

use assert_matches::assert_matches;
use nonempty::NonEmpty;
use rand::rng as thread_rng;

use ::orchard::{
    Address, Anchor, ValuePool,
    builder::{
        BuildError, BundleType, InProgress, Unauthorized as UnsignedOrchard, Unproven,
        opaque_payloads::{FillerPayload, OutputPayloads},
    },
    bundle::{
        BatchValidator, BundleVersion,
        opaque_payloads::{OPAQUE_PAYLOAD_LEN, OpaquePayload, OpaquePayloads},
        testing::with_opaque_payloads_unchecked,
    },
    circuit::VerifyingKey,
    keys::{FullViewingKey, OutgoingViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
    note_encryption::IronwoodDomain,
    value::NoteValue,
};
use ::transparent::{
    address::TransparentAddress,
    builder::TransparentSigningSet,
    bundle::{OutPoint, TxOut},
    keys::{AccountPrivKey, NonHardenedChildIndex},
};
use zcash_note_encryption::try_note_decryption;
use zcash_protocol::{
    consensus::{BlockHeight, BranchId},
    local_consensus::LocalNetwork,
    memo::MemoBytes,
    value::{ZatBalance, Zatoshis},
};
use zip32::AccountId;

use super::super::transaction::{SpentOutputs, with_spent_outputs};
use super::{NU8, network};
use crate::transaction::{
    Authorized, Transaction, TransactionData, TxVersion, Unauthorized,
    builder::{
        BuildConfig, BuildResult, Builder, BundlePadding, Error, IronwoodOpaquePayloadError,
        V7CoinbaseConfig, cached_orchard_proving_key,
    },
    components::orchard::bundle_version_for_branch,
    fees::zip317,
    sighash::V7SignatureHashes,
    sighash_v7::V7ShieldedSighashes,
    v7::{BundleId, ShieldedBundleType, V7Fields},
};

/// The height at which [`nu9_network`] activates NU9, the block after NU8.
const NU9: u32 = NU8 + 1;

/// The number of actions [`build_with`] pads the Ironwood bundle to, more than the
/// outputs it requests so that some actions are not payments.
const PADDED_ACTIONS: u8 = 5;

/// The value each requested Ironwood output pays.
const PAYMENT: Zatoshis = Zatoshis::const_from_u64(10_000);

/// The number of requested Ironwood outputs, one per recipient.
const RECIPIENTS: u64 = 3;

/// The value of the transparent coin that funds the transaction.
const FUNDING: Zatoshis = Zatoshis::const_from_u64(1_000_000);

/// [`network`], with NU9 activated at [`NU9`].
fn nu9_network() -> LocalNetwork {
    LocalNetwork {
        nu9: Some(BlockHeight::from_u32(NU9)),
        ..network()
    }
}

/// The circuit of the Ironwood bundles of an NU9 transaction.
fn circuit_version() -> ::orchard::circuit::OrchardCircuitVersion {
    bundle_version_for_branch(BranchId::Nu9, ValuePool::Ironwood)
        .unwrap()
        .circuit_version()
}

/// A recipient of an Ironwood payment, with the keys to find it.
struct Recipient {
    fvk: FullViewingKey,
    address: Address,
}

impl Recipient {
    fn new(seed: u8) -> Self {
        let fvk = FullViewingKey::from(&SpendingKey::from_bytes([seed; 32]).unwrap());
        let address = fvk.address_at(0u32, Scope::External);
        Self { fvk, address }
    }

    fn ivk(&self) -> PreparedIncomingViewingKey {
        PreparedIncomingViewingKey::new(&self.fvk.to_ivk(Scope::External))
    }

    fn ovk(&self) -> OutgoingViewingKey {
        self.fvk.to_ovk(Scope::External)
    }
}

/// The recipients of the payments, one per requested output.
fn recipients() -> Vec<Recipient> {
    (1..=RECIPIENTS)
        .map(|seed| Recipient::new(seed.try_into().unwrap()))
        .collect()
}

/// The sender, whose outgoing viewing key every payment carries.
fn sender() -> Recipient {
    Recipient::new(0)
}

/// An opaque payload filled with a single byte.
fn payload(fill: u8) -> OpaquePayload {
    OpaquePayload::from_bytes(vec![fill; OPAQUE_PAYLOAD_LEN]).unwrap()
}

/// Opaque payloads of `payloads`, which have one length.
fn data(payloads: Vec<OpaquePayload>) -> OpaquePayloads {
    OpaquePayloads::from_payloads(NonEmpty::from_vec(payloads).unwrap())
}

/// An NU9 builder whose Ironwood bundle is padded to [`PADDED_ACTIONS`].
fn nu9_builder() -> Builder<LocalNetwork, ()> {
    Builder::new(
        nu9_network(),
        NU9.into(),
        BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: None,
            ironwood_anchor: Some(Anchor::empty_tree()),
            orchard_padding: BundlePadding::DEFAULT,
            ironwood_padding: BundlePadding {
                bundle_required: false,
                pad_to_minimum: Some(PADDED_ACTIONS),
            },
        },
    )
}

/// Builds and proves an NU9 transaction, funded by a transparent coin, that pays
/// [`PAYMENT`] to each of [`recipients`] in Ironwood with the supplied payloads,
/// and returns any rest to the transparent address.
fn build_with(output_payloads: OutputPayloads) -> (BuildResult, TxOut) {
    funded_payments(recipients(), |builder| {
        builder
            .enable_ironwood_opaque_payloads::<Infallible>(output_payloads)
            .unwrap();
    })
}

fn funded_payments(
    destinations: Vec<Recipient>,
    configure: impl FnOnce(&mut Builder<LocalNetwork, ()>),
) -> (BuildResult, TxOut) {
    let mut builder = nu9_builder();

    let mut signing_set = TransparentSigningSet::new();
    let tsk = AccountPrivKey::from_seed(&nu9_network(), &[0u8; 32], AccountId::ZERO).unwrap();
    let pubkey = signing_set.add_key(
        tsk.derive_external_secret_key(NonHardenedChildIndex::ZERO)
            .unwrap(),
    );
    let taddr = TransparentAddress::from_pubkey(&pubkey);
    let coin = TxOut::new(FUNDING, taddr.script().into());
    builder
        .add_transparent_p2pkh_input(pubkey, OutPoint::fake(), coin.clone())
        .unwrap();
    for recipient in destinations {
        builder
            .add_ironwood_output::<Infallible>(
                Some(sender().ovk()),
                recipient.address,
                PAYMENT,
                MemoBytes::empty(),
            )
            .unwrap();
    }
    configure(&mut builder);
    // One transparent input and one transparent output count as one logical action, as
    // the input alone does, so the rest does not change the fee.
    let fee = builder.get_fee(&zip317::FeeRule::standard()).unwrap();
    let paid = (PAYMENT * RECIPIENTS).unwrap();
    let rest = ((FUNDING - paid).unwrap() - fee).unwrap();
    builder.add_transparent_output(&taddr, rest).unwrap();

    let built = builder
        .mock_build(&signing_set, &[], &[], thread_rng())
        .unwrap();
    (built, coin)
}

/// Writes `tx` and reads it back as a full node does, under the NU9 branch, checking
/// that the txid and the bytes survive.
fn through_bytes(tx: &Transaction) -> Transaction {
    let mut bytes = Vec::new();
    tx.write(&mut bytes).unwrap();
    let parsed = Transaction::read(&bytes[..], BranchId::Nu9).unwrap();
    assert_eq!(parsed.txid(), tx.txid());
    let mut again = Vec::new();
    parsed.write(&mut again).unwrap();
    assert_eq!(again, bytes);
    parsed
}

/// The v7 signature digests of `tx`'s Ironwood bundle. `spent` are the coins its
/// transparent inputs spend.
fn ironwood_sighashes(tx: &Transaction, spent: &[TxOut]) -> V7ShieldedSighashes {
    let verifying = with_spent_outputs(
        tx,
        SpentOutputs {
            reads: Default::default(),
            amounts: spent.iter().map(TxOut::value).collect(),
            script_pubkeys: spent.iter().map(|c| c.script_pubkey().clone()).collect(),
        },
    );
    V7SignatureHashes::new(&verifying, &[])
        .unwrap()
        .shielded_sighashes(ShieldedBundleType::Ironwood)
        .unwrap()
}

/// Verifies the proof, the spend authorization signatures and the binding signature of
/// `tx`'s Ironwood bundle against the digests a full node computes from `tx` itself.
fn ironwood_bundle_verifies(tx: &Transaction, spent: &[TxOut], vk: &VerifyingKey) -> bool {
    let bundle = tx.ironwood_bundle().unwrap();
    let mut validator = BatchValidator::new(vk);
    validator
        .add_bundle(
            bundle,
            ironwood_sighashes(tx, spent)
                .into_orchard_digests(ValuePool::Ironwood)
                .unwrap(),
        )
        .unwrap();
    validator.validate(thread_rng())
}

/// Checks `tx` as a full node does: decoded from its bytes under NU9, its Ironwood
/// bundle verifies and it satisfies the v7 transaction rules.
fn assert_full_node_accepts(tx: &Transaction, spent: &[TxOut], vk: &VerifyingKey) -> Transaction {
    let parsed = through_bytes(tx);
    assert!(ironwood_bundle_verifies(&parsed, spent, vk));
    parsed.check_v7_transaction_rules().unwrap();
    parsed
}

/// The actions holding no requested output, given the actions that do.
fn filler_actions(n_actions: usize, payments: &[usize]) -> Vec<usize> {
    (0..n_actions).filter(|i| !payments.contains(i)).collect()
}

/// Each requested Ironwood output carries its own payload, found at the action that holds
/// its note; every other action carries the caller's filler; and the transaction is
/// accepted as a full node accepts it.
#[test]
fn v7_builder_pairs_each_payload_with_its_output() {
    let payments = [payload(0x11), payload(0x22), payload(0x33)];
    let filler = payload(0xee);
    let (built, coin) = build_with(OutputPayloads::new(
        payments.to_vec(),
        FillerPayload::Fixed(filler.clone()),
    ));
    let vk = VerifyingKey::build(circuit_version());
    let tx = assert_full_node_accepts(built.transaction(), &[coin], &vk);
    assert_eq!(tx.version(), TxVersion::V7);
    assert_eq!(
        BundleId::of_ironwood_bundle(tx.ironwood_bundle().unwrap()),
        BundleId::IRONWOOD_OPAQUE_PAYLOADS
    );

    let bundle = tx.ironwood_bundle().unwrap();
    let opaque_payloads = bundle.opaque_payloads().unwrap();
    assert_eq!(opaque_payloads.payload_count(), usize::from(PADDED_ACTIONS));
    let meta = built.ironwood_meta();
    let mut paid_actions = Vec::new();
    for (n, (recipient, expected)) in recipients().iter().zip(&payments).enumerate() {
        let index = meta.output_action_index(n).unwrap();
        paid_actions.push(index);
        assert_eq!(
            opaque_payloads.payload(index),
            Some(expected.as_bytes()),
            "output {n}"
        );
        let action = &bundle.actions()[index];
        let (note, address, _) = try_note_decryption(
            &IronwoodDomain::for_action(action),
            &recipient.ivk(),
            action,
        )
        .unwrap();
        assert_eq!(address, recipient.address);
        assert_eq!(note.value().inner(), u64::from(PAYMENT));
    }
    for index in filler_actions(opaque_payloads.payload_count(), &paid_actions) {
        assert_eq!(
            opaque_payloads.payload(index),
            Some(filler.as_bytes()),
            "action {index}"
        );
    }
}

/// An unsigned Ironwood bundle of two actions, one paying zero to a recipient, so its
/// value balance is zero and it stands alone in a transaction.
fn unsigned_ironwood_bundle(
    opaque_payloads: Option<OutputPayloads>,
) -> ::orchard::Bundle<InProgress<Unproven, UnsignedOrchard>, ZatBalance> {
    let version = BundleVersion::ironwood_v3();
    let mut builder = ::orchard::builder::Builder::new(
        BundleType::DEFAULT,
        version,
        version.default_flags(),
        Anchor::empty_tree(),
    )
    .unwrap();
    builder
        .add_output(None, recipients()[0].address, NoteValue::ZERO, [0; 512])
        .unwrap();
    if let Some(output_payloads) = opaque_payloads {
        builder.enable_opaque_payloads(output_payloads).unwrap();
    }
    builder
        .build::<ZatBalance>(thread_rng())
        .unwrap()
        .unwrap()
        .0
}

/// An NU9 transaction with `bundle` as its only bundle.
fn nu9_tx_with<A: crate::transaction::Authorization>(
    bundle: ::orchard::Bundle<A::OrchardAuth, ZatBalance>,
) -> TransactionData<A> {
    TransactionData::from_parts_v7(
        BranchId::Nu9,
        0,
        (NU9 + 1).into(),
        None,
        None,
        None,
        Some(bundle),
        V7Fields::default(),
    )
    .unwrap()
}

/// The v7 signature digests of the Ironwood bundle `unsigned` alone in a transaction, as
/// the signer computes them.
fn signer_sighashes(
    unsigned: &::orchard::Bundle<InProgress<Unproven, UnsignedOrchard>, ZatBalance>,
) -> V7ShieldedSighashes {
    let tx = nu9_tx_with::<Unauthorized>(unsigned.clone());
    V7SignatureHashes::new(&tx, &[])
        .unwrap()
        .shielded_sighashes(ShieldedBundleType::Ironwood)
        .unwrap()
}

type ProvenUnsigned = ::orchard::Bundle<InProgress<::orchard::Proof, UnsignedOrchard>, ZatBalance>;

/// Signs `proven` with `sighashes` and freezes it, alone, into an NU9 transaction.
fn sign(proven: ProvenUnsigned, sighashes: V7ShieldedSighashes) -> Transaction {
    let signed = proven
        .apply_signatures(
            thread_rng(),
            sighashes.into_orchard_digests(ValuePool::Ironwood).unwrap(),
            &[],
        )
        .unwrap();
    nu9_tx_with::<Authorized>(signed).freeze().unwrap()
}

fn prove(
    unsigned: ::orchard::Bundle<InProgress<Unproven, UnsignedOrchard>, ZatBalance>,
) -> ProvenUnsigned {
    unsigned
        .create_proof(
            cached_orchard_proving_key(circuit_version()).unwrap(),
            thread_rng(),
        )
        .unwrap()
}

/// The signer and a full node agree on what an opaque payload bundle's signatures sign. A
/// transaction is built with opaque payloads (by the transaction builder, and by attaching
/// it to an unsigned bundle with `with_opaque_payloads`), proven, signed over the v7 digests of
/// that same transaction, frozen, written and read back under NU9, and then verifies
/// (proof, spend authorization and binding signatures) against the digests computed from
/// the parsed bytes, and passes the v7 rules. Signed over the digests of the same bundle
/// without opaque payloads, which name bundle `(4, 0)`, it fails.
#[test]
fn signed_opaque_payload_transaction_verifies_as_a_full_node_checks_it() {
    let vk = VerifyingKey::build(circuit_version());

    // Through the transaction builder.
    let (built, coin) = build_with(OutputPayloads::new(
        vec![payload(1), payload(2), payload(3)],
        FillerPayload::Random,
    ));
    assert_full_node_accepts(built.transaction(), &[coin], &vk);

    // Through `with_opaque_payloads` on an unsigned bundle.
    let plain = unsigned_ironwood_bundle(None);
    let opaque_payloads = data(vec![payload(0xa5), payload(0x5a)]);
    let with_opaque_payloads = plain
        .clone()
        .with_opaque_payloads(opaque_payloads.clone())
        .unwrap();
    let sighashes = signer_sighashes(&with_opaque_payloads);
    let plain_sighashes = signer_sighashes(&plain);
    assert_ne!(sighashes, plain_sighashes);
    let proven = prove(with_opaque_payloads);

    let tx = sign(proven.clone(), sighashes);
    let parsed = assert_full_node_accepts(&tx, &[], &vk);
    assert_eq!(
        parsed.ironwood_bundle().unwrap().opaque_payloads(),
        Some(&opaque_payloads)
    );
    assert_eq!(
        BundleId::of_ironwood_bundle(parsed.ironwood_bundle().unwrap()),
        BundleId::IRONWOOD_OPAQUE_PAYLOADS
    );

    // The same bundle signed over the digests of its `(4, 0)` form.
    let wrongly_signed = sign(proven, plain_sighashes);
    let parsed = through_bytes(&wrongly_signed);
    assert!(!ironwood_bundle_verifies(&parsed, &[], &vk));
}

/// The opaque payloads are not inputs to the proof. After one opaque payload byte of a proven and
/// signed transaction changes, the proof still verifies against the unchanged public
/// inputs, but the txid changes and every original signature fails; signing again,
/// without proving again, makes the transaction valid.
#[test]
fn opaque_payloads_are_bound_by_signatures_not_by_the_proof() {
    let vk = VerifyingKey::build(circuit_version());
    // Prove the bundle first and attach the payloads before signing.
    let plain = unsigned_ironwood_bundle(None);
    let opaque_payloads = data(vec![payload(0x0d), payload(0x0e)]);
    let unsigned = plain
        .clone()
        .with_opaque_payloads(opaque_payloads.clone())
        .unwrap();
    let proven_plain = prove(plain.clone());

    let original_sighashes = signer_sighashes(&unsigned);
    let original = sign(
        proven_plain
            .clone()
            .with_opaque_payloads(opaque_payloads)
            .unwrap(),
        original_sighashes,
    );
    assert_full_node_accepts(&original, &[], &vk);
    let original_bundle = original.ironwood_bundle().unwrap();

    // Change one opaque payload byte, keeping the proof and the signatures.
    let mut payloads = original_bundle
        .opaque_payloads()
        .unwrap()
        .payloads()
        .map(|bytes| OpaquePayload::from_bytes(bytes.to_vec()).unwrap())
        .collect::<Vec<_>>();
    let mut bytes = payloads[0].as_bytes().to_vec();
    bytes[0] ^= 1;
    payloads[0] = OpaquePayload::from_bytes(bytes).unwrap();
    let changed = data(payloads);
    let tampered = nu9_tx_with::<Authorized>(
        with_opaque_payloads_unchecked(original_bundle.clone(), changed.clone()).unwrap(),
    )
    .freeze()
    .unwrap();
    let tampered = through_bytes(&tampered);
    let tampered_bundle = tampered.ironwood_bundle().unwrap();

    // (a) The proof verifies against the unchanged public inputs.
    assert_eq!(
        tampered_bundle.authorization().proof().as_ref(),
        original_bundle.authorization().proof().as_ref()
    );
    tampered_bundle.verify_proof(&vk).unwrap();

    // (b) The txid changes.
    assert_ne!(tampered.txid(), original.txid());

    // (c) Every original signature fails against the new digests.
    let sighashes = ironwood_sighashes(&tampered, &[]);
    for (index, (action, digest)) in tampered_bundle
        .actions()
        .iter()
        .zip(sighashes.spend_auth())
        .enumerate()
    {
        assert!(
            action.rk().verify(digest, action.authorization()).is_err(),
            "spend authorization signature {index}"
        );
    }
    assert!(
        tampered_bundle
            .binding_validating_key()
            .verify(
                &sighashes.binding(),
                tampered_bundle.authorization().binding_signature()
            )
            .is_err()
    );
    assert!(!ironwood_bundle_verifies(&tampered, &[], &vk));

    // (d) Signing again without proving again makes it valid.
    let resigned = sign(
        proven_plain.with_opaque_payloads(changed.clone()).unwrap(),
        signer_sighashes(&plain.with_opaque_payloads(changed.clone()).unwrap()),
    );
    let resigned = assert_full_node_accepts(&resigned, &[], &vk);
    let resigned_bundle = resigned.ironwood_bundle().unwrap();
    assert_eq!(resigned_bundle.opaque_payloads(), Some(&changed));
    assert_eq!(
        resigned_bundle.authorization().proof().as_ref(),
        original_bundle.authorization().proof().as_ref()
    );
    assert_eq!(resigned.txid(), tampered.txid());
}

/// A wallet-selected branch ID that this code does not know signs under NU8 rules, which
/// have no opaque payload variant, so an NU9 build with opaque payloads cannot switch to one: the
/// build is refused before anything is proven or signed.
#[cfg(all(feature = "circuits", feature = "wallet"))]
#[test]
fn opaque_payloads_builds_refuse_an_unfamiliar_branch_id() {
    use crate::transaction::TransactionBranch;

    /// A branch ID this code does not know, read under NU8 rules.
    const UNFAMILIAR_BRANCH_ID: u32 = 0x1234_5678;

    let mut builder = nu9_builder();
    builder
        .enable_ironwood_opaque_payloads::<Infallible>(OutputPayloads::new(
            vec![],
            FillerPayload::Random,
        ))
        .unwrap();
    builder
        .add_ironwood_output::<Infallible>(
            Some(sender().ovk()),
            recipients()[0].address,
            PAYMENT,
            MemoBytes::empty(),
        )
        .unwrap();
    let unfamiliar = TransactionBranch::compatible_nu8(UNFAMILIAR_BRANCH_ID).unwrap();
    assert_eq!(unfamiliar.rules(), BranchId::Nu8);
    assert_matches!(
        builder.build_on_branch(
            unfamiliar,
            &TransparentSigningSet::new(),
            &[],
            &[],
            thread_rng(),
            &::sapling::prover::mock::MockSpendProver,
            &::sapling::prover::mock::MockOutputProver,
            &zip317::FeeRule::standard(),
        ),
        Err(Error::TargetIncompatible(
            BranchId::Nu8,
            TxVersion::V7,
            None
        ))
    );
}

fn reward_builder(output_payloads: OutputPayloads) -> Builder<LocalNetwork, ()> {
    let mut builder = Builder::new(
        nu9_network(),
        NU9.into(),
        BuildConfig::V7Coinbase(V7CoinbaseConfig::new(PAYMENT, vec![], Zatoshis::ZERO)),
    );
    builder
        .enable_ironwood_opaque_payloads::<Infallible>(output_payloads)
        .unwrap();
    builder
        .add_ironwood_output::<Infallible>(
            Some(OutgoingViewingKey::from([0u8; 32])),
            Recipient::new(1).address,
            PAYMENT,
            MemoBytes::empty(),
        )
        .unwrap();
    builder
}

/// A miner can attach opaque bytes to an ordinary recoverable Ironwood reward.
#[test]
fn signed_coinbase_with_opaque_payloads_verifies() {
    let payload = payload(0xa5);
    let output_payloads = OutputPayloads::new(vec![payload.clone()], FillerPayload::Random);
    let tx = super::build_coinbase(reward_builder(output_payloads)).unwrap();
    let parsed = assert_full_node_accepts(&tx, &[], &VerifyingKey::build(circuit_version()));
    assert!(parsed.is_coinbase());
    let bundle = parsed.ironwood_bundle().unwrap();
    assert_eq!(
        bundle.opaque_payloads().unwrap().payload(0),
        Some(payload.as_bytes())
    );
    let (note, recipient, _) = bundle
        .recover_output_with_ovk(0, &OutgoingViewingKey::from([0u8; 32]))
        .unwrap();
    assert_eq!(recipient, Recipient::new(1).address);
    assert_eq!(note.value().inner(), u64::from(PAYMENT));
}

/// Check activation, pool, transaction version, PCZT support and the payload size bound.
#[test]
fn builders_refuse_opaque_payloads_where_it_is_invalid() {
    let output_payloads =
        || -> OutputPayloads { OutputPayloads::new(vec![], FillerPayload::Random) };

    // NU8.
    let mut nu8 = Builder::new(
        nu9_network(),
        NU8.into(),
        BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: None,
            ironwood_anchor: Some(Anchor::empty_tree()),
            orchard_padding: BundlePadding::DEFAULT,
            ironwood_padding: BundlePadding::DEFAULT,
        },
    );
    assert_matches!(
        nu8.enable_ironwood_opaque_payloads::<Infallible>(output_payloads()),
        Err(Error::IronwoodOpaquePayloads(
            IronwoodOpaquePayloadError::Inactive(BranchId::Nu8)
        ))
    );

    // The Orchard pool.
    let orchard_version = BundleVersion::orchard_v3();
    let mut orchard = ::orchard::builder::Builder::new(
        BundleType::DEFAULT,
        orchard_version,
        orchard_version.default_flags(),
        Anchor::empty_tree(),
    )
    .unwrap();
    assert_matches!(
        orchard.enable_opaque_payloads(output_payloads()),
        Err(BuildError::OpaquePayloadsNotSupported)
    );

    // v6, proposed before or after opaque payloads are enabled.
    let mut v6 = nu9_builder();
    v6.propose_version::<Infallible>(TxVersion::V6).unwrap();
    assert_matches!(
        v6.enable_ironwood_opaque_payloads::<Infallible>(output_payloads()),
        Err(Error::IronwoodOpaquePayloads(
            IronwoodOpaquePayloadError::RequiresV7(TxVersion::V6)
        ))
    );
    let mut v6 = nu9_builder();
    v6.enable_ironwood_opaque_payloads::<Infallible>(output_payloads())
        .unwrap();
    assert_matches!(
        v6.propose_version::<Infallible>(TxVersion::V6),
        Err(Error::IronwoodOpaquePayloads(
            IronwoodOpaquePayloadError::RequiresV7(TxVersion::V6)
        ))
    );

    // A PCZT, from the transaction builder and from the Ironwood builder.
    let mut pczt = nu9_builder();
    pczt.enable_ironwood_opaque_payloads::<Infallible>(output_payloads())
        .unwrap();
    assert_matches!(
        pczt.build_for_pczt(thread_rng(), &zip317::FeeRule::standard()),
        Err(Error::IronwoodOpaquePayloads(
            IronwoodOpaquePayloadError::Pczt
        ))
    );
    let version = BundleVersion::ironwood_v3();
    let mut ironwood = ::orchard::builder::Builder::new(
        BundleType::DEFAULT,
        version,
        version.default_flags(),
        Anchor::empty_tree(),
    )
    .unwrap();
    ironwood.enable_opaque_payloads(output_payloads()).unwrap();
    assert_matches!(
        ironwood.build_for_pczt(thread_rng()),
        Err(BuildError::OpaquePayloadsInPczt)
    );

    // A requested output without a payload stops the build.
    let mut missing = unsigned_builder_with_output();
    missing.enable_opaque_payloads(output_payloads()).unwrap();
    assert_matches!(
        missing.build::<ZatBalance>(thread_rng()),
        Err(BuildError::PayloadCountMismatch { .. })
    );
}

/// An Ironwood builder with one zero-valued output.
fn unsigned_builder_with_output() -> ::orchard::builder::Builder {
    let version = BundleVersion::ironwood_v3();
    let mut builder = ::orchard::builder::Builder::new(
        BundleType::DEFAULT,
        version,
        version.default_flags(),
        Anchor::empty_tree(),
    )
    .unwrap();
    builder
        .add_output(None, recipients()[0].address, NoteValue::ZERO, [0; 512])
        .unwrap();
    builder
}

/// A full node's view of an Ironwood bundle is the one its signatures sign: the bundle
/// identifier in the digests follows the opaque payloads.
#[test]
fn opaque_payloads_change_the_signed_bundle_identifier() {
    let plain = unsigned_ironwood_bundle(None);
    let with_opaque_payloads = plain
        .clone()
        .with_opaque_payloads(data(vec![payload(0), payload(0)]))
        .unwrap();
    // Opaque payloads make the bundle `(4, 2)`, which every digest names.
    let plain_sighashes = signer_sighashes(&plain);
    let sighashes = signer_sighashes(&with_opaque_payloads);
    for (a, b) in plain_sighashes
        .spend_auth()
        .iter()
        .zip(sighashes.spend_auth())
    {
        assert_ne!(a, b);
    }
    assert_ne!(plain_sighashes.binding(), sighashes.binding());
}

/// The fee of a transaction with the opaque payload variant pays, for each Ironwood action,
/// one more logical action per started 500 bytes of its payload.
#[test]
fn fee_counts_each_payload_chunk() {
    let fee = |enabled: bool| {
        let mut builder = nu9_builder();
        if enabled {
            builder
                .enable_ironwood_opaque_payloads::<Infallible>(OutputPayloads::new(
                    vec![],
                    FillerPayload::Random,
                ))
                .unwrap();
        }
        for recipient in recipients() {
            builder
                .add_ironwood_output::<Infallible>(
                    None,
                    recipient.address,
                    PAYMENT,
                    MemoBytes::empty(),
                )
                .unwrap();
        }
        builder.get_fee(&zip317::FeeRule::standard()).unwrap()
    };
    let paying_for = |logical_per_action: usize| {
        (zip317::MARGINAL_FEE * (usize::from(PADDED_ACTIONS) * logical_per_action)).unwrap()
    };
    assert_eq!(fee(false), paying_for(1));
    assert_eq!(fee(true), paying_for(5));
}
#[test]
fn built_transactions_pay_for_each_payload_chunk() {
    /// The logical actions of the transparent input and its change output together.
    const TRANSPARENT_LOGICAL_ACTIONS: usize = 1;
    /// The fill byte of every requested payload.
    const FILL: u8 = 0x27;
    let vk = VerifyingKey::build(circuit_version());
    let chunks = 4;
    let requested = (0..RECIPIENTS).map(|_| payload(FILL)).collect();
    let (built, coin) = build_with(OutputPayloads::new(requested, FillerPayload::Random));
    let tx = assert_full_node_accepts(built.transaction(), &[coin], &vk);
    let bundle = tx.ironwood_bundle().unwrap();
    for (i, recipient) in recipients().iter().enumerate() {
        let index = built.ironwood_meta().output_action_index(i).unwrap();
        assert_eq!(
            bundle.opaque_payloads().unwrap().payload(index),
            Some(&[FILL; OPAQUE_PAYLOAD_LEN][..])
        );
        let action = &bundle.actions()[index];
        let (note, address, _) = try_note_decryption(
            &IronwoodDomain::for_action(action),
            &recipient.ivk(),
            action,
        )
        .unwrap();
        assert_eq!(address, recipient.address);
        assert_eq!(note.value().inner(), u64::from(PAYMENT));
    }
    let logical_actions = TRANSPARENT_LOGICAL_ACTIONS + usize::from(PADDED_ACTIONS) * (1 + chunks);
    assert_eq!(
        tx.fee_paid(|_| -> Result<_, zcash_protocol::value::BalanceError> {
            unreachable!("a v7 transaction states its fee")
        }),
        Ok(Some((zip317::MARGINAL_FEE * logical_actions).unwrap())),
    );
}

#[cfg(feature = "regtest-mlkem")]
#[test]
fn regtest_hybrid_signed_payments_restore_from_seed() {
    use ::orchard::regtest_mlkem::{Receiver, account, recover};
    let mut receivers = vec![];
    let destinations = (0..3)
        .map(|index| {
            let (sk, kem) = account(&[9; 32], index).unwrap();
            let fvk = FullViewingKey::from(&sk);
            let address = fvk.address_at(0u32, Scope::External);
            receivers.push(Some(Receiver::hybrid(&kem.receiver(address)).unwrap()));
            Recipient { fvk, address }
        })
        .collect();
    let (built, coin) = funded_payments(destinations, |builder| {
        builder
            .enable_regtest_hybrid::<Infallible>(&receivers)
            .unwrap();
        assert!(
            builder
                .enable_ironwood_opaque_payloads::<Infallible>(OutputPayloads::new(
                    vec![],
                    FillerPayload::Random
                ))
                .is_err()
        );
    });
    let tx = assert_full_node_accepts(
        built.transaction(),
        &[coin],
        &VerifyingKey::build(circuit_version()),
    );
    let bundle = tx.ironwood_bundle().unwrap();
    let entries = bundle.opaque_payloads().unwrap();
    for index in 0..3 {
        let (sk, kem) = account(&[9; 32], index).unwrap();
        let fvk = FullViewingKey::from(&sk);
        let ivk = PreparedIncomingViewingKey::new(&fvk.to_ivk(Scope::External));
        let mut found = 0;
        for (action, payload) in bundle.actions().iter().zip(entries.payloads()) {
            assert!(
                try_note_decryption(&IronwoodDomain::for_action(action), &ivk, action).is_none()
            );
            let Some((note, address, memo)) = kem.decrypt(&ivk, action, payload) else {
                continue;
            };
            found += 1;
            assert_eq!(note.value().inner(), PAYMENT.into_u64());
            assert_eq!(address, fvk.address_at(0u32, Scope::External));
            assert_eq!(
                recover(&sender().ovk(), action, payload).unwrap(),
                (note, address, memo)
            );
            let (_, other) = account(&[8; 32], index).unwrap();
            assert!(other.decrypt(&ivk, action, payload).is_none());
            assert!(kem.decrypt(&sender().ivk(), action, payload).is_none());
            for pos in [0, 1567, 1568, 1599] {
                let mut changed = payload.to_vec();
                changed[pos] ^= 1;
                assert!(kem.decrypt(&ivk, action, &changed).is_none());
                assert!(recover(&sender().ovk(), action, &changed).is_none());
            }
        }
        assert_eq!(found, 1);
    }
}
