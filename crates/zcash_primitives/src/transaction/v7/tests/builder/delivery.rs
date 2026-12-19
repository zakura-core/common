//! Building v7 transactions with an Ironwood bundle of the delivery variant ([ZIP 248]
//! bundle `(4, 2)`), and checking them as a full node does: decode the bytes, verify the
//! proof and every signature against the v7 signature digests, and check the rules.
//!
//! [ZIP 248]: https://zips.z.cash/zip-0248

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use core::convert::Infallible;

use assert_matches::assert_matches;
use nonempty::NonEmpty;
use rand::{Rng, rng as thread_rng};

use ::orchard::{
    Address, Anchor, Note, ValuePool,
    builder::{
        BuildError, BundleType, InProgress, Unauthorized as UnsignedOrchard, Unproven,
        delivery::{
            DeliveryContext, DeliveryOutput, DeliveryScheme, DeliverySchemeError, FixedEntries,
            NonPaymentEntry, OutputRole,
        },
    },
    bundle::{
        BatchValidator, BundleVersion,
        delivery::{DeliveryEntry, DeliveryError, DeliveryLen, MAX_DELIVERY_LEN, OpaquePayloads},
        testing::with_delivery_unchecked,
    },
    circuit::VerifyingKey,
    keys::{FullViewingKey, OutgoingViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
    note::ExtractedNoteCommitment,
    note_encryption::{
        HybridContext, HybridContribution, IronwoodDomain, try_hybrid_note_decryption,
        try_hybrid_output_recovery,
    },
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
        BuildConfig, BuildResult, Builder, BundlePadding, Error, IronwoodDeliveryError,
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

/// The length of an ML-KEM-768 ciphertext, which pays for four logical actions.
const KEM_CIPHERTEXT_LEN: usize = 1088;

/// A delivery entry of `len` bytes, each `fill`.
fn entry(len: usize, fill: u8) -> DeliveryEntry {
    DeliveryEntry::from_bytes(vec![fill; len]).unwrap()
}

/// Delivery data of `entries`, which have one length.
fn data(entries: Vec<DeliveryEntry>) -> OpaquePayloads {
    OpaquePayloads::from_entries(NonEmpty::from_vec(entries).unwrap()).unwrap()
}

/// The entry length of `len` bytes.
fn delivery_len(len: usize) -> DeliveryLen {
    DeliveryLen::new(len).unwrap()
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
/// [`PAYMENT`] to each of [`recipients`] in Ironwood with `scheme` making the delivery
/// data, and returns any rest to the transparent address.
fn build_with(scheme: Box<dyn DeliveryScheme>) -> (BuildResult, TxOut) {
    let mut builder = nu9_builder();
    builder
        .enable_ironwood_delivery::<Infallible>(scheme)
        .unwrap();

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
    for recipient in recipients() {
        builder
            .add_ironwood_output::<Infallible>(
                Some(sender().ovk()),
                recipient.address,
                PAYMENT,
                MemoBytes::empty(),
            )
            .unwrap();
    }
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
fn non_payment_actions(n_actions: usize, payments: &[usize]) -> Vec<usize> {
    (0..n_actions).filter(|i| !payments.contains(i)).collect()
}

/// Each requested Ironwood output carries its own entry, found at the action that holds
/// its note; every other action carries the caller's filler; and the transaction is
/// accepted as a full node accepts it.
#[test]
fn v7_builder_delivers_each_entry_with_its_output() {
    let payments = [
        entry(KEM_CIPHERTEXT_LEN, 0x11),
        entry(KEM_CIPHERTEXT_LEN, 0x22),
        entry(KEM_CIPHERTEXT_LEN, 0x33),
    ];
    let filler = entry(KEM_CIPHERTEXT_LEN, 0xee);
    let (built, coin) = build_with(Box::new(
        FixedEntries::new(
            delivery_len(KEM_CIPHERTEXT_LEN),
            payments.to_vec(),
            NonPaymentEntry::Fixed(filler.clone()),
        )
        .unwrap(),
    ));
    let vk = VerifyingKey::build(circuit_version());
    let tx = assert_full_node_accepts(built.transaction(), &[coin], &vk);
    assert_eq!(tx.version(), TxVersion::V7);
    assert_eq!(
        BundleId::of_ironwood_bundle(tx.ironwood_bundle().unwrap()),
        BundleId::IRONWOOD_DELIVERY
    );

    let bundle = tx.ironwood_bundle().unwrap();
    let delivery = bundle.delivery().unwrap();
    assert_eq!(delivery.num_entries(), usize::from(PADDED_ACTIONS));
    let meta = built.ironwood_meta();
    let mut paid_actions = Vec::new();
    for (n, (recipient, expected)) in recipients().iter().zip(&payments).enumerate() {
        let index = meta.output_action_index(n).unwrap();
        paid_actions.push(index);
        assert_eq!(
            delivery.entry(index),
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
    for index in non_payment_actions(delivery.num_entries(), &paid_actions) {
        assert_eq!(
            delivery.entry(index),
            Some(filler.as_bytes()),
            "action {index}"
        );
    }
}

/// The secret the toy scheme contributes to every hybrid output, standing in for a key
/// encapsulation shared secret that only the sender and the recipient know.
const TOY_SECRET: [u8; 32] = [0x5a; 32];
/// The public context the toy scheme binds into every hybrid output.
const TOY_CONTEXT: &[u8] = b"toy delivery scheme";
/// The length of each of the toy scheme's entries, payment or not.
const TOY_ENTRY_LEN: usize = 32;

fn toy_context() -> HybridContext {
    HybridContext::new(TOY_CONTEXT.to_vec()).unwrap()
}

/// A toy hybrid scheme: each requested output, except those listed in `legacy`, gets a
/// fresh random entry (standing in for a key encapsulation) and contributes
/// [`TOY_SECRET`] with [`TOY_CONTEXT`]. Legacy outputs keep the native encryption. Every
/// action gets a random entry of the same length, so payments look like the rest.
#[derive(Debug)]
struct ToyScheme {
    legacy: Vec<usize>,
}

impl DeliveryScheme for ToyScheme {
    fn entry_len(&self) -> DeliveryLen {
        delivery_len(TOY_ENTRY_LEN)
    }

    fn deliver(
        &mut self,
        ctx: &DeliveryContext<'_>,
        rng: &mut dyn Rng,
    ) -> Result<DeliveryOutput, DeliverySchemeError> {
        let mut bytes = [0; TOY_ENTRY_LEN];
        rng.fill_bytes(&mut bytes);
        let entry = DeliveryEntry::from_bytes(bytes.to_vec())?;
        match ctx.role {
            OutputRole::Requested { index } if !self.legacy.contains(&index) => {
                Ok(DeliveryOutput::hybrid(
                    entry,
                    HybridContribution::from_bytes(TOY_SECRET),
                    toy_context(),
                ))
            }
            _ => Ok(DeliveryOutput::entry_only(entry)),
        }
    }
}

/// The recipient's side of the toy scheme.
fn toy_decrypt<T>(
    recipient: &Recipient,
    action: &::orchard::Action<T>,
    entry: &[u8],
) -> Option<(Note, Address, [u8; 512])> {
    try_hybrid_note_decryption(
        &recipient.ivk(),
        action,
        entry,
        &HybridContribution::from_bytes(TOY_SECRET),
        &toy_context(),
    )
}

/// The sender's side of the toy scheme, recovering an output with its outgoing viewing
/// key.
fn toy_recover<T>(
    sender: &Recipient,
    action: &::orchard::Action<T>,
    entry: &[u8],
) -> Option<(Note, Address, [u8; 512])> {
    try_hybrid_output_recovery(&sender.ovk(), action, entry, &toy_context())
}

/// Hybrid encryption carries a toy scheme end to end: each recipient decrypts its note
/// only with the scheme's secret and the entry its action carries, the sender
/// recovers it with its outgoing viewing key, an ECDH-only output in the same bundle
/// decrypts as usual, and altering an entry defeats both.
#[test]
fn toy_hybrid_scheme_round_trips() {
    const LEGACY: usize = 1;
    let (built, coin) = build_with(Box::new(ToyScheme {
        legacy: vec![LEGACY],
    }));
    let vk = VerifyingKey::build(circuit_version());
    let tx = assert_full_node_accepts(built.transaction(), &[coin], &vk);
    let bundle = tx.ironwood_bundle().unwrap();
    let delivery = bundle.delivery().unwrap();
    assert_eq!(delivery.entry_len(), delivery_len(TOY_ENTRY_LEN));

    for (n, recipient) in recipients().iter().enumerate() {
        let index = built.ironwood_meta().output_action_index(n).unwrap();
        let action = &bundle.actions()[index];
        let entry = delivery.entry(index).unwrap();
        let native = try_note_decryption(
            &IronwoodDomain::for_action(action),
            &recipient.ivk(),
            action,
        );
        if n == LEGACY {
            // The ECDH-only output decrypts and recovers as normal.
            let (note, address, _) = native.unwrap();
            assert_eq!(address, recipient.address);
            assert_eq!(note.value().inner(), u64::from(PAYMENT));
            assert!(
                zcash_note_encryption::try_output_recovery_with_ovk(
                    &IronwoodDomain::for_action(action),
                    &sender().ovk(),
                    action,
                    action.cv_net(),
                    &action.encrypted_note().out_ciphertext,
                )
                .is_some()
            );
            continue;
        }
        // The hybrid output needs the scheme's key.
        assert!(native.is_none(), "output {n} decrypts without the entry");
        let (note, address, _) = toy_decrypt(recipient, action, entry).unwrap();
        assert_eq!(address, recipient.address);
        assert_eq!(note.value().inner(), u64::from(PAYMENT));
        let (recovered, to, _) = toy_recover(&sender(), action, entry).unwrap();
        assert_eq!(to, recipient.address);
        assert_eq!(
            ExtractedNoteCommitment::from(recovered.commitment()),
            ExtractedNoteCommitment::from(note.commitment())
        );

        // Another recipient's keys find nothing.
        let other = &recipients()[(n + 1) % recipients().len()];
        assert!(toy_decrypt(other, action, entry).is_none());

        // Altering the entry defeats both the recipient and the sender.
        let mut altered = entry.to_vec();
        altered[0] ^= 1;
        assert!(toy_decrypt(recipient, action, &altered).is_none());
        assert!(toy_recover(&sender(), action, &altered).is_none());
    }
}

/// An unsigned Ironwood bundle of two actions, one paying zero to a recipient, so its
/// value balance is zero and it stands alone in a transaction.
fn unsigned_ironwood_bundle(
    delivery: Option<Box<dyn DeliveryScheme>>,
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
    if let Some(scheme) = delivery {
        builder.enable_delivery(scheme).unwrap();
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

/// The length of the entries of the signed transactions.
const SIGNED_ENTRY_LEN: usize = 16;

/// The signer and a full node agree on what a delivery bundle's signatures sign. A
/// transaction is built with delivery data (by the transaction builder, and by attaching
/// it to an unsigned bundle with `with_delivery`), proven, signed over the v7 digests of
/// that same transaction, frozen, written and read back under NU9, and then verifies
/// (proof, spend authorization and binding signatures) against the digests computed from
/// the parsed bytes, and passes the v7 rules. Signed over the digests of the same bundle
/// without delivery data, which name bundle `(4, 0)`, it fails.
#[test]
fn signed_delivery_transaction_verifies_as_a_full_node_checks_it() {
    let vk = VerifyingKey::build(circuit_version());

    // Through the transaction builder.
    let (built, coin) = build_with(Box::new(
        FixedEntries::new(
            delivery_len(SIGNED_ENTRY_LEN),
            vec![
                entry(SIGNED_ENTRY_LEN, 1),
                entry(SIGNED_ENTRY_LEN, 2),
                entry(SIGNED_ENTRY_LEN, 3),
            ],
            NonPaymentEntry::Random,
        )
        .unwrap(),
    ));
    assert_full_node_accepts(built.transaction(), &[coin], &vk);

    // Through `with_delivery` on an unsigned bundle.
    let plain = unsigned_ironwood_bundle(None);
    let delivery = data(vec![
        entry(SIGNED_ENTRY_LEN, 0xa5),
        entry(SIGNED_ENTRY_LEN, 0x5a),
    ]);
    let with_delivery = plain.clone().with_delivery(delivery.clone()).unwrap();
    let sighashes = signer_sighashes(&with_delivery);
    let plain_sighashes = signer_sighashes(&plain);
    assert_ne!(sighashes, plain_sighashes);
    let proven = prove(with_delivery);

    let tx = sign(proven.clone(), sighashes);
    let parsed = assert_full_node_accepts(&tx, &[], &vk);
    assert_eq!(
        parsed.ironwood_bundle().unwrap().delivery(),
        Some(&delivery)
    );
    assert_eq!(
        BundleId::of_ironwood_bundle(parsed.ironwood_bundle().unwrap()),
        BundleId::IRONWOOD_DELIVERY
    );

    // The same bundle signed over the digests of its `(4, 0)` form.
    let wrongly_signed = sign(proven, plain_sighashes);
    let parsed = through_bytes(&wrongly_signed);
    assert!(!ironwood_bundle_verifies(&parsed, &[], &vk));
}

/// The delivery data is no input to the proof. After one delivery byte of a proven and
/// signed transaction changes, the proof still verifies against the unchanged public
/// inputs, but the txid changes and every original signature fails; signing again,
/// without proving again, makes the transaction valid.
#[test]
fn delivery_data_is_bound_by_signatures_not_by_the_proof() {
    let vk = VerifyingKey::build(circuit_version());
    const LEN: usize = 32;
    // A bundle proven without delivery data, which is attached afterwards: a bundle that
    // already has delivery data refuses new data, because hybrid notes are bound to it.
    let plain = unsigned_ironwood_bundle(None);
    let delivery = data(vec![entry(LEN, 0x0d), entry(LEN, 0x0e)]);
    let unsigned = plain.clone().with_delivery(delivery.clone()).unwrap();
    let proven_plain = prove(plain.clone());

    let original_sighashes = signer_sighashes(&unsigned);
    let original = sign(
        proven_plain.clone().with_delivery(delivery).unwrap(),
        original_sighashes,
    );
    assert_full_node_accepts(&original, &[], &vk);
    let original_bundle = original.ironwood_bundle().unwrap();

    // Change one delivery byte, keeping the proof and the signatures.
    let mut entries = original_bundle
        .delivery()
        .unwrap()
        .entries()
        .map(|bytes| DeliveryEntry::from_bytes(bytes.to_vec()).unwrap())
        .collect::<Vec<_>>();
    let mut bytes = entries[0].as_bytes().to_vec();
    bytes[0] ^= 1;
    entries[0] = DeliveryEntry::from_bytes(bytes).unwrap();
    let changed = data(entries);
    let tampered = nu9_tx_with::<Authorized>(
        with_delivery_unchecked(original_bundle.clone(), changed.clone()).unwrap(),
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
        proven_plain.with_delivery(changed.clone()).unwrap(),
        signer_sighashes(&plain.with_delivery(changed.clone()).unwrap()),
    );
    let resigned = assert_full_node_accepts(&resigned, &[], &vk);
    let resigned_bundle = resigned.ironwood_bundle().unwrap();
    assert_eq!(resigned_bundle.delivery(), Some(&changed));
    assert_eq!(
        resigned_bundle.authorization().proof().as_ref(),
        original_bundle.authorization().proof().as_ref()
    );
    assert_eq!(resigned.txid(), tampered.txid());
}

/// A wallet-selected branch ID that this code does not know signs under NU8 rules, which
/// have no delivery variant, so an NU9 build with delivery data cannot switch to one: the
/// build is refused before anything is proven or signed.
#[cfg(all(feature = "circuits", feature = "wallet"))]
#[test]
fn delivery_builds_refuse_an_unfamiliar_branch_id() {
    use crate::transaction::TransactionBranch;

    /// A branch ID this code does not know, read under NU8 rules.
    const UNFAMILIAR_BRANCH_ID: u32 = 0x1234_5678;

    let mut builder = nu9_builder();
    builder
        .enable_ironwood_delivery::<Infallible>(Box::new(
            FixedEntries::new(DeliveryLen::MIN, vec![], NonPaymentEntry::Random).unwrap(),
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

fn reward_builder(scheme: Box<dyn DeliveryScheme>) -> Builder<LocalNetwork, ()> {
    let mut builder = Builder::new(
        nu9_network(),
        NU9.into(),
        BuildConfig::V7Coinbase(V7CoinbaseConfig::new(PAYMENT, vec![], Zatoshis::ZERO)),
    );
    builder
        .enable_ironwood_delivery::<Infallible>(scheme)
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

#[test]
fn coinbase_rejects_hybrid_note_encryption() {
    let builder = reward_builder(Box::new(ToyScheme { legacy: vec![] }));
    assert_matches!(
        super::build_coinbase(builder),
        Err(Error::IronwoodBuild(BuildError::HybridCoinbase))
    );
}

/// A miner can attach opaque bytes to an ordinary recoverable Ironwood reward.
#[test]
fn signed_coinbase_with_delivery_verifies() {
    let payload = entry(1, 0xa5);
    let scheme = FixedEntries::new(
        delivery_len(1),
        vec![payload.clone()],
        NonPaymentEntry::Random,
    )
    .unwrap();
    let tx = super::build_coinbase(reward_builder(Box::new(scheme))).unwrap();
    let parsed = assert_full_node_accepts(&tx, &[], &VerifyingKey::build(circuit_version()));
    assert!(parsed.is_coinbase());
    let bundle = parsed.ironwood_bundle().unwrap();
    assert_eq!(
        bundle.delivery().unwrap().entry(0),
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
fn builders_refuse_delivery_where_it_is_invalid() {
    let scheme = || -> Box<dyn DeliveryScheme> {
        Box::new(FixedEntries::new(DeliveryLen::MIN, vec![], NonPaymentEntry::Random).unwrap())
    };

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
        nu8.enable_ironwood_delivery::<Infallible>(scheme()),
        Err(Error::IronwoodDelivery(IronwoodDeliveryError::Inactive(
            BranchId::Nu8
        )))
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
        orchard.enable_delivery(scheme()),
        Err(BuildError::DeliveryNotSupported)
    );

    // v6, proposed before or after delivery is enabled.
    let mut v6 = nu9_builder();
    v6.propose_version::<Infallible>(TxVersion::V6).unwrap();
    assert_matches!(
        v6.enable_ironwood_delivery::<Infallible>(scheme()),
        Err(Error::IronwoodDelivery(IronwoodDeliveryError::RequiresV7(
            TxVersion::V6
        )))
    );
    let mut v6 = nu9_builder();
    v6.enable_ironwood_delivery::<Infallible>(scheme()).unwrap();
    assert_matches!(
        v6.propose_version::<Infallible>(TxVersion::V6),
        Err(Error::IronwoodDelivery(IronwoodDeliveryError::RequiresV7(
            TxVersion::V6
        )))
    );

    // A PCZT, from the transaction builder and from the Ironwood builder.
    let mut pczt = nu9_builder();
    pczt.enable_ironwood_delivery::<Infallible>(scheme())
        .unwrap();
    assert_matches!(
        pczt.build_for_pczt(thread_rng(), &zip317::FeeRule::standard()),
        Err(Error::IronwoodDelivery(IronwoodDeliveryError::Pczt))
    );
    let version = BundleVersion::ironwood_v3();
    let mut ironwood = ::orchard::builder::Builder::new(
        BundleType::DEFAULT,
        version,
        version.default_flags(),
        Anchor::empty_tree(),
    )
    .unwrap();
    ironwood.enable_delivery(scheme()).unwrap();
    assert_matches!(
        ironwood.build_for_pczt(thread_rng()),
        Err(BuildError::DeliveryInPczt)
    );

    // An entry of more than MAX_DELIVERY_LEN bytes cannot be made.
    let too_long = MAX_DELIVERY_LEN + 1;
    let too_long_error = Some(DeliveryError::TooLong {
        len: u64::try_from(too_long).unwrap(),
    });
    assert_eq!(
        DeliveryEntry::from_bytes(vec![0; too_long]).err(),
        too_long_error
    );
    assert_eq!(DeliveryLen::new(too_long).err(), too_long_error);

    // A requested output without an entry stops the build.
    let mut missing = unsigned_builder_with_output();
    missing.enable_delivery(scheme()).unwrap();
    assert_matches!(
        missing.build::<ZatBalance>(thread_rng()),
        Err(BuildError::DeliveryScheme(_))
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
/// identifier in the digests follows the delivery data.
#[test]
fn delivery_changes_the_signed_bundle_identifier() {
    let plain = unsigned_ironwood_bundle(None);
    let with_delivery = plain
        .clone()
        .with_delivery(data(vec![entry(1, 0), entry(1, 0)]))
        .unwrap();
    // Even one-byte entries make the bundle `(4, 2)`, which every digest names.
    let plain_sighashes = signer_sighashes(&plain);
    let sighashes = signer_sighashes(&with_delivery);
    for (a, b) in plain_sighashes
        .spend_auth()
        .iter()
        .zip(sighashes.spend_auth())
    {
        assert_ne!(a, b);
    }
    assert_ne!(plain_sighashes.binding(), sighashes.binding());
}

/// The fee of a transaction with the delivery variant pays, for each Ironwood action,
/// one more logical action per started 500 bytes of its entry.
#[test]
fn fee_counts_each_delivery_chunk() {
    let fee = |len: Option<usize>| {
        let mut builder = nu9_builder();
        if let Some(len) = len {
            builder
                .enable_ironwood_delivery::<Infallible>(Box::new(
                    FixedEntries::new(delivery_len(len), vec![], NonPaymentEntry::Random).unwrap(),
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
    assert_eq!(fee(None), paying_for(1));
    for (len, chunks) in [
        (0, 0),
        (1, 1),
        (zip317::OPAQUE_PAYLOAD_BYTES_PER_ACTION, 1),
        (zip317::OPAQUE_PAYLOAD_BYTES_PER_ACTION + 1, 2),
        (KEM_CIPHERTEXT_LEN, 3),
        (MAX_DELIVERY_LEN, 5),
    ] {
        assert_eq!(fee(Some(len)), paying_for(1 + chunks), "length {len}");
    }
}

/// Empty payloads add no fee and use ordinary note encryption. A full chunk and
/// one byte more cost one and two extra logical actions per Ironwood Action.
#[test]
fn built_transactions_pay_for_each_delivery_chunk() {
    /// The logical actions of the transparent input and its change output together.
    const TRANSPARENT_LOGICAL_ACTIONS: usize = 1;
    /// The fill byte of every requested entry.
    const FILL: u8 = 0x27;
    let vk = VerifyingKey::build(circuit_version());
    for (len, chunks) in [
        (0, 0),
        (zip317::OPAQUE_PAYLOAD_BYTES_PER_ACTION, 1),
        (zip317::OPAQUE_PAYLOAD_BYTES_PER_ACTION + 1, 2),
    ] {
        let requested = (0..RECIPIENTS).map(|_| entry(len, FILL)).collect();
        let (built, coin) = build_with(Box::new(
            FixedEntries::new(delivery_len(len), requested, NonPaymentEntry::Random).unwrap(),
        ));
        let tx = assert_full_node_accepts(built.transaction(), &[coin], &vk);
        if len == 0 {
            let bundle = tx.ironwood_bundle().unwrap();
            for (i, recipient) in recipients().iter().enumerate() {
                let index = built.ironwood_meta().output_action_index(i).unwrap();
                assert_eq!(bundle.delivery().unwrap().entry(index), Some(&[][..]));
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
        }
        let logical_actions =
            TRANSPARENT_LOGICAL_ACTIONS + usize::from(PADDED_ACTIONS) * (1 + chunks);
        assert_eq!(
            tx.fee_paid(|_| -> Result<_, zcash_protocol::value::BalanceError> {
                unreachable!("a v7 transaction states its fee")
            }),
            Ok(Some((zip317::MARGINAL_FEE * logical_actions).unwrap())),
            "length {len}"
        );
        assert_eq!(
            tx.ironwood_bundle()
                .unwrap()
                .delivery()
                .unwrap()
                .entry_len(),
            delivery_len(len)
        );
    }
}
