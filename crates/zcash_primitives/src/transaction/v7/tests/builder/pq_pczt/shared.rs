//! Shared authorization of post-quantum inputs (sighash variant 1) in the builder and the
//! PCZT section: from NU9 the first input's script authorizes every input, its signatures
//! sign one digest, and every later input carries an empty script.

use super::*;

#[cfg(feature = "std")]
mod generated;

use ::orchard::bundle::opaque_payloads::OPAQUE_PAYLOAD_LEN;
use ::transparent::{
    address::TransparentAddress,
    pq::{single_key, threshold::Threshold},
};
use zcash_protocol::consensus::{BlockHeight, BranchId};

use crate::transaction::{
    builder::Error,
    pq::pczt::{SHARED_AUTHORIZATION_KEY, SHARED_AUTHORIZATION_VALUE},
    pq::{
        PqSweepOverhead, max_shared_pq_inputs, pq_input_size, shared_pq_inputs_size,
        single_key_script_sig_len, zip317_pq_inputs_fee, zip317_shared_pq_inputs_fee,
    },
    v7::{PqSighashVariant, SharedPqError, TransactionRuleError},
};

/// The height at which [`nu9_network`] activates NU9, one block after NU8.
const NU9: u32 = NU8 + 1;

/// The seed of the key whose single-key script locks every coin a shared spend spends.
const KEY: u8 = 3;

/// The seed of a key that locks a coin differently.
const OTHER_KEY: u8 = 6;

/// A Bonsai single-key input's `scriptSig`: the 7,812-byte signature behind a 3-byte push,
/// then the 42-byte script behind a 1-byte push.
const BONSAI_SCRIPT_SIG: usize = 7_858;

/// The network of the other builder tests, with NU9 one block after NU8.
fn nu9_network() -> LocalNetwork {
    LocalNetwork {
        nu9: Some(BlockHeight::from_u32(NU9)),
        ..network()
    }
}

/// The coin at position `index` locked to a single-key script.
fn coin_of(commitment: [u8; 32], index: usize) -> PqTxOut {
    PqTxOut::new(
        Zatoshis::const_from_u64(1_000_000 * (index as u64 + 1)),
        ParameterSet::Bonsai,
        commitment,
    )
}

/// How the builder gets each input's signature.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Keys {
    /// The builder holds the key.
    Local,
    /// The caller signs, as a hardware signer does.
    External,
}

/// A builder at `height` that spends one coin per seed in `seeds`, asks for shared
/// authorization if `share` is set (which must succeed), and pays the rest, less the fee,
/// to a PQ change output. Returns the coins spent, in input order.
fn builder_spending(
    height: u32,
    seeds: &[u8],
    keys: Keys,
    share: bool,
) -> (Builder<LocalNetwork, ()>, Vec<PqTxOut>) {
    let mut builder = Builder::new(nu9_network(), height.into(), standard(None));
    let coins = add_inputs(&mut builder, seeds, keys);
    if share {
        builder.share_pq_authorization().unwrap();
    }
    pay_change(&mut builder, &coins);
    (builder, coins)
}

/// Adds one input per seed, each spending a coin of that seed's key at its own outpoint.
fn add_inputs(builder: &mut Builder<LocalNetwork, ()>, seeds: &[u8], keys: Keys) -> Vec<PqTxOut> {
    // Derive each public key once even when the std-only cache is unavailable.
    let mut public_keys = alloc::collections::BTreeMap::new();
    seeds
        .iter()
        .enumerate()
        .map(|(index, &seed)| {
            let (public_key, commitment) =
                public_keys.entry(seed).or_insert_with(|| pq_public(seed));
            let coin = coin_of(*commitment, index);
            let outpoint = OutPoint::new([2; 32], index as u32);
            match keys {
                Keys::Local => builder
                    .add_transparent_pq_input::<Infallible>(pq_key(seed).0, outpoint, coin)
                    .unwrap(),
                Keys::External => builder
                    .add_transparent_pq_input_external::<Infallible>(public_key, outpoint, coin)
                    .unwrap(),
            }
            coin
        })
        .collect()
}

/// Pays the coins' value, less the builder's fee, to a PQ change output.
fn pay_change(builder: &mut Builder<LocalNetwork, ()>, coins: &[PqTxOut]) {
    #[allow(deprecated)]
    let fee = builder.get_fee(&zip317::FeeRule::standard()).unwrap();
    let spent: u64 = coins.iter().map(|coin| coin.value().into_u64()).sum();
    builder
        .add_transparent_pq_output::<Infallible>(
            ParameterSet::Bonsai,
            &pq_public(CHANGE_SEED).1,
            Zatoshis::from_u64(spent - fee.into_u64()).unwrap(),
        )
        .unwrap();
}

/// The transaction a builder signs on its own, with mock provers.
fn mock_built(builder: Builder<LocalNetwork, ()>) -> Transaction {
    round_trip(
        builder
            .mock_build(
                &TransparentSigningSet::new(),
                &[],
                &[],
                StdRng::seed_from_u64(1),
            )
            .unwrap()
            .transaction(),
    )
}

fn size(tx: &Transaction) -> usize {
    bytes(tx).len()
}

/// `count` copies of [`KEY`], so that every input spends a coin locked alike.
fn same_key(count: usize) -> Vec<u8> {
    alloc::vec![KEY; count]
}

/// Checks that the PQ inputs of `tx` share one authorization: the first carries a
/// single-key script and every later one an empty script.
fn assert_shared_layout(tx: &Transaction, inputs: usize) {
    let parts = tx.pq_parts().unwrap();
    assert_eq!(parts.sighash_variant(), PqSighashVariant::Shared);
    assert_eq!(parts.inputs().len(), inputs);
    for (index, input) in parts.inputs().iter().enumerate() {
        let expected = if index == 0 { BONSAI_SCRIPT_SIG } else { 0 };
        assert_eq!(input.script_sig().0.0.len(), expected, "PQ input {index}");
    }
}

#[test]
fn shared_sizes_and_fees_match_the_zip_examples() {
    let body = single_key::body(ParameterSet::Bonsai, &pq_public(KEY).0).unwrap();
    assert_eq!(
        single_key_script_sig_len(ParameterSet::Bonsai, body.0.len()),
        BONSAI_SCRIPT_SIG
    );
    assert_eq!(pq_input_size(BONSAI_SCRIPT_SIG), 7_903);
    assert_eq!(pq_input_size(0), 43);

    let actions = |bytes: usize| bytes.div_ceil(zip317::PQ_INPUT_BYTES_PER_ACTION);
    // The first input counts at the PQ rate of 800 bytes per action, and each later
    // input's 43 bytes at the legacy rate of 160, five times the weight.
    let shared_actions_of = |count: usize| {
        let later = shared_pq_inputs_size(count, BONSAI_SCRIPT_SIG).unwrap() - 7_903;
        actions(7_903 + 5 * later)
    };
    let rule = zip317::FeeRule::standard();
    // Inputs, the shared size, the size when each signs alone, and the input actions of
    // each. One 42-byte PQ output counts two actions, fewer than any of these.
    for (count, shared, individual, shared_actions, individual_actions) in [
        (1, 7_903, 7_903, 10, 10),
        (3, 7_989, 23_709, 11, 30),
        (10, 8_290, 79_030, 13, 99),
        (512, 29_876, 4_046_336, 148, 5_058),
    ] {
        assert_eq!(
            shared_pq_inputs_size(count, BONSAI_SCRIPT_SIG),
            Some(shared)
        );
        assert_eq!(count * pq_input_size(BONSAI_SCRIPT_SIG), individual);
        assert_eq!(
            shared_actions_of(count),
            shared_actions,
            "{count} shared inputs"
        );
        assert_eq!(actions(individual), individual_actions, "{count} inputs");
        assert_eq!(
            zip317_shared_pq_inputs_fee(&rule, count, BONSAI_SCRIPT_SIG, [], 1),
            Ok((zip317::MARGINAL_FEE * shared_actions as u64).unwrap())
        );
        assert_eq!(
            zip317_pq_inputs_fee(&rule, count, BONSAI_SCRIPT_SIG, [], 1),
            Ok((zip317::MARGINAL_FEE * individual_actions as u64).unwrap())
        );
    }
}

#[test]
fn shared_size_rejects_overflow() {
    assert_eq!(shared_pq_inputs_size(0, usize::MAX), Some(0));
    assert_eq!(shared_pq_inputs_size(2, usize::MAX), None);
    assert_eq!(shared_pq_inputs_size(usize::MAX, BONSAI_SCRIPT_SIG), None);

    // The first input fits on its own, but one more empty script pushes the total over.
    let overhead = 40 + 2 + zcash_protocol::encoding::CompactSize::serialized_size(usize::MAX);
    let largest_first = usize::MAX - overhead;
    assert_eq!(shared_pq_inputs_size(1, largest_first), Some(usize::MAX));
    assert_eq!(shared_pq_inputs_size(2, largest_first), None);
}

#[test]
fn shared_fee_rejects_overflow() {
    use zcash_protocol::value::BalanceError;

    let rule = zip317::FeeRule::standard();
    for (count, script_len) in [(2, usize::MAX), (usize::MAX, BONSAI_SCRIPT_SIG)] {
        assert_eq!(
            zip317_shared_pq_inputs_fee(&rule, count, script_len, [], 1),
            Err(zip317::FeeError::Balance(BalanceError::Overflow))
        );
    }
}

/// A built shared spend grows by 43 bytes with each later input, pays the fee that the
/// helper quotes, and fills exactly the capacity [`max_shared_pq_inputs`] gives for its
/// size.
#[test]
fn shared_sweeps_match_the_size_and_fee_helpers() {
    use crate::transaction::v7::{BundleType, Envelope};
    use zcash_protocol::encoding::CompactSize;

    let rule = zip317::FeeRule::standard();
    let sweeps = [2, 3, 5].map(|count| {
        let (builder, coins) = builder_spending(NU9, &same_key(count), Keys::Local, true);
        #[allow(deprecated)]
        let fee = builder.get_fee(&rule).unwrap();
        assert_eq!(
            zip317_shared_pq_inputs_fee(&rule, count, BONSAI_SCRIPT_SIG, [], 1),
            Ok(fee),
            "{count} inputs"
        );
        let tx = mock_built(builder);
        assert_shared_layout(&tx, count);
        assert_verifies(&tx, &[], &coins);
        (count, tx)
    });
    assert_eq!(size(&sweeps[1].1) - size(&sweeps[0].1), 43);

    // The bytes outside the PQ inputs, measured from the two-input sweep.
    let encoded = bytes(&sweeps[0].1);
    let envelope = Envelope::read(&encoded[..]).unwrap();
    let effects = envelope
        .effect_bundle(BundleType::TRANSPARENT)
        .unwrap()
        .data
        .len();
    let auth = envelope
        .auth_bundle(BundleType::TRANSPARENT)
        .unwrap()
        .data
        .len();
    // The first input's authorization is 7,863 bytes and the later one's 3.
    assert_eq!(auth, 7_863 + 3);
    let overhead = PqSweepOverhead {
        outside_payloads: encoded.len()
            - effects
            - auth
            - CompactSize::serialized_size(effects)
            - CompactSize::serialized_size(auth),
        effects: effects - 1 - 2 * 40,
        auth: 0,
    };
    let capacity = |limit| max_shared_pq_inputs(BONSAI_SCRIPT_SIG, overhead, limit);
    for (count, tx) in &sweeps {
        let actual = size(tx);
        assert_eq!(capacity(actual), *count, "exact fit for {count}");
        let under = if *count == 2 { 0 } else { count - 1 };
        assert_eq!(capacity(actual - 1), under, "one byte under for {count}");
    }
    assert_eq!(capacity(0), 0);
    assert_eq!(
        capacity(usize::MAX),
        crate::transaction::v7::MAX_V7_INPUT_COUNT
    );
    assert!(capacity(320_000) >= 7_250);
    assert_eq!(max_shared_pq_inputs(usize::MAX, overhead, usize::MAX), 0);
}

/// A shared sweep near the relay size limit builds into a transaction that
/// verifies, with one signature, and that pays the fee the helper quotes. The inputs are
/// added by public key, so that the test derives the signing key once.
#[test]
fn a_large_shared_sweep_builds_and_verifies() {
    let count = 7_250;
    let rule = zip317::FeeRule::standard();
    let (builder, coins) = builder_spending(NU9, &same_key(count), Keys::External, true);
    #[allow(deprecated)]
    let fee = builder.get_fee(&rule).unwrap();
    assert_eq!(
        zip317_shared_pq_inputs_fee(&rule, count, BONSAI_SCRIPT_SIG, [], 1),
        Ok(fee)
    );
    assert_eq!(fee, (zip317::MARGINAL_FEE * 1_959u64).unwrap());
    let mut unsigned = build_for_signing(builder, &TransparentSigningSet::new());
    let requests = unsigned.pq_signing_requests().to_vec();
    assert_eq!(requests.len(), 1);
    unsigned
        .apply_pq_signatures([(requests[0].id(), bonsai_sign(KEY, &requests[0]))])
        .unwrap();
    let tx = round_trip(unsigned.finish().unwrap().transaction());
    assert_shared_layout(&tx, count);
    assert!(size(&tx) <= 320_000);
    tx.prepare_pq_inputs(&[], &tx.paired_with_prevouts(&coins))
        .unwrap()
        .verify_all()
        .unwrap();
}

/// The builder asks for one signature, for the first input, and finishes a transaction
/// whose later inputs carry empty scripts and whose every input verifies.
#[test]
fn the_builder_asks_for_one_signature_for_every_input() {
    let (builder, coins) = builder_spending(NU9, &same_key(3), Keys::External, true);
    assert!(builder.shares_pq_authorization());
    let mut unsigned = build_for_signing(builder, &TransparentSigningSet::new());
    let requests = unsigned.pq_signing_requests().to_vec();
    assert_eq!(requests.len(), 1);
    assert_eq!(requests[0].pq_input(), 0);
    assert_eq!(requests[0].public_key(), &pq_public(KEY).0[..]);

    // No later input awaits a signature. Identifiers are input positions, so the second
    // request of the same inputs signing alone names the second input.
    let signature = bonsai_sign(KEY, &requests[0]);
    let (alone, _) = builder_spending(NU9, &same_key(3), Keys::External, false);
    let later =
        build_for_signing(alone, &TransparentSigningSet::new()).pq_signing_requests()[1].id();
    assert_eq!(
        unsigned.apply_pq_signatures([(later, signature.clone())]),
        Err(PqSignatureError::UnknownRequest(later))
    );
    unsigned
        .apply_pq_signatures([(requests[0].id(), signature)])
        .unwrap();
    let tx = round_trip(unsigned.finish().unwrap().transaction());
    assert_shared_layout(&tx, 3);
    assert_verifies(&tx, &[], &coins);
}

/// A builder that spends two coins of [`KEY`], the first input's key held as `first`
/// says and the second's as `second` says, and shares their authorization if `share` is
/// set.
fn builder_with_keys(
    first: Keys,
    second: Keys,
    share: bool,
) -> (Builder<LocalNetwork, ()>, Vec<PqTxOut>) {
    let mut builder = Builder::new(nu9_network(), NU9.into(), standard(None));
    let mut coins = add_inputs(&mut builder, &[KEY], first);
    let coin = coin_of(pq_public(KEY).1, 1);
    let outpoint = OutPoint::new([2; 32], 1);
    match second {
        Keys::Local => builder
            .add_transparent_pq_input::<Infallible>(pq_key(KEY).0, outpoint, coin)
            .unwrap(),
        Keys::External => builder
            .add_transparent_pq_input_external::<Infallible>(&pq_public(KEY).0, outpoint, coin)
            .unwrap(),
    }
    coins.push(coin);
    if share {
        builder.share_pq_authorization().unwrap();
    }
    pay_change(&mut builder, &coins);
    (builder, coins)
}

/// When the inputs share one authorization only the first input needs a signature, so
/// the builder signs on its own when it holds the first input's key, whoever holds the
/// later inputs' keys, and asks the caller for the first input's signature alone when it
/// does not.
#[test]
fn a_shared_spend_needs_only_the_first_inputs_key() {
    // The first key held, a later one not: the builder signs on its own.
    let (builder, coins) = builder_with_keys(Keys::Local, Keys::External, true);
    let tx = mock_built(builder);
    assert_shared_layout(&tx, 2);
    assert_verifies(&tx, &[], &coins);
    let (builder, _) = builder_with_keys(Keys::Local, Keys::External, true);
    let unsigned = build_for_signing(builder, &TransparentSigningSet::new());
    assert!(unsigned.pq_signing_requests().is_empty());
    let signed = round_trip(unsigned.finish().unwrap().transaction());
    assert_eq!(bytes(&signed), bytes(&tx));

    // The first key not held, a later one held: the caller signs the first input.
    let (builder, coins) = builder_with_keys(Keys::External, Keys::Local, true);
    let mut unsigned = build_for_signing(builder, &TransparentSigningSet::new());
    let requests = unsigned.pq_signing_requests().to_vec();
    assert_eq!(requests.len(), 1);
    assert_eq!(requests[0].pq_input(), 0);
    let (builder, _) = builder_with_keys(Keys::External, Keys::Local, true);
    assert_matches!(
        builder.mock_build(
            &TransparentSigningSet::new(),
            &[],
            &[],
            StdRng::seed_from_u64(1),
        ),
        Err(Error::PqSignature(PqSignatureError::Missing(id))) if id == requests[0].id()
    );
    unsigned
        .apply_pq_signatures([(requests[0].id(), bonsai_sign(KEY, &requests[0]))])
        .unwrap();
    let tx = round_trip(unsigned.finish().unwrap().transaction());
    assert_shared_layout(&tx, 2);
    assert_verifies(&tx, &[], &coins);

    // Inputs that each sign alone still need every key.
    let (builder, _) = builder_with_keys(Keys::Local, Keys::External, false);
    let unsigned = build_for_signing(builder, &TransparentSigningSet::new());
    let requests = unsigned.pq_signing_requests().to_vec();
    assert_eq!(requests.len(), 1);
    assert_eq!(requests[0].pq_input(), 1);
    let (builder, _) = builder_with_keys(Keys::Local, Keys::External, false);
    assert_matches!(
        builder.mock_build(
            &TransparentSigningSet::new(),
            &[],
            &[],
            StdRng::seed_from_u64(1),
        ),
        Err(Error::PqSignature(PqSignatureError::Missing(id))) if id == requests[0].id()
    );
}

/// `tx` as a verifier sees it, with its PQ inputs read as selecting `variant`. The
/// transaction identifier and every effect are the same for both variants, so this gives
/// the individual form of a shared transaction. `tx` has no legacy inputs.
fn verifying_as(
    tx: &Transaction,
    variant: PqSighashVariant,
) -> TransactionData<super::super::super::transaction::Verifying> {
    use super::super::super::transaction::SpentOutputs;
    use crate::transaction::v7::{PqParts, PqTxIn};

    let parts = tx.pq_parts().unwrap();
    let inputs = parts
        .inputs()
        .iter()
        .map(|i| PqTxIn::from_parts(i.prevout().clone(), i.script_sig().clone(), i.sequence()))
        .collect();
    TransactionData::from_parts_v7_with_pq(
        tx.consensus_branch_id(),
        tx.lock_time(),
        tx.expiry_height(),
        tx.transparent_bundle().map(|b| {
            assert!(b.vin.is_empty());
            transparent::Bundle {
                vin: vec![],
                vout: b.vout.clone(),
                authorization: SpentOutputs {
                    reads: Default::default(),
                    amounts: vec![],
                    script_pubkeys: vec![],
                },
            }
        }),
        tx.sapling_bundle().cloned(),
        tx.orchard_bundle().cloned(),
        tx.ironwood_bundle().cloned(),
        tx.v7_fields().cloned().unwrap(),
        Some(PqParts::from_parts(inputs, parts.outputs().to_vec()).with_sighash_variant(variant)),
    )
    .unwrap()
}

/// A shared spend may sit beside an Orchard spend, an Ironwood output, a legacy output
/// and a PQ output. Its shielded signatures, spend authorizations and binding signatures
/// alike, sign the variant 0 digests: the same digests as the individual form of the same
/// transaction, and not the shared digest of the PQ inputs.
#[test]
fn a_shared_spend_signs_its_shielded_bundles_under_variant_0() {
    check_shared_shielded_spend(None);
}

#[test]
fn shared_spend_with_opaque_ironwood_payloads() {
    check_shared_shielded_spend(Some(OPAQUE_PAYLOAD_LEN));
}

fn check_shared_shielded_spend(payload_len: Option<usize>) {
    use ::orchard::{
        Note, ValuePool,
        builder::opaque_payloads::{FillerPayload, OutputPayloads},
        bundle::BatchValidator,
        bundle::opaque_payloads::OpaquePayload,
        keys::{FullViewingKey, Scope, SpendAuthorizingKey, SpendingKey},
        note::{NoteVersion, RandomSeed, Rho},
        tree::{MerkleHashOrchard, MerklePath},
        value::NoteValue,
    };
    use zcash_protocol::memo::MemoBytes;

    use crate::transaction::{
        builder::{BuildConfig, BundlePadding},
        components::orchard::bundle_version_for_branch,
        sighash::V7SignatureHashes,
        v7::ShieldedBundleType,
    };

    // An Orchard note to spend.
    let orchard_sk = SpendingKey::from_bytes([7; 32]).unwrap();
    let orchard_fvk = FullViewingKey::from(&orchard_sk);
    let rho = Rho::from_bytes(&[1; 32]).unwrap();
    let rseed = (0u8..=255)
        .find_map(|b| RandomSeed::from_bytes([b; 32], &rho).into_option())
        .unwrap();
    let note = Note::from_parts(
        orchard_fvk.address_at(0u32, Scope::External),
        NoteValue::from_raw(30_000),
        rho,
        rseed,
        NoteVersion::V2,
    )
    .unwrap();
    let path = MerklePath::from_parts(0, [MerkleHashOrchard::from_bytes(&[0; 32]).unwrap(); 32]);
    let recipient = FullViewingKey::from(&SpendingKey::from_bytes([0; 32]).unwrap())
        .address_at(0u32, Scope::External);

    let mut builder = Builder::new(
        nu9_network(),
        NU9.into(),
        BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: Some(path.root(note.commitment().into())),
            ironwood_anchor: Some(::orchard::Anchor::empty_tree()),
            orchard_padding: BundlePadding::DEFAULT,
            ironwood_padding: BundlePadding::DEFAULT,
        },
    );
    let coins = add_inputs(&mut builder, &same_key(2), Keys::Local);
    builder.share_pq_authorization().unwrap();
    if let Some(len) = payload_len {
        let output_payloads = OutputPayloads::new(
            alloc::vec![OpaquePayload::from_bytes(alloc::vec![0x42; len]).unwrap()],
            FillerPayload::Random,
        );
        builder
            .enable_ironwood_opaque_payloads::<Infallible>(output_payloads)
            .unwrap();
    }
    builder
        .add_orchard_spend::<Infallible>(orchard_fvk, note, path)
        .unwrap();
    builder
        .add_ironwood_output::<Infallible>(
            None,
            recipient,
            Zatoshis::const_from_u64(100_000),
            MemoBytes::empty(),
        )
        .unwrap();
    builder
        .add_transparent_output(
            &TransparentAddress::PublicKeyHash([1; 20]),
            Zatoshis::const_from_u64(200_000),
        )
        .unwrap();
    #[allow(deprecated)]
    let fee = builder.get_fee(&zip317::FeeRule::standard()).unwrap();
    builder
        .add_transparent_pq_output::<Infallible>(
            ParameterSet::Bonsai,
            &pq_public(CHANGE_SEED).1,
            Zatoshis::from_u64(3_000_000 + 30_000 - 300_000 - fee.into_u64()).unwrap(),
        )
        .unwrap();
    let tx = round_trip(
        builder
            .mock_build(
                &TransparentSigningSet::new(),
                &[],
                &[SpendAuthorizingKey::from(&orchard_sk)],
                StdRng::seed_from_u64(1),
            )
            .unwrap()
            .transaction(),
    );
    assert_eq!(tx.transparent_bundle().unwrap().vout.len(), 1);
    let ironwood = tx.ironwood_bundle().unwrap();
    assert_eq!(
        ironwood
            .opaque_payloads()
            .map(|data| data.payload(0).unwrap().len()),
        payload_len
    );
    // The two shared inputs cost eleven actions. The Orchard and Ironwood
    // bundles also pay for their padded Actions, plus four chunks for 1,600 bytes.
    let ironwood_weight = match payload_len {
        None => 1,
        Some(OPAQUE_PAYLOAD_LEN) => 5,
        _ => unreachable!(),
    };
    let actions = 11
        + tx.orchard_bundle().unwrap().actions().len()
        + ironwood.actions().len() * ironwood_weight;
    assert_eq!(fee, (zip317::MARGINAL_FEE * actions).unwrap());
    assert_shared_layout(&tx, 2);
    assert_verifies(&tx, &[], &coins);

    let shared = verifying_as(&tx, PqSighashVariant::Shared);
    let individual = verifying_as(&tx, PqSighashVariant::Individual);
    let shared = V7SignatureHashes::new(&shared, &shared.paired_with_prevouts(&coins)).unwrap();
    let individual =
        V7SignatureHashes::new(&individual, &individual.paired_with_prevouts(&coins)).unwrap();
    let shared_pq_digest = *shared.shared_pq_signature_hash().unwrap().as_ref();
    assert_eq!(
        individual.shared_pq_signature_hash().err(),
        Some(crate::transaction::sighash::SighashError::NotSharedPqAuthorization)
    );

    for (bundle_type, pool, bundle) in [
        (
            ShieldedBundleType::Orchard,
            ValuePool::Orchard,
            tx.orchard_bundle().unwrap(),
        ),
        (
            ShieldedBundleType::Ironwood,
            ValuePool::Ironwood,
            tx.ironwood_bundle().unwrap(),
        ),
    ] {
        let digests = shared.shielded_sighashes(bundle_type).unwrap();
        assert_eq!(digests, individual.shielded_sighashes(bundle_type).unwrap());
        assert_ne!(digests.binding(), shared_pq_digest);
        assert!(!digests.spend_auth().contains(&shared_pq_digest));

        let vk = ::orchard::circuit::VerifyingKey::build(
            bundle_version_for_branch(BranchId::Nu9, pool)
                .unwrap()
                .circuit_version(),
        );
        let validates = |digests| {
            let mut validator = BatchValidator::new(&vk);
            validator.add_bundle(bundle, digests).unwrap();
            validator.validate(StdRng::seed_from_u64(2))
        };
        // Its signatures verify over the variant 0 digests, and would not had they
        // signed the shared digest.
        assert!(validates(digests.into_orchard_digests(pool).unwrap()));
        assert!(!validates(shared_pq_digest.into()));
    }
}

/// The opt-in fails with the condition the transaction breaks, and leaves the builder as
/// it was, so the caller can build without sharing.
#[test]
fn sharing_refuses_a_transaction_that_cannot_share() {
    let refusal = |height: u32, seeds: &[u8]| {
        let mut builder = Builder::new(nu9_network(), height.into(), standard(None));
        add_inputs(&mut builder, seeds, Keys::External);
        let refused = builder.share_pq_authorization().unwrap_err();
        assert!(!builder.shares_pq_authorization());
        refused
    };
    assert_eq!(
        refusal(NU8, &same_key(2)),
        SharedPqError::InactiveBranch(BranchId::Nu8)
    );
    assert_eq!(refusal(NU9, &[]), SharedPqError::InputCount(0));
    assert_eq!(refusal(NU9, &same_key(1)), SharedPqError::InputCount(1));
    assert_eq!(
        refusal(NU9, &[KEY, KEY, OTHER_KEY]),
        SharedPqError::CoinMismatch(2)
    );

    // A legacy transparent input.
    let mut signing_set = TransparentSigningSet::new();
    let pubkey = signing_set.add_key(transparent_key());
    let legacy = TxOut::new(
        Zatoshis::const_from_u64(50_000),
        TransparentAddress::from_pubkey(&pubkey).script().into(),
    );
    let mut builder = Builder::new(nu9_network(), NU9.into(), standard(None));
    builder
        .add_transparent_p2pkh_input(pubkey, OutPoint::new([1; 32], 0), legacy)
        .unwrap();
    add_inputs(&mut builder, &same_key(2), Keys::External);
    assert_eq!(
        builder.share_pq_authorization(),
        Err(SharedPqError::LegacyInputs)
    );

    let mut builder = Builder::new(nu9_network(), NU9.into(), standard(None));
    add_inputs(&mut builder, &same_key(513), Keys::External);
    assert_eq!(builder.share_pq_authorization(), Ok(()));
}

/// An input added after the opt-in that breaks a condition makes the fee and every build
/// fail, rather than falling back to separate authorizations.
#[test]
fn an_input_added_after_the_opt_in_is_checked_again() {
    let rule = zip317::FeeRule::standard();
    let mut builder = Builder::new(nu9_network(), NU9.into(), standard(None));
    add_inputs(&mut builder, &same_key(2), Keys::External);
    builder.share_pq_authorization().unwrap();
    builder
        .add_transparent_pq_input_external::<Infallible>(
            &pq_public(OTHER_KEY).0,
            OutPoint::new([2; 32], 9),
            coin_of(pq_public(OTHER_KEY).1, 2),
        )
        .unwrap();
    assert!(builder.shares_pq_authorization());
    #[allow(deprecated)]
    let fee = builder.get_fee(&rule);
    assert_matches!(
        fee,
        Err(crate::transaction::builder::FeeError::Bundle(
            "the post-quantum inputs cannot share one authorization"
        ))
    );
    assert_matches!(
        builder
            .build_for_pczt(StdRng::seed_from_u64(1), &rule)
            .err(),
        Some(Error::SharedPqAuthorization(SharedPqError::CoinMismatch(2)))
    );
}

/// A legacy transparent input added after the opt-in makes the fee and every build fail.
#[test]
fn a_legacy_input_added_after_the_opt_in_is_refused() {
    let rule = zip317::FeeRule::standard();
    // Two shared PQ inputs, then a legacy input, and the PQ value paid back.
    let builder = |pay: bool| {
        let mut builder = Builder::new(nu9_network(), NU9.into(), standard(None));
        let coins = add_inputs(&mut builder, &same_key(2), Keys::External);
        builder.share_pq_authorization().unwrap();
        let mut signing_set = TransparentSigningSet::new();
        let pubkey = signing_set.add_key(transparent_key());
        let legacy = TxOut::new(
            Zatoshis::const_from_u64(50_000),
            TransparentAddress::from_pubkey(&pubkey).script().into(),
        );
        builder
            .add_transparent_p2pkh_input(pubkey, OutPoint::new([1; 32], 0), legacy)
            .unwrap();
        if pay {
            builder
                .add_transparent_pq_output::<Infallible>(
                    ParameterSet::Bonsai,
                    &pq_public(CHANGE_SEED).1,
                    coins[0].value(),
                )
                .unwrap();
        }
        (builder, signing_set)
    };

    let (unpaid, _) = builder(false);
    assert!(unpaid.shares_pq_authorization());
    #[allow(deprecated)]
    let fee = unpaid.get_fee(&rule);
    assert_matches!(
        fee,
        Err(crate::transaction::builder::FeeError::Bundle(
            "the post-quantum inputs cannot share one authorization"
        ))
    );
    let (paid, _) = builder(true);
    assert_matches!(
        paid.build_for_pczt(StdRng::seed_from_u64(1), &rule).err(),
        Some(Error::SharedPqAuthorization(SharedPqError::LegacyInputs))
    );
    // The PQ inputs are added by public key. `build` names the broken sharing condition
    // rather than the first input's missing signature.
    let (paid, signing_set) = builder(true);
    assert_matches!(
        paid.mock_build(&signing_set, &[], &[], StdRng::seed_from_u64(1))
            .err(),
        Some(Error::SharedPqAuthorization(SharedPqError::LegacyInputs))
    );
    let (paid, signing_set) = builder(true);
    assert_matches!(
        paid.build_for_pq_signing(
            &signing_set,
            &[],
            &[],
            StdRng::seed_from_u64(1),
            &::sapling::prover::mock::MockSpendProver,
            &::sapling::prover::mock::MockOutputProver,
            &rule,
        )
        .err(),
        Some(Error::SharedPqAuthorization(SharedPqError::LegacyInputs))
    );
}

#[test]
fn a_different_threshold_lock_breaks_sharing_before_signing() {
    let mut builder = Builder::new(nu9_network(), NU9.into(), standard(None));
    add_inputs(&mut builder, &same_key(2), Keys::External);
    builder.share_pq_authorization().unwrap();
    builder
        .add_transparent_pq_threshold_input::<Infallible>(
            &two_of_three(),
            OutPoint::new([4; 32], 0),
            threshold_coin(),
        )
        .unwrap();
    assert_matches!(
        builder
            .build_for_pq_signing(
                &TransparentSigningSet::new(),
                &[],
                &[],
                StdRng::seed_from_u64(1),
                &::sapling::prover::mock::MockSpendProver,
                &::sapling::prover::mock::MockOutputProver,
                &zip317::FeeRule::standard(),
            )
            .err(),
        Some(Error::SharedPqAuthorization(SharedPqError::CoinMismatch(2)))
    );
}

/// Threshold spends are signed in a PCZT, shared or not.
#[test]
fn a_shared_threshold_spend_still_needs_a_pczt() {
    let threshold = two_of_three();
    let mut builder = Builder::new(nu9_network(), NU9.into(), standard(None));
    for index in 0..2 {
        builder
            .add_transparent_pq_threshold_input::<Infallible>(
                &threshold,
                OutPoint::new([4; 32], index),
                threshold_coin(),
            )
            .unwrap();
    }
    builder.share_pq_authorization().unwrap();
    pay_change(&mut builder, &[threshold_coin(), threshold_coin()]);
    assert_matches!(
        builder
            .build_for_pq_signing(
                &TransparentSigningSet::new(),
                &[],
                &[],
                StdRng::seed_from_u64(1),
                &::sapling::prover::mock::MockSpendProver,
                &::sapling::prover::mock::MockOutputProver,
                &zip317::FeeRule::standard(),
            )
            .err(),
        Some(Error::PqThresholdInputNeedsPczt)
    );
}

/// Without the opt-in, even at NU9, each input signs alone and the PCZT carries no marker.
#[test]
fn without_the_opt_in_each_input_signs_alone() {
    let rule = zip317::FeeRule::standard();
    let (builder, _) = builder_spending(NU9, &same_key(2), Keys::External, false);
    assert!(!builder.shares_pq_authorization());
    #[allow(deprecated)]
    let fee = builder.get_fee(&rule).unwrap();
    // The fee of the inputs and the PQ change output, both signing alone.
    assert_eq!(
        zip317_pq_inputs_fee(&rule, 2, BONSAI_SCRIPT_SIG, [], 1),
        Ok(fee)
    );
    let unsigned = build_for_signing(builder, &TransparentSigningSet::new());
    let requests = unsigned.pq_signing_requests();
    assert_eq!(
        requests.iter().map(|r| r.pq_input()).collect::<Vec<_>>(),
        [0, 1]
    );
    assert_ne!(requests[0].digest(), requests[1].digest());

    let parts = individual_pczt(2);
    let bundle = parts.pq_transparent.as_ref().unwrap();
    assert_eq!(bundle.sighash_variant(), Ok(PqSighashVariant::Individual));
    assert!(bundle.inputs().iter().all(|i| i.proprietary().is_empty()));
}

// The PCZT section.

/// The PCZT of a shared spend of `count` coins of [`KEY`], each added by public key.
fn shared_pczt(count: usize) -> (PcztParts<LocalNetwork>, Vec<PqTxOut>) {
    let (builder, coins) = builder_spending(NU9, &same_key(count), Keys::External, true);
    (pczt_of_builder(builder), coins)
}

/// The PCZT of the same inputs, each signing alone.
fn individual_pczt(count: usize) -> PcztParts<LocalNetwork> {
    let (builder, _) = builder_spending(NU9, &same_key(count), Keys::External, false);
    pczt_of_builder(builder)
}

/// A copy of `parts`, as each participant of a PCZT holds one. The spends here have
/// only PQ inputs and outputs, so only that section is copied.
fn copy(parts: &PcztParts<LocalNetwork>) -> PcztParts<LocalNetwork> {
    assert!(parts.transparent.is_none() && parts.sapling.is_none());
    assert!(parts.orchard.is_none() && parts.ironwood.is_none());
    PcztParts {
        params: parts.params,
        version: parts.version,
        consensus_branch_id: parts.consensus_branch_id,
        lock_time: parts.lock_time,
        expiry_height: parts.expiry_height,
        fee: parts.fee,
        zip233_amount: parts.zip233_amount,
        transparent: None,
        sapling: None,
        orchard: None,
        ironwood: None,
        pq_transparent: parts.pq_transparent.clone(),
    }
}

fn pczt_of_builder(builder: Builder<LocalNetwork, ()>) -> PcztParts<LocalNetwork> {
    builder
        .build_for_pczt(StdRng::seed_from_u64(1), &zip317::FeeRule::standard())
        .unwrap()
        .pczt_parts
}

/// Signs the PQ section as the holder of `seeds`' keys, and returns the requests it was
/// asked to sign.
fn sign_with(parts: &mut PcztParts<LocalNetwork>, seeds: &[u8]) -> Vec<PqSigningRequest> {
    let tx = effects(parts);
    let mut asked = Vec::new();
    parts
        .pq_transparent
        .as_mut()
        .unwrap()
        .sign(&tx, |request| {
            let seed = seeds
                .iter()
                .find(|seed| pq_public(**seed).0[..] == *request.public_key());
            if seed.is_some() {
                asked.push(request.clone());
            }
            Ok::<_, Infallible>(seed.map(|seed| bonsai_sign(*seed, request)))
        })
        .unwrap();
    asked
}

/// The section with the shared authorization marker taken off every input: the same
/// effects, with each input signing alone.
fn unmarked(bundle: &Bundle) -> Bundle {
    let mut bundle = bundle.clone();
    for input in &mut bundle.inputs {
        input.proprietary.remove(SHARED_AUTHORIZATION_KEY);
    }
    bundle
}

/// [`reparse`], returning what parsing refuses.
fn try_reparse(bundle: &Bundle) -> Result<Bundle, ParseError> {
    let inputs = bundle
        .inputs()
        .iter()
        .map(|input| {
            Input::parse(
                *input.prevout_txid().as_ref(),
                input.prevout_index(),
                input.sequence(),
                input.required_time_lock_time(),
                input.required_height_lock_time(),
                input.input_script().map(|s| s.0.0.clone()),
                input.coin().value().into_u64(),
                input.coin().format(),
                input.coin().scheme(),
                *input.coin().commitment(),
                input.body().map(<[u8]>::to_vec),
                input.partial_signatures().clone(),
                input.key_origins().clone(),
                input.proprietary().clone(),
            )
        })
        .collect::<Result<_, _>>()?;
    Bundle::parse(inputs, bundle.outputs().to_vec())
}

/// A single-key shared spend goes through the PCZT roles with one signature, and gives
/// the transaction the builder gives with that signature.
#[test]
fn a_shared_single_key_pczt_gives_the_builders_transaction() {
    let (mut parts, coins) = shared_pczt(3);
    let bundle = parts.pq_transparent.as_ref().unwrap();
    assert_eq!(bundle.sighash_variant(), Ok(PqSighashVariant::Shared));
    for input in bundle.inputs() {
        assert_eq!(
            input.proprietary().get(SHARED_AUTHORIZATION_KEY),
            Some(&SHARED_AUTHORIZATION_VALUE.to_vec())
        );
    }
    assert_eq!(try_reparse(bundle).as_ref(), Ok(bundle));
    assert_eq!(
        bundle.check_shared_authorization(BranchId::Nu9, 0),
        Ok(PqSighashVariant::Shared)
    );

    // One copy is signed; the signer is asked once for all three inputs.
    let mut unsigned = copy(&parts);
    let asked = sign_with(&mut parts, &[KEY]);
    assert_eq!(asked.len(), 1);
    assert_eq!(asked[0].pq_input(), 0);
    let signed = parts.pq_transparent.take().unwrap();
    assert_eq!(signed.inputs()[0].partial_signatures().len(), 1);
    assert!(
        signed.inputs()[1..]
            .iter()
            .all(|i| i.partial_signatures().is_empty())
    );

    // The Combiner merges it into the unsigned copy, which the Spend Finalizer finishes.
    let merged = unsigned
        .pq_transparent
        .take()
        .unwrap()
        .merge(signed.clone())
        .unwrap();
    unsigned.pq_transparent = Some(merged);
    let tx = effects(&unsigned);
    let bundle = unsigned.pq_transparent.as_mut().unwrap();
    bundle.finalize_spends(&tx).unwrap();
    let scripts = bundle
        .inputs()
        .iter()
        .map(|input| input.input_script().unwrap().0.0.len())
        .collect::<Vec<_>>();
    assert_eq!(scripts, [BONSAI_SCRIPT_SIG, 0, 0]);
    let extracted = round_trip(&extract(&unsigned));
    assert_shared_layout(&extracted, 3);
    assert_verifies(&extracted, &[], &coins);

    // The builder's own transaction, with the PCZT's signature.
    let (builder, _) = builder_spending(NU9, &same_key(3), Keys::External, true);
    let mut direct = build_for_signing(builder, &TransparentSigningSet::new());
    let request = direct.pq_signing_requests()[0].clone();
    assert_eq!(request.digest(), asked[0].digest());
    let signature = signed.inputs()[0]
        .partial_signatures()
        .values()
        .next()
        .unwrap()
        .clone();
    direct
        .apply_pq_signatures([(request.id(), signature)])
        .unwrap();
    let direct = direct.finish().unwrap().transaction().clone();
    assert_eq!(bytes(&extracted), bytes(&direct));
}

/// The seeds of the three cosigners of [`two_of_three`].
const COSIGNERS: [u8; 3] = [11, 12, 13];

fn two_of_three() -> Threshold {
    let keys = COSIGNERS.map(|seed| pq_public(seed).0.to_vec());
    Threshold::sorted(ParameterSet::Bonsai, 2, keys.iter().map(Vec::as_slice)).unwrap()
}

fn threshold_coin() -> PqTxOut {
    PqTxOut::new(
        Zatoshis::const_from_u64(2_000_000),
        ParameterSet::Bonsai,
        two_of_three().commitment(),
    )
}

/// Two cosigners of a 2-of-3 each sign the first input once, on their own copy, over the
/// one shared digest, and the combined spend authorizes both inputs.
#[test]
fn a_shared_two_of_three_pczt_takes_one_signature_from_each_of_two_cosigners() {
    let threshold = two_of_three();
    let coins = [threshold_coin(), threshold_coin()];
    let mut builder = Builder::new(nu9_network(), NU9.into(), standard(None));
    for index in 0..2 {
        builder
            .add_transparent_pq_threshold_input::<Infallible>(
                &threshold,
                OutPoint::new([4; 32], index),
                coins[0],
            )
            .unwrap();
    }
    builder.share_pq_authorization().unwrap();
    pay_change(&mut builder, &coins);
    let proposal = pczt_of_builder(builder);

    let (mut first, mut third) = (copy(&proposal), copy(&proposal));
    let first_asked = sign_with(&mut first, &[COSIGNERS[0]]);
    let third_asked = sign_with(&mut third, &[COSIGNERS[2]]);
    assert_eq!(first_asked.len(), 1);
    assert_eq!(third_asked.len(), 1);
    assert_eq!(first_asked[0].pq_input(), 0);
    assert_eq!(third_asked[0].pq_input(), 0);
    assert_eq!(first_asked[0].digest(), third_asked[0].digest());

    let merged = first
        .pq_transparent
        .take()
        .unwrap()
        .merge(third.pq_transparent.take().unwrap())
        .unwrap();
    assert_eq!(merged.inputs()[0].partial_signatures().len(), 2);
    let mut parts = proposal;
    parts.pq_transparent = Some(merged);
    finalize_pq(&copy(&parts), parts.pq_transparent.as_mut().unwrap()).unwrap();
    let tx = round_trip(&extract(&parts));
    assert_eq!(tx.pq_parts().unwrap().inputs()[1].script_sig().0.0.len(), 0);
    assert_verifies(&tx, &[], &coins);
}

/// Each input's `input_script`, or `None` for an input that has none.
fn scripts(bundle: &Bundle) -> Vec<Option<Vec<u8>>> {
    bundle
        .inputs()
        .iter()
        .map(|input| input.input_script().map(|script| script.0.0.clone()))
        .collect()
}

/// A finalized section merges with a signed, unfinalized copy of itself in either order,
/// and the result keeps the finalized scripts.
fn assert_merges_with_finalized(signed: &Bundle, finalized: &Bundle) {
    for (lhs, rhs) in [
        (finalized.clone(), signed.clone()),
        (signed.clone(), finalized.clone()),
    ] {
        let merged = lhs
            .merge(rhs)
            .expect("a finalized copy merges with a signed one");
        assert_eq!(scripts(&merged), scripts(finalized));
        assert!(merged.extract().unwrap().is_some());
    }
}

/// A finalized shared section merges with an unfinalized copy of itself, as an individual
/// one does, and an Updater may give a finalized later input its body: the empty script
/// the Spend Finalizer writes on a later input reveals no body, so it agrees with any.
/// Nothing else is relaxed.
#[test]
fn a_finalized_shared_section_merges_with_an_unfinalized_copy() {
    let (parts, signed) = signed_shared_pczt();
    let tx = effects(&parts);
    let mut finalized = signed.clone();
    finalized.finalize_spends(&tx).unwrap();
    assert_merges_with_finalized(&signed, &finalized);

    // The same inputs each signing alone.
    let mut individual_parts = individual_pczt(2);
    sign_with(&mut individual_parts, &[KEY]);
    let individual = individual_parts.pq_transparent.clone().unwrap();
    let mut individual_finalized = individual.clone();
    finalize_pq(&individual_parts, &mut individual_finalized).unwrap();
    assert_merges_with_finalized(&individual, &individual_finalized);

    // An Updater gives the finalized later input its body back.
    let body = signed.inputs()[1].body().unwrap().to_vec();
    let mut updated = finalized.clone();
    updated.inputs_mut()[1].set_body(body.clone()).unwrap();
    assert_eq!(updated.inputs()[1].body(), Some(&body[..]));
    assert_eq!(scripts(&updated), scripts(&finalized));

    // A script that does not end in the body, on a later input or the first.
    let other = Script(zcash_script::script::Code(alloc::vec![1, 0x51]));
    for index in [0, 1] {
        let mut wrong = finalized.clone();
        wrong.inputs[index].input_script = Some(other.clone());
        assert_eq!(wrong.clone().merge(signed.clone()), None);
        assert_eq!(signed.clone().merge(wrong.clone()), None);
        assert_eq!(
            wrong.inputs_mut()[index].set_body(body.clone()),
            Err(ParseError::InvalidInputScript)
        );
    }
    // A later input carrying a copy of the first input's script, which ends in the body.
    let mut copied = finalized.clone();
    copied.inputs[1].input_script = finalized.inputs()[0].input_script().cloned();
    assert_eq!(copied.clone().merge(signed.clone()), None);
    assert_eq!(signed.clone().merge(copied), None);
    // An empty first script.
    let mut empty_first = finalized.clone();
    empty_first.inputs[0].input_script = Some(Script::default());
    assert_eq!(empty_first.clone().merge(signed.clone()), None);
    assert_eq!(signed.clone().merge(empty_first), None);
    // Inputs that disagree on the marker.
    let mut disagree = finalized.clone();
    disagree.inputs[1]
        .proprietary
        .remove(SHARED_AUTHORIZATION_KEY);
    assert_eq!(disagree.clone().merge(signed.clone()), None);
    assert_eq!(signed.clone().merge(disagree), None);
    // An empty script on an input that signs alone still reveals no body.
    let mut empty_alone = individual_finalized.clone();
    empty_alone.inputs[1].input_script = Some(Script::default());
    assert_eq!(empty_alone.clone().merge(individual.clone()), None);
    assert_eq!(
        empty_alone.inputs_mut()[1].set_body(body),
        Err(ParseError::InvalidInputScript)
    );
}

/// A finalized shared 2-of-3 merges with a copy that one cosigner has signed.
#[test]
fn a_finalized_shared_threshold_section_merges_with_a_partly_signed_copy() {
    let threshold = two_of_three();
    let coins = [threshold_coin(), threshold_coin()];
    let mut builder = Builder::new(nu9_network(), NU9.into(), standard(None));
    for index in 0..2 {
        builder
            .add_transparent_pq_threshold_input::<Infallible>(
                &threshold,
                OutPoint::new([4; 32], index),
                coins[0],
            )
            .unwrap();
    }
    builder.share_pq_authorization().unwrap();
    pay_change(&mut builder, &coins);
    let proposal = pczt_of_builder(builder);
    let (mut first, mut third) = (copy(&proposal), copy(&proposal));
    sign_with(&mut first, &[COSIGNERS[0]]);
    sign_with(&mut third, &[COSIGNERS[2]]);
    let first = first.pq_transparent.unwrap();
    let mut finalized = first.clone().merge(third.pq_transparent.unwrap()).unwrap();
    finalize_pq(&proposal, &mut finalized).unwrap();
    assert_merges_with_finalized(&first, &finalized);
}

/// A shared section and an individual one with the same effects do not merge, and a
/// Signer refuses a transaction whose variant differs from the section's.
#[test]
fn a_shared_section_does_not_mix_with_an_individual_one() {
    let (parts, _) = shared_pczt(2);
    let shared = parts.pq_transparent.clone().unwrap();
    let individual = unmarked(&shared);
    assert_eq!(
        individual.sighash_variant(),
        Ok(PqSighashVariant::Individual)
    );
    assert_eq!(shared.clone().merge(individual.clone()), None);
    assert_eq!(individual.clone().merge(shared.clone()), None);
    assert_eq!(shared.clone().merge(shared.clone()).as_ref(), Some(&shared));

    let individual_effects = effects_with(&parts, Some(&individual));
    let mut section = shared.clone();
    assert_matches!(
        section.sign(&individual_effects, signer(&[])),
        Err(SignerError::EffectsMismatch)
    );
    let mut section = individual;
    assert_matches!(
        section.sign(&effects(&parts), signer(&[])),
        Err(SignerError::EffectsMismatch)
    );
}

/// No role accepts a signature or a script on an input after the first.
#[test]
fn a_signature_on_a_later_input_is_refused() {
    let (mut parts, _) = shared_pczt(2);
    let clean = parts.pq_transparent.clone().unwrap();
    sign_with(&mut parts, &[KEY]);
    let signed = parts.pq_transparent.clone().unwrap();
    let signature = signed.inputs()[0].partial_signatures().clone();

    let mut tampered = signed.clone();
    tampered.inputs[1].partial_signatures = signature;
    assert_eq!(try_reparse(&tampered), Err(ParseError::SharedLaterInput(1)));
    assert_eq!(clean.clone().merge(tampered.clone()), None);
    let tx = effects(&parts);
    assert_matches!(
        tampered.clone().sign(&tx, signer(&[])),
        Err(SignerError::SharedSection(ParseError::SharedLaterInput(1)))
    );
    assert_eq!(
        tampered.clone().finalize_spends(&tx),
        Err(SpendFinalizerError::SharedSection(
            ParseError::SharedLaterInput(1)
        ))
    );

    // A script on a later input, which a Spend Finalizer is also never given.
    let script = signed.inputs()[0]
        .input_script_from(signed.inputs()[0].partial_signatures())
        .unwrap();
    let mut scripted = signed.clone();
    scripted.inputs[1].input_script = Some(script.clone());
    assert_matches!(
        try_reparse(&scripted),
        Err(ParseError::SharedAuthorization(
            SharedPqError::LaterScriptNotEmpty(1)
        ))
    );
    assert_matches!(
        scripted.clone().sign(&tx, signer(&[])),
        Err(SignerError::SharedSection(ParseError::SharedAuthorization(
            SharedPqError::LaterScriptNotEmpty(1)
        )))
    );
    assert_eq!(
        scripted.finalize_spends(&tx),
        Err(SpendFinalizerError::SharedSection(
            ParseError::SharedAuthorization(SharedPqError::LaterScriptNotEmpty(1))
        ))
    );
    let mut section = signed.clone();
    assert_eq!(
        section.finalize_input_with_script(&tx, 1, script),
        Err(SpendFinalizerError::SharedSection(
            ParseError::SharedLaterInput(1)
        ))
    );
}

/// Every role refuses `section`, which breaks a shared authorization condition with
/// `error`, before it signs, merges, finalizes or extracts anything. `parts` is the clean
/// PCZT that `section` was taken from.
fn assert_every_role_refuses(parts: &PcztParts<LocalNetwork>, section: &Bundle, error: ParseError) {
    assert_eq!(
        section.check_shared_authorization(BranchId::Nu9, 0),
        Err(error.clone())
    );
    let clean = parts.pq_transparent.clone().unwrap();
    // Against the clean section's effects, and against those of its inputs each signing
    // alone; the section itself has no effects.
    assert_matches!(
        section.extract_effects::<::transparent::bundle::EffectsOnly>(),
        Err(TxExtractorError::SharedSection(e)) if e == error
    );
    for tx in [
        effects(parts),
        effects_with(parts, Some(&unmarked(section))),
    ] {
        assert_matches!(
            section.clone().sign(&tx, signer(&[0, 1])),
            Err(SignerError::SharedSection(e)) if e == error
        );
        assert_eq!(
            section.clone().finalize_spends(&tx),
            Err(SpendFinalizerError::SharedSection(error.clone()))
        );
        assert_eq!(
            section
                .clone()
                .finalize_input_with_script(&tx, 0, Script::default()),
            Err(SpendFinalizerError::SharedSection(error.clone()))
        );
    }
    assert_eq!(clean.clone().merge(section.clone()), None);
    assert_eq!(section.clone().merge(clean), None);
    assert_eq!(section.clone().merge(section.clone()), None);
    assert_eq!(
        section.extract(),
        Err(TxExtractorError::SharedSection(error))
    );
}

/// The shared signed section of two inputs, and the PCZT it belongs to.
fn signed_shared_pczt() -> (PcztParts<LocalNetwork>, Bundle) {
    let (mut parts, _) = shared_pczt(2);
    let clean = copy(&parts);
    sign_with(&mut parts, &[KEY]);
    (clean, parts.pq_transparent.unwrap())
}

/// No role trusts one input's marker. Putting the first input of the individual PCZT
/// of the same coins into a shared section leaves the marker on the later input only;
/// before every role checked every input, such a section signed and extracted as one
/// whose inputs each sign alone, potentially leaving the fee too low for relay.
#[test]
fn a_section_whose_inputs_disagree_on_the_marker_is_refused_by_every_role() {
    let (parts, signed) = signed_shared_pczt();
    let individual = individual_pczt(2).pq_transparent.unwrap();

    // The marker on the later input only.
    let mut later_only = signed.clone();
    later_only.inputs_mut()[0] = individual.inputs()[0].clone();
    assert_eq!(later_only.sighash_variant(), Err(ParseError::SharedMarker));
    assert_every_role_refuses(&parts, &later_only, ParseError::SharedMarker);

    // The marker on the first input only.
    let mut first_only = signed.clone();
    first_only.inputs_mut()[1] = individual.inputs()[1].clone();
    assert_eq!(first_only.sighash_variant(), Err(ParseError::SharedMarker));
    assert_every_role_refuses(&parts, &first_only, ParseError::SharedMarker);

    // An input made by a wallet through `Input::parse`, without the marker or with it.
    let parsed = |input: &Input, marked: bool| {
        let mut proprietary = input.proprietary().clone();
        proprietary.remove(SHARED_AUTHORIZATION_KEY);
        if marked {
            proprietary.insert(
                SHARED_AUTHORIZATION_KEY.into(),
                SHARED_AUTHORIZATION_VALUE.to_vec(),
            );
        }
        Input::parse(
            *input.prevout_txid().as_ref(),
            input.prevout_index(),
            input.sequence(),
            input.required_time_lock_time(),
            input.required_height_lock_time(),
            None,
            input.coin().value().into_u64(),
            input.coin().format(),
            input.coin().scheme(),
            *input.coin().commitment(),
            input.body().map(<[u8]>::to_vec),
            BTreeMap::new(),
            input.key_origins().clone(),
            proprietary,
        )
        .unwrap()
    };
    let mut replaced = signed.clone();
    replaced.inputs_mut()[0] = parsed(&signed.inputs()[0], false);
    assert_every_role_refuses(&parts, &replaced, ParseError::SharedMarker);
    let mut added = individual.clone();
    added.inputs_mut()[1] = parsed(&individual.inputs()[1], true);
    assert_eq!(added.sighash_variant(), Err(ParseError::SharedMarker));
    assert_eq!(
        added.extract(),
        Err(TxExtractorError::SharedSection(ParseError::SharedMarker))
    );

    // A finalized section whose first input then loses the marker does not extract.
    let tx = effects(&parts);
    let mut finalized = signed.clone();
    finalized.finalize_spends(&tx).unwrap();
    let mut stripped = finalized.clone();
    stripped.inputs_mut()[0]
        .proprietary
        .remove(SHARED_AUTHORIZATION_KEY);
    assert_eq!(
        stripped.extract(),
        Err(TxExtractorError::SharedSection(ParseError::SharedMarker))
    );
    assert!(finalized.extract().unwrap().is_some());
}

/// A finalized shared section whose later input gains a script, such as a copy of the
/// first input's, does not extract.
#[test]
fn a_later_input_with_a_script_does_not_extract() {
    let (parts, mut finalized) = signed_shared_pczt();
    finalized.finalize_spends(&effects(&parts)).unwrap();
    let first = finalized.inputs()[0].input_script().unwrap().clone();
    finalized.inputs_mut()[1].input_script = Some(first);
    assert_eq!(
        finalized.extract(),
        Err(TxExtractorError::SharedSection(
            ParseError::SharedAuthorization(SharedPqError::LaterScriptNotEmpty(1))
        ))
    );
}

/// Replacing a finalized input can repeat an outpoint without changing the shared
/// layout. The assembled transaction must still pass the v7 transaction rules.
#[test]
fn replacing_a_finalized_shared_input_with_a_duplicate_fails_transaction_checks() {
    let (mut parts, _) = shared_pczt(3);
    sign_with(&mut parts, &[KEY]);
    let tx = effects(&parts);
    let section = parts.pq_transparent.as_mut().unwrap();
    section.finalize_spends(&tx).unwrap();
    section.inputs_mut()[2] = section.inputs()[1].clone();

    assert_eq!(try_reparse(section), Err(ParseError::DuplicatePrevout(2)));
    assert_eq!(
        section.check_shared_authorization(BranchId::Nu9, 0),
        Ok(PqSighashVariant::Shared)
    );
    assert_eq!(
        extract(&parts).check_v7_transaction_rules(),
        Err(TransactionRuleError::DuplicatePrevout)
    );

    let tx = effects(&parts);
    let section = parts.pq_transparent.as_mut().unwrap();
    assert_matches!(
        section.sign(&tx, signer(&[])),
        Err(SignerError::TransactionRule(
            TransactionRuleError::DuplicatePrevout
        ))
    );
    assert_eq!(
        section.finalize_spends(&tx),
        Err(SpendFinalizerError::TransactionRule(
            TransactionRuleError::DuplicatePrevout
        ))
    );
}

/// A shared section whose coins are locked by a script that checks no signature cannot
/// be finalized or signed: the first input's script must run a signature check, or a
/// later input would be spent without its owner's authorization. The same coins spent
/// alone finalize.
#[test]
fn a_shared_section_whose_script_checks_no_signature_is_refused() {
    let (mut parts, _) = shared_pczt(2);
    // The script `OP_1`, which succeeds with no signature.
    let body = alloc::vec![0x51];
    for input in &mut parts.pq_transparent.as_mut().unwrap().inputs {
        input.coin = PqTxOut::new(
            input.coin.value(),
            ParameterSet::Bonsai,
            ::transparent::pq::output::commitment_to(&body),
        );
        input.body = Some(body.clone());
    }
    let shared = parts.pq_transparent.clone().unwrap();
    assert_eq!(try_reparse(&shared).as_ref(), Ok(&shared));
    let script = Script(zcash_script::script::Code(alloc::vec![1, 0x51]));
    let tx = effects(&parts);

    let mut section = shared.clone();
    assert_eq!(
        section.finalize_input_with_script(&tx, 0, script.clone()),
        Err(SpendFinalizerError::InvalidInputScript(0))
    );
    assert_eq!(section, shared);
    section.inputs[0].input_script = Some(script.clone());
    let before = section.clone();
    assert_eq!(
        section.finalize_spends(&tx),
        Err(SpendFinalizerError::InvalidInputScript(0))
    );
    assert_eq!(section, before);
    assert_matches!(
        section.sign(&tx, signer(&[])),
        Err(SignerError::InvalidExistingSignature(0))
    );

    // Each input signing alone, under its own script.
    let mut individual = unmarked(&shared);
    let tx = effects_with(&parts, Some(&individual));
    individual
        .finalize_input_with_script(&tx, 0, script.clone())
        .unwrap();
    individual
        .finalize_input_with_script(&tx, 1, script)
        .unwrap();
}

/// Only the Constructor sets the marker.
#[test]
fn the_shared_marker_is_reserved() {
    let (parts, _) = shared_pczt(2);
    for mut bundle in [
        parts.pq_transparent.clone().unwrap(),
        individual_pczt(2).pq_transparent.unwrap(),
    ] {
        let before = bundle.clone();
        assert_eq!(
            bundle.inputs_mut()[0].set_proprietary(
                SHARED_AUTHORIZATION_KEY.into(),
                SHARED_AUTHORIZATION_VALUE.to_vec()
            ),
            Err(ParseError::ReservedProprietaryKey)
        );
        assert_eq!(bundle, before);
    }
}

/// Parsing refuses a shared section that breaks a condition the section decides, and a
/// wallet and the Signer check the branch and the legacy inputs.
#[test]
fn a_shared_section_that_cannot_share_is_refused() {
    let (parts, _) = shared_pczt(2);
    let shared = parts.pq_transparent.clone().unwrap();
    let edit = |change: &dyn Fn(&mut Bundle)| {
        let mut bundle = shared.clone();
        change(&mut bundle);
        try_reparse(&bundle)
    };
    let refused = |error| Err(ParseError::SharedAuthorization(error));

    assert_eq!(
        edit(&|b| {
            b.inputs[1].proprietary.remove(SHARED_AUTHORIZATION_KEY);
        }),
        Err(ParseError::SharedMarker)
    );
    assert_eq!(
        edit(&|b| {
            for input in &mut b.inputs {
                input
                    .proprietary
                    .insert(SHARED_AUTHORIZATION_KEY.into(), alloc::vec![2]);
            }
        }),
        Err(ParseError::SharedMarker)
    );
    assert_eq!(
        edit(&|b| {
            b.inputs.truncate(1);
        }),
        refused(SharedPqError::InputCount(1))
    );
    assert_eq!(
        edit(&|b| b.inputs[1].sequence = Some(0)),
        refused(SharedPqError::SequenceMismatch(1))
    );
    assert_eq!(
        edit(&|b| {
            b.inputs[1].coin = coin_of(pq_public(OTHER_KEY).1, 1);
            b.inputs[1].body = None;
        }),
        refused(SharedPqError::CoinMismatch(1))
    );
    assert_eq!(
        edit(&|b| b.inputs[0].input_script = Some(Script::default())),
        refused(SharedPqError::EmptyFirstScript)
    );
    // An empty script on a later input is what the Spend Finalizer writes.
    assert!(edit(&|b| b.inputs[1].input_script = Some(Script::default())).is_ok());

    assert_eq!(
        shared.check_shared_authorization(BranchId::Nu8, 0),
        Err(ParseError::SharedAuthorization(
            SharedPqError::InactiveBranch(BranchId::Nu8)
        ))
    );
    assert_eq!(
        shared.check_shared_authorization(BranchId::Nu9, 1),
        Err(ParseError::SharedAuthorization(SharedPqError::LegacyInputs))
    );

    // The Signer sees the branch through the transaction's effects.
    let mut early = copy(&parts);
    early.consensus_branch_id = BranchId::Nu8;
    let tx = effects(&early);
    assert_matches!(
        shared.clone().sign(&tx, signer(&[])),
        Err(SignerError::TransactionRule(
            TransactionRuleError::SharedPqAuthorization(SharedPqError::InactiveBranch(
                BranchId::Nu8
            ))
        ))
    );
}
