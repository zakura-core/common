//! Tests of v7 PCZTs that carry Sapling, Orchard and Ironwood bundles beside the
//! post-quantum transparent inputs and outputs.
//!
//! The PCZT format itself lives outside Common. These tests play its roles over
//! [`PcztParts`] the way it would for a v7 transaction: every signer derives the digest
//! it signs from the transaction's effects alone, and the extracted transaction's
//! signatures must verify against the digests a validator computes from the final
//! transaction.

use alloc::string::ToString;
use alloc::vec;
use alloc::vec::Vec;
use core::convert::Infallible;

use assert_matches::assert_matches;
use rand::{SeedableRng, rngs::StdRng};

use ::orchard::{
    ValuePool,
    bundle::{BatchValidator, SignatureDigests as OrchardDigests},
    circuit::VerifyingKey,
    keys::{FullViewingKey, Scope, SpendAuthorizingKey, SpendingKey},
    note::{NoteVersion, RandomSeed, Rho},
    pczt::{BindingError, IoFinalizerError},
    tree::{MerkleHashOrchard, MerklePath},
};
use ::sapling::{
    Node, Rseed,
    bundle::SignatureDigests as SaplingDigests,
    pczt::{BindingError as SaplingBindingError, IoFinalizerError as SaplingIoFinalizerError},
    prover::mock::{MockOutputProver, MockSpendProver},
    zip32::ExtendedSpendingKey,
};
use ::transparent::{bundle::OutPoint, pq::ParameterSet};
use incrementalmerkletree::{frontier::CommitmentTree, witness::IncrementalWitness};
use zcash_protocol::{
    ShieldedPool,
    consensus::BranchId,
    local_consensus::LocalNetwork,
    memo::MemoBytes,
    value::{ZatBalance, Zatoshis},
};

use super::{
    super::transaction::{SpentOutputs, with_spent_outputs},
    delta_sum,
    pq_external_signing::{assert_verifies, sign as bonsai_sign},
    pq_key, round_trip,
};
use crate::transaction::{
    Authorized, Transaction, TransactionData, TxVersion,
    builder::{
        BuildConfig, Builder, BundlePadding, PcztEffects, PcztParts, cached_orchard_proving_key,
    },
    components::orchard::bundle_version_for_branch,
    fees::zip317,
    pq::pczt::{PaymentOutputKind, PaymentSummary},
    sighash::{SighashError, V7ShieldedSighashes, V7SignatureHashes},
    v7::{PqTxOut, ShieldedBundleType, V7Fields, ValueDeltas},
};

/// The height at which [`network`] activates NU8: past the end of the ZIP 212 grace
/// period, which a Sapling PCZT requires.
const NU8: u32 = 5 + zcash_protocol::consensus::ZIP212_GRACE_PERIOD;

/// A local network that activates Canopy at height 5, every later upgrade before NU8,
/// and NU8 at [`NU8`].
fn network() -> LocalNetwork {
    let at = |h: u32| Some(zcash_protocol::consensus::BlockHeight::from_u32(h));
    LocalNetwork {
        nu8: at(NU8),
        nu9: None,
        ..super::network()
    }
}

/// The seeds of the PQ keys that the PQ inputs spend, one per input.
const SEEDS: [u8; 2] = [3, 6];

/// The seed of the PQ key that the PQ output pays.
const PQ_RECIPIENT_SEED: u8 = 5;

/// The value of each PQ coin spent.
const PQ_COIN: u64 = 1_000_000;

/// The values of the Sapling, Orchard and Ironwood notes spent.
const SAPLING_TOTAL: u64 = 40_000;
const ORCHARD_NOTE: u64 = 30_000;
const IRONWOOD_NOTE: u64 = 500_000;

/// The value of the Ironwood output of a transaction that also pays a PQ output, which
/// then takes the rest.
const IRONWOOD_PAYMENT: u64 = 200_000;

/// What a transaction spends and pays. The last output it pays, the PQ output if it has
/// one and the Ironwood output otherwise, takes what the inputs hold less the fee.
#[derive(Clone, Copy, Debug, Default)]
struct Shape {
    pq_inputs: usize,
    sapling_spend: bool,
    orchard_spend: bool,
    ironwood_input: Option<u64>,
    ironwood_output: bool,
    pq_output: bool,
}

/// PQ coins into an Ironwood note.
const SHIELDING: Shape = Shape {
    pq_inputs: 2,
    sapling_spend: false,
    orchard_spend: false,
    ironwood_input: None,
    ironwood_output: true,
    pq_output: false,
};

/// A note from every shielded pool into a PQ coin.
const UNSHIELDING: Shape = Shape {
    pq_inputs: 0,
    sapling_spend: true,
    orchard_spend: true,
    ironwood_input: Some(IRONWOOD_NOTE),
    ironwood_output: false,
    pq_output: true,
};

/// A PQ coin and an Ironwood note into an Ironwood note and a PQ coin.
const MIXED: Shape = Shape {
    pq_inputs: 1,
    sapling_spend: false,
    orchard_spend: false,
    ironwood_input: Some(IRONWOOD_NOTE),
    ironwood_output: true,
    pq_output: true,
};

/// The keys that spend the shielded notes.
struct Keys {
    sapling: ExtendedSpendingKey,
    orchard: SpendingKey,
    ironwood: SpendingKey,
}

fn keys() -> Keys {
    Keys {
        sapling: ExtendedSpendingKey::master(&[]),
        orchard: SpendingKey::from_bytes([7; 32]).unwrap(),
        ironwood: SpendingKey::from_bytes([9; 32]).unwrap(),
    }
}

/// An Orchard-family note of `value` to `sk`, with the `rho` byte `rho`, and a Merkle
/// path to it. The path is made up, so its root is the anchor the note is spent at.
fn orchard_family_note(
    sk: &SpendingKey,
    version: NoteVersion,
    value: u64,
    rho: u8,
) -> (::orchard::Note, MerklePath) {
    let fvk = FullViewingKey::from(sk);
    let rho = Rho::from_bytes(&[rho; 32]).unwrap();
    let rseed = (0u8..=255)
        .find_map(|b| RandomSeed::from_bytes([b; 32], &rho).into_option())
        .expect("at least one test rseed is valid");
    let note = ::orchard::Note::from_parts(
        fvk.address_at(0u32, Scope::External),
        ::orchard::value::NoteValue::from_raw(value),
        rho,
        rseed,
        version,
    )
    .unwrap();
    let path = MerklePath::from_parts(0, [MerkleHashOrchard::from_bytes(&[0; 32]).unwrap(); 32]);
    (note, path)
}

/// The Ironwood address that the Ironwood outputs pay.
fn ironwood_recipient() -> ::orchard::Address {
    FullViewingKey::from(&SpendingKey::from_bytes([0; 32]).unwrap())
        .address_at(0u32, Scope::External)
}

/// The PQ coins that a transaction of `shape` spends, in input order.
fn pq_coins(shape: &Shape) -> Vec<PqTxOut> {
    (0..shape.pq_inputs)
        .map(|index| {
            PqTxOut::new(
                Zatoshis::const_from_u64(PQ_COIN),
                ParameterSet::Bonsai,
                pq_key(SEEDS[index]).1,
            )
        })
        .collect()
}

/// The value that the inputs of a transaction of `shape` hold.
fn spent_value(shape: &Shape) -> u64 {
    PQ_COIN * shape.pq_inputs as u64
        + shape.ironwood_input.unwrap_or(0)
        + [
            (shape.sapling_spend, SAPLING_TOTAL),
            (shape.orchard_spend, ORCHARD_NOTE),
        ]
        .into_iter()
        .filter_map(|(spent, value)| spent.then_some(value))
        .sum::<u64>()
}

/// A builder for a transaction of `shape` whose last output pays `rest`.
fn builder(shape: &Shape, rest: Zatoshis) -> Builder<LocalNetwork, ()> {
    let keys = keys();

    // Two Sapling spends share an anchor and match the padded Orchard-family action count.
    let dfvk = keys.sapling.to_diversifiable_full_viewing_key();
    let notes = [4, 5].map(|seed| {
        dfvk.default_address().1.create_note(
            ::sapling::value::NoteValue::from_raw(SAPLING_TOTAL / 2),
            Rseed::AfterZip212([seed; 32]),
        )
    });
    let mut tree = CommitmentTree::<Node, 32>::empty();
    tree.append(Node::from_cmu(&notes[0].cmu())).unwrap();
    let mut first = IncrementalWitness::from_tree(tree.clone()).unwrap();
    let leaf = Node::from_cmu(&notes[1].cmu());
    tree.append(leaf).unwrap();
    first.append(leaf).unwrap();
    let second = IncrementalWitness::from_tree(tree).unwrap();

    let (orchard_note, orchard_path) =
        orchard_family_note(&keys.orchard, NoteVersion::V2, ORCHARD_NOTE, 1);
    let (ironwood_note, ironwood_path) = orchard_family_note(
        &keys.ironwood,
        NoteVersion::V3,
        shape.ironwood_input.unwrap_or(0),
        2,
    );

    let mut builder = Builder::new(
        network(),
        NU8.into(),
        BuildConfig::Standard {
            sapling_anchor: shape.sapling_spend.then(|| first.root().into()),
            orchard_anchor: shape
                .orchard_spend
                .then(|| orchard_path.root(orchard_note.commitment().into())),
            ironwood_anchor: Some(if shape.ironwood_input.is_some() {
                ironwood_path.root(ironwood_note.commitment().into())
            } else {
                ::orchard::Anchor::empty_tree()
            }),
            orchard_padding: BundlePadding::DEFAULT,
            ironwood_padding: BundlePadding::DEFAULT,
        },
    );
    builder
        .propose_version::<Infallible>(TxVersion::V7)
        .unwrap();

    for (index, coin) in pq_coins(shape).into_iter().enumerate() {
        builder
            .add_transparent_pq_input_external::<Infallible>(
                &pq_key(SEEDS[index]).0.public_key(),
                OutPoint::new([2; 32], index as u32),
                coin,
            )
            .unwrap();
    }
    if shape.sapling_spend {
        for (note, witness) in notes.into_iter().zip([first, second]) {
            builder
                .add_sapling_spend::<Infallible>(dfvk.fvk().clone(), note, witness.path().unwrap())
                .unwrap();
        }
    }
    if shape.orchard_spend {
        builder
            .add_orchard_spend::<Infallible>(
                FullViewingKey::from(&keys.orchard),
                orchard_note,
                orchard_path,
            )
            .unwrap();
    }
    if shape.ironwood_input.is_some() {
        builder
            .add_ironwood_spend::<Infallible>(
                FullViewingKey::from(&keys.ironwood),
                ironwood_note,
                ironwood_path,
            )
            .unwrap();
    }
    if shape.ironwood_output {
        let value = if shape.pq_output {
            Zatoshis::const_from_u64(IRONWOOD_PAYMENT)
        } else {
            rest
        };
        builder
            .add_ironwood_output::<Infallible>(
                None,
                ironwood_recipient(),
                value,
                MemoBytes::empty(),
            )
            .unwrap();
    }
    if shape.pq_output {
        builder
            .add_transparent_pq_output::<Infallible>(
                ParameterSet::Bonsai,
                &pq_key(PQ_RECIPIENT_SEED).1,
                rest,
            )
            .unwrap();
    }
    builder
}

/// The PCZT parts of a balanced transaction of `shape`.
///
/// The fee depends on how many actions the outputs need, so the transaction is first
/// built with a placeholder for the last output to learn its fee.
fn pczt(shape: &Shape) -> PcztParts<LocalNetwork> {
    let fee_rule = zip317::FeeRule::standard();
    #[allow(deprecated)]
    let fee = builder(shape, Zatoshis::const_from_u64(1))
        .get_fee(&fee_rule)
        .unwrap();
    let paid = if shape.pq_output && shape.ironwood_output {
        IRONWOOD_PAYMENT
    } else {
        0
    };
    let rest = Zatoshis::from_u64(spent_value(shape) - paid - fee.into_u64()).unwrap();
    let parts = builder(shape, rest)
        .build_for_pczt(StdRng::seed_from_u64(1), &fee_rule)
        .unwrap()
        .pczt_parts;
    assert_eq!(parts.version, TxVersion::V7);
    parts
}

/// The value balances of the shielded bundles of `parts`, each its value pool delta.
fn shielded_balances(parts: &PcztParts<LocalNetwork>) -> [ZatBalance; 3] {
    [
        parts.sapling.as_ref().map(|b| {
            *b.extract_effects::<ZatBalance>()
                .unwrap()
                .unwrap()
                .value_balance()
        }),
        parts.orchard.as_ref().map(|b| {
            *b.extract_effects::<ZatBalance>()
                .unwrap()
                .unwrap()
                .value_balance()
        }),
        parts.ironwood.as_ref().map(|b| {
            *b.extract_effects::<ZatBalance>()
                .unwrap()
                .unwrap()
                .value_balance()
        }),
    ]
    .map(|balance| balance.unwrap_or_else(ZatBalance::zero))
}

/// The v7 fields of a standard transaction, derived from its PCZT parts alone.
///
/// The legacy and PQ inputs and outputs share the transparent delta. Each shielded
/// bundle carries its own delta as its value balance, and the fee delta balances them
/// all.
fn v7_fields(parts: &PcztParts<LocalNetwork>) -> V7Fields {
    let sum = |values: Vec<Zatoshis>| {
        values
            .into_iter()
            .map(ZatBalance::from)
            .sum::<Option<ZatBalance>>()
            .unwrap()
    };
    assert!(
        parts.transparent.is_none(),
        "these transactions have no legacy parts"
    );
    let transparent = parts
        .pq_transparent
        .as_ref()
        .map_or(ZatBalance::zero(), |b| {
            (sum(b.inputs().iter().map(|i| i.coin().value()).collect())
                - sum(b.outputs().iter().map(|o| o.txout().value()).collect()))
            .unwrap()
        });
    let total = shielded_balances(parts)
        .into_iter()
        .try_fold(transparent, |total, balance| total + balance)
        .unwrap();
    V7Fields {
        value_deltas: ValueDeltas {
            transparent,
            fee: -total,
            ..ValueDeltas::default()
        },
        coinbase_bundle: None,
    }
}

/// The transaction's effects, derived from the PCZT parts alone, as every signer does.
fn effects(parts: &PcztParts<LocalNetwork>) -> TransactionData<PcztEffects> {
    TransactionData::from_parts_v7_with_pq(
        parts.consensus_branch_id,
        parts.lock_time,
        parts.expiry_height,
        None,
        parts
            .sapling
            .as_ref()
            .and_then(|b| b.extract_effects().unwrap()),
        parts
            .orchard
            .as_ref()
            .and_then(|b| b.extract_effects().unwrap()),
        parts
            .ironwood
            .as_ref()
            .and_then(|b| b.extract_effects().unwrap()),
        v7_fields(parts),
        parts
            .pq_transparent
            .as_ref()
            .and_then(|b| b.extract_effects().unwrap()),
    )
    .unwrap()
}

/// The digests that the signatures of each shielded bundle of `parts` sign, computed
/// from the PCZT's effects: Sapling, Orchard, Ironwood.
fn pczt_digests(parts: &PcztParts<LocalNetwork>) -> [Option<V7ShieldedSighashes>; 3] {
    let tx = effects(parts);
    let coins = parts
        .pq_transparent
        .as_ref()
        .map_or_else(Vec::new, |b| b.coins());
    let prepared = V7SignatureHashes::new(&tx, &coins).unwrap();
    [
        (parts.sapling.is_some(), ShieldedBundleType::Sapling),
        (parts.orchard.is_some(), ShieldedBundleType::Orchard),
        (parts.ironwood.is_some(), ShieldedBundleType::Ironwood),
    ]
    .map(|(present, bundle)| present.then(|| prepared.shielded_sighashes(bundle).unwrap()))
}

/// The proving and verifying circuit of NU8's Orchard and Ironwood bundles.
fn circuit() -> ::orchard::circuit::OrchardCircuitVersion {
    bundle_version_for_branch(BranchId::Nu8, ValuePool::Ironwood)
        .unwrap()
        .circuit_version()
}

/// Plays the IO Finalizer and Prover roles: signs the dummy spends with their own
/// digests, and proves every shielded bundle. The Sapling proofs are mocks.
fn finalize_and_prove(parts: &mut PcztParts<LocalNetwork>, rng: &mut StdRng) {
    let [sapling, orchard, ironwood] = pczt_digests(parts);
    let pk = cached_orchard_proving_key(circuit()).unwrap();
    if let Some(bundle) = parts.sapling.as_mut() {
        let digests = sapling.unwrap().into_sapling_digests().unwrap();
        bundle.finalize_io(digests, &mut *rng).unwrap();
        let pgk = keys().sapling.expsk.proof_generation_key();
        bundle
            .update_with(|mut updater| {
                for index in 0..updater.bundle().spends().len() {
                    if updater.bundle().spends()[index]
                        .proof_generation_key()
                        .is_none()
                    {
                        updater.update_spend_with(index, |mut spend| {
                            spend.set_proof_generation_key(pgk.clone())
                        })?;
                    }
                }
                Ok(())
            })
            .unwrap();
        bundle
            .create_proofs(&MockSpendProver, &MockOutputProver, &mut *rng)
            .unwrap();
    }
    for (bundle, digests, pool) in [
        (parts.orchard.as_mut(), orchard, ValuePool::Orchard),
        (parts.ironwood.as_mut(), ironwood, ValuePool::Ironwood),
    ] {
        if let Some(bundle) = bundle {
            let digests = digests.unwrap().into_orchard_digests(pool).unwrap();
            bundle.finalize_io(digests, &mut *rng).unwrap();
            bundle.create_proof(pk, &mut *rng).unwrap();
        }
    }
}

/// Plays the Signer role for the shielded spends: each spend that the IO Finalizer did
/// not sign is signed with the digest of its own position.
fn sign_shielded(parts: &mut PcztParts<LocalNetwork>, rng: &mut StdRng) {
    let [sapling, orchard, ironwood] = pczt_digests(parts);
    let keys = keys();
    if let Some(bundle) = parts.sapling.as_mut() {
        let digests = sapling.unwrap();
        for (spend, digest) in bundle.spends_mut().iter_mut().zip(digests.spend_auth()) {
            if spend.spend_auth_sig().is_none() {
                spend
                    .sign(*digest, &keys.sapling.expsk.ask, &mut *rng)
                    .unwrap();
            }
        }
    }
    for (bundle, digests, sk) in [
        (parts.orchard.as_mut(), orchard, &keys.orchard),
        (parts.ironwood.as_mut(), ironwood, &keys.ironwood),
    ] {
        if let Some(bundle) = bundle {
            let digests = digests.unwrap();
            let ask = SpendAuthorizingKey::from(sk);
            for (action, digest) in bundle.actions_mut().iter_mut().zip(digests.spend_auth()) {
                if action.spend().spend_auth_sig().is_none() {
                    action.sign(*digest, &ask, &mut *rng).unwrap();
                }
            }
        }
    }
}

#[test]
fn mapped_action_payloads_are_rejected_before_calling_the_pq_signer() {
    use crate::transaction::pq::pczt::SignerError;

    let mut parts = pczt(&SHIELDING);
    let mapped = super::super::opaque_payloads::map_ironwood_payloads(effects(&parts));
    let section = parts.pq_transparent.as_mut().unwrap();
    assert_matches!(
        section.sign::<_, Infallible>(&mapped, |_| panic!("unexpected signing request")),
        Err(SignerError::Sighash(SighashError::UnexpectedActionPayload))
    );
}

/// Plays the Signer and Spend Finalizer roles for the PQ inputs.
fn sign_pq(parts: &mut PcztParts<LocalNetwork>) {
    let tx = effects(parts);
    if let Some(bundle) = parts.pq_transparent.as_mut() {
        bundle
            .sign(&tx, |request| {
                Ok::<_, Infallible>(Some(bonsai_sign(SEEDS[request.pq_input()], request)))
            })
            .unwrap();
        bundle.finalize_spends(&tx).unwrap();
    }
}

/// Plays the Transaction Extractor role: binds each shielded bundle with its binding
/// digest, after checking every spend authorization signature against its own digest.
fn extract(parts: &PcztParts<LocalNetwork>, rng: &mut StdRng) -> Transaction {
    let [sapling, orchard, ironwood] = pczt_digests(parts);
    let sapling = parts.sapling.as_ref().and_then(|b| {
        b.extract::<ZatBalance>().unwrap().map(|b| {
            b.apply_binding_signature(sapling.unwrap().into_sapling_digests().unwrap(), &mut *rng)
                .unwrap()
        })
    });
    let mut bind =
        |bundle: Option<&::orchard::pczt::Bundle>, digests: Option<V7ShieldedSighashes>, pool| {
            bundle.and_then(|b| {
                b.extract::<ZatBalance>().unwrap().map(|b| {
                    let digests = digests.unwrap().into_orchard_digests(pool).unwrap();
                    b.apply_binding_signature(digests, &mut *rng).unwrap()
                })
            })
        };
    let orchard = bind(parts.orchard.as_ref(), orchard, ValuePool::Orchard);
    let ironwood = bind(parts.ironwood.as_ref(), ironwood, ValuePool::Ironwood);
    TransactionData::<Authorized>::from_parts_v7_with_pq(
        parts.consensus_branch_id,
        parts.lock_time,
        parts.expiry_height,
        None,
        sapling,
        orchard,
        ironwood,
        v7_fields(parts),
        parts
            .pq_transparent
            .as_ref()
            .and_then(|b| b.extract().unwrap()),
    )
    .unwrap()
    .freeze()
    .unwrap()
}

/// Checks every signature of `tx` as a validator does, against the digests it computes
/// from `tx` itself: the PQ spends, the Orchard and Ironwood bundles with their proofs,
/// and the Sapling signatures (whose proofs are mocks).
fn assert_all_verify(tx: &Transaction, shape: &Shape) {
    assert_eq!(delta_sum(tx), 0);
    assert_verifies(tx, &[], &pq_coins(shape));

    let verifying = with_spent_outputs(
        tx,
        SpentOutputs {
            reads: Default::default(),
            amounts: vec![],
            script_pubkeys: vec![],
        },
    );
    let prepared = V7SignatureHashes::new(&verifying, &pq_coins(shape)).unwrap();

    let vk = VerifyingKey::build(circuit());
    for (bundle, pool) in [
        (tx.orchard_bundle(), ValuePool::Orchard),
        (tx.ironwood_bundle(), ValuePool::Ironwood),
    ] {
        if let Some(bundle) = bundle {
            let digests = prepared
                .shielded_sighashes(pool.into())
                .unwrap()
                .into_orchard_digests(pool)
                .unwrap();
            let mut validator = BatchValidator::new(&vk);
            validator.add_bundle(bundle, digests).unwrap();
            assert!(
                validator.validate(StdRng::seed_from_u64(9)),
                "{pool:?} bundle"
            );
        }
    }

    if let Some(bundle) = tx.sapling_bundle() {
        let digests = prepared
            .shielded_sighashes(ShieldedBundleType::Sapling)
            .unwrap();
        let spends = bundle.shielded_spends();
        for (spend, digest) in spends.iter().zip(digests.spend_auth()) {
            assert!(spend.rk().verify(digest, spend.spend_auth_sig()).is_ok());
        }
        let bvk = (::sapling::value::CommitmentSum::try_sum(spends.iter().map(|s| s.cv()))
            .unwrap()
            - ::sapling::value::CommitmentSum::try_sum(
                bundle.shielded_outputs().iter().map(|o| o.cv()),
            )
            .unwrap())
        .into_bvk(*bundle.value_balance());
        assert!(
            bvk.verify(&digests.binding(), &bundle.authorization().binding_sig)
                .is_ok()
        );
    }
}

/// Builds, signs and extracts a transaction of `shape` through its PCZT, and checks
/// that it round-trips and that its signatures verify.
fn round_trip_pczt(shape: &Shape) -> Transaction {
    let mut rng = StdRng::seed_from_u64(2);
    let mut parts = pczt(shape);
    finalize_and_prove(&mut parts, &mut rng);
    sign_shielded(&mut parts, &mut rng);
    sign_pq(&mut parts);
    let tx = round_trip(&extract(&parts, &mut rng));
    assert_all_verify(&tx, shape);
    tx
}

/// PQ coins shielded into an Ironwood note: the IO Finalizer signs the padding action's
/// dummy spend with that action's own digest.
#[test]
fn a_pczt_shields_pq_coins_into_ironwood() {
    let tx = round_trip_pczt(&SHIELDING);
    assert_eq!(tx.pq_parts().unwrap().inputs().len(), 2);
    assert!(tx.pq_parts().unwrap().outputs().is_empty());
    assert!(tx.sapling_bundle().is_none());
    assert!(tx.orchard_bundle().is_none());
    let ironwood = tx.ironwood_bundle().unwrap();
    assert!(ironwood.actions().len() >= 2);
    assert!(i64::from(*ironwood.value_balance()) < 0);
}

/// Notes from every shielded pool unshielded into a PQ coin.
#[test]
fn a_pczt_unshields_every_pool_into_a_pq_coin() {
    let tx = round_trip_pczt(&UNSHIELDING);
    assert!(tx.pq_parts().unwrap().inputs().is_empty());
    assert_eq!(tx.pq_parts().unwrap().outputs().len(), 1);
    assert_eq!(tx.sapling_bundle().unwrap().shielded_spends().len(), 2);
    assert!(tx.orchard_bundle().is_some());
    assert!(tx.ironwood_bundle().is_some());
}

/// A PQ coin and an Ironwood note paying both an Ironwood note and a PQ coin.
#[test]
fn a_pczt_spends_and_pays_both_pq_and_ironwood() {
    let tx = round_trip_pczt(&MIXED);
    assert_eq!(tx.pq_parts().unwrap().inputs().len(), 1);
    assert_eq!(tx.pq_parts().unwrap().outputs().len(), 1);
    assert!(tx.ironwood_bundle().unwrap().actions().len() >= 2);
}

/// The payment summary that the PQ signer of a transaction of `shape` gives, with the
/// transaction's fee.
fn payment_summary(shape: &Shape) -> (PaymentSummary, Zatoshis) {
    let mut parts = pczt(shape);
    let tx = effects(&parts);
    let fee = Zatoshis::try_from(-v7_fields(&parts).value_deltas.fee).unwrap();
    let summary = parts
        .pq_transparent
        .as_mut()
        .unwrap()
        .prepare_signing::<_, Infallible>(&tx)
        .unwrap()
        .payment_summary()
        .clone();
    (summary, fee)
}

/// A shielded pool appears in the payment summary only as the net value the transaction
/// moves into it, and value it takes out of a pool counts toward the input total, but
/// every pool the transaction spends from or pays into shows as active.
#[test]
fn the_payment_summary_shows_net_shielded_values() {
    // PQ coins into an Ironwood note: the pool is an output.
    let (summary, fee) = payment_summary(&SHIELDING);
    let spent = Zatoshis::const_from_u64(2 * PQ_COIN);
    assert_eq!(summary.input_total(), spent);
    assert_eq!(summary.fee(), fee);
    assert_eq!(summary.outputs().len(), 1);
    assert_eq!(
        summary.outputs()[0].kind(),
        &PaymentOutputKind::Shielded(ShieldedPool::Ironwood)
    );
    assert_eq!(summary.outputs()[0].value(), (spent - fee).unwrap());
    assert_eq!(summary.shielded_activity(), &[ShieldedPool::Ironwood]);

    // A PQ coin and an Ironwood note into an Ironwood payment and a PQ coin: the
    // Ironwood pool loses value overall, so it adds to the input total and is no output.
    let (summary, fee) = payment_summary(&MIXED);
    let spent = Zatoshis::const_from_u64(PQ_COIN + IRONWOOD_NOTE - IRONWOOD_PAYMENT);
    assert_eq!(summary.input_total(), spent);
    assert_eq!(summary.fee(), fee);
    assert_eq!(summary.outputs().len(), 1);
    assert_matches!(
        summary.outputs()[0].kind(),
        PaymentOutputKind::Pq {
            parameters: ParameterSet::Bonsai,
            ..
        }
    );
    assert_eq!(summary.outputs()[0].value(), (spent - fee).unwrap());
    // The Ironwood payment is no output, but the pool still shows as active, so a policy
    // can tell that the transaction makes a shielded payment the outputs do not show.
    assert_eq!(summary.shielded_activity(), &[ShieldedPool::Ironwood]);
}

#[test]
fn the_payment_summary_reports_shielded_activity_at_zero_net_value() {
    let (summary, fee) = payment_summary(&Shape {
        ironwood_input: Some(IRONWOOD_PAYMENT),
        ..MIXED
    });
    assert_eq!(summary.shielded_activity(), &[ShieldedPool::Ironwood]);
    assert_eq!(summary.input_total(), Zatoshis::const_from_u64(PQ_COIN));
    let [output] = summary.outputs() else {
        panic!("expected just the post-quantum output");
    };
    assert_matches!(output.kind(), PaymentOutputKind::Pq { .. });
    assert_eq!(output.value(), (summary.input_total() - fee).unwrap());
}

/// The digests of one shielded bundle convert only for that bundle, and the IO
/// Finalizer and the Transaction Extractor refuse digests for another pool or another
/// number of spends or actions, leaving the bundle as it was. Each refusal names both
/// the bundle that was expected and the one the digests were made for.
#[test]
fn shielded_pczt_roles_refuse_digests_of_another_bundle() {
    let mut rng = StdRng::seed_from_u64(3);
    let mut parts = pczt(&UNSHIELDING);
    let [sapling, orchard, ironwood] = pczt_digests(&parts);
    let (sapling, orchard, ironwood) = (sapling.unwrap(), orchard.unwrap(), ironwood.unwrap());

    // Digests of another protocol's bundle do not convert, even for a bundle of the same
    // size.
    let ironwood_bundle = parts.ironwood.as_ref().unwrap();
    assert_eq!(sapling.spend_auth().len(), ironwood_bundle.actions().len());
    let refused = sapling.clone().into_orchard_digests(ValuePool::Ironwood);
    assert_eq!(
        refused,
        Err(SighashError::IncompatibleShieldedPool {
            expected: ShieldedBundleType::Ironwood,
            actual: ShieldedBundleType::Sapling,
        })
    );
    assert_names_both(refused.unwrap_err(), "Ironwood", "Sapling");
    let refused = ironwood.clone().into_sapling_digests();
    assert_eq!(
        refused,
        Err(SighashError::IncompatibleShieldedPool {
            expected: ShieldedBundleType::Sapling,
            actual: ShieldedBundleType::Ironwood,
        })
    );
    assert_names_both(refused.unwrap_err(), "Sapling", "Ironwood");

    let untagged_orchard =
        OrchardDigests::per_signature(orchard.spend_auth().to_vec(), orchard.binding());
    let untagged_ironwood =
        OrchardDigests::per_signature(ironwood.spend_auth().to_vec(), ironwood.binding());
    let orchard = || {
        orchard
            .clone()
            .into_orchard_digests(ValuePool::Orchard)
            .unwrap()
    };
    let ironwood = || {
        ironwood
            .clone()
            .into_orchard_digests(ValuePool::Ironwood)
            .unwrap()
    };
    let sapling = || sapling.clone().into_sapling_digests().unwrap();

    let bundle = parts.ironwood.as_mut().unwrap();
    let actions = bundle.actions().len();
    let too_many = || {
        OrchardDigests::per_signature_for_pool(
            ValuePool::Ironwood,
            vec![[0; 32]; actions + 1],
            [0; 32],
        )
    };
    let dummy = bundle
        .actions()
        .iter()
        .position(|action| action.spend().dummy_sk().is_some())
        .unwrap();
    assert_matches!(
        bundle.finalize_io(untagged_orchard, &mut rng),
        Err(IoFinalizerError::MissingSignatureDigestPool {
            expected: ValuePool::Ironwood
        })
    );
    assert!(bundle.bsk().is_none());
    assert!(bundle.actions()[dummy].spend().dummy_sk().is_some());
    assert!(bundle.actions()[dummy].spend().spend_auth_sig().is_none());
    let refused = bundle.finalize_io(orchard(), &mut rng);
    assert_matches!(
        refused,
        Err(IoFinalizerError::SignatureDigestPool {
            expected: ValuePool::Ironwood,
            actual: ValuePool::Orchard,
        })
    );
    assert_names_both(refused.unwrap_err(), "Ironwood", "Orchard");
    assert_matches!(
        bundle.finalize_io(too_many(), &mut rng),
        Err(IoFinalizerError::SignatureDigestCount { expected, actual })
            if expected == actions && actual == actions + 1
    );

    let bundle = parts.sapling.as_mut().unwrap();
    let spends = bundle.spends().len();
    let too_many_sapling = || SaplingDigests::per_signature(vec![[0; 32]; spends + 1], [0; 32]);
    assert_matches!(
        bundle.finalize_io(too_many_sapling(), &mut rng),
        Err(SaplingIoFinalizerError::SignatureDigestCount { expected, actual })
            if expected == spends && actual == spends + 1
    );

    // The refused calls kept each dummy spend's key: the IO Finalizer now signs the
    // dummy spends, so the Signer finds only the real spends unsigned, and signing a
    // dummy spend with the wallet's key would fail.
    finalize_and_prove(&mut parts, &mut rng);
    sign_shielded(&mut parts, &mut rng);

    let unbound = || {
        parts
            .ironwood
            .as_ref()
            .unwrap()
            .extract::<ZatBalance>()
            .unwrap()
            .unwrap()
    };
    // Even the correct digest bytes must carry the pool at extraction.
    assert_eq!(
        unbound()
            .apply_binding_signature(untagged_ironwood, &mut rng)
            .err(),
        Some(BindingError::MissingSignatureDigestPool {
            expected: ValuePool::Ironwood
        })
    );
    let refused = unbound().apply_binding_signature(orchard(), &mut rng);
    assert_eq!(
        refused.as_ref().err(),
        Some(&BindingError::SignatureDigestPool {
            expected: ValuePool::Ironwood,
            actual: ValuePool::Orchard,
        })
    );
    assert_names_both(refused.unwrap_err(), "Ironwood", "Orchard");
    assert_eq!(
        unbound()
            .apply_binding_signature(too_many(), &mut rng)
            .err(),
        Some(BindingError::SignatureDigestCount {
            expected: actions,
            actual: actions + 1,
        })
    );
    assert!(
        unbound()
            .apply_binding_signature(ironwood(), &mut rng)
            .is_ok()
    );

    let unbound_sapling = || {
        parts
            .sapling
            .as_ref()
            .unwrap()
            .extract::<ZatBalance>()
            .unwrap()
            .unwrap()
    };
    assert_eq!(
        unbound_sapling()
            .apply_binding_signature(too_many_sapling(), &mut rng)
            .err(),
        Some(SaplingBindingError::SignatureDigestCount {
            expected: spends,
            actual: spends + 1,
        })
    );
    assert!(
        unbound_sapling()
            .apply_binding_signature(sapling(), &mut rng)
            .is_ok()
    );
}

/// Checks that `error`'s message names the bundle or pool that was `expected` and the
/// one the digests were made for (`actual`).
fn assert_names_both(error: impl core::fmt::Display, expected: &str, actual: &str) {
    let message = error.to_string();
    assert!(
        message.contains(expected) && message.contains(actual),
        "{message:?} names both {expected} and {actual}"
    );
}

/// Signing every spend with one shared digest, as before v7, makes signatures that the
/// Transaction Extractor does not bind with the per-signature digests.
#[test]
fn a_shared_digest_does_not_bind_a_v7_bundle() {
    let mut rng = StdRng::seed_from_u64(4);
    let mut parts = pczt(&UNSHIELDING);
    let ironwood = pczt_digests(&parts)[2].clone().unwrap();
    finalize_and_prove(&mut parts, &mut rng);
    let ask = SpendAuthorizingKey::from(&keys().ironwood);
    for action in parts.ironwood.as_mut().unwrap().actions_mut() {
        if action.spend().spend_auth_sig().is_none() {
            action.sign(ironwood.binding(), &ask, &mut rng).unwrap();
        }
    }
    let unbound = parts
        .ironwood
        .as_ref()
        .unwrap()
        .extract::<ZatBalance>()
        .unwrap()
        .unwrap();
    let digests = ironwood.into_orchard_digests(ValuePool::Ironwood).unwrap();
    assert_matches!(
        unbound.apply_binding_signature(digests, &mut rng),
        Err(BindingError::InvalidSpendAuthSig { .. })
    );
}

/// Replacing the Ironwood output bundle with fresh randomness preserves shielded value
/// balances but changes the effecting digest, invalidating earlier PQ signatures on both
/// inputs.
// Properties: PP-135, PP-136, PP-140
#[test]
fn each_bonsai_input_binds_the_ironwood_output_randomness() {
    use crate::transaction::{builder::PqSignatureError, pq::pczt::SignerError};

    let mut parts = pczt(&SHIELDING);
    let original_effects = effects(&parts);
    let mut originals = Vec::new();
    parts
        .pq_transparent
        .as_mut()
        .unwrap()
        .sign(&original_effects, |r| {
            assert_eq!(r.pq_input(), originals.len());
            originals.push((*r.digest(), bonsai_sign(SEEDS[r.pq_input()], r)));
            Ok::<_, Infallible>(None)
        })
        .unwrap();
    assert_eq!(originals.len(), 2);

    let fee_rule = zip317::FeeRule::standard();
    let fee = builder(&SHIELDING, Zatoshis::const_from_u64(1))
        .get_fee(&fee_rule)
        .unwrap();
    let rest = Zatoshis::from_u64(spent_value(&SHIELDING) - fee.into_u64()).unwrap();
    let replacement = builder(&SHIELDING, rest)
        .build_for_pczt(StdRng::seed_from_u64(11), &fee_rule)
        .unwrap()
        .pczt_parts;
    assert_eq!(shielded_balances(&parts), shielded_balances(&replacement));
    parts.ironwood = replacement.ironwood;
    let new_effects = effects(&parts);
    let bundle = parts.pq_transparent.as_mut().unwrap();
    for (slot, (old_digest, old_sig)) in originals.iter().enumerate() {
        let verdict = bundle.sign(&new_effects, |r| {
            if r.pq_input() != slot {
                return Ok::<_, Infallible>(None);
            }
            assert_ne!(r.digest(), old_digest);
            Ok(Some(old_sig.clone()))
        });
        assert_matches!(
            verdict,
            Err(SignerError::Signature(PqSignatureError::Invalid(_)))
        );
        assert!(
            bundle
                .inputs()
                .iter()
                .all(|input| input.partial_signatures().is_empty())
        );
    }
    let mut rng = StdRng::seed_from_u64(12);
    finalize_and_prove(&mut parts, &mut rng);
    sign_shielded(&mut parts, &mut rng);
    sign_pq(&mut parts);
    let tx = round_trip(&extract(&parts, &mut rng));
    assert_all_verify(&tx, &SHIELDING);
}
