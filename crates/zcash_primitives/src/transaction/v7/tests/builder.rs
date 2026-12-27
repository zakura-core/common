//! Tests of building v7 transactions.

use alloc::vec;
use alloc::vec::Vec;
use core::convert::Infallible;

use assert_matches::assert_matches;
use rand::rng as thread_rng;

use ::transparent::address::TransparentAddress;
use zcash_protocol::{
    consensus::{BlockHeight, BranchId},
    local_consensus::LocalNetwork,
    value::{ZatBalance, Zatoshis},
};

use crate::transaction::{
    Transaction, TxVersion,
    builder::{BuildConfig, Builder, BundlePadding, Error, V7CoinbaseConfig},
    v7::{CoinbaseError, LockboxDeposit, LockboxId, ValueDeltas},
};

/// The height at which [`network`] activates NU8.
const NU8: u32 = 12;

/// A local network that activates every upgrade by height 11, and NU8 at [`NU8`].
fn network() -> LocalNetwork {
    let at = |h: u32| Some(BlockHeight::from_u32(h));
    LocalNetwork {
        overwinter: at(1),
        sapling: at(2),
        blossom: at(3),
        heartwood: at(4),
        canopy: at(5),
        nu5: at(6),
        nu6: at(7),
        nu6_1: at(8),
        nu6_2: at(9),
        nu6_3: at(10),
        nu7: at(11),
        nu8: at(NU8),
        nu9: None,
    }
}

fn standard(ironwood_anchor: Option<orchard::Anchor>) -> BuildConfig {
    BuildConfig::Standard {
        sapling_anchor: None,
        orchard_anchor: None,
        ironwood_anchor,
        orchard_padding: BundlePadding::DEFAULT,
        ironwood_padding: BundlePadding::DEFAULT,
    }
}

/// Writes and reads back `tx`. Reading checks the ZIP 248 bundle-local rules again, so
/// every built transaction that passes through here satisfies them.
fn round_trip(tx: &Transaction) -> Transaction {
    let mut bytes = Vec::new();
    tx.write(&mut bytes).unwrap();
    let parsed = Transaction::read(&bytes[..], BranchId::Nu8).unwrap();
    assert_eq!(parsed.txid(), tx.txid());
    parsed
}

/// The sum of a v7 transaction's value pool deltas, which consensus requires to be zero.
fn delta_sum(tx: &Transaction) -> i64 {
    tx.value_pool_deltas()
        .unwrap()
        .iter()
        .map(|d| d.value.get())
        .sum()
}

#[test]
fn builder_makes_v7_only_on_request() {
    // Without a request, the builder keeps the oldest format NU8 accepts.
    let mut legacy = Builder::new(
        network(),
        NU8.into(),
        BuildConfig::Coinbase { miner_data: None },
    );
    legacy
        .add_transparent_output(
            &TransparentAddress::PublicKeyHash([7; 20]),
            Zatoshis::const_from_u64(1),
        )
        .unwrap();
    assert_eq!(build_coinbase(legacy).unwrap().version(), TxVersion::V6);

    let mut builder = Builder::new(network(), NU8.into(), standard(None));
    builder
        .propose_version::<Infallible>(TxVersion::V7)
        .unwrap();

    // Before NU8, v7 is not valid.
    let mut early = Builder::new(network(), (NU8 - 1).into(), standard(None));
    assert_matches!(
        early.propose_version::<Infallible>(TxVersion::V7),
        Err(Error::TargetIncompatible(
            BranchId::Nu7,
            TxVersion::V7,
            None
        ))
    );
}

/// Consensus rejects a v7 transaction that expires above ZIP 203's limit, so the builder
/// refuses to make one, whether the expiry is set before or after v7 is proposed.
#[test]
fn v7_builder_rejects_an_expiry_height_above_the_limit() {
    let limit = BlockHeight::from_u32(499_999_999);
    let too_high = limit + 1;

    let mut early =
        Builder::new(network(), NU8.into(), standard(None)).with_expiry_height(too_high);
    assert_matches!(
        early.propose_version::<Infallible>(TxVersion::V7),
        Err(Error::InvalidExpiryHeight { expiry_height }) if expiry_height == too_high
    );

    let mut builder = Builder::new(network(), NU8.into(), standard(None));
    builder
        .propose_version::<Infallible>(TxVersion::V7)
        .unwrap();
    let signing_set = ::transparent::builder::TransparentSigningSet::new();
    assert_matches!(
        builder
            .with_expiry_height(too_high)
            .mock_build(&signing_set, &[], &[], thread_rng()),
        Err(Error::InvalidExpiryHeight { expiry_height }) if expiry_height == too_high
    );

    let mut at_limit =
        Builder::new(network(), NU8.into(), standard(None)).with_expiry_height(limit);
    at_limit
        .propose_version::<Infallible>(TxVersion::V7)
        .unwrap();
}

#[cfg(feature = "transparent-inputs")]
#[test]
fn transparent_v7_transaction_balances_and_signs() {
    use ::transparent::{
        builder::TransparentSigningSet,
        bundle::{OutPoint, TxOut},
        keys::{AccountPrivKey, NonHardenedChildIndex},
        sighash::{SighashType, SignableInput as TransparentSignableInput},
    };
    use zip32::AccountId;

    use super::transaction::{SpentOutputs, with_spent_outputs};
    use crate::transaction::{
        TxIdDigester,
        sighash::{SignableInput, signature_hash},
    };

    let mut builder = Builder::new(network(), NU8.into(), standard(None));
    builder
        .propose_version::<Infallible>(TxVersion::V7)
        .unwrap();

    let mut signing_set = TransparentSigningSet::new();
    let tsk = AccountPrivKey::from_seed(&network(), &[0u8; 32], AccountId::ZERO).unwrap();
    let pubkey = signing_set.add_key(
        tsk.derive_external_secret_key(NonHardenedChildIndex::ZERO)
            .unwrap(),
    );
    let prev_coin = TxOut::new(
        Zatoshis::const_from_u64(50_000),
        TransparentAddress::from_pubkey(&pubkey).script().into(),
    );
    for index in 0..2 {
        builder
            .add_transparent_p2pkh_input(pubkey, OutPoint::new([1; 32], index), prev_coin.clone())
            .unwrap();
    }
    builder
        .add_transparent_output(
            &TransparentAddress::PublicKeyHash([0; 20]),
            Zatoshis::const_from_u64(90_000),
        )
        .unwrap();

    #[cfg(feature = "std")]
    let before = crate::transaction::sighash_v7::PREFIXES_COMPUTED.get();
    let tx = builder
        .mock_build(&signing_set, &[], &[], thread_rng())
        .unwrap()
        .transaction()
        .clone();
    #[cfg(feature = "std")]
    assert_eq!(
        crate::transaction::sighash_v7::PREFIXES_COMPUTED.get() - before,
        1,
        "both transparent inputs must reuse one transaction-wide signing prefix"
    );
    let tx = round_trip(&tx);
    assert_eq!(tx.version(), TxVersion::V7);
    let fields = tx.v7_fields().unwrap();
    assert_eq!(fields.coinbase_bundle, None);
    assert_eq!(
        fields.value_deltas.transparent,
        ZatBalance::const_from_i64(10_000)
    );
    assert_eq!(fields.value_deltas.fee, ZatBalance::const_from_i64(-10_000));
    assert_eq!(delta_sum(&tx), 0);

    // The P2PKH signature verifies against the v7 digest of its input, which commits to
    // the spent output, and its hash type is SIGHASH_ALL.
    let verifying = with_spent_outputs(
        &tx,
        SpentOutputs {
            reads: Default::default(),
            amounts: vec![prev_coin.value(); 2],
            script_pubkeys: vec![prev_coin.script_pubkey().clone(); 2],
        },
    );
    let txid_parts = verifying.digest(TxIdDigester);
    let bundle = verifying.transparent_bundle().unwrap();
    assert_eq!(bundle.vin.len(), 2);
    for (index, txin) in bundle.vin.iter().enumerate() {
        let sighash = signature_hash(
            &verifying,
            &SignableInput::Transparent(
                TransparentSignableInput::from_parts(
                    bundle,
                    SighashType::ALL,
                    index,
                    prev_coin.script_pubkey(),
                    prev_coin.script_pubkey(),
                    prev_coin.value(),
                )
                .unwrap(),
            ),
            &txid_parts,
        )
        .unwrap();
        let script_sig = &txin.script_sig().0.0;
        let sig_len = usize::from(script_sig[0]);
        let (der, hash_type) = script_sig[1..=sig_len].split_at(sig_len - 1);
        assert_eq!(hash_type, [SighashType::ALL.encode()]);
        let signature = secp256k1::ecdsa::Signature::from_der(der).unwrap();
        let message = secp256k1::Message::from_digest(*sighash.as_ref());
        signature.verify(message, &pubkey).unwrap();

        // The input passes the script interpreter under the v7 rules, which require
        // SIGHASH_ALL, with the v7 digest of whatever hash type a signature states.
        let checker = zcash_script::interpreter::CallbackTransactionSignatureChecker {
            sighash: &|script_code, hash_type| {
                let script_code = ::transparent::address::Script(script_code.clone());
                let hash_type = u8::try_from(hash_type.raw_bits()).ok()?;
                let input = TransparentSignableInput::from_parts(
                    bundle,
                    SighashType::parse(hash_type)?,
                    index,
                    &script_code,
                    prev_coin.script_pubkey(),
                    prev_coin.value(),
                )
                .ok()?;
                signature_hash(&verifying, &SignableInput::Transparent(input), &txid_parts)
                    .ok()
                    .map(|sighash| *sighash.as_ref())
            },
            lock_time: tx.lock_time().into(),
            is_final: txin.sequence() == u32::MAX,
        };
        let spend = |script_sig: Vec<u8>| {
            zcash_script::script::Raw::from_raw_parts(
                script_sig,
                prev_coin.script_pubkey().0.0.clone(),
            )
            .eval(
                zcash_script::interpreter::Flags::P2SH
                    | zcash_script::interpreter::Flags::CHECKLOCKTIMEVERIFY
                    | zcash_script::interpreter::Flags::SigHashAllOnly,
                &checker,
            )
            .map_err(|(_, e)| e)
        };
        assert_eq!(spend(script_sig.clone()), Ok(true));

        // The same signature with another hash type byte fails the SIGHASH_ALL rule.
        let mut other_hash_type = script_sig.clone();
        other_hash_type[sig_len] = SighashType::ALL_ANYONECANPAY.encode();
        assert_matches!(
            spend(other_hash_type),
            Err(zcash_script::script::Error::Interpreter(
                _,
                zcash_script::interpreter::Error::SigHashNotAll
            ))
        );
    }
}

/// The builder writes a post-quantum output into the transparent bundle of a v7
/// transaction, which it selects on its own at NU8 and requires. The output carries the
/// format, the scheme and the commitment as fields, and survives a wire round trip.
#[cfg(feature = "transparent-inputs")]
#[test]
fn v7_builder_creates_a_post_quantum_output() {
    use ::transparent::{
        builder::TransparentSigningSet,
        bundle::{OutPoint, TxOut},
        keys::{AccountPrivKey, NonHardenedChildIndex},
        pq::ParameterSet,
    };
    use zip32::AccountId;

    let commitment = [9u8; 32];
    let parameters = ParameterSet::Bonsai;
    let mut builder = Builder::new(network(), NU8.into(), standard(None));

    let mut signing_set = TransparentSigningSet::new();
    let tsk = AccountPrivKey::from_seed(&network(), &[0u8; 32], AccountId::ZERO).unwrap();
    let pubkey = signing_set.add_key(
        tsk.derive_external_secret_key(NonHardenedChildIndex::ZERO)
            .unwrap(),
    );
    let prev_coin = TxOut::new(
        Zatoshis::const_from_u64(50_000),
        TransparentAddress::from_pubkey(&pubkey).script().into(),
    );
    builder
        .add_transparent_p2pkh_input(pubkey, OutPoint::new([1; 32], 0), prev_coin)
        .unwrap();
    builder
        .add_transparent_pq_output::<Infallible>(
            parameters,
            &commitment,
            Zatoshis::const_from_u64(30_000),
        )
        .unwrap();
    for version in [TxVersion::V5, TxVersion::V6] {
        assert_matches!(
            builder.propose_version::<Infallible>(version),
            Err(Error::PqRequiresV7(v)) if v == version
        );
    }
    let change = TransparentAddress::from_pubkey(&pubkey);
    builder
        .add_transparent_output(&change, Zatoshis::const_from_u64(5_000))
        .unwrap();

    let tx = builder
        .mock_build(&signing_set, &[], &[], thread_rng())
        .unwrap()
        .transaction()
        .clone();
    let tx = round_trip(&tx);
    assert_eq!(tx.version(), TxVersion::V7);
    assert_eq!(delta_sum(&tx), 0);
    // One transparent delta covers the legacy and the PQ outputs.
    assert_eq!(
        tx.v7_fields().unwrap().value_deltas.transparent,
        ZatBalance::const_from_i64(50_000 - 5_000 - 30_000)
    );

    // The legacy outputs keep the change, and the PQ output is not a script there.
    let vout = &tx.transparent_bundle().unwrap().vout;
    assert_eq!(vout.len(), 1);
    let outputs = tx.pq_parts().unwrap().outputs();
    assert_eq!(outputs.len(), 1);
    assert_eq!(outputs[0].value(), Zatoshis::const_from_u64(30_000));
    assert_eq!(outputs[0].parameters(), Some(parameters));
    assert_eq!((outputs[0].format(), outputs[0].scheme()), (0, 1));
    assert_eq!(outputs[0].commitment(), &commitment);
}

/// The builder makes a transaction for a block at its target height, so it refuses to
/// pay or spend a PQ format and scheme pair that is not defined there: Bonsai before
/// NU8, and every other pair at every height.
#[test]
fn the_builder_refuses_pq_pairs_undefined_at_its_target_height() {
    use crate::transaction::v7::PqTxOut;
    use ::transparent::{bundle::OutPoint, pq::ParameterSet};

    let value = Zatoshis::const_from_u64(1_000);
    let (key, commitment) = pq_key(3);
    let bonsai = PqTxOut::new(value, ParameterSet::Bonsai, commitment);
    let outpoint = OutPoint::new([2; 32], 0);

    let mut early = Builder::new(network(), (NU8 - 1).into(), standard(None));
    assert_matches!(
        early.add_transparent_pq_output::<Infallible>(ParameterSet::Bonsai, &commitment, value),
        Err(Error::PqPairUndefined)
    );
    assert_matches!(
        early.add_transparent_pq_input_external::<Infallible>(
            &key.public_key(),
            outpoint.clone(),
            bonsai
        ),
        Err(Error::PqPairUndefined)
    );

    let mut builder = Builder::new(network(), NU8.into(), standard(None));
    builder
        .add_transparent_pq_output::<Infallible>(ParameterSet::Bonsai, &commitment, value)
        .unwrap();
    for (format, scheme) in [(0, 0), (0, 2), (1, 1), (0xff, 0xff)] {
        let undefined = PqTxOut::from_parts(value, format, scheme, commitment);
        assert_matches!(
            builder.add_transparent_pq_input_external::<Infallible>(
                &key.public_key(),
                outpoint.clone(),
                undefined
            ),
            Err(Error::PqPairUndefined)
        );
    }
    builder
        .add_transparent_pq_input_external::<Infallible>(&key.public_key(), outpoint, bonsai)
        .unwrap();
}

/// A removal from circulation (ZIP 233) is paid like an output, and the NSM delta is its
/// negation. Only a v7 transaction can carry one, so the builder selects v7.
#[cfg(feature = "transparent-inputs")]
#[test]
fn v7_builder_removes_value_from_circulation() {
    use ::transparent::{
        builder::TransparentSigningSet,
        bundle::{OutPoint, TxOut},
        keys::{AccountPrivKey, NonHardenedChildIndex},
    };
    use zip32::AccountId;

    let mut builder = Builder::new(network(), NU8.into(), standard(None));
    let mut signing_set = TransparentSigningSet::new();
    let tsk = AccountPrivKey::from_seed(&network(), &[0u8; 32], AccountId::ZERO).unwrap();
    let pubkey = signing_set.add_key(
        tsk.derive_external_secret_key(NonHardenedChildIndex::ZERO)
            .unwrap(),
    );
    let prev_coin = TxOut::new(
        Zatoshis::const_from_u64(50_000),
        TransparentAddress::from_pubkey(&pubkey).script().into(),
    );
    builder
        .add_transparent_p2pkh_input(pubkey, OutPoint::new([1; 32], 0), prev_coin)
        .unwrap();
    builder.set_zip233_amount(Zatoshis::const_from_u64(40_000));
    for version in [TxVersion::V5, TxVersion::V6] {
        assert_matches!(
            builder.propose_version::<Infallible>(version),
            Err(Error::Zip233RequiresV7(v)) if v == version
        );
    }

    // The removal is the only output, and the input pays it and the 10,000 zatoshi fee.
    let tx = builder
        .mock_build(&signing_set, &[], &[], thread_rng())
        .unwrap()
        .transaction()
        .clone();
    let tx = round_trip(&tx);
    assert_eq!(tx.version(), TxVersion::V7);
    assert!(tx.transparent_bundle().unwrap().vout.is_empty());
    assert_eq!(
        tx.v7_fields().unwrap().value_deltas,
        ValueDeltas {
            transparent: ZatBalance::const_from_i64(50_000),
            fee: ZatBalance::const_from_i64(-10_000),
            nsm: ZatBalance::const_from_i64(-40_000),
            ..ValueDeltas::default()
        }
    );
    assert_eq!(delta_sum(&tx), 0);
    assert_eq!(tx.check_v7_transaction_rules(), Ok(()));
}

/// A single Bonsai key, and the commitment of the PQ output that pays it.
fn pq_key(seed: u8) -> (::transparent::pq::bonsai::SigningKey, [u8; 32]) {
    use ::transparent::pq::{ParameterSet, bonsai, single_key};
    let key = bonsai::SigningKey::from_seed(bonsai::KeyMode::Regular, &[seed; bonsai::SEED_BYTES]);
    let commitment = single_key::commitment(ParameterSet::Bonsai, &key.public_key()).unwrap();
    (key, commitment)
}

/// The builder signs two PQ inputs beside a transparent one, in a v7 transaction whose
/// PQ inputs the PQ rules accept from what was written to the wire.
#[cfg(feature = "transparent-inputs")]
#[test]
fn v7_builder_signs_a_post_quantum_spend_beside_a_transparent_one() {
    use crate::transaction::{fees::zip317, v7::PqTxOut};
    use ::transparent::{
        builder::TransparentSigningSet,
        bundle::{OutPoint, TxOut},
        pq::ParameterSet,
    };

    let mut signing_set = TransparentSigningSet::new();
    let pubkey = signing_set.add_key(secp256k1::SecretKey::from_secret_bytes([1; 32]).unwrap());
    let transparent_coin = TxOut::new(
        Zatoshis::const_from_u64(50_000),
        TransparentAddress::from_pubkey(&pubkey).script().into(),
    );
    let (key_a, commitment_a) = pq_key(3);
    let (key_b, _) = pq_key(3);
    let pq_coins = [
        PqTxOut::new(
            Zatoshis::const_from_u64(1_000_000),
            ParameterSet::Bonsai,
            commitment_a,
        ),
        PqTxOut::new(
            Zatoshis::const_from_u64(2_000_000),
            ParameterSet::Bonsai,
            commitment_a,
        ),
    ];

    let mut builder = Builder::new(network(), NU8.into(), standard(None));
    builder
        .add_transparent_p2pkh_input(pubkey, OutPoint::new([1; 32], 0), transparent_coin.clone())
        .unwrap();
    // A key whose single-key script the coin does not commit to cannot spend it.
    let (other_key, _) = pq_key(4);
    assert_matches!(
        builder.add_transparent_pq_input::<Infallible>(
            other_key,
            OutPoint::new([2; 32], 0),
            pq_coins[0]
        ),
        Err(Error::PqInputKeyMismatch)
    );
    builder
        .add_transparent_pq_input::<Infallible>(key_a, OutPoint::new([2; 32], 0), pq_coins[0])
        .unwrap();
    builder
        .add_transparent_pq_input::<Infallible>(key_b, OutPoint::new([2; 32], 1), pq_coins[1])
        .unwrap();
    #[allow(deprecated)]
    let fee = builder.get_fee(&zip317::FeeRule::standard()).unwrap();
    // ZIP 317 counts the P2PKH input conservatively as 152 bytes and each single-key Bonsai input as its
    // 7,903 serialized bytes: the outpoint and sequence (40), `sighashInfo` (2), and a
    // 7,858-byte `scriptSig` with its 3-byte length. That makes
    // ceil((5 * 152 + 2 * 7,903) / 800) = 21 logical actions, at 5,000 zatoshis each.
    assert_eq!(fee, Zatoshis::const_from_u64(21 * 5_000));
    let total = 50_000 + 1_000_000 + 2_000_000;
    let (_, commitment_c) = pq_key(5);
    builder
        .add_transparent_pq_output::<Infallible>(
            ParameterSet::Bonsai,
            &commitment_c,
            Zatoshis::const_from_u64(total - fee.into_u64()),
        )
        .unwrap();

    let tx = builder
        .mock_build(&signing_set, &[], &[], thread_rng())
        .unwrap()
        .transaction()
        .clone();
    let tx = round_trip(&tx);
    assert_eq!(tx.version(), TxVersion::V7);
    assert_eq!(delta_sum(&tx), 0);
    tx.check_v7_transaction_rules().unwrap();
    // One transparent delta: every coin spent, legacy and PQ, less the PQ output, which
    // leaves the fee.
    let deltas = tx.v7_fields().unwrap().value_deltas;
    assert_eq!(deltas.transparent, ZatBalance::from(fee));

    let prepared = tx
        .prepare_pq_inputs(&[transparent_coin], &pq_coins)
        .unwrap();
    let estimated = crate::transaction::pq::single_key_script_sig_len(ParameterSet::Bonsai, 42);
    assert_eq!(estimated, 7_858);
    for index in 0..2 {
        let input = &tx.pq_parts().unwrap().inputs()[index];
        assert_eq!(input.script_sig().0.0.len(), estimated);
        assert_eq!(prepared.verify(index), Ok(()), "PQ input {index}");
    }
}

/// A coinbase transaction cannot spend a PQ coin, but a v7 one may pay a PQ output.
#[test]
fn v7_coinbase_may_pay_but_not_spend_a_post_quantum_output() {
    use crate::transaction::v7::PqTxOut;
    use ::transparent::{bundle::OutPoint, pq::ParameterSet};

    let height = BlockHeight::from_u32(NU8);
    let (key, commitment) = pq_key(3);
    let mut builder = Builder::new(network(), height, BuildConfig::V7Coinbase(v7_coinbase(0)));
    builder
        .add_transparent_pq_output::<Infallible>(
            ParameterSet::Bonsai,
            &commitment,
            Zatoshis::const_from_u64(312_500_000 - 37_500_000),
        )
        .unwrap();
    let tx = round_trip(&build_coinbase(builder).unwrap());
    assert!(tx.is_coinbase());
    assert_eq!(tx.pq_parts().unwrap().outputs().len(), 1);
    assert_eq!(delta_sum(&tx), 0);
    tx.check_v7_transaction_rules().unwrap();

    let mut builder = Builder::new(network(), height, BuildConfig::V7Coinbase(v7_coinbase(0)));
    builder
        .add_transparent_pq_input::<Infallible>(
            key,
            OutPoint::new([2; 32], 0),
            PqTxOut::new(
                Zatoshis::const_from_u64(1),
                ParameterSet::Bonsai,
                commitment,
            ),
        )
        .unwrap();
    assert!(build_coinbase(builder).is_err());
}

#[cfg(feature = "transparent-inputs")]
#[test]
fn v7_rejects_a_spend_that_pays_only_the_fee() {
    use ::transparent::{
        builder::TransparentSigningSet,
        bundle::{OutPoint, TxOut},
    };
    let mut signing_set = TransparentSigningSet::new();
    let pubkey = signing_set.add_key(secp256k1::SecretKey::from_secret_bytes([1; 32]).unwrap());
    let mut builder = Builder::new(network(), NU8.into(), standard(None));
    builder
        .propose_version::<Infallible>(TxVersion::V7)
        .unwrap();
    builder
        .add_transparent_p2pkh_input(
            pubkey,
            OutPoint::new([1; 32], 0),
            TxOut::new(
                Zatoshis::const_from_u64(10_000),
                TransparentAddress::from_pubkey(&pubkey).script().into(),
            ),
        )
        .unwrap();
    assert_matches!(
        builder.mock_build(&signing_set, &[], &[], thread_rng()),
        Err(Error::V7Transaction(
            crate::transaction::v7::TransactionRuleError::NoOutputs
        ))
    );
}

/// A shielding transaction's Orchard and Ironwood bundles, with real proofs, each verify
/// only against the per-signature v7 digests of their own pool. The two bundles have the
/// same number of actions, so only the pool distinguishes their digests.
#[cfg(feature = "transparent-inputs")]
#[test]
fn shielding_v7_transaction_signs_each_signature_over_its_own_digest() {
    use ::orchard::{
        ValuePool,
        bundle::{BatchError, BatchValidator},
    };
    use ::transparent::{
        builder::TransparentSigningSet,
        bundle::{OutPoint, TxOut},
        keys::{AccountPrivKey, NonHardenedChildIndex},
    };
    use zip32::AccountId;

    use super::transaction::{SpentOutputs, with_spent_outputs};
    use crate::transaction::{
        components::orchard, sighash::V7SignatureHashes, v7::ShieldedBundleType,
    };
    use zcash_protocol::memo::MemoBytes;

    // An Orchard note to spend. Orchard no longer pays other addresses, so an Orchard
    // bundle needs a spend.
    let orchard_sk = ::orchard::keys::SpendingKey::from_bytes([7; 32]).unwrap();
    let orchard_fvk = ::orchard::keys::FullViewingKey::from(&orchard_sk);
    let rho = ::orchard::note::Rho::from_bytes(&[1; 32]).unwrap();
    let rseed = (0u8..=255)
        .find_map(|b| ::orchard::note::RandomSeed::from_bytes([b; 32], &rho).into_option())
        .expect("at least one test rseed is valid");
    let orchard_note = ::orchard::Note::from_parts(
        orchard_fvk.address_at(0u32, ::orchard::keys::Scope::External),
        ::orchard::value::NoteValue::from_raw(30_000),
        rho,
        rseed,
        ::orchard::note::NoteVersion::V2,
    )
    .unwrap();
    let orchard_path = ::orchard::tree::MerklePath::from_parts(
        0,
        [::orchard::tree::MerkleHashOrchard::from_bytes(&[0; 32]).unwrap(); 32],
    );

    let mut builder = Builder::new(
        network(),
        NU8.into(),
        BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: Some(orchard_path.root(orchard_note.commitment().into())),
            ironwood_anchor: Some(::orchard::Anchor::empty_tree()),
            orchard_padding: BundlePadding::DEFAULT,
            ironwood_padding: BundlePadding::DEFAULT,
        },
    );
    builder
        .propose_version::<Infallible>(TxVersion::V7)
        .unwrap();

    let mut signing_set = TransparentSigningSet::new();
    let tsk = AccountPrivKey::from_seed(&network(), &[0u8; 32], AccountId::ZERO).unwrap();
    let pubkey = signing_set.add_key(
        tsk.derive_external_secret_key(NonHardenedChildIndex::ZERO)
            .unwrap(),
    );
    let prev_coin = TxOut::new(
        Zatoshis::const_from_u64(100_000),
        TransparentAddress::from_pubkey(&pubkey).script().into(),
    );
    builder
        .add_transparent_p2pkh_input(pubkey, OutPoint::fake(), prev_coin.clone())
        .unwrap();
    let recipient = ::orchard::keys::FullViewingKey::from(
        &::orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
    )
    .address_at(0u32, ::orchard::keys::Scope::External);
    builder
        .add_ironwood_output::<Infallible>(
            None,
            recipient,
            Zatoshis::const_from_u64(105_000),
            MemoBytes::empty(),
        )
        .unwrap();
    builder
        .add_orchard_spend::<Infallible>(orchard_fvk, orchard_note, orchard_path)
        .unwrap();

    #[cfg(feature = "std")]
    let before = crate::transaction::sighash_v7::PREFIXES_COMPUTED.get();
    let tx = builder
        .mock_build(
            &signing_set,
            &[],
            &[::orchard::keys::SpendAuthorizingKey::from(&orchard_sk)],
            thread_rng(),
        )
        .unwrap()
        .transaction()
        .clone();
    #[cfg(feature = "std")]
    assert_eq!(
        crate::transaction::sighash_v7::PREFIXES_COMPUTED.get() - before,
        1,
        "the transparent input and both shielded bundles must reuse one signing prefix"
    );
    let tx = round_trip(&tx);
    assert_eq!(delta_sum(&tx), 0);
    let ironwood = tx.ironwood_bundle().unwrap();
    assert!(ironwood.actions().len() >= 2, "padding adds a dummy spend");
    let orchard_bundle = tx.orchard_bundle().unwrap();
    assert_eq!(orchard_bundle.actions().len(), ironwood.actions().len());

    let verifying = with_spent_outputs(
        &tx,
        SpentOutputs {
            reads: Default::default(),
            amounts: vec![prev_coin.value()],
            script_pubkeys: vec![prev_coin.script_pubkey().clone()],
        },
    );
    let prepared = V7SignatureHashes::new(&verifying, &[]).unwrap();
    let sighashes = prepared
        .shielded_sighashes(ShieldedBundleType::Ironwood)
        .unwrap()
        .into_orchard_digests(ValuePool::Ironwood)
        .unwrap();
    let orchard_sighashes = prepared
        .shielded_sighashes(ShieldedBundleType::Orchard)
        .unwrap()
        .into_orchard_digests(ValuePool::Orchard)
        .unwrap();
    let circuit = orchard::bundle_version_for_branch(BranchId::Nu8, ::orchard::ValuePool::Ironwood)
        .unwrap()
        .circuit_version();
    let vk = ::orchard::circuit::VerifyingKey::build(circuit);
    let validates = |sighashes: &dyn Fn(&mut BatchValidator<'_>)| {
        let mut validator = BatchValidator::new(&vk);
        sighashes(&mut validator);
        validator.validate(thread_rng())
    };
    assert!(validates(&|v| v
        .add_bundle(ironwood, sighashes.clone())
        .unwrap()));
    assert!(!validates(&|v| v.add_bundle(ironwood, [0; 32]).unwrap()));

    // Each pool's bundle verifies against its own digests.
    assert!(validates(&|v| v
        .add_bundle(orchard_bundle, orchard_sighashes.clone())
        .unwrap()));

    // The validator rejects the other pool's digests before queuing a bundle.
    let mut validator = BatchValidator::new(&vk);
    assert_eq!(
        validator.add_bundle(orchard_bundle, sighashes),
        Err(BatchError::SignatureDigestPool {
            expected: ValuePool::Orchard,
            actual: ValuePool::Ironwood,
        })
    );
    assert_eq!(
        validator.add_bundle(ironwood, orchard_sighashes),
        Err(BatchError::SignatureDigestPool {
            expected: ValuePool::Ironwood,
            actual: ValuePool::Orchard,
        })
    );
}

fn deposit(lockbox_id: LockboxId, value: u64) -> LockboxDeposit {
    LockboxDeposit {
        lockbox_id,
        value: Zatoshis::const_from_u64(value),
    }
}

/// A block whose funding streams deposit 37,500,000 zatoshis into two lockboxes.
fn v7_coinbase(fees: u64) -> V7CoinbaseConfig {
    let mut config = V7CoinbaseConfig::new(
        Zatoshis::const_from_u64(312_500_000),
        vec![
            deposit(LockboxId::DEFERRED_POOL, 25_000_000),
            deposit(LockboxId::FDLDF_POOL, 12_500_000),
        ],
        Zatoshis::const_from_u64(fees),
    );
    config.coinbase_data = b"zakura".to_vec();
    config
}

/// The value a v7 coinbase transaction's outputs must pay for [`v7_coinbase`].
fn miner_reward(fees: u64, nsm: u64) -> u64 {
    312_500_000 - 37_500_000 + fees - nsm
}

fn coinbase_builder(config: V7CoinbaseConfig, paid: u64) -> Builder<LocalNetwork, ()> {
    let mut builder = Builder::new(network(), NU8.into(), BuildConfig::V7Coinbase(config));
    builder
        .add_transparent_output(
            &TransparentAddress::PublicKeyHash([7; 20]),
            Zatoshis::from_u64(paid).unwrap(),
        )
        .unwrap();
    builder
}

fn build_coinbase(builder: Builder<LocalNetwork, ()>) -> Result<Transaction, Error<Infallible>> {
    builder
        .build_coinbase(
            thread_rng(),
            &::sapling::prover::mock::MockSpendProver,
            &::sapling::prover::mock::MockOutputProver,
        )
        .map(|res| res.transaction().clone())
}

#[test]
fn v7_coinbase_states_its_block_and_balances() {
    let (fees, nsm) = (10_000, 6_000);
    let tx = build_coinbase(coinbase_builder(v7_coinbase(fees), miner_reward(fees, nsm))).unwrap();
    let tx = round_trip(&tx);

    assert_eq!(tx.version(), TxVersion::V7);
    assert!(tx.is_coinbase());
    assert_eq!(tx.expiry_height(), BlockHeight::from_u32(NU8));
    assert!(tx.transparent_bundle().unwrap().vin.is_empty());
    let coinbase = tx.coinbase_bundle().unwrap();
    assert_eq!(coinbase.block_height(), BlockHeight::from_u32(NU8));
    assert_eq!(coinbase.coinbase_data(), b"zakura");
    assert_eq!(
        tx.v7_fields().unwrap().value_deltas,
        ValueDeltas {
            transparent: -ZatBalance::const_from_i64(miner_reward(fees, nsm) as i64),
            coinbase: ZatBalance::const_from_i64(312_500_000 - 37_500_000 - 6_000),
            fee: ZatBalance::const_from_i64(10_000),
            nsm: ZatBalance::zero(),
        }
    );
    assert_eq!(delta_sum(&tx), 0);
    assert_eq!(
        tx.fee_paid(|_| -> Result<_, zcash_protocol::value::BalanceError> {
            unreachable!("a coinbase transaction spends nothing")
        }),
        Ok(Some(Zatoshis::ZERO))
    );
}

/// A v7 coinbase transaction may remove value from circulation (ZIP 233). Its outputs
/// then pay that much less.
#[test]
fn v7_coinbase_may_remove_value_from_circulation() {
    let (fees, nsm) = (10_000, 6_000);
    let mut builder = coinbase_builder(v7_coinbase(fees), miner_reward(fees, nsm) - 1_000_000);
    builder.set_zip233_amount(Zatoshis::const_from_u64(1_000_000));
    let tx = round_trip(&build_coinbase(builder).unwrap());
    assert_eq!(
        tx.v7_fields().unwrap().value_deltas.nsm,
        ZatBalance::const_from_i64(-1_000_000)
    );
    assert_eq!(delta_sum(&tx), 0);
    assert_eq!(tx.check_v7_transaction_rules(), Ok(()));
}

#[test]
fn v7_coinbase_derives_the_rounded_zip235_contribution() {
    use zcash_protocol::value::MAX_MONEY;
    for (fees, contribution) in [
        (0, 0),
        (10_000, 6_000),
        (10_001, 6_000),
        (10_002, 6_001),
        (10_003, 6_001),
        (10_004, 6_002),
        (10_005, 6_003),
        (10_006, 6_003),
        (10_007, 6_004),
        (10_008, 6_004),
        (10_009, 6_005),
        (MAX_MONEY, 1_260_000_000_000_000),
    ] {
        let payout = miner_reward(fees, contribution);
        let tx = build_coinbase(coinbase_builder(v7_coinbase(fees), payout)).unwrap();
        let deltas = &tx.v7_fields().unwrap().value_deltas;
        assert_eq!(
            i64::from(deltas.coinbase),
            275_000_000 - contribution as i64
        );
        assert_eq!(
            tx.transparent_bundle().unwrap().vout[0].value().into_u64(),
            payout
        );
        assert_eq!(tx.check_v7_transaction_rules(), Ok(()));
    }
}

/// From NU8 a coinbase transaction has no Sapling outputs (ZIP 219), so neither coinbase
/// configuration takes one. Before NU8 a coinbase transaction still can.
#[test]
fn coinbase_builders_refuse_sapling_outputs_from_nu8() {
    use ::sapling::{Diversifier, zip32::ExtendedSpendingKey};
    use zcash_protocol::memo::MemoBytes;

    let recipient = ExtendedSpendingKey::master(&[7; 32])
        .to_diversifiable_full_viewing_key()
        .diversified_address(Diversifier([0; 11]))
        .unwrap();
    let add_output = |height: u32, config| {
        Builder::new(network(), height.into(), config).add_sapling_output::<Infallible>(
            None,
            recipient,
            Zatoshis::const_from_u64(100_000),
            MemoBytes::empty(),
        )
    };
    for config in [
        BuildConfig::Coinbase { miner_data: None },
        BuildConfig::V7Coinbase(v7_coinbase(0)),
    ] {
        assert_matches!(
            add_output(NU8, config),
            Err(Error::SaplingBuilderNotAvailable)
        );
    }
    assert_matches!(
        add_output(NU8 - 1, BuildConfig::Coinbase { miner_data: None }),
        Ok(())
    );
}

#[test]
fn v7_coinbase_builder_rejects_inconsistent_inputs() {
    let (fees, nsm) = (10_000, 6_000);
    let reward = miner_reward(fees, nsm);
    assert_matches!(
        build_coinbase(coinbase_builder(v7_coinbase(fees), reward - 1)),
        Err(Error::ChangeRequired(_))
    );
    assert_matches!(
        build_coinbase(coinbase_builder(v7_coinbase(fees), reward + 1)),
        Err(Error::InsufficientFunds(_))
    );
    // Each deposit fits in the subsidy, but together they exceed it.
    let mut overdrawn = v7_coinbase(fees);
    overdrawn.lockbox_deposits = vec![
        deposit(LockboxId::DEFERRED_POOL, 312_500_000),
        deposit(LockboxId::FDLDF_POOL, 1),
    ];
    assert_matches!(
        build_coinbase(coinbase_builder(overdrawn, reward)),
        Err(Error::V7Coinbase(CoinbaseError::LockboxExceedsSubsidy))
    );
    let mut chatty = v7_coinbase(fees);
    chatty.coinbase_data = vec![0; 95];
    assert_matches!(
        build_coinbase(coinbase_builder(chatty, reward)),
        Err(Error::V7Coinbase(CoinbaseError::CoinbaseDataTooLong))
    );

    // Before NU8 a v7 coinbase transaction is not valid.
    let early = Builder::new(
        network(),
        (NU8 - 1).into(),
        BuildConfig::V7Coinbase(v7_coinbase(fees)),
    );
    assert_matches!(
        build_coinbase(early),
        Err(Error::TargetIncompatible(
            BranchId::Nu7,
            TxVersion::V7,
            None
        ))
    );

    // The coinbase configuration fixes the version.
    let mut legacy = Builder::new(
        network(),
        NU8.into(),
        BuildConfig::Coinbase { miner_data: None },
    );
    assert_matches!(
        legacy.propose_version::<Infallible>(TxVersion::V7),
        Err(Error::CoinbaseVersionMismatch(TxVersion::V7))
    );
    let mut v7 = coinbase_builder(v7_coinbase(fees), reward);
    assert_matches!(
        v7.propose_version::<Infallible>(TxVersion::V6),
        Err(Error::CoinbaseVersionMismatch(TxVersion::V6))
    );
}

/// A v7 coinbase transaction spends nothing, so the builder refuses transparent inputs
/// instead of building a transaction that breaks the bundle-local rules.
#[cfg(feature = "transparent-inputs")]
#[test]
fn v7_coinbase_builder_rejects_transparent_inputs() {
    use ::transparent::{
        builder::TransparentSigningSet,
        bundle::{OutPoint, TxOut},
        keys::{AccountPrivKey, NonHardenedChildIndex},
    };
    use zip32::AccountId;

    let (fees, nsm) = (10_000, 6_000);
    let mut builder = coinbase_builder(v7_coinbase(fees), miner_reward(fees, nsm));
    let tsk = AccountPrivKey::from_seed(&network(), &[0u8; 32], AccountId::ZERO).unwrap();
    let pubkey = TransparentSigningSet::new().add_key(
        tsk.derive_external_secret_key(NonHardenedChildIndex::ZERO)
            .unwrap(),
    );
    let prev_coin = TxOut::new(
        Zatoshis::const_from_u64(50_000),
        TransparentAddress::from_pubkey(&pubkey).script().into(),
    );
    builder
        .add_transparent_p2pkh_input(pubkey, OutPoint::fake(), prev_coin)
        .unwrap();
    assert_matches!(
        build_coinbase(builder),
        Err(Error::Coinbase(
            ::transparent::coinbase::Error::UnexpectedInputs
        ))
    );
}

/// The coinbase bundle's delta can be negative, when the ZIP 235 fee contribution
/// exceeds what is left of the subsidy after the lockbox deposit.
#[test]
fn v7_coinbase_delta_can_be_negative() {
    let mut config = V7CoinbaseConfig::new(
        Zatoshis::const_from_u64(1_000),
        vec![],
        Zatoshis::const_from_u64(10_000),
    );
    config.miner_poll = Some(
        crate::transaction::v7::MinerPoll::new(
            vec![crate::transaction::v7::MinerSignal {
                signal_code: 4,
                level_of_support: 2,
            }],
            [9; 16],
        )
        .unwrap(),
    );
    let tx = build_coinbase(coinbase_builder(config.clone(), 1_000 + 10_000 - 6_000)).unwrap();
    let tx = round_trip(&tx);
    assert_eq!(
        tx.v7_fields().unwrap().value_deltas.coinbase,
        ZatBalance::const_from_i64(-5_000)
    );
    assert_eq!(delta_sum(&tx), 0);
    assert_eq!(
        tx.coinbase_bundle().unwrap().miner_poll(),
        config.miner_poll.as_ref()
    );
}

#[test]
fn shielded_coinbase_payouts_are_publicly_recoverable() {
    use ::sapling::{
        Diversifier,
        keys::OutgoingViewingKey,
        note_encryption::{Zip212Enforcement, try_sapling_output_recovery},
        zip32::ExtendedSpendingKey,
    };
    use zcash_protocol::memo::MemoBytes;

    let sapling_recipient = ExtendedSpendingKey::master(&[7; 32])
        .to_diversifiable_full_viewing_key()
        .diversified_address(Diversifier([0; 11]))
        .unwrap();
    let ironwood_recipient = ::orchard::keys::FullViewingKey::from(
        &::orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
    )
    .address_at(0u32, ::orchard::keys::Scope::External);

    // A coinbase transaction pays Sapling outputs only before NU8 (ZIP 219).
    for (config, height, sapling) in [
        (BuildConfig::Coinbase { miner_data: None }, NU8 - 1, 100_000),
        (BuildConfig::V7Coinbase(v7_coinbase(0)), NU8, 0),
    ] {
        let mut builder = Builder::new(network(), height.into(), config);
        if sapling > 0 {
            builder
                .add_sapling_output::<Infallible>(
                    Some(OutgoingViewingKey([1; 32])),
                    sapling_recipient,
                    Zatoshis::const_from_u64(sapling),
                    MemoBytes::empty(),
                )
                .unwrap();
        }
        builder
            .add_ironwood_output::<Infallible>(
                None,
                ironwood_recipient,
                Zatoshis::const_from_u64(miner_reward(0, 0) - sapling),
                MemoBytes::empty(),
            )
            .unwrap();
        #[cfg(feature = "std")]
        let before = crate::transaction::sighash_v6::SHIELDED_DIGESTS_COMPUTED.get();
        let tx = round_trip(&build_coinbase(builder).unwrap());
        #[cfg(feature = "std")]
        assert_eq!(
            crate::transaction::sighash_v6::SHIELDED_DIGESTS_COMPUTED.get() - before,
            usize::from(tx.version() == TxVersion::V6),
            "the two pre-v7 shielded pools share one digest"
        );

        if sapling > 0 {
            let outputs = tx.sapling_bundle().unwrap().shielded_outputs();
            assert_eq!(outputs.len(), 1);
            let (note, recipient, _) = try_sapling_output_recovery(
                &OutgoingViewingKey([0; 32]),
                &outputs[0],
                Zip212Enforcement::On,
            )
            .unwrap();
            assert_eq!(recipient, sapling_recipient);
            assert_eq!(note.value().inner(), sapling);
        } else {
            assert!(tx.sapling_bundle().is_none());
        }
        let ironwood = tx.ironwood_bundle().unwrap();
        assert_eq!(ironwood.actions().len(), 1);
        let (note, recipient, _) = ironwood
            .recover_output_with_ovk(0, &[0; 32].into())
            .unwrap();
        assert_eq!(recipient, ironwood_recipient);
        assert_eq!(note.value().inner(), miner_reward(0, 0) - sapling);
    }
}

/// A v7 coinbase transaction can pay its miner in the Ironwood pool, whose dummy spends
/// and binding signature sign their own v7 digests.
#[test]
fn v7_coinbase_with_ironwood_reward_verifies() {
    use crate::transaction::{
        components::orchard, sighash::V7SignatureHashes, v7::ShieldedBundleType,
    };
    use zcash_protocol::memo::MemoBytes;

    let (fees, nsm) = (10_000, 6_000);
    let reward = miner_reward(fees, nsm);
    let mut builder = coinbase_builder(v7_coinbase(fees), reward - 100_000);
    let recipient = ::orchard::keys::FullViewingKey::from(
        &::orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
    )
    .address_at(0u32, ::orchard::keys::Scope::External);
    builder
        .add_ironwood_output::<Infallible>(
            None,
            recipient,
            Zatoshis::const_from_u64(100_000),
            MemoBytes::empty(),
        )
        .unwrap();
    let tx = round_trip(&build_coinbase(builder).unwrap());
    assert_eq!(delta_sum(&tx), 0);
    let ironwood = tx.ironwood_bundle().unwrap();
    assert_eq!(i64::from(*ironwood.value_balance()), -100_000);

    let verifying = super::transaction::with_spent_outputs(
        &tx,
        super::transaction::SpentOutputs {
            reads: Default::default(),
            amounts: vec![],
            script_pubkeys: vec![],
        },
    );
    let sighashes = V7SignatureHashes::new(&verifying, &[])
        .unwrap()
        .shielded_sighashes(ShieldedBundleType::Ironwood)
        .unwrap()
        .into_orchard_digests(::orchard::ValuePool::Ironwood)
        .unwrap();
    let vk = ::orchard::circuit::VerifyingKey::build(
        orchard::bundle_version_for_branch(BranchId::Nu8, ::orchard::ValuePool::Ironwood)
            .unwrap()
            .circuit_version(),
    );
    let mut validator = ::orchard::bundle::BatchValidator::new(&vk);
    validator.add_bundle(ironwood, sighashes).unwrap();
    assert!(validator.validate(thread_rng()));
}

/// A v7 PCZT without post-quantum inputs or outputs carries transparent parts.
#[cfg(feature = "pczt")]
#[test]
fn pczt_supports_transparent_only_v7() {
    let fee_rule = crate::transaction::fees::zip317::FeeRule::standard();
    let v7_builder = || {
        let mut builder = Builder::new(network(), NU8.into(), standard(None));
        builder
            .propose_version::<Infallible>(TxVersion::V7)
            .unwrap();
        builder
    };

    // An empty v7 transaction gets past the version check to the balance check.
    assert_matches!(
        v7_builder().build_for_pczt(thread_rng(), &fee_rule),
        Err(Error::InsufficientFunds(_))
    );

    // A funded transparent-only v7 transaction gives v7 parts.
    #[cfg(feature = "transparent-inputs")]
    {
        use ::transparent::{
            builder::TransparentSigningSet,
            bundle::{OutPoint, TxOut},
        };

        let mut builder = v7_builder();
        let pubkey = TransparentSigningSet::new()
            .add_key(secp256k1::SecretKey::from_secret_bytes([1; 32]).unwrap());
        let value = Zatoshis::const_from_u64(50_000);
        builder
            .add_transparent_p2pkh_input(
                pubkey,
                OutPoint::new([1; 32], 0),
                TxOut::new(
                    value,
                    TransparentAddress::from_pubkey(&pubkey).script().into(),
                ),
            )
            .unwrap();
        #[allow(deprecated)]
        let fee = builder.get_fee(&fee_rule).unwrap();
        builder
            .add_transparent_output(
                &TransparentAddress::PublicKeyHash([0; 20]),
                (value - fee).unwrap(),
            )
            .unwrap();
        let parts = builder
            .build_for_pczt(thread_rng(), &fee_rule)
            .unwrap()
            .pczt_parts;
        assert_eq!(parts.version, TxVersion::V7);
        assert!(parts.transparent.is_some());
        assert!(parts.pq_transparent.is_none());
    }
}

/// A v7 PCZT does not represent a coinbase transaction.
#[cfg(feature = "pczt")]
#[test]
fn pczt_does_not_support_v7_coinbase() {
    let fee_rule = crate::transaction::fees::zip317::FeeRule::standard();
    let coinbase = Builder::new(
        network(),
        NU8.into(),
        BuildConfig::V7Coinbase(v7_coinbase(0)),
    );
    assert_matches!(
        coinbase.build_for_pczt(thread_rng(), &fee_rule),
        Err(Error::PcztUnsupported(TxVersion::V7))
    );
}

/// A v7 builder with every shielded pool configured, the Orchard-family ones under
/// `orchard_padding` and `ironwood_padding`, and one post-quantum input that funds it.
#[cfg(feature = "pczt")]
fn pczt_v7_builder(
    orchard_padding: BundlePadding,
    ironwood_padding: BundlePadding,
) -> Builder<LocalNetwork, ()> {
    use ::transparent::{bundle::OutPoint, pq::ParameterSet};

    let mut builder = Builder::new(
        network(),
        NU8.into(),
        BuildConfig::Standard {
            sapling_anchor: Some(::sapling::Anchor::empty_tree()),
            orchard_anchor: Some(::orchard::Anchor::empty_tree()),
            ironwood_anchor: Some(::orchard::Anchor::empty_tree()),
            orchard_padding,
            ironwood_padding,
        },
    );
    builder
        .propose_version::<Infallible>(TxVersion::V7)
        .unwrap();
    let (key, commitment) = pq_key(3);
    builder
        .add_transparent_pq_input_external::<Infallible>(
            &key.public_key(),
            OutPoint::new([2; 32], 0),
            crate::transaction::v7::PqTxOut::new(
                Zatoshis::const_from_u64(1_000_000),
                ParameterSet::Bonsai,
                commitment,
            ),
        )
        .unwrap();
    builder
}

/// Pays the rest of the post-quantum input of a [`pczt_v7_builder`] builder, after the
/// fee, to a post-quantum output, so that the transaction balances.
#[cfg(feature = "pczt")]
fn pay_pq_change(builder: &mut Builder<LocalNetwork, ()>) {
    #[allow(deprecated)]
    let fee = builder
        .get_fee(&crate::transaction::fees::zip317::FeeRule::standard())
        .unwrap();
    let (_, change) = pq_key(5);
    builder
        .add_transparent_pq_output::<Infallible>(
            ::transparent::pq::ParameterSet::Bonsai,
            &change,
            (Zatoshis::const_from_u64(1_000_000) - fee).unwrap(),
        )
        .unwrap();
}

/// The padding that requires a bundle in a pool without spends or outputs.
#[cfg(feature = "pczt")]
const REQUIRED_PADDING: BundlePadding = BundlePadding {
    bundle_required: true,
    ..BundlePadding::DEFAULT
};

/// A wallet-controlled Orchard change output keeps the bundle even when its value is zero.
#[cfg(feature = "pczt")]
#[test]
fn pczt_carries_v7_orchard_change() {
    let mut builder = pczt_v7_builder(BundlePadding::DEFAULT, BundlePadding::DEFAULT);
    let fvk = ::orchard::keys::FullViewingKey::from(
        &::orchard::keys::SpendingKey::from_bytes([0; 32]).unwrap(),
    );
    let recipient = fvk.address_at(0u32, ::orchard::keys::Scope::Internal);
    builder
        .add_orchard_change_output::<Infallible>(
            fvk,
            None,
            recipient,
            Zatoshis::ZERO,
            zcash_protocol::memo::MemoBytes::empty(),
        )
        .unwrap();
    pay_pq_change(&mut builder);
    let parts = builder
        .build_for_pczt(
            thread_rng(),
            &crate::transaction::fees::zip317::FeeRule::standard(),
        )
        .unwrap()
        .pczt_parts;
    let orchard = parts.orchard.unwrap();
    assert_eq!(orchard.actions().len(), 2);
    assert!(
        orchard
            .actions()
            .iter()
            .any(|a| a.output().recipient().as_ref() == Some(&recipient))
    );
}

/// A v7 PCZT carries the Orchard and Ironwood actions that required padding builds in
/// pools without spends or outputs.
#[cfg(feature = "pczt")]
#[test]
fn pczt_carries_v7_required_padding() {
    let mut builder = pczt_v7_builder(REQUIRED_PADDING, REQUIRED_PADDING);
    pay_pq_change(&mut builder);
    let parts = builder
        .build_for_pczt(
            thread_rng(),
            &crate::transaction::fees::zip317::FeeRule::standard(),
        )
        .unwrap()
        .pczt_parts;
    assert_eq!(parts.version, TxVersion::V7);
    assert!(parts.sapling.is_none());
    assert_eq!(parts.orchard.unwrap().actions().len(), 2);
    assert_eq!(parts.ironwood.unwrap().actions().len(), 2);
    assert!(parts.pq_transparent.is_some());
}

/// A v7 PCZT leaves out configured shielded pools that build nothing.
#[cfg(feature = "pczt")]
#[test]
fn pczt_supports_v7_with_unused_shielded_pools() {
    let mut builder = pczt_v7_builder(BundlePadding::DEFAULT, BundlePadding::DEFAULT);
    pay_pq_change(&mut builder);
    let parts = builder
        .build_for_pczt(
            thread_rng(),
            &crate::transaction::fees::zip317::FeeRule::standard(),
        )
        .unwrap()
        .pczt_parts;
    assert_eq!(parts.version, TxVersion::V7);
    assert!(parts.sapling.is_none());
    assert!(parts.orchard.is_none());
    assert!(parts.ironwood.is_none());
    assert!(parts.pq_transparent.is_some());
}

/// A v7 PCZT carries both its explicit fee (ZIP 2002) and any removal from circulation
/// (ZIP 233), including a transaction whose only output is the removal itself.
#[cfg(feature = "pczt")]
#[test]
fn pczt_carries_a_v7_removal_from_circulation() {
    let fee_rule = crate::transaction::fees::zip317::FeeRule::standard();

    // Standard v7 PCZT with a removal alongside a PQ change output.
    let mut builder = pczt_v7_builder(BundlePadding::DEFAULT, BundlePadding::DEFAULT);
    let removal = Zatoshis::const_from_u64(1_000);
    builder.set_zip233_amount(removal);
    let (_, change) = pq_key(5);
    let expected_fee = builder.get_fee(&fee_rule).unwrap();
    let change_value =
        ((Zatoshis::const_from_u64(1_000_000) - expected_fee).unwrap() - removal).unwrap();
    builder
        .add_transparent_pq_output::<Infallible>(
            ::transparent::pq::ParameterSet::Bonsai,
            &change,
            change_value,
        )
        .unwrap();
    let parts = builder
        .build_for_pczt(thread_rng(), &fee_rule)
        .unwrap()
        .pczt_parts;
    assert_eq!(parts.version, TxVersion::V7);
    assert_eq!(parts.fee, expected_fee);
    assert_eq!(parts.zip233_amount, removal);

    // A removal is an output for v7's non-empty-outputs rule even with no other outputs.
    let mut removal_only = pczt_v7_builder(BundlePadding::DEFAULT, BundlePadding::DEFAULT);
    let fee = removal_only.get_fee(&fee_rule).unwrap();
    let removal = (Zatoshis::const_from_u64(1_000_000) - fee).unwrap();
    removal_only.set_zip233_amount(removal);
    let parts = removal_only
        .build_for_pczt(thread_rng(), &fee_rule)
        .unwrap()
        .pczt_parts;
    assert_eq!(parts.fee, fee);
    assert_eq!(parts.zip233_amount, removal);
}

/// A v7 PCZT meets the rules that `build` checks, such as having an output, which a
/// transaction that pays its whole input to the fee lacks.
#[cfg(all(feature = "pczt", feature = "non-standard-fees"))]
#[test]
fn pczt_refuses_a_v7_spend_that_pays_only_the_fee() {
    let builder = pczt_v7_builder(BundlePadding::DEFAULT, BundlePadding::DEFAULT);
    let fee_rule =
        crate::transaction::fees::fixed::FeeRule::non_standard(Zatoshis::const_from_u64(1_000_000));
    assert_matches!(
        builder.build_for_pczt(thread_rng(), &fee_rule),
        Err(Error::V7Transaction(
            crate::transaction::v7::TransactionRuleError::NoOutputs
        ))
    );
}

#[test]
fn v7_builder_returns_mixed_sapling_anchors() {
    use ::sapling::{
        CommitmentTree, Diversifier, IncrementalWitness, Node, Rseed, zip32::ExtendedSpendingKey,
    };
    use ::transparent::builder::TransparentSigningSet;

    let key = ExtendedSpendingKey::master(&[7; 32]);
    let viewing_key = key.to_diversifiable_full_viewing_key();
    let recipient = viewing_key
        .diversified_address(Diversifier([0; 11]))
        .unwrap();
    let spends = [40_000, 0].map(|value| {
        let note = recipient.create_note(
            ::sapling::value::NoteValue::from_raw(value),
            Rseed::AfterZip212([3; 32]),
        );
        let mut tree = CommitmentTree::empty();
        tree.append(Node::from_cmu(&note.cmu())).unwrap();
        (note, IncrementalWitness::from_tree(tree).unwrap())
    });
    assert_ne!(spends[0].1.root(), spends[1].1.root());
    let mut builder = Builder::new(
        network(),
        NU8.into(),
        BuildConfig::Standard {
            sapling_anchor: Some(spends[0].1.root().into()),
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::DEFAULT,
            ironwood_padding: BundlePadding::DEFAULT,
        },
    );
    builder
        .propose_version::<Infallible>(TxVersion::V7)
        .unwrap();
    // Sapling accepts the zero-valued spend's witness even though it has another root.
    for (note, witness) in spends {
        builder
            .add_sapling_spend::<Infallible>(
                viewing_key.fvk().clone(),
                note,
                witness.path().unwrap(),
            )
            .unwrap();
    }
    builder
        .add_transparent_output(
            &TransparentAddress::PublicKeyHash([0; 20]),
            Zatoshis::const_from_u64(40_000 - 15_000),
        )
        .unwrap();
    assert_matches!(
        builder.mock_build(&TransparentSigningSet::new(), &[key], &[], thread_rng()),
        Err(Error::V7Bundle(
            crate::transaction::v7::BundleRuleError::MixedSaplingAnchors
        ))
    );
}

/// `sign` signs each real Sapling spend over the digest for its own position.
#[test]
fn sapling_spends_sign_their_own_digests() {
    use ::sapling::{Node, Rseed, zip32::ExtendedSpendingKey};
    use incrementalmerkletree::{frontier::CommitmentTree, witness::IncrementalWitness};
    use rand::RngExt;

    use super::transaction::{SpentOutputs, with_spent_outputs};
    use crate::transaction::{sighash::V7SignatureHashes, v7::ShieldedBundleType};
    use ::transparent::builder::TransparentSigningSet;

    let mut rng = thread_rng();
    let extsk = ExtendedSpendingKey::master(&[]);
    let dfvk = extsk.to_diversifiable_full_viewing_key();
    let to = dfvk.default_address().1;
    let notes = [40_000, 30_000].map(|value| {
        to.create_note(
            ::sapling::value::NoteValue::from_raw(value),
            Rseed::AfterZip212(rng.random()),
        )
    });
    let mut tree = CommitmentTree::<Node, 32>::empty();
    tree.append(Node::from_cmu(&notes[0].cmu())).unwrap();
    let mut witness0 = IncrementalWitness::from_tree(tree.clone()).unwrap();
    tree.append(Node::from_cmu(&notes[1].cmu())).unwrap();
    witness0.append(Node::from_cmu(&notes[1].cmu())).unwrap();
    let witness1 = IncrementalWitness::from_tree(tree).unwrap();

    let mut builder = Builder::new(
        network(),
        NU8.into(),
        BuildConfig::Standard {
            sapling_anchor: Some(witness0.root().into()),
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::DEFAULT,
            ironwood_padding: BundlePadding::DEFAULT,
        },
    );
    builder
        .propose_version::<Infallible>(TxVersion::V7)
        .unwrap();
    for (note, witness) in notes.iter().zip([&witness0, &witness1]) {
        builder
            .add_sapling_spend::<Infallible>(
                dfvk.fvk().clone(),
                note.clone(),
                witness.path().unwrap(),
            )
            .unwrap();
    }
    // Two Sapling spends with two padded outputs, and one transparent output, are three
    // logical actions under ZIP 317.
    builder
        .add_transparent_output(
            &TransparentAddress::PublicKeyHash([0; 20]),
            Zatoshis::const_from_u64(70_000 - 15_000),
        )
        .unwrap();
    let tx = builder
        .mock_build(&TransparentSigningSet::new(), &[extsk], &[], thread_rng())
        .unwrap()
        .transaction()
        .clone();
    let tx = round_trip(&tx);
    assert_eq!(delta_sum(&tx), 0);

    let verifying = with_spent_outputs(
        &tx,
        SpentOutputs {
            reads: Default::default(),
            amounts: vec![],
            script_pubkeys: vec![],
        },
    );
    let sighashes = V7SignatureHashes::new(&verifying, &[])
        .unwrap()
        .shielded_sighashes(ShieldedBundleType::Sapling)
        .unwrap();
    let spends = tx.sapling_bundle().unwrap().shielded_spends();
    assert_eq!(spends.len(), 2);
    for (index, spend) in spends.iter().enumerate() {
        for position in 0..spends.len() {
            assert_eq!(
                spend
                    .rk()
                    .verify(&sighashes.spend_auth()[position], spend.spend_auth_sig())
                    .is_ok(),
                position == index,
                "spend {index} checked against the digest for position {position}"
            );
        }
    }

    // The binding signature signs the binding digest, not a spend's digest.
    let bundle = tx.sapling_bundle().unwrap();
    let bvk = (::sapling::value::CommitmentSum::try_sum(spends.iter().map(|s| s.cv())).unwrap()
        - ::sapling::value::CommitmentSum::try_sum(
            bundle.shielded_outputs().iter().map(|o| o.cv()),
        )
        .unwrap())
    .into_bvk(*bundle.value_balance());
    let binding_sig = &bundle.authorization().binding_sig;
    assert!(bvk.verify(&sighashes.binding(), binding_sig).is_ok());
    assert!(bvk.verify(&sighashes.spend_auth()[0], binding_sig).is_err());
}

/// Signing post-quantum inputs outside the builder.
#[cfg(feature = "transparent-inputs")]
mod pq_external_signing {
    use alloc::vec::Vec;
    use core::convert::Infallible;

    use assert_matches::assert_matches;
    use rand::{SeedableRng, rngs::StdRng};

    use ::transparent::{
        address::TransparentAddress,
        builder::TransparentSigningSet,
        bundle::{OutPoint, TxOut},
        pq::{ParameterSet, bonsai, output::SIGNING_CONTEXT},
    };
    use zcash_protocol::value::Zatoshis;

    use super::{NU8, network, pq_key, round_trip, standard};
    use crate::transaction::{
        Transaction,
        builder::{
            Builder, Error, PqSignatureError, PqSigningRequest, PqSigningRequestId,
            PqUnsignedTransaction,
        },
        fees::zip317,
        v7::PqTxOut,
    };

    /// The seeds of the two PQ keys. The keys differ, so a signature by one is foreign to
    /// the other's input.
    const SEEDS: [u8; 2] = [3, 6];

    /// What a transaction with one transparent input and two PQ inputs spends.
    struct Spent {
        transparent: [TxOut; 1],
        pq: [PqTxOut; 2],
    }

    /// A builder for a transaction that spends one transparent coin and two PQ coins, and
    /// pays a PQ output. PQ input `i` is added by public key if `external[i]` is set, and
    /// with its signing key otherwise.
    fn builder(
        external: [bool; 2],
    ) -> (
        Builder<zcash_protocol::local_consensus::LocalNetwork, ()>,
        TransparentSigningSet,
        Spent,
    ) {
        let mut signing_set = TransparentSigningSet::new();
        let pubkey = signing_set.add_key(secp256k1::SecretKey::from_secret_bytes([1; 32]).unwrap());
        let transparent_coin = TxOut::new(
            Zatoshis::const_from_u64(50_000),
            TransparentAddress::from_pubkey(&pubkey).script().into(),
        );
        let mut builder = Builder::new(network(), NU8.into(), standard(None));
        builder
            .add_transparent_p2pkh_input(
                pubkey,
                OutPoint::new([1; 32], 0),
                transparent_coin.clone(),
            )
            .unwrap();
        let mut pq_coins = Vec::new();
        for (index, (seed, external)) in SEEDS.into_iter().zip(external).enumerate() {
            let (key, commitment) = pq_key(seed);
            let coin = PqTxOut::new(
                Zatoshis::const_from_u64(1_000_000 * (index as u64 + 1)),
                ParameterSet::Bonsai,
                commitment,
            );
            let outpoint = OutPoint::new([2; 32], index as u32);
            if external {
                builder
                    .add_transparent_pq_input_external::<Infallible>(
                        &key.public_key(),
                        outpoint,
                        coin,
                    )
                    .unwrap();
            } else {
                builder
                    .add_transparent_pq_input::<Infallible>(key, outpoint, coin)
                    .unwrap();
            }
            pq_coins.push(coin);
        }
        #[allow(deprecated)]
        let fee = builder.get_fee(&zip317::FeeRule::standard()).unwrap();
        let (_, change) = pq_key(5);
        builder
            .add_transparent_pq_output::<Infallible>(
                ParameterSet::Bonsai,
                &change,
                Zatoshis::const_from_u64(50_000 + 3_000_000 - fee.into_u64()),
            )
            .unwrap();
        let spent = Spent {
            transparent: [transparent_coin],
            pq: pq_coins.try_into().unwrap(),
        };
        (builder, signing_set, spent)
    }

    /// The transaction the builder signs on its own, with both PQ keys.
    fn software_built() -> (Transaction, Spent) {
        let (builder, signing_set, spent) = builder([false, false]);
        let tx = builder
            .mock_build(&signing_set, &[], &[], StdRng::seed_from_u64(1))
            .unwrap()
            .transaction()
            .clone();
        (tx, spent)
    }

    /// Builds up to the PQ signatures of the inputs added by public key, with mock provers.
    pub(super) fn build_for_signing(
        builder: Builder<zcash_protocol::local_consensus::LocalNetwork, ()>,
        signing_set: &TransparentSigningSet,
    ) -> PqUnsignedTransaction {
        builder
            .build_for_pq_signing(
                signing_set,
                &[],
                &[],
                StdRng::seed_from_u64(1),
                &::sapling::prover::mock::MockSpendProver,
                &::sapling::prover::mock::MockOutputProver,
                #[allow(deprecated)]
                &zip317::FeeRule::standard(),
            )
            .unwrap()
    }

    /// The transaction built up to the PQ signatures of the inputs marked `external`.
    fn build_unsigned(external: [bool; 2]) -> (PqUnsignedTransaction, Spent) {
        let (builder, signing_set, spent) = builder(external);
        (build_for_signing(builder, &signing_set), spent)
    }

    /// The bare signature that `seed`'s key makes for `request`, as a hardware signer would.
    pub(super) fn sign(seed: u8, request: &PqSigningRequest) -> Vec<u8> {
        pq_key(seed)
            .0
            .sign(request.digest(), request.signing_context())
            .unwrap()
    }

    /// Signs every request with the key its input was added with.
    fn signatures(unsigned: &PqUnsignedTransaction) -> Vec<(PqSigningRequestId, Vec<u8>)> {
        unsigned
            .pq_signing_requests()
            .iter()
            .map(|request| (request.id(), sign(SEEDS[request.pq_input()], request)))
            .collect()
    }

    /// Every PQ input of `tx`, which spends the legacy coins `transparent` and the PQ
    /// coins `pq`, passes the consensus check.
    pub(super) fn assert_verifies(tx: &Transaction, transparent: &[TxOut], pq: &[PqTxOut]) {
        let prepared = tx.prepare_pq_inputs(transparent, pq).unwrap();
        for index in 0..pq.len() {
            assert_eq!(prepared.verify(index), Ok(()), "PQ input {index}");
        }
    }

    pub(super) fn bytes(tx: &Transaction) -> Vec<u8> {
        let mut bytes = Vec::new();
        tx.write(&mut bytes).unwrap();
        bytes
    }

    #[test]
    fn external_signatures_give_the_software_transaction() {
        let (software, spent) = software_built();
        let (mut unsigned, _) = build_unsigned([true, true]);

        let prepared = software
            .prepare_pq_inputs(&spent.transparent, &spent.pq)
            .unwrap();
        let requests = unsigned.pq_signing_requests().to_vec();
        assert_eq!(requests.len(), 2);
        for (index, request) in requests.iter().enumerate() {
            // The legacy input comes first in the transparent bundle, but it does not count:
            // a request names its input by its index among the PQ inputs.
            assert_eq!(request.pq_input(), index);
            assert_eq!(request.parameters(), ParameterSet::Bonsai);
            assert_eq!(
                request.public_key(),
                &pq_key(SEEDS[index]).0.public_key()[..]
            );
            assert_eq!(request.signing_context(), SIGNING_CONTEXT);
            // The request's digest is the one consensus checks the input against: the
            // input's digest in the transparent bundle, at its index among the PQ inputs.
            assert_eq!(Some(*request.digest()), prepared.input_digest(index));
        }

        unsigned.apply_pq_signatures(signatures(&unsigned)).unwrap();
        // Applying signatures leaves the request list as it was.
        assert_eq!(unsigned.pq_signing_requests(), &requests[..]);
        let tx = round_trip(unsigned.finish().unwrap().transaction());
        assert_eq!(bytes(&tx), bytes(&software));
        assert_verifies(&tx, &spent.transparent, &spent.pq);
    }

    #[test]
    fn external_and_software_inputs_mix() {
        let (software, spent) = software_built();
        for external in [[true, false], [false, true]] {
            let (mut unsigned, _) = build_unsigned(external);
            // Only the external input needs the caller.
            let requests = unsigned.pq_signing_requests();
            assert_eq!(requests.len(), 1);
            let index = external.iter().position(|&e| e).unwrap();
            assert_eq!(requests[0].pq_input(), index);

            unsigned.apply_pq_signatures(signatures(&unsigned)).unwrap();
            let tx = round_trip(unsigned.finish().unwrap().transaction());
            assert_eq!(bytes(&tx), bytes(&software), "external inputs {external:?}");
            assert_verifies(&tx, &spent.transparent, &spent.pq);
        }
    }

    /// A signer that sees only bytes: the request batch out, the signature batch back.
    #[test]
    fn requests_and_signatures_cross_as_bytes() {
        use crate::transaction::builder::pq_signing_encoding::{
            decode_signatures, decode_signing_requests, encode_signatures,
        };

        let (software, spent) = software_built();
        let (mut unsigned, _) = build_unsigned([true, true]);

        // The wallet's side.
        let request_batch = unsigned.encode_signing_requests();

        // The signer's side, with nothing but the batch.
        let requests = decode_signing_requests(&request_batch).unwrap();
        assert_eq!(requests, unsigned.pq_signing_requests());
        let signed: Vec<_> = requests
            .iter()
            .map(|request| sign(SEEDS[request.pq_input()], request))
            .collect();
        let signature_batch = encode_signatures(
            requests
                .iter()
                .zip(&signed)
                .map(|(request, signature)| (request, signature.as_slice())),
        )
        .unwrap();

        // The wallet's side again.
        unsigned
            .apply_pq_signatures(decode_signatures(&signature_batch).unwrap())
            .unwrap();
        let tx = round_trip(unsigned.finish().unwrap().transaction());
        assert_eq!(bytes(&tx), bytes(&software));
        assert_verifies(&tx, &spent.transparent, &spent.pq);
    }

    #[test]
    fn a_missing_signature_is_refused() {
        let (unsigned, _) = build_unsigned([true, true]);
        let first = unsigned.pq_signing_requests()[0].id();
        assert_eq!(
            unsigned.finish().err(),
            Some(PqSignatureError::Missing(first))
        );

        let (mut unsigned, _) = build_unsigned([true, true]);
        let mut all = signatures(&unsigned);
        let (second, _) = all.pop().unwrap();
        unsigned.apply_pq_signatures(all).unwrap();
        assert_eq!(
            unsigned.finish().err(),
            Some(PqSignatureError::Missing(second))
        );
    }

    #[test]
    fn build_refuses_an_input_it_cannot_sign() {
        let (builder, signing_set, _) = builder([false, true]);
        let (unsigned, _) = build_unsigned([false, true]);
        let external = unsigned.pq_signing_requests()[0].id();
        assert_matches!(
            builder.mock_build(&signing_set, &[], &[], StdRng::seed_from_u64(1)),
            Err(Error::PqSignature(PqSignatureError::Missing(id))) if id == external
        );
    }

    #[test]
    fn a_duplicate_signature_is_refused_and_nothing_is_applied() {
        let (software, _) = software_built();
        let (mut unsigned, _) = build_unsigned([true, true]);
        let all = signatures(&unsigned);
        let first = all[0].clone();

        // Twice in one call: the call applies nothing, so the second input stays unsigned
        // and the first may still be applied once.
        assert_eq!(
            unsigned.apply_pq_signatures([all[1].clone(), first.clone(), first.clone()]),
            Err(PqSignatureError::Duplicate(first.0))
        );
        unsigned.apply_pq_signatures([first.clone()]).unwrap();
        // Once more in a later call.
        assert_eq!(
            unsigned.apply_pq_signatures([first.clone()]),
            Err(PqSignatureError::Duplicate(first.0))
        );
        unsigned.apply_pq_signatures([all[1].clone()]).unwrap();
        let tx = unsigned.finish().unwrap().transaction().clone();
        assert_eq!(bytes(&tx), bytes(&software));
    }

    #[test]
    fn a_signature_of_the_wrong_length_is_refused() {
        let (mut unsigned, _) = build_unsigned([true, true]);
        let (id, signature) = signatures(&unsigned).remove(0);
        let expected = bonsai::SIGNATURE_BYTES;

        // The builder requires an exact-length Bonsai signature.
        let mut with_hash_type = signature.clone();
        with_hash_type.push(::transparent::sighash::SIGHASH_ALL);
        assert_eq!(
            unsigned.apply_pq_signatures([(id, with_hash_type)]),
            Err(PqSignatureError::Length {
                id,
                expected,
                actual: expected + 1,
            })
        );
        unsigned.apply_pq_signatures([(id, signature)]).unwrap();
    }

    #[test]
    fn a_signature_that_does_not_verify_is_refused() {
        let (mut this, _) = build_unsigned([true, true]);
        let id = this.pq_signing_requests()[0].id();

        // Another key's signature over the right digest.
        let wrong_key = sign(4, &this.pq_signing_requests()[0]);
        assert_eq!(
            this.apply_pq_signatures([(id, wrong_key)]),
            Err(PqSignatureError::Invalid(id))
        );

        // The same request in a transaction with another expiry height has the same
        // identifier, since identifiers are input positions, but another digest. Its
        // signature passes the identifier check here and fails verification.
        let (builder, signing_set, _) = builder([true, true]);
        let other = build_for_signing(builder.with_expiry_height((NU8 + 100).into()), &signing_set);
        let other_request = &other.pq_signing_requests()[0];
        assert_eq!(other_request.id(), id);
        assert_eq!(
            this.apply_pq_signatures([(id, sign(SEEDS[0], other_request))]),
            Err(PqSignatureError::Invalid(id))
        );

        // The refusals applied nothing, so this transaction's own signatures still apply.
        this.apply_pq_signatures(signatures(&this)).unwrap();
        this.finish().unwrap();
    }

    #[test]
    fn a_signature_for_a_foreign_request_is_refused() {
        // An identifier for an input the builder signs itself.
        let (all_external, _) = build_unsigned([true, true]);
        let (mut mixed, _) = build_unsigned([false, true]);
        let software_id = all_external.pq_signing_requests()[0].id();
        let signature = sign(SEEDS[0], &all_external.pq_signing_requests()[0]);
        assert_eq!(
            mixed.apply_pq_signatures([(software_id, signature)]),
            Err(PqSignatureError::UnknownRequest(software_id))
        );

        // An identifier from a transaction with more PQ inputs than this one.
        let (mut builder, signing_set, _) = builder([true, true]);
        let (key, commitment) = pq_key(8);
        builder
            .add_transparent_pq_input_external::<Infallible>(
                &key.public_key(),
                OutPoint::new([2; 32], 2),
                // The input pays its own ZIP 317 fee: 10 logical actions.
                PqTxOut::new(
                    Zatoshis::const_from_u64(10 * 5_000),
                    ParameterSet::Bonsai,
                    commitment,
                ),
            )
            .unwrap();
        let larger = build_for_signing(builder, &signing_set);
        let foreign = &larger.pq_signing_requests()[2];
        assert_eq!(
            mixed.apply_pq_signatures([(foreign.id(), sign(8, foreign))]),
            Err(PqSignatureError::UnknownRequest(foreign.id()))
        );
    }

    #[test]
    fn an_external_input_must_match_its_coin() {
        let (_, commitment) = pq_key(3);
        let coin = PqTxOut::new(
            Zatoshis::const_from_u64(1_000),
            ParameterSet::Bonsai,
            commitment,
        );
        let mut builder = Builder::new(network(), NU8.into(), standard(None));
        let other_key = pq_key(4).0.public_key();
        for wrong in [&other_key[..], &other_key[..32], &[][..]] {
            assert_matches!(
                builder.add_transparent_pq_input_external::<Infallible>(
                    wrong,
                    OutPoint::new([2; 32], 0),
                    coin
                ),
                Err(Error::PqInputKeyMismatch)
            );
        }
    }

    /// A PQ input cannot spend the null outpoint, or an outpoint that a legacy or PQ
    /// input added before it spends. Either would make every signature of the
    /// transaction useless.
    #[test]
    fn a_pq_input_must_spend_a_new_outpoint() {
        let (builder_with_inputs, _, spent) = builder([true, false]);
        let (key, _) = pq_key(SEEDS[0]);
        let coin = spent.pq[0];
        for (mut builder, prevout) in [
            (builder_with_inputs, OutPoint::new([1; 32], 0)),
            (builder([true, false]).0, OutPoint::new([2; 32], 0)),
            (builder([true, false]).0, OutPoint::new([2; 32], 1)),
        ] {
            assert_matches!(
                builder.add_transparent_pq_input_external::<Infallible>(
                    &key.public_key(),
                    prevout.clone(),
                    coin
                ),
                Err(Error::PqInputDuplicatePrevout(p)) if p == prevout
            );
        }
        let mut builder = Builder::new(network(), NU8.into(), standard(None));
        assert_matches!(
            builder.add_transparent_pq_input_external::<Infallible>(
                &key.public_key(),
                OutPoint::NULL,
                coin
            ),
            Err(Error::PqInputNullPrevout)
        );
        assert_matches!(
            builder.add_transparent_pq_input::<Infallible>(key, OutPoint::NULL, coin),
            Err(Error::PqInputNullPrevout)
        );
    }

    /// A legacy input cannot spend the outpoint of a PQ input added before it. The P2PKH
    /// and P2SH adders refuse it. `Builder::add_transparent_input` cannot refuse an input,
    /// so the builder refuses such a transaction before it signs or builds anything.
    #[test]
    fn a_legacy_input_must_spend_a_new_outpoint() {
        use ::transparent::{
            builder::{Error as TransparentError, SpendInfo, TransparentInputInfo},
            util::hash160,
        };
        use zcash_script::{
            pattern::check_multisig,
            script::{Component, Evaluable, FromChain},
        };

        let secret = secp256k1::SecretKey::from_secret_bytes([1; 32]).unwrap();
        let pubkey = secp256k1::PublicKey::from_secret_key(&secret);
        let value = Zatoshis::const_from_u64(50_000);
        let p2pkh_coin = TxOut::new(
            value,
            TransparentAddress::from_pubkey(&pubkey).script().into(),
        );
        let redeem_script: FromChain =
            Component(check_multisig(1, &[&pubkey.serialize()], false).unwrap()).weaken();
        let p2sh_coin = TxOut::new(
            value,
            TransparentAddress::ScriptHash(hash160::hash(&redeem_script.to_bytes()))
                .script()
                .into(),
        );
        // PQ input 0 has its signing key and PQ input 1 is added by public key. A refused
        // input leaves the builder unchanged.
        let (mut builder, _, _) = builder([false, true]);
        for prevout in [OutPoint::new([2; 32], 0), OutPoint::new([2; 32], 1)] {
            assert_matches!(
                builder.add_transparent_p2pkh_input(pubkey, prevout.clone(), p2pkh_coin.clone()),
                Err(TransparentError::DuplicatePrevout(p)) if p == prevout
            );
            assert_matches!(
                builder.add_transparent_p2sh_input(
                    redeem_script.clone(),
                    prevout.clone(),
                    p2sh_coin.clone()
                ),
                Err(TransparentError::DuplicatePrevout(p)) if p == prevout
            );
        }
        // The builder still builds its balanced transaction, with its one legacy input.
        let parts = builder
            .build_for_pczt(StdRng::seed_from_u64(1), &zip317::FeeRule::standard())
            .unwrap()
            .pczt_parts;
        assert_eq!(parts.transparent.unwrap().inputs().len(), 1);

        // A balanced transaction whose PQ input spends `shared` and whose legacy input
        // spends `legacy`. The builder signs the PQ input if it has `key`, and a device
        // signs it otherwise.
        let shared = OutPoint::new([2; 32], 0);
        let (key, commitment) = pq_key(SEEDS[0]);
        let public_key = key.public_key();
        let (_, change) = pq_key(5);
        let pq_coin = PqTxOut::new(
            Zatoshis::const_from_u64(1_000_000),
            ParameterSet::Bonsai,
            commitment,
        );
        let spending = |key: Option<bonsai::SigningKey>, legacy: &OutPoint| {
            let mut builder = Builder::new(network(), NU8.into(), standard(None));
            match key {
                Some(key) => builder
                    .add_transparent_pq_input::<Infallible>(key, shared.clone(), pq_coin)
                    .unwrap(),
                None => builder
                    .add_transparent_pq_input_external::<Infallible>(
                        &public_key,
                        shared.clone(),
                        pq_coin,
                    )
                    .unwrap(),
            }
            builder.add_transparent_input(
                TransparentInputInfo::from_parts(
                    legacy.clone(),
                    p2pkh_coin.clone(),
                    SpendInfo::P2pkh { pubkey },
                )
                .unwrap(),
            );
            #[allow(deprecated)]
            let fee = builder.get_fee(&zip317::FeeRule::standard()).unwrap();
            builder
                .add_transparent_pq_output::<Infallible>(
                    ParameterSet::Bonsai,
                    &change,
                    Zatoshis::const_from_u64(1_050_000 - fee.into_u64()),
                )
                .unwrap();
            builder
        };
        let mut signing_set = TransparentSigningSet::new();
        signing_set.add_key(secret);
        match spending(Some(key), &shared).mock_build(
            &signing_set,
            &[],
            &[],
            StdRng::seed_from_u64(1),
        ) {
            Err(Error::PqInputDuplicatePrevout(p)) => assert_eq!(p, shared),
            other => panic!(
                "the builder built {:?}",
                other.map(|built| built.transaction().txid())
            ),
        }
        // No signing request reaches a device.
        match spending(None, &shared).build_for_pq_signing(
            &signing_set,
            &[],
            &[],
            StdRng::seed_from_u64(1),
            &::sapling::prover::mock::MockSpendProver,
            &::sapling::prover::mock::MockOutputProver,
            #[allow(deprecated)]
            &zip317::FeeRule::standard(),
        ) {
            Err(Error::PqInputDuplicatePrevout(p)) => assert_eq!(p, shared),
            other => panic!(
                "the builder issued signing requests: {:?}",
                other.map(|unsigned| unsigned.pq_signing_requests().len())
            ),
        }
        match spending(None, &shared)
            .build_for_pczt(StdRng::seed_from_u64(1), &zip317::FeeRule::standard())
        {
            Err(Error::PqInputDuplicatePrevout(p)) => assert_eq!(p, shared),
            other => panic!(
                "the builder built a PCZT: {:?}",
                other.map(|built| built.pczt_parts.version)
            ),
        }

        // An outpoint is the pair of a transaction ID and an index. A legacy input at
        // another index of the PQ input's transaction, or at the PQ input's index of
        // another transaction, spends a new coin.
        let other_index = OutPoint::new([2; 32], 1);
        let other_txid = OutPoint::new([3; 32], 0);
        let parts = spending(None, &other_index)
            .build_for_pczt(StdRng::seed_from_u64(1), &zip317::FeeRule::standard())
            .unwrap()
            .pczt_parts;
        assert_eq!(parts.transparent.unwrap().inputs().len(), 1);
        assert_eq!(parts.pq_transparent.unwrap().inputs().len(), 1);
        let with_pq_input = || {
            let mut builder = Builder::new(network(), NU8.into(), standard(None));
            builder
                .add_transparent_pq_input_external::<Infallible>(
                    &public_key,
                    shared.clone(),
                    pq_coin,
                )
                .unwrap();
            builder
        };
        for prevout in [other_index, other_txid] {
            with_pq_input()
                .add_transparent_p2pkh_input(pubkey, prevout.clone(), p2pkh_coin.clone())
                .unwrap();
            with_pq_input()
                .add_transparent_p2sh_input(redeem_script.clone(), prevout, p2sh_coin.clone())
                .unwrap();
        }
    }
}

/// The input size and fee figures a sweep of many post-quantum coins is planned with.
#[cfg(feature = "transparent-inputs")]
mod pq_sweep_sizing {
    use alloc::vec::Vec;
    use core::convert::Infallible;

    use rand::{SeedableRng, rngs::StdRng};

    use ::transparent::{
        builder::TransparentSigningSet,
        bundle::OutPoint,
        pq::{ParameterSet, bonsai, single_key},
    };
    use zcash_protocol::value::Zatoshis;

    use super::{NU8, network, pq_key, round_trip, standard};
    use crate::transaction::{
        Transaction,
        builder::Builder,
        fees::zip317,
        pq::{
            PqSweepOverhead, max_pq_inputs, pq_input_size, single_key_script_sig_len,
            zip317_pq_inputs_fee,
        },
        v7::{MAX_V7_INPUT_COUNT, PqTxOut},
    };

    /// A Bonsai single-key input's `scriptSig`: a 7,812-byte signature behind a 3-byte
    /// push, then the 42-byte script behind a 1-byte push.
    const BONSAI_SCRIPT_SIG: usize = 7_858;

    /// A builder that sweeps `count` Bonsai coins of 1,000,000 zatoshis each into one PQ
    /// output, less the fee the builder computes, which it returns.
    fn sweep(
        count: u8,
    ) -> (
        Builder<zcash_protocol::local_consensus::LocalNetwork, ()>,
        Zatoshis,
    ) {
        let mut builder = Builder::new(network(), NU8.into(), standard(None));
        for index in 0..count {
            let (key, commitment) = pq_key(10 + index);
            let coin = PqTxOut::new(
                Zatoshis::const_from_u64(1_000_000),
                ParameterSet::Bonsai,
                commitment,
            );
            builder
                .add_transparent_pq_input::<Infallible>(
                    key,
                    OutPoint::new([2; 32], u32::from(index)),
                    coin,
                )
                .unwrap();
        }
        #[allow(deprecated)]
        let fee = builder.get_fee(&zip317::FeeRule::standard()).unwrap();
        let (_, destination) = pq_key(9);
        builder
            .add_transparent_pq_output::<Infallible>(
                ParameterSet::Bonsai,
                &destination,
                Zatoshis::from_u64(1_000_000 * u64::from(count) - fee.into_u64()).unwrap(),
            )
            .unwrap();
        (builder, fee)
    }

    fn swept(count: u8) -> Transaction {
        let (builder, _) = sweep(count);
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
        let mut bytes = Vec::new();
        tx.write(&mut bytes).unwrap();
        bytes.len()
    }

    #[test]
    fn a_bonsai_single_key_input_is_7903_bytes_and_10_actions() {
        let body = single_key::body(ParameterSet::Bonsai, &pq_key(10).0.public_key()).unwrap();
        assert_eq!(body.0.len(), 42);
        assert_eq!(bonsai::SIGNATURE_BYTES, 7_812);
        assert_eq!(
            single_key_script_sig_len(ParameterSet::Bonsai, body.0.len()),
            BONSAI_SCRIPT_SIG
        );
        assert_eq!(pq_input_size(BONSAI_SCRIPT_SIG), 7_903);
        assert_eq!(7_903usize.div_ceil(zip317::PQ_INPUT_BYTES_PER_ACTION), 10);

        // A built transaction grows by exactly that much with each input, and each
        // input's script is that long.
        let (one, two) = (swept(1), swept(2));
        assert_eq!(size(&two) - size(&one), 7_903);
        for input in two.pq_parts().unwrap().inputs() {
            assert_eq!(input.script_sig().0.0.len(), BONSAI_SCRIPT_SIG);
        }

        // One input pays for its 10 logical actions; its 42-byte output counts as two.
        assert_eq!(
            zip317_pq_inputs_fee(&zip317::FeeRule::standard(), 1, BONSAI_SCRIPT_SIG, [], 1),
            Ok(Zatoshis::const_from_u64(10 * 5_000))
        );
        // ZIP 317 rounds the inputs' total size, not each input's: 32 inputs are 317
        // logical actions, three fewer than 32 times 10.
        assert_eq!(
            zip317_pq_inputs_fee(&zip317::FeeRule::standard(), 32, BONSAI_SCRIPT_SIG, [], 1),
            Ok(Zatoshis::const_from_u64(317 * 5_000))
        );
    }

    #[test]
    fn the_fee_helper_gives_the_builders_fee() {
        let rule = zip317::FeeRule::standard();
        let helper = |count: u8, transparent_outputs: &[usize], pq_outputs| {
            zip317_pq_inputs_fee(
                &rule,
                usize::from(count),
                BONSAI_SCRIPT_SIG,
                transparent_outputs.iter().copied(),
                pq_outputs,
            )
            .unwrap()
        };
        for count in [1, 2, 3, 6] {
            // The builder's fee before it had an output, then with the PQ output.
            let (mut builder, inputs_only) = sweep(count);
            assert_eq!(helper(count, &[], 0), inputs_only, "{count} inputs");
            #[allow(deprecated)]
            let fee = builder.get_fee(&rule).unwrap();
            assert_eq!(helper(count, &[], 1), fee, "{count} inputs, a PQ output");

            // And with a 34-byte P2PKH output beside it.
            builder
                .add_transparent_output(
                    &::transparent::address::TransparentAddress::PublicKeyHash([1; 20]),
                    Zatoshis::const_from_u64(10_000),
                )
                .unwrap();
            #[allow(deprecated)]
            let fee = builder.get_fee(&rule).unwrap();
            assert_eq!(
                helper(count, &[34], 1),
                fee,
                "{count} inputs, a PQ and a P2PKH output"
            );
        }
    }

    #[test]
    fn max_pq_inputs_counts_what_fits() {
        let input = pq_input_size(BONSAI_SCRIPT_SIG);
        let overhead = PqSweepOverhead {
            outside_payloads: 70,
            effects: 49,
            auth: 0,
        };
        let capacity = |limit| max_pq_inputs(BONSAI_SCRIPT_SIG, overhead, limit);
        // Below six inputs the three prefixes occupy 1 + 1 + 3 bytes.
        let fixed = 70 + 49 + 5;
        assert_eq!(capacity(fixed + 3 * input), 3);
        assert_eq!(capacity(fixed + 3 * input - 1), 2);
        assert_eq!(capacity(fixed + input - 1), 0);
        assert_eq!(capacity(0), 0);
        assert_eq!(capacity(320_000), 40);
        assert_eq!(capacity(usize::MAX), MAX_V7_INPUT_COUNT);
        assert_eq!(max_pq_inputs(usize::MAX, overhead, usize::MAX), 0);

        // At 253 small inputs the payload lengths still take three bytes each.
        // Only the PQ input count widens, from one to three bytes.
        let small = pq_input_size(10);
        let capacity = |limit| max_pq_inputs(10, overhead, limit);
        let fixed = 70 + 49 + 6;
        assert_eq!(capacity(fixed + 1 + 252 * small), 252);
        assert_eq!(capacity(fixed + 3 + 253 * small - 1), 252);
        assert_eq!(capacity(fixed + 3 + 253 * small), 253);
    }

    #[test]
    fn sweep_capacity_matches_serialized_payload_boundaries() {
        use crate::transaction::v7::{BundleType, Envelope};
        use zcash_protocol::encoding::CompactSize;

        // Measure the fixed bytes once from a one-input sweep. All candidates keep
        // these outputs and envelope fields; only the PQ input list and prefixes grow.
        let mut bytes = Vec::new();
        swept(1).write(&mut bytes).unwrap();
        let envelope = Envelope::read(&bytes[..]).unwrap();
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
        let overhead = PqSweepOverhead {
            outside_payloads: bytes.len()
                - effects
                - auth
                - CompactSize::serialized_size(effects)
                - CompactSize::serialized_size(auth),
            effects: effects - 1 - 40, // One-byte count, previous output, sequence.
            auth: 0,
        };
        for count in [5, 6, 8, 9] {
            let actual = size(&swept(count));
            let capacity = |limit| max_pq_inputs(BONSAI_SCRIPT_SIG, overhead, limit);
            assert_eq!(
                capacity(actual),
                usize::from(count),
                "exact fit for {count}"
            );
            assert_eq!(
                capacity(actual - 1),
                usize::from(count - 1),
                "one byte under for {count}"
            );
        }
    }
}

/// The PCZT section of the post-quantum transparent inputs and outputs.
#[cfg(feature = "transparent-inputs")]
mod pq_pczt;

/// v7 PCZTs with Sapling, Orchard and Ironwood bundles beside the post-quantum parts.
#[cfg(all(feature = "transparent-inputs", feature = "std"))]
mod shielded_pczt;

/// v7 transactions whose Ironwood bundle is of the opaque payload variant, built, proven,
/// signed and checked as a full node checks them.
#[cfg(all(feature = "transparent-inputs", feature = "std"))]
mod opaque_payloads;
