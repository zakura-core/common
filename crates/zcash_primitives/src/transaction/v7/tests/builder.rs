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
    v7::{CoinbaseError, ValueDeltas},
};

/// The height at which [`network`] activates NU7.1.
const NU7_1: u32 = 12;

/// A local network that activates every upgrade by height 11, and NU7.1 at [`NU7_1`].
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
        nu7_1: at(NU7_1),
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
    let parsed = Transaction::read(&bytes[..], BranchId::Nu7_1).unwrap();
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
    // Without a request, the builder keeps the oldest format NU7.1 accepts.
    let mut legacy = Builder::new(
        network(),
        NU7_1.into(),
        BuildConfig::Coinbase { miner_data: None },
    );
    legacy
        .add_transparent_output(
            &TransparentAddress::PublicKeyHash([7; 20]),
            Zatoshis::const_from_u64(1),
        )
        .unwrap();
    assert_eq!(build_coinbase(legacy).unwrap().version(), TxVersion::V6);

    let mut builder = Builder::new(network(), NU7_1.into(), standard(None));
    builder
        .propose_version::<Infallible>(TxVersion::V7)
        .unwrap();

    // Before NU7.1, v7 is not valid.
    let mut early = Builder::new(network(), (NU7_1 - 1).into(), standard(None));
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
        Builder::new(network(), NU7_1.into(), standard(None)).with_expiry_height(too_high);
    assert_matches!(
        early.propose_version::<Infallible>(TxVersion::V7),
        Err(Error::InvalidExpiryHeight { expiry_height }) if expiry_height == too_high
    );

    let mut builder = Builder::new(network(), NU7_1.into(), standard(None));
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
        Builder::new(network(), NU7_1.into(), standard(None)).with_expiry_height(limit);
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

    let mut builder = Builder::new(network(), NU7_1.into(), standard(None));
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
/// transaction, which it selects on its own at NU7.1 and requires. The output carries the
/// format, the scheme and the commitment as fields, survives a wire round trip, and takes
/// the outpoint after the legacy transparent outputs.
#[cfg(all(feature = "transparent-inputs", feature = "pq"))]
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
    let mut builder = Builder::new(network(), NU7_1.into(), standard(None));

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
    assert_eq!(outputs[0].parameters(), parameters);
    assert_eq!((outputs[0].format(), outputs[0].scheme()), (0, 1));
    assert_eq!(outputs[0].commitment(), &commitment);

    // One set of unspent outputs: the PQ output follows the transparent outputs.
    assert_eq!(
        crate::transaction::v7::pq_outpoint(tx.txid(), vout.len(), 0),
        Some(OutPoint::new(*tx.txid().as_ref(), 1))
    );
    assert_eq!(crate::transaction::v7::pq_output_index(0, 2), Some(2));
    assert_eq!(
        crate::transaction::v7::pq_output_index(u32::MAX as usize, 1),
        None
    );

    // The PQ output is in the transparent bundle's payload, after the legacy lists: a
    // zero PQ input count, one PQ output, and the output's 42 bytes. No other bundle
    // carries it.
    use crate::transaction::v7::{BundleId, Envelope};
    let mut bytes = Vec::new();
    tx.write(&mut bytes).unwrap();
    let envelope = Envelope::read(&bytes[..]).unwrap();
    assert!(
        envelope
            .effect_bundles()
            .iter()
            .chain(envelope.auth_bundles())
            .all(|entry| entry.bundle.registration().is_some())
    );
    let payload = &envelope
        .effect_bundle(BundleId::TRANSPARENT.bundle_type)
        .unwrap()
        .data;
    let mut tail = vec![0x00, 0x01];
    outputs[0].write(&mut tail).unwrap();
    assert!(payload.ends_with(&tail));
}

/// A PQ coin's single key, its output, and the builder that spends it.
#[cfg(all(feature = "transparent-inputs", feature = "pq"))]
fn pq_key(seed: u8) -> (::transparent::pq::bonsai::SigningKey, [u8; 32]) {
    use ::transparent::pq::{ParameterSet, bonsai, single_key};
    let key = bonsai::SigningKey::from_seed(bonsai::KeyMode::Regular, &[seed; bonsai::SEED_BYTES]);
    let commitment = single_key::commitment(ParameterSet::Bonsai, &key.public_key()).unwrap();
    (key, commitment)
}

/// The builder signs a PQ input, alongside a transparent input, in a v7 transaction that
/// the PQ rules then accept from what was written to the wire, and nothing else accepts:
/// not another spent output, and not the other input's signature.
#[cfg(all(feature = "transparent-inputs", feature = "pq"))]
#[test]
fn v7_builder_signs_a_post_quantum_spend_beside_a_transparent_one() {
    use crate::transaction::{
        fees::zip317,
        pq::{PqInputError, pq_sighash, single_key_script_sig, transparent_sighash},
        v7::{PqParts, PqTxIn, PqTxOut},
    };
    use ::transparent::{
        builder::TransparentSigningSet,
        bundle::{OutPoint, TxOut},
        pq::ParameterSet,
    };
    use zcash_protocol::consensus::Parameters;

    let network_type = network().network_type();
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

    let mut builder = Builder::new(network(), NU7_1.into(), standard(None));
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
    // The envelope digests the transparent payloads, PQ lists included, as the typed
    // transaction does.
    let mut bytes = Vec::new();
    tx.write(&mut bytes).unwrap();
    let envelope = crate::transaction::v7::Envelope::read(&bytes[..]).unwrap();
    assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid());
    assert_eq!(
        envelope.auth_digest(|_| None).unwrap(),
        tx.auth_commitment()
    );
    // One transparent delta: every coin spent, legacy and PQ, less the PQ output, which
    // leaves the fee.
    let deltas = tx.v7_fields().unwrap().value_deltas;
    assert_eq!(deltas.transparent, ZatBalance::from(fee));

    let spent = [transparent_coin.clone()];
    let prepared = tx.prepare_pq_inputs(&spent, &pq_coins).unwrap();
    for index in 0..2 {
        assert_eq!(
            prepared.verify(&tx, network_type, index),
            Ok(()),
            "PQ input {index}"
        );
    }
    // Every PQ signature commits to every PQ spent output and to the legacy ones, so
    // another value for the other input's coin changes input 0's digest. Preparation
    // refuses it first, since it no longer matches the transparent delta.
    let mut other_value = pq_coins;
    other_value[1] = PqTxOut::new(
        Zatoshis::const_from_u64(2_000_001),
        ParameterSet::Bonsai,
        commitment_a,
    );
    assert_eq!(
        tx.prepare_pq_inputs(&spent, &other_value).err(),
        Some(PqInputError::TransparentDeltaMismatch)
    );
    // With the two coins' values swapped the total, and so the delta, still matches, but
    // each signature commits to its own coin's value, so both inputs fail.
    let swapped_values = [
        PqTxOut::new(pq_coins[1].value(), ParameterSet::Bonsai, commitment_a),
        PqTxOut::new(pq_coins[0].value(), ParameterSet::Bonsai, commitment_a),
    ];
    let swapped = tx.prepare_pq_inputs(&spent, &swapped_values).unwrap();
    for index in 0..2 {
        assert!(
            swapped.verify(&tx, network_type, index).is_err(),
            "PQ input {index} with its coin's value swapped"
        );
    }
    assert_ne!(
        pq_sighash(&tx, 0, &spent, &other_value),
        pq_sighash(&tx, 0, &spent, &pq_coins)
    );
    let other_transparent = [TxOut::new(
        Zatoshis::const_from_u64(50_001),
        transparent_coin.script_pubkey().clone(),
    )];
    assert_eq!(
        tx.prepare_pq_inputs(&other_transparent, &pq_coins).err(),
        Some(PqInputError::TransparentDeltaMismatch)
    );
    assert_ne!(
        pq_sighash(&tx, 0, &other_transparent, &pq_coins),
        pq_sighash(&tx, 0, &spent, &pq_coins)
    );
    assert_eq!(
        prepared.verify(&tx, network_type, 2),
        Err(PqInputError::MissingInput)
    );
    // Another network's signing context does not verify.
    assert!(
        prepared
            .verify(&tx, zcash_protocol::consensus::NetworkType::Main, 0)
            .is_err()
    );

    // The PQ and legacy digests of input 0 are in the same bundle, (0, 0), and separated
    // by the PQ signature context tag, so a signature over one is not a signature over
    // the other: the PQ key's signature over the legacy digest does not spend the PQ coin.
    let transparent_digest = transparent_sighash(&tx, 0, &spent).unwrap();
    let pq_digest = pq_sighash(&tx, 0, &spent, &pq_coins).unwrap();
    assert_ne!(transparent_digest, pq_digest);
    let (key, _) = pq_key(3);
    let committed =
        ::transparent::pq::single_key::body(ParameterSet::Bonsai, &key.public_key()).unwrap();
    let context = ::transparent::pq::output::signing_context(network_type, ParameterSet::Bonsai);
    let mut cross_domain = tx.clone().into_data();
    for (digest, expect_valid) in [(pq_digest, true), (transparent_digest, false)] {
        let mut signature = key.sign(&digest, context).unwrap();
        signature.push(0x01);
        let input = &mut cross_domain.pq.as_mut().unwrap().inputs_mut()[0];
        *input = PqTxIn::from_parts(
            input.prevout().clone(),
            single_key_script_sig(&signature, &committed.0),
            input.sequence(),
        );
        assert_eq!(
            cross_domain
                .prepare_pq_inputs(&spent, &pq_coins)
                .unwrap()
                .verify(&cross_domain, network_type, 0)
                .is_ok(),
            expect_valid,
            "a signature over the {} digest",
            if expect_valid { "PQ" } else { "transparent" }
        );
    }

    // The two inputs spend outputs to the same key. A signature made for one input does
    // not spend the other, since each digest commits to its input's position.
    let mut data = tx.into_data();
    let parts = data.pq.as_mut().unwrap();
    let inputs = parts.inputs_mut();
    let swapped: Vec<_> = inputs
        .iter()
        .rev()
        .zip(inputs.iter())
        .map(|(signed, input)| {
            PqTxIn::from_parts(
                input.prevout().clone(),
                signed.script_sig().clone(),
                input.sequence(),
            )
        })
        .collect();
    *inputs = swapped;
    let _: &PqParts<_> = parts;
    let prepared = data.prepare_pq_inputs(&spent, &pq_coins).unwrap();
    for index in 0..2 {
        assert!(
            prepared.verify(&data, network_type, index).is_err(),
            "PQ input {index} verified with the other input's signature"
        );
    }
}

/// The builder refuses a second post-quantum input that spends an outpoint another one
/// already spends, and the refusal leaves the builder as it was. Without the check one
/// coin would count twice in the balance and need two signatures.
#[cfg(all(feature = "transparent-inputs", feature = "pq"))]
#[test]
fn v7_builder_refuses_a_repeated_post_quantum_outpoint() {
    use crate::transaction::{fees::zip317, v7::PqTxOut};
    use ::transparent::{bundle::OutPoint, pq::ParameterSet};

    let coin = PqTxOut::new(
        Zatoshis::const_from_u64(1_000_000),
        ParameterSet::Bonsai,
        pq_key(3).1,
    );
    let outpoint = OutPoint::new([2; 32], 0);
    let mut builder = Builder::new(network(), NU7_1.into(), standard(None));
    builder
        .add_transparent_pq_input::<Infallible>(pq_key(3).0, outpoint.clone(), coin)
        .unwrap();
    #[allow(deprecated)]
    let fee = builder.get_fee(&zip317::FeeRule::standard()).unwrap();

    assert_matches!(
        builder.add_transparent_pq_input::<Infallible>(pq_key(3).0, outpoint.clone(), coin),
        Err(Error::PqDuplicateInput(o)) if o == outpoint
    );
    #[allow(deprecated)]
    let fee_after = builder.get_fee(&zip317::FeeRule::standard()).unwrap();
    assert_eq!(fee_after, fee);

    // The check is by outpoint: the same key may spend another coin.
    builder
        .add_transparent_pq_input::<Infallible>(pq_key(3).0, OutPoint::new([2; 32], 1), coin)
        .unwrap();
}

/// A coinbase transaction cannot spend a PQ coin, but a v7 one may pay a PQ output.
#[cfg(all(feature = "transparent-inputs", feature = "pq"))]
#[test]
fn v7_coinbase_may_pay_but_not_spend_a_post_quantum_output() {
    use crate::transaction::v7::PqTxOut;
    use ::transparent::{bundle::OutPoint, pq::ParameterSet};

    let height = BlockHeight::from_u32(NU7_1);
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
    let mut builder = Builder::new(network(), NU7_1.into(), standard(None));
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
        NU7_1.into(),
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
    let prepared = V7SignatureHashes::new(&verifying).unwrap();
    let sighashes = prepared
        .shielded_sighashes(ShieldedBundleType::Ironwood)
        .unwrap();
    let orchard_sighashes = prepared
        .shielded_sighashes(ShieldedBundleType::Orchard)
        .unwrap();
    let circuit =
        orchard::bundle_version_for_branch(BranchId::Nu7_1, ::orchard::ValuePool::Ironwood)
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

fn v7_coinbase(fees: u64) -> V7CoinbaseConfig {
    let mut config = V7CoinbaseConfig::new(
        Zatoshis::const_from_u64(312_500_000),
        Zatoshis::const_from_u64(37_500_000),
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
    let mut builder = Builder::new(network(), NU7_1.into(), BuildConfig::V7Coinbase(config));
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
    assert_eq!(tx.expiry_height(), BlockHeight::from_u32(NU7_1));
    assert!(tx.transparent_bundle().unwrap().vin.is_empty());
    let coinbase = tx.coinbase_bundle().unwrap();
    assert_eq!(coinbase.block_height(), BlockHeight::from_u32(NU7_1));
    assert_eq!(coinbase.coinbase_data(), b"zakura");
    assert_eq!(
        tx.v7_fields().unwrap().value_deltas,
        ValueDeltas {
            transparent: -ZatBalance::const_from_i64(miner_reward(fees, nsm) as i64),
            coinbase: ZatBalance::const_from_i64(312_500_000 - 37_500_000 - 6_000),
            fee: ZatBalance::const_from_i64(10_000),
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

#[test]
fn v7_coinbase_checks_the_total_value_of_sapling_outputs() {
    use ::sapling::{Diversifier, zip32::ExtendedSpendingKey};
    use zcash_protocol::{
        memo::MemoBytes,
        value::{BalanceError, MAX_MONEY},
    };

    let recipient = ExtendedSpendingKey::master(&[7; 32])
        .to_diversifiable_full_viewing_key()
        .diversified_address(Diversifier([0; 11]))
        .unwrap();
    let build = |last_output| {
        let config = V7CoinbaseConfig::new(
            Zatoshis::const_from_u64(MAX_MONEY),
            Zatoshis::ZERO,
            Zatoshis::ZERO,
        );
        let mut builder = Builder::new(network(), NU7_1.into(), BuildConfig::V7Coinbase(config));
        for amount in [MAX_MONEY - 1, last_output] {
            builder
                .add_sapling_output::<Infallible>(
                    None,
                    recipient,
                    Zatoshis::const_from_u64(amount),
                    MemoBytes::empty(),
                )
                .unwrap();
        }
        build_coinbase(builder)
    };
    assert_matches!(build(2), Err(Error::Balance(BalanceError::Underflow)));
    assert_eq!(build(1).unwrap().check_v7_transaction_rules(), Ok(()));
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
    let mut overdrawn = v7_coinbase(fees);
    overdrawn.lockbox_value = Zatoshis::const_from_u64(312_500_001);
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

    // Before NU7.1 a v7 coinbase transaction is not valid.
    let early = Builder::new(
        network(),
        (NU7_1 - 1).into(),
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
        NU7_1.into(),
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
        Zatoshis::ZERO,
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

    for config in [
        BuildConfig::Coinbase { miner_data: None },
        BuildConfig::V7Coinbase(v7_coinbase(0)),
    ] {
        let mut builder = Builder::new(network(), NU7_1.into(), config);
        builder
            .add_sapling_output::<Infallible>(
                Some(OutgoingViewingKey([1; 32])),
                sapling_recipient,
                Zatoshis::const_from_u64(100_000),
                MemoBytes::empty(),
            )
            .unwrap();
        builder
            .add_ironwood_output::<Infallible>(
                None,
                ironwood_recipient,
                Zatoshis::const_from_u64(miner_reward(0, 0) - 100_000),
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

        let outputs = tx.sapling_bundle().unwrap().shielded_outputs();
        assert_eq!(outputs.len(), 1);
        let (note, recipient, _) = try_sapling_output_recovery(
            &OutgoingViewingKey([0; 32]),
            &outputs[0],
            Zip212Enforcement::On,
        )
        .unwrap();
        assert_eq!(recipient, sapling_recipient);
        assert_eq!(note.value().inner(), 100_000);
        let ironwood = tx.ironwood_bundle().unwrap();
        assert_eq!(ironwood.actions().len(), 1);
        let (note, recipient, _) = ironwood
            .recover_output_with_ovk(0, &[0; 32].into())
            .unwrap();
        assert_eq!(recipient, ironwood_recipient);
        assert_eq!(note.value().inner(), miner_reward(0, 0) - 100_000);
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
    let sighashes = V7SignatureHashes::new(&verifying)
        .unwrap()
        .shielded_sighashes(ShieldedBundleType::Ironwood)
        .unwrap();
    let vk = ::orchard::circuit::VerifyingKey::build(
        orchard::bundle_version_for_branch(BranchId::Nu7_1, ::orchard::ValuePool::Ironwood)
            .unwrap()
            .circuit_version(),
    );
    let mut validator = ::orchard::bundle::BatchValidator::new(&vk);
    validator.add_bundle(ironwood, &sighashes).unwrap();
    assert!(validator.validate(thread_rng()));
}

#[cfg(feature = "pczt")]
#[test]
fn pczt_does_not_support_v7() {
    let mut builder = Builder::new(network(), NU7_1.into(), standard(None));
    builder
        .propose_version::<Infallible>(TxVersion::V7)
        .unwrap();
    assert_matches!(
        builder.build_for_pczt(
            thread_rng(),
            &crate::transaction::fees::zip317::FeeRule::standard()
        ),
        Err(Error::PcztUnsupported(TxVersion::V7))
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
        NU7_1.into(),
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
        NU7_1.into(),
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
    let sighashes = V7SignatureHashes::new(&verifying)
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
