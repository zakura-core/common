use alloc::vec::Vec;

use zcash_protocol::consensus::NetworkType;
use zcash_script::{interpreter::CallbackTransactionSignatureChecker, script::Code};

use super::super::{
    ParameterSet, bonsai,
    output::{self, PqOutput, signing_context},
    single_key,
};
use super::{SIGNATURE_BYTES, SigningKey, verify};

const DIGEST: [u8; 32] = [42; 32];
const NETWORK: NetworkType = NetworkType::Main;

/// The shortest encoding of this payload, which PQ inputs are required to use.
fn push(value: &[u8]) -> Vec<u8> {
    let mut bytes = if value.len() < 0x4c {
        vec![value.len() as u8]
    } else if value.len() < 0x100 {
        vec![0x4c, value.len() as u8]
    } else {
        let mut prefix = vec![0x4d];
        prefix.extend(u16::try_from(value.len()).unwrap().to_le_bytes());
        prefix
    };
    bytes.extend(value);
    bytes
}

/// A composite key from this seed byte.
fn composite_key(seed: u8) -> SigningKey {
    SigningKey::from_parts(
        bonsai::KeyMode::Regular,
        &[seed; bonsai::SEED_BYTES],
        [seed; 32],
    )
    .unwrap()
}

/// The single-key output under `set` for `key`, and the input spending it with
/// `signature`, which already carries its signing-mode byte.
fn single_key_spend(set: ParameterSet, key: &[u8], signature: &[u8]) -> (PqOutput, Vec<u8>) {
    let body = single_key::body(set, key).unwrap();
    let output = PqOutput::committing_to(set, &body).unwrap();
    let mut input = push(signature);
    input.extend(push(&body.0));
    (output, input)
}

/// The fee size of a PQ input with this script: outpoint, sequence number and
/// `sighashInfo`, then the script with its length prefix.
fn fee_bytes(script: &[u8]) -> usize {
    let prefix = if script.len() < 0xfd { 1 } else { 3 };
    36 + 4 + 2 + prefix + script.len()
}

fn checker_for<'a>(
    sighash: &'a dyn Fn(&Code, &zcash_script::signature::HashType) -> Option<[u8; 32]>,
) -> CallbackTransactionSignatureChecker<'a> {
    CallbackTransactionSignatureChecker {
        sighash,
        lock_time: 0,
        is_final: false,
    }
}

#[test]
fn composite_spends_and_sizes() {
    let sighash = |_: &Code, _: &zcash_script::signature::HashType| Some(DIGEST);
    let checker = checker_for(&sighash);
    let set = ParameterSet::BonsaiSchnorr;
    let key = composite_key(7);
    let mut signature = key.sign(&DIGEST, signing_context(NETWORK, set)).unwrap();
    assert_eq!(signature.len(), SIGNATURE_BYTES);
    signature.push(1);
    let (output, input) = single_key_spend(set, &key.public_key(), &signature);
    assert_eq!(output.verify_spend(NETWORK, &input, &checker), Ok(true));

    let spend = output.authenticate_spend(&input).unwrap();
    assert_eq!(spend.body().len(), 74);
    assert_eq!(spend.sig_op_count(), 1);
    // 96 bytes over a Bonsai-only input's 7,904, and one action more at 150 bytes each.
    assert_eq!(fee_bytes(&input), 8_000);
    assert_eq!(fee_bytes(&input).div_ceil(150), 54);
    // A signature with BIP 340 auxiliary randomness verifies the same way.
    let mut randomized = key
        .sign_with_aux_rand(&DIGEST, signing_context(NETWORK, set), &[3; 32])
        .unwrap();
    randomized.push(1);
    let (output, input) = single_key_spend(set, &key.public_key(), &randomized);
    assert_eq!(output.verify_spend(NETWORK, &input, &checker), Ok(true));
    // An empty argument is how the key declines to sign.
    let (output, input) = single_key_spend(set, &key.public_key(), &[]);
    assert_eq!(output.verify_spend(NETWORK, &input, &checker), Ok(false));
}

#[test]
fn either_half_failing_aborts_the_spend() {
    let sighash = |_: &Code, _: &zcash_script::signature::HashType| Some(DIGEST);
    let checker = checker_for(&sighash);
    let set = ParameterSet::BonsaiSchnorr;
    let key = composite_key(7);
    let mut signature = key.sign(&DIGEST, signing_context(NETWORK, set)).unwrap();
    signature.push(1);
    for flipped in [10, bonsai::SIGNATURE_BYTES + 10] {
        let mut bad = signature.clone();
        bad[flipped] ^= 1;
        let (output, input) = single_key_spend(set, &key.public_key(), &bad);
        assert!(output.verify_spend(NETWORK, &input, &checker).is_err());
    }
    // A Bonsai signature alone, at Bonsai's length, is the wrong length here.
    let mut short = signature[..bonsai::SIGNATURE_BYTES].to_vec();
    short.push(1);
    let (output, input) = single_key_spend(set, &key.public_key(), &short);
    assert!(output.verify_spend(NETWORK, &input, &checker).is_err());
}

#[test]
fn each_scheme_keeps_its_own_argument_bound() {
    let sighash = |_: &Code, _: &zcash_script::signature::HashType| Some(DIGEST);
    let checker = checker_for(&sighash);
    let push_size = Err(output::Error::Pq(zcash_script::pq::Error::PushSize));
    let key = composite_key(7);
    let mut composite = key
        .sign(
            &DIGEST,
            signing_context(NETWORK, ParameterSet::BonsaiSchnorr),
        )
        .unwrap();
    composite.extend([1, 0]);
    let (output, input) =
        single_key_spend(ParameterSet::BonsaiSchnorr, &key.public_key(), &composite);
    assert_eq!(output.verify_spend(NETWORK, &input, &checker), push_size);
    // A Bonsai-only spend may not push the composite's larger argument.
    let bonsai_key = &key.public_key()[..bonsai::PUBLIC_KEY_BYTES];
    let oversized = vec![1; zcash_script::pq::MAX_PUSH_BYTES];
    let (output, input) = single_key_spend(ParameterSet::Bonsai, bonsai_key, &oversized);
    assert_eq!(output.verify_spend(NETWORK, &input, &checker), push_size);
}

#[test]
fn an_empty_slot_does_not_parse_its_secp256k1_key() {
    let sighash = |_: &Code, _: &zcash_script::signature::HashType| Some(DIGEST);
    let checker = checker_for(&sighash);
    let set = ParameterSet::BonsaiSchnorr;
    let signer = composite_key(7);
    let mut declined = composite_key(8).public_key();
    // No x-only key is 32 bytes of 0xff, since that exceeds the field size.
    declined[bonsai::PUBLIC_KEY_BYTES..].fill(0xff);
    assert!(!set.is_valid_public_key(&declined));
    assert_eq!(
        single_key::body(set, &declined).unwrap_err(),
        single_key::Error::InvalidPublicKey
    );

    // `<A> CHECKBONSAISIG <B> CHECKBONSAISIGADD 1 NUMEQUAL`, where A signs and B declines.
    // As in BIP 342, an empty slot checks only its key's length, so the spend is valid.
    let mut body = push(&signer.public_key());
    body.push(zcash_script::pq::OP_CHECKBONSAISIG);
    body.extend(push(&declined));
    body.extend([zcash_script::pq::OP_CHECKBONSAISIGADD, 0x51, 0x9c]);
    let body = Code(body);
    let mut signature = signer.sign(&DIGEST, signing_context(NETWORK, set)).unwrap();
    signature.push(1);
    let mut input = push(&[]);
    input.extend(push(&signature));
    input.extend(push(&body.0));
    let output = PqOutput::committing_to(set, &body).unwrap();
    assert_eq!(output.verify_spend(NETWORK, &input, &checker), Ok(true));
}

#[test]
fn neither_half_verifies_under_bonsai_alone() {
    let sighash = |_: &Code, _: &zcash_script::signature::HashType| Some(DIGEST);
    let checker = checker_for(&sighash);
    let key = composite_key(7);
    let composite = key
        .sign(
            &DIGEST,
            signing_context(NETWORK, ParameterSet::BonsaiSchnorr),
        )
        .unwrap();
    let bonsai_key = &key.public_key()[..bonsai::PUBLIC_KEY_BYTES];

    // The composite's Bonsai half does not spend a Bonsai-only output of the same Bonsai
    // key, because its context names the composite scheme.
    let mut stripped = composite[..bonsai::SIGNATURE_BYTES].to_vec();
    stripped.push(1);
    let (output, input) = single_key_spend(ParameterSet::Bonsai, bonsai_key, &stripped);
    assert!(output.verify_spend(NETWORK, &input, &checker).is_err());

    // A Bonsai-only signature by the same Bonsai key, made for the Bonsai-only context, does
    // not complete a composite signature.
    let bonsai_only =
        bonsai::SigningKey::from_seed(bonsai::KeyMode::Regular, &[7; bonsai::SEED_BYTES])
            .sign(&DIGEST, signing_context(NETWORK, ParameterSet::Bonsai))
            .unwrap();
    let mut spliced = bonsai_only;
    spliced.extend_from_slice(&composite[bonsai::SIGNATURE_BYTES..]);
    assert!(
        verify(
            &key.public_key(),
            &DIGEST,
            signing_context(NETWORK, ParameterSet::BonsaiSchnorr),
            &spliced
        )
        .is_err()
    );
}

/// Prints the median of seven runs of `iterations` calls, in microseconds per call.
#[cfg(feature = "std")]
fn time(label: &str, iterations: u32, mut f: impl FnMut()) {
    for _ in 0..(iterations / 10).max(1) {
        f();
    }
    let mut runs: Vec<f64> = (0..7)
        .map(|_| {
            let start = std::time::Instant::now();
            for _ in 0..iterations {
                f();
            }
            start.elapsed().as_secs_f64() * 1e6 / f64::from(iterations)
        })
        .collect();
    runs.sort_by(f64::total_cmp);
    std::println!("{label}: median {:.1} us per call", runs[3]);
}

/// Times both schemes' checks against their parts. Run with `--release --ignored
/// --nocapture`.
#[cfg(feature = "std")]
#[test]
#[ignore]
fn timings() {
    use core::hint::black_box;
    let sighash = |_: &Code, _: &zcash_script::signature::HashType| Some(DIGEST);
    let checker = checker_for(&sighash);

    let bonsai_key =
        bonsai::SigningKey::from_seed(bonsai::KeyMode::Regular, &[7; bonsai::SEED_BYTES]);
    let bonsai_context = signing_context(NETWORK, ParameterSet::Bonsai);
    let mut bonsai_signature = bonsai_key.sign(&DIGEST, bonsai_context).unwrap();
    let bonsai_public = bonsai_key.public_key();
    time("Bonsai verify", 2_000, || {
        assert!(
            bonsai::verify(
                black_box(&bonsai_public),
                &DIGEST,
                bonsai_context,
                &bonsai_signature
            )
            .is_ok()
        )
    });

    let secret = secp256k1::SecretKey::from_secret_bytes([7; 32]).unwrap();
    let keypair = secp256k1::Keypair::from_secret_key(&secret);
    let x_only = keypair.x_only_public_key().0;
    let schnorr = secp256k1::schnorr::sign_no_aux_rand(&DIGEST, &keypair);
    time("BIP 340 verify", 20_000, || {
        assert!(secp256k1::schnorr::verify(black_box(&schnorr), &DIGEST, &x_only).is_ok())
    });
    let message = secp256k1::Message::from_digest(DIGEST);
    let public_key = secret.public_key();
    let ecdsa = secp256k1::ecdsa::sign(message, &secret);
    time("ECDSA verify", 20_000, || {
        assert!(secp256k1::ecdsa::verify(black_box(&ecdsa), message, &public_key).is_ok())
    });

    let key = composite_key(7);
    let composite_context = signing_context(NETWORK, ParameterSet::BonsaiSchnorr);
    let mut composite = key.sign(&DIGEST, composite_context).unwrap();
    let composite_public = key.public_key();
    time("composite verify", 2_000, || {
        assert!(
            verify(
                black_box(&composite_public),
                &DIGEST,
                composite_context,
                &composite
            )
            .is_ok()
        )
    });

    bonsai_signature.push(1);
    let (output, input) = single_key_spend(ParameterSet::Bonsai, &bonsai_public, &bonsai_signature);
    time("Bonsai verify_spend", 2_000, || {
        assert_eq!(
            output.verify_spend(NETWORK, black_box(&input), &checker),
            Ok(true)
        )
    });
    composite.push(1);
    let (output, input) =
        single_key_spend(ParameterSet::BonsaiSchnorr, &composite_public, &composite);
    time("composite verify_spend", 2_000, || {
        assert_eq!(
            output.verify_spend(NETWORK, black_box(&input), &checker),
            Ok(true)
        )
    });
}
