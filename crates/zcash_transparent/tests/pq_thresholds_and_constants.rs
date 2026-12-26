//! Real-Bonsai 64-subset threshold spends, ZIP literal constant assertions (PP-1), and
//! Unified Address sender-path conformance for `zcash_transparent::pq`.

use zcash_address::unified::{
    Address, Container, Encoding, PqReceiver, PqScheme, Receiver, Revision, Uitem,
};
use zcash_protocol::consensus::NetworkType;
use zcash_script::{
    interpreter::CallbackTransactionSignatureChecker,
    pq::{
        MAX_ARGUMENT_BYTES, MAX_BODY_BYTES, MAX_INPUT_CHECKS, MAX_INPUT_SCRIPT_BYTES,
        MAX_STACK_BYTES, OP_CHECKPQSIG, OP_CHECKPQSIGADD, OP_CHECKPQSIGVERIFY, SIGHASH_ALL,
    },
    script::Code,
    signature::HashType,
};
use zcash_transparent::pq::{
    PQ_SCHEME_BONSAI, ParameterSet,
    bonsai::{KeyMode, PUBLIC_KEY_BYTES, SEED_BYTES, SIGNATURE_BYTES, SigningKey},
    output::{
        COMMITMENT_BYTES, COMMITMENT_PERSONALIZATION, Error, PqOutput, SIGNING_CONTEXT,
        commitment_to,
    },
    single_key,
};

const PARAMS: ParameterSet = ParameterSet::Bonsai;
const DIGEST: [u8; 32] = [0x42; 32];

// Compile-time assertions pinning every normative constant from zcash/zips#1518
// (including the Common #822 174,080-byte / 170 KiB cap).
const _: () = {
    assert!(PQ_SCHEME_BONSAI == 1);
    assert!(COMMITMENT_BYTES == 32);
    assert!(PUBLIC_KEY_BYTES == 40);
    assert!(SIGNATURE_BYTES == 7_812);
    assert!(SEED_BYTES == 60);
    assert!(OP_CHECKPQSIG == 0xba);
    assert!(OP_CHECKPQSIGVERIFY == 0xbb);
    assert!(OP_CHECKPQSIGADD == 0xbc);
    assert!(SIGHASH_ALL == 0x01);
    assert!(MAX_INPUT_CHECKS == 20);
    assert!(MAX_ARGUMENT_BYTES == 7_812);
    assert!(MAX_INPUT_SCRIPT_BYTES == 174_080);
    assert!(MAX_BODY_BYTES == 10_000);
    assert!(MAX_STACK_BYTES == 1_048_576);
    assert!(PARAMS.scheme() == 1);
    assert!(PARAMS.public_key_bytes() == 40);
    assert!(PARAMS.signature_bytes() == 7_812);
};

fn push(value: &[u8]) -> Vec<u8> {
    let mut out = match value {
        [] => return vec![0x00],
        [b @ 1..=16] => return vec![0x50 + b],
        [0x81] => return vec![0x4f],
        _ if value.len() <= 75 => vec![value.len() as u8],
        _ if value.len() <= 255 => vec![0x4c, value.len() as u8],
        _ if value.len() <= 65_535 => {
            let mut v = vec![0x4d];
            v.extend_from_slice(&(value.len() as u16).to_le_bytes());
            v
        }
        _ => {
            let mut v = vec![0x4e];
            v.extend_from_slice(&(value.len() as u32).to_le_bytes());
            v
        }
    };
    out.extend_from_slice(value);
    out
}

/// The format 0 commitment, computed apart from `commitment_to`: `BLAKE2b-256` over the
/// body bytes with the personalization `ZcashIP273Script`.
fn commitment(body: &[u8]) -> [u8; 32] {
    blake2b_simd::Params::new()
        .hash_length(32)
        .personal(b"ZcashIP273Script")
        .hash(body)
        .as_bytes()
        .try_into()
        .unwrap()
}

fn fixed_digest(_: &Code, _: &HashType) -> Option<[u8; 32]> {
    Some(DIGEST)
}

fn spend(arguments: &[u8], body: &[u8]) -> (Result<bool, Error>, u32) {
    let mut raw = arguments.to_vec();
    raw.extend_from_slice(&push(body));
    let out = PqOutput::new(PARAMS, commitment(body));
    let sigops = out.authenticate_spend(&raw).unwrap().sig_op_count();
    let checker = CallbackTransactionSignatureChecker {
        sighash: &fixed_digest,
        lock_time: 0,
        is_final: false,
    };
    (out.verify_spend(&raw, &checker), sigops)
}

// Properties: PP-1, PP-3, PP-38, PP-39
/// Pins every ZIP literal constant, parameter-set mapping, single-key body encoding, the
/// commitment personalization, and the signing context that every network shares.
#[test]
fn zip_literal_constants_and_scheme_mappings_match_spec() {
    assert_eq!(ParameterSet::from_scheme(1), Some(ParameterSet::Bonsai));
    for s in (0u8..=255).filter(|&b| b != 1) {
        assert_eq!(ParameterSet::from_scheme(s), None, "scheme {s}");
    }
    assert_eq!(PARAMS.address_scheme(), PqScheme::Bonsai);
    assert_eq!(
        ParameterSet::from_address_scheme(PqScheme::Bonsai),
        Some(ParameterSet::Bonsai)
    );

    let body = single_key::body(PARAMS, &[0x11; 40]).unwrap();
    assert_eq!(body.0.len(), 42);
    assert_eq!(body.0[0], 0x28);
    assert_eq!(&body.0[1..41], &[0x11; 40]);
    assert_eq!(body.0[41], OP_CHECKPQSIG);

    // Common #871 fixed one signing context for every network, format and scheme.
    assert_eq!(SIGNING_CONTEXT, b"ZcashT");

    // Common #862 commits to the body with personalized BLAKE2b-256.
    assert_eq!(COMMITMENT_PERSONALIZATION, b"ZcashIP273Script");
    assert_eq!(commitment_to(&body.0), commitment(&body.0));
    assert_eq!(
        PqOutput::committing_to(PARAMS, &body).unwrap().commitment(),
        &commitment(&body.0)
    );
}

// Properties: PP-3, PP-46, PP-90, PP-100
/// 64-subset real-Bonsai threshold spend suite (3 Regular keys + 1 Custody key, `k in 1..=4`,
/// all 16 signer subsets per `k`): accepts iff `popcount == k` and reports `sig_op_count == signed`.
#[test]
fn bonsai_thresholds_require_exactly_the_named_number_of_signatures() {
    let keys = [
        SigningKey::from_seed(KeyMode::Regular, &[1; SEED_BYTES]),
        SigningKey::from_seed(KeyMode::Custody, &[2; SEED_BYTES]),
        SigningKey::from_seed(KeyMode::Regular, &[3; SEED_BYTES]),
        SigningKey::from_seed(KeyMode::Regular, &[4; SEED_BYTES]),
    ];
    // Common #865 removed the hash-type byte: the argument is the bare signature.
    let signatures = keys
        .each_ref()
        .map(|key| push(&key.sign(&DIGEST, SIGNING_CONTEXT).unwrap()));

    for required in 1u8..=4 {
        let mut body = Vec::new();
        for (i, key) in keys.iter().enumerate() {
            body.extend(push(&key.public_key()));
            body.push(if i == 0 {
                OP_CHECKPQSIG
            } else {
                OP_CHECKPQSIGADD
            });
        }
        body.extend(push(&[required]));
        body.push(0x9c); // OP_NUMEQUAL

        for mask in 0u8..16 {
            let mut arguments = Vec::new();
            for (index, signature) in signatures.iter().enumerate().rev() {
                if mask & (1 << index) == 0 {
                    arguments.push(0x00); // Minimal push of empty slot
                } else {
                    arguments.extend_from_slice(signature);
                }
            }
            let signed = mask.count_ones();
            assert_eq!(
                spend(&arguments, &body),
                (Ok(signed == u32::from(required)), signed),
                "required={required}, mask={mask:04b}"
            );
        }
    }
}

// Properties: PP-4, PP-5, PP-103, PP-107, PP-108
/// Sender path from Unified Address to `PqOutput`: copies scheme 1 and 32-byte commitment
/// unchanged across 200 random addresses (PQ-only and Orchard+PQ), and refuses to construct an
/// output for all 255 undefined schemes (`0, 2..=255`) rather than falling back.
#[test]
fn sender_path_copies_receiver_and_refuses_all_255_undefined_schemes() {
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }
        fn bytes(&mut self, n: usize) -> Vec<u8> {
            (0..n).map(|_| self.next() as u8).collect()
        }
    }

    let encode_ua =
        |network: NetworkType, scheme: u8, commitment: [u8; 32], orchard: Option<[u8; 43]>| {
            let mut data = [0u8; 33];
            data[0] = scheme;
            data[1..].copy_from_slice(&commitment);
            let mut items = vec![Uitem::Data(Receiver::PqTransparent(
                PqReceiver::from_bytes(data),
            ))];
            if let Some(o) = orchard {
                items.push(Uitem::Data(Receiver::Orchard(o)));
            }
            Address::try_from_items(Revision::R2, items)
                .unwrap()
                .encode(&network)
        };

    let pay = |address: &str| -> Option<PqOutput> {
        let (_, _, decoded) = Address::decode(address).expect("address decodes");
        let receiver = decoded.items().into_iter().find_map(|r| match r {
            Receiver::PqTransparent(r) => Some(r),
            _ => None,
        })?;
        let params = ParameterSet::from_address_scheme(receiver.scheme())?;
        Some(PqOutput::new(params, *receiver.commitment()))
    };

    let nets = [NetworkType::Main, NetworkType::Test, NetworkType::Regtest];
    let mut rng = Rng(0xadd7);
    for _ in 0..200 {
        let commitment: [u8; 32] = rng.bytes(32).try_into().unwrap();
        let net = nets[(rng.next() % 3) as usize];
        let orchard = (rng.next() & 1 == 0).then(|| {
            let mut o = [0u8; 43];
            o.copy_from_slice(&rng.bytes(43));
            o
        });
        let s = encode_ua(net, 1, commitment, orchard);
        assert!(s.starts_with("tu"));
        let out = pay(&s).expect("scheme 1 is defined");
        assert_eq!(out.parameters(), ParameterSet::Bonsai);
        assert_eq!(out.commitment(), &commitment);
    }

    for scheme in (0u8..=255).filter(|&s| s != 1) {
        let s = encode_ua(NetworkType::Main, scheme, [scheme; 32], None);
        let (_, _, decoded) = Address::decode(&s).expect("consumer accepts unknown scheme byte");
        let Receiver::PqTransparent(r) = &decoded.items()[0] else {
            panic!("expected PqTransparent receiver");
        };
        assert_eq!(r.scheme().byte(), scheme);
        assert!(!matches!(r.scheme(), PqScheme::Bonsai));
        assert!(
            pay(&s).is_none(),
            "undefined scheme {scheme} must pay nothing"
        );
    }
}
