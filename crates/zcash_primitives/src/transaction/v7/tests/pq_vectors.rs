//! Fixed vectors for post-quantum inputs and outputs in the v7 transparent bundle (ZIP 248
//! bundle type 0, variant 0).
//!
//! Four v7 transactions. The legacy-only one has a transparent bundle with one legacy input
//! and two legacy outputs, so its PQ lists are two zero counts. The mixed one adds two PQ
//! inputs and two PQ outputs to the same bundle. The PQ-only one has those PQ inputs and
//! outputs and no legacy entry, and the PQ-outputs one a legacy input funding two PQ
//! outputs. The expected values were produced by this implementation and pinned here, so
//! that any change to the encoding, its digests, the PQ signature digest or the outpoint
//! numbering fails a test. `scripts/tests/test_zip248_pq_vectors.py` checks every pinned
//! identifier, commitment and PQ signature digest against the independent Python oracle,
//! `scripts/zip248/oracle.py`. The mixed transaction is also checked against the earlier
//! framing, in which its PQ lists were a bundle of their own, type 7: its transparent
//! payloads are that framing's type 0 payloads followed by its type 7 payloads, and its PQ
//! digests are the type 7 bundle digests. The input scripts are fixed bytes, not valid
//! spends, and nothing here verifies a signature.

use alloc::vec;
use alloc::vec::Vec;

use zcash_protocol::consensus::BranchId;

use crate::transaction::{
    Transaction,
    v7::{BundleData, BundleId, BundleType, BundleVariant, Envelope},
};

/// The legacy-only transaction, as written on the wire. It is the same in builds with and
/// without the `pq` feature.
const LEGACY_TX: &str = concat!(
    "07000080f7fffffffeffffff0000000064000000020000f40100000000000005000cfeffffffffff",
    "ff010000400101010101010101010101010101010101010101010101010101010101010101010000",
    "0000ffffffff022c010000000000000152c800000000000000015300000100000401000151",
);
/// The legacy-only transaction's identifier, in its internal byte order.
const LEGACY_TXID: &str = "9d5a138d928cf8754b9ff5c0c9747c700d0b57c49512a93427f33f8789747678";
/// The legacy-only transaction's authorizing data commitment.
const LEGACY_AUTH_COMMITMENT: &str =
    "70ed526f21f5e2c2cd4f8025f0f1f748b0e99facea809eb10dfc561c72978d41";

/// The mixed transaction, as written on the wire.
const MIXED_TX: &str = concat!(
    "07000080f7fffffffeffffff0000000064000000020000e803000000000000050018fcffffffffff",
    "ff010000e40101010101010101010101010101010101010101010101010101010101010101010000",
    "0000ffffffff022c010000000000000152c800000000000000015302020202020202020202020202",
    "020202020202020202020202020202020202020205000000feffffff030303030303030303030303",
    "03030303030303030303030303030303030303030100000000000000029001000000000000000111",
    "11111111111111111111111111111111111111111111111111111111111111580200000000000000",
    "01222222222222222222222222222222222222222222222222222222222222222201000011010001",
    "5101000502aabb01510100020151",
);

/// The mixed transaction's identifier, in its internal byte order.
const MIXED_TXID: &str = "830d75f152edd68acbe59f9577992684914acec8f03832723931bb854fb2f54d";
/// The mixed transaction's `transparent_effects_digest`.
const TRANSPARENT_EFFECTS_DIGEST: &str =
    "e82091e2bf5277e1f455e40b30b42acc9e317989df1a155f679696b262a8f0f0";

/// The mixed transaction's authorizing data commitment.
const MIXED_AUTH_COMMITMENT: &str =
    "3eb754f03274c82a03811d520fc8378d6cd411fd5a7b8b5d3ff4eaafc8e52b10";
/// The mixed transaction's `transparent_auth_digest`.
const TRANSPARENT_AUTH_DIGEST: &str =
    "8210924fcf12cf45eba47ea510900c4fa54f999785a212f664e0d57a66e25677";

/// The PQ-only transaction, as written on the wire: the mixed transaction's PQ inputs and
/// outputs, with no legacy inputs or outputs, so its legacy digests are taken over empty
/// lists.
const PQ_ONLY_TX: &str = concat!(
    "07000080f7fffffffeffffff0000000064000000020000f40100000000000005000cfeffffffffff",
    "ff010000a80000020202020202020202020202020202020202020202020202020202020202020202",
    "05000000feffffff0303030303030303030303030303030303030303030303030303030303030303",
    "01000000000000000290010000000000000001111111111111111111111111111111111111111111",
    "11111111111111111111115802000000000000000122222222222222222222222222222222222222",
    "222222222222222222222222220100000d01000502aabb01510100020151",
);

/// The PQ-outputs transaction, as written on the wire: one legacy input funding two PQ
/// outputs, with no legacy outputs and no PQ inputs. Value has to come from somewhere, and
/// a legacy input is the simplest source, so a transaction with PQ outputs and no legacy
/// entry at all is left to the PQ-only vector.
const PQ_OUTPUTS_TX: &str = concat!(
    "07000080f7fffffffeffffff0000000064000000020000640000000000000005009cffffffffffff",
    "ff010000800101010101010101010101010101010101010101010101010101010101010101010000",
    "0000ffffffff00000290010000000000000001555555555555555555555555555555555555555555",
    "5555555555555555555555f401000000000000000166666666666666666666666666666666666666",
    "666666666666666666666666660100000401000151",
);

/// The mixed transaction in the earlier framing, with its PQ lists in bundle type 7 and
/// its own PQ value pool delta.
const BUNDLE_7_TX: &str = concat!(
    "07000080f7fffffffeffffff0000000064000000030000f401000000000000050018fcffffffffff",
    "ff0700f4010000000000000200003e01010101010101010101010101010101010101010101010101",
    "010101010101010100000000ffffffff022c010000000000000152c80000000000000001530700a6",
    "02020202020202020202020202020202020202020202020202020202020202020205000000feffff",
    "ff030303030303030303030303030303030303030303030303030303030303030301000000000000",
    "00029001000000000000000111111111111111111111111111111111111111111111111111111111",
    "11111111580200000000000000012222222222222222222222222222222222222222222222222222",
    "222222222222020000040100015107000d01000502aabb01510100020151",
);

fn read(hex_tx: &str) -> corez::io::Result<Transaction> {
    Transaction::read(&hex::decode(hex_tx).unwrap()[..], BranchId::Nu7_1)
}

fn envelope(hex_tx: &str) -> Envelope {
    Envelope::read(&hex::decode(hex_tx).unwrap()[..]).unwrap()
}

fn check(name: &str, actual: &[u8], expected: &str) {
    assert_eq!(hex::encode(actual), expected, "{name}");
}

/// The legacy-only vector reads, round-trips, and has the same identifier and commitment
/// in every build: its PQ lists are two zero counts, which every build writes and digests.
#[test]
fn the_legacy_only_vector_is_the_same_in_every_build() {
    let tx = read(LEGACY_TX).unwrap();
    let mut wire = Vec::new();
    tx.write(&mut wire).unwrap();
    check("tx", &wire, LEGACY_TX);
    check("txid", tx.txid().as_ref(), LEGACY_TXID);
    check(
        "auth commitment",
        tx.auth_commitment().as_bytes(),
        LEGACY_AUTH_COMMITMENT,
    );
    // The effecting payload ends with the two zero counts.
    let envelope = envelope(LEGACY_TX);
    let effect = envelope.effect_bundle(BundleType::TRANSPARENT).unwrap();
    assert!(effect.data.ends_with(&[0x00, 0x00]));
    assert_eq!(envelope.effect_bundles().len(), 1);
    assert_eq!(envelope.auth_bundles().len(), 1);
}

/// The mixed vector's transparent payloads are the earlier framing's type 0 payloads
/// followed by its type 7 payloads, and its one transparent delta is the sum of the
/// earlier framing's two: the change re-frames the bytes and changes nothing else.
#[test]
fn the_mixed_vector_is_the_bundle_7_vector_reframed() {
    let new = envelope(MIXED_TX);
    let old = envelope(BUNDLE_7_TX);
    assert_eq!(new.header(), old.header());
    let concat = |entry: fn(&Envelope, BundleType) -> Option<&BundleData>| {
        let mut data = entry(&old, BundleType::TRANSPARENT).unwrap().data.clone();
        data.extend_from_slice(&entry(&old, BundleType::new(7)).unwrap().data);
        data
    };
    assert_eq!(
        new.effect_bundle(BundleType::TRANSPARENT).unwrap().data,
        concat(Envelope::effect_bundle)
    );
    assert_eq!(
        new.auth_bundle(BundleType::TRANSPARENT).unwrap().data,
        concat(Envelope::auth_bundle)
    );
    assert_eq!(new.effect_bundles().len(), 1);
    assert_eq!(new.auth_bundles().len(), 1);
    assert_eq!(
        new.value_pool_delta(BundleType::TRANSPARENT),
        old.value_pool_delta(BundleType::TRANSPARENT) + old.value_pool_delta(BundleType::new(7))
    );
    assert_eq!(
        new.value_pool_delta(BundleType::FEE),
        old.value_pool_delta(BundleType::FEE)
    );
    assert_eq!(new.value_pool_deltas().len(), 2);
}

/// A `(7, 0)` entry, which once carried PQ inputs and outputs, is unregistered in every
/// build, so a transaction carrying one does not parse.
#[test]
fn a_bundle_7_entry_does_not_parse_in_any_build() {
    let unregistered = |error: corez::io::Error| {
        assert_eq!(error.kind(), corez::io::ErrorKind::InvalidData);
        assert_eq!(
            alloc::string::ToString::to_string(&error),
            "the v7 bundle is not registered"
        );
    };
    unregistered(read(BUNDLE_7_TX).unwrap_err());

    // Nor does the legacy-only vector with a `(7, 0)` effecting entry added.
    let (header, deltas, mut effects, auths) = envelope(LEGACY_TX).into_parts();
    effects.push(BundleData {
        bundle: BundleId::new(BundleType::new(7), BundleVariant::V0),
        data: vec![0x00, 0x00],
    });
    let mut bytes = Vec::new();
    Envelope::new(header, deltas, effects, auths)
        .unwrap()
        .write(&mut bytes)
        .unwrap();
    unregistered(Transaction::read(&bytes[..], BranchId::Nu7_1).unwrap_err());
}

/// Without the `pq` feature a transparent bundle with a PQ input or output does not
/// decode, so an unaware validator fails closed instead of skipping the PQ lists.
#[cfg(not(feature = "pq"))]
#[test]
fn a_pq_input_or_output_does_not_decode_without_the_feature() {
    let needs_pq = |error: corez::io::Error| {
        assert_eq!(error.kind(), corez::io::ErrorKind::InvalidData);
        assert_eq!(
            alloc::string::ToString::to_string(&error),
            "a v7 transparent bundle with post-quantum inputs or outputs needs the pq feature"
        );
    };
    for tx in [MIXED_TX, PQ_ONLY_TX, PQ_OUTPUTS_TX] {
        needs_pq(read(tx).unwrap_err());
    }

    // A non-zero count alone is enough: the legacy-only vector with one PQ output, or
    // with one PQ input, in place of its two zero counts.
    let one_output = [&[0x00, 0x01][..], &[0; 42]].concat();
    let one_input = [&[0x01][..], &[0; 40], &[0x00]].concat();
    for pq_lists in [one_output, one_input] {
        let (header, deltas, mut effects, auths) = envelope(LEGACY_TX).into_parts();
        assert_eq!(effects[0].bundle, BundleId::TRANSPARENT);
        let data = &mut effects[0].data;
        data.truncate(data.len() - 2);
        data.extend_from_slice(&pq_lists);
        let mut bytes = Vec::new();
        Envelope::new(header, deltas, effects, auths)
            .unwrap()
            .write(&mut bytes)
            .unwrap();
        needs_pq(Transaction::read(&bytes[..], BranchId::Nu7_1).unwrap_err());
    }

    // Nor can the envelope digest the transparent payload, so `Envelope::txid` fails on
    // it rather than taking a caller's digest for it. A tool built without the feature
    // can still identify the transaction with `txid_with_bundle_digests`, supplying the
    // transparent effects digest itself.
    let envelope = envelope(MIXED_TX);
    assert!(matches!(
        envelope.txid(|_| Some([0; 32])),
        Err(super::super::DigestError::InvalidPayload {
            bundle: BundleId::TRANSPARENT,
            ..
        })
    ));
    let transparent_effects_digest =
        <[u8; 32]>::try_from(hex::decode(TRANSPARENT_EFFECTS_DIGEST).unwrap()).unwrap();
    let txid = envelope
        .txid_with_bundle_digests(|bundle| {
            assert_eq!(bundle.bundle, BundleId::TRANSPARENT);
            Ok::<_, core::convert::Infallible>(transparent_effects_digest)
        })
        .unwrap();
    check("txid", txid.as_ref(), MIXED_TXID);

    // The same holds for the authorizing data commitment.
    assert!(matches!(
        envelope.auth_digest(|_| Some([0; 32])),
        Err(super::super::DigestError::InvalidPayload {
            bundle: BundleId::TRANSPARENT,
            ..
        })
    ));
    let transparent_auth_digest =
        <[u8; 32]>::try_from(hex::decode(TRANSPARENT_AUTH_DIGEST).unwrap()).unwrap();
    let auth = envelope
        .auth_digest_with_bundle_digests(|bundle| {
            assert_eq!(bundle.bundle, BundleId::TRANSPARENT);
            Ok::<_, core::convert::Infallible>(transparent_auth_digest)
        })
        .unwrap();
    check("auth commitment", auth.as_bytes(), MIXED_AUTH_COMMITMENT);
}

#[cfg(feature = "pq")]
mod with_pq {
    use alloc::format;
    use alloc::vec;
    use alloc::vec::Vec;

    use ::transparent::{
        address::Script,
        bundle::{Authorized, Bundle, OutPoint, TxIn, TxOut},
        pq::ParameterSet,
    };
    use zcash_protocol::{
        consensus::BranchId,
        value::{ZatBalance, Zatoshis},
    };
    use zcash_script::script::Code;

    use super::*;
    use crate::transaction::{
        TransactionData, TxVersion,
        pq::{PqInputError, pq_sighash},
        v7::{
            PqParts, PqTxIn, PqTxOut, V7Fields, bundle_digests,
            pq::{parts_auth_digest, parts_effects_digest},
            pq_outpoint, pq_output_index,
        },
    };

    /// The digest of the mixed transaction's PQ lists. The earlier framing pinned the
    /// same value as its type 7 bundle's effects digest.
    const PQ_EFFECTS_DIGEST: &str =
        "16caddad59e8b78ace65951d6ba289524c5fe924ea7617f96d7a18f888be5aaf";
    /// The digest of the mixed transaction's PQ inputs' authorization. The earlier
    /// framing pinned the same value as its type 7 bundle's auth digest.
    const PQ_AUTH_DIGEST: &str = "94fb1f8d02c45fcff643ceeb213254a9feb0d2983465849c5002e9c41bacc1ae";
    /// The PQ-only transaction's identifier, in its internal byte order.
    const PQ_ONLY_TXID: &str = "0882c03df226d09bba3a6726766fa9a9918c33fb0097454b1c7bf2773a2ecfe1";
    /// The PQ-only transaction's authorizing data commitment.
    const PQ_ONLY_AUTH_COMMITMENT: &str =
        "98b82f3cfa99d000d9f197b7d0143c55ead49cfbd52480eaaab79d03f6210db1";
    /// The digest that the signatures of each of the PQ-only transaction's PQ inputs sign,
    /// in input order.
    const PQ_ONLY_SIGHASHES: [&str; 2] = [
        "de4f9cb9639acb60d1e07ad950e6d8685e1d1e261612c014b83abcba1f99da67",
        "e036a21c410f80f0aac8a701ca0416725f81c95b2ee2bc52887b2b5ce6e00fd0",
    ];
    /// The PQ-outputs transaction's identifier, in its internal byte order.
    const PQ_OUTPUTS_TXID: &str =
        "3084b934dc9b4b04281bf773ba1017dedd1e5e9a50cc3aa637139bdaebcd32ff";
    /// The PQ-outputs transaction's authorizing data commitment. It has no PQ inputs and
    /// the legacy-only transaction's one legacy input, so it is that transaction's
    /// commitment.
    const PQ_OUTPUTS_AUTH_COMMITMENT: &str = LEGACY_AUTH_COMMITMENT;
    /// The digest that the signatures of each PQ input sign, in input order.
    const PQ_SIGHASHES: [&str; 2] = [
        "a8f1d234eccfd54ab92c739fa5f74069d20c3ac51607120e7504e4cd2c184e25",
        "1ae8e1369f49d5af44acb19386f92ce4d902f19ed9db127c022b2e7ca5ce4a37",
    ];

    fn zat(value: u64) -> Zatoshis {
        Zatoshis::const_from_u64(value)
    }

    /// The outputs the legacy input spends.
    fn transparent_spent() -> Vec<TxOut> {
        vec![TxOut::new(zat(1_000), Script(Code(vec![0x51])))]
    }

    /// The PQ outputs the PQ inputs spend.
    fn pq_spent() -> Vec<PqTxOut> {
        vec![
            PqTxOut::new(zat(700), ParameterSet::Bonsai, [0x33; 32]),
            PqTxOut::new(zat(800), ParameterSet::Bonsai, [0x44; 32]),
        ]
    }

    fn legacy_bundle() -> Bundle<Authorized> {
        Bundle {
            vin: vec![TxIn::from_parts(
                OutPoint::new([1; 32], 0),
                Script(Code(vec![0x51])),
                0xffff_ffff,
            )],
            vout: vec![
                TxOut::new(zat(300), Script(Code(vec![0x52]))),
                TxOut::new(zat(200), Script(Code(vec![0x53]))),
            ],
            authorization: Authorized,
        }
    }

    fn pq_parts() -> PqParts<Authorized> {
        PqParts::from_parts(
            vec![
                PqTxIn::from_parts(
                    OutPoint::new([2; 32], 5),
                    Script(Code(vec![0x02, 0xaa, 0xbb, 0x01, 0x51])),
                    0xffff_fffe,
                ),
                PqTxIn::from_parts(OutPoint::new([3; 32], 1), Script(Code(vec![0x01, 0x51])), 0),
            ],
            vec![
                PqTxOut::new(zat(400), ParameterSet::Bonsai, [0x11; 32]),
                PqTxOut::new(zat(600), ParameterSet::Bonsai, [0x22; 32]),
            ],
        )
    }

    /// The PQ parts of the PQ-only vector: the mixed vector's PQ inputs and outputs.
    fn pq_only_parts() -> PqParts<Authorized> {
        pq_parts()
    }

    /// The PQ parts of the PQ-outputs vector: two PQ outputs and no PQ inputs.
    fn pq_outputs_parts() -> PqParts<Authorized> {
        PqParts::from_parts(
            vec![],
            vec![
                PqTxOut::new(zat(400), ParameterSet::Bonsai, [0x55; 32]),
                PqTxOut::new(zat(500), ParameterSet::Bonsai, [0x66; 32]),
            ],
        )
    }

    /// The legacy bundle of the PQ-outputs vector: the mixed vector's legacy input, which
    /// funds the PQ outputs, and no legacy outputs.
    fn legacy_input_only() -> Bundle<Authorized> {
        Bundle {
            vout: vec![],
            ..legacy_bundle()
        }
    }

    /// A v7 transaction with the mixed vector's legacy bundle and, if given, the PQ parts.
    fn transaction(pq: Option<PqParts<Authorized>>) -> Transaction {
        transaction_of(Some(legacy_bundle()), pq)
    }

    /// A v7 transaction with the given legacy bundle and PQ parts. Each legacy input spends
    /// a 1,000-zatoshi coin and each PQ input the coin [`pq_spent`] lists at its position,
    /// so its one transparent delta is every coin spent less every output created, and its
    /// fee balances it.
    fn transaction_of(
        legacy: Option<Bundle<Authorized>>,
        pq: Option<PqParts<Authorized>>,
    ) -> Transaction {
        let value = |v: Zatoshis| i64::try_from(u64::from(v)).unwrap();
        let legacy_spent: i64 = legacy.as_ref().map_or(0, |b| 1_000 * b.vin.len() as i64);
        let legacy_created: i64 = legacy
            .as_ref()
            .map_or(0, |b| b.vout.iter().map(|o| value(o.value())).sum());
        let pq_spent_value: i64 = pq.as_ref().map_or(0, |p| {
            pq_spent()[..p.inputs().len()]
                .iter()
                .map(|o| value(o.value()))
                .sum()
        });
        let pq_created: i64 = pq
            .as_ref()
            .map_or(0, |p| p.outputs().iter().map(|o| value(o.value())).sum());
        let spent = legacy_spent + pq_spent_value;
        let created = legacy_created + pq_created;
        let mut fields = V7Fields::default();
        fields.value_deltas.transparent = ZatBalance::const_from_i64(spent - created);
        fields.value_deltas.fee = ZatBalance::const_from_i64(created - spent);
        TransactionData::from_parts_v7_with_pq(
            BranchId::Nu7_1,
            0,
            100u32.into(),
            legacy,
            None,
            None,
            None,
            fields,
            pq,
        )
        .expect("the vector's deltas balance")
        .freeze()
        .expect("a v7 transaction under NU7.1 can be identified")
    }

    #[test]
    fn the_legacy_only_vector_is_built_from_its_parts() {
        let tx = transaction(None);
        let mut wire = Vec::new();
        tx.write(&mut wire).unwrap();
        check("tx", &wire, LEGACY_TX);
        assert_eq!(tx.pq_parts(), None);
        // PQ parts with neither inputs nor outputs are dropped, and give the same bytes.
        let empty = transaction(Some(PqParts::from_parts(vec![], vec![])));
        assert_eq!(empty.pq_parts(), None);
        assert_eq!(empty.txid(), tx.txid());
    }

    #[test]
    fn the_mixed_vector_matches_its_digests() {
        let tx = transaction(Some(pq_parts()));
        let mut wire = Vec::new();
        tx.write(&mut wire).unwrap();
        check("tx", &wire, MIXED_TX);
        check("txid", tx.txid().as_ref(), MIXED_TXID);
        check(
            "auth commitment",
            tx.auth_commitment().as_bytes(),
            MIXED_AUTH_COMMITMENT,
        );

        let parts = tx
            .pq_parts()
            .expect("the vector carries PQ inputs and outputs");
        check(
            "PQ effects digest",
            parts_effects_digest(Some(parts)).as_bytes(),
            PQ_EFFECTS_DIGEST,
        );
        check(
            "PQ auth digest",
            parts_auth_digest(Some(parts)).as_bytes(),
            PQ_AUTH_DIGEST,
        );
        // The envelope digests the transparent payloads, PQ lists included, to the
        // digests the typed transaction commits to.
        let envelope = envelope(MIXED_TX);
        let effect = envelope.effect_bundle(BundleType::TRANSPARENT).unwrap();
        let auth = envelope.auth_bundle(BundleType::TRANSPARENT).unwrap();
        let effects_digest = bundle_digests::effects_digest(effect)
            .unwrap()
            .ok()
            .unwrap();
        check(
            "transparent effects digest",
            &effects_digest,
            TRANSPARENT_EFFECTS_DIGEST,
        );
        let auth_digest = bundle_digests::auth_digest(effect, auth)
            .unwrap()
            .ok()
            .unwrap();
        check(
            "transparent auth digest",
            &auth_digest,
            TRANSPARENT_AUTH_DIGEST,
        );
        assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid());
        assert_eq!(
            envelope.auth_digest(|_| None).unwrap(),
            tx.auth_commitment()
        );

        let prepared = tx
            .prepare_pq_inputs(&transparent_spent(), &pq_spent())
            .expect("the vector's spent outputs have one per input");
        for (index, expected) in PQ_SIGHASHES.iter().enumerate() {
            let digest = pq_sighash(&tx, index, &transparent_spent(), &pq_spent())
                .expect("each PQ input has a digest");
            check(&format!("PQ sighash {index}"), &digest, expected);
            // The verifier computes the transaction-wide parts once, to the same digest.
            let prepared_digest = prepared
                .input_digest(&tx, index)
                .expect("each PQ input has a digest");
            check(
                &format!("prepared PQ sighash {index}"),
                &prepared_digest,
                expected,
            );
        }
    }

    /// Checks that `tx`, built from its parts, has the pinned bytes, identifier and
    /// commitment, reads back as itself, and that the envelope digests its bytes to the
    /// same identifier and commitment.
    fn check_vector(tx: &Transaction, wire: &str, txid: &str, auth: &str) {
        let mut bytes = Vec::new();
        tx.write(&mut bytes).unwrap();
        check("tx", &bytes, wire);
        check("txid", tx.txid().as_ref(), txid);
        check("auth commitment", tx.auth_commitment().as_bytes(), auth);
        let parsed = read(wire).unwrap();
        assert_eq!(parsed.transparent_bundle(), tx.transparent_bundle());
        assert_eq!(parsed.pq_parts(), tx.pq_parts());
        let envelope = envelope(wire);
        assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid());
        assert_eq!(
            envelope.auth_digest(|_| None).unwrap(),
            tx.auth_commitment()
        );
        assert_eq!(envelope.effect_bundles().len(), 1);
    }

    /// With PQ inputs and outputs and no legacy entries, the legacy digests are taken over
    /// empty lists, and the transparent bundle is still present in both maps.
    #[test]
    fn the_pq_only_vector_matches_its_digests() {
        let tx = transaction_of(None, Some(pq_only_parts()));
        assert_eq!(tx.transparent_bundle(), None);
        check_vector(&tx, PQ_ONLY_TX, PQ_ONLY_TXID, PQ_ONLY_AUTH_COMMITMENT);
        let envelope = envelope(PQ_ONLY_TX);
        assert_eq!(envelope.auth_bundles().len(), 1);
        // The effecting payload starts with the two zero legacy counts.
        let effect = envelope.effect_bundle(BundleType::TRANSPARENT).unwrap();
        assert!(effect.data.starts_with(&[0x00, 0x00, 0x02]));
        let prepared = tx
            .prepare_pq_inputs(&[], &pq_spent())
            .expect("the vector's spent outputs match its inputs and delta");
        for (index, expected) in PQ_ONLY_SIGHASHES.iter().enumerate() {
            let digest = pq_sighash(&tx, index, &[], &pq_spent()).unwrap();
            check(&format!("PQ sighash {index}"), &digest, expected);
            check(
                &format!("prepared PQ sighash {index}"),
                &prepared.input_digest(&tx, index).unwrap(),
                expected,
            );
        }
    }

    /// With PQ outputs funded by a legacy input, and no PQ inputs, the legacy outputs
    /// digest is taken over an empty list and the PQ authorizing digest over no records.
    #[test]
    fn the_pq_outputs_vector_matches_its_digests() {
        let tx = transaction_of(Some(legacy_input_only()), Some(pq_outputs_parts()));
        check_vector(
            &tx,
            PQ_OUTPUTS_TX,
            PQ_OUTPUTS_TXID,
            PQ_OUTPUTS_AUTH_COMMITMENT,
        );
        assert!(tx.pq_parts().unwrap().inputs().is_empty());
        assert!(
            tx.prepare_pq_inputs(&transparent_spent(), &[]).is_ok(),
            "a transaction with PQ outputs and no PQ inputs still has its delta checked"
        );
    }

    /// `prepare_pq_inputs` checks the one transparent delta against every coin spent and
    /// created, legacy and PQ: the honest coins pass, and a coin worth less or more than
    /// the delta claims is refused.
    #[test]
    fn prepare_pq_inputs_checks_the_transparent_delta_over_both_kinds_of_coin() {
        let mixed = transaction(Some(pq_parts()));
        let pq_only = transaction_of(None, Some(pq_only_parts()));
        assert!(
            mixed
                .prepare_pq_inputs(&transparent_spent(), &pq_spent())
                .is_ok()
        );
        assert!(pq_only.prepare_pq_inputs(&[], &pq_spent()).is_ok());

        let legacy_worth = |value| vec![TxOut::new(zat(value), Script(Code(vec![0x51])))];
        let pq_worth = |first| {
            let spent = pq_spent();
            vec![
                PqTxOut::new(zat(first), spent[0].parameters(), *spent[0].commitment()),
                spent[1],
            ]
        };
        // The delta claims more than the coins actually spent are worth.
        for (tx, legacy, pq) in [
            (&mixed, legacy_worth(999), pq_spent()),
            (&mixed, transparent_spent(), pq_worth(699)),
            (&pq_only, vec![], pq_worth(699)),
            // And less.
            (&mixed, legacy_worth(1_001), pq_spent()),
            (&pq_only, vec![], pq_worth(701)),
        ] {
            assert_eq!(
                tx.prepare_pq_inputs(&legacy, &pq).err(),
                Some(PqInputError::TransparentDeltaMismatch)
            );
        }
    }

    /// The vector reads back as the same transaction, field for field.
    #[test]
    fn the_mixed_vector_round_trips() {
        let bytes = hex::decode(MIXED_TX).unwrap();
        let parsed = Transaction::read(&bytes[..], BranchId::Nu7_1).unwrap();
        assert_eq!(parsed.version(), TxVersion::V7);
        let mut rewritten = Vec::new();
        parsed.write(&mut rewritten).unwrap();
        assert_eq!(rewritten, bytes);
        let expected = transaction(Some(pq_parts()));
        assert_eq!(parsed.txid(), expected.txid());
        assert_eq!(parsed.transparent_bundle(), expected.transparent_bundle());
        assert_eq!(parsed.pq_parts(), expected.pq_parts());
        assert_eq!(parsed.auth_commitment(), expected.auth_commitment());
    }

    /// The format byte follows the value. Format 0 is the only one defined, so an output
    /// naming any other does not decode, whatever its scheme.
    #[test]
    fn a_pq_output_with_another_format_does_not_decode() {
        let output = PqTxOut::new(zat(400), ParameterSet::Bonsai, [0x11; 32]);
        let mut wire = Vec::new();
        output.write(&mut wire).unwrap();
        assert_eq!(wire[8], 0);
        assert_eq!(PqTxOut::read(&wire[..]).unwrap(), output);
        for format in [1u8, 2, 0x51, 0xff] {
            wire[8] = format;
            assert!(PqTxOut::read(&wire[..]).is_err(), "format {format}");
        }
    }

    /// PQ output `j` of a transaction whose transparent bundle has `n` legacy outputs is
    /// the outpoint `(txid, n + j)`, so both kinds share one outpoint space with no
    /// collision.
    #[test]
    fn pq_outputs_are_numbered_after_the_legacy_outputs() {
        let tx = transaction(Some(pq_parts()));
        let txid = tx.txid();
        let legacy_outputs = tx.transparent_bundle().unwrap().vout.len();
        assert_eq!(legacy_outputs, 2);
        let outpoints: Vec<_> = (0..tx.pq_parts().unwrap().outputs().len())
            .map(|j| pq_outpoint(txid, legacy_outputs, j).unwrap())
            .collect();
        let txid_bytes = <[u8; 32]>::try_from(hex::decode(MIXED_TXID).unwrap()).unwrap();
        assert_eq!(
            outpoints,
            [OutPoint::new(txid_bytes, 2), OutPoint::new(txid_bytes, 3)]
        );

        // Without legacy outputs the PQ outputs start at zero.
        assert_eq!(pq_output_index(0, 0), Some(0));
        // An index past an outpoint's 32 bits has no outpoint.
        assert_eq!(pq_output_index(u32::MAX as usize, 0), Some(u32::MAX));
        assert_eq!(pq_output_index(u32::MAX as usize, 1), None);
        assert_eq!(pq_output_index(usize::MAX, 1), None);
    }

    /// Prints the values to pin. Run it with `--ignored --nocapture` after a deliberate
    /// change to the encoding or the digests.
    #[cfg(feature = "std")]
    #[test]
    #[ignore]
    fn print_vectors() {
        let print = |name: &str, bytes: &[u8]| std::println!("{name} {}", hex::encode(bytes));
        let legacy = transaction(None);
        let mixed = transaction(Some(pq_parts()));
        let pq_only = transaction_of(None, Some(pq_only_parts()));
        let pq_outputs = transaction_of(Some(legacy_input_only()), Some(pq_outputs_parts()));
        for (name, tx) in [
            ("LEGACY", &legacy),
            ("MIXED", &mixed),
            ("PQ_ONLY", &pq_only),
            ("PQ_OUTPUTS", &pq_outputs),
        ] {
            let mut wire = Vec::new();
            tx.write(&mut wire).unwrap();
            print(&format!("{name}_TX"), &wire);
            print(&format!("{name}_TXID"), tx.txid().as_ref());
            print(
                &format!("{name}_AUTH_COMMITMENT"),
                tx.auth_commitment().as_bytes(),
            );
        }
        for index in 0..2 {
            print(
                &format!("PQ_ONLY_SIGHASH {index}"),
                &pq_sighash(&pq_only, index, &[], &pq_spent()).unwrap(),
            );
        }
        let mut wire = Vec::new();
        mixed.write(&mut wire).unwrap();
        let envelope = Envelope::read(&wire[..]).unwrap();
        let effect = envelope.effect_bundle(BundleType::TRANSPARENT).unwrap();
        let auth = envelope.auth_bundle(BundleType::TRANSPARENT).unwrap();
        print(
            "TRANSPARENT_EFFECTS_DIGEST",
            &bundle_digests::effects_digest(effect)
                .unwrap()
                .ok()
                .unwrap(),
        );
        print(
            "TRANSPARENT_AUTH_DIGEST",
            &bundle_digests::auth_digest(effect, auth)
                .unwrap()
                .ok()
                .unwrap(),
        );
        for index in 0..2 {
            print(
                &format!("PQ_SIGHASH {index}"),
                &pq_sighash(&mixed, index, &transparent_spent(), &pq_spent()).unwrap(),
            );
        }
    }
}
