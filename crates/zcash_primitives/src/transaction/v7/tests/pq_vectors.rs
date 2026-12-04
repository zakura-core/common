//! Fixed vectors for the post-quantum transparent bundle, ZIP 248 bundle type 7.
//!
//! One v7 transaction with a transparent bundle (one input, two outputs) and a
//! post-quantum bundle (two inputs, two outputs). The expected values were produced by this
//! implementation and pinned here, so that any change to the bundle's encoding, its digests,
//! the PQ signature digest or the outpoint numbering fails a test; they are not checked
//! against an independent implementation. The input scripts are fixed bytes, not valid
//! spends, and nothing here verifies a signature.

/// The whole transaction, as written on the wire.
const TX: &str = concat!(
    "07000080f7fffffffeffffff0000000064000000030000f401000000000000050018fcffffffffff",
    "ff0700f4010000000000000200003e01010101010101010101010101010101010101010101010101",
    "010101010101010100000000ffffffff022c010000000000000152c80000000000000001530700a6",
    "02020202020202020202020202020202020202020202020202020202020202020205000000feffff",
    "ff030303030303030303030303030303030303030303030303030303030303030301000000000000",
    "00029001000000000000000111111111111111111111111111111111111111111111111111111111",
    "11111111580200000000000000012222222222222222222222222222222222222222222222222222",
    "222222222222020000040100015107000d01000502aabb01510100020151",
);
/// Without the `pq` feature bundle type 7 is unregistered, so the transaction carrying one
/// does not parse: an unaware validator fails closed instead of skipping the bundle.
#[cfg(not(feature = "pq"))]
#[test]
fn the_pq_vector_does_not_parse_without_the_feature() {
    use crate::transaction::{
        Transaction,
        v7::{BundleId, BundleType, BundleVariant, Envelope},
    };
    use alloc::string::ToString;
    use alloc::vec::Vec;
    use zcash_protocol::consensus::BranchId;

    let bytes = hex::decode(TX).unwrap();
    let error = Transaction::read(&bytes[..], BranchId::Nu7_1).unwrap_err();
    assert_eq!(error.kind(), corez::io::ErrorKind::InvalidData);
    assert_eq!(error.to_string(), "the v7 bundle is not registered");

    // The bundle the parser refused is the post-quantum one, (7, 0): the envelope, which
    // reads any pair, holds it, it is the pair without a registration, and every other
    // bundle in the vector is registered.
    let envelope = Envelope::read(&bytes[..]).unwrap();
    let pq = BundleId::new(BundleType::new(7), BundleVariant::V0);
    assert_eq!(
        envelope.effect_bundle(BundleType::new(7)).unwrap().bundle,
        pq
    );
    assert!(pq.registration().is_none());
    let unregistered: Vec<_> = envelope
        .effect_bundles()
        .iter()
        .chain(envelope.auth_bundles())
        .map(|data| data.bundle)
        .filter(|bundle| bundle.registration().is_none())
        .collect();
    assert_eq!(unregistered, [pq, pq]);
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
        Transaction, TransactionData, TxVersion,
        pq::pq_sighash,
        v7::{
            PqBundle, PqTxIn, PqTxOut, V7Fields,
            pq::{bundle_auth_digest, bundle_effects_digest},
            pq_outpoint, pq_output_index,
        },
    };

    /// The transaction identifier, in its internal byte order.
    const TXID: &str = "334a41c3ec74e5b3f0f020f41119e699f5380621a763c76edf58ff3fed1a0829";
    /// The transaction's authorizing data commitment.
    const AUTH_COMMITMENT: &str =
        "464c867034a4b9b39ad4fd70a1b412d479b3f0998b14a9c276018f68c0a7acf7";
    /// The PQ bundle's `bundle_effects_digest`.
    const PQ_EFFECTS_DIGEST: &str =
        "16caddad59e8b78ace65951d6ba289524c5fe924ea7617f96d7a18f888be5aaf";
    /// The PQ bundle's `bundle_auth_digest`.
    const PQ_AUTH_DIGEST: &str = "94fb1f8d02c45fcff643ceeb213254a9feb0d2983465849c5002e9c41bacc1ae";
    /// The digest that the signatures of each PQ input sign, in input order.
    const PQ_SIGHASHES: [&str; 2] = [
        "f66df80c3354527ce1e37eb55fef91102a7b0b28f714ad8006c1766effb3b12a",
        "83be85a47b88f935a78d15e7e4b87c53e66d6df968f32968ee499c1dd1808f7e",
    ];

    fn zat(value: u64) -> Zatoshis {
        Zatoshis::const_from_u64(value)
    }

    /// The outputs the transparent input spends.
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

    /// The fixed transaction: every delta balances, so it meets the v7 bundle rules.
    fn transaction() -> Transaction {
        let transparent = Bundle {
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
        };
        let pq = PqBundle::from_parts(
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
        );
        let mut fields = V7Fields::default();
        fields.value_deltas.transparent = ZatBalance::const_from_i64(1_000 - 500);
        fields.value_deltas.pq_transparent = ZatBalance::const_from_i64(1_500 - 1_000);
        fields.value_deltas.fee = ZatBalance::const_from_i64(-1_000);
        TransactionData::from_parts_v7_with_pq(
            BranchId::Nu7_1,
            0,
            100u32.into(),
            Some(transparent),
            None,
            None,
            None,
            fields,
            Some(pq),
        )
        .expect("the vector's deltas balance")
        .freeze()
        .expect("a v7 transaction under NU7.1 can be identified")
    }

    fn check(name: &str, actual: &[u8], expected: &str) {
        assert_eq!(hex::encode(actual), expected, "{name}");
    }

    #[test]
    fn the_pq_bundle_matches_its_vectors() {
        let tx = transaction();
        let mut wire = Vec::new();
        tx.write(&mut wire).unwrap();
        check("tx", &wire, TX);
        check("txid", tx.txid().as_ref(), TXID);
        check(
            "auth commitment",
            tx.auth_commitment().as_bytes(),
            AUTH_COMMITMENT,
        );

        let bundle = tx.pq_bundle().expect("the vector carries a PQ bundle");
        check(
            "PQ effects digest",
            bundle_effects_digest(bundle).as_bytes(),
            PQ_EFFECTS_DIGEST,
        );
        check(
            "PQ auth digest",
            bundle_auth_digest(bundle).as_bytes(),
            PQ_AUTH_DIGEST,
        );
        let prepared = tx
            .prepare_pq_inputs(&transparent_spent(), &pq_spent())
            .expect("the vector's spent outputs match its PQ delta");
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

    /// The vector reads back as the same transaction, field for field.
    #[test]
    fn the_pq_vector_round_trips() {
        let bytes = hex::decode(TX).unwrap();
        let parsed = Transaction::read(&bytes[..], BranchId::Nu7_1).unwrap();
        assert_eq!(parsed.version(), TxVersion::V7);
        let mut rewritten = Vec::new();
        parsed.write(&mut rewritten).unwrap();
        assert_eq!(rewritten, bytes);
        let expected = transaction();
        assert_eq!(parsed.txid(), expected.txid());
        assert_eq!(parsed.pq_bundle(), expected.pq_bundle());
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

    /// PQ output `j` of a transaction whose transparent bundle has `n` outputs is the
    /// outpoint `(txid, n + j)`, so both kinds share one outpoint space with no collision.
    #[test]
    fn pq_outputs_are_numbered_after_the_transparent_outputs() {
        let tx = transaction();
        let txid = tx.txid();
        let transparent_outputs = tx.transparent_bundle().unwrap().vout.len();
        assert_eq!(transparent_outputs, 2);
        let outpoints: Vec<_> = (0..tx.pq_bundle().unwrap().outputs().len())
            .map(|j| pq_outpoint(txid, transparent_outputs, j).unwrap())
            .collect();
        let txid_bytes = <[u8; 32]>::try_from(hex::decode(TXID).unwrap()).unwrap();
        assert_eq!(
            outpoints,
            [OutPoint::new(txid_bytes, 2), OutPoint::new(txid_bytes, 3)]
        );

        // Without a transparent bundle the PQ outputs start at zero.
        assert_eq!(pq_output_index(0, 0), Some(0));
        // An index past an outpoint's 32 bits has no outpoint.
        assert_eq!(pq_output_index(u32::MAX as usize, 0), Some(u32::MAX));
        assert_eq!(pq_output_index(u32::MAX as usize, 1), None);
        assert_eq!(pq_output_index(usize::MAX, 1), None);
    }
}
