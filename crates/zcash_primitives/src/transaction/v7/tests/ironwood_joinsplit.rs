use super::super::{
    Envelope, Header,
    ironwood_joinsplit::{Effects, Error, IRONWOOD_JOINSPLIT, Pair, Transaction},
};
use alloc::{vec, vec::Vec};
use zcash_protocol::{consensus::BranchId, value::Zatoshis};

fn pair(i: u8) -> Pair {
    Pair {
        nullifier: [i + 1; 32],
        cmx: [i + 2; 32],
        epk: [i + 3; 32],
        enc_ciphertext: [i + 4; 580],
        out_ciphertext: [i + 5; 80],
        payload: [i + 6; 1600],
    }
}
fn effects(pairs: &[Pair]) -> Result<Effects, Error> {
    Effects::new(
        Header {
            consensus_branch_id: u32::from(BranchId::Nu9),
            expiry_height: 123,
        },
        Zatoshis::const_from_u64(800),
        [7; 32],
        pairs,
    )
}

// The independent wire vectors use a synthetic branch. Only typed tests need NU9.
fn on_nu9(bytes: &[u8]) -> Envelope {
    let (mut header, deltas, effects, auth) = Envelope::read(bytes).unwrap().into_parts();
    header.consensus_branch_id = u32::from(BranchId::Nu9);
    Envelope::new(header, deltas, effects, auth).unwrap()
}

// Encoded separately with little-endian struct.pack and Python hashlib.blake2b.
// The three proof bytes exercise framing only. These are not valid spends.
#[test]
fn independent_wire_vectors() {
    assert!(IRONWOOD_JOINSPLIT.registration().is_some());
    for (n, bytes, id) in [
        (
            2,
            &include_bytes!("ironwood-joinsplit-2x2.bin")[..],
            "26ca6890122c34321453e10d6ec8599f2ba22d316bc5e045abad6b1c494362a8",
        ),
        (
            5,
            &include_bytes!("ironwood-joinsplit-5x5.bin")[..],
            "cfaab365fc9787dbc6497b97fb015422d802b9debeb5ee39d3c413fcf76d4e31",
        ),
    ] {
        let pairs: Vec<_> = (0..n).map(|i| pair(i * 10)).collect();
        let raw = Envelope::read(bytes).unwrap();
        let mut encoded = vec![];
        raw.write(&mut encoded).unwrap();
        assert_eq!(encoded, bytes);
        assert_eq!(hex::encode(raw.txid(|_| None).unwrap().as_ref()), id);
        assert_eq!(
            hex::encode(raw.auth_digest(|_| None).unwrap().as_bytes()),
            "f45d93f768d88c099730ed36ce081e073ecef99b403306282aa9c861c03001e9"
        );
        assert!(matches!(
            Effects::new(
                *raw.header(),
                Zatoshis::const_from_u64(800),
                [7; 32],
                &pairs
            ),
            Err(Error::Branch)
        ));
        assert!(matches!(Transaction::parse(raw), Err(Error::Branch)));

        let unsigned = effects(&pairs).unwrap();
        let signed = unsigned.clone().with_proof(vec![1, 2, 3]).unwrap();
        let expected = on_nu9(bytes);
        assert_eq!(signed.envelope(), &expected);
        let tx = Transaction::parse(expected).unwrap();
        assert_eq!(tx.anchor(), [7; 32]);
        assert!(tx.pairs().eq(pairs));
        assert_eq!(tx.proof(), [1, 2, 3]);
        assert_eq!(tx.txid(), unsigned.txid());
        assert_eq!(tx.auth_digest(), signed.auth_digest());
        let other = unsigned.with_proof(vec![4]).unwrap();
        assert_eq!(tx.txid(), other.txid());
        assert_ne!(tx.auth_digest(), other.auth_digest());
    }
}

#[cfg(feature = "ironwood-joinsplit-verification")]
#[test]
fn independent_ironwood_joinsplit_signature_digests() {
    // Python hashlib.blake2b with digest_size=32, using the independent txids
    // above. Hash the three empty lists separately, then hash 00 || txid ||
    // amounts || scripts || PQ outputs || 04 01 (Ironwood JoinSplit).
    for (bytes, expected) in [
        (
            &include_bytes!("ironwood-joinsplit-2x2.bin")[..],
            "aefc050be9e31f070de2d24505b97bd74422756e3d42919427f37dbc5cf3bb6c",
        ),
        (
            &include_bytes!("ironwood-joinsplit-5x5.bin")[..],
            "ab69c21f3b2aac48de04fffe414781f8410195d659bde2794f2ac1677c78e84b",
        ),
    ] {
        let id = Envelope::read(bytes).unwrap().txid(|_| None).unwrap();
        let digest = crate::transaction::sighash_v7::ironwood_joinsplit_digest(id);
        assert_eq!(hex::encode(digest), expected);
    }
}

#[test]
fn malformed_ironwood_joinsplit() {
    assert!(matches!(effects(&[pair(0)]), Err(Error::Shape)));
    assert!(matches!(
        effects(&[pair(0), pair(0)]),
        Err(Error::DuplicateInput)
    ));
    let bytes = &include_bytes!("ironwood-joinsplit-2x2.bin")[..];
    let (header, deltas, effects, auth) = on_nu9(bytes).into_parts();
    for n in [0, 1, 3, 4, 5, 255] {
        let mut changed = effects.clone();
        changed[0].data[0] = n;
        assert!(matches!(
            Transaction::parse(
                Envelope::new(header, deltas.clone(), changed, auth.clone()).unwrap()
            ),
            Err(Error::Shape)
        ));
    }
    for index in [18, 39, bytes.len() - 5] {
        let mut changed = bytes.to_vec();
        changed[index] = 0;
        assert!(Envelope::read(&changed[..]).is_err());
    }
    let mut repeated = effects.clone();
    repeated.push(effects[0].clone());
    assert!(Envelope::new(header, deltas.clone(), repeated, auth.clone()).is_err());
    let mut altered = effects.clone();
    altered[0].data.copy_within(33..65, 33 + 2356);
    assert!(matches!(
        Transaction::parse(Envelope::new(header, deltas.clone(), altered, auth.clone()).unwrap()),
        Err(Error::DuplicateInput)
    ));
    let mut missing = auth.clone();
    missing[0].data.clear();
    assert!(matches!(
        Transaction::parse(
            Envelope::new(header, deltas.clone(), effects.clone(), missing).unwrap()
        ),
        Err(Error::MissingProof)
    ));
    assert!(matches!(
        Transaction::parse(Envelope::new(header, vec![deltas[0]], effects, auth).unwrap()),
        Err(Error::Balance)
    ));
}

#[test]
fn every_output_field_affects_the_id() {
    let bytes = &include_bytes!("ironwood-joinsplit-2x2.bin")[..];
    let tx = Transaction::parse(on_nu9(bytes)).unwrap();
    let (header, deltas, effects, auth) = tx.envelope().clone().into_parts();
    for offset in [1, 33, 65, 97, 129, 709, 789, 4744] {
        let mut altered = effects.clone();
        altered[0].data[offset] ^= 1;
        let other = Transaction::parse(
            Envelope::new(header, deltas.clone(), altered, auth.clone()).unwrap(),
        )
        .unwrap();
        assert_ne!(tx.txid(), other.txid());
        assert_eq!(tx.auth_digest(), other.auth_digest());
    }
}

#[test]
fn index_closed_pool_effects_without_verifying_proofs() {
    use super::super::{
        BundleData, BundleId, ValuePoolDelta,
        ironwood_joinsplit::closed::{ORCHARD, SAPLING, Transfer},
    };
    use core::num::NonZeroI64;

    for pool in [SAPLING, ORCHARD] {
        let (header, _, mut effects, mut auth) =
            on_nu9(include_bytes!("ironwood-joinsplit-2x2.bin")).into_parts();
        let delta = |bundle, amount| ValuePoolDelta {
            bundle,
            value: NonZeroI64::new(amount).unwrap(),
        };
        let deltas = vec![
            delta(pool, 200_000),
            delta(IRONWOOD_JOINSPLIT, -72_000),
            delta(BundleId::FEE, -128_000),
        ];
        effects.insert(
            0,
            BundleData {
                bundle: pool,
                data: [[1; 32], [2; 32], [3; 32]].concat(),
            },
        );
        auth.insert(
            0,
            BundleData {
                bundle: pool,
                data: vec![1],
            },
        );
        let transfer =
            Transfer::parse(Envelope::new(header, deltas, effects, auth).unwrap()).unwrap();
        assert_eq!(transfer.pool(), pool);
        assert_eq!(transfer.source().root, [1; 32]);
        assert_eq!(transfer.source().nullifiers, [[2; 32], [3; 32]]);
        assert_eq!(transfer.source().balance, 200_000);
    }
}
