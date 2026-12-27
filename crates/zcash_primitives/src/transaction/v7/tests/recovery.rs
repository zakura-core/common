//! Wire fixtures from zakura-chain's V7 tests at 15b49ab6. The expected hashes
//! were recorded with Common's standalone readers before registering variant 3.
//! The existing vectors, opaque_payloads and pq_vectors modules cover ordinary
//! NU8, coinbase, opaque Ironwood, and individual and shared PQ authorization.
use super::super::{
    BundleId, BundleType, Envelope,
    ironwood_joinsplit::{
        Transaction as Payment,
        closed::{self, Transfer},
    },
};
use crate::transaction::Transaction;
use alloc::vec::Vec;
use zcash_protocol::consensus::BranchId;

struct Fixture {
    bytes: &'static [u8],
    source: Option<BundleId>,
    pairs: usize,
    fee: i64,
    id: &'static str,
    auth: &'static str,
    #[cfg(feature = "ironwood-joinsplit-verification")]
    signature: &'static str,
}

const SIGNED: &[Fixture] = &[
    Fixture {
        bytes: include_bytes!("signed/ironwood-joinsplit-2x2.bin"),
        source: None,
        pairs: 2,
        fee: 64_000,
        id: "2043b8cb45cb90b4615b3684b90e75f25b72266df93c93a41057cb2d34846a96",
        auth: "02aed5d9027bcb57268965a405da772a53afc03eb6800c460b0490fbcb51b459",
        #[cfg(feature = "ironwood-joinsplit-verification")]
        signature: "47d1add1346e19c23c6b536dc645d1c593d8877369eea409d124d7db3edf02c5",
    },
    Fixture {
        bytes: include_bytes!("signed/ironwood-joinsplit-5x5.bin"),
        source: None,
        pairs: 5,
        fee: 80_000,
        id: "e2532123afbe8cca336f14b483b9fd5d193c1d25cc460db8d04529d0d03e0a91",
        auth: "e9d16877c11a665500f83cfb0fc52857f7c0d41568055bab3939dd31b1f1b2a3",
        #[cfg(feature = "ironwood-joinsplit-verification")]
        signature: "55fe6367009829ddb78ad72b1ca165957d077ff5fd707d5465fba2209caa5893",
    },
    Fixture {
        bytes: include_bytes!("signed/sapling-recovery.bin"),
        source: Some(closed::SAPLING),
        pairs: 2,
        fee: 128_000,
        id: "1666c3fcc18d6e91d13c531d4eff0ecc789c28a159696dea5cddecec5ed1ce75",
        auth: "a0293b1709e4bf52e17d7c22dc2d9df96351f6608e37f55d5c052b4902aec87e",
        #[cfg(feature = "ironwood-joinsplit-verification")]
        signature: "0629b7cea0f67c6bf721ccdf191cfe3038ffbe681c28bcc1ee57136ba3850604",
    },
    Fixture {
        bytes: include_bytes!("signed/orchard-recovery.bin"),
        source: Some(closed::ORCHARD),
        pairs: 2,
        fee: 128_000,
        id: "954f7ae871bf16a6b901c9e86e81e3a1f7a2659d16d1d74aeed849b3c1ca7aa2",
        auth: "295cebe07e43afd92a795d817b0f0d560335a2bb457e020c9f4778998ff6b985",
        #[cfg(feature = "ironwood-joinsplit-verification")]
        signature: "62d03e4a8436fa676cfd5956b085c3c740c2bf2d0e4fa61a7030ed2d0aa6602b",
    },
];

#[test]
fn signed_wire_vectors() {
    for f in SIGNED {
        let e = Envelope::read(f.bytes).unwrap();
        let mut encoded = Vec::new();
        e.write(&mut encoded).unwrap();
        assert_eq!(encoded, f.bytes);
        assert_eq!(e.value_pool_delta(BundleType::FEE), -f.fee);
        let withdrawn = if let Some(pool) = f.source {
            assert_eq!(e.value_pool_delta(pool.bundle_type), 200_000);
            200_000
        } else {
            0
        };
        assert_eq!(e.value_pool_delta(BundleType::IRONWOOD), f.fee - withdrawn);
        let (id, auth, pairs) = if let Some(pool) = f.source {
            let t = Transfer::parse(e.clone()).unwrap();
            assert_eq!(t.pool(), pool);
            (t.txid(), t.auth_digest(), t.pairs().collect::<Vec<_>>())
        } else {
            let p = Payment::parse(e.clone()).unwrap();
            (p.txid(), p.auth_digest(), p.pairs().collect::<Vec<_>>())
        };
        assert_eq!(hex::encode(id.as_ref()), f.id);
        assert_eq!(hex::encode(auth), f.auth);
        #[cfg(feature = "ironwood-joinsplit-verification")]
        assert_eq!(
            hex::encode(crate::transaction::sighash_v7::ironwood_joinsplit_digest(
                id
            )),
            f.signature
        );
        assert_eq!(pairs.len(), f.pairs);
        let mut records = Vec::new();
        for pair in pairs {
            records.extend_from_slice(&pair.nullifier);
            records.extend_from_slice(&pair.cmx);
            records.extend_from_slice(&pair.epk);
            records.extend_from_slice(&pair.enc_ciphertext);
            records.extend_from_slice(&pair.out_ciphertext);
            records.extend_from_slice(&pair.payload);
        }
        assert_eq!(
            records,
            e.effect_bundle(BundleType::IRONWOOD).unwrap().data[33..]
        );
        // Decoding the envelope alone never opts an ordinary reader into recovery.
        assert!(Transaction::read(f.bytes, BranchId::Nu9).is_err());
    }
}

#[test]
fn base_ironwood_stays_available_on_nu9() {
    let mut bytes = hex::decode(super::vectors::TEST_VECTORS[0].tx).unwrap();
    bytes[8..12].copy_from_slice(&u32::from(BranchId::Nu9).to_le_bytes());
    let tx = Transaction::read(&bytes[..], BranchId::Nu9).unwrap();
    tx.check_v7_transaction_rules().unwrap();
    assert!(tx.ironwood_bundle().unwrap().opaque_payloads().is_none());
    assert_eq!(
        hex::encode(tx.txid().as_ref()),
        "1671f075ef7da658f206748a4894aca7bba6c47f89574438f4b4770d01ac4e87"
    );
    assert_eq!(
        hex::encode(tx.auth_commitment().as_bytes()),
        "93955c2b7bca1695e8877e77e77ff41e6b9338bf80beeb4c40060b85f102500f"
    );
    let mut encoded = Vec::new();
    tx.write(&mut encoded).unwrap();
    assert_eq!(encoded, bytes);
}
