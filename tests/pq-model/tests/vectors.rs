//! The model gives the digests that were computed apart from both it and production.

use zakura_pq_model::reference::*;

/// A branch that the digests take and no rule allows, so that they stay valid when the
/// identifier of NU9 changes.
const BRANCH: u32 = 0x1122_3344;

fn joinsplit(first: u8, inputs: u8, balance: i64, payload: u8) -> JoinSplit {
    JoinSplit {
        nullifiers: (0..inputs).map(|i| [first + i; 32]).collect(),
        balance,
        outputs: (0..2)
            .map(|i| Output {
                cmx: [first + 20 + i; 32],
                epk: [first + 30 + i; 32],
                enc: (0..ENC).map(|k| (k + usize::from(i)) as u8).collect(),
                out: [first + 40 + i; OUT],
                payload: vec![payload + i; PAYLOAD],
            })
            .collect(),
    }
}

fn payment() -> Transaction {
    Transaction {
        branch: BRANCH,
        expiry: 123,
        deltas: vec![(IRONWOOD, 800), (FEE, -800)],
        transparent: None,
        sapling: None,
        orchard: None,
        ironwood: Some(Ironwood {
            joinsplits: vec![joinsplit(1, 2, 800, 50)],
            commitment: None,
            anchor: [7; 32],
            proofs: vec![vec![1, 2, 3]],
            approval: None,
        }),
    }
}

fn key_switch() -> Transaction {
    Transaction {
        deltas: vec![(ORCHARD, 5000), (IRONWOOD, -4200), (FEE, -800)],
        orchard: Some(Orchard {
            spends: vec![Spend {
                nullifiers: std::array::from_fn(|i| [5 + i as u8; 32]),
                balance: 5000,
            }],
            anchor: [8; 32],
            proofs: vec![vec![7, 8]],
        }),
        ironwood: Some(Ironwood {
            joinsplits: vec![joinsplit(1, 10, -4000, 50), joinsplit(11, 10, -200, 52)],
            commitment: Some([9; 64]),
            anchor: [7; 32],
            proofs: vec![vec![1, 2, 3], vec![4]],
            approval: Some(vec![5, 6]),
        }),
        ..payment()
    }
}

/// The values are those of `independent_vectors` in `zcash_primitives`, which came from
/// Python's `struct` and `hashlib`.
#[test]
fn independent_digests() {
    for (tx, bytes, txid, auth, sighash) in [
        (
            payment(),
            "6b4090aa094dc2ac43607620750f6d732324d71c61a9f6bb39d31557c38ee837",
            "ec1b613217e0ee9083161f3814e82ce4c3aefb0802877c9706a63d805913df57",
            "8284bd59449557dc54dc87e7bedf09afb3512c4c75f5bd13060a527b917e50ff",
            "ca167096a347e5a090d31d55f377934a0a0e8f77a392e352ef5ba0684c0dc607",
        ),
        (
            key_switch(),
            "723f604787f88a3dd47655c5c394337a42ab39c43ba261c219214b6d87e1c8dd",
            "54e524c2416e3cd43d5c2e482c20048365b51d5c62377e39a0d9f32bbce601c8",
            "6135546a9b672e478ca1b7763ddad5c138748cbfc92ecb58b19b7c887fd043d9",
            "f4926a22ad30f9f12836509d14d14e353495487cd56e060fba736f8130719433",
        ),
    ] {
        let encoded = tx.encode();
        let hash = blake2b_simd::Params::new().hash_length(32).hash(&encoded);
        assert_eq!(hash.to_hex().as_str(), bytes);
        assert_eq!(hex::encode(tx.txid()), txid);
        assert_eq!(hex::encode(tx.auth_commitment()), auth);
        assert_eq!(hex::encode(tx.sighash(&Coins::default())), sighash);
        assert_eq!(Transaction::decode(&encoded), Ok(tx));
    }
}
