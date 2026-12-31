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

/// The values are those of `independent_vectors` in `zcash_primitives`, cross-checked
/// against this independent encoder.
#[test]
fn independent_digests() {
    for (tx, bytes, txid, auth, sighash) in [
        (
            payment(),
            "60d58f8ff32e62efd30d5a1abe59c9a53c1cca3ee87622153a0634878e7f4e8b",
            "51da084648001693cb8d319a85ad4e1c118f8b6c257d19493f7dbeb33c04b59d",
            "8284bd59449557dc54dc87e7bedf09afb3512c4c75f5bd13060a527b917e50ff",
            "9c88c2be2d90fbd41ac9f902843522e376c532b8534d32c1c67829ad68d635e0",
        ),
        (
            key_switch(),
            "15ac6f4bbc8c651923e596583455a3d60e5da3981a87a9bf9e5c95d44d4f0f9a",
            "6c4a54a77e3e11646a24b5125ca646adbfd44fb5c67536fb3ec6ab82da07041f",
            "6135546a9b672e478ca1b7763ddad5c138748cbfc92ecb58b19b7c887fd043d9",
            "b97e0107d32f15aed597adc81a2f1638f7c5272915877452e617678d8c7d0226",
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
