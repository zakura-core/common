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
            "765e18a3a51031586bf683b68d3de16af1be76a09913db4463979be6c7c52684",
            "656e221b20e53370f15cffb0cc5fc508e7cd01e955b355d5821699c48dc17904",
            "8284bd59449557dc54dc87e7bedf09afb3512c4c75f5bd13060a527b917e50ff",
            "9a2e7d03c4f496ddf1cfd1a0c4d0f2fdc7d07e092e3f45176495ceed3c0615e6",
        ),
        (
            key_switch(),
            "af2689f55a3fc6d4270f3bbcefdc2a9c613299a686399fa22a20ee0630c60b5f",
            "816365cf64a888f5a55f6484d1b18a74aa438050222d0815230a84221ea3b286",
            "6135546a9b672e478ca1b7763ddad5c138748cbfc92ecb58b19b7c887fd043d9",
            "a5420f440b7b074464b5f7935da350c6d6af26c1d87a8716124116bc35e8352e",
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
