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
            "2ae18e3fc5a89206bc1d6947bd234a13f4dfae2fee8fcf18510bb52d5ca4b89c",
        ),
        (
            5,
            &include_bytes!("ironwood-joinsplit-5x5.bin")[..],
            "ed458a319629bdd957c5788eac4dcc65143f43e17e33027ef719620213a744d9",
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

#[cfg(feature = "recovery-verification")]
#[test]
fn independent_ironwood_joinsplit_signature_digests() {
    // Python hashlib.blake2b with digest_size=32, using the independent txids
    // above. Hash the three empty lists separately, then hash 00 || txid ||
    // amounts || scripts || PQ outputs || 04 01 (Ironwood JoinSplit).
    for (bytes, expected) in [
        (
            &include_bytes!("ironwood-joinsplit-2x2.bin")[..],
            "67a083a80f472b4a5f776c61d3812aea1add86e32a98ded7b15e40c5f53b0338",
        ),
        (
            &include_bytes!("ironwood-joinsplit-5x5.bin")[..],
            "e56e93de1fd77184d8031fe6576408f6c1faef40ceff2f6f823ed73849b63937",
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
    altered[0].data.copy_within(33..65, 33 + 756);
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
        ironwood_joinsplit::closed::{SAPLING, Transfer},
    };
    use core::num::NonZeroI64;

    for pool in [SAPLING, BundleId::ORCHARD_RECOVERY] {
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
        let envelope = Envelope::new(header, deltas, effects, auth).unwrap();
        if pool == BundleId::ORCHARD_RECOVERY {
            assert!(Transfer::parse(envelope).is_err());
            continue;
        }
        let transfer = Transfer::parse(envelope).unwrap();
        assert_eq!(transfer.pool(), pool);
        assert_eq!(transfer.source().root, [1; 32]);
        assert_eq!(transfer.source().nullifiers, [[2; 32], [3; 32]]);
        assert_eq!(transfer.source().balance, 200_000);
    }
}

#[test]
fn compact_scans_pruned_records_and_private_retrieval_match_the_same_commitment() {
    use super::super::{
        bundle_digests::{joinsplit_groups, joinsplit_hash},
        ironwood_joinsplit::Layout,
    };
    use blake2b_simd::Hash;
    use orchard::bundle::{
        commitments::{hash_ironwood_opaque_payload, hash_opaque_payload_hashes},
        opaque_payloads::OpaquePayload,
    };

    fn digest(domain: &[u8; 16], bytes: &[u8]) -> Hash {
        blake2b_simd::Params::new()
            .hash_length(32)
            .personal(domain)
            .hash(bytes)
    }

    for bytes in [
        include_bytes!("ironwood-joinsplit-2x2.bin").as_slice(),
        include_bytes!("ironwood-joinsplit-5x5.bin").as_slice(),
    ] {
        let envelope = on_nu9(bytes);
        let data = &envelope.effect_bundles()[0].data;
        let layout = Layout::parse(data).unwrap();
        let expected = joinsplit_hash(data).unwrap();
        let [compact, memo, rest, payloads] = joinsplit_groups(&layout);
        let n = usize::from(data[0]);
        let (retained, trailing) = data.split_at(33 + n * 756);
        let root = |groups: [Hash; 4]| {
            let mut input = retained[..33].to_vec();
            for group in groups {
                input.extend_from_slice(group.as_bytes());
            }
            digest(b"ZTxIdIWJoinSplit", &input)
        };

        // Rebuild just the scan group with three supplied hashes. A pruned
        // node can also reconstruct the other two groups from retained bytes.
        let collect = |range: core::ops::Range<usize>| {
            retained[33..]
                .as_chunks::<756>()
                .0
                .iter()
                .flat_map(|record| record[range.clone()].iter().copied())
                .collect::<Vec<_>>()
        };
        let scan = digest(b"ZTxIdIWJSCompact", &collect(0..148));
        assert_eq!(root([scan, memo, rest, payloads]), expected);
        let memos = digest(b"ZTxIdIWJSMemos__", &collect(148..660));
        let remainder = digest(b"ZTxIdIWJSNonComp", &collect(660..756));
        assert_eq!(root([scan, memos, remainder, payloads]), expected);
        assert_eq!(root([compact, memos, rest, payloads]), expected);

        // The client receives one payload and the other hashes in output order.
        let leaf = |bytes: &[u8]| {
            hash_ironwood_opaque_payload(&OpaquePayload::from_bytes(bytes.to_vec()).unwrap())
        };
        let leaves: Vec<_> = trailing
            .as_chunks::<1600>()
            .0
            .iter()
            .map(|bytes| leaf(bytes))
            .collect();
        for (index, received) in trailing.as_chunks::<1600>().0.iter().enumerate() {
            let mut siblings = leaves.clone();
            siblings.remove(index);
            let check =
                |position,
                 bytes: &[u8],
                 siblings: &[orchard::bundle::commitments::OpaquePayloadHash]| {
                    let mut hashes = siblings.to_vec();
                    hashes.insert(position, leaf(bytes));
                    hash_opaque_payload_hashes(&hashes, n) == Some(payloads)
                };
            assert!(check(index, received, &siblings));
            assert!(!check((index + 1) % n, received, &siblings));
            let mut wrong = received.to_vec();
            wrong[1599] ^= 1;
            assert!(!check(index, &wrong, &siblings));
            siblings[0] = leaf(&wrong);
            assert!(!check(index, received, &siblings));
        }
    }
}

#[test]
fn each_field_changes_only_its_own_group_and_the_effects_commitment() {
    use super::super::{
        bundle_digests::{joinsplit_groups, joinsplit_hash},
        ironwood_joinsplit::Layout,
    };
    let envelope = on_nu9(include_bytes!("ironwood-joinsplit-2x2.bin"));
    let data = &envelope.effect_bundles()[0].data;
    let groups = |bytes: &[u8]| joinsplit_groups(&Layout::parse(bytes).unwrap());
    let before = groups(data);
    for (offset, group) in [
        (1, None),
        (33, Some(0)),
        (33 + 147, Some(0)),
        (33 + 148, Some(1)),
        (33 + 659, Some(1)),
        (33 + 660, Some(2)),
        (33 + 755, Some(2)),
        (33 + 756, Some(0)),
        (33 + 2 * 756, Some(3)),
        (data.len() - 1, Some(3)),
    ] {
        let mut changed = data.clone();
        changed[offset] ^= 1;
        let after = groups(&changed);
        for i in 0..4 {
            assert_eq!(
                before[i] != after[i],
                group == Some(i),
                "offset {offset}, group {i}"
            );
        }
        assert_ne!(joinsplit_hash(&changed), joinsplit_hash(data));
    }
    let mut reordered = data.clone();
    reordered[33 + 2 * 756..].rotate_left(1600);
    assert_ne!(joinsplit_hash(&reordered), joinsplit_hash(data));
}
