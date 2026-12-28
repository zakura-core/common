use super::super::{BundleId, Envelope};
use alloc::{vec, vec::Vec};
use zcash_protocol::consensus::BranchId;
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
    assert!(BundleId::IRONWOOD_JOINSPLIT.registration().is_some());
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
        let raw = Envelope::read(bytes).unwrap();
        let mut encoded = vec![];
        raw.write(&mut encoded).unwrap();
        assert_eq!(encoded, bytes);
        assert_eq!(hex::encode(raw.txid(|_| None).unwrap().as_ref()), id);
        assert_eq!(
            hex::encode(raw.auth_digest(|_| None).unwrap().as_bytes()),
            "f45d93f768d88c099730ed36ce081e073ecef99b403306282aa9c861c03001e9"
        );
        assert_eq!(raw.effect_bundles()[0].data[0], n);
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
        let digest = crate::transaction::sighash_v7::joinsplit_digest(
            BundleId::IRONWOOD_JOINSPLIT,
            id,
            &Default::default(),
        );
        assert_eq!(hex::encode(digest), expected);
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
