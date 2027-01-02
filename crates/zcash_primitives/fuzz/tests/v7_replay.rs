//! Smoke and replay tests for the `v7_envelope` and `v7_ironwood` fuzz targets.

use std::fs;
use zakura_primitives_fuzz::targets::{v7_envelope, v7_ironwood};

const SAPLING_PQ: &[u8] = include_bytes!("../../src/transaction/v7/tests/signed/sapling-pq.bin");

fn replay_dir(dir: &str, f: impl Fn(&[u8])) {
    let mut entries: Vec<_> = fs::read_dir(dir)
        .expect("read seed dir")
        .map(|e| e.expect("dir entry").path())
        .collect();
    entries.sort();
    assert!(!entries.is_empty(), "seed dir {dir} is empty");
    for path in entries {
        let data = fs::read(&path).expect("read seed");
        f(&data);
    }
}

#[test]
fn replay_v7_envelope_and_ironwood_seeds() {
    replay_dir("seeds/v7_envelope", v7_envelope::run);
    replay_dir("seeds/v7_ironwood", v7_ironwood::run);

    // Ensure at least one checked-in signed fixture parses as a PQ shielded transaction
    // so the fuzz target invariants are exercised (not vacuous).
    let raw_2x2 = fs::read("seeds/v7_ironwood/raw_2x2").expect("read raw_2x2");
    let raw_sapling = fs::read("seeds/v7_ironwood/raw_sapling").expect("read raw_sapling");
    let parsed_any = v7_ironwood::parses_pq_shielded(&raw_2x2[1..])
        || v7_ironwood::parses_pq_shielded(&raw_sapling[1..])
        || v7_ironwood::parses_pq_shielded(SAPLING_PQ);
    assert!(
        parsed_any,
        "expected at least one signed fixture to parse as pq_shielded"
    );

    // Raw edge cases: empty, truncated header, max CompactSize, mutation mode.
    for case in [
        &[][..],
        &[0],
        &[0, 7, 0, 0, 0x80],
        &[0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
        &[1],
        &[3, 0, 0, 0, 0xff],
        &[5, 2, 0x40],
        &[7, 4, 0, 1],
    ] {
        v7_envelope::run(case);
        v7_ironwood::run(case);
    }
}
