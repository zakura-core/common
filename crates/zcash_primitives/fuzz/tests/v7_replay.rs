//! Smoke and replay tests for the `v7_envelope` and `v7_ironwood` fuzz targets.

use std::fs;
use zakura_primitives_fuzz::targets::{v7_envelope, v7_ironwood};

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
