//! Exercise the linked libFuzzer initializer and its real worker processes in fixed-input mode.

use std::{fs, path::Path, process::Command};

#[test]
fn linked_workers_share_counters_only_within_their_invocation() {
    let dir = tempfile::tempdir().unwrap();
    let seed = Path::new(env!("CARGO_MANIFEST_DIR")).join("seeds/pq_wallet/p0-i0-a0f");
    for _ in 0..2 {
        let output = Command::new(env!("CARGO_BIN_EXE_pq_wallet"))
            .args(["-jobs=2", "-workers=2", "-runs=1"])
            .arg(&seed)
            .current_dir(dir.path())
            .env_remove("_ZAKURA_COMMON_PQ_SOAK_RUN")
            .env_remove("PQ_FUZZ_PLANT")
            .env("BONSAI_SOAK_DIR", dir.path())
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let states: Vec<_> = fs::read_dir(dir.path().join("ledger"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|ext| ext == "state"))
        .collect();
    assert_eq!(states.len(), 2);
    for path in states {
        let state = fs::read_to_string(path).unwrap();
        let mut lines = state.lines();
        let totals = lines.next().unwrap();
        assert_eq!(
            totals.split_whitespace().nth(4),
            Some("2"),
            "one fixed case per worker"
        );
        assert_eq!(
            lines.next().unwrap().split_whitespace().count(),
            2,
            "distinct workers"
        );
    }
}
