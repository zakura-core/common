//! Counters per target, and, when `BONSAI_SOAK_DIR` is set, one `fuzz` row per minute in the
//! signature soak lab's format (`$BONSAI_SOAK_DIR/ledger/<producer>.jsonl`, see the lab's
//! `fuzz/soak/rows.md`). Coverage fields are null: the target cannot see libFuzzer's.

use std::io::Write;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

/// The checkpoints a spend case can reach, in the order the soak row lists them.
pub const SPEND_MILESTONES: [&str; 7] = [
    "cases",
    "both_accept",
    "both_reject",
    "digest_compared",
    "replay_checked",
    "signature_checks",
    "parse_rejected",
];

pub struct Stats {
    target: &'static str,
    milestones: [&'static str; 7],
    counters: [AtomicU64; 7],
    last: Mutex<Option<Instant>>,
    start: Mutex<Option<(Instant, f64)>>,
}

impl Stats {
    /// Counters for `target`, named by `milestones`; the first counts cases.
    pub const fn new(target: &'static str, milestones: [&'static str; 7]) -> Self {
        Self {
            target,
            milestones,
            counters: [const { AtomicU64::new(0) }; 7],
            last: Mutex::new(None),
            start: Mutex::new(None),
        }
    }

    /// The counters, by milestone name.
    pub fn snapshot(&self) -> Vec<(&'static str, u64)> {
        self.milestones
            .iter()
            .zip(&self.counters)
            .map(|(name, c)| (*name, c.load(Ordering::Relaxed)))
            .collect()
    }

    pub fn bump(&self, milestone: usize) {
        self.counters[milestone].fetch_add(1, Ordering::Relaxed);
    }

    /// Ends one case: writes a row if a minute has passed since the last one.
    pub fn case_done(&self) {
        self.bump(0);
        let Ok(dir) = std::env::var("BONSAI_SOAK_DIR") else {
            return;
        };
        let now = Instant::now();
        let mut last = self.last.lock().unwrap();
        let mut start = self.start.lock().unwrap();
        let (t0, _) = *start.get_or_insert((now, 0.0));
        if last.is_some_and(|l| now.duration_since(l).as_secs() < 60) {
            return;
        }
        *last = Some(now);
        let execs = self.counters[0].load(Ordering::Relaxed);
        let elapsed = now.duration_since(t0).as_secs_f64().max(1e-3);
        let milestones: Vec<String> = self
            .counters
            .iter()
            .map(|c| c.load(Ordering::Relaxed).to_string())
            .collect();
        let t = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0.0, |d| d.as_secs_f64());
        let host = std::env::var("BONSAI_SOAK_HOST").unwrap_or_else(|_| "a".into());
        let seed = crate::keys::seed();
        let control = crate::planted::name().map_or("null".into(), |n| format!("\"{n}\""));
        let row = format!(
            "{{\"v\":1,\"t\":{t:.3},\"host\":\"{host}\",\"producer\":\"common_pq\",\"kind\":\"fuzz\",\
             \"target\":\"{}\",\"workers\":1,\"execs\":{execs},\"exec_per_s\":{:.2},\"cov\":null,\
             \"ft\":null,\"corpus\":null,\"crashes\":0,\"restarts\":0,\"pool_seed\":[{seed}],\
             \"signer_seed\":[{seed}],\"milestones\":[{}],\"control\":{control}}}\n",
            self.target,
            execs as f64 / elapsed,
            milestones.join(","),
        );
        let dir = std::path::Path::new(&dir).join("ledger");
        if std::fs::create_dir_all(&dir).is_ok() {
            if let Ok(mut f) = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(dir.join("common_pq.jsonl"))
            {
                let _ = f.write_all(row.as_bytes());
            }
        }
    }
}
