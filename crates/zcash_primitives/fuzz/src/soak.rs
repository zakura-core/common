//! Counters per target, and, when `BONSAI_SOAK_DIR` is set, one `fuzz` row per target per
//! minute in the signature soak lab's format (`$BONSAI_SOAK_DIR/ledger/common_pq.jsonl`, see
//! the lab's `fuzz/soak/rows.md`). Coverage fields are null: the target cannot see
//! libFuzzer's.
//!
//! libFuzzer's `-fork` and `-jobs` modes run a target in many short-lived processes, so the
//! totals a row reports live in a small state file beside the ledger
//! (`ledger/.common_pq.<target>.state`). Each process adds its counts to it every few
//! seconds and when a case panics, under a lock file, and whichever process finds a minute
//! has passed since the last row writes the next one. `workers` counts the processes that
//! reported in the last minute.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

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

/// How often a process adds its counts to the shared totals.
const FLUSH_EVERY: Duration = Duration::from_secs(3);

pub struct Stats {
    target: &'static str,
    milestones: [&'static str; 7],
    counters: [AtomicU64; 7],
    /// The counts already added to the shared totals.
    flushed: Mutex<[u64; 7]>,
    last_flush: Mutex<Option<Instant>>,
    hook: std::sync::Once,
}

/// The totals of one target across every process, as the state file holds them.
#[derive(Default)]
struct Totals {
    start: f64,
    last_row: f64,
    execs_at_last_row: u64,
    crashes: u64,
    counters: [u64; 7],
    /// Process id and when it last reported.
    workers: Vec<(u32, f64)>,
}

impl Totals {
    fn parse(text: &str) -> Option<Totals> {
        let mut lines = text.lines();
        let nums: Vec<f64> = lines
            .next()?
            .split_whitespace()
            .map(|w| w.parse().ok())
            .collect::<Option<_>>()?;
        if nums.len() != 11 {
            return None;
        }
        let mut counters = [0; 7];
        for (c, n) in counters.iter_mut().zip(&nums[4..]) {
            *c = *n as u64;
        }
        let workers = lines
            .next()
            .unwrap_or("")
            .split_whitespace()
            .filter_map(|w| {
                let (pid, at) = w.split_once(':')?;
                Some((pid.parse().ok()?, at.parse().ok()?))
            })
            .collect();
        Some(Totals {
            start: nums[0],
            last_row: nums[1],
            execs_at_last_row: nums[2] as u64,
            crashes: nums[3] as u64,
            counters,
            workers,
        })
    }

    fn render(&self) -> String {
        let counters: Vec<String> = self.counters.iter().map(u64::to_string).collect();
        let workers: Vec<String> = self
            .workers
            .iter()
            .map(|(pid, at)| format!("{pid}:{at:.3}"))
            .collect();
        format!(
            "{:.3} {:.3} {} {} {}\n{}\n",
            self.start,
            self.last_row,
            self.execs_at_last_row,
            self.crashes,
            counters.join(" "),
            workers.join(" ")
        )
    }
}

fn now_secs() -> f64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0.0, |d| d.as_secs_f64())
}

/// Holds `path` as a lock file while it exists. A lock older than ten seconds belongs to a
/// process that died holding it.
struct Lock(PathBuf);

impl Lock {
    fn take(path: PathBuf) -> Option<Lock> {
        for _ in 0..200 {
            match std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path)
            {
                Ok(_) => return Some(Lock(path)),
                Err(_) => {
                    let stale = std::fs::metadata(&path)
                        .and_then(|m| m.modified())
                        .is_ok_and(|t| t.elapsed().is_ok_and(|e| e.as_secs() >= 10));
                    if stale {
                        let _ = std::fs::remove_file(&path);
                    } else {
                        std::thread::sleep(Duration::from_millis(1));
                    }
                }
            }
        }
        None
    }
}

impl Drop for Lock {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

impl Stats {
    /// Counters for `target`, named by `milestones`; the first counts cases.
    pub const fn new(target: &'static str, milestones: [&'static str; 7]) -> Self {
        Self {
            target,
            milestones,
            counters: [const { AtomicU64::new(0) }; 7],
            flushed: Mutex::new([0; 7]),
            last_flush: Mutex::new(None),
            hook: std::sync::Once::new(),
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

    /// Ends one case: adds this process's counts to the shared totals every few seconds,
    /// and writes a row when a minute has passed since the last one.
    pub fn case_done(&'static self) {
        self.bump(0);
        let Ok(dir) = std::env::var("BONSAI_SOAK_DIR") else {
            return;
        };
        self.hook.call_once(|| {
            // A failed case aborts the process: count the crash on the way out.
            let previous = std::panic::take_hook();
            std::panic::set_hook(Box::new(move |info| {
                self.flush(Path::new(&dir), true);
                previous(info);
            }));
        });
        let now = Instant::now();
        {
            let mut last = self.last_flush.lock().unwrap();
            match *last {
                // The counts of a process's last few seconds go unreported unless it panics:
                // libFuzzer exits without running destructors.
                Some(l) if now.duration_since(l) < FLUSH_EVERY => return,
                _ => *last = Some(now),
            }
        }
        if let Ok(dir) = std::env::var("BONSAI_SOAK_DIR") {
            self.flush(Path::new(&dir), false);
        }
    }

    /// Adds this process's unreported counts, and a crash if `crashed`, to the shared totals,
    /// and writes a row if a minute has passed since the last one.
    fn flush(&self, dir: &Path, crashed: bool) {
        let dir = dir.join("ledger");
        if std::fs::create_dir_all(&dir).is_err() {
            return;
        }
        let state = dir.join(format!(".common_pq.{}.state", self.target));
        let Some(_lock) = Lock::take(dir.join(format!(".common_pq.{}.lock", self.target))) else {
            return;
        };
        let now = now_secs();
        let mut totals = std::fs::read_to_string(&state)
            .ok()
            .and_then(|t| Totals::parse(&t))
            .unwrap_or_else(|| Totals {
                start: now,
                last_row: now,
                ..Totals::default()
            });
        let Ok(mut flushed) = self.flushed.try_lock() else {
            return;
        };
        for (i, c) in self.counters.iter().enumerate() {
            let value = c.load(Ordering::Relaxed);
            totals.counters[i] += value - flushed[i];
            flushed[i] = value;
        }
        totals.crashes += u64::from(crashed);
        let pid = std::process::id();
        totals
            .workers
            .retain(|(p, at)| *p != pid && now - at < 60.0);
        totals.workers.push((pid, now));

        if now - totals.last_row >= 60.0 || crashed {
            let execs = totals.counters[0];
            let rate =
                (execs - totals.execs_at_last_row) as f64 / (now - totals.last_row).max(1e-3);
            let host = std::env::var("BONSAI_SOAK_HOST").unwrap_or_else(|_| "a".into());
            let seed = crate::keys::seed();
            let control = crate::planted::name().map_or("null".into(), |n| format!("\"{n}\""));
            let milestones: Vec<String> = totals.counters.iter().map(u64::to_string).collect();
            let row = format!(
                "{{\"v\":1,\"t\":{now:.3},\"host\":\"{host}\",\"producer\":\"common_pq\",\"kind\":\"fuzz\",\
                 \"target\":\"{}\",\"workers\":{},\"execs\":{execs},\"exec_per_s\":{rate:.2},\"cov\":null,\
                 \"ft\":null,\"corpus\":null,\"crashes\":{},\"restarts\":0,\"pool_seed\":[{seed}],\
                 \"signer_seed\":[{seed}],\"milestones\":[{}],\"control\":{control}}}\n",
                self.target,
                totals.workers.len(),
                totals.crashes,
                milestones.join(","),
            );
            if let Ok(mut f) = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(dir.join("common_pq.jsonl"))
            {
                let _ = f.write_all(row.as_bytes());
            }
            totals.last_row = now;
            totals.execs_at_last_row = execs;
        }
        let tmp = dir.join(format!(".common_pq.{}.state.{pid}", self.target));
        if std::fs::write(&tmp, totals.render()).is_ok() {
            let _ = std::fs::rename(&tmp, &state);
        }
    }
}
