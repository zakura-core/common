//! The harness outside libFuzzer.
//!
//! ```text
//! pq_fuzz_tool replay <target> <file or directory>...   run saved inputs
//! pq_fuzz_tool random <target> <cases> [seed]           run pseudo-random inputs
//! pq_fuzz_tool corpus <directory>                       write the seed corpus
//! ```
//!
//! `<target>` is `pq_script`, `pq_spend`, `pq_address` or `pq_wallet`.

use std::path::{Path, PathBuf};
use std::time::Instant;

use zakura_primitives_fuzz::targets;

type RunCase = fn(&[u8]);

fn target(name: &str) -> (RunCase, &'static zakura_primitives_fuzz::soak::Stats) {
    match name {
        "pq_script" => (targets::script::run, &targets::script::STATS),
        "pq_spend" => (targets::spend::run, &targets::spend::STATS),
        "pq_address" => (targets::address::run, &targets::address::STATS),
        "pq_wallet" => (targets::wallet::run, &targets::wallet::STATS),
        _ => {
            eprintln!("unknown target {name}");
            std::process::exit(2)
        }
    }
}

fn files(path: &Path) -> Vec<PathBuf> {
    if path.is_dir() {
        let mut out: Vec<_> = std::fs::read_dir(path)
            .expect("readable directory")
            .map(|e| e.expect("directory entry").path())
            .collect();
        out.sort();
        out
    } else {
        vec![path.to_path_buf()]
    }
}

/// A small deterministic generator, so `random` needs no dependency.
fn splitmix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("replay") if args.len() >= 4 => {
            let (run, stats) = target(&args[2]);
            stats.start(false);
            let mut completed = std::collections::BTreeMap::new();
            let mut count = 0;
            let start = Instant::now();
            for path in args[3..].iter().flat_map(|p| files(Path::new(p))) {
                let bytes = std::fs::read(&path).expect("readable input");
                if args[2] == "pq_wallet" {
                    if let Some(route) = targets::wallet::replay(&bytes) {
                        *completed.entry(route).or_insert(0usize) += 1;
                    }
                } else {
                    run(&bytes);
                }
                count += 1;
            }
            for (route, n) in completed {
                println!("completed {route} {n}");
            }
            println!("{count} inputs passed in {:.1?}", start.elapsed());
            println!("{:?}", stats.snapshot());
        }
        Some("random") if args.len() >= 4 => {
            let (run, stats) = target(&args[2]);
            stats.start(false);
            let cases: u64 = args[3].parse().expect("a number of cases");
            let mut state: u64 = args.get(4).map_or(1, |s| s.parse().expect("a seed"));
            let start = Instant::now();
            for _ in 0..cases {
                let len = (splitmix(&mut state) % 600) as usize;
                let data: Vec<u8> = (0..len).map(|_| splitmix(&mut state) as u8).collect();
                run(&data);
            }
            let secs = start.elapsed().as_secs_f64();
            println!(
                "{cases} cases passed in {secs:.1} s ({:.0}/s)",
                cases as f64 / secs
            );
            println!("{:?}", stats.snapshot());
        }
        Some("corpus") if args.len() == 3 => {
            let dir = Path::new(&args[2]);
            for (target, seeds) in zakura_primitives_fuzz::corpus::seeds() {
                let out = dir.join(target);
                std::fs::create_dir_all(&out).expect("writable corpus directory");
                for (name, bytes) in seeds {
                    std::fs::write(out.join(name), bytes).expect("writable seed");
                }
            }
        }
        _ => {
            eprintln!(
                "usage: pq_fuzz_tool replay <target> <path>... | random <target> <cases> [seed] | corpus <dir>"
            );
            std::process::exit(2);
        }
    }
}
