#!/usr/bin/env python3
"""Check positive rank certificates on salted synthetic fixed-layout BEEP tapes."""

import argparse
from pathlib import Path
import subprocess
import tempfile


REVISION = "c30370ef207b6ea90dc28b92373c050d792b5705"
HERE = Path(__file__).resolve().parent


def insert(source, before, extra):
    if source.count(before) != 1:
        raise ValueError(f"expected exactly one instrumentation site for {before!r}")
    return source.replace(before, extra + before, 1)


def instrument(checkout):
    path = checkout / "crates/hinoki/src/pcs/beep/mod.rs"
    source = path.read_text()
    source = insert(source, "#[cfg(test)]\nmod tests {", '#[cfg(test)]\ninclude!("rank_certificate.rs");\n\n')
    source = insert(source, "    let (encoded_pins, _) = binding.values.as_chunks();", """
    #[cfg(test)]
    let mut rank_tape = if witness.is_some() && CHECK_FIXED_TAPE_RANK.with(|check| check.get()) {
        let mut tape = RankTape::default();
        for row in policy.binding_weights(root, &basis) {
            tape.record(&row, 0);
        }
        Some(tape)
    } else {
        None
    };
""")
    source = insert(source, "            // At zero the first fold would", """
            #[cfg(test)]
            if let Some(tape) = &mut rank_tape {
                let weights = dense.as_ref().unwrap();
                let mut constant = vec![F::ZERO; weights.len()];
                let mut quadratic = constant.clone();
                for (i, pair) in weights.as_chunks::<2>().0.iter().enumerate() {
                    constant[2 * i] = pair[0];
                    quadratic[2 * i] = pair[0] + pair[1];
                    quadratic[2 * i + 1] = quadratic[2 * i];
                }
                let depth = level * 4 + fold;
                tape.record(&constant, depth);
                tape.record(&quadratic, depth);
                for &z in &points {
                    let sample = if initial_fold {
                        interleaved_evaluation_weights(&basis, log, geometry.lanes_log - 1, z)
                    } else {
                        basis.at(log, z)
                    };
                    for side in 0..2 {
                        let mut row = vec![F::ZERO; weights.len()];
                        for (i, &weight) in sample.iter().enumerate() {
                            row[2 * i + side] = weight;
                        }
                        tape.record(&row, depth);
                    }
                }
                tape.challenge(x, points.len());
            }
""")
    source = insert(source, "            let pin_claims = transcript.fields(pin_points.len()", """
            #[cfg(test)]
            if let Some(tape) = &mut rank_tape {
                for row in &pins {
                    tape.record(row, 4);
                }
            }
""")
    source = insert(source, "        let width = params.lanes();", """
        #[cfg(test)]
        if let Some(tape) = &mut rank_tape {
            tape.queries(&basis, log, level, &indices);
        }
""")
    source = insert(source, "            return indices\n", """
            #[cfg(test)]
            if let Some(tape) = &rank_tape {
                tape.check();
            }
""")
    source = insert(source, '#[cfg(test)]\ninclude!("rank_certificate.rs");', """
#[cfg(test)]
std::thread_local! {
    static CHECK_FIXED_TAPE_RANK: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

""")
    source = insert(source, "    fn policies() -> [Policy; 3] {", """
    #[test]
    fn check_salted_fixed_tape_rank() {
        CHECK_FIXED_TAPE_RANK.with(|check| check.set(true));
        for (log, words) in [(16, 60_599), (17, 98_975), (16, 62_464)] {
            let policy = Policy::new(log, [6, 8], 18, 4, words, Some([14, 10])).unwrap();
            assert_eq!(policy.mask_layout().final_lanes, 256);
            assert!(policy.final_message_words() >= PREFIX_BLOCKS);
            let mut synthetic = Stream(words as u64);
            for sample in 1..=2 {
                eprintln!("synthetic BEEP opening: words={words} sample={sample}");
                let opening = Opening::new(policy.clone(), &mut synthetic);
                assert!(verify(&policy, opening.claim(), &opening.proof));
            }
        }
    }

""")
    path.write_text(source)
    (path.parent / "rank_certificate.rs").write_text((HERE / "fixed-tape-rank.rs").read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target-dir", type=Path, help="Reuse a Cargo build cache")
    parser.add_argument("--offline", action="store_true", help="Use cached Rust dependencies")
    args = parser.parse_args()
    command = ["cargo", "test", "--release", "--locked"]
    if args.target_dir:
        command += ["--target-dir", str(args.target_dir.resolve())]
    if args.offline:
        command += ["--offline"]
    command += ["-p", "zakura-hinoki", "--lib", "check_salted_fixed_tape_rank", "--", "--nocapture"]
    root = subprocess.check_output(
        ["git", "rev-parse", "--show-toplevel"], cwd=HERE, text=True
    ).strip()
    with tempfile.TemporaryDirectory(prefix="hinoki-rank-") as directory:
        checkout = Path(directory)
        with subprocess.Popen(["git", "archive", REVISION], cwd=root, stdout=subprocess.PIPE) as archive:
            subprocess.run(["tar", "-xf", "-"], cwd=checkout, stdin=archive.stdout, check=True)
            if archive.wait():
                raise RuntimeError(f"Could not export pinned fix {REVISION}")
        instrument(checkout)
        subprocess.run(command, cwd=checkout, check=True)


if __name__ == "__main__":
    main()
