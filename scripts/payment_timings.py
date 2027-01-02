#!/usr/bin/env python3
"""Compare the proving and verification times of real payments between two builds.

Takes the built `ironwood_payment_timings` test of two revisions
(crates/orchard/tests/ironwood_payment_timings.rs), runs them in turns on this machine, and
writes two files to the output directory:

- samples.json: every sample, with the machine it ran on
- report.md: the medians and their change, for a person to read

Without `--before`, it reports the times of one build.
"""
import argparse
import json
import os
import platform
import statistics
import subprocess
import tempfile
from collections import defaultdict
from functools import partial
from pathlib import Path

MARKER = "payment-timing "
SIZES = (2, 5)
OPERATIONS = ("prove", "verify")
THREADS = (1, 4)
# Runs with more than one thread also verify this many payments at once, as a node does with those
# of a block. The time of a block is calculated from it, since a block would take much longer to
# time. Threads that share a core slow each other down, so the time of one payment doesn't tell.
TOGETHER = "verify-together"
TOGETHER_PAYMENTS = 8
# Bytes of proofs in a block.
BLOCKS = (2_000_000, 4_000_000)
# Two runs of the same program can differ by 5%, and the samples within a run by much less. So
# the number of rounds sets the precision, and each run takes few samples. When a run is slow,
# take fewer samples (`--proofs`) rather than fewer rounds.
ROUNDS = 10
# Student's t for a two-sided 99.9% interval with ROUNDS - 1 degrees of freedom. A CI run compares
# about 50 pairs of times, so with a 99% interval, chance alone would often show a change.
T_999 = 4.781
# Two builds of the same code can differ by almost 1% in every round, since the compiler lays
# them out differently. More rounds don't remove that.
BUILD_NOISE = 0.01


def parse_samples(output, threads):
    """The samples that one run printed. Fails unless it measured every payment."""
    # The test runner can print the name of the test on the line of the first sample.
    samples = [json.loads(line.split(MARKER, 1)[1])
               for line in output.splitlines() if MARKER in line]
    measured = {(sample["notes"], sample["operation"]) for sample in samples}
    operations = OPERATIONS + ((TOGETHER,) if threads > 1 else ())
    expected = {(notes, operation) for notes in SIZES for operation in operations}
    if measured != expected:
        raise ValueError(f"expected samples of {sorted(expected)}, got {sorted(measured)}")
    return samples


def run_build(executable, threads, proofs):
    command = [executable, "--ignored", "--nocapture", "--exact", "ironwood_payment_timings"]
    env = dict(os.environ, RAYON_NUM_THREADS=str(threads), PAYMENT_TIMING_PROOFS=str(proofs))
    result = subprocess.run(command, env=env, stdout=subprocess.PIPE, text=True)
    if result.returncode != 0:
        print(result.stdout, flush=True)
        raise SystemExit(f"{executable} failed with status {result.returncode}")
    return parse_samples(result.stdout, threads)


def place(executable, slot, size):
    """Write the program over the file `slot`, which keeps its memory, as it isn't truncated."""
    with open(os.open(slot, os.O_WRONLY | os.O_CREAT, 0o755), "wb") as file:
        file.write(Path(executable).read_bytes().ljust(size, b"\0"))


def collect(builds, run, directory):
    """Run each build once per round and thread count. Reverse the order in every other
    round, so that a machine that slows down over time doesn't favor one build.

    The speed of a program also depends on where its file is in memory: on a Zen 5, copies of
    one program differed by 8%, each in all of its runs. So the builds of a round run from the
    same file, one after the other, and each round has a new file."""
    size = max(Path(executable).stat().st_size for executable in builds.values())
    samples = []
    for threads in THREADS:
        for round_number in range(ROUNDS):
            order = list(builds.items())
            if round_number % 2:
                order.reverse()
            slot = Path(directory) / f"{threads}-{round_number}"
            for name, executable in order:
                place(executable, slot, size)
                print(f"{threads} thread(s), round {round_number + 1}: {name}", flush=True)
                samples.extend(dict(sample, build=name, threads=threads, round=round_number)
                               for sample in run(slot, threads))
    return samples


def summarize(samples):
    """For each measurement and build, the median of all samples and of each round."""
    times = defaultdict(lambda: defaultdict(list))
    for sample in samples:
        measurement = (sample["notes"], sample["operation"], sample["threads"])
        times[measurement, sample["build"]][sample["round"]].append(sample["ms"])
    summary = defaultdict(dict)
    for (measurement, build), rounds in times.items():
        if len(rounds) != ROUNDS or len({len(round_) for round_ in rounds.values()}) != 1:
            raise ValueError(f"uneven rounds for {measurement} of {build}")
        summary[measurement][build] = dict(
            ms=statistics.median(ms for round_ in rounds.values() for ms in round_),
            rounds=[statistics.median(rounds[number]) for number in sorted(rounds)])
    return dict(summary)


def measure_change(before, after):
    """The mean change over the rounds, its 99.9% margin, and whether it is more than noise. Each
    round compares two runs made one after the other, so that a slow spell of the machine
    affects both."""
    changes = [new / old - 1 for old, new in zip(before["rounds"], after["rounds"], strict=True)]
    change = statistics.mean(changes)
    margin = T_999 * statistics.stdev(changes) / len(changes) ** 0.5
    return change, margin, abs(change) > max(margin, BUILD_NOISE)


def describe_change(before, after):
    change, margin, real = measure_change(before, after)
    return f"{change:+.1%} ± {margin:.1%}" + ("" if real else " (noise)")


def block_times(samples, summary):
    """For each block size and payment, and for each build, how many payments fit and how long 4
    threads take to verify them. Has the form of a summary, to measure the change."""
    blocks = defaultdict(dict)
    for notes in SIZES:
        for build, together in summary[notes, TOGETHER, max(THREADS)].items():
            proof_bytes = statistics.mean(
                sample["bytes"] for sample in samples if sample["build"] == build
                and sample["notes"] == notes and sample["operation"] == "prove")
            for size in BLOCKS:
                payments = int(size // proof_bytes)
                scale = payments / TOGETHER_PAYMENTS
                blocks[size, notes][build] = dict(
                    payments=payments, ms=together["ms"] * scale,
                    rounds=[ms * scale for ms in together["rounds"]])
    return dict(sorted(blocks.items()))


def describe_payments(builds):
    counts = [str(builds[build]["payments"]) for build in ("before", "after") if build in builds]
    return " → ".join(dict.fromkeys(counts))


def proof_sizes(samples, build, notes):
    sizes = [sample["bytes"] for sample in samples
             if sample["build"] == build and sample["notes"] == notes]
    return f"{min(sizes):,}–{max(sizes):,}"


def render(samples, builds, title, machine):
    summary = summarize(samples)
    compared = "before" in builds
    lines = [f"## {title}", "", f'{machine["cpu"]}, {machine["cpus"]} vCPUs', ""]
    if compared:
        lines += ["| Payment | Operation | Threads | Before | After | Change |",
                  "| --- | --- | ---: | ---: | ---: | ---: |"]
    else:
        lines += ["| Payment | Operation | Threads | Time |", "| --- | --- | ---: | ---: |"]
    for notes in SIZES:
        for operation in OPERATIONS:
            for threads in THREADS:
                row = summary[notes, operation, threads]
                cells = [f"{notes}×{notes}", operation, str(threads)]
                cells += [f'{row[build]["ms"]:.2f} ms' for build in builds]
                if compared:
                    cells.append(describe_change(row["before"], row["after"]))
                lines.append("| " + " | ".join(cells) + " |")
    times = [f"Time, {build}" for build in builds] + (["Change"] if compared else [])
    lines += ["", "| Block, calculated | Payments | " + " | ".join(times) + " |",
              "| --- | ---: |" + " ---: |" * len(times)]
    for (size, notes), row in block_times(samples, summary).items():
        cells = [f"{size // 1_000_000} MB of {notes}×{notes}", describe_payments(row)]
        cells += [f'{row[build]["ms"] / 1000:.2f} s' for build in builds]
        if compared:
            cells.append(describe_change(row["before"], row["after"]))
        lines.append("| " + " | ".join(cells) + " |")
    lines += ["", "| Payment | " + " | ".join(f"Proof bytes, {build}" for build in builds) + " |",
              "| --- |" + " ---: |" * len(builds)]
    for notes in SIZES:
        sizes = " | ".join(proof_sizes(samples, build, notes) for build in builds)
        lines.append(f"| {notes}×{notes} | {sizes} |")
    lines += ["", f"Times are medians over {ROUNDS} runs. The change is the mean over pairs of "
              "runs, with a 99.9% margin. A change within the margin is marked as noise, and so is "
              "one of up to 1%, by which two builds of the same code can differ. Compare times "
              "of different tables only if they have the same CPU model.",
              "", "A block is verified on 4 threads, and its size counts only the proofs. Its time "
              f"is calculated from that of {TOGETHER_PAYMENTS} payments verified at once."]
    return "\n".join(lines) + "\n"


def describe_setup(setup):
    title = f'Payments, {setup["build"]} build on {setup["machine"]}, {setup["after"]}'
    return title + (f' against {setup["before"]}' if setup["before"] else "")


def cpu_model():
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.exists():
        for line in cpuinfo.read_text().splitlines():
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    return platform.processor() or platform.machine()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--before", help="timing test built from the older revision")
    parser.add_argument("--after", required=True, help="timing test built from the newer revision")
    parser.add_argument("--proofs", type=int, default=4,
                        help="timed proofs of each payment in each run (default 4)")
    parser.add_argument("--machine", required=True, help="name of this machine, for the reports")
    parser.add_argument("--build", required=True, help="name of the build type, for the reports")
    parser.add_argument("--after-commit", required=True, help="the newer revision")
    parser.add_argument("--before-commit", help="the older revision")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)

    builds = {"after": args.after}
    if args.before:
        builds = {"before": args.before, "after": args.after}
    setup = dict(machine=args.machine, build=args.build,
                 before=args.before_commit, after=args.after_commit)
    machine = dict(cpu=cpu_model(), cpus=os.cpu_count(), os=platform.platform())
    # On the disk rather than in /tmp, which some systems keep in another kind of memory.
    with tempfile.TemporaryDirectory(dir=".") as directory:
        samples = collect(builds, partial(run_build, proofs=args.proofs), directory)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "samples.json").write_text(
        json.dumps(dict(setup=setup, machine=machine, samples=samples), indent=1))
    report = render(samples, builds, describe_setup(setup), machine)
    (args.output / "report.md").write_text(report)
    print(report)


if __name__ == "__main__":
    main()
