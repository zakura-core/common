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
from collections import defaultdict
from pathlib import Path

MARKER = "payment-timing "
SIZES = (2, 5)
OPERATIONS = ("prove", "verify")
THREADS = (1, 4)
ROUNDS = 3


def parse_samples(output):
    """The samples that one run printed. Fails unless it measured every payment."""
    # The test runner can print the name of the test on the line of the first sample.
    samples = [json.loads(line.split(MARKER, 1)[1])
               for line in output.splitlines() if MARKER in line]
    measured = {(sample["notes"], sample["operation"]) for sample in samples}
    expected = {(notes, operation) for notes in SIZES for operation in OPERATIONS}
    if measured != expected:
        raise ValueError(f"expected samples of {sorted(expected)}, got {sorted(measured)}")
    return samples


def run_build(executable, threads):
    print(f"{threads} thread(s): {executable}", flush=True)
    command = [executable, "--ignored", "--nocapture", "--exact", "ironwood_payment_timings"]
    result = subprocess.run(command, env=dict(os.environ, RAYON_NUM_THREADS=str(threads)),
                            stdout=subprocess.PIPE, text=True)
    if result.returncode != 0:
        print(result.stdout, flush=True)
        raise SystemExit(f"{executable} failed with status {result.returncode}")
    return parse_samples(result.stdout)


def collect(builds, run=run_build):
    """Run each build once per round and thread count. Reverse the order in every other
    round, so that a machine that slows down over time doesn't favor one build."""
    samples = []
    for threads in THREADS:
        for round_number in range(ROUNDS):
            order = list(builds.items())
            if round_number % 2:
                order.reverse()
            for name, executable in order:
                samples.extend(dict(sample, build=name, threads=threads, round=round_number)
                               for sample in run(executable, threads))
    return samples


def summarize(samples):
    """The median and spread of each measurement, by build.

    The spread is the range of the medians of the rounds, divided by the median of all
    samples. It shows how much the machine alone moves a median.
    """
    times = defaultdict(lambda: defaultdict(list))
    for sample in samples:
        measurement = (sample["notes"], sample["operation"], sample["threads"])
        times[measurement, sample["build"]][sample["round"]].append(sample["ms"])
    summary = defaultdict(dict)
    for (measurement, build), rounds in times.items():
        if len(rounds) != ROUNDS or len({len(round_) for round_ in rounds.values()}) != 1:
            raise ValueError(f"uneven rounds for {measurement} of {build}")
        medians = [statistics.median(round_) for round_ in rounds.values()]
        median = statistics.median(ms for round_ in rounds.values() for ms in round_)
        summary[measurement][build] = dict(ms=median,
                                           spread=(max(medians) - min(medians)) / median)
    return dict(summary)


def describe_change(before, after):
    change = after["ms"] / before["ms"] - 1
    noise = max(before["spread"], after["spread"])
    return f"{change:+.1%}" + (" (noise)" if abs(change) <= noise else "")


def proof_sizes(samples, build, notes):
    sizes = [sample["bytes"] for sample in samples
             if sample["build"] == build and sample["notes"] == notes]
    return f"{min(sizes):,}–{max(sizes):,}"


def render(samples, builds, title, machine):
    summary = summarize(samples)
    compared = "before" in builds
    lines = [f"## {title}", "", f'{machine["cpu"]}, {machine["cpus"]} vCPUs', ""]
    if compared:
        lines += ["| Payment | Operation | Threads | Before | After | Change | Spread |",
                  "| --- | --- | ---: | ---: | ---: | ---: | ---: |"]
    else:
        lines += ["| Payment | Operation | Threads | Time | Spread |",
                  "| --- | --- | ---: | ---: | ---: |"]
    for notes in SIZES:
        for operation in OPERATIONS:
            for threads in THREADS:
                row = summary[notes, operation, threads]
                cells = [f"{notes}×{notes}", operation, str(threads)]
                cells += [f'{row[build]["ms"]:.2f} ms' for build in builds]
                if compared:
                    cells.append(describe_change(row["before"], row["after"]))
                cells.append(f'{max(row[build]["spread"] for build in builds):.1%}')
                lines.append("| " + " | ".join(cells) + " |")
    lines += ["", "| Payment | " + " | ".join(f"Proof bytes, {build}" for build in builds) + " |",
              "| --- |" + " ---: |" * len(builds)]
    for notes in SIZES:
        sizes = " | ".join(proof_sizes(samples, build, notes) for build in builds)
        lines.append(f"| {notes}×{notes} | {sizes} |")
    lines += ["", "Times are medians. The spread is the range of the medians of the rounds, "
              "divided by the median. A change within the spread is marked as noise. Compare "
              "times of different runs only if they have the same CPU model."]
    return "\n".join(lines) + "\n"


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
    parser.add_argument("--title", default="Payment timings")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)

    builds = {"after": args.after}
    if args.before:
        builds = {"before": args.before, "after": args.after}
    machine = dict(cpu=cpu_model(), cpus=os.cpu_count(), os=platform.platform())
    samples = collect(builds)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "samples.json").write_text(
        json.dumps(dict(title=args.title, machine=machine, samples=samples), indent=1))
    report = render(samples, builds, args.title, machine)
    (args.output / "report.md").write_text(report)
    print(report)


if __name__ == "__main__":
    main()
