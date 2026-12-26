"""Collect Criterion samples and independent heap observations for PQ transparent."""
import json
import os
import platform
import statistics
import subprocess
import time
from pathlib import Path

COMPONENTS = ("all", "builder", "signing", "pczt", "verification", "digest",
              "script", "serialization", "payment")

PAYMENT_OPERATIONS = (
    "builder_inputs", "builder_fee", "script_build", "script_authenticate",
    "script_commitment", "digest_prepare", "digest_input", "pczt_build",
    "pczt_signer", "pczt_finalize", "pczt_extract", "serialization_encode",
    "serialization_decode", "serialization_txid", "serialization_auth",
    "verification_prepare", "verification_input", "verification_all",
    "verification_total", "payment_complete",
)
EXTERNAL_OPERATIONS = ("builder_unsigned", "builder_requests", "signing_batch",
                       "signing_apply", "signing_finish")
KEY_OPERATIONS = ("signing_setup", "signing_public", "signing_sign", "signing_verify")


def expected_measurements(cases, component):
    """Check coverage independently of what the two Rust executables recorded."""
    operations = {"regular": KEY_OPERATIONS, "custody": KEY_OPERATIONS}
    for case, info in cases.items():
        if info["oversized"]:
            continue
        threshold = case.startswith(("two-of-three-", "three-of-five-"))
        extra = ("pczt_combine",) if threshold else EXTERNAL_OPERATIONS
        operations[case] = PAYMENT_OPERATIONS + extra
    return {f"{case}-{op}" for case, names in operations.items() for op in names
            if component == "all" or op.startswith(component + "_")}


def load_rows(path):
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    samples = {r["id"]: r for r in rows if "id" in r}
    cases = {r["case"]: r for r in rows if "id" not in r}
    if not samples or not cases or len(rows) != len(samples) + len(cases):
        raise ValueError(f"missing or duplicate measurements in {path}")
    for name, row in samples.items():
        if name != f"{row['case']}-{row['operation']}":
            raise ValueError(f"inconsistent measurement id {name} in {path}")
    return cases, samples


def expected_cases(profile):
    sizes = {"payment": [1], "same": [2, 5, 10, 25, 40],
             "distinct": [2, 5, 10, 25, 40], "mixed": [1, 2, 5],
             "two-of-three": [1, 2, 5, 10], "three-of-five": [1, 2, 5]}
    smoke = profile == "smoke"
    expected = {f"{label}-{count}-individual" for label, counts in sizes.items()
                for count in (counts[:1] if smoke else counts)}
    sizes["sweep"] = [50, 100, 500, 1000, 2500, 5000, 7250]
    for label in ("same", "two-of-three", "three-of-five", "sweep"):
        counts = [n for n in sizes[label] if n >= 2]
        expected.update(f"{label}-{n}-shared" for n in (counts[:1] if smoke else counts))
    if smoke:
        expected.update({"two-of-three-2-individual", "three-of-five-2-individual"})
    return expected


def report(directory):
    meta = json.loads((directory / "metadata.json").read_text())
    cases, heap = load_rows(directory / "heap.jsonl")
    expected = expected_cases(meta["profile"])
    if cases.keys() != expected:
        raise ValueError(f"incomplete workload matrix: {expected ^ cases.keys()}")
    measurements = expected_measurements(cases, meta["component"])
    if heap.keys() != measurements:
        raise ValueError(f"unexpected or missing measurements: {measurements ^ heap.keys()}")
    results = {}
    for trial in range(meta["trials"]):
        folder = directory / str(trial)
        workloads, times = load_rows(folder / "timing.jsonl")
        if workloads != cases or times.keys() != heap.keys():
            raise ValueError(f"timing and heap runs disagree in {folder}")
        for name, row in times.items():
            row.update(heap[name]["memory"])
            metric = results.setdefault(name, dict(row, medians_ns=[]))
            if meta["profile"] == "full":
                raw = json.loads((folder / name / "new/sample.json").read_text())
                ns = [t / n for t, n in zip(raw["times"], raw["iters"], strict=True)]
                if len(ns) < 10 or min(ns) <= 0:
                    raise ValueError(f"incomplete measurement for {name}")
                metric["medians_ns"].append(statistics.median(ns))
    lines = ["# PQ transparent measurements", "", f'{meta["revision"]} on {meta["cpu"]} ({meta["os"]})',
             "", "Times are medians of trial medians. Spread is the range divided by the median.",
             "Smoke runs only check execution. Peak heap is additional live memory above setup.",
             "Fees use Common's local rate of 5,000 zatoshis per action. "
             "ZIP 2009 reduces the conventional rate to 1,000 zatoshis per action at activation.",
             "Mixed payments sign the legacy input but only verify PQ inputs.", "",
             "| Case | Bytes | PQ signatures | Actions | Fee (zats) | Output (zats) | Relay budget |",
             "|---|---:|---:|---:|---:|---:|---|"]
    for name, row in cases.items():
        status = "oversized" if row["oversized"] else "fits"
        lines.append(f'| {name} | {row["bytes"]} | {row["signatures"]} | {row["actions"]} | '
                     f'{row["fee"]} | {row["output"]} | {status} |')
    lines.extend(["", "| Operation | µs | Spread | Ops/s | Allocations | Allocated B | Peak B |",
                  "|---|---:|---:|---:|---:|---:|---:|"])
    for name, row in results.items():
        times = row["medians_ns"]
        summary = "— | — | —"
        if times:
            median = statistics.median(times)
            spread = (max(times) - min(times)) / median
            row.update(median_ns=median, spread=spread, noisy=spread > 0.10, per_second=1e9 / median)
            summary = f"{median / 1000:.3f} | {spread:.1%}{' noisy' if row['noisy'] else ''} | {1e9 / median:.2f}"
        lines.append(f'| {name} | {summary} | {row["allocations"]} | {row["allocated_bytes"]} | {row["peak_extra_bytes"]} |')
    (directory / "report.md").write_text("\n".join(lines) + "\n")
    (directory / "summary.json").write_text(json.dumps(dict(metadata=meta, cases=cases, results=results), indent=2))
    print(f"{len(results)} operations across {len(cases)} cases in {directory}", flush=True)


def collect(args, root, cargo, run):
    def output(*command):
        return subprocess.check_output(command, cwd=root, text=True).strip()

    directory = root / "target/pq-eval" / str(time.time_ns())
    directory.mkdir(parents=True)
    cpu = platform.processor() or platform.machine()
    if platform.system() == "Darwin":
        cpu = output("sysctl", "-n", "machdep.cpu.brand_string")
    trials = 3 if args.profile == "full" else 1
    meta = dict(profile=args.profile, component=args.component, trials=trials, cpu=cpu,
                os=platform.platform(), arch=platform.machine(), threads=1,
                rustc=output("rustc", "-Vv"), cargo=cargo, rustflags=os.getenv("RUSTFLAGS", ""),
                revision=output("git", "rev-parse", "HEAD"),
                dirty=bool(output("git", "status", "--porcelain")))
    (directory / "metadata.json").write_text(json.dumps(meta, indent=2))
    print(f"Writing to {directory}", flush=True)
    env = dict(os.environ, RAYON_NUM_THREADS="1", PQ_COMPONENT=args.component, PQ_PROFILE=args.profile)
    command = ["cargo", "bench", *cargo]
    run([*command, "--bench", "pq", "--bench", "pq_heap", "--no-run"], env=env)
    run([*command, "--bench", "pq_heap"], env=dict(env, PQ_ROWS=str(directory / "heap.jsonl")))
    for trial in range(trials):
        folder = directory / str(trial)
        folder.mkdir()
        run([*command, "--bench", "pq"], env=dict(env, CRITERION_HOME=str(folder),
                                                PQ_ROWS=str(folder / "timing.jsonl")))
    report(directory)
