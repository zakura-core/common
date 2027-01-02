#!/usr/bin/env python3
"""Post the payment timings of one workflow run to Slack.

Reads the samples.json that `payment_timings.py` wrote for each build and machine, and the
GitHub event that started the run. Posts one message to the incoming webhook in SLACK_WEBHOOK,
which decides the channel. The message shows the result, the times on 4 threads and how long a
full block takes to verify. The full tables of each setup, a build on a machine, are in a box
that the reader can open.
"""
import argparse
import json
import os
import urllib.error
import urllib.request
from pathlib import Path

from payment_timings import (BUILD_NOISE, OPERATIONS, ROUNDS, SIZES, THREADS,
                             TOGETHER_PAYMENTS, block_times, describe_payments, measure_change,
                             summarize)

# What readers call the machines and builds of the workflow.
MACHINES = {"ice-lake": "Ice Lake", "skylake": "Skylake", "zen5": "Zen 5"}
BUILDS = {"shipped": "default build", "tuned": "all speedups"}
SETUPS = len(MACHINES) * len(BUILDS)
# The times on this many threads are always visible.
SHOWN_THREADS = 4

EXPLANATION = f"""\
• *Skylake* is an older, slower server (Intel, 2017), and *Zen 5* a newer, faster one (AMD, \
2024). *Ice Lake* is between them (Intel, 2021). The timings use 4 vCPUs of each.
• *Default build* is what a node or a wallet gets from a plain release build. *All speedups* \
adds the optional faster code and the newer instructions of the CPU.
• A *2x2* payment spends 2 notes and creates 2, and a *5x5* payment 5 and 5. The sender \
*proves* a payment, and every node *verifies* it.
• A *full block* has as many payments as fit in 2 MB or 4 MB, counting only their proofs. Its \
other data leaves room for fewer. Its time is calculated from that of {TOGETHER_PAYMENTS} payments \
verified at once.
• Times are medians. A *change* is the average of {ROUNDS} comparisons, each of the old and the \
new program run one after the other. Its ± is a 99.9% margin.
• *Same* means that the change is within its margin or at most {BUILD_NOISE:.0%}, by which two \
builds of the same code can differ."""


def escape(text):
    """Escape the characters that Slack reserves, so that a title can't add a link or a mention."""
    return text.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def describe_trigger(event, repository_url):
    """What was timed: a pull request, a commit on main, or a revision that someone chose."""
    if "pull_request" in event:
        pull = event["pull_request"]
        return f'<{pull["html_url"]}|#{pull["number"]}> {escape(pull["title"])}'
    if event.get("head_commit"):
        commit = event["head_commit"]
        title = escape(commit["message"].splitlines()[0])
        return f'<{repository_url}/commit/{commit["id"]}|{commit["id"][:9]}> on main: {title}'
    return f'started by hand on {escape(event.get("ref", "an unknown revision"))}'


def name_setup(setup):
    machine, build = setup["machine"], setup["build"]
    return f"{MACHINES.get(machine, machine)} · {BUILDS.get(build, build)}"


def real_changes(summary):
    """The changes that are more than noise, or None without an older revision."""
    if any("before" not in builds for builds in summary.values()):
        return None
    changes = [measure_change(builds["before"], builds["after"]) for builds in summary.values()]
    return [change for change, _margin, real in changes if real]


def describe_changes(changes, measurements):
    """The result of one setup, for the title of its box."""
    if changes is None:
        return "no older revision to compare with"
    if not changes:
        return "no change"
    faster = sum(change < 0 for change in changes)
    if 0 < faster < len(changes):
        return f"{faster} of {measurements} faster, {len(changes) - faster} slower"
    sizes = sorted(abs(change) for change in changes)
    low, high = f"{sizes[0]:.1%}", f"{sizes[-1]:.1%}"
    size = high if low == high else f"{low[:-1]}–{high}"
    part = "" if len(changes) == measurements else f"{len(changes)} of {measurements} measurements "
    return f"{part}{size} {'faster' if faster else 'slower'}"


def verdict(results):
    """The result of all setups, for the headline. Takes the real changes of each."""
    compared = [changes for changes in results if changes is not None]
    if not compared:
        return "nothing to compare with"
    slower = sum(any(change > 0 for change in changes) for changes in compared)
    faster = sum(any(change < 0 for change in changes) for changes in compared)
    parts = [f"{word} on {count}" for word, count in (("slower", slower), ("faster", faster))
             if count]
    return f"{', '.join(parts)} of {len(compared)} setups" if parts else "no change"


def milliseconds(ms):
    return f"{ms:,.0f} ms" if ms >= 100 else f"{ms:.1f} ms"


def seconds(ms):
    return f"{ms / 1000:.2f} s"


def table(rows, numbers):
    """A Slack table. The last `numbers` columns are aligned to the right."""
    left = len(rows[0]) - numbers
    return dict(type="table",
                column_settings=[dict(align="right" if column >= left else "left")
                                 for column in range(len(rows[0]))],
                rows=[[dict(type="raw_text", text=cell) for cell in row] for row in rows])


def shown_cell(builds, show):
    """The time and its change, in short. `show` formats a time."""
    time = show(builds["after"]["ms"])
    if "before" not in builds:
        return time
    change, _margin, real = measure_change(builds["before"], builds["after"])
    return time + (f", {change:+.1%}" if real else ", same")


def full_cells(builds, show):
    """The time before, the time after, and the change with its margin."""
    after = show(builds["after"]["ms"])
    if "before" not in builds:
        return ["-", after, "-"]
    change, margin, real = measure_change(builds["before"], builds["after"])
    text = f"{change:+.1%} ± {margin:.1%}"
    return [show(builds["before"]["ms"]), after, text if real else f"same ({text})"]


def name_block(size, notes):
    return f"{size // 1_000_000} MB, {notes}x{notes}"


def shown_payments(reports, summaries):
    rows = [["Setup"] + [f"{notes}x{notes} {operation}"
                         for notes in SIZES for operation in OPERATIONS]]
    for report, summary in zip(reports, summaries):
        rows.append([name_setup(report["setup"])] + [
            shown_cell(summary[notes, operation, SHOWN_THREADS], milliseconds)
            for notes in SIZES for operation in OPERATIONS])
    return table(rows, numbers=4)


def shown_blocks(reports, blocks):
    rows = [["Setup"] + [name_block(*block) for block in blocks[0]]]
    for report, times in zip(reports, blocks):
        rows.append([name_setup(report["setup"])]
                    + [shown_cell(builds, seconds) for builds in times.values()])
    return table(rows, numbers=len(blocks[0]))


def all_payments(summary):
    rows = [["Payment", "Threads", "Before", "After", "Change"]]
    rows += [[f"{notes}x{notes} {operation}", str(threads)]
             + full_cells(summary[notes, operation, threads], milliseconds)
             for notes in SIZES for operation in OPERATIONS for threads in THREADS]
    return table(rows, numbers=4)


def all_blocks(times):
    rows = [["Full block", "Payments", "Before", "After", "Change"]]
    rows += [[name_block(*block), describe_payments(builds)] + full_cells(builds, seconds)
             for block, builds in times.items()]
    return table(rows, numbers=4)


def section(text):
    return dict(type="section", text=dict(type="mrkdwn", text=text))


def closed_box(title, *blocks):
    return dict(type="container", title=dict(type="plain_text", text=title), width="wide",
                is_collapsible=True, default_collapsed=True, child_blocks=list(blocks))


def message(reports, trigger, run_url, failed):
    summaries = [summarize(report["samples"]) for report in reports]
    results = [real_changes(summary) for summary in summaries]
    headline = "Payment timings failed" if failed else f"Payment timings: {verdict(results)}"

    about = [trigger]
    compared = next((report["setup"] for report in reports if report["setup"]["before"]), None)
    links = [f'`{compared["after"]}` compared with `{compared["before"]}`'] if compared else []
    about.append(" · ".join(links + [f"<{run_url}|Open run>"]))
    if len(reports) < SETUPS:
        about.append(f"{len(reports)} of {SETUPS} setups finished. The run says why.")

    icon = ":red_circle:" if failed else ":stopwatch:"
    blocks = [dict(type="header", text=dict(type="plain_text", text=f"{icon} {headline}")),
              section("\n".join(about))]
    if reports:
        block_reports = [block_times(report["samples"], summary)
                         for report, summary in zip(reports, summaries)]
        blocks += [section(f"*Payments on {SHOWN_THREADS} threads*"),
                   shown_payments(reports, summaries),
                   section(f"*Verifying a full block on {max(THREADS)} threads (calculated)*"),
                   shown_blocks(reports, block_reports)]
        for report, summary, times, changes in zip(reports, summaries, block_reports, results):
            machine = report["machine"]
            cpu = f'{escape(machine["cpu"])}, {machine["cpus"]} vCPUs'
            blocks.append(closed_box(
                f'{name_setup(report["setup"])}: {describe_changes(changes, len(summary))}',
                dict(type="context", elements=[dict(type="mrkdwn", text=cpu)]),
                all_payments(summary), all_blocks(times)))
        blocks.append(closed_box("What do these mean?", section(EXPLANATION)))
    # Slack shows the text in notifications.
    return dict(text=f"{headline}. {trigger}", blocks=blocks)


def post(webhook, body):
    request = urllib.request.Request(webhook, data=json.dumps(body).encode(),
                                     headers={"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(request, timeout=10) as response:
            answer = response.read().decode().strip()
    except urllib.error.HTTPError as error:
        answer = error.read().decode().strip()
    if answer != "ok":
        raise SystemExit(f"Slack did not accept the message: {answer}")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("timings", type=Path, help="directory with the samples of the builds")
    parser.add_argument("--event", type=Path, required=True, help="JSON of the GitHub event")
    parser.add_argument("--repository-url", required=True)
    parser.add_argument("--run-url", required=True)
    parser.add_argument("--failed", action="store_true", help="say that the run failed")
    parser.add_argument("--dry-run", action="store_true", help="print the message only")
    args = parser.parse_args(argv)

    # By name, which puts the Ice Lake first. Its times matter most.
    reports = [json.loads(path.read_text()) for path in sorted(args.timings.rglob("samples.json"))]
    trigger = describe_trigger(json.loads(args.event.read_text()), args.repository_url)
    body = message(reports, trigger, args.run_url, args.failed)
    print(json.dumps(body, indent=1, ensure_ascii=False))
    if not args.dry_run:
        post(os.environ["SLACK_WEBHOOK"], body)


if __name__ == "__main__":
    main()
