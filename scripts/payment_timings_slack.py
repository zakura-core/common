#!/usr/bin/env python3
"""Post the payment timings of one workflow run to Slack.

Reads the samples.json that `payment_timings.py` wrote for each build and machine, and the
GitHub event that started the run. Posts one message, with a table for each, to the incoming
webhook in SLACK_WEBHOOK. The webhook decides the channel.
"""
import argparse
import json
import os
import urllib.request
from pathlib import Path

from payment_timings import describe_change, summarize

# Two builds on two machines.
TABLES = 4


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


def table(samples):
    rows = [("", "thr", "before", "after", "change")]
    for (notes, operation, threads), builds in sorted(summarize(samples).items()):
        before, after = builds.get("before"), builds["after"]
        rows.append((f"{notes}x{notes} {operation}", str(threads),
                     f'{before["ms"]:.1f} ms' if before else "-", f'{after["ms"]:.1f} ms',
                     describe_change(before, after) if before else "-"))
    widths = [max(len(row[column]) for row in rows) for column in range(4)]
    return "\n".join(
        f"{name:<{widths[0]}}  {threads:>{widths[1]}}  {before:>{widths[2]}}  "
        f"{after:>{widths[3]}}  {change}"
        for name, threads, before, after, change in rows)


def message(reports, trigger, run_url, failed):
    status = ":red_circle: *Payment timings failed*" if failed else ":stopwatch: *Payment timings*"
    lines = [f"{status}: {trigger} (<{run_url}|run>)"]
    for report in reports:
        machine = report["machine"]
        lines += [f'*{escape(report["title"])}*',
                  f'{escape(machine["cpu"])}, {machine["cpus"]} vCPUs',
                  f'```\n{table(report["samples"])}\n```']
    if len(reports) < TABLES:
        lines.append(f"{len(reports)} of {TABLES} tables are here. The run says why.")
    return "\n".join(lines)


def post(webhook, text):
    request = urllib.request.Request(webhook, data=json.dumps({"text": text}).encode(),
                                     headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(request, timeout=10) as response:
        if response.read().decode().strip() != "ok":
            raise SystemExit("Slack did not accept the message")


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

    reports = [json.loads(path.read_text()) for path in sorted(args.timings.rglob("samples.json"))]
    trigger = describe_trigger(json.loads(args.event.read_text()), args.repository_url)
    text = message(reports, trigger, args.run_url, args.failed)
    print(text)
    if not args.dry_run:
        post(os.environ["SLACK_WEBHOOK"], text)


if __name__ == "__main__":
    main()
