"""Build a review of PQ transparent property results and reproducible payments."""
import argparse
from html import escape
import json
import os
from pathlib import Path
import subprocess
import tempfile
from string import Template

from pq_eval import CARGO, ROOT
from zip248.properties import collect, property_report
from zip248.pq_signed import CORPUS, authorization, check, sized, verify_file

TEMPLATE = Template(Path(__file__).with_name("pq_pages.html.in").read_text(encoding="utf-8"))
TITLES = {
    "single": "Spend one coin with one key",
    "mixed": "Combine a legacy input with two PQ transparent inputs",
    "threshold": "Collect two signatures on each coin",
    "shared": "Approve two coins with one signature",
    "shared-threshold": "Collect two signatures for the whole payment",
    "paired-individual": "Sign each coin separately at a fixed total fee",
    "paired-shared": "Share authorization at the same total fee",
}
ZIP = "https://github.com/valargroup/zips/blob/63fbedc72c864ba8019da03ee43d3b1e6556b1f7/zips/draft-valargroup-shared-pq-authorization.md"


def reproduce():
    with tempfile.TemporaryDirectory() as folder:
        candidate = Path(folder) / "payments.json"
        subprocess.run(
            ["cargo", "test", *CARGO, "--test", "pq_conformance", "--",
             "--ignored", "--exact", "export_signed_vectors"],
            cwd=ROOT, env=dict(os.environ, PQ_VECTOR_OUTPUT=str(candidate)), check=True,
        )
        return json.loads(candidate.read_text())


def payment_card(v):
    coins = v["pq"]
    shared = v["authorization"] == "shared"
    amounts = [coin["value"] for coin in v["legacy"] + coins]
    check(sum(amounts) == v["sent"] + v["fee"], "payment balance")
    signatures = [len(c["signatures"]) for c in coins]
    expected = [v["required"]] * len(coins)
    if shared:
        expected[1:] = [0] * (len(coins) - 1)
        check(len({(c["commitment"], c["sequence"]) for c in coins}) == 1, "shared lock")
    check(signatures == expected, "signature placement")
    messages = len({coin["digest"] for coin in coins})
    check(messages == (1 if shared else len(coins)), "signing messages")
    case = v["case"]
    inputs = " + ".join(f"{amount:,}" for amount in amounts)
    return f"""<details id="{case}" {'open' if case == 'shared' else ''}>
      <summary><small>{v['upgrade']} · {v['authorization'].capitalize()}</small>{TITLES[case]}</summary>
      <p>{inputs} = {v['sent']:,} sent + {v['fee']:,} fee</p>
      <p>Signatures per PQ input in order <b>{signatures}</b> · Distinct signing messages <b>{messages}</b></p>
      <p>{v['bytes']:,} bytes · {v['actions']} actions × {v['fee'] // v['actions']:,} zatoshis per action</p>
      <p>Transaction ID <code>{v['txid']}</code></p>
    </details>"""


def render(frozen, observed, revision, runs):
    check(observed == frozen, "Common did not reproduce the frozen payments")
    payments = {v["case"]: v for v in observed["vectors"]}
    a, b = payments["paired-individual"], payments["paired-shared"]
    check(a["fee"] == b["fee"] and a["sent"] == b["sent"], "different payment totals")
    for field in ("outpoint", "value", "sequence", "commitment"):
        check([i[field] for i in a["pq"]] == [i[field] for i in b["pq"]], field)
    check(a["destination"] == b["destination"], "different recipients")
    check(a["txid"] == b["txid"] and a["auth"] != b["auth"], "paired identifiers")
    saved = a["bytes"] - b["bytes"]
    check(saved == 7863 - 3, "the change must equal the second authorization saving")
    for vector, lengths in ((a, [7863, 7863]), (b, [7863, 3])):
        records = [
            2 + len(sized(authorization(vector, coin, i)))
            for i, coin in enumerate(vector["pq"])
        ]
        check(records == lengths, "unexpected authorization record sizes")
    cards = "".join(payment_card(payments[case]) for case in TITLES)
    source = f"https://github.com/zakura-core/common/blob/{revision}"
    properties = property_report(runs, source, ZIP)
    generated = sum(run["cases"] for run in runs.values() if run["seed"] is not None)
    return TEMPLATE.substitute(
        properties=properties, generated=generated, fixed=runs["input_count_width"]["cases"],
        source=source, revision=revision[:10], draft=ZIP, cards=cards, count=len(payments),
        individual=f"{a['bytes']:,}", shared=f"{b['bytes']:,}", savings=f"{saved:,}",
        width=f"{100 * b['bytes'] / a['bytes']:.2f}", fee=f"{b['fee']:,}",
        sent=f"{b['sent']:,}", txid=b["txid"], first=f"{b['pq'][0]['value']:,}",
        second=f"{b['pq'][1]['value']:,}",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    verify_file()
    runs = collect()
    html = render(json.loads(CORPUS.read_text()), reproduce(), revision, runs)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "properties.json").write_text(
        json.dumps({"revision": revision, "runs": runs}, indent=2) + "\n", encoding="utf-8",
    )
    (args.output / "index.html").write_text(html, encoding="utf-8")


if __name__ == "__main__":
    main()
