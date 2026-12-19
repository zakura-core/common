"""Build a public, self-contained review of the frozen PQ transparent payments."""
import argparse
from html import escape
import json
import os
from pathlib import Path
import subprocess
import tempfile
from string import Template

from pq_eval import CARGO, ROOT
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


def assertions(v):
    coins = v["pq"]
    shared = v["authorization"] == "shared"
    amounts = [coin["value"] for coin in v["legacy"] + coins]
    paid = v["sent"] + v["fee"]
    check(sum(amounts) == paid, "payment balance")
    yield "The inputs cover exactly the payment and fee.", (
        " + ".join(f"{amount:,}" for amount in amounts)
        + f" = {v['sent']:,} sent + {v['fee']:,} fee"
    )
    expected = [v["required"]] * len(coins)
    if shared:
        expected[1:] = [0] * (len(coins) - 1)
        check(len({(c["commitment"], c["sequence"]) for c in coins}) == 1, "shared lock")
        yield "All coins use the same lock and sequence.", (
            f"{len(coins)} different outpoints · one script commitment · sequence {coins[0]['sequence']:,}"
        )
    actual = [len(c["signatures"]) for c in coins]
    check(actual == expected, "signature placement")
    yield ("Only the first input carries signatures." if shared else "Each PQ input carries its own signatures."), (
        f"Signatures per PQ input, in order. Expected {expected}, observed {actual}."
    )
    messages = len({coin["digest"] for coin in coins})
    check(messages == (1 if shared else len(coins)), "signing messages")
    yield ("All PQ inputs use one signing message." if shared else "Each PQ input has its own signing message."), (
        f"{messages} distinct message{'s' if messages > 1 else ''} for {len(coins)} PQ input{'s' if len(coins) > 1 else ''}"
    )
    yield "The fee matches the signed transaction at this example’s rate.", (
        f"{v['actions']} actions × {v['fee'] // v['actions']:,} zatoshis = {v['fee']:,} zatoshis"
    )
    yield "Common reproduces the frozen bytes and the Python encoder agrees.", (
        f"{len(bytes.fromhex(v['tx'])):,} bytes · transaction ID {v['txid']}"
    )


def payment_card(v):
    items = "".join(
        f"<li><strong>{escape(claim)}</strong><span>{escape(evidence)}</span></li>"
        for claim, evidence in assertions(v)
    )
    mode = v["authorization"].capitalize()
    case = v["case"]
    return f"""<details id="{case}" {'open' if case == 'shared' else ''}>
      <summary><small>{v['upgrade']} · {mode}</small>{TITLES[case]}</summary>
      <ul>{items}</ul>
    </details>"""


def render(frozen, observed, revision):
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
    return TEMPLATE.substitute(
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
    html = render(json.loads(CORPUS.read_text()), reproduce(), revision)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "index.html").write_text(html, encoding="utf-8")


if __name__ == "__main__":
    main()
