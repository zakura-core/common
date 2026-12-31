#!/usr/bin/env python3
"""Emit the modules of the 2x2 payment key's first level into a directory.

    gen_level2.py --out out

Fold15.lean            folds 0-2: six DEEP samples (gen_key2.py --part early)
Fold15Rounds.lean      their three messages a fold (mk_rounds2.py early)
Fold15Chain.lean       the counting, the fold records and the batch before
                       the first fold: ../Fold15Chain.lean without its
                       sections Level, Opening and Work, at this size
Fold15L.lean           fold 3: five DEEP samples (gen_key2.py --part last),
                       in namespaces of its own (`Fold15L`, `AdaptiveL`,
                       `AgreementLossL`) so both parts import together
Fold15LRounds.lean     its three messages (mk_rounds2.py last), renamed
Fold15LErasures.lean   ../Fold15Erasures.lean against the last part
Fold15LSwitch.lean     ../Fold15Switch.lean against the last part: 37 rows
                       and 40 batched equations
Fold15LList2.lean      ../Fold15List2.lean against the last part
Level2x2.lean, Switch2x2.lean   copied: the hand-written statements
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent

RENAMES = [
    (r"\bAgreementLoss\b", "AgreementLossL"),
    (r"\bAdaptive\b", "AdaptiveL"),
    (r"\bFold15Rounds\b", "Fold15LRounds"),
    (r"\bFold15\b", "Fold15L"),
]


def rename(text):
    for pattern, new in RENAMES:
        text = re.sub(pattern, new, text)
    return text


def run(*args):
    return subprocess.run([sys.executable, *args], check=True, capture_output=True,
                          text=True).stdout


def cut(text, name):
    start = text.index(f"section {name}\n")
    end = text.index(f"end {name}\n") + len(f"end {name}\n")
    return text[:start] + text[end:]


def chain():
    text = (BASE / "Fold15Chain.lean").read_text()
    for name in ("Level", "Opening", "Work"):
        text = cut(text, name)
    for line in ("#print axioms levelRounds\n", "#print axioms openingLevel\n",
                 "#print axioms foldGate13\n", "#print axioms workBits\n"):
        assert line in text, line
        text = text.replace(line, "")
    table = [(r"\b7175\b", "3535"), (r"\b6384\b", "3984"), (r"length = 13\b", "length = 12"),
             (r"2\^49\b", "2^50")]
    for pattern, new in table:
        text, hits = re.subn(pattern, new, text)
        assert hits, pattern
    return text


COMMON = [(r"\b7175\b", "3535"), (r"\b6384\b", "3984"), (r"length = 13\b", "length = 12"),
          (r"2\^49\b", "2^50"), (r"2\^15\*q", "2^14*q")]
LAST = [(r"Fin 6\b", "Fin 5"), (r"tuples dom 6\b", "tuples dom 5"),
        (r"tuples dom 7\b", "tuples dom 6"), (r"length = 6\b", "length = 5"),
        (r"length = 7\b", "length = 6"), (r"finRange 6\b", "finRange 5"),
        (r"q\^7\b", "q^6"), (r"q\^6\b", "q^5"), (r"2\^250\b", "2^138")]
# The switch draws 37 rows where the 5x5 key draws 35, and batches
# 1 + 2 + 37 equations.
QUERIES = [(r"q\^37\b", "q^39"), (r"\b37\+1\b", "39+1"), (r"\b35\b", "37"), (r"\b38\b", "40")]
GEOMETRY = """  rcases geometry with ⟨_,h,_,_⟩|⟨_,h,_,_⟩|⟨_,h,_,_⟩|⟨rfl,_,_,_⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · unfold encoded ev"""


def one_pass(text, table):
    pattern = re.compile("|".join(f"(?:{key})" for key, _ in table))

    def swap(match):
        for key, value in table:
            if re.fullmatch(key, match.group(0)):
                return value
        raise AssertionError(match.group(0))
    return pattern.sub(swap, text)


def onto_last(name, extra=()):
    """A first-level file written against the base, for the last fold's part."""
    text = (BASE / f"{name}.lean").read_text()
    for pattern, new in COMMON:
        text = re.sub(pattern, new, text)
    for pattern, new in extra:
        text, hits = re.subn(pattern, new, text)
        assert hits, (name, pattern)
    if name == "Fold15Switch":
        # The last part's geometry is the one-lane fold alone.
        assert GEOMETRY in text
        text = text.replace(GEOMETRY, "  obtain ⟨rfl,_,_,_⟩ := geometry\n  · unfold encoded ev")
    text = one_pass(text, LAST)
    text = re.sub(r"\bFold15([A-Z]\w*)\b", r"Fold15L\1", text)
    for pattern, new in [(r"\bAgreementLoss\b", "AgreementLossL"), (r"\bAdaptive\b", "AdaptiveL"),
                         (r"\bFold15\b", "Fold15L")]:
        text = re.sub(pattern, new, text)
    return text


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    out = Path(ap.parse_args().out)
    out.mkdir(parents=True, exist_ok=True)
    key2 = str(HERE / "gen_key2.py")
    rounds = str(HERE / "mk_rounds2.py")
    (out / "Fold15.lean").write_text(run(key2, "--part", "early"))
    (out / "Fold15Rounds.lean").write_text(run(rounds, "early"))
    (out / "Fold15Chain.lean").write_text(chain())
    (out / "Fold15L.lean").write_text(rename(run(key2, "--part", "last")))
    last = run(rounds, "last")
    last = re.sub(r"^import Fold15$", "import Fold15L__", last, flags=re.M)
    last = rename(last).replace("import Fold15L__", "import Fold15L")
    assert "import Fold15L\n" in last
    (out / "Fold15LRounds.lean").write_text(last)
    (out / "Fold15LErasures.lean").write_text(onto_last("Fold15Erasures"))
    (out / "Fold15LSwitch.lean").write_text(onto_last("Fold15Switch", QUERIES))
    (out / "Fold15LList2.lean").write_text(onto_last("Fold15List2", [(r"\b35\b", "37")]))
    for name in ("Level2x2", "Switch2x2"):
        (out / f"{name}.lean").write_text((HERE / f"{name}.lean").read_text())


if __name__ == "__main__":
    main()
