#!/usr/bin/env python3
"""Fold15Rounds.lean for the 2x2 payment key's first level.

    mk_rounds2.py early > Fold15Rounds.lean   against Fold15Key2.lean as `Fold15`
    mk_rounds2.py last  > Fold15Rounds.lean   against Fold15Key2Last.lean as `Fold15`

Replaces what the file names of the base as literals: the bound on the
successful challenges (7175 -> 3535), the lane degree (6384 -> 3984), the
code's 13 normalizers (-> 12) and the fold gate of 15 bits (2^49 -> 2^50,
14 bits). For the last fold also the six DEEP samples and seven batched
equations (-> five and six) and the separation mass (2^250 -> 2^138).
"""
import re
import sys
from pathlib import Path

part = sys.argv[1]
text = (Path(__file__).resolve().parent.parent / "Fold15Rounds.lean").read_text()
table = {
    r"\b7175\b": "3535", r"\b6384\b": "3984", r"length = 13\b": "length = 12",
    r"2\^49\b": "2^50", r"15 bits": "14 bits", r"is 15\b": "is 14",
}
if part == "last":
    table.update({
        r"Fin 6\b": "Fin 5", r"tuples dom 6\b": "tuples dom 5", r"tuples dom 7\b": "tuples dom 6",
        r"length = 6\b": "length = 5", r"finRange 6\b": "finRange 5", r"q\^7\b": "q^6",
        r"2\^250\b": "2^138", r"2\^-250\b": "2^-138",
    })
pattern = re.compile("|".join(f"(?:{key})" for key in table))


def swap(match):
    for key, value in table.items():
        if re.fullmatch(key, match.group(0)):
            return value
    raise AssertionError(match.group(0))


sys.stdout.write(pattern.sub(swap, text))
