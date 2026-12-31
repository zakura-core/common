#!/usr/bin/env python3
"""Emit the second BEEP level's fold development from the first level's.

    gen_l2.py --lane-degree 399   # the fixture's second level
    gen_l2.py --lane-degree 394   # the 5x5 payment key's

Writes `L2Fold15.lean` beside this script: `Fold15.lean` (the checked
first-level development) with the second level's constants and shape, in
namespaces of its own (`AgreementLoss2`, `Adaptive2`, `Fold152`), so that it
can be imported together with the first level's files.

What differs from the first level, and how each is derived (exact integers,
as `Policy::security`, `johnson` and `distinct_queries` of
crates/hinoki/src/pcs/beep/mod.rs derive them):

  n = 2^17 rows, 16 lanes, slack 2^-10, inverse rate 2^8
  d            lane degree: the first level's, over 16
  a            ceil(sqrt(n d)) + ceil(n / 2^10)
  L            floor(n (a - o) / (a^2 - n o)),  o = d - 1
  queries      27: the least count meeting 111 bits at agreement `a`
  raise        0: `fold_raise` applies to the first level only
  successes    k = n - a + 1 (the counting inequality with no raise:
               k a <= n + (k - 1)(a - 1))
  fold work    ceil(log2(k + 2 L)) = 17
  batch work   ceil(log2(L)) = 9
  DEEP samples 5 a fold: ceil(579 / (128 - log)) for log = 12, 11, 10, 9,
               with 579 = 128 + 3 (128 + 11) + 2 * 17 from `default_johnson`
               (list 1986, bad rows 122368) at 2^17 rows and rate 2^-8
  equations    6 in a fold's batch: the claim and the five DEEP rows
  DEEP mass    (q L)^3 (2^16)^5 2^149 <= q^5, so 2^-149 a block
  DEEP rows    ordinary at every fold (`initial_fold` is the first level's
               first fold only): `lanes = 1` in every row of `geometry5`
  depths       12, 11, 10, 9 normalizers for the DEEP rows; 9 for a lane
  Johnson      the secant through 25 and 26 (no integer tangent works)
"""
import argparse
import re
import sys
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import gen_fold15 as g1  # noqa: E402


def ceil_log2(x):
    return (x - 1).bit_length()


def params(d):
    n, slack, bits = 1 << 17, 10, 111
    sq = n * d
    r = isqrt(sq)
    a = r + (r * r != sq) + -(-n // (1 << slack))
    o = d - 1
    L = n * (a - o) // (a * a - n * o)
    q = next(k for k in range(1, a) if g1.rounded_passes(n, a, k, bits))
    assert q == 27, q
    s = 0
    k = n - a + 1
    g = ceil_log2(k + 2 * L)
    assert g == 17 and ceil_log2(L) == 9

    def least_t(raise_):
        return -(-(n - (a + raise_)) // (raise_ + 1)) + 2

    t_small = least_t(1)
    t_wide = least_t(0)
    s_tight = 0
    while g1.rounded_passes(n, a + 4 * (s_tight + 1), q, bits):
        s_tight += 1
    t_tight = least_t(s_tight)
    assert g1.rounded_passes(n, a + 4, q, bits) and not g1.rounded_passes(n, a, q - 1, bits)
    dbad, dlist = g1.default_johnson(n, 8)
    sample_bits = 128 + 3 * (128 + ceil_log2(dlist)) + 2 * ceil_log2(dbad + 1)
    assert sample_bits == 579
    assert [-(-sample_bits // (128 - h)) for h in (12, 11, 10, 9)] == [5] * 4
    # The secant through 25 and 26 separates L + 1 candidates.
    assert n * 650 + (L + 1) * L * o < 50 * (L + 1) * a
    assert L ** 3 * (1 << 80) << 149 <= 1 << 256
    return dict(
        n=n, d=d, o=o, a=a, L=L, q=q, bits=bits, s=s, k=k, g=g, g0=g, lb=9,
        kb=ceil_log2(k), t_small=t_small, g_small=ceil_log2(t_small - 1 + 2 * L),
        t_wide=t_wide, wb=ceil_log2(t_wide - 1), s_tight=s_tight, t_tight=t_tight,
        g_tight=ceil_log2(t_tight - 1 + 2 * L),
        # Kept at the fixture's values: the tangent is replaced below.
        t0=700, margin=18254,
        sample_bits=sample_bits, half_first=12, half_last=9,
        dlist_log=ceil_log2(dlist), dbad_log=ceil_log2(dbad + 1), words=16 * d * 16 - 3072,
    )


def once(text, old, new, count=1):
    found = text.count(old)
    if found != count:
        sys.exit(f"expected {count} of {old!r}, found {found}")
    return text.replace(old, new)


def sub(text, pattern, new, least=1):
    out, count = re.subn(pattern, new, text)
    if count < least:
        sys.exit(f"expected at least {least} of {pattern!r}, found {count}")
    return out


SECANT = '''theorem pairsAdd (m : Nat) : twicePairs m + m = m*m := by
  unfold twicePairs
  cases m with
  | zero => rfl
  | succ k => rw [Nat.add_sub_cancel,← Nat.mul_succ]

theorem secantAt (t0 m : Nat) : 2*t0*m ≤ t0*(t0+1) + twicePairs m := by
  have b := pairsAdd m
  rcases Nat.lt_or_ge t0 m with lt|ge
  · -- m = t0 + 1 + e
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show t0+1 ≤ m from lt)
    have e1 : 2*t0*(t0+1+e) = 2*(t0*t0) + 2*t0 + 2*(t0*e) := by
      rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
      omega
    have e2 : (t0+1+e)*(t0+1+e) = t0*t0 + 2*t0 + 1 + 2*(t0*e) + 2*e + e*e := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_comm e t0]
      omega
    have e3 : t0*(t0+1) = t0*t0 + t0 := by rw [Nat.mul_add,Nat.mul_one]
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ge
    have e1 : 2*(m+d)*m = 2*(m*m) + 2*(d*m) := by
      rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_add]
    have e3 : (m+d)*(m+d+1) = m*m + 2*(d*m) + d*d + m + d := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm m d]
      omega
    omega

theorem tangent (m : Nat) : 50*m ≤ 650 + twicePairs m := by
  have h := secantAt 25 m
  omega
'''


def base_file(d):
    p = params(d)
    text, _ = g1.emit((HERE.parent / "Fold15.lean").read_text(), p)
    # Five DEEP samples and six equations a fold.
    text = once(text, "(579+115)/116 = 6 ∧ (579+118)/119 = 6",
                "(579+115)/116 = 5 ∧ (579+118)/119 = 5")
    text = sub(text, r"q\^6", "q^5")
    text = sub(text, r"q\^7", "q^6")
    text = sub(text, r"\(2\^16\)\^6", "(2^16)^5")
    text = sub(text, r"tuples dom 6\b", "tuples dom 5")
    text = sub(text, r"tuples dom 7\b", "tuples dom 6")
    text = once(text, "(tuples (domain.filter test) 6)", "(tuples (domain.filter test) 5)")
    text = sub(text, r"Fin 6\b", "Fin 5")
    text = sub(text, r"length = 6\b", "length = 5")
    text = sub(text, r"finRange 6\b", "finRange 5")
    text = sub(text, r"length = 7\b", "length = 6")
    text = sub(text, r"2\^250", "2^149")
    text = sub(text, r"2\^249", "2^148")
    # Johnson by a secant.
    start = text.index("theorem tangent (m : Nat)")
    end = text.index("variable {A B : Type}", start) if "variable {A B : Type}" in text[start:start + 1500] \
        else text.index("\ntheorem ", start + 10) + 1
    text = text[:start] + SECANT + "\n" + text[end:]
    text = sub(text, r"(?<![\d^])1399(?!\d)", "50")
    text = sub(text, r"(?<![\d^])490000(?!\d)", "650")
    # Ordinary DEEP rows at every fold, and the second level's depths.
    w = [8 * d, 4 * d, 2 * d, d]
    text = once(text, f"(N={w[0]} ∧ W=8 ∧ lanes=8 ∧ depth=13)", f"(N={w[0]} ∧ W=8 ∧ lanes=1 ∧ depth=12)")
    text = once(text, f"(N={w[1]} ∧ W=4 ∧ lanes=1 ∧ depth=15)", f"(N={w[1]} ∧ W=4 ∧ lanes=1 ∧ depth=11)")
    text = once(text, f"(N={w[2]} ∧ W=2 ∧ lanes=1 ∧ depth=14)", f"(N={w[2]} ∧ W=2 ∧ lanes=1 ∧ depth=10)")
    text = once(text, f"(N={w[3]} ∧ W=1 ∧ lanes=1 ∧ depth=13)", f"(N={w[3]} ∧ W=1 ∧ lanes=1 ∧ depth=9)")
    text = sub(text, r"(code|cs)\.length = 13\b", r"\1.length = 9")
    # With no raise the count needs no bound on the fold's number.
    text = once(text, "(hit : X → C → R → Bool) (rows : List R) (nr : rows.length = n)\n    (j : Nat) (hj : j < 4)",
                "(hit : X → C → R → Bool) (rows : List R) (nr : rows.length = n)\n    (j : Nat) (_hj : j < 4)")
    return rename(text), p


HAND = ["L2Reject", "L2Opening", "L2Bridge", "L2Sound"]
PORTED = ["Fold15Rounds", "Fold15Chain", "Fold15Oracle"]

RENAMES = [
    (r"\bAgreementLoss\b", "AgreementLoss2"),
    (r"\bAdaptive\b", "Adaptive2"),
    (r"\bFold15\b", "Fold152"),
]


def rename(text):
    for pattern, new in RENAMES:
        text = re.sub(pattern, new, text)
    return text


def port(text, p):
    """A file written against the first level's base, for the second level."""
    text = re.sub(r"^import Fold15(\w*)$", r"import L2Fold15\1", text, flags=re.M)
    # The first level's remark on thirteen bits of fold work has no
    # counterpart: the second level's successes need all seventeen.
    if "section Work" in text:
        start, end = text.index("section Work"), text.index("end Work") + len("end Work")
        text = text[:start] + text[end:]
        text = text.replace("#print axioms foldGate13\n", "").replace("#print axioms workBits\n", "")
    text = re.sub(r"\bFold15([A-Z]\w*)\b", r"Fold152\1", text)
    text = rename(text)
    for pattern, new in [
        (r"Fin 6\b", "Fin 5"), (r"tuples dom 6\b", "tuples dom 5"),
        (r"tuples dom 7\b", "tuples dom 6"), (r"length = 6\b", "length = 5"),
        (r"finRange 6\b", "finRange 5"), (r"length = 7\b", "length = 6"),
        (r"q\^7", "q^6"), (r"2\^250", "2^149"),
        (r"(?<![\d^])7175(?!\d)", str(p["k"])), (r"(?<![\d^])6384(?!\d)", str(p["d"])),
        (r"\*64\b", "*0"), (r"2\^49\b", "2^47"), (r"2\^51\b", "2^55"),
        (r"2\^13\b", "2^9"), (r"2\^15\b", "2^17"),
        (r"(code|cs|norms)\.length = 13\b", r"\1.length = 9"),
        (r"deep0\.length = 13\b", "deep0.length = 12"),
        (r"deep1\.length = 15\b", "deep1.length = 11"),
        (r"deep2\.length = 14\b", "deep2.length = 10"),
        (r"deep3\.length = 13\b", "deep3.length = 9"),
        # Ordinary DEEP rows at the first fold too.
        (r" 8 deep0\b", " 1 deep0"), (r" 8 code deep0\b", " 1 code deep0"),
        (r" 8 \(by decide\) code deep0\b", " 1 (by decide) code deep0"),
    ]:
        text = re.sub(pattern, new, text)
    return text


FINAL_HEAD = '''/-
L2Final • Lean 4.24.0 • Std only • imports L2Fold15Chain
Generated by gen_l2.py; do not edit.

The last message of the BEEP opening: after the second level's four folds
the prover sends the final message in clear, the verifier checks its inner
product with the folded weights itself, and then draws 27 distinct rows of
the second tree under 18 bits of work.

* arr, arrSize, arrAll, distinctQueries: ordered draws of distinct rows,
  from `Fold15Switch`, at the second level's 27 rows and agreement `a`.
* ev, encodedOne, totalLink, farOfDoomed3: a one-lane row is an evaluation.
* finalB, finalStep, finalGate, finalAfterLastFold: the final check.
-/
import L2Fold15Chain
namespace Fold152Final
open Fold152 Adaptive2 AgreementLoss2

'''


def final_file(p):
    sw = (HERE.parent / "Fold15Switch.lean").read_text()

    def cut(start, end):
        a = sw.index(start)
        return sw[a:sw.index(end, a) + len(end)]

    arr = cut("section Arrangements", "end Arrangements")
    ev_def = cut("/-- The value of the one-lane message `u`", "(List.finRange N)\n")
    last = cut("section LastFold", "/-- The switch after the fourth fold")
    last = last[:last.rindex("/-- The switch after the fourth fold")]
    a = last.index("omit [IsCharP K 2] in\n/-- The partial word of `Fold15Erasures`")
    b = last.index("omit [IsCharP K 2] in\n/-- The first level's state after the weights")
    last = last[:a] + last[b:]
    head, rest = last.split("\n", 1)
    assert head == "section LastFold"
    # `ev` goes after the section's variables.
    marker = "variable (N : Nat) (code : List K)\n"
    assert marker in rest, rest[:400]
    rest = rest.replace(marker, marker + "\n" + ev_def + "\n", 1)
    body = arr + "\n\n" + head + "\n" + rest + "end LastFold\n"
    body = port(body, p)
    body = re.sub(r"(?<![\d^])35(?!\d)", "27", body)
    tail = (HERE / "L2Final.tail").read_text()
    return FINAL_HEAD + body + tail + "end Fold152Final\n"



def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lane-degree", type=int, required=True)
    ap.add_argument("--out", default=str(HERE))
    args = ap.parse_args()
    text, p = base_file(args.lane_degree)
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    (out / "L2Fold15.lean").write_text(text)
    (out / "L2Final.lean").write_text(final_file(p))
    for name in HAND:
        source = (HERE / f"{name}.in").read_text()
        source = re.sub(r"(?<![\d^])399(?!\d)", str(p["d"]), source)
        source = re.sub(r"(?<![\d^])6384(?!\d)", str(16 * p["d"]), source)
        (out / f"{name}.lean").write_text(source)
    for name in PORTED:
        source = (HERE.parent / f"{name}.lean").read_text()
        (out / f"L2{name}.lean").write_text(port(source, p))
    for key in "n d a L q k g".split():
        print(f"{key:4} {p[key]}")


if __name__ == "__main__":
    main()
