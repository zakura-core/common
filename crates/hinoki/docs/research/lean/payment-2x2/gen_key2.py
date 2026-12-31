#!/usr/bin/env python3
"""Emit the Fold15 development for the first level of the 2x2 payment key.

    gen_key2.py --part early > Fold15Key2.lean      folds 0-2, six DEEP samples
    gen_key2.py --part last  > Fold15Key2Last.lean  fold 3, five DEEP samples
    gen_key2.py --table                             the constants

The 5x5 generator (`gen_fold15.py`, beside the base file) refuses this
size for two reasons, and this script supplies what each needs.

1. Johnson. With n = 2^18 rows, agreement a and overlap d - 1 no tangent
   to m (m - 1) at an integer separates L + 1 candidates. The secant
   through t0 and t0 + 1, `2 t0 m <= t0 (t0 + 1) + m (m - 1)`, does. The
   theorem `tangent` is replaced by that secant, proved as the base
   proves its tangent, and `johnson` reads its two constants.

2. DEEP samples. The Rust's `fold_samples` is
   `fold_sample_bits.div_ceil(128 - log)` with `log` the logarithm of the
   table after the fold. For this key `fold_sample_bits` is 578 and the
   logs are 15, 14, 13, 12: six, six, six and five samples. The base file
   argues six samples at every fold. So two files are emitted. The early
   one keeps six samples and its geometry lists the first three folds
   only. The last one has five samples, six batched equations, and its
   geometry is the last fold alone. In it the separation mass is
   `2^-138`: `(q L)^3 (2^16 / q)^5` with L = 5,702.

Everything else is the 5x5 generator's rules at this size: n = 2^18, the
lane degree, a, L, the raise, the successes k, the work bits, the query
count, the lane depths 12, 14, 13, 12 and a code of 12 normalizers.
"""
import argparse
import importlib.util
import re
import sys
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("gen_fold15", HERE.parent / "gen_fold15.py")
g5 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g5)


def derive2(log_rows, d, slack, s, bits, rate_log):
    """`gen_fold15.derive` without its refusals, with a secant for Johnson and
    the sample count of each fold."""
    n = 1 << log_rows
    sq = n * d
    r = isqrt(sq)
    a = r + (r * r != sq) + -(-n // (1 << slack))
    o = d - 1
    L = n * (a - o) // (a * a - n * o)
    q = next(k for k in range(1, a) if g5.rounded_passes(n, a, k, bits))
    last = a + 4 * s
    assert g5.rounded_passes(n, last, q, bits), "the raise costs a query"
    assert not g5.rounded_passes(n, last, q - 1, bits)
    k = (n - a + 1) // (s + 1)
    g = g5.ceil_log2(k + 2 * L)
    g0 = g5.ceil_log2(n - a + 1 + 2 * L)

    def least_t(raise_):
        return -(-(n - (a + raise_)) // (raise_ + 1)) + 2

    t_small = least_t(1)
    g_small = g5.ceil_log2(t_small - 1 + 2 * L)
    t_wide = 8192
    if not (n - (a + s) <= (t_wide - 2) * (s + 1) and t_wide - 1 + 2 * L <= 1 << g):
        t_wide = least_t(s)
    assert t_wide - 1 + 2 * L <= 1 << g and n - (a + s) <= (t_wide - 2) * (s + 1)
    s_tight = s
    while g5.rounded_passes(n, a + 4 * (s_tight + 1), q, bits):
        s_tight += 1
    t_tight = least_t(s_tight)
    g_tight = g5.ceil_log2(t_tight - 1 + 2 * L)

    # Johnson: the best integer tangent, and the secant through t0, t0 + 1.
    mean = (L + 1) * a // n
    tangent = max(((2 * t - 1) * (L + 1) * a - (n * t * t + (L + 1) * L * o), t)
                  for t in (mean - 1, mean, mean + 1, mean + 2))
    secant = max((2 * t * (L + 1) * a - (n * t * (t + 1) + (L + 1) * L * o), t)
                 for t in (mean - 1, mean, mean + 1))
    assert secant[0] > 0, "no secant separates L + 1 candidates"

    dbad, dlist = g5.default_johnson(n, rate_log)
    sample_bits = 128 + 3 * (128 + g5.ceil_log2(dlist)) + 2 * g5.ceil_log2(dbad + 1)
    # The actual list and agreement never ask for more bits than the default.
    minimum = 128 + 3 * (128 + g5.ceil_log2(L)) - 2 * ((n - a + 1).bit_length() - 1)
    assert minimum <= sample_bits
    logs = [log_rows - 3 - j for j in range(4)]
    samples = [-(-sample_bits // (128 - h)) for h in logs]
    return dict(
        n=n, d=d, o=o, a=a, L=L, q=q, bits=bits, s=s, k=k, g=g, g0=g0, lb=g5.ceil_log2(L),
        kb=g5.ceil_log2(k), t_small=t_small, g_small=g_small, t_wide=t_wide,
        wb=g5.ceil_log2(t_wide - 1), s_tight=s_tight, t_tight=t_tight, g_tight=g_tight,
        t0=secant[1], margin=secant[0], tangent_margin=tangent[0], tangent_at=tangent[1],
        sample_bits=sample_bits, half_first=logs[0], half_last=logs[3], logs=logs,
        samples=samples, dlist_log=g5.ceil_log2(dlist), dbad_log=g5.ceil_log2(dbad + 1),
        words=16 * d - 3072, log_rows=log_rows,
    )


def sub_line(lines, number, pattern, replacement, count=None):
    new, hits = re.subn(pattern, lambda _: replacement, lines[number - 1])
    if hits == 0 or (count is not None and hits != count):
        sys.exit(f"base line {number} has {hits} of {pattern!r}")
    lines[number - 1] = new


def emit(base, p, part):
    # 1. The 5x5 generator's rules, with the tangent's constants standing in
    #    for the secant's (they are replaced below, by line).
    text, _ = g5.emit(base, p)
    lines = text.split("\n")
    n, a, L, d, o, k = (p[x] for x in "n a L d o k".split())
    t0 = p["t0"]
    c1, c0 = 2 * t0, t0 * (t0 + 1)

    # 2. Johnson by a secant. Base lines 928-947 are the comment and `tangent`.
    sub_line(lines, 928, r"The tangent at \d+", f"The secant through {t0} and {t0 + 1}")
    sub_line(lines, 929, r"by \d+ incidence units", f"by {p['margin']} incidence units")
    assert lines[930].startswith("theorem tangent (m : Nat) :"), lines[930]
    assert lines[946].strip() == "omega" and lines[947] == "", lines[946:948]
    secant = f"""theorem tangent (m : Nat) : {c1}*m ≤ {c0} + twicePairs m := by
  unfold twicePairs
  by_cases h : m = 0
  · simp [h]
  have eq : m*(m-1)+m=m*m := by
    rw [← Nat.mul_succ,show (m-1).succ=m by omega]
  by_cases le : m ≤ {t0}
  · have b := Nat.mul_le_mul_right ({t0}-m) le
    rw [Nat.mul_sub,Nat.mul_sub] at b
    have t := Nat.mul_le_mul_left m le
    have u := Nat.mul_le_mul_left {t0} le
    omega
  · have b := Nat.mul_le_mul_right (m-{t0 + 1}) (show {t0 + 1} ≤ m by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at b
    have t := Nat.mul_le_mul_left m (show {t0 + 1} ≤ m by omega)
    have u := Nat.mul_le_mul_left {t0 + 1} (show {t0 + 1} ≤ m by omega)
    omega""".split("\n")
    assert len(secant) == 17
    lines[930:947] = secant
    # `johnson` reads the line's slope and intercept (base lines 1024-1027).
    sub_line(lines, 1024, rf"(?<!\d){2 * t0 - 1}(?!\d)", str(c1), 1)
    sub_line(lines, 1025, rf"(?<!\d){t0 * t0}(?!\d)", str(c0), 1)
    sub_line(lines, 1027, rf"(?<!\d){t0 * t0}(?!\d)", str(c0), 2)

    # 3. The code has 12 normalizers.
    for number in (1365, 1396, 1433, 1664):
        sub_line(lines, number, r"length = 13\)", "length = 12)", 1)

    # 4. The sample counts of the Rust (base lines 74-75).
    bits_ = p["sample_bits"]
    divs = [128 - h for h in p["logs"]]
    shown = " ∧ ".join(f"({bits_}+{dv - 1})/{dv} = {m}" for dv, m in zip(divs, p["samples"]))
    assert lines[74].lstrip().startswith("("), lines[74]
    lines[74] = f"    {shown} := by decide"

    # 5. The geometry: N, lanes after the fold, DEEP lanes, DEEP depth.
    folds = [(8 * d, 8, 8, p["log_rows"] - 6), (4 * d, 4, 1, p["log_rows"] - 4),
             (2 * d, 2, 1, p["log_rows"] - 5), (d, 1, 1, p["log_rows"] - 6)]
    for N, W, lanes, depth in folds:
        assert N <= 1 << 16 and (N + lanes - 1) // lanes <= 1 << depth
    assert lines[1380].startswith("def geometry5"), lines[1380]
    assert lines[1384].lstrip().startswith("(N="), lines[1384]
    keep = folds[:3] if part == "early" else folds[3:]
    lines[1381:1385] = ["  " + " ∨\n  ".join(
        f"(N={N} ∧ W={W} ∧ lanes={lanes} ∧ depth={depth})" for N, W, lanes, depth in keep)]
    text = "\n".join(lines)
    four = "rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>"
    assert text.count(four) == 1
    cases = "|".join(["⟨rfl,rfl,rfl,rfl⟩"] * len(keep))
    text = text.replace(four, f"rcases h with {cases} <;>" if len(keep) > 1
                        else "obtain ⟨rfl,rfl,rfl,rfl⟩ := h\n  refine ⟨by decide, by decide, "
                             "by decide, by decide, ?_⟩\n  intro i hi\n  omega\n  -- " )

    # 6. Five samples at the last fold: six equations, and the mass they give.
    if part == "last":
        m = p["samples"][3]
        assert m == 5
        mass = 0
        while (1 << 384) * L ** 3 * (1 << (16 * m)) << (mass + 1) <= 1 << (128 * m):
            mass += 1
        table = {
            r"Fin 6\b": "Fin 5", r"tuples dom 6\b": "tuples dom 5",
            r"tuples dom 7\b": "tuples dom 6", r"length = 6\b": "length = 5",
            r"length = 7\b": "length = 6", r"finRange 6\b": "finRange 5",
            r"\(2\^16\)\^6": "(2^16)^5", r"q\^6\b": "q^5", r"q\^7\b": "q^6",
            r"2\^250\b": f"2^{mass}", r"2\^249\b": f"2^{mass - 1}",
            r"\(domain\.filter test\) 6\b": "(domain.filter test) 5",
        }
        pattern = re.compile("|".join(f"(?:{key})" for key in table))

        def swap(match):
            for key, value in table.items():
                if re.fullmatch(key, match.group(0)):
                    return value
            raise AssertionError(match.group(0))
        text = pattern.sub(swap, text)
        for was, now in (("2^-249 per fresh sample block given epsilon <= (2^16/q)^6",
                          f"2^-{mass - 1} per fresh sample block given epsilon <= (2^16/q)^5"),
                         ("exceptional set of six-sample blocks with mass at most 2^-250",
                          f"exceptional set of five-sample blocks with mass at most 2^-{mass}")):
            assert text.count(was) == 1, was
            text = text.replace(was, now)
        p["mass"] = mass
    name = {"early": "the first three folds, six DEEP samples",
            "last": "the last fold, five DEEP samples"}[part]
    head = (f"/- Generated by gen_key2.py --part {part}: the 2x2 payment key's first level,\n"
            f"{name}. Do not edit. -/\n")
    return head + text


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--base", default=str(HERE.parent / "Fold15.lean"))
    ap.add_argument("--part", choices=["early", "last"])
    ap.add_argument("--lane-degree", type=int, default=3984)
    ap.add_argument("--raise", dest="raise_", type=int, default=64)
    ap.add_argument("--table", action="store_true")
    args = ap.parse_args()
    p = derive2(18, args.lane_degree, 14, args.raise_, 111, 6)
    if args.table or not args.part:
        for key, value in p.items():
            print(f"{key:14} {value}")
        return
    sys.stdout.write(emit(Path(args.base).read_text(), p, args.part))


if __name__ == "__main__":
    main()
