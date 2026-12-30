#!/usr/bin/env python3
"""Emit the Fold15 Lean development for one first-level BEEP geometry.

    gen_fold15.py --lane-degree 6304 > Fold15Key.lean
    gen_fold15.py --lane-degree 6384 --words 98975 | cmp - Fold15.lean

The base file (Fold15.lean, the checked development for the fixture of
issue 1433: n = 2^19, lane degree 6384) is the template. Each constant in it
that depends on the geometry is replaced by the value derived below. With
the fixture's parameters the output is the base file byte for byte, which
is what ties every rule here to the checked proof.

Inputs
  n            rows of the first tree (--log-rows, default 19)
  d            lane degree: active coefficients of one of the 16 lanes,
               `Policy::code_dimension` of the first level (--lane-degree)
  slack        Johnson slack log of the first level (--slack-log, default 14)
  s            rows a fold raises the agreement by (--raise, default 64)
  queries      first-level query count (--queries, default: derived)
  query bits   129 - query_work (--query-bits, default 111)

Derived, in exact integer arithmetic, as `johnson`, `distinct_queries` and
`Policy::security` in crates/hinoki/src/pcs/beep/mod.rs derive them:
  a        = ceil(sqrt(n d)) + ceil(n / 2^slack)        agreement threshold
  o        = d - 1                                      rows two codewords share
  L        = floor(n (a - o) / (a^2 - n o))             list bound
  queries  = least q whose upward-rounded bound meets the query bits at `a`
             (this is the count the key has without a raise; the raised
             agreement a + 4 s must keep it, and q - 1 must fail)
  k        = floor((n - a + 1) / (s + 1))               challenges that succeed
  g        = ceil(log2(k + 2 L))                        fold work with the raise
  g0       = ceil(log2(n - a + 1 + 2 L))                fold work without it
  lb       = ceil(log2(L))                              batch work
Certificates of the `checks s t g` predicate (t - 1 bounds the successes):
  small    s = 1,  t = ceil((n - a - 1) / 2) + 2,  its own g
  wide     s as given, t = 8192 when that still fits g, else the least t
  tight    the largest s that keeps the query count, the least t, its own g
Johnson tangent (theorem `tangent`, used with L + 1 candidates):
  t0       = round((L + 1) a / n), the mean number of candidates on a row
  the proof needs (2 t0 - 1)(L + 1) a > n t0^2 + (L + 1) L o; the margin is
  printed in the comment above `tangent`.
DEEP sample count (theorem `fixture`): the default schedule's bits
  128 + 3 (128 + ceil(log2 default_list)) + 2 ceil(log2(default_bad + 1))
  divided, rounding up, by 128 - half_log at the first and the last fold.
Geometry (`geometry5`): N = 8 d, 4 d, 2 d, d coefficients after each fold,
  with the base file's lane counts and DEEP depths, which need
  8 d <= 2^16 and d <= 2^13 (rows per lane of a 2^19-row tree at rate 2^-6).
"""
import argparse
import re
import sys
from math import isqrt
from pathlib import Path


def ceil_log2(x):
    return (x - 1).bit_length()


def default_johnson(n, rate_log, slack=8):
    """`default_johnson` of the Rust: (bad positions, list)."""
    def ceil_sqrt(x):
        r = isqrt(x)
        return r + (r * r != x)
    root = ceil_sqrt((n * n) << (2 * slack - rate_log))
    bad = ((((1 << slack) - 1) * n) - root) >> slack
    num = ceil_sqrt(1 << (6 * slack + 2 - rate_log)) - (1 << (2 * slack))
    den = (1 << (2 * slack + 2 - rate_log)) - 1
    return bad, -(-num // den)


def rounded_passes(n, agreement, k, bits):
    """`distinct_query_bounds` of the Rust, as `rounded`/`passes` in the file."""
    m, e = 1 << 64, 0
    for i in range(k):
        d = n - i
        v = (m * (agreement - i) + d - 1) // d
        shift = 64 - (v.bit_length() - 1)
        m, e = v << shift, e + shift
    return bits < e or (bits == e and m == 1 << 64)


def derive(log_rows, d, slack, s, queries, bits, rate_log, words):
    n = 1 << log_rows
    sq = n * d
    r = isqrt(sq)
    a = r + (r * r != sq) + -(-n // (1 << slack))
    o = d - 1
    L = n * (a - o) // (a * a - n * o)
    q = next(k for k in range(1, a) if rounded_passes(n, a, k, bits))
    if queries is not None and queries != q:
        sys.exit(f"the key has {q} queries at agreement {a}, not {queries}")
    last = a + 4 * s
    if not rounded_passes(n, last, q, bits):
        sys.exit(f"a raise of {s} rows costs a query: {q} fail at agreement {last}")
    assert not rounded_passes(n, last, q - 1, bits)
    k = (n - a + 1) // (s + 1)
    g = ceil_log2(k + 2 * L)
    g0 = ceil_log2(n - a + 1 + 2 * L)

    def least_t(raise_):
        return -(-(n - (a + raise_)) // (raise_ + 1)) + 2

    t_small = least_t(1)
    g_small = ceil_log2(t_small - 1 + 2 * L)
    t_wide = 8192
    if not (n - (a + s) <= (t_wide - 2) * (s + 1) and t_wide - 1 + 2 * L <= 1 << g):
        t_wide = least_t(s)
    assert t_wide - 1 + 2 * L <= 1 << g and n - (a + s) <= (t_wide - 2) * (s + 1)
    s_tight = s
    while rounded_passes(n, a + 4 * (s_tight + 1), q, bits):
        s_tight += 1
    t_tight = least_t(s_tight)
    g_tight = ceil_log2(t_tight - 1 + 2 * L)

    t0 = ((L + 1) * a + n // 2) // n
    margin = (2 * t0 - 1) * (L + 1) * a - (n * t0 * t0 + (L + 1) * L * o)
    if margin <= 0:
        sys.exit("no Johnson tangent point separates L + 1 candidates")

    dbad, dlist = default_johnson(n, rate_log)
    sample_bits = 128 + 3 * (128 + ceil_log2(dlist)) + 2 * ceil_log2(dbad + 1)
    half_first, half_last = log_rows - 3, log_rows - 6
    samples = [-(-sample_bits // (128 - h)) for h in (half_first, half_last)]
    if samples != [6, 6]:
        sys.exit(f"the folds take {samples} DEEP samples, and the file argues six")
    if not (8 * d <= 1 << 16 and d <= 1 << 13 and log_rows == 19):
        sys.exit("geometry5's lane counts and depths are those of a 2^19-row tree")
    lb = ceil_log2(L)
    assert k + 2 * L <= 1 << g and (1 << 128) * L ** 3 * (1 << 96) << 249 <= 1 << 768
    return dict(
        n=n, d=d, o=o, a=a, L=L, q=q, bits=bits, s=s, k=k, g=g, g0=g0, lb=lb,
        kb=ceil_log2(k), t_small=t_small, g_small=g_small, t_wide=t_wide,
        wb=ceil_log2(t_wide - 1), s_tight=s_tight, t_tight=t_tight, g_tight=g_tight,
        t0=t0, margin=margin, sample_bits=sample_bits, half_first=half_first,
        half_last=half_last, dlist_log=ceil_log2(dlist), dbad_log=ceil_log2(dbad + 1),
        words=words if words is not None else 16 * d - 3072,
    )


def rules(p):
    """(lines or None for every line, pattern, replacement). Patterns are
    written against the fixture's text."""
    n, a, L, d, o, k, g, s, q = (p[x] for x in "n a L d o k g s q".split())
    num = lambda x: rf"(?<![\d^]){x}(?!\d)"
    out = [
        # Header and comments.
        ([10], num(7175), str(k)),
        ([15], num(98975), str(p["words"])),
        ([15], num(102144), str(16 * d)),
        ([19, 361], num(6340), str(L)),
        ([358], num(57886), str(a)),
        ([358], r"A\+64 projected", f"A+{s} projected"),
        ([358], r"\+ 64\*j", f"+ {s}*j"),
        ([360, 70], num(6384), str(d)),
        ([380], r"k\*\(A\+64\)", f"k*(A+{s})"),
        ([380], num(65), str(s + 1)),
        ([380], num(466403), str(n - a + 1)),
        ([612], r"a\+64\*j", f"a+{s}*j"),
        ([619], num(32768), str(1 << g)),
        ([127], num(35), str(q)),
        ([928], num(700), str(p["t0"])),
        ([929], num(6341), str(L + 1)),
        ([929], num(18254), str(p["margin"])),
        ([1338], num(6384), str(d)),
        # Definitions.
        ([43], num(524288), str(n)),
        ([44], num(57886), str(a)),
        ([45], num(6340), str(L)),
        ([58], r"2\^111", f"2^{p['bits']}"),
        ([58], num(35), str(q)),
        ([58], num(34), str(q - 1)),
        ([138], num(111), str(p["bits"])),
        # Certificates of `checks`.
        ([60], r"checks 1 233203 18", f"checks 1 {p['t_small']} {p['g_small']}"),
        ([61, 645], r"checks 64 8192 15", f"checks {s} {p['t_wide']} {g}"),
        ([62], r"checks 80 5760 15", f"checks {p['s_tight']} {p['t_tight']} {p['g_tight']}"),
        ([63], r"8192-1 ≤ 2\^13 ∧ 8192-1\+2\*L = 20871",
         f"{p['t_wide']}-1 ≤ 2^{p['wb']} ∧ {p['t_wide']}-1+2*L = {p['t_wide'] - 1 + 2 * L}"),
        ([73], num(6383), str(o)),
        ([74], r"\(128 \+ 3\*\(128\+10\) \+ 2\*19\) = 580",
         f"(128 + 3*(128+{p['dlist_log']}) + 2*{p['dbad_log']}) = {p['sample_bits']}"),
        ([75], r"\(580\+111\)/112 = 6 ∧ \(580\+114\)/115 = 6",
         f"({p['sample_bits']}+{127 - p['half_first']})/{128 - p['half_first']} = 6 ∧ "
         f"({p['sample_bits']}+{127 - p['half_last']})/{128 - p['half_last']} = 6"),
        ([140], r"passes 57890 35 = true ∧ passes 58142 35 = true",
         f"passes {a + 4} {q} = true ∧ passes {a + 4 * s} {q} = true"),
        ([141], r"passes 58142 34 = false ∧ passes 58206 35 = true",
         f"passes {a + 4 * s} {q - 1} = false ∧ passes {a + 4 * p['s_tight']} {q} = true"),
        ([645], r"passes \(a\+4\*64\) 35", f"passes (a+4*{s}) {q}"),
        ([646], r"passes \(a\+4\*64\) 34", f"passes (a+4*{s}) {q - 1}"),
        # The raise in the fold's statements and proofs.
        (None, r"a\+\(j\+1\)\*64", f"a+(j+1)*{s}"),
        (None, r"a\+j\*64", f"a+j*{s}"),
        ([300], r"\)\+64 by omega", f")+{s} by omega"),
        # Successful challenges and the work that covers them.
        ([249, 250, 521, 570, 622, 781, 1452, 1687, 1744], num(7175), str(k)),
        ([347], r"\(7175\+2\*L\)\*2\^128 ≤ 2\^15\*q ∧ 7175 ≤ 2\^13",
         f"({k}+2*L)*2^128 ≤ 2^{g}*q ∧ {k} ≤ 2^{p['kb']}"),
        ([348], r"4\*2\^19 - 4\*2\^15 = 1966080",
         f"4*2^{p['g0']} - 4*2^{g} = {4 * (1 << p['g0']) - 4 * (1 << g)}"),
        ([623, 781, 1452, 1687], r"2\^15\*q", f"2^{g}*q"),
        ([647], r"7175\+2\*L = 19855 ∧ 2\^15-19855 = 12913",
         f"{k}+2*L = {k + 2 * L} ∧ 2^{g}-{k + 2 * L} = {(1 << g) - (k + 2 * L)}"),
        ([648], r"4\*2\^15 = 131072 ∧ 16\*\(4\*2\^15\) = 4\*2\^19",
         f"4*2^{g} = {4 << g} ∧ {1 << (p['g0'] - g)}*(4*2^{g}) = 4*2^{p['g0']}"),
        ([1743], r"2\^49", f"2^{64 - g}"),
        # The batch work covers the list.
        ([606, 1542, 1617, 1678, 1753], r"2\^13\*q\^7", f"2^{p['lb']}*q^7"),
        ([1752], r"2\^51", f"2^{64 - p['lb']}"),
        # Johnson.
        ([931, 1024], num(1399), str(2 * p["t0"] - 1)),
        ([931, 1025, 1027], num(490000), str(p["t0"] ** 2)),
        ([937, 938, 941, 943, 945, 946], num(700), str(p["t0"])),
        ([1013, 1014, 1016, 1023, 1032], num(6341), str(L + 1)),
        ([1032], num(40201940), str((L + 1) * L)),
        ([978, 979, 986, 1010, 1042, 1062, 1368, 1371], num(6383), str(o)),
        # Lanes and geometry.
        ([1340, 1344, 1347, 1355, 1364, 1371, 1385, 1388, 1424], num(6384), str(d)),
        ([1382], num(51072), str(8 * d)),
        ([1383], num(25536), str(4 * d)),
        ([1384], num(12768), str(2 * d)),
    ]
    return out


# Every line of the base file that holds a geometry-dependent constant must be
# claimed by a rule, so a base file that moved is caught, not silently kept.
SENSITIVE = re.compile(
    r"(?<![\d^])(524288|57886|57890|58142|58206|6340|6341|6383|6384|7175|51072|25536|"
    r"12768|233203|5760|20871|19855|12913|1399|490000|40201940|18254|466403|98975|102144)(?!\d)"
)


def emit(base, p):
    lines = base.split("\n")
    claimed = set()
    for where, pattern, replacement in rules(p):
        hits = 0
        for i in (range(len(lines)) if where is None else [w - 1 for w in where]):
            new, count = re.subn(pattern, lambda _: replacement, lines[i])
            if count:
                lines[i], hits = new, hits + count
                claimed.add(i)
            elif where is not None:
                sys.exit(f"base line {i + 1} has no {pattern!r}: the base file moved")
        if not hits:
            sys.exit(f"no line has {pattern!r}: the base file moved")
    return "\n".join(lines), claimed


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--base", default=str(Path(__file__).with_name("Fold15.lean")))
    ap.add_argument("--log-rows", type=int, default=19)
    ap.add_argument("--lane-degree", type=int, required=True)
    ap.add_argument("--slack-log", type=int, default=14)
    ap.add_argument("--rate-log", type=int, default=6)
    ap.add_argument("--raise", dest="raise_", type=int, default=64)
    ap.add_argument("--queries", type=int)
    ap.add_argument("--query-bits", type=int, default=111)
    ap.add_argument("--words", type=int, help="occupied words, for the header comment")
    ap.add_argument("--table", action="store_true", help="print the constants and stop")
    args = ap.parse_args()
    p = derive(args.log_rows, args.lane_degree, args.slack_log, args.raise_,
               args.queries, args.query_bits, args.rate_log, args.words)
    if args.table:
        for key, value in p.items():
            print(f"{key:12} {value}")
        return
    base = Path(args.base).read_text()
    # The rules name the fixture's text. They are sound for another size only
    # if, at the fixture's own size, they change nothing.
    fixture = derive(19, 6384, 14, 64, 35, 111, 6, 98975)
    same, claimed = emit(base, fixture)
    if same != base:
        sys.exit("the rules do not reproduce the base file at the fixture's size")
    unclaimed = [i + 1 for i, line in enumerate(base.split("\n"))
                 if SENSITIVE.search(line) and i not in claimed]
    if unclaimed:
        sys.exit(f"base lines {unclaimed} hold a fixture constant that no rule covers")
    sys.stdout.write(emit(base, p)[0])


if __name__ == "__main__":
    main()
