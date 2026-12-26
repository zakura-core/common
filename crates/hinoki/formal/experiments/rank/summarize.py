#!/usr/bin/env python3
"""Aggregate `mode=scan` / `mode=pairs` logs of the rank experiment.

Usage: python3 summarize.py logs/r2_scan_recovery_seed2000_part*.log
Only trials whose three lines (header, L0, L1) are complete are counted, so
logs of interrupted runs can be aggregated.
"""
import re, sys, collections, ast

head = re.compile(r"^trial (\d+) seed (\d+): proof=(\d+)B siblings=\[(\d+), (\d+)\] functionals=(\d+) "
                  r"pad-rank=(\d+) kernel-dim=(\d+) leak-dim=(\d+) \| min-pos L0=(\d+) L1=(\d+) \| L0<16:(\d+)")
lvl = re.compile(r"^   L([01]): unopened=(\d+) rank-hist=(\[.*?\]) S=(\d+) B=(\d+) undet=(\d+) \| nodes=(\d+) "
                 r"\(leaf-level (\d+)\) hid=(\d+) pub=(\d+) bad=(\d+) hid-with-B=(\d+)")

n = 0
seen = set()
pad = collections.Counter()
leak = collections.Counter()
low16 = 0
max_sib = [0, 0]
agg = [dict(unopened=0, hist=collections.Counter(), S=0, B=0, undet=0, nodes=0, leafnodes=0, pub=0, bad=0, tol=0,
            nongeneric=0) for _ in range(2)]
for path in sys.argv[1:]:
    lines = open(path).read().split("\n")
    for i, line in enumerate(lines):
        m = head.match(line)
        if not m or i + 2 >= len(lines):
            continue
        l0, l1 = lvl.match(lines[i + 1]), lvl.match(lines[i + 2])
        if not (l0 and l1):
            continue
        key = (path.split("_part")[0], m.group(1), m.group(2))
        assert key not in seen, key
        seen.add(key)
        n += 1
        pad[int(m.group(7))] += 1
        leak[int(m.group(9))] += 1
        low16 += int(m.group(12)) > 0
        for L, g in enumerate((l0, l1)):
            a = agg[L]
            max_sib[L] = max(max_sib[L], int(m.group(4 + L)))
            a["unopened"] += int(g.group(2))
            h = ast.literal_eval(g.group(3))
            for d, c in h:
                a["hist"][d] += c
            a["nongeneric"] += len(h) > 1
            a["S"] += int(g.group(4)); a["B"] += int(g.group(5)); a["undet"] += int(g.group(6))
            a["nodes"] += int(g.group(7)); a["leafnodes"] += int(g.group(8))
            a["pub"] += int(g.group(10)); a["bad"] += int(g.group(11)); a["tol"] += int(g.group(12))

print(f"complete transcripts: {n}")
print(f"pad-rank -> transcripts: {dict(sorted(pad.items()))}")
print(f"leak-dim -> transcripts: {dict(sorted(leak.items()))}")
print(f"transcripts with a level-0 position below 16: {low16}")
print(f"max sibling digests per proof: L0 {max_sib[0]}, L1 {max_sib[1]}")
for L, a in enumerate(agg):
    print(f"L{L}: unopened leaves {a['unopened']}; kernel rank -> leaves {dict(sorted(a['hist'].items()))}; "
          f"S {a['S']}; B {a['B']}; undetermined {a['undet']}; transcripts with more than one rank value {a['nongeneric']}")
    print(f"    sibling nodes {a['nodes']} (leaf-level {a['leafnodes']}); pub {a['pub']}; bad {a['bad']}; hid-with-B {a['tol']}")
bad = sum(a["B"] + a["undet"] for a in agg)
if n and bad == 0 and leak.get(0, 0) == n:
    print(f"zero transcripts with a class-B or undetermined row in {n}: "
          f"one-sided 95% upper confidence bound 1 - 0.05^(1/n) = {1 - 0.05 ** (1 / n):.5f}")
