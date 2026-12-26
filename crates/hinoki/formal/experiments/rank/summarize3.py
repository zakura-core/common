#!/usr/bin/env python3
"""Round 3: one line per group of r3-inst instances with equal parameters.

usage: python3 summarize3.py logs/r3_*.log
"""
import re
import sys
from collections import OrderedDict

groups = OrderedDict()
for path in sys.argv[1:]:
    label = None
    cur = None
    args = ""
    for line in open(path):
        m = re.match(r"# args: (.*)", line)
        if m:
            # the command line without mode, seed, trial counts
            args = " ".join(t for t in m.group(1).split() if not re.match(r"(mode|seed|trials|first)=", t))
            continue
        m = re.match(r"inst trial \d+ seed \d+: (.*)", line)
        if m:
            label = (path.split("/")[-1], args or "(generic)")
            cur = groups.setdefault(label, {"n": 0, "rank": {}, "deficit": {}, "leak": {}, "pin": {}, "d": [{}, {}], "S": [0, 0], "B": [0, 0], "U": [0, 0], "mina": [10**9, 10**9]})
            cur["n"] += 1
            continue
        if cur is None:
            continue
        m = re.search(r"pad-rank=(\d+) kernel-dim=\d+ leak-dim=(\d+) .* extra deficit (-?\d+) \| pinned pads: given data (\d+) .*in the clear (\d+)", line)
        if m:
            for key, val in (("rank", m.group(1)), ("leak", m.group(2)), ("deficit", m.group(3)), ("pin", m.group(4) + "/" + m.group(5))):
                cur[key][val] = cur[key].get(val, 0) + 1
            continue
        m = re.search(r"L(\d): unopened=\d+ d-hist=\[(.*?)\] S=(\d+) B=(\d+) undet=(\d+) \| min a' = pad-rank \+ min d = (\d+)", line)
        if m:
            lv = int(m.group(1))
            for d, c in re.findall(r"\((\d+), (\d+)\)", m.group(2)):
                cur["d"][lv][int(d)] = cur["d"][lv].get(int(d), 0) + int(c)
            cur["S"][lv] += int(m.group(3))
            cur["B"][lv] += int(m.group(4))
            cur["U"][lv] += int(m.group(5))
            cur["mina"][lv] = min(cur["mina"][lv], int(m.group(6)))

def short(d):
    items = sorted(d.items())
    if len(items) > 4:
        items = items[:3] + [("..", "")] + items[-1:]
    return ",".join(f"{k}:{v}" if v != "" else str(k) for k, v in items)

last = None
for (path, label), g in groups.items():
    if path != last:
        print(f"\n== {path}")
        print("parameters | n | pad-rank:count | extra deficit | leak-dim | pinned given-data/clear | L0 d:rows | L1 d:rows | S L0/L1 | B L0/L1 | undet L0/L1 | min a' L0/L1")
        last = path
    print(f"{label} | {g['n']} | {short(g['rank'])} | {short(g['deficit'])} | {short(g['leak'])} | {short(g['pin'])} | {short(g['d'][0])} | {short(g['d'][1])} | {g['S'][0]}/{g['S'][1]} | {g['B'][0]}/{g['B'][1]} | {g['U'][0]}/{g['U'][1]} | {g['mina'][0]}/{g['mina'][1]}")
