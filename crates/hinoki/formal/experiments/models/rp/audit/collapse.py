#!/usr/bin/env python3
# Pad collapses under rule P_80 at N = 2^13 (29 mixed blocks, 8 level-1 lane groups, 16 final lanes per group, 1778 candidates per final lane):
# j mixed words with all 16 j coordinates on a set T of c selectable pads. Measured rule (fit, 31 shapes): leak = max(0, j - 44 - c).
# Upper bounds under the ideal law. Per final lane, m words of one lane group (distinct blocks) inject into T: <= (c)_m/(1778)_m
# (the exclusion "pad mod 128 != lane" only lowers it). log2 throughout.
from math import comb, log2, lgamma, log
import numpy as np
NB, CAND, SP = 29, 1778, 1792
def lff(c, m): return sum(log2(c - t) for t in range(m))            # log2 (c)_m, m <= c
def lane(c, m): return lff(c, m) - lff(CAND, m) if m <= c else -np.inf
def ladd(a, b): return np.logaddexp2(a, b)
def conv(p, q):
    r = np.full(len(p) + len(q) - 1, -np.inf)
    for i, a in enumerate(p):
        if a == -np.inf: continue
        r[i:i + len(q)] = ladd(r[i:i + len(q)], a + q)
    return r
best = None; tot = -np.inf; rows = []
for c in range(1, 188):
    j = c + 45
    g = np.array([log2(comb(NB, m)) + 16 * lane(c, m) if m <= min(NB, c) else -np.inf for m in range(NB + 1)])   # with multiplicity
    f = np.array([16 * lane(c, m) if m <= min(NB, c) else -np.inf for m in range(NB + 1)])                        # one configuration
    # best single configuration: max-plus 8-fold
    mp = np.array([0.0]); 
    for _ in range(8):
        r = np.full(len(mp) + NB, -np.inf)
        for i, a in enumerate(mp):
            if a > -np.inf: r[i:i + NB + 1] = np.maximum(r[i:i + NB + 1], a + f)
        mp = r
    sp = np.array([0.0])
    for _ in range(8): sp = conv(sp, g)
    if j >= len(sp) or sp[j] == -np.inf: continue
    u = log2(comb(SP, c)) + sp[j]
    rows.append((c, j, mp[j], u)); tot = ladd(tot, u)
for c, j, one, u in rows:
    if c in (7, 8, 11, 19, 20, 30) or one == max(r[2] for r in rows) or u == max(r[3] for r in rows):
        print(f" c={c:3d} pads, j={j:3d} words: most probable single configuration <= 2^{one:.1f}; union over all configurations <= 2^{u:.1f}")
print(f" union over all c (every collapse of c + 45 words onto c pads, hence of more): <= 2^{tot:.1f}")
# the note's two figures, for comparison
print(" note: W(52,7) as 7x7+3 with pad residues in the 8th group: 2^-7485.1 fixed; 7,7,7,7,6,6,6,6 fixed (upper bound):", round(4 * 16 * lane(7, 7) + 4 * 16 * lane(7, 6), 1))
