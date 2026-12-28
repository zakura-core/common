# rp-hybrid: toy check of the union bound of Theorem P-hyb (same structure, small sizes), Monte Carlo against the formula.
# final lanes L, word = w coordinates (L/w words per block), SP selectable pads (SP/L per residue), private reserve not modelled
# (under the rule no coordinate lands there). Left: npw pad words, the words of the K_mix blocks, the other blocks. t = max over K_mix of size kappa.
import random, itertools, sys
from math import comb
from fractions import Fraction as Fr
def bound(L, w, SP, B, kappa, npw, t):
    CAND = SP - SP//L; wpb = L//w; s = Fr(0)
    for i in range(npw+1):
        for j in range(wpb*kappa+1):
            for h in range(B - (j + wpb - 1)//wpb + 1):
                tau = i + j + h - t; E = w*j + L*h
                if i + j + h == 0 or tau < max(w*i, 1) or tau > SP or 2*tau - w*i > E: continue
                s += comb(npw, i)*comb(wpb*B, j)*comb(B - (j + wpb - 1)//wpb, h)*comb(SP - w*i, tau - w*i)*min(Fr(1), Fr(tau, CAND)**E)
    return s
def maxmatch(adj, nR):
    mr = [-1]*nR
    def aug(u, seen):
        for v in adj[u]:
            if v in seen: continue
            seen.add(v)
            if mr[v] < 0 or aug(mr[v], seen): mr[v] = u; return True
        return False
    return sum(aug(u, set()) for u in range(len(adj)))
def sample(L, w, SP, B, kappa, npw, rng):
    pi = {}
    for lam in range(L):
        cand = [p for p in range(SP) if p % L != lam]
        ch = rng.sample(cand, B)
        for b in range(B): pi[(b, lam)] = ch[b]
    best = 0; wpb = L//w
    for K in itertools.combinations(range(B), kappa):
        adj = [[a*w + l for l in range(w)] for a in range(npw)]
        for b in range(B):
            if b in K:
                for ww in range(wpb): adj.append([pi[(b, ww*w + l)] for l in range(w)])
            else: adj.append([pi[(b, lam)] for lam in range(L)])
        best = max(best, len(adj) - maxmatch(adj, SP))
    return best
rng = random.Random(12345)
for (L, w, SP, B, kappa, npw, n) in [(4, 2, 8, 2, 1, 1, 200000), (4, 2, 8, 2, 2, 0, 200000), (4, 2, 12, 2, 2, 2, 200000), (8, 2, 16, 2, 1, 2, 100000), (4, 1, 8, 3, 1, 2, 100000), (4, 2, 16, 3, 2, 3, 100000)]:
    cnt = {1: 0, 2: 0}
    for _ in range(n):
        d = sample(L, w, SP, B, kappa, npw, rng)
        for t in cnt:
            if d >= t: cnt[t] += 1
    print(f"L={L} w={w} SP={SP} B={B} kappa={kappa} npw={npw}: " + " ; ".join(f"t>={t}: MC {cnt[t]/n:.5f} bound {float(bound(L, w, SP, B, kappa, npw, t)):.5f} {'OK' if cnt[t]/n <= float(bound(L, w, SP, B, kappa, npw, t)) else 'VIOLATION'}" for t in cnt), flush=True)
