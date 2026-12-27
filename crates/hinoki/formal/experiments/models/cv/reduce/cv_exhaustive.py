#!/usr/bin/env python3
"""Exhaustive check of the linear-algebra core of cv-reduce.md (Lemma 5.1, 5.2, 5.4) over GF(2)
and GF(4), on random small instances (V, G, iota, q).

For each instance:
  CVc   compensation form:  V iota(ker q) inside V G(R)
  CVr   row form:           every c with c V G = 0 has c V iota in span(q)
  IND   distribution form:  for all D1, D2 with <q,D1> = <q,D2>, the multiset {V(iota D1 + G r)} equals
                            {V(iota D2 + G r)} (r over all pads)
  SIM   simulator:          for every D, the law of V(iota D + G r) equals the law of V(iota D* + G r'),
                            D* = stand-in with <q,D*> = <q,D>  (q has last coordinate 1, D* = t e_last)
Asserts CVc == CVr == IND == SIM on every instance, and reports how many instances satisfy / violate CV,
and for the violating ones the largest statistical distance between real and simulated views (must be > 0)
together with the leaked functional (a c with c V G = 0 and c V iota not in span q).
"""
import itertools, random, sys
from collections import Counter

class GF:
    def __init__(s, q):
        s.q = q
        if q == 2:
            s.add = lambda a, b: a ^ b; s.mul = lambda a, b: a & b
        elif q == 4:  # GF(4) = {0,1,w,w+1}, w^2 = w+1, elements 0..3 as bit pairs
            T = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
            s.add = lambda a, b: a ^ b; s.mul = lambda a, b: T[a][b]
    def dot(s, u, v):
        r = 0
        for a, b in zip(u, v): r = s.add(r, s.mul(a, b))
        return r
    def mv(s, A, v): return tuple(s.dot(row, v) for row in A)
    def vadd(s, u, v): return tuple(s.add(a, b) for a, b in zip(u, v))
    def vecs(s, n): return list(itertools.product(range(s.q), repeat=n))

def run(q_, nR, nD, nM, nY, trials, seed):
    F = GF(q_); rnd = random.Random(seed)
    stats = Counter(); worst = 0.0
    for _ in range(trials):
        # sparse-ish random matrices so that both CV and not-CV occur often
        dens = rnd.choice([0.3, 0.5, 0.8])
        rm = lambda r, c: [[rnd.randrange(1, q_) if rnd.random() < dens else 0 for _ in range(c)] for _ in range(r)]
        V = rm(nY, nM); G = rm(nM, nR); I = rm(nM, nD)
        q = [rnd.randrange(q_) for _ in range(nD - 1)] + [1]          # last weight 1 as in the protocol
        Rs = F.vecs(nR); Ds = F.vecs(nD); Ys = F.vecs(nY)
        VG = {F.mv(V, F.mv(G, r)) for r in Rs}                        # image of V G
        VI = {D: F.mv(V, F.mv(I, D)) for D in Ds}
        kerq = [D for D in Ds if F.dot(q, D) == 0]
        CVc = all(VI[d] in VG for d in kerq)
        # row form
        CVr = True; leak = None
        for c in Ys:
            if all(F.dot(c, y) == 0 for y in VG):
                # functional g(D) = c . V iota D ; in span(q) iff vanishes on ker q (Lemma) -- test directly
                g = [F.dot(c, VI[tuple(1 if j == i else 0 for j in range(nD))]) for i in range(nD)]
                if not any(all(g[i] == F.mul(lam, q[i]) for i in range(nD)) for lam in range(q_)):
                    CVr = False; leak = (c, g)
        law = {D: Counter(F.vadd(VI[D], y) for y in (F.mv(V, F.mv(G, r)) for r in Rs)) for D in Ds}
        IND = all(law[D1] == law[D2] for D1 in Ds for D2 in Ds if F.dot(q, D1) == F.dot(q, D2))
        SIM = True; sd_max = 0.0
        for D in Ds:
            t = F.dot(q, D); Dstar = tuple([0] * (nD - 1) + [t])
            if law[D] != law[Dstar]:
                SIM = False
                sd = sum(abs(law[D][y] - law[Dstar][y]) for y in Ys) / (2 * len(Rs))
                sd_max = max(sd_max, sd)
        assert CVc == CVr == IND == SIM, (CVc, CVr, IND, SIM)
        if not CVc:
            assert sd_max > 0 and leak is not None
            # on failure the two laws are uniform on DIFFERENT cosets of im(VG): disjoint supports, SD = 1
            assert abs(sd_max - 1.0) < 1e-12, sd_max
            worst = max(worst, sd_max)
        stats[CVc] += 1
    print(f"GF({q_}) dims R={nR} D={nD} M={nM} Y={nY}: {trials} instances, CV holds {stats[True]}, fails {stats[False]}; "
          f"all four forms agree on every instance; on every failing instance some D has SD(real, sim) = 1")

run(2, 3, 4, 6, 4, 3000, 1)
run(2, 2, 4, 5, 3, 3000, 2)
run(2, 4, 3, 6, 5, 2000, 3)
run(4, 2, 3, 4, 3, 1500, 4)
run(4, 3, 2, 4, 3, 1500, 5)
print("OK")
