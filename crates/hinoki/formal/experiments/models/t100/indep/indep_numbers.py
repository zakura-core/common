#!/usr/bin/env python3
"""Exact arithmetic for t100-indep.md (fractions; log2 printed to 3 decimals)."""
from fractions import Fraction as Fr
from math import comb, log2, exp
from itertools import combinations

def L(x): return float('-inf') if x == 0 else (log2(x.numerator) - log2(x.denominator) if isinstance(x, Fr) else log2(x))
F = 2**128

print("== 1. counts (Recovery stand-in) ==")
n0, n1, q0, q1 = 2**17, 2**16, 37, 28
nun = (n0 - q0) + (n1 - q1)
pairs = comb(n0 - q0, 2) + comb(n1 - q1, 2)
print("unopened leaves", nun, " same-tree pairs", pairs, "= 2^%.3f" % log2(pairs))

print("== 2. hash-input collisions (two-stage model H then XOF) ==")
for npre in (0, 2**10, 2**20):
    n = 219 + 64 + npre          # 219 finalisations of the BEEP run + up to 64 duplicate draws + pre-BEEP
    print("  n_fin = 219+64+%d : C(n,2)/2^256 = 2^%.2f" % (npre, L(Fr(comb(n, 2), 2**256))))
# more than 64 duplicate position draws in total: crude bound C(65+64,64) (64/2^16)^64
print("  Pr[> 64 duplicate position draws] <= 2^%.1f" % (log2(comb(129, 64)) + 64 * (log2(64) - 16)))

print("== 3. position draws ==")
for n, q in ((n0, q0), (n1, q1)):
    pnodup = Fr(1)
    for i in range(q): pnodup *= Fr(n - i, n)
    edraws = sum(Fr(n, n - i) for i in range(q))
    print("  n=2^%d q=%d: Pr[some duplicate raw draw] = 2^%.3f, E[#draws] = %.6f" % (log2(n), q, L(1 - pnodup), float(edraws)))
# exact check that 'insert masked uniform draws until count distinct' gives a uniform subset:
# domain size n, target q; absorbing chain on subsets, exact rationals.
def subset_law(n, q):
    from functools import lru_cache
    @lru_cache(None)
    def law(S):
        S = frozenset(S)
        if len(S) == q: return {S: Fr(1)}
        out = {}
        # conditional on leaving S (self-loops renormalised): next state uniform over S+{j}, j not in S
        for j in range(n):
            if j not in S:
                for T, p in law(tuple(sorted(S | {j}))).items():
                    out[T] = out.get(T, 0) + p * Fr(1, n - len(S))
        return out
    return law(())
for n, q in ((8, 3), (16, 4)):
    d = subset_law(n, q)
    assert len(d) == comb(n, q) and all(p == Fr(1, comb(n, q)) for p in d.values())
    print("  exact: domain %d, %d distinct -> uniform over all %d subsets" % (n, q, comb(n, q)))

print("== 4. mixer modulo bias: density ratio of pi's law to unbiased partial Fisher-Yates ==")
def bias(pads, words=2**15, lanes=128):
    avail = pads - pads // lanes
    blocks = (words - pads) // lanes          # mixed blocks if mixing starts at the pad boundary
    return avail, blocks
for pads, first_block in ((2048, 2560), (2560, 2560), (3072, 3072), (4096, 4096)):
    avail = pads - pads // 128
    blocks = (2**15 - first_block) // 128
    # exact upper bound on prod_i (1 + n_i/2^64), n_i = avail - i, over 128 lanes
    s = Fr(0)
    prod = Fr(1)
    for i in range(blocks):
        prod *= (1 + Fr(avail - i, 2**64))
    prod = prod ** 128
    maxdata = 2**15 - pads
    print("  pads %d: first mixed block at %d, %d mixed blocks, %d pads per lane; ratio - 1 <= 2^%.2f;"
          " data_words <= %d at packed_log 15 (stand-in 30100 %s)" %
          (pads, first_block, blocks, avail, L(prod - 1), maxdata, "fits" if 30100 <= maxdata else "DOES NOT FIT -> packed_log 16"))
    # Policy::new mask checks
    hidden = pads - (pads + 127) // 128
    print("     Policy::new checks: view_count 1136 <= %d: %s; ceil(data/128) <= %d" % (pads, 1136 <= pads, hidden))

print("== 5. tier-2 hash terms at d_x >= 2 ==")
g1 = Fr(nun, F); g2 = Fr(nun, F**2)
print("  gamma_1 (d>=1, position-free)  = 2^%.3f per query" % L(g1))
print("  gamma_2 (d>=2, position-free)  = 2^%.3f per query" % L(g2))
print("  gamma_2 (d>=2, position-bound) = 2^%.3f per query" % L(Fr(1, F**2)))
print("  delta at pair rank >= 1 = 2^%.3f ; at pair rank >= 2 = 2^%.3f" % (L(Fr(pairs, F)), L(Fr(pairs, F**2))))
ntot = n0 + n1
print("  salted reference n(n-1+q)/2^256, n = %d: per query 2^%.3f, constant 2^%.3f" %
      (ntot, L(Fr(ntot, 2**256)), L(Fr(ntot * (ntot - 1), 2**256))))
nS = (2047 - q0) + (255 - q1)
print("  L9: n_S <= %d, n_S + |I| <= %d; constant term (n_S+|I|) gamma_2 = 2^%.3f (pos-free), 2^%.3f (pos-bound)" %
      (nS, nS + 65, L((nS + 65) * g2), L(Fr(nS + 65, F**2))))
k0fail = Fr(2, F - 1) ** 8
print("  Lemma K: 2^-k0 <= 2^-256 + (2/(2^128-1))^8 = 2^-256 (1 + 2^%.1f)" % (L(k0fail) + 256))
for Q in (2**64, 2**100, 2**128):
    print("  Q = 2^%d: Q*gamma_2 = 2^%.2f (pos-free), 2^%.2f (pos-bound); with d>=1 only: 2^%.2f" %
          (log2(Q), L(Q * g2), L(Fr(Q, F**2)), L(Q * g1)))
print("  largest #pairs with pair rank 1 compatible with a 2^-100 constant: 2^28")

print("== 6. challenge inventory ==")
print("  Pr[x_0 = 0] = 2^-128 ; (N) fails <= 14/(2^128-1) = 2^%.2f" % L(Fr(14, F - 1)))
