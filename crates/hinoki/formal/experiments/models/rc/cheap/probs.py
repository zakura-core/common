#!/usr/bin/env python3
# probs.py (rc-cheap): exact / outward-rounded numbers of the note.
from fractions import Fraction as Fr
from math import comb, log2, lgamma, log, exp
Q = 2**128; rho = Fr(1, Q - 1)
def l2(x): return log2(x.numerator) - log2(x.denominator) if isinstance(x, Fr) else log2(x)
print("== residuals (challenge and scale side), N = 2^13")
for name, c in [("KS13 chain without the W51 minor: 13+3318+15+44+1343+13", 13+3318+15+44+1343+13), ("with (N) checked by RC13: 3318+15+44+1343+13", 3318+15+44+1343+13)]:
    print(f"  {name} = {c}: c*rho = 2^{l2(c*rho):.4f}")
# Zippel pass-rate bound: individual degree 511 in each level-0 point (one row, entries X_a, a <= 511), 7*63 = 441 in each level-1 point
p = Fr(1)
for i in range(58): p *= Fr(8192 - i - 511, 8192 - i)
for i in range(33): p *= Fr(8192 - i - 441, 8192 - i)
pz = p * (1 - 12045 * rho) - 13 * rho
print(f"== Lemma PASS: Pr[RC13 passes] >= prod(1-511/(8192-i))_58 * prod(1-441/(8192-i))_33 * (1-12045 rho) - 13 rho = 2^{l2(pz):.4f}")
c = 3318+15+44+1343+13
pm = Fr(1, 2**319)   # Theorem P at 29 blocks, with the sampler factor (rulep.md B3)
print(f"   rule P_80 + RC13: joint residual {c} rho + 2^-319 = 2^{l2(c*rho+pm):.4f}; conditional on pass (rigorous floor) <= 2^{l2((c*rho+pm)/pz):.4f}")
# M13 under the stock mixer: Hall-violator sum.  i pad words, j mixed words, tau = i+j-1 neighbours, 16 i <= tau, 2 tau - 16 i <= 16 j
def lcomb(n, k): return (lgamma(n+1) - lgamma(k+1) - lgamma(n-k+1)) / log(2) if 0 <= k <= n else float("-inf")
def hall13(sres=1270, cand=3048, npadw=112, nmix=232, right=1792):
    tot = 0.0; lead = None
    for j in range(1, nmix + 1):
        for i in range(0, npadw + 1):
            tau = i + j - 1
            if 16 * i > tau: break
            if 2 * tau - 16 * i > 16 * j: continue
            if tau > right: continue
            t = min(sres + tau, cand)
            lg = lcomb(npadw, i) + lcomb(nmix, j) + lcomb(right - 16 * i, tau - 16 * i) + 16 * j * log2(t / cand)
            lg = min(lg, 0.0) + 1e-9   # outward
            tot += 2.0 ** lg
            if (i, j) == (0, 1): lead = lg
    return log2(tot), lead
tot, lead = hall13()
exact_lead = 232 * Fr(1270, 3048) ** 16
print(f"== M13, stock mixer (ideal law): Pr[no saturating matching] <= Hall sum = 2^{tot:.4f}; leading term 232 (1270/3048)^16 = 2^{l2(exact_lead):.4f} (exact)")
beta = exp(3712 * 3048 / 2**64) - 1
print(f"   sampler factor 1 + beta, beta <= exp(3712*3048/2^64) - 1 = 2^{log2(beta):.2f}")
# exact probability of at least one dead word is at least (Bonferroni) and at most (union):
pd = Fr(1)
# one word: 16 coordinates in 16 distinct final lanes, each uniform on 3048 candidates of which 1270 are < 1280 (first draw of an injection: exact for one coordinate per lane)
pw = Fr(1270, 3048) ** 16
print(f"   Pr[a given mixed word is dead] = (1270/3048)^16 = 2^{l2(pw):.4f}; expected dead words = 2^{l2(232*pw):.4f} = 1/{float(1/(232*pw)):.0f}")
pzs = pz - Fr(2) ** -12   # crude: subtract an upper bound of the M13 failure
print(f"== stock + M13 + RC13: joint residual {c} rho = 2^{l2(c*rho):.4f}; Pr[both pass] >= 2^{l2(pz - 2.0**tot if False else pz - Fr(int(2**(tot+60)), 2**60)):.4f}; conditional <= 2^{l2(c*rho/(pz - Fr(int(2**(tot+60))+1, 2**60))):.4f}")
print("== seven large circuits, stock mixer + M16 (Theorem U graph): residual c_U rho")
for d, cU in [(30916, 28263), (34525, 26583), (51931, 18423), (62280, 13563), (69332, 41731), (100656, 27031), (114581, 20491)]:
    pf = 2.0 ** (-17.1211 if d < 65000 else -16.8711)
    print(f"  {d}: c_U = {cU}: 2^{l2(cU*rho):.4f}; conditional on pass (pass >= 1 - 2^{log2(pf):.2f}): 2^{l2(cU*rho) - log2(1 - pf*1.0000001):.4f}")
# position events
def hyp_ge(n_low, tot, draws, k):
    return sum(Fr(comb(n_low, x) * comb(tot - n_low, draws - x), comb(tot, draws)) for x in range(k, min(n_low, draws) + 1))
for (nl, k) in [(256, 56), (64, 58), (64, 56), (64, 54), (64, 52), (64, 50), (64, 48), (64, 40), (128, 58), (128, 56)]:
    print(f"== Pr[at least {k} of the 58 level-0 positions below {nl}] = 2^{l2(hyp_ge(nl, 8192, 58, k)):.2f}")
