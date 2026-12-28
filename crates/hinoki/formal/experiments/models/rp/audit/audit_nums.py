#!/usr/bin/env python3
# Final-audit recomputation of the headline numbers of rule P_80. Own code; exact rationals where stated.
from fractions import Fraction as Fr
from math import comb, log2, lgamma, log, exp, ceil
import numpy as np, sys

def lg2(x):  # log2 of a positive Fraction, exact enough (uses integer bit lengths)
    n, d = x.numerator, x.denominator
    sh = max(n.bit_length(), d.bit_length()) - 900
    if sh > 0: n >>= sh; d >>= sh   # relative error 2^-800
    return log2(n) - log2(d) if n.bit_length() < 1000 and d.bit_length() < 1000 else None
def LG(x):
    n, d = x.numerator, x.denominator
    def l(v):
        b = v.bit_length()
        return (b - 60) + log2(v >> (b - 60)) if b > 60 else log2(v)
    return l(n) - l(d)

Q = 2**128; rho = Fr(1, Q - 1)
PAD, RES, LANES = 3072, 1280, 128
SP = PAD - RES
print("== candidates")
for lanes in (128, 256):
    cs = {sum(1 for p in range(RES, PAD) if p % lanes != lam) for lam in range(lanes)}
    print(" final lanes", lanes, "candidate counts over all lanes:", cs, " formula", SP - -(-SP // lanes))
CAND = 1778

circ = [("ks-auth", 13, 3692), ("JS2", 16, 30916), ("OrchRec", 16, 34525), ("SapRec", 16, 51931), ("pay1", 16, 62280),
        ("JS5", 17, 69332), ("pay2", 17, 100656), ("ksv", 17, 114581)]
print("== layout")
lay = {}
for name, n, data in circ:
    N = 1 << max(n if n != 16 else 15, (data + PAD - 1).bit_length())
    assert N == 1 << n, (name, N)
    NB = N // 128; first_block = (N - data) // 128; B = NB - first_block
    assert B == -(-data // 128)
    lay[data] = (N, NB, first_block, B)
    print(f" {name:8s} N=2^{n} data={data} kb={first_block} B={B} room={N - data - PAD} guard_ok={B <= CAND}")

print("== p_priv (Lean's pPriv: sum over i<=n, j<=8kmax, h<=NMB), n=112, CAND=1778")
LF = np.concatenate([[0.0], np.cumsum(np.log2(np.arange(1, 20000, dtype=np.float64)))])  # log2 k!
def lchoose(n, k):
    n = np.asarray(n, dtype=np.int64); k = np.asarray(k, dtype=np.int64)
    return LF[n] - LF[k] - LF[n - k]
def logsumexp(x):
    x = np.asarray(x, dtype=np.float64); m = x.max()
    if not np.isfinite(m): return m
    return m + np.log(np.exp(x - m).sum())
def ppriv_log2(n, NMB, kmax, CAND):
    tot = []
    h = np.arange(0, NMB + 1)
    for i in range(0, n + 1):
        ci = log2(comb(n, i))
        j = np.arange(0, 8 * kmax + 1)[:, None]
        hh = h[None, :]
        tau = i + j + hh - 1
        E = 16 * j + 128 * hh
        valid = (i + j + hh >= 1) & (16 * i <= tau) & (2 * tau <= 16 * i + E) & (j <= 8 * NMB) \
                & (hh <= NMB - (j + 7) // 8) & (tau - 16 * i <= 16 * n - 16 * i)
        if not valid.any(): continue
        with np.errstate(divide='ignore', invalid='ignore'):
            t = ci + lchoose(8 * NMB, np.minimum(j, 8 * NMB)) + lchoose(np.maximum(NMB - (j + 7) // 8, 0), np.minimum(hh, np.maximum(NMB - (j + 7) // 8, 0))) \
                + lchoose(16 * n - 16 * i, np.clip(tau - 16 * i, 0, 16 * n - 16 * i)) \
                + np.minimum(0.0, E * (np.log2(np.maximum(tau, 1e-300)) - log2(CAND)))
        t = np.where(valid, t, -np.inf)
        # tau = 0 with E > 0 gives probability 0
        t = np.where(valid & (tau == 0) & (E > 0), -np.inf, t)
        tot.append(logsumexp(t * log(2)) / log(2))
    return logsumexp(np.array(tot) * log(2)) / log(2)
rows = [(3692, 29, 29), (30916, 242, 128), (34525, 270, 128), (51931, 406, 128), (62280, 487, 128),
        (69332, 542, 96), (100656, 787, 96), (114581, 896, 96)]
claimed = {3692: 319.956, 30916: 313.828, 34525: 313.512, 51931: 312.335, 62280: 311.810, 69332: 311.501, 100656: 310.425, 114581: 310.051}
pp = {}
for data, NMB, kmax in rows:
    assert lay[data][3] == NMB
    lead = Fr(comb(8 * NMB, 2) * SP, CAND**32)
    full = ppriv_log2(112, NMB, kmax, CAND)
    tailbound = Fr(113 * (8 * kmax + 1) * (NMB + 1), 2**400)   # Lean pPriv_le_A/B
    ub = lead + tailbound
    ok = ub**1000 <= Fr(1, 2**int(round(claimed[data] * 1000)))   # the inequality table_* asserts, exact integers
    pp[data] = ub
    print(f" data={data:6d} NMB={NMB:3d} kmax={kmax:3d} lead(exact)=2^{LG(lead):.5f} full(float)=2^{full:.5f} lead+tail(exact)=2^{LG(ub):.5f} table<=2^-{claimed[data]} exact check: {ok}  groups(F)={112 + 8 * (84 if data < 65536 else 86) + NMB - (84 if data < 65536 else 86)}")
for (NMB, kmax, e) in [(896, 96, 310), (487, 128, 311), (29, 96, 319)]:
    ub = Fr(comb(8 * NMB, 2) * SP, CAND**32) + Fr(113 * (8 * kmax + 1) * (NMB + 1), 2**400)
    print(f" num_{NMB}: lead+tail <= 2^-{e}: {ub <= Fr(1, 2**e)}   (2^{LG(ub):.4f}); tail term alone 2^{LG(Fr(113 * (8 * kmax + 1) * (NMB + 1), 2**400)):.2f}")
print(" void cases (float):", [(a, b, round(ppriv_log2(112, a, b, CAND), 2)) for a, b in [(896, 128), (1000, 96)]])

print("== sampler factor")
for B in (896, 487, 29):
    x = 128 * B * 1778 / 2**64
    print(f" B={B}: exp(128*B*1778/2^64)-1 = 2^{log2(x):.2f}")
samp = {16: 1 + Fr(1, 2**36), 17: 1 + Fr(1, 2**36), 13: 1 + Fr(1, 2**41)}

print("== c_P and totals (exact rationals)")
def cP(n, kb):
    if n == 16: degA, kappa = 62 * (2 * 16 + 6 * 8 + 6 * 4 + 6 * 2 + 5), 108 - 24
    else: degA, kappa = 63 * (2 * 16 + 6 * 8 + 6 * 4 + 6 * 2 + 6), 110 - 24
    N_ = 1 + 6 * 2
    B7 = (kb + kappa - 1) * (2 * 16 + 2 * 8 + 3 * 4)
    rest = 13 * 3 + 5 * 3 + 18 + 1 + 1
    return N_ + degA + B7 + rest, degA, kappa
nrows = {13: 1344, 16: 1438, 17: 1954}
doc_tot = {30916: (30219, 113.11), 34525: (28539, 113.19), 51931: (20379, 113.68), 62280: (15519, 114.07),
           69332: (43759, 112.58), 100656: (29059, 113.17), 114581: (22519, 113.54)}
for name, n, data in circ[1:]:
    N, NB, kb, B = lay[data]
    c, degA, kappa = cP(n, kb)
    k = nrows[n] - 1
    tot = (c + k + 13) * rho + samp[n] * pp[data]
    assert B >= kappa
    print(f" {name:8s} data={data} kb={kb} c_P={c} k={k} c_P+k+13={c + k + 13} (doc {doc_tot[data][0]})  total=2^{LG(tot):.4f}  <=2^-{doc_tot[data][1]}: {tot <= Fr(2)**0 and LG(tot) <= -doc_tot[data][1]}   hybrid tier1 c_P*rho=2^{LG(c * rho):.3f}")
    # exact check of the two-decimal bound: tot^100 <= 2^-(100*t)
    t100 = int(round(doc_tot[data][1] * 100))
    assert tot**100 <= Fr(1, 2**t100), data
    assert not tot**100 <= Fr(1, 2**(t100 + 1)), data   # and the printed digit is tight
print(" exact: every total^100 <= 2^-(100 t) with the documented t, and not with t + 0.01")

print("== N = 2^13")
A80 = 79 * (2 + 5 + 5 * 4 + 5 * 2 + 5); A80u = 79 * (2 * 16 + 5 * 8 + 5 * 4 + 5 * 2 + 5)
cW = 7 * 511 + 10 * 255 + 10 * 128 + 10 * 65 + 53 * 3 + 2 * 1022 + 2 * 510 + 3 * 255
cks = 13 + A80 + 15 + cW + 44 + 1343 + 13
tot = cks * rho + samp[13] * pp[3692]
print(f" (A_80)={A80} (unsubstituted {A80u}); c_W={cW}; sum={cks}; total=2^{LG(tot):.4f}; older route 140249 rho + ..=2^{LG(140249 * rho + samp[13] * pp[3692]):.4f}; 7469+132780={7469 + 132780}")
assert tot**100 <= Fr(1, 2**11396)
cK = 7 + 79 * 107 + 18 + 9
print(f" hybrid c_K=7+79*107+18+9={cK}: c_K rho=2^{LG(cK * rho):.3f}")
print(f" nu: 2^13 {58 + 2 + 20}, 2^16 {38 + 2 + 6 + 6 + 6 + 5}, 2^17 {38 + 2 + 24}; 16*nu <= 1280: {[16 * v <= 1280 for v in (80, 63, 64)]}")

print("== position probabilities (hypergeometric, exact)")
def tail(Npop, K, n, m):
    return sum(Fr(comb(K, t) * comb(Npop - K, n - t), comb(Npop, n)) for t in range(m, min(n, K) + 1))
a = tail(8192, 256, 58, 56); b = tail(8192, 32, 33, 16); c = tail(8192, 128, 58, 56)
print(f" >=56 of 58 level-0 below 256: 2^{LG(a):.2f}; >=16 of 33 level-1 below 32: 2^{LG(b):.2f}; product 2^{LG(a * b):.2f}; >=56 of 58 below 128: 2^{LG(c):.2f}")

print("== capacity / reuse")
print(f" 1778*128={1778 * 128}; 2^18-3072={2**18 - 3072}; 3072/1792={3072 / 1792:.3f}; load {128 * 896 / 1792:.1f} vs {128 * 896 / 3072:.1f}; lane fill {896 / 1778:.3f} vs {896 / 3048:.3f}")
print(f" groups <= 1792: B <= {1792 - 112 - 7 * 84} (kappa 84), {1792 - 112 - 7 * 86} (kappa 86); with kmax=96 (Lean certificate) capacity condition 112+8*96+(B-96)-1 < 1778: B < {1778 + 1 - 112 - 8 * 96 + 96}")
print(f" 2048 pads, reserve 1280: selectable {2048 - 1280}; guard per lane {768 - 6}; blocks of 100656/114581: {ceil(100656 / 128)}, {ceil(114581 / 128)}")
print(f" tails beyond: 2^-400 remark: 113*(8*96+1)*(896+1)/2^400 = 2^{log2(113 * 769 * 897) - 400:.1f}")
