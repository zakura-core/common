#!/usr/bin/env python3
# rs-mixer certificate: union bounds for the Hall deficiency of the requirement graphs, 3,072 pads.
#  (P) private-reserve mixer rule: mixed positions select pads of [16*rw, 3072) only  -> universal bound
#  (S) stock mixer: fixed-K_mix requirement systems with a rigid reserve              -> dead-word floor
# Every term is bounded from above in log2 with an outward margin; sums by log-sum-exp with a margin;
# leading terms and all headline constants are recomputed as exact rationals (fractions.Fraction).
import math, sys
from fractions import Fraction as Fr
import numpy as np

P = 3072
MARG = 1e-6          # outward margin per term (bits); float64 log2 / lgamma errors are < 1e-9 here
NMAX = 9000
# log2 n! table, upper bounds: exact integer factorial -> math.log2 of a big int is correctly rounded to
# within 1 ulp of the true value (CPython uses the top 53+ bits and the exact bit length)
_lf = [0.0] * (NMAX + 1)
_f = 1
for n in range(1, NMAX + 1):
    _f *= n
    _lf[n] = math.log2(_f)
LF = np.array(_lf)
def lC_up(n, k):
    """upper bound on log2 C(n,k) for arrays (n>=k>=0), -inf outside"""
    n = np.asarray(n); k = np.asarray(k)
    ok = (k >= 0) & (k <= n)
    kk = np.where(ok, k, 0); nn = np.where(ok, n, 0)
    v = LF[nn] - LF[kk] - LF[nn - kk] + 3e-9
    return np.where(ok, v, -np.inf)
def lse(a):
    a = a[np.isfinite(a)]
    if a.size == 0: return -math.inf
    m = a.max()
    return m + math.log2(float(np.sum(np.exp2(a - m))) * (1 + 1e-9)) + 1e-9
def lse2(x, y):
    if x == -math.inf: return y
    if y == -math.inf: return x
    m = max(x, y); return m + math.log2((2 ** (x - m) + 2 ** (y - m)) * (1 + 1e-12)) + 1e-12

def tail(NP_, SP, ALLOWED, RES, nwords, nblocks, t, Jcap=None, top=False):
    """log2 of  sum_{i,j,h} C(NP,i) C(nwords,j) C(nblocks,h) C(SP-16i, tau-16i) min(1,((RES+tau)/ALLOWED)^E),
       tau = i+j+h-t, E = 16j+128h, over (i,j,h) != 0, 16i <= tau <= SP, 2tau-16i <= E, j <= Jcap."""
    J = nwords if Jcap is None else min(Jcap, nwords)
    j = np.arange(0, J + 1)[:, None]
    h = np.arange(0, nblocks + 1)[None, :]
    E = 16 * j + 128 * h
    lCj = lC_up(nwords, j); lCh = lC_up(nblocks, h)
    total = -math.inf; best = (-math.inf, None)
    for i in range(0, NP_ + 1):
        tau = i + j + h - t
        ok = (tau >= 16 * i) & (tau <= SP) & (2 * tau - 16 * i <= E) & ((i + j + h) > 0) & (tau >= 0)
        if not ok.any(): continue
        num = RES + tau
        with np.errstate(divide='ignore', invalid='ignore'):
            lr = np.where(num > 0, np.log2(np.maximum(num, 1) / ALLOWED) + 1e-12, -np.inf)   # upper bound of log2 ratio
            lA = np.where(num > 0, np.minimum(0.0, lr * E), np.where(E > 0, -np.inf, 0.0))
        term = (math.log2(math.comb(NP_, i)) + 1e-9) + lCj + lCh + lC_up(SP - 16 * i, tau - 16 * i) + lA + MARG
        term = np.where(ok, term, -np.inf)
        s = lse(term.ravel())
        total = lse2(total, s)
        if top:
            idx = np.unravel_index(np.argmax(term), term.shape)
            if term[idx] > best[0]: best = (float(term[idx]), (i, int(idx[0]), int(idx[1])))
    return (total, best) if top else total

GEOS = [  # name, N log, data words, kappa (cap on fully covered mixed blocks of the Theorem-F design; None: all words)
    ("key-switch authorization", 13, 3692, None),
    ("IronwoodJoinSplit<2>", 16, 30916, 84), ("OrchardRecovery", 16, 34525, 84),
    ("SaplingRecovery", 16, 51931, 84), ("payment, first key", 16, 62280, 84),
    ("IronwoodJoinSplit<5>", 17, 69332, 86), ("payment, second key", 17, 100656, 86),
    ("key-switch validity", 17, 114581, 86)]
def layout(logn, data):
    N = 1 << logn; start = N - data; fb = start - start % 128; kb = fb // 128; nmb = N // 128 - kb
    return kb, nmb

def l2(x): return math.log2(x) if x > 0 else -math.inf
def l2fr(x):  # log2 of a positive Fraction, accurate
    return math.log2(x.numerator) - math.log2(x.denominator)

print("== (P) private reserve: universal Hall bound  Pr[some left set with <= J word vertices violates Hall]")
print("   left: pad words outside the reserve (own 16 pads), ANY <= J mixed words, ANY blocks; right: pads [16 rw, 3072)")
for rw in (64, 80):
    SP = P - 16 * rw; ALLOWED = SP - SP // 128; NPw = 192 - rw
    for name, logn, data, kappa in GEOS:
        kb, nmb = layout(logn, data); W = 8 * nmb; J = min(W, 1024)
        tot, best = tail(NPw, SP, ALLOWED, 0, W, nmb, 1, Jcap=J, top=True)
        # exact leading term: two words on one pad: C(W,2) * SP * (1/ALLOWED)^32
        lead = Fr(math.comb(W, 2) * SP, 1) * Fr(1, ALLOWED) ** 32
        print(f"   rw={rw} SP={SP} cand/lane={ALLOWED} | {name:26s} N=2^{logn} data={data:6d} kb={kb:3d} blocks={nmb:3d} words={W:4d} J={J:4d} | log2 p_priv <= {tot:9.3f}  (largest term at (i,j,h)={best[1]}: {best[0]:.3f}; exact C(W,2) SP/cand^32 = 2^{l2fr(lead):.3f})")
sys.stdout.flush()

print("== (S) stock mixer, rigid reserve, fixed K_mix (Corollary FIX): log2 Pr[deficiency >= t], t = 1..8, and the dead-word term")
def stock(name, logn, data, kappa, design):
    kb, nmb = layout(logn, data)
    if design == "F1024":   # Theorem F: reserve = words [0,64)
        R = 1024; RES = R - R // 128; NPw = 128; SP = P - R
    elif design == "S1-973":  # Lemma S1 reserve of cv-rank (N = 2^16 only): 973 pads, at most 966 per lane, 129 pad words
        R = 973; RES = 966; NPw = 129; SP = P - R
    elif design == "A80":   # N = 2^13: reserve = words [0,80), all mixed words covered
        R = 1280; RES = R - R // 128; NPw = 112; SP = P - R
    ALLOWED = P - P // 128
    if kappa is None: nw = 8 * nmb; nb = 0
    else: nw = 8 * kappa; nb = nmb - kappa
    out = []
    for t in range(1, 9):
        out.append(tail(NPw, SP, ALLOWED, RES, nw, nb, t))
    dead = Fr(nw) * Fr(RES, ALLOWED) ** 16
    # Bonferroni lower bound on Pr[some required word is dead], for the full-word reserves (exact per-lane counts):
    lowtxt = ""
    if design in ("F1024", "A80"):
        s1 = Fr(nw) * Fr(RES, ALLOWED) ** 16
        s2 = Fr(math.comb(nw, 2)) * Fr(RES, ALLOWED) ** 32
        lowtxt = f" | exact lower bound Pr[dead required word] >= 2^{l2fr(s1 - s2):.4f}"
    print(f"   {design:7s} {name:26s} N=2^{logn} data={data:6d} blocks={nmb:3d} word vertices={nw:4d} block vertices={nb:3d} | " +
          " ".join(f"{x:8.3f}" for x in out) + f" | dead-word term exact 2^{l2fr(dead):.4f}" + lowtxt)
    return out
res = {}
for name, logn, data, kappa in GEOS:
    if logn == 13:
        res[(data, "A80")] = stock(name, logn, data, kappa, "A80")
    else:
        res[(data, "F1024")] = stock(name, logn, data, kappa, "F1024")
        if logn == 16: res[(data, "S1-973")] = stock(name, logn, data, kappa, "S1-973")
    sys.stdout.flush()

print("== exact constants")
# NEG (N = 2^13): position sets with level-0 rows [0,32) and level-1 rows [32,64) opened; a word (35,l'), l' = 1..7,
# with all 16 pads below 512 leaks. Per lane 512 - 4 = 508 of 3048 candidates.
pw = Fr(508, 3048) ** 16
neg = 1 - (1 - pw) ** 7
print(f"   NEG 2^13: Pr_pi[some word (35,l'), l'=1..7, has all 16 pads < 512] = 1-(1-(508/3048)^16)^7 = 2^{l2fr(neg):.4f}")
# probability of that position event for the honest verifier (uniform distinct positions): level-0 58 of 2^13 containing [0,32);
# level-1 33 of 2^13 containing [32,64)
pl0 = Fr(math.comb(8192 - 32, 58 - 32), math.comb(8192, 58)); pl1 = Fr(math.comb(8192 - 32, 1), math.comb(8192, 33))
print(f"   NEG 2^13: Pr[level-0 set contains [0,32)] = 2^{l2fr(pl0):.2f}, Pr[level-1 set contains [32,64)] = 2^{l2fr(pl1):.2f}")
rho = Fr(1, 2 ** 128 - 1)
for data, cP in ((30916, 28769), (34525, 27089), (51931, 18929), (62280, 14069)):
    c = cP + 1437 + 13
    print(f"   2^16 data={data}: challenge+scale constant c_P + 1437 + 13 = {c}: 2^{l2fr(c * rho):.4f}")
