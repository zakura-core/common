#!/usr/bin/env python3
# rs-mixer certificate (P): private-reserve mixer rule, universal Hall bound over ALL requirement systems with
# at most kmax fully covered mixed blocks (word vertices) and one vertex for each other mixed block.
#   p_priv := sum over i <= NP, j <= 8 kmax, h <= NMB - ceil(j/8), (i,j,h) != 0, tau := i+j+h-1, 16 i <= tau <= SP,
#             2 tau - 16 i <= E := 16 j + 128 h   of
#             C(NP,i) C(8 NMB, j) C(NMB - ceil(j/8), h) C(SP - 16 i, tau - 16 i) min(1, (tau/CAND)^E)
# Outward-rounded float64 logs (margin 1e-6 bit per term, see cert.py), leading term in exact rationals.
import math, sys
from fractions import Fraction as Fr
import numpy as np
P = 3072; MARG = 1e-6; NMAX = 9000
_lf = [0.0] * (NMAX + 1); _f = 1
for n in range(1, NMAX + 1):
    _f *= n; _lf[n] = math.log2(_f)
LF = np.array(_lf)
def lC_up(n, k):
    n = np.asarray(n); k = np.asarray(k); n, k = np.broadcast_arrays(n, k)
    ok = (k >= 0) & (k <= n) & (n >= 0)
    kk = np.where(ok, k, 0); nn = np.where(ok, n, 0)
    return np.where(ok, LF[nn] - LF[kk] - LF[nn - kk] + 3e-9, -np.inf)
def lse(a):
    a = a[np.isfinite(a)]
    if a.size == 0: return -math.inf
    m = a.max(); return m + math.log2(float(np.sum(np.exp2(a - m))) * (1 + 1e-9)) + 1e-9
def lse2(x, y):
    if x == -math.inf: return y
    if y == -math.inf: return x
    m = max(x, y); return m + math.log2((2 ** (x - m) + 2 ** (y - m)) * (1 + 1e-12)) + 1e-12
def l2fr(x): return math.log2(x.numerator) - math.log2(x.denominator)
def ppriv(rw, nmb, kmax):
    SP = P - 16 * rw; CAND = SP - SP // 128; NPw = 192 - rw; W = 8 * nmb; J = min(W, 8 * kmax)
    j = np.arange(0, J + 1)[:, None]; h = np.arange(0, nmb + 1)[None, :]
    E = 16 * j + 128 * h
    lCj = lC_up(W, j); lCh = lC_up(nmb - (j + 7) // 8, h)
    total = -math.inf; best = (-math.inf, None); maxleft = NPw + J + (nmb - (J + 7) // 8)
    for i in range(0, NPw + 1):
        tau = i + j + h - 1
        ok = (tau >= 16 * i) & (tau <= SP) & (2 * tau - 16 * i <= E) & ((i + j + h) > 0) & (tau >= 1) & np.isfinite(lCh)
        if not ok.any(): continue
        lr = np.log2(np.maximum(tau, 1) / CAND) + 1e-12
        lA = np.minimum(0.0, lr * E)
        term = (math.log2(math.comb(NPw, i)) + 1e-9) + lCj + lCh + lC_up(SP - 16 * i, tau - 16 * i) + lA + MARG
        term = np.where(ok, term, -np.inf)
        total = lse2(total, lse(term.ravel()))
        idx = np.unravel_index(np.argmax(term), term.shape)
        if term[idx] > best[0]: best = (float(term[idx]), (i, int(idx[0]), int(idx[1])))
    lead = Fr(math.comb(W, 2) * SP, 1) * Fr(1, CAND) ** 32
    return total, best, l2fr(lead), SP, CAND, NPw, W, J, maxleft
GEOS = [("key-switch authorization", 13, 3692, 29), ("IronwoodJoinSplit<2>", 16, 30916, 128), ("OrchardRecovery", 16, 34525, 128),
        ("SaplingRecovery", 16, 51931, 128), ("payment, first key", 16, 62280, 128), ("IronwoodJoinSplit<5>", 17, 69332, 96),
        ("payment, second key", 17, 100656, 96), ("key-switch validity", 17, 114581, 96)]
for rw in (64, 80):
    for name, logn, data, kmax in GEOS:
        N = 1 << logn; start = N - data; fb = start - start % 128; kb = fb // 128; nmb = N // 128 - kb
        kmax = min(kmax, nmb)
        tot, best, lead, SP, CAND, NPw, W, J, maxleft = ppriv(rw, nmb, kmax)
        print(f"rw={rw} SP={SP} cand={CAND} padwords={NPw} | {name:26s} N=2^{logn} data={data:6d} kb={kb:3d} blocks={nmb:3d} words={W:4d} kmax={kmax:3d} (J={J}, largest left side {maxleft}) | log2 p_priv <= {tot:9.3f} | largest term (i,j,h)={best[1]} {best[0]:.3f} | exact C(W,2) SP/cand^32 = 2^{lead:.3f}")
        sys.stdout.flush()
