#!/usr/bin/env python3
# rs-mixer certificate (P_g): weaker rule "in g of the 16 level-0 lanes a mixed position never selects a pad of the
# reserve [0,1024); in the other 16-g lanes the stock rule". Universal Hall bound as cert_priv.py (same class of
# requirement systems), per-lane probabilities: private lanes (tau/2032), open lanes min(1,(1016+tau)/3048).
#   term = C(NP,i) C(W,j) C(NMB-ceil(j/8),h) C(SP-16i,tau-16i) (tau/2032)^(g j + 8 g h) min(1,(1016+tau)/3048)^((16-g)(j+8h))
import math, sys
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
def pvar(g, nmb, kmax):
    SP = 2048; NPw = 128; W = 8 * nmb; J = min(W, 8 * kmax)
    j = np.arange(0, J + 1)[:, None]; h = np.arange(0, nmb + 1)[None, :]
    Ep = g * (j + 8 * h); Eo = (16 - g) * (j + 8 * h); E = Ep + Eo
    lCj = lC_up(W, j); lCh = lC_up(nmb - (j + 7) // 8, h)
    total = -math.inf; best = (-math.inf, None)
    for i in range(0, NPw + 1):
        tau = i + j + h - 1
        ok = (tau >= 16 * i) & (tau <= SP) & (2 * tau - 16 * i <= E) & ((i + j + h) > 0) & (tau >= 0) & np.isfinite(lCh)
        if not ok.any(): continue
        with np.errstate(divide='ignore'):
            lp = np.where(tau > 0, np.minimum(0.0, np.log2(np.maximum(tau, 1) / 2032) + 1e-12), -np.inf)
        lo = np.minimum(0.0, np.log2((1016 + tau) / 3048) + 1e-12)
        with np.errstate(invalid='ignore'):
            lA = np.where(Ep > 0, lp * Ep, 0.0) + lo * Eo
        term = (math.log2(math.comb(NPw, i)) + 1e-9) + lCj + lCh + lC_up(SP - 16 * i, tau - 16 * i) + lA + MARG
        term = np.where(ok, term, -np.inf)
        total = lse2(total, lse(term.ravel()))
        idx = np.unravel_index(np.argmax(term), term.shape)
        if term[idx] > best[0]: best = (float(term[idx]), (i, int(idx[0]), int(idx[1])))
    return total, best
for name, nmb, kmax in (("N=2^13 3,692", 29, 29), ("N=2^16 62,280", 487, 128), ("N=2^17 114,581", 896, 96)):
    for g in (0, 1, 2, 4, 5, 6, 8, 16):
        tot, best = pvar(g, nmb, kmax)
        print(f"{name:16s} g={g:2d}: log2 p <= {tot:9.3f}   largest term (i,j,h)={best[1]} {best[0]:.3f}"); sys.stdout.flush()
