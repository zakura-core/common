# Audit: own implementation of the minimal-Hall-violator union bound (row-condition.md sec. 6 text),
# parametrised as in t100-mask.md sec. 4.  Upper bound in float64 logs; every simplification upward.
import math, sys, json
import numpy as np
lf = np.zeros(100001); lf[1:] = np.cumsum(np.log(np.arange(1, 100001, dtype=float)))
def lbin(n, k):
    n = np.asarray(n); k = np.asarray(k)
    ok = (k >= 0) & (k <= n)
    kk = np.where(ok, k, 0); nn = np.where(ok, n, 0)
    return np.where(ok, lf[nn] - lf[kk] - lf[nn - kk], -np.inf)
def logsum(v):
    m = np.max(v)
    if not np.isfinite(m): return -math.inf
    return float(m + np.log(np.sum(np.exp(v - m))))
def boundB(i, j, h, t, RES, AL, NMB):
    T = i + j + h - t; E = 16 * j + 128 * h
    emin = max(0, 2 * T - 16 * i)
    if emin > E: return -math.inf
    D = AL - min(j + h, NMB) + 1
    e = np.arange(emin, E + 1)
    lt = math.log(T / D) if T > 0 else -math.inf
    with np.errstate(invalid='ignore'):
        v = lbin(E, e) + np.where(e > 0, e * lt, 0.0) + (E - e) * math.log(RES / D)
    return logsum(v)
def tail(t, P, NMB, RES, R, w0):
    B = P // 128; AL = P - B; SP = P - R; NP = P // 16 - w0; NK = 108 - min(B, 28)
    terms = []      # (log term with A, i, j, h, log count)
    for i in range(0, NP + 1):
        if 16 * i > SP: break
        for h in range(0, NMB + 1):
            jm = min(8 * NK, 8 * (NMB - h))
            j = np.arange(0, jm + 1)
            T = i + j + h - t
            E = 16 * j + 128 * h
            ok = (T >= 16 * i) & (T >= 0) & (T <= SP) & (np.maximum(0, 2 * T - 16 * i) <= E)
            if not ok.any(): continue
            cnt = lbin(NP, i) + lbin(8 * NMB, j) + lbin(NMB, h) + lbin(SP - 16 * i, T - 16 * i)
            A = E * np.log(np.minimum(1.0, (RES + T.clip(0)) / AL))
            lt = np.where(ok, cnt + A, -np.inf)
            for jj in np.nonzero(np.isfinite(lt))[0]:
                terms.append((float(lt[jj]), i, int(jj), h, float(cnt[jj])))
    mx = max(x[0] for x in terms)
    acc = []
    for (l, i, j, h, c) in terms:
        if l > mx - 75:                      # refine with bound B where it can matter; else keep A (an upper bound)
            b = boundB(i, j, h, t, RES, AL, NMB)
            l = c + min(l - c, b, 0.0)
        acc.append(l)
    return logsum(np.array(acc)) / math.log(2)
if __name__ == "__main__":
    out = {}
    for P, NMB in ((2048, 236), (2560, 236), (3072, 232), (4096, 224)):
        o1 = [tail(r, P, NMB, 658, 662, 51) for r in range(1, 8)]
        o0 = {t: tail(t, P, NMB, 985, 992, 62) for t in (10, 11, 13, 14)}
        out[P] = dict(l1=o1, l0=o0)
        print(P, "level-1 reserve 662: p'_1..7 =", " ".join("%.3f" % x for x in o1)); 
        print(P, "level-0 reserve 992: p_t =", " ".join("t=%d %.3f" % (t, x) for t, x in o0.items())); sys.stdout.flush()
    json.dump(out, open("amatch.json", "w"))
