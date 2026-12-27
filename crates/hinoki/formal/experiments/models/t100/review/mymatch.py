# Reviewer's own implementation of the matching union bound (row-condition.md section 6), parametrised.
# log-domain float sums; every simplification is in the upward direction.
import math, sys
from math import lgamma, log, exp
def lC(n, k):
    if k < 0 or k > n: return -math.inf
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)
def lse(a, b):
    if a == -math.inf: return b
    if b == -math.inf: return a
    m = max(a, b); return m + math.log1p(exp(min(a, b) - m))
def ltailB(E, e0, lp, lq):
    # log sum_{e>=e0} C(E,e) p^e q^(E-e)
    e0 = max(e0, 0)
    if e0 > E: return -math.inf
    acc = -math.inf; prev = -math.inf
    for e in range(e0, E + 1):
        term = lC(E, e) + e * lp + (E - e) * lq
        acc = lse(acc, term)
        if term < prev and term < acc - 50: break
        prev = term
    return acc
def tail(t, P, reserve, RES, npw, NK, own=16, drop_dead=False, Dlower=0):
    B = P // 128; ALLOWED = P - B; NMB = 256 - max(B, 20); nwords = 8 * NMB
    right = P - reserve
    total = -math.inf; lead = []
    for i in range(0, npw + 1):
        lci = lC(npw, i)
        for j in range(0, 8 * NK + 1):
            lcj = lC(nwords, j)
            done_h = False
            for h in range(0, NMB - (j + 7) // 8 + 1):
                s = i + j + h; T = s - t
                if s == 0 or T < own * i or T < 0 or T > right: 
                    if T > right: break
                    continue
                if drop_dead and i == 0 and h == 0 and T == 0: continue
                E = 16 * j + 128 * h
                pre = lci + lcj + lC(NMB, h) + lC(right - own * i, T - own * i)
                lA = E * log(min(1.0, (RES + T) / ALLOWED)) if E > 0 else 0.0
                if pre + lA < -400:      # A alone is a valid bound; skip B
                    l = pre + lA
                else:
                    D = ALLOWED - Dlower - min(j + h, NMB) + 1
                    need = 2 * T - own * i
                    if E == 0:
                        lB = 0.0 if need <= 0 else -math.inf
                    elif T == 0:
                        lB = E * log(RES / D) if need <= 0 else -math.inf
                    else:
                        lB = ltailB(E, need, log(T / D), log(RES / D))
                    l = pre + min(lA, lB, 0.0)
                total = lse(total, l)
                if l > total - 12: lead.append((l, i, j, h))
                if h > 2 and l < total - 120: break
            # early exit in j when even the best h is negligible
            if j > t + 40 and lcj + lci + 16 * j * log(min(1.0, (RES + right) / ALLOWED)) < total - 200 and False:
                break
    lead.sort(reverse=True)
    return total / log(2), [(round(l / log(2), 2), i, j, h) for l, i, j, h in lead[:3]]
CFG = {  # P: (NK,)
    2048: 92, 2560: 88, 3072: 84, 4096: 80}
if __name__ == "__main__":
    which = sys.argv[1]; P = int(sys.argv[2]); ts = [int(x) for x in sys.argv[3].split(',')]
    NK = CFG[P]
    for t in ts:
        if which == "F":    # reserve 992 (words < 62), RES 985
            v, lead = tail(t, P, 992, 985, P // 16 - 62, NK)
        else:               # F': reserve 662, RES 658, pad-word vertices from word 51
            v, lead = tail(t, P, 662, 658, P // 16 - 51, NK)
        print(which, "P=%d t=%d log2=%.3f lead(l,i,j,h)=%s" % (P, t, v, lead), flush=True)
