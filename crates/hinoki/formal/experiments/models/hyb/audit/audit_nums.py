# Independent recomputation (auditor). Formula read from hyb-inherit.md 6.1 / hybrid.md sections 2,3,5,7.
import numpy as np, math, sys
from fractions import Fraction as Fr
from math import comb, log2

def lg2(x):  # log2 of a positive Fraction
    return math.log2(x.numerator) - math.log2(x.denominator) if x.numerator.bit_length()<1000 and x.denominator.bit_length()<1000 else (x.numerator.bit_length()-x.denominator.bit_length()) + math.log2(Fr(x.numerator, 1<<x.numerator.bit_length())/Fr(x.denominator, 1<<x.denominator.bit_length()))

NMAX = 60000
LF = np.concatenate(([0.0], np.cumsum(np.log2(np.arange(1, NMAX+1, dtype=np.float64)))))
def lC(n, k):
    n = np.asarray(n); k = np.asarray(k)
    ok = (k >= 0) & (k <= n)
    kk = np.where(ok, k, 0); nn = np.where(ok, n, 0)
    return np.where(ok, LF[nn] - LF[kk] - LF[nn-kk], -np.inf)

def ptail(t, PW=66, NWV=1888, NMB=236, SP=1056, RESL=985, ALLOW=2032, JMAX=736, exact_tail=True):
    """upper bound for Pr[matching deficiency >= t]; returns log2"""
    tot = []
    for i in range(0, PW+1):
        lci = float(lC(PW, i))
        for j in range(0, JMAX+1):
            hmax = NMB - (j+7)//8
            if hmax < 0: continue
            h = np.arange(0, hmax+1)
            T = i + j + h - t
            valid = (T >= 16*i) & (T - 16*i <= SP - 16*i) & (i + j + h >= 1)
            if not valid.any(): continue
            E = 16*j + 128*h
            e0 = np.maximum(0, 2*T - 16*i)
            valid &= (e0 <= E)
            if not valid.any(): continue
            Tv = np.where(valid, T, 1); e0v = np.where(valid, e0, 0)
            base = lci + float(lC(NWV, j)) + lC(hmax, h) + lC(SP - 16*i, Tv - 16*i)
            with np.errstate(divide='ignore', invalid='ignore'):
                logA = E * np.log2((RESL + Tv) / ALLOW)
                D = (ALLOW + 1) - np.minimum(j + h, NMB)
                lt = np.where(Tv > 0, np.log2(np.maximum(Tv,1) / D), np.where(e0v > 0, -np.inf, 0.0))
                first = lC(E, e0v) + e0v * lt + (E - e0v) * np.log2(RESL / D)
                r = (E - e0v) * Tv / ((e0v + 1.0) * RESL)
                r = np.where(T > 0, r, 0.0)
                logB = np.where(r < 1, first - np.log2(np.maximum(1 - r, 1e-300)), np.inf)
            m = np.minimum(0.0, np.minimum(logA, logB))
            term = np.where(valid, base + m, -np.inf)
            tot.append(term)
    allv = np.concatenate(tot)
    mx = allv.max()
    return mx + math.log2(np.exp2(allv - mx).sum()), mx

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "match"):
        for t in (16,15,14, 13, 12, 11, 10, 8):
            v, mx = ptail(t)
            print(f"stand-in 2048 pads: log2 p_{t} <= {v:.4f}   (largest single term {mx:.3f})", flush=True)
    if which in ("all", "real"):
        v, mx = ptail(14, PW=64, NWV=242*8, NMB=242, SP=1024, RESL=1016, ALLOW=2032)
        print(f"N=2^16 (reserve 1024, 64 pad words, 242 blocks): log2 p_14 bound = {v:+.3f}")
        v, mx = ptail(14, PW=66, NWV=242*8, NMB=242, SP=1056, RESL=985, ALLOW=2032)
        print(f"control (stand-in reserve, 242 blocks): log2 p_14 bound = {v:+.3f}")
