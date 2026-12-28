# rp-hybrid: matching tails under rule P_rw (private reserve), own code.
# Graph (hybrid, circuits 1-7): left = NPW selectable pad words (own 16 pads), the 8 words of <= kappa mixed blocks
# (16 coordinates each), one vertex per other mixed block (128 coordinates); right = SP = 3072 - 16 rw selectable pads.
# Under the rule every mixed coordinate has its pad in the right side (no reserve hit).
# p_t := sum_{i,j,h} C(NPW,i) C(8B,j) C(B-ceil(j/8),h) C(SP-16i, tau-16i) min(1,(tau/CAND)^E),
#   tau = i+j+h-t, 16 i <= tau <= SP, tau >= 1, 2 tau - 16 i <= E = 16 j + 128 h, j <= 8 kappa, h <= B - ceil(j/8).
# Float64 log2-sum with outward margins (tables from decimal at 40 digits, +1e-9 per table entry);
# the leading terms are recomputed as exact rationals.
import sys, math
import numpy as np
from decimal import Decimal, getcontext
from fractions import Fraction
from math import comb
getcontext().prec = 40
LN2 = Decimal(2).ln()
def dlog2(x): return Decimal(x).ln()/LN2
def tables(nmax):
    lf = np.empty(nmax+1); acc = Decimal(0); lf[0] = 0.0
    for n in range(1, nmax+1):
        acc += dlog2(n); lf[n] = float(acc)
    return lf
def run(B, kappa, rw, tmax=3, P=3072, verbose=True):
    SP = P - 16*rw; CAND = SP - SP//128; NPW = P//16 - rw
    lf = tables(max(8*B, SP)+2)
    def lc(n, k):  # log2 C(n,k), arrays; -inf outside; upper bound (+2e-9)
        n = np.asarray(n); k = np.asarray(k)
        ok = (k >= 0) & (k <= n)
        kk = np.where(ok, k, 0); nn = np.where(ok, n, 0)
        return np.where(ok, lf[nn] - lf[kk] - lf[nn-kk] + 2e-9, -np.inf)
    l2 = np.array([float(dlog2(max(x,1)) - dlog2(CAND)) + 1e-12 for x in range(SP+1)])  # log2(tau/CAND), rounded up
    J = np.arange(0, 8*kappa+1)[:, None]; Hh = np.arange(0, B+1)[None, :]
    cj = (J + 7)//8
    base = lc(8*B, J) + lc(B - cj, Hh)       # (J,H) count, loose form
    E = 16*J + 128*Hh
    out = {}
    for t in range(1, tmax+1):
        best = (-np.inf, None); acc = []
        for i in range(0, NPW+1):
            tau = i + J + Hh - t
            ok = (tau >= max(16*i, 1)) & (tau <= SP) & (2*tau - 16*i <= E)
            if not ok.any(): continue
            tt = np.clip(tau, 0, SP)
            term = float(lc(NPW, i)) + base + lc(SP - 16*i, tt - 16*i) + np.minimum(0.0, E * l2[tt])
            term = np.where(ok, term, -np.inf)
            m = term.max()
            if m > best[0]:
                jj, hh = np.unravel_index(term.argmax(), term.shape); best = (m, (i, int(jj), int(hh)))
            acc.append(term[np.isfinite(term)])
        allt = np.concatenate(acc); m = allt.max()
        s = m + math.log2(float(np.sum(np.exp2(allt - m))) * (1 + 1e-9)) + 1e-9
        # exact leading term
        i, j, h = best[1]; tau = i + j + h - t
        ex = Fraction(comb(NPW, i) * comb(8*B, j) * comb(B - (j+7)//8, h) * comb(SP - 16*i, tau - 16*i)) * Fraction(tau, CAND)**(16*j + 128*h)
        lex = float(dlog2(ex.numerator) - dlog2(ex.denominator))
        out[t] = s
        if verbose:
            print(f"B={B} kappa={kappa} rw={rw} SP={SP} CAND={CAND} NPW={NPW} t={t}: log2 p_t <= {s:.4f} ; terms {allt.size} ; leading (i,j,h)={best[1]} tau={tau}: float {best[0]:.4f} exact {lex:.6f}", flush=True)
    return out
if __name__ == "__main__":
    B = int(sys.argv[1]); kappa = int(sys.argv[2]); rw = int(sys.argv[3]); tmax = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    run(B, kappa, rw, tmax)
