#!/usr/bin/env python3
"""Rigorous upper bound for the matching tail p_t (r3k-rederive, section 8).

p_t := sum over (i,j,h) of
   C(Wp,i) C(8B,j) C(B-ceil(j/8),h) C(Sp-16i, tau-16i) * min(1, ((Rl+tau)/Al)^E),
   tau = i+j+h-t, E = 16j+128h,
   constraints: 0<=i<=Wp, 0<=j<=8*Kmax, 0<=h<=B-ceil(j/8), tau>=16i, tau<=Sp, max(0,2tau-16i)<=E.
Only bound A of the notes is used (bound B is not needed at 3,072 pads).
All logarithms come from tables that are rigorous upper / lower bounds (decimal, 50 digits,
correctly rounded ln), converted to float with an outward margin; every term gets +1e-7 bits;
the float sum is multiplied by (1+1e-9); terms that would underflow are bounded separately.
"""
import sys, math
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
import numpy as np

def run(P, B, Kmax, tmax, resw=64, verbose=True):
    lanes = 128
    Wp = P // 16 - resw            # pad words outside the reserve
    Rp = 16 * resw                 # reserved pads
    Sp = P - Rp                    # spendable pads
    Al = P - P // lanes            # allowed pads per final lane
    Rl = Rp - Rp // lanes if Rp % lanes == 0 else 985
    nmax = max(8 * B, Sp, Al, P) + 2
    getcontext().prec = 50
    ln2 = Decimal(2).ln()
    L2U = np.zeros(nmax + 1); L2D = np.zeros(nmax + 1)
    LFU = np.zeros(nmax + 1); LFD = np.zeros(nmax + 1)
    acc = Decimal(0)
    for n in range(1, nmax + 1):
        l = Decimal(n).ln() / ln2
        acc += l
        # floats with outward margin 1e-9 (float conversion error of a value < 2^17 is < 2e-11)
        L2U[n] = float(l) + 1e-9; L2D[n] = float(l) - 1e-9
        LFU[n] = float(acc) + 1e-9; LFD[n] = float(acc) - 1e-9
    L2D[1] = 0.0; L2U[1] = 0.0
    LFU[0] = LFD[0] = 0.0; LFD[1] = LFU[1] = 0.0
    # spot checks of the tables against exact integers
    for n in (7, 100, 1936, Sp):
        f = math.factorial(n)
        assert (1 << int(math.floor(LFD[n]))) <= f, n
        assert f < (1 << int(math.ceil(LFU[n])) + 1), n
        # finer: f^64 against 2^(64*LF)
        assert f ** 64 <= (1 << (int(math.floor(64 * LFU[n])) + 1)), n
        assert f ** 64 >= (1 << int(math.floor(64 * LFD[n]))) , n
    def lC(n, k):  # upper bound on log2 C(n,k), arrays allowed for k
        return LFU[n] - LFD[k] - LFD[n - k]
    res = {}
    for t in range(1, tmax + 1):
        total_scaled = 0.0   # sum of 2^(log - M)
        M = None
        chunks = []
        nterms = 0
        lost = 0
        best = (-1e300, None)
        for i in range(0, Wp + 1):
            ci = lC(Wp, i)
            for j in range(0, 8 * Kmax + 1):
                hmax = B - (j + 7) // 8
                if hmax < 0: break
                h = np.arange(0, hmax + 1)
                tau = i + j + h - t
                E = 16 * j + 128 * h
                ok = (tau >= 16 * i) & (tau <= Sp) & (np.maximum(0, 2 * tau - 16 * i) <= E) & ((i + j + h) > 0)
                if not ok.any(): continue
                h = h[ok]; tau = tau[ok]; E = E[ok]
                lg = ci + lC(8 * B, j) + (LFU[hmax] - LFD[h] - LFD[hmax - h]) \
                     + (LFU[Sp - 16 * i] - LFD[tau - 16 * i] - LFD[Sp - tau])
                la = E * (L2U[np.minimum(Rl + tau, Al)] - L2D[Al])
                la = np.minimum(la, 0.0)
                lg = lg + la + 1e-7
                nterms += len(lg)
                m = lg.max()
                if m > best[0]:
                    k = int(lg.argmax()); best = (m, (i, j, int(h[k])))
                chunks.append(lg)
        M = best[0]
        s = 0.0
        for lg in chunks:
            d = lg - M
            lost += int((d < -1000).sum())
            s += float(np.exp2(np.maximum(d, -1000)).sum())
        s = s * (1 + 1e-9) + lost * 2.0 ** -1000
        logp = M + math.log2(s) + 1e-9
        # exact rational: the family "t dead words" (i=h=0, tau=0, j=t)
        dead = Fraction(math.comb(8 * B, t)) * Fraction(Rl, Al) ** (16 * t)
        ldead = math.log2(dead.numerator) - math.log2(dead.denominator) if dead.numerator.bit_length() < 1000 else (dead.numerator.bit_length() - dead.denominator.bit_length())
        res[t] = logp
        if verbose:
            print(f"P={P} B={B} Kmax={Kmax} t={t:2d}: log2 p_t <= {logp:.4f}   terms={nterms} max term {M:.4f} at (i,j,h)={best[1]}  dead-word family (exact) 2^{ldead:.4f}")
            sys.stdout.flush()
    return res

if __name__ == "__main__":
    P = int(sys.argv[1]); B = int(sys.argv[2]); Kmax = int(sys.argv[3]); tmax = int(sys.argv[4])
    resw = int(sys.argv[5]) if len(sys.argv) > 5 else 64
    print(f"# parameters: pads {P}, reserve words {resw} (pads {16*resw}), pad words outside reserve {P//16-resw}, spendable {P-16*resw}, allowed/lane {P-P//128}, reserved allowed/lane {16*resw-16*resw//128}, mixed blocks {B}, |K_mix| <= {Kmax}")
    run(P, B, Kmax, tmax, resw)
