# final.py -- tables for the notes: certified p_t (exact rational upper bounds from the histograms),
# the matching-dependent part of Theorem L0+ with the INHERITED constants Q_j, Pr[E_D] of hyb-scope 4.2
# (formulas copied from formal/experiments/rank/model/l0plus.py; not re-derived here), and exact dead-word terms.
import sys, os, glob
from fractions import Fraction as Fr
from math import comb
from sum_hist import load, log2up
from prof import CIRC, PROF, ceil_log2
Q = 2**128
FS = {16: [6,6,6,5,5,5,5], 17: [6,6,6,6,6,5,5], 13: [5]*7}
ROWS0 = {16: 1 << 18, 17: 1 << 19, 13: 1 << 13}; VC = {16: 1410, 17: 1926, 13: 1311}; Q0 = {16: 38, 17: 38, 13: 58}
def consts(n):
    fs = FS[n]; nu, dl, q1 = PROF[n]; q0 = Q0[n]; rows0 = ROWS0[n]; nun = rows0 - q0
    degED = (fs[1]*4 + fs[2]*2) * nu; unt = 2 + fs[0] + fs[3]
    PED = Fr(degED*nun + unt*rows0 + comb(unt, 2), Q)
    k = VC[n] + q1 - 14 + 13 + 16
    Qj = lambda j: Fr(nun*comb(k + 13, j), (Q - 1)**j)
    return PED, Qj
def part(p, n, a, b):
    """p_a + sum_{j=1..a} p_{a-j} Q_j + Pr[E_D] p_b + sum_{j=1..b} p_{b-j} Q_j   (p_0 = 1)"""
    PED, Qj = consts(n)
    P = lambda t: Fr(1) if t <= 0 else min(Fr(1), p[t])
    return P(a) + sum(P(a-j)*Qj(j) for j in range(1, a+1)) + PED*P(b) + sum(P(b-j)*Qj(j) for j in range(1, b+1))
def dead_exact(P, R, NMB):
    ALL = P - P//128
    tot = Fr(0)
    for w in range(8):
        q = Fr(1)
        for lam in range(16*w, 16*w+16):
            c = len(range(lam, R, 128)); q *= Fr(R - c, ALL)
        tot += q
    return tot * NMB          # expected number of dead words among all mixed words
if __name__ == "__main__":
    Ps = [int(x) for x in sys.argv[1:]] or [2048, 2560, 3072, 3584, 4096]
    for name, pl, data in CIRC:
        for P in Ps:
            n = max(pl, ceil_log2(data + P)); N = 1 << n; start = N - data; fb = start - start % 128
            nu, dl, q1 = PROF[n]; R = 16*(nu+1); NMB = (N - fb)//128
            if fb < P: continue
            base = name.split()[0].replace("<", "").replace(">", "") + str(data)
            for kn in ("safe", "padrank", "all"):
                for mode in ("unif", "fixed"):
                    fn = "out/%s_P%d_%s_%s.bin" % (base, P, kn, mode)
                    if not os.path.exists(fn): continue
                    meta, out = load(fn)
                    if any(out[t][0] is None for t in out): print("%-40s P=%d K_mix<=%d %-5s VACUOUS" % (name, P, meta['KM'], mode)); continue
                    p = {t: out[t][0] for t in out}
                    line = "%-40s P=%4d N=2^%d NMB=%3d K_mix<=%3d(%-7s) %-5s p1 %8.2f p2 %8.2f p10 %8.2f p11 %8.2f p13 %8.2f p14 %8.2f" % (
                        name, P, n, NMB, meta['KM'], kn, mode, *[log2up(p[t], 2) for t in (1, 2, 10, 11, 13, 14)])
                    if n != 13:
                        line += " | M(d>=2) %8.2f  M(d>=3) %8.2f" % (log2up(part(p, n, 14, 11), 2), log2up(part(p, n, 13, 10), 2))
                    if mode == "unif": line += " | E[dead words, all mixed] 2^%.3f" % log2up(dead_exact(P, R, NMB), 3)
                    print(line)
