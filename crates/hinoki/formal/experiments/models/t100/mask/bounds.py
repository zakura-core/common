# bounds.py -- bad-event bounds for pad sizes 2048 / 2560 / 3072 / 4096, criteria d >= 1 (class B) and d >= 2.
# Position laws in exact rationals (as l1/consolidate/l1numbers.py, which this script reproduces for 2048);
# matching tails read from mbm.log (float64 union bound, rounded up by 1e-5, times the modulo-bias factor 1 + 2^-37).
from fractions import Fraction as Fr
from math import comb, log2
from collections import Counter
import re
N0, Q0, N1, Q1 = 2**17, 37, 2**16, 28
M = 2**14
def l2(x): return log2(float(x)) if x > 0 else float('-inf')
def hyp_ge(N, K, n, j): return sum(Fr(comb(K, i) * comb(N - K, n - i), comb(N, n)) for i in range(j, min(K, n) + 1))
def hyp_eq(N, K, n, j): return Fr(comb(K, j) * comb(N - K, n - j), comb(N, n))
tails = {}
for line in open("mbm.log"):
    m = re.match(r"P=(\d+) NMB=\d+ reserve=(\S+) .* t=\s*(\d+)\s+bound=(\S+)", line)
    if m: tails[(int(m.group(1)), m.group(2), int(m.group(3)))] = Fr(float(m.group(4))) * Fr(100001, 100000) * (1 + Fr(1, 2**37))
def profiles(rem, maxpart):
    if rem == 0: yield (); return
    for part in range(min(rem, maxpart), 0, -1):
        for rest in profiles(rem - part, part): yield (part,) + rest
PN = {m: Fr(0) for m in range(2, 9)}; PNp = dict(PN); PNlow = dict(PN); tot = Fr(0)
den = comb(8 * M, Q0)
for prof in profiles(Q0, 8):
    m = len(prof); ways = 1; left = M
    for size, c in Counter(prof).items():
        ways *= comb(left, c) * comb(8, size) ** c; left -= c
    pr = Fr(ways, den); tot += pr
    low2 = 1 - Fr(comb(M - 32, m) + 32 * comb(M - 32, m - 1), comb(M, m))
    for mm in range(2, 9):
        if sum(prof[:mm]) >= 8: PN[mm] += pr; PNlow[mm] += pr * low2
        if sum(prof[1:mm + 1]) >= 8: PNp[mm] += pr
assert tot == 1
def egp(roots, with_L0):
    q = Fr(roots, N1 - 27)
    terms = [comb(28, rho) * q ** rho * (PNp[rho + 2] + PNlow[rho + 2]) for rho in range(0, 6)]
    tail = comb(28, 6) * q ** 6
    L0 = hyp_ge(N0, 128, Q0, 13) if with_L0 else Fr(0)
    return L0 + sum(terms) + tail, L0 + terms[0]
def nmax(shells): return [None] + [sum(hyp_eq(N1, s, Q1, s - 1) * hyp_ge(N0, 8 * s, Q0, j) for s in shells) for j in range(1, 8)]
E_L1 = hyp_ge(N1, 16, Q1, 11)
# challenge events (level1.md section 9); none depends on the pad size
ch1 = Fr(2**16 * (2689786 + 160), 2**128 - 1) + Fr(2**16 * 255765, 2**128) + Fr(7140, 2**128) + Fr(comb(37, 7) * 3, 2**128) + Fr(19216, 2**128 - 1) + Fr(14, 2**128 - 1) + Fr(128, 2**128)
R = Fr(2) ** Fr(-99) * Fr(76, 100)
ch0 = Fr(116600, 2**128) + Fr(2) ** Fr(-100) * Fr(1072, 1000) + Fr(20, 2**128)     # K0 + E_D (2^-99.9) + small
print("challenge events: level 1 (no Theorem R) 2^%.2f ; level 0 (no Theorem R) 2^%.2f ; Theorem R 2^%.2f" % (l2(ch1), l2(ch0), l2(R)))
# lower bound on the d>=2 bad event that no mask changes: level-1 row 0 (resp. 1) unopened and >= 6 opened level-0 positions in its octet
low = 2 * hyp_eq(N1, 1, Q1, 0) * hyp_eq(N0, 8, Q0, 6)
print("Pr[row 0 or row 1 unopened with exactly 6 opened positions in its octet] >= 2^%.2f (union of two, Bonferroni lower bound not taken)" % l2(low))
for P in (2048, 2560, 3072, 4096):
    full = P != 2048                      # no zero region: K = all 256 blocks
    for variant in (("rederived", 37, False, [1, 1, 2, 4, 8, 16], Fr(0)), ("transferred", 41, True, [1, 1, 2, 4, 8], E_L1)) if full else (("as level1.md", 41, True, [1, 1, 2, 4, 8], E_L1),):
        name, roots, wL0, shells, el1 = variant
        EGP, EGP0 = egp(roots, wL0); nm = nmax(shells)
        p = [Fr(1)] + [tails[(P, "F'", r)] for r in range(1, 8)]
        # d >= 1: t' >= max(1, 7 - n_max) outside E, t' >= 1 on E
        a1 = p[7] + sum(nm[j] * p[7 - j] for j in range(1, 7)); e1 = p[1] * (EGP + el1)
        # d >= 2: t' >= 6 - n_max outside E (t' >= 0 when n_max >= 6), everything on E
        a2 = p[6] + sum(nm[j] * p[6 - j] for j in range(1, 6)) + nm[6]; e2 = EGP + el1
        a2m = p[6] + sum(nm[j] * p[6 - j] for j in range(1, 6))
        print("P=%d level 1 [%s positional theorem: %d roots/step, L_0 %s, shells %s]" % (P, name, roots, "yes" if wL0 else "no", shells))
        print("   Pr[E_GP'] <= 2^%.2f (rho=0 part 2^%.2f)  Pr[E_L1] 2^%.1f  Pr[n_max>=j] j=1..7: %s" % (l2(EGP), l2(EGP0), l2(el1) if el1 else float('-inf'), " ".join("%.2f" % l2(x) for x in nm[1:])))
        print("   p'_r r=1..7: %s" % " ".join("%.2f" % l2(x) for x in p[1:]))
        print("   d>=1: alias line 2^%.2f  exception line p'_1 Pr[E] 2^%.2f  challenge 2^%.2f  TOTAL 2^%.2f (with Theorem R 2^%.2f)" % (l2(a1), l2(e1), l2(ch1), l2(a1 + e1 + ch1), l2(a1 + e1 + ch1 + R)))
        print("   d>=2: mask-dependent part of the alias line 2^%.2f [terms j=1..5: %s ; p'_6 2^%.2f]  Pr[n_max>=6] 2^%.2f  exception line Pr[E] 2^%.2f  challenge 2^%.2f  TOTAL 2^%.2f" % (
            l2(a2m), " ".join("%.2f" % l2(nm[j] * p[6 - j]) for j in range(1, 6)), l2(p[6]), l2(nm[6]), l2(e2), l2(ch1), l2(a2 + e2 + ch1)))
        print("   d>=2 if r = 0 were proved (NOT proved): 2^%.2f ; if in addition (K_x) needed no union over rows: 2^%.2f" % (l2(a2 + EGP0 + el1 + ch1), l2(a2 + EGP0 + el1)))
    t14 = tails[(P, "F", 14)]; t15 = tails[(P, "F", 15)]
    print("P=%d level 0: Pr[t>=15] 2^%.2f  Pr[t>=14] 2^%.2f ; d>=1: 2^%.3f (with Theorem R 2^%.3f) ; d>=2: 2^%.3f (with a Theorem-R-type term 2^%.3f)" % (
        P, l2(t15), l2(t14), l2(ch0 + t15), l2(ch0 + t15 + R), l2(ch0 + t14), l2(ch0 + t14 + R)))
