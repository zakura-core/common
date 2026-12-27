# Reviewer's recomputation of the positional probabilities (exact rationals) and of the composed bounds.
from fractions import Fraction as Fr
from math import comb, log2
import sys
def L(x): return log2(float(x)) if x > 0 else float('-inf')
NPOS, NOCT, NROW, Q0, Q1 = 1 << 17, 1 << 14, 1 << 16, 37, 28
def hyp_ge(N, K, n, j):   # Pr[Hyp(N,K,n) >= j]
    return sum(Fr(comb(K, i) * comb(N - K, n - i), comb(N, n)) for i in range(j, min(K, n) + 1))
# ---------- occupancy profiles (partitions of 37 into parts <= 8)
def partitions(n, mx):
    if n == 0: yield []; return
    for p in range(min(n, mx), 0, -1):
        for rest in partitions(n - p, p): yield [p] + rest
tot = Fr(0); CNT = 0
denom = comb(NPOS, Q0)
from math import factorial
def e2low_given_k(k):   # Pr[>=2 of k uniform octets are < 32]
    return 1 - Fr(comb(NOCT - 32, k) + 32 * comb(NOCT - 32, k - 1), comb(NOCT, k))
E2 = {k: e2low_given_k(k) for k in range(1, 38)}
PN = {m: Fr(0) for m in range(2, 9)}; PNp = dict(PN); PNE = dict(PN); PA = {r: Fr(0) for r in range(0, 7)}
profs = []
for part in partitions(37, 8):
    CNT += 1; k = len(part)
    ways = 1
    for p in part: ways *= comb(8, p)
    mult = factorial(k)
    for v in set(part): mult //= factorial(part.count(v))
    pr = Fr(comb(NOCT, k) * mult * ways, denom)
    tot += pr
    for m in range(2, 9):
        N = sum(part[:m]); Np = sum(part[1:m + 1])
        if N >= 8: PN[m] += pr; PNE[m] += pr * E2[k]
        if Np >= 8: PNp[m] += pr
    for r in range(0, 7):
        N = sum(part[:r + 2]); Np = sum(part[1:r + 3])
        if Np >= 8: PA[r] += pr
        elif N >= 8: PA[r] += pr * E2[k]
print("profiles:", CNT, "total prob == 1:", tot == 1)
print("m     Pr[N_m>=8]  Pr[N'_m>=8]  Pr[N_m>=8 & E2low]")
for m in range(2, 8): print(" %d   %8.2f   %8.2f   %8.2f" % (m, L(PN[m]), L(PNp[m]), L(PNE[m])))
print("Pr[A_rho] exact union, rho=0..6:", ["%.2f" % L(PA[r]) for r in range(7)])
PL0 = hyp_ge(NPOS, 128, Q0, 13); PEL1 = hyp_ge(NROW, 16, Q1, 11)
print("Pr[L_0] = 2^%.2f  Pr[E_L1] = 2^%.2f" % (L(PL0), L(PEL1)))
q = Fr(41, NROW - 27)
def C74(qq, shift):   # sum_{rho} Pr[A_rho] C(28,rho+shift) q^(rho+shift), rho=1..5, plus tail
    terms = [PA[r] * comb(28, r + shift) * qq ** (r + shift) for r in range(1, 6)]
    tail = comb(28, 6 + shift) * qq ** (6 + shift)
    return terms, tail
t0, tail0 = C74(q, 0)
EGP_old = PL0 + PA[0] + sum(t0) + tail0
print("Corollary 7.4 (level1.md): terms rho=0..5:", ["%.2f" % L(x) for x in [PA[0]] + t0], "tail %.2f" % L(tail0), " Pr[E_GP'] <= 2^%.3f" % L(EGP_old))
# with the sum-of-columns version used in level1.md
PAs = {r: PNp[r + 2] + PNE[r + 2] for r in range(0, 6)}
EGP_old2 = PL0 + PAs[0] + sum(PAs[r] * comb(28, r) * q ** r for r in range(1, 6)) + comb(28, 6) * q ** 6
print("   same with Pr[A_rho] <= sum of the two columns: 2^%.3f" % L(EGP_old2))
# ---------- n_max
def p_nmax(j):
    tot = Fr(0)
    for s in (1, 1, 2, 4, 8):   # shells {0},{1},{2,3},{4..7},{8..15}
        # exactly s-1 rows of the shell opened (the remaining one is x, unopened)
        rows = Fr(s * comb(NROW - s, Q1 - (s - 1)), comb(NROW, Q1))
        tot += rows * hyp_ge(NPOS, 8 * s, Q0, j)
    return tot
PNM = {j: p_nmax(j) for j in range(1, 8)}
print("Pr[n_max>=j], j=1..7:", ["%.2f" % L(PNM[j]) for j in range(1, 8)])
ex6 = Fr(comb(8, 6) * comb(NPOS - 8, 31), comb(NPOS, Q0))
print("Pr[exactly 6 of Q0 in a fixed octet] = 2^%.3f ; two alias octets, row unopened: 2^%.3f" %
      (L(ex6), L(2 * ex6 * (1 - Fr(Q1, NROW)))))
PSh = sum(Fr(comb(NPOS - n, Q0 - n), comb(NPOS, Q0)) for n in (8, 16, 32))
print("Pr[E_Sh] = 2^%.2f" % L(PSh))
# E_4: o_4 + m_4 >= 13, bounded with positions in [128,256) in place of octets
PE4 = Fr(0)
for i in range(0, 38):
    pi = Fr(comb(128, i) * comb(NPOS - 128, Q0 - i), comb(NPOS, Q0))
    need = max(0, 13 - i)
    PE4 += pi * hyp_ge(NROW, 16, Q1, need) if need <= 16 else 0
print("Pr[E_4] <= 2^%.2f" % L(PE4))
# ---------- low-region DP: joint law of (x_low upper bound, #occupied octets < 32 capped at 2)
import numpy as np
def dp(shells, kthr):
    # shells: list of (size, kind); kind: 'z' no contribution but counts as low octet, 's' small shell (exact rule),
    # 'b' big shell (x <= max(0,min(o,m)-kthr)), '4' shell 4 (no contribution, low octet)
    XM = 9
    st = np.zeros((38, 29, XM, 3)); st[0, 0, 0, 0] = 1.0
    for size, kind in shells:
        new = np.zeros_like(st)
        for o in range(0, min(size, 37) + 1):
            for m in range(0, min(size, 28) + 1):
                w = float(comb(size, o)) * float(comb(size, m))
                if kind == 's': x = 0 if m == size else max(0, o + m - size)
                elif kind == 'b': x = max(0, min(o, m) - kthr)
                else: x = 0
                low = o if kind in ('z', 's', '4') else 0
                for xx in range(XM):
                    nx = min(XM - 1, xx + x)
                    for c in range(3):
                        nc = min(2, c + low)
                        src = st[:38 - o, :29 - m, xx, c]
                        if src.any(): new[o:, m:, nx, nc] += w * src
        st = new
    used = sum(s for s, _ in shells)
    out = np.zeros((XM, 3))
    for a in range(38):
        for b in range(29):
            w = float(Fr(comb(NOCT - used, 37 - a), comb(NOCT, 37))) * float(Fr(comb(NROW - used, 28 - b), comb(NROW, 28)))
            out += w * st[a, b]
    return out   # out[x][c]
SH = [(1, 'z'), (1, 'z'), (2, 's'), (4, 's'), (8, 's'), (16, '4'), (32, 'b'), (64, 'b'), (128, 'b')]
def tails(out):
    XM = out.shape[0]
    ge = [out[x:].sum() for x in range(XM)]            # Pr[x >= l]
    ge2 = [out[x:, 2].sum() for x in range(XM)]        # Pr[x >= l and >=2 octets < 32]
    return ge, ge2
res = {}
for kthr, label in ((2, "2x2 minors (verified here)"), (3, "3x3 minors (verified here for Theta_5,6; Theta_7 pending)")):
    o7 = dp(SH, kthr); g7, g72 = tails(o7)
    o5 = dp(SH[:7], kthr); g5, g52 = tails(o5)
    assert abs(o7.sum() - 1) < 1e-9
    res[kthr] = (g7, g72, g5, g52)
    print("low DP with", label)
    print("   Pr[r_low>=l], l=1..4:", ["%.2f" % log2(g7[l]) for l in range(1, 5)], " with E2low:", ["%.2f" % log2(g72[l]) for l in range(1, 5)])
    print("   Pr[x_<=5>=l], l=1..4:", ["%.2f" % log2(g5[l]) for l in range(1, 5)], " with E2low:", ["%.2f" % log2(g52[l]) for l in range(1, 5)])
def PAjoint(rho, ge, ge2, l):   # Pr[A_rho and x >= l] <= Pr[N'>=8] Pr[x>=l] + Pr[N>=8] Pr[x>=l, E2low]
    if rho >= 6: return ge[l]
    return float(PNp[rho + 2]) * ge[l] + float(PN[rho + 2]) * ge2[l]
fPA = {r: float(PA[r]) for r in range(7)}
def gp7(kthr):
    g7, g72, g5, g52 = res[kthr]
    main = [fPA[r] * comb(28, r + 1) * float(q) ** (r + 1) for r in range(1, 6)]
    tail = comb(28, 7) * float(q) ** 7
    low = sum(PAjoint(r, g7, g72, r) for r in range(1, 8))
    total = float(PL0) + float(PE4) + fPA[0] + sum(main) + tail + low
    return main, tail, low, total
def gp6(kthr):
    g7, g72, g5, g52 = res[kthr]
    q6 = 37.0 / (NROW - 64 - 27)
    low7 = sum(PAjoint(r, g7, g72, r) for r in range(1, 8))
    main = []; lowj = 0.0
    for mp in range(3, 29):
        cq = comb(28, mp) * q6 ** mp
        # l = 0
        rho = mp - 2
        main.append((fPA[rho] if rho <= 5 else 1.0) * cq)
        for l in range(1, 8):
            lowj += PAjoint(mp + l - 2, g5, g52, l) * cq
    total = float(PL0) + float(PE4) + fPA[0] + sum(main) + low7 + lowj
    return main, low7, lowj, total
for kthr in (2, 3):
    main, tail, low, tot7 = gp7(kthr)
    print("GP7 (kthr=%d): rho=1..5 terms %s tail %.2f low %.2f  => Pr[E_GP°] <= 2^%.3f" % (kthr, ["%.2f" % log2(x) for x in main], log2(tail), log2(low), log2(tot7)))
    main6, low7, lowj, tot6 = gp6(kthr)
    print("GP6 repaired (kthr=%d): m'=3..8 terms %s  sum(m'>=3) %.2f  low7 %.2f  joint low %.2f  => Pr[E_GP°] <= 2^%.3f" %
          (kthr, ["%.2f" % log2(x) for x in main6[:6]], log2(sum(main6)), log2(low7), log2(lowj), log2(tot6)))
    res[('gp7', kthr)] = tot7; res[('gp6', kthr)] = tot6
print("rho=0 floor of the positional event: Pr[A_0] = 2^%.2f" % L(PA[0]))
# ---------- compositions
import json
pp = {2048: [-15.145, -31.291, -48.023, -65.170, -82.640, -100.374, -118.332],
      2560: [-20.296, -41.593, -63.475, -85.774, -108.395, -131.280, -154.388],
      3072: [-24.529, -50.059, -76.175, -102.707, -129.561, -156.679, -184.020],
      4096: [-31.220, -63.442, -96.249, -129.472, -163.017, -196.827, -230.860]}   # mymatch.log (own implementation)
ppdead = [-28.90, -43.82, -59.40, -75.37, -91.62, -108.12]     # t100-dead (their script, re-run; 2,048 only)
notG = 2.0 ** -90.51
def compose(pvec, egp, crit):
    p = lambda r: 2.0 ** pvec[r - 1] * (1 + 2.0 ** -37)
    if crit == 1:
        alias = p(7) + sum(float(PNM[j]) * p(7 - j) for j in range(1, 7))
        pos = p(1) * (egp + float(PEL1)); floor = 0.0
    else:
        alias = p(6) + sum(float(PNM[j]) * p(6 - j) for j in range(1, 6))
        pos = egp + float(PEL1); floor = float(PNM[6])
    return alias, pos, floor, alias + pos + floor + notG
for name, egp in (("E_GP' (level1.md, Lemma 7.2)", float(EGP_old)), ("E_GP° GP7", res[('gp7', 2)]), ("E_GP° GP6 repaired", res[('gp6', 2)]),
                  ("rho=0 part only (NOT proved)", fPA[0] + float(PL0))):
    for P in (2048, 2560, 3072, 4096):
        a1 = compose(pp[P], egp, 1); a2 = compose(pp[P], egp, 2)
        print("%-32s P=%d  d>=1: alias %.2f pos %.2f total %.2f | d>=2: line %.2f pos %.2f floor %.2f total %.2f" %
              (name, P, log2(a1[0]), log2(a1[1]), log2(a1[3]), log2(a2[0]), log2(a2[1]), log2(a2[2]), log2(a2[3])))
    a1 = compose(ppdead + [-118.33], egp, 1); a2 = compose(ppdead + [-118.33], egp, 2)
    print("%-32s P=2048 adaptive reserve (t100-dead) d>=1: alias %.2f pos %.2f total %.2f | d>=2: line %.2f total %.2f" %
          (name, log2(a1[0]), log2(a1[1]), log2(a1[3] + float(PSh) * 2 ** -15.145), log2(a2[0]), log2(a2[3])))
# level 0
rho = Fr(1, 2 ** 128 - 1)
for P, p14, p11, p13, p10, deg in ((2048, -117.779, -89.323, -108.199, -80.053, 13768), (2560, -190.173, -146.107, -175.374, -131.657, 13528),
                                    (3072, -249.447, -192.677, -230.413, -173.993, 13528), (4096, -343.128, -266.282, -317.402, -240.907, 13528)):
    Q1_ = 131035 * 1192 * float(rho); ED = 2.0 ** -99.97
    tot = deg * float(rho) + (1 + 2.0 ** -37) * (2.0 ** p14 + 2.0 ** p13 * Q1_ + ED * 2.0 ** p11 + 2.0 ** p10 * Q1_)
    old = 2.0 ** -111.1 + 2.0 ** p14 + 2.0 ** -99.97 + 2048 * 196544 * float(rho) * (P / 2048)
    print("level 0, P=%d: Theorem L0+ total 2^%.3f ; old route (K0 + t>=14 + E_D + Theorem R with degree P) 2^%.2f" % (P, log2(tot), log2(old)))
print("Q_1 = 2^%.2f, 13768 rho = 2^%.3f, Theorem R term 2048*196544*rho = 2^%.3f, E_D union 2074*131035/2^128 = 2^%.3f" %
      (L(131035 * 1192 * rho), L(13768 * rho), L(2048 * 196544 * rho), L(Fr(2074 * 131035, 2 ** 128))))
