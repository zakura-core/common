# Consolidation recomputation for target100.md.  Own code; exact integers / rationals for every positional
# probability (including the low-shell dynamic programme, which t100/review/rvnumbers.py does in floats).
# Matching tails p'_r, p_t are inputs (float logs of three implementations: l1/match/mb2.py, t100/mask/mbm.py,
# t100/review/mymatch.py), entered rounded UP in the third decimal.
from fractions import Fraction as Fr
from math import comb, log2, factorial
def L(x):
    x = Fr(x)
    if x == 0: return float('-inf')
    return log2(x.numerator) - log2(x.denominator)
NPOS, NOCT, NROW, T0, T1 = 1 << 17, 1 << 14, 1 << 16, 37, 28
RHO = Fr(1, 2**128 - 1)
def hyp_ge(N, K, n, j):
    return sum(Fr(comb(K, i) * comb(N - K, n - i), comb(N, n)) for i in range(max(j, 0), min(K, n) + 1))

# ---- 1. occupancy profiles: counts c_i = number of octets holding exactly i opened positions
def profiles(n, i=8):
    if i == 0:
        if n == 0: yield ()
        return
    for c in range(n // i, -1, -1):
        for rest in profiles(n - c * i, i - 1): yield (c,) + rest      # (c_8, c_7, .., c_1)
den = comb(NPOS, T0)
def e2low(k):   # Pr[at least two of k uniform distinct octets are < 32]
    return 1 - Fr(comb(NOCT - 32, k) + 32 * comb(NOCT - 32, k - 1), comb(NOCT, k))
tot = Fr(0); nprof = 0
PN = {}; PNp = {}; PNE = {}; PA = {}
for m in range(2, 9): PN[m] = PNp[m] = PNE[m] = Fr(0)
for r in range(0, 7): PA[r] = Fr(0)
for prof in profiles(T0):
    nprof += 1
    k = sum(prof)
    ways = factorial(NOCT) // factorial(NOCT - k)
    for idx, c in enumerate(prof):
        size = 8 - idx
        ways = ways // factorial(c) * comb(8, size) ** c
    pr = Fr(ways, den); tot += pr
    parts = []
    for idx, c in enumerate(prof): parts += [8 - idx] * c
    e2 = e2low(k)
    for m in range(2, 9):
        N = sum(parts[:m]); Np = sum(parts[1:m + 1])
        if N >= 8: PN[m] += pr; PNE[m] += pr * e2
        if Np >= 8: PNp[m] += pr
    for r in range(0, 7):
        N = sum(parts[:r + 2]); Np = sum(parts[1:r + 3])
        if Np >= 8: PA[r] += pr
        elif N >= 8: PA[r] += pr * e2
print("occupancy profiles: %d, total probability exactly 1: %s" % (nprof, tot == 1))
print("log2 Pr[A_rho], rho=0..6:", " ".join("%.3f" % L(PA[r]) for r in range(7)))
PL0 = hyp_ge(NPOS, 128, T0, 13); PEL1 = hyp_ge(NROW, 16, T1, 11)
print("log2 Pr[L_0] = %.3f, Pr[E_L1] = %.3f" % (L(PL0), L(PEL1)))
# E_4 = {o_4 + m_4 >= 13}; o_4 <= number of opened positions in [128,256)
PE4 = sum(Fr(comb(128, i) * comb(NPOS - 128, T0 - i), den) * hyp_ge(NROW, 16, T1, 13 - i) for i in range(0, T0 + 1))
print("log2 Pr[E_4] <= %.3f" % L(PE4))

# ---- 2. old Corollary 7.4 (check against level1.md: 2^-42.97)
q41 = Fr(41, NROW - 27)
old = PL0 + PA[0] + sum(PA[r] * comb(28, r) * q41**r for r in range(1, 6)) + comb(28, 6) * q41**6
print("Corollary 7.4 of level1.md: Pr[E_GP'] <= 2^%.3f" % L(old))

# ---- 3. low region: exact joint law of (X, c) for a uniform 37-subset of octets and a uniform 28-subset of
# rows, X = sum over shells of the proved upper bound for x_s (capped at XM), c = min(2, #octets < 32).
XM = 9
def xbound(kind, size, o, m):
    if kind == 's':                      # shells 1,2,3 (all minors of Theta nonzero): exact dimension
        return 0 if m == size else max(0, o + m - size)
    if kind == 'b':                      # shells 5,6,7: entries and 2x2 minors of Theta and Theta^-1 nonzero
        xo = max(0, o - 2) if size - m >= 2 else o          # octet side needs 2 unopened rows in the shell
        xr = max(0, m - 2) if size - o >= 2 else m          # row side needs 2 unoccupied octets in the shell
        return min(xo, xr)
    return 0                             # shells -1, 0 (aliases, counted in Z0) and shell 4 (outside E_4)
SHELLS = [(1, 'z'), (1, 'z'), (2, 's'), (4, 's'), (8, 's'), (16, 'z'), (32, 'b'), (64, 'b'), (128, 'b')]
def lowlaw(shells):
    st = {(0, 0, 0, 0): 1}               # (octets used, rows used, X, c) -> number of (octet set, row set) pairs
    for idx, (size, kind) in enumerate(shells):
        islow = idx <= 5
        new = {}
        tr = [(o, m, comb(size, o) * comb(size, m), xbound(kind, size, o, m)) for o in range(min(size, T0) + 1) for m in range(min(size, T1) + 1)]
        for (a, b, x, c), w in st.items():
            for o, m, ww, dx in tr:
                if a + o > T0 or b + m > T1: continue
                key = (a + o, b + m, min(XM - 1, x + dx), min(2, c + o) if islow else c)
                new[key] = new.get(key, 0) + w * ww
        st = new
    used = sum(s for s, _ in shells)
    out = {}
    D = comb(NOCT, T0) * comb(NROW, T1)
    for (a, b, x, c), w in st.items():
        out[(x, c)] = out.get((x, c), 0) + w * comb(NOCT - used, T0 - a) * comb(NROW - used, T1 - b)
    assert sum(out.values()) == D
    ge = [Fr(sum(v for (x, c), v in out.items() if x >= l), D) for l in range(XM)]
    ge2 = [Fr(sum(v for (x, c), v in out.items() if x >= l and c == 2), D) for l in range(XM)]
    return ge, ge2
g7, g72 = lowlaw(SHELLS)          # r_low  (shells <= 7)
g5, g52 = lowlaw(SHELLS[:7])      # x_{<=5}
print("log2 Pr[r_low >= l], l=1..8:", " ".join("%.2f" % L(g7[l]) for l in range(1, 9)))
print("   with E_2low:             ", " ".join("%.2f" % L(g72[l]) for l in range(1, 9)))
print("log2 Pr[x_{<=5} >= l], l=1..8:", " ".join("%.2f" % L(g5[l]) for l in range(1, 9)))
print("   with E_2low:               ", " ".join("%.2f" % L(g52[l]) for l in range(1, 9)))
def PAj(rho, ge, ge2, l):         # Pr[A_rho and X >= l]
    if rho >= 6: return ge[l]
    return PNp[rho + 2] * ge[l] + PN[rho + 2] * ge2[l]

# ---- 4. Theorem GP7
main7 = [PA[r] * comb(28, r + 1) * q41**(r + 1) for r in range(1, 6)]
tail7 = comb(28, 7) * q41**7
low7 = sum(PAj(r, g7, g72, r) for r in range(1, 6)) + g7[6]     # union over rho >= 6 of {r_low >= rho} = {r_low >= 6}
GP7 = PL0 + PE4 + PA[0] + sum(main7) + tail7 + low7
print("GP7: rho=1..5 %s tail %.2f low %.2f  A_0 %.2f  => Pr[E_GP°] <= 2^%.3f" %
      (" ".join("%.2f" % L(x) for x in main7), L(tail7), L(low7), L(PA[0]), L(GP7)))

# ---- 5. Theorem GP6' (reviewer's repair): level-6 steps on rows >= 64, q6 = 37/(2^16 - 64 - 27)
q6 = Fr(37, NROW - 64 - 27)
c6 = lambda m: comb(28, m) * q6**m
main6 = [PA[r] * c6(r + 2) for r in range(1, 6)]
tail6 = c6(8)                                                   # rho >= 6, l = 0: nullity >= 8
joint = Fr(0)
for mp in range(3, 29):                                         # l >= 1, nullity >= mp = rho - l + 2 >= 3
    for l in range(1, XM - 1):
        joint += PAj(mp + l - 2, g5, g52, l) * c6(mp)
joint += g5[XM - 1]                                             # all cases with x_{<=5} >= 8
GP6 = PL0 + PE4 + PA[0] + sum(main6) + tail6 + low7 + joint
print("GP6': rho=1..5 %s tail %.2f low7 %.2f joint-low %.2f => Pr[E_GP°] <= 2^%.3f" %
      (" ".join("%.2f" % L(x) for x in main6), L(tail6), L(low7), L(joint), L(GP6)))
RHO0 = PL0 + PA[0]

# ---- 6. n_max and the floor
def p_nmax(j):
    t = Fr(0)
    for s in (1, 1, 2, 4, 8):
        rows = Fr(s * comb(NROW - s, T1 - (s - 1)), comb(NROW, T1))
        t += rows * hyp_ge(NPOS, 8 * s, T0, j)
    return t
PNM = {j: p_nmax(j) for j in range(1, 8)}
print("log2 Pr[n_max >= j], j=1..7:", " ".join("%.2f" % L(PNM[j]) for j in range(1, 8)))
ex6 = Fr(comb(8, 6) * comb(NPOS - 8, 31), den)
print("log2 Pr[exactly 6 opened positions in a fixed octet] = %.3f ; x2 alias octets, row unopened: %.3f" % (L(ex6), L(2 * ex6 * (1 - Fr(T1, NROW)))))

# ---- 7. challenge events of level 1 and Theorem R at P pad columns
def notG(P):
    kx = NROW * Fr(2689786 + 160) * RHO
    bx = NROW * Fr(255765, 2**128)
    ee1 = Fr(comb(37, 7) * 3, 2**128)
    edp = 19216 * RHO; A = Fr(7140, 2**128); zs = Fr(87, 2**128); N = 14 * RHO
    R = P * (1 + 196543) * RHO
    return kx + bx + ee1 + edp + A + zs + N, R
for P in (2048, 2560, 3072, 4096):
    g, R = notG(P)
    print("P=%d: Pr[not G] <= 2^%.3f, Theorem R term (degree bound P) 2^%.3f, sum 2^%.3f" % (P, L(g), L(R), L(g + R)))

# ---- 8. compositions
def P2(v): return Fr(2.0 ** (v + 0.0005))        # exact rational of a float slightly above 2^v
pp = {2048: [-15.145, -31.291, -48.023, -65.170, -82.640, -100.374, -118.332],
      2560: [-20.296, -41.593, -63.475, -85.774, -108.395, -131.280, -154.388],
      3072: [-24.529, -50.059, -76.175, -102.707, -129.561, -156.679, -184.020],
      4096: [-31.220, -63.442, -96.249, -129.472, -163.017, -196.827, -230.860]}
ppdead = [-28.90, -43.82, -59.40, -75.37, -91.62, -108.12, -118.33]
bias = 1 + Fr(1, 2**37)
def level1(pvec, egp, P, crit):
    p = lambda r: P2(pvec[r - 1]) * bias
    g, R = notG(P)
    if crit == 2:
        line = p(6) + sum(PNM[j] * p(6 - j) for j in range(1, 6))
        pos = egp + PEL1; floor = PNM[6]
    else:
        line = p(7) + sum(PNM[j] * p(7 - j) for j in range(1, 7))
        pos = p(1) * (egp + PEL1); floor = Fr(0)
    return line, pos, floor, g + R, line + pos + floor + g + R
def level0(P):
    deg = 13768 if P == 2048 else 13528
    pt = {2048: (-117.779, -108.199, -89.323, -80.053), 2560: (-190.173, -175.374, -146.107, -131.657),
          3072: (-249.447, -230.413, -192.677, -173.993), 4096: (-343.128, -317.402, -266.282, -240.907)}[P]
    p14, p13, p11, p10 = [P2(v) for v in pt]
    Q1 = 131035 * 1192 * RHO; Q2 = 131035 * comb(1192, 2) * RHO**2
    ED = Fr(2074 * 131035, 2**128) + Fr(13 * 2**17 + 78, 2**128)
    return deg * RHO + bias * (p14 + p13 * Q1 + ED * p11 + p10 * Q1 + 4 * Q2)
print("E_D bound used: 2^%.3f" % L(Fr(2074 * 131035, 2**128) + Fr(13 * 2**17 + 78, 2**128)))
for P in (2048, 2560, 3072, 4096):
    l0 = level0(P)
    print("== P = %d pads ==  level 0 (Theorem L0+): 2^%.3f" % (P, L(l0)))
    for name, egp in (("GP7", GP7), ("GP6'", GP6), ("rho=0 only (NOT proved)", RHO0), ("old E_GP'", old)):
        for crit in (2, 1):
            line, pos, floor, ch, tot1 = level1(pp[P], egp, P, crit)
            print("   %-24s d>=%d: line %.2f | positional %.2f | floor %.2f | challenge+R %.2f | level 1 %.3f | both trees %.3f" %
                  (name, crit, L(line), L(pos), L(floor) if floor else float('-inf'), L(ch), L(tot1), L(tot1 + l0)))
PSh = sum(Fr(comb(NPOS - n, T0 - n), den) for n in (8, 16, 32))
print("== P = 2048, adaptive reserve of t100-dead (d>=1 only; + Pr[E_Sh] p'_1) ==  log2 Pr[E_Sh] = %.2f" % L(PSh))
for name, egp in (("GP7", GP7), ("GP6'", GP6)):
    line, pos, floor, ch, tot1 = level1(ppdead, egp, 2048, 1)
    tot1 += PSh * P2(-15.145)
    print("   %-6s d>=1: level 1 %.3f | both trees %.3f" % (name, L(tot1), L(tot1 + level0(2048))))
# ---- 9. graded (averaged) form: per-query coefficient  Pr[E_2] |F|^-1 + |F|^-2  (position-bound leaf hash)
for name, e2 in (("GP7", GP7), ("GP6'", GP6)):
    tot = level1(pp[2048], e2, 2048, 2)[4] + level0(2048)
    print("graded form, %s at 2,048 pads: per-query coefficient Pr[E_2] 2^-128 + 2^-256 <= 2^%.2f (position-bound); x196,543 position-free: 2^%.2f" %
          (name, L(tot * Fr(1, 2**128) + Fr(1, 2**256)), L(196543 * (tot * Fr(1, 2**128) + Fr(1, 2**256)))))
# ---- 10. extra digits for the figures quoted to two decimals in target100.md
print("-- extra digits --")
for P in (2048, 2560, 3072, 4096):
    g, R = notG(P)
    o = [L(g), L(g + R)]
    for egp in (GP7, GP6, RHO0):
        for crit in (2, 1):
            line, pos, floor, ch, tot1 = level1(pp[P], egp, P, crit)
            o += [L(line), L(tot1 + level0(P))]
    print(P, " ".join("%.4f" % v for v in o), "level0 %.4f" % L(level0(P)))
print("GP7 %.4f GP6' %.4f A_0 %.4f n_max>=6 %.4f n_max>=5 %.4f n_max>=4 %.4f" % (L(GP7), L(GP6), L(PA[0]), L(PNM[6]), L(PNM[5]), L(PNM[4])))
print("(K_x) union %.4f (B_x) union %.4f E_e1 %.4f" % (L(NROW * Fr(2689786 + 160) * RHO), L(NROW * Fr(255765, 2**128)), L(Fr(comb(37, 7) * 3, 2**128))))
