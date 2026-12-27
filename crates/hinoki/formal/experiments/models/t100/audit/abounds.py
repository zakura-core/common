# Audit recomputation of the headline bounds of target100.md.  Own code, written from the definitions in
# level1.md secs 4-9 and target100.md secs 4-7.  Position laws exact (Fractions); matching tails from amatch.json
# (own float implementation), rounded up by 0.001.
from fractions import Fraction as Fr
from math import comb, log2, factorial
import json, sys
def lg(x):
    x = Fr(x)
    return float('-inf') if x == 0 else log2(x.numerator) - log2(x.denominator)
NP_, NO_, NR_ = 2**17, 2**14, 2**16
rho = Fr(1, 2**128 - 1)
def hyp_ge(N, K, n, j): return sum(Fr(comb(K, i) * comb(N - K, n - i), comb(N, n)) for i in range(j, min(K, n) + 1))
# --- occupancy profiles: partitions of 37 into parts <= 8
def parts(n, mx):
    if n == 0: yield []; return
    for p in range(min(n, mx), 0, -1):
        for r in parts(n - p, p): yield [p] + r
D0 = comb(NP_, 37)
def e2low(k):   # >= 2 of k uniform distinct octets below 32
    return 1 - Fr(comb(NO_ - 32, k), comb(NO_, k)) - Fr(32 * comb(NO_ - 32, k - 1), comb(NO_, k))
PN = [Fr(0)] * 12; PNp = [Fr(0)] * 12; PA = [Fr(0)] * 9; tot = Fr(0); npf = 0
for pt in parts(37, 8):
    npf += 1; k = len(pt)
    w = 1
    for j in range(k): w *= (NO_ - j)
    for s in set(pt): w //= factorial(pt.count(s))
    for s in pt: w *= comb(8, s)
    pr = Fr(w, D0); tot += pr; e2 = e2low(k)
    for m in range(2, 12):
        if sum(pt[:m]) >= 8: PN[m] += pr
        if sum(pt[1:m + 1]) >= 8: PNp[m] += pr
    for r in range(9):
        if sum(pt[1:r + 3]) >= 8: PA[r] += pr
        elif sum(pt[:r + 2]) >= 8: PA[r] += pr * e2
assert tot == 1
print("profiles", npf, "Pr[A_rho] rho=0..6:", " ".join("%.3f" % lg(PA[r]) for r in range(7)))
PL0 = hyp_ge(NP_, 128, 37, 13); PEL1 = hyp_ge(NR_, 16, 28, 11)
PE4 = sum(Fr(comb(128, i) * comb(NP_ - 128, 37 - i), D0) * hyp_ge(NR_, 16, 28, max(0, 13 - i)) for i in range(38))
print("L_0 %.3f  E_L1 %.3f  E_4 %.3f" % (lg(PL0), lg(PEL1), lg(PE4)))
# --- low-shell law, 37 uniform octets x 28 uniform rows.  integer counts.
def xrule(s, size, o, m):
    if s in (1, 2, 3): return 0 if m == size else max(0, o + m - size)
    if s in (5, 6, 7):
        xo = max(0, o - 2) if size - m >= 2 else o
        xr = max(0, m - 2) if size - o >= 2 else m
        return min(xo, xr)
    return 0
CAP = 9
def law(top):
    shells = [(-1, 1), (0, 1)] + [(s, 2**s) for s in range(1, top + 1)]
    st = {(0, 0, 0, 0): 1}
    for s, size in shells:
        nw = {}
        for o in range(min(size, 37) + 1):
            for m in range(min(size, 28) + 1):
                ww = comb(size, o) * comb(size, m); dx = xrule(s, size, o, m)
                for (a, b, x, c), w in st.items():
                    if a + o > 37 or b + m > 28: continue
                    key = (a + o, b + m, min(CAP, x + dx), min(2, c + o) if s <= 4 else c)
                    nw[key] = nw.get(key, 0) + w * ww
        st = nw
    used = 2**(top + 1)
    ge = [0] * (CAP + 1); ge2 = [0] * (CAP + 1); tt = 0
    for (a, b, x, c), w in st.items():
        v = w * comb(NO_ - used, 37 - a) * comb(NR_ - used, 28 - b); tt += v
        for l in range(x + 1):
            ge[l] += v
            if c == 2: ge2[l] += v
    Dn = comb(NO_, 37) * comb(NR_, 28); assert tt == Dn
    return [Fr(g, Dn) for g in ge], [Fr(g, Dn) for g in ge2]
g7, g7e = law(7); g5, g5e = law(5)
print("Pr[r_low>=l] l=1..6:", " ".join("%.2f" % lg(g7[l]) for l in range(1, 7)))
print("Pr[x<=5>=l] l=1..4:", " ".join("%.2f" % lg(g5[l]) for l in range(1, 5)))
def PAX(r, g, ge, l):
    if r >= 6: return g[min(l, CAP)]
    return PNp[r + 2] * g[min(l, CAP)] + PN[r + 2] * ge[min(l, CAP)]
q7 = Fr(41, NR_ - 27); q6 = Fr(37, NR_ - 64 - 27)
low = sum(PAX(r, g7, g7e, r) for r in range(1, 6)) + g7[6]
GP7 = PL0 + PE4 + PA[0] + sum(PA[r] * comb(28, r + 1) * q7**(r + 1) for r in range(1, 6)) + comb(28, 7) * q7**7 + low
joint = Fr(0)
for m in range(3, 29):
    for l in range(1, CAP):
        joint += PAX(m + l - 2, g5, g5e, l) * comb(28, m) * q6**m
joint += g5[CAP]
GP6 = PL0 + PE4 + PA[0] + sum(PA[r] * comb(28, r + 2) * q6**(r + 2) for r in range(1, 6)) + comb(28, 8) * q6**8 + low + joint
old = PL0 + sum(PA[r] * comb(28, r) * q7**r for r in range(0, 6)) + comb(28, 6) * q7**6
print("E_GP' (level1.md Cor 7.4) %.3f ; GP7 %.4f ; GP6' %.4f ; A_0 %.3f ; low %.2f ; joint %.2f" % (lg(old), lg(GP7), lg(GP6), lg(PA[0]), lg(low), lg(joint)))
# --- n_max and the floor
def pn(j):
    return sum(Fr(s * comb(NR_ - s, 28 - (s - 1)), comb(NR_, 28)) * hyp_ge(NP_, 8 * s, 37, j) for s in (1, 1, 2, 4, 8))
PNM = {j: pn(j) for j in range(1, 8)}
print("Pr[n_max>=j] j=1..7:", " ".join("%.3f" % lg(PNM[j]) for j in range(1, 8)))
ex6 = Fr(comb(8, 6) * comb(NP_ - 8, 31), D0)
# floor: exactly 6 in alias octet P, other 31 in distinct octets >= 32, row P unopened, no dependent level-1 step
cond = Fr(comb(NO_ - 32, 31) * 8**31, comb(NP_ - 8, 31))
other = 1 - 28 * q7 - Fr(28, NR_)
# --- challenge events (inherited degree counts; arithmetic only)
def chal(P):
    g = NR_ * Fr(2689786 + 160) * rho + NR_ * Fr(255765, 2**128) + Fr(comb(37, 7) * 3, 2**128) + 19216 * rho + Fr(7140, 2**128) + Fr(87, 2**128) + 14 * rho
    return g, P * (1 + 196543) * rho
tails = json.load(open("amatch.json"))
up = lambda v: Fr(2.0 ** (v + 0.001))
bias = 1 + Fr(1, 2**37)
ED = Fr(2074 * 131035 + 13 * 2**17 + 78, 2**128)
res = {}
for P in (2048, 2560, 3072, 4096):
    tl = tails[str(P)]; p1 = [None] + [up(v) * bias for v in tl["l1"]]; p0 = {int(k): up(v) for k, v in tl["l0"].items()}
    g, R = chal(P)
    Q1 = 131035 * 1192 * rho; Q2 = 131035 * comb(1192, 2) * rho**2
    c = 13768 if P == 2048 else 13528
    l0 = c * rho + bias * (p0[14] + p0[13] * Q1 + ED * p0[11] + p0[10] * Q1 + 4 * Q2)
    l0_noED = c * rho + bias * (p0[14] + p0[13] * Q1 + p0[11] + p0[10] * Q1 + 4 * Q2)
    line2 = p1[6] + sum(PNM[j] * p1[6 - j] for j in range(1, 6))
    line1 = p1[7] + sum(PNM[j] * p1[7 - j] for j in range(1, 7))
    row = {"l0": lg(l0), "l0_noED": lg(l0_noED), "line2": lg(line2), "chal": lg(g + R)}
    for nm, gp in (("GP7", GP7), ("GP6'", GP6), ("rho0", PL0 + PA[0])):
        row[nm + " E2"] = lg(line2 + PNM[6] + gp + PEL1 + g + R + l0)
        row[nm + " E1"] = lg(line1 + p1[1] * (gp + PEL1) + g + R + l0)
    # floor at this pad size: subtract dead word (p'_1), challenge events
    fl = 2 * ex6 * cond * other * (1 - p1[1]) - (g + R) - PEL1 - PE4
    row["floor"] = lg(fl)
    res[P] = row
    print(P, " ".join("%s=%.3f" % kv for kv in row.items()))
print("exactly 6 in a fixed octet %.3f ; cond %.5f ; other %.5f" % (lg(ex6), float(cond), float(other)))
# adaptive reserve (t100-dead tails taken as INPUT, not re-derived), 2048 only
pd = [None] + [up(v) * bias for v in (-28.90, -43.82, -59.40, -75.37, -91.62, -108.12, -118.33)]
PSh = sum(Fr(comb(NP_ - n, 37 - n), D0) for n in (8, 16, 32))
g, R = chal(2048); tl = tails["2048"]; p0 = {int(k): up(v) for k, v in tl["l0"].items()}
l0 = 13768 * rho + bias * (p0[14] + ED * p0[11]) + 2**-200
for nm, gp in (("GP7", GP7), ("GP6'", GP6)):
    v = pd[7] + sum(PNM[j] * pd[7 - j] for j in range(1, 7)) + pd[1] * (gp + PEL1) + g + R + PSh * up(tl["l1"][0]) + l0
    print("adaptive reserve, E_1,", nm, "%.3f" % lg(v), " E_Sh %.2f" % lg(PSh))
# Corollary G coefficient
for nm, gp in (("GP7", GP7), ("GP6'", GP6)):
    e2 = Fr(2.0 ** res[2048][nm + " E2"])
    print("Corollary G coefficient", nm, "%.2f" % lg(e2 * Fr(1, 2**128) + Fr(1, 2**256)))
print("hash numbers: 196543*2^-128 = 2^%.2f ; *2^-256 = 2^%.2f ; 196608*2^-256 = 2^%.2f" % (log2(196543) - 128, log2(196543) - 256, log2(196608) - 256))
print("pairs: C(131035,2)+C(65508,2) = 2^%.2f ; pair const d>=2: 2^%.2f ; d>=1 2^%.2f" % (log2(comb(131035, 2) + comb(65508, 2)), log2(comb(131035, 2) + comb(65508, 2)) - 256, log2(comb(131035, 2) + comb(65508, 2)) - 128))
print("Lemma K: (2/(2^128-1))^8 = 2^%.1f" % (8 * (1 - 128)))
