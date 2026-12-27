from fractions import Fraction as Fr
from math import comb, log2
import math
def L(x):
    x = Fr(x); n, d = x.numerator, x.denominator
    sn, sd = max(0, n.bit_length()-900), max(0, d.bit_length()-900)
    return math.log2(n >> sn) + sn - math.log2(d >> sd) - sd
F1 = 2**128 - 1
rho = Fr(1, F1)
def up(e):  # rational >= 2^e (e negative decimal), rounding up at 1e-6
    return Fr(math.ceil(2**(e + 200) * (1 + 1e-12)), 2**200)
p = {14: up(-117.7784), 13: up(-108.1989), 12: up(-98.7093), 11: up(-89.3227), 10: up(-80.0526), 9: up(-70.9136), 8: up(-61.9220),
     7: up(-53.0972), 6: up(-44.4629), 5: up(-36.0497), 4: up(-27.8987), 3: up(-20.0693), 2: up(-12.6548), 1: up(-5.8255), 0: Fr(1),15: up(-127.4347)}
Q = lambda j: Fr(1) if j == 0 else Fr(131035 * comb(1192, j)) * rho**j
cP = 14 + 7140 + 6540 + 39 + 15 + 18 + 1 + 1
assert cP == 13768
ED = Fr(131035 * 2074 + 13 * 2**17 + 78, 2**128)
print("c_P rho", L(cP * rho), " Pr[E_D]", L(ED), " Q_1", L(Q(1)), " Q_2", L(Q(2)))
def tier1(Dreq):
    th, thE = 16 - Dreq, 13 - Dreq
    s = sum(p[th - j] * Q(j) for j in range(0, th + 1)) + ED * p[thE] + sum(p[thE - j] * Q(j) for j in range(1, thE + 1))
    return cP * rho + (1 + Fr(1, 2**37)) * s
for Dreq in (2, 3, 4):
    print(f"Pr[some unopened L0 row d_x <= {Dreq-1}] log2 <= {L(tier1(Dreq)):.4f}")
t = tier1(2)
print("tier1 + 2^-217:", L(t + Fr(1, 2**217)), " < 2^-100:", t + Fr(1,2**217) < Fr(1, 2**100), " <= 0.9138*2^-114:", t < Fr(9138, 10000) / 2**114)
print("without E_D bound:", L(cP*rho + (1+Fr(1,2**37))*(p[14] + p[11])))
# eps_coll
nfin = 2**20
print("eps_coll (C(nfin,2)+3)/2^256:", L(Fr(comb(nfin, 2) + 3, 2**256)))
# Lemma KP
E = Fr(0)
prev = Fr(0)
bnd = lambda k: (Fr(k, F1)) ** (16 // k)   # Pr[rho <= k-1]
# E|F|^-rho <= sum_{k=1..16} |F|^-(k-1) Pr[rho<=k-1] + |F|^-16   (crude: Pr[rho = k-1] <= Pr[rho <= k-1])
Eb = sum(Fr(1, 2**(128 * (k - 1))) * bnd(k) for k in range(1, 17)) + Fr(1, 2**(128 * 16))
print("E|F|^-rho <=", L(Eb), " delta_0 (2^17 rows) <=", L(comb(2**17, 2) * Eb), " (2^18 rows)", L(comb(2**18, 2) * Eb))
def table(n0, o0, n1, o1, depth, label):
    h0, h1 = n0 - o0, n1 - o1
    print(f"== {label}: hidden L0 {h0}, hidden L1 {h1}; bytes saved {o0*32}")
    print("  salt1 per query", L(Fr(h1, 2**256)), "const", L(Fr(comb(h1, 2), 2**256)),
          "| leaf0 pf per query", L(Fr(h0, 2**256)), "| salted today per query", L(Fr(h0 + h1, 2**256)), "const", L(Fr(comb(h0 + h1, 2), 2**256)))
    nseed, ng = 6, 64
    for e in (64, 100, 128):
        Qn = 2**e
        fs_common = depth * Qn + (1 + ng) * Qn + nfin * (Qn + 1)
        prg = nseed * Qn
        fsh = Fr(Qn) * (1 + Fr(1, 2**760)) + fs_common
        salt1 = (Qn + o1) * h1 + comb(h1, 2)
        leaf_pb = Qn + o0
        leaf_pf = (Qn + o0) * h0 + Fr(1, 2**(853 - 256))  # delta_0 * 2^256, crude
        prgs = (nseed + 1) * Qn
        fss = Qn + fs_common
        conv = n0 * Qn + (n0 - 1) * Qn + Qn + 2
        out = []
        for leaf in (leaf_pb, leaf_pf):
            dh = Fr(prg + fsh + salt1 + leaf, 2**256)
            drel = dh + Fr(prgs + fss + conv, 2**256)
            out.append((L(dh), L(drel), L(Fr(salt1 + leaf, 2**256))))
        salted = Fr((Qn + o0 + o1) * (h0 + h1) + comb(h0 + h1, 2), 2**256)
        print(f"  Q=2^{e}: Delta_h hash pb {out[0][0]:.2f} pf {out[1][0]:.2f} | Delta_rel pb {out[0][1]:.2f} pf {out[1][1]:.2f} | leaf hybrid pb {out[0][2]:.2f} pf {out[1][2]:.2f} | salted leaf {L(salted):.2f}")
table(2**17, 37, 2**16, 28, 17, "stand-in N=2^15")
table(2**18, 38, 2**17, 28, 18, "N=2^16 (carried over; tier 1 not proved)")
print("scope: 28770 ->", L(28770 * rho), " 29250 ->", L(29250 * rho))
