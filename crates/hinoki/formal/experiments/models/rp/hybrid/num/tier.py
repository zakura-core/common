# rp-hybrid: exact-rational totals under rule P_80 (own code).
from fractions import Fraction as Fr
from math import comb, log2
import sys
RHO = Fr(1, 2**128 - 1)
def l2(x):
    x = Fr(x); n, d = x.numerator, x.denominator
    # log2 of a positive rational via bit shifts (exact to ~1e-15)
    sh = max(n.bit_length(), d.bit_length()) - 1000
    if sh > 0: n >>= sh; d >>= sh
    return log2(n) - log2(d) if n.bit_length() < 1000 and d.bit_length() < 1000 else (n.bit_length() - d.bit_length())
def l2big(x):
    n, d = x.numerator, x.denominator
    def lb(v):
        b = v.bit_length()
        return (b - 64) + log2(v >> (b - 64)) if b > 64 else log2(v)
    return lb(n) - lb(d)
# ---------- Theorem KS matching tail under the rule, exact rationals
def ks_tail(t, P=3072, rw=80, NMW=232, lanes=16):
    SP = P - 16*rw; CAND = SP - SP//128; NPW = P//16 - rw
    s = Fr(0); lead = (Fr(0), None)
    for i in range(0, NPW+1):
        for j in range(0, NMW+1):
            tau = i + j - t
            if i + j == 0 or tau < 16*i or tau > SP or tau < 0: continue
            if tau == 0:
                if j > 0: continue      # (0/CAND)^(16 j) = 0 : no dead word under the rule
            term = comb(NPW, i)*comb(NMW, j)*comb(SP - 16*i, tau - 16*i) * min(Fr(1), Fr(tau, CAND)**(lanes*j))
            s += term
            if term > lead[0]: lead = (term, (i, j))
    return s, lead
def Q(n, rows, k):
    return min(Fr(1), rows*comb(k, n)*RHO**n)
if __name__ == "__main__":
    print("== Theorem KS under rule P_80: A0 = words [0,80) = private region; left 112 pad words + 232 mixed words; right 1,792 pads; CAND 1,778")
    pk = {}
    for t in range(1, 4):
        s, lead = ks_tail(t); pk[t] = s
        print(f"   t={t}: log2 p_t = {l2big(s):.4f}  leading (i,j)={lead[1]} log2 {l2big(lead[0]):.4f}")
    beta = Fr(1, 2**36)
    print("== tier 1 under rule P_80: Pr[some unopened level-0 row has d_x <= k] <= c rho + (1+2^-36) p_1 + Q_n")
    # circuits: name, data, N, kb, B, c, rows, kdim, p1 exponent (upper bound from match_p.log, rounded up), base threshold
    C = [("IronwoodJoinSplit<2>, recovery", 30916, 16, 270, 242, None, 262106, 1466, Fr(1, 2**307), 12),
         ("OrchardRecovery", 34525, 16, 242, 270, None, 262106, 1466, Fr(1, 2**307), 12),
         ("SaplingRecovery", 51931, 16, 106, 406, None, 262106, 1466, Fr(1, 2**307), 12),
         ("payment, first key", 62280, 16, 25, 487, None, 262106, 1466, Fr(1, 2**307), 12),
         ("IronwoodJoinSplit<5>, recovery", 69332, 17, 482, 542, None, 524250, 1982, Fr(1, 2**307), 12),
         ("payment, second key", 100656, 17, 237, 787, None, 524250, 1982, Fr(1, 2**307), 12),
         ("key-switch validity", 114581, 17, 128, 896, None, 524250, 1982, Fr(1, 2**307), 12),
         ("key-switch authorization", 3692, 13, 35, 29, 8487, 8192, 1422, None, 10)]
    for name, data, N, kb, B, c, rows, kdim, p1, base in C:
        if c is None:
            degA, kappa = (62*121, 84) if N == 16 else (63*122, 86)
            c = 13 + degA + 60*(kb + kappa - 1) + 39 + 15 + 18 + 2
        if p1 is None: p1 = pk[1]
        line = f"{name:32s} data={data:6d} N=2^{N} c={c:6d} c*rho=2^{l2big(c*RHO):.3f} p_1<=2^{l2big(p1):.2f} |"
        for k in (1, 2, 7, 8, 9, 10, 11):
            n = base - k
            if n < 1: line += f" d<={k}: -"; continue
            tot = c*RHO + (1 + beta)*p1 + Q(n, rows, kdim)
            line += f" d<={k}: {l2big(tot):.3f}"
        print(line)
        print(f"{'':32s} Q_1=2^{l2big(Q(1, rows, kdim)):.3f} Q_2=2^{l2big(Q(2, rows, kdim)):.3f} Q_3=2^{l2big(Q(3, rows, kdim)):.3f}")
    print("== data-size-free forms: N=2^16, >= 84 mixed blocks: c <= 7,589 + 60*511; N=2^17, >= 86 mixed blocks: c <= 7,773 + 60*1023")
    for N, c, p1, rows, kdim in ((16, 13 + 7502 + 74 + 60*511, Fr(1, 2**307), 262106, 1466), (17, 13 + 7686 + 74 + 60*1023, Fr(1, 2**307), 524250, 1982)):
        tot = c*RHO + (1 + beta)*p1 + Q(10, rows, kdim)
        print(f"   N=2^{N}: c={c} total(d<=2) = 2^{l2big(tot):.3f}")
    print("== sampler bias: exp(128*B*CAND/2^64)-1 for B=896:", log2(128*896*1778/2**64))
