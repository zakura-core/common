# ksa_match.py -- matching tail for the "all words" graph of Theorem KS (notes section 5), EXACT rationals.
#   left : NP = P/16 - A0 pad words outside the reserve (16 private spendable pads each),
#          the W = 8 * NMB mixed words (16 mixed positions each, in 16 different final lanes);
#   right: the SP = P - 16 A0 spendable pads.
# Union bound over minimal Hall violators S (i pad words, j mixed words), T = N(S), |T| = i + j - t >= 16 i:
#   p_t <= sum_{i,j} C(NP,i) C(W,j) C(SP - 16 i, |T| - 16 i) * min(1, ((RES + |T|)/ALLOWED)^(16 j))
# (bound "A" only: every one of the 16 j mixed edges of S lands in the reserve or in T; positions of S in one
# final lane are at most NMB, they receive a uniform injection into the ALLOWED pads of the lane, lanes independent).
# RES = max over final lanes of the number of reserved pads allowed in the lane = R - floor(R/128).
import sys
from fractions import Fraction as Fr
from math import comb, log2

def lg(fr):
    if fr <= 0: return float("-inf")
    a, b = fr.numerator, fr.denominator
    sa, sb = max(0, a.bit_length() - 64), max(0, b.bit_length() - 64)
    return log2((a >> sa) / (b >> sb)) + sa - sb + 1e-12

def tails(P, A0, NMB, tmax):
    R = 16 * A0; SP = P - R; NP = P // 16 - A0; W = 8 * NMB
    RES = R - R // 128; ALLOWED = P - P // 128
    assert NP >= 0 and SP >= 0
    out = {}
    # precompute powers base(T)^(16)  -> A = (base^16)^j
    for t in range(1, tmax + 1):
        tot = Fr(0); top = (Fr(0), None)
        for i in range(0, NP + 1):
            if 15 * i + t > W: break
            ci = comb(NP, i)
            for j in range(max(0, 15 * i + t), W + 1):
                T = i + j - t
                if T > SP: break
                if RES + T >= ALLOWED: a = Fr(1)
                else: a = Fr(RES + T, ALLOWED) ** (16 * j)
                term = ci * comb(W, j) * comb(SP - 16 * i, T - 16 * i) * a
                tot += term
                if term > top[0]: top = (term, (i, j))
        out[t] = (min(Fr(1), tot), top)
    return out, dict(R=R, SP=SP, NP=NP, W=W, RES=RES, ALLOWED=ALLOWED)

if __name__ == "__main__":
    A0 = int(sys.argv[1]); NMB = int(sys.argv[2]); tmax = int(sys.argv[3])
    for P in [int(x) for x in sys.argv[4:]]:
        res, par = tails(P, A0, NMB, tmax)
        print("P=%d A0=%d NMB=%d %s left=%d" % (P, A0, NMB, par, par["NP"] + par["W"]))
        print("   " + "  ".join("p_%d<=2^%.2f" % (t, lg(res[t][0])) for t in sorted(res)))
        print("   dominant (i,j): " + " ".join("t=%d:%s" % (t, res[t][1][1]) for t in sorted(res)))
        sys.stdout.flush()
