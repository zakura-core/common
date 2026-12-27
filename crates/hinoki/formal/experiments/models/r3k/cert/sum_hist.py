# sum_hist.py -- exact rational sum of the histogram written by cert_match; prints certified log2 upper bounds
import sys, struct
from fractions import Fraction as Fr
from decimal import Decimal, getcontext, ROUND_FLOOR
getcontext().prec = 60
def load(fn):
    d = open(fn, 'rb').read()
    P, R, RES, NMB, KM, mode, TMAX, NB, HLO, RS, SP, NP = struct.unpack_from('<12q', d, 0); off = 96
    # 2^(k/RS) upper bounds as rationals with denominator 2^80
    up = [Fr(int(((Decimal(2) ** (Decimal(k) / RS)) * (1 << 80)).to_integral_value(rounding=ROUND_FLOOR)) + 1, 1 << 80) for k in range(RS)]
    out = {}
    for t in range(1, TMAX + 1):
        h = struct.unpack_from('<%dQ' % NB, d, off); off += 8 * NB
        bst = struct.unpack_from('<6q', d, off); off += 48
        nt, nb = struct.unpack_from('<2Q', d, off); off += 16
        vac = h[NB - 1] > 0
        tot = Fr(0)
        if not vac:
            acc = 0                                   # exact integer: sum c * upnum[r] * 2^q, value = acc / 2^(80 - HLO)
            for b, c in enumerate(h):
                if c:
                    q, r = divmod(b, RS); acc += (c * up[r].numerator * ((1 << 80) // up[r].denominator)) << q
            tot = Fr(acc, 1 << (80 - HLO))
        out[t] = (None if vac else tot, bst, nt, nb, h[0])
    return dict(P=P, R=R, RES=RES, NMB=NMB, KM=KM, mode=mode, SP=SP, NP=NP, HLO=HLO), out
def log2up(x, digits=4):
    # certified upper bound of log2 of a positive Fraction, rounded up to `digits` decimals
    n, d = x.numerator, x.denominator
    v = (Decimal(n).ln() - Decimal(d).ln()) / Decimal(2).ln()
    s = Decimal(10) ** digits
    return float((v * s).to_integral_value(rounding=ROUND_FLOOR) + 1) / float(s)
if __name__ == "__main__":
    meta, out = load(sys.argv[1])
    print(meta)
    for t, (tot, bst, nt, nb, under) in out.items():
        if tot is None: print("t=%2d  VACUOUS (a term above 2^600)" % t); continue
        print("t=%2d  log2 p_t <= %10.4f   terms %d (B used %d, in underflow bucket %d)  largest term 2^%.2f at (i,j,h,|T|)=(%d,%d,%d,%d) %s"
              % (t, log2up(tot), nt, nb, under, bst[0] / 2**32, bst[1], bst[2], bst[3], bst[4], "B" if bst[5] else "A"))
