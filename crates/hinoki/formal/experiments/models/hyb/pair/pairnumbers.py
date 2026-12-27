# pairnumbers.py -- exact arithmetic for hyb-pair.md (rationals; matching tails p_t read as floats from the
# logs of models/t100/lvl0/mbp_*.log, as in lvl0numbers.py)
from fractions import Fraction as Fr
from math import log2, comb
import re
Q=2**128; rho=Fr(1,Q-1)
def l2(x):
    # log2 of a positive Fraction without float overflow
    n,d=x.numerator,x.denominator
    return (n.bit_length()-d.bit_length()) + log2((n/(1<<max(0,n.bit_length()-60)))*1.0/ (2.0**min(n.bit_length(),60))) - log2((d/(1<<max(0,d.bit_length()-60)))*1.0/(2.0**min(d.bit_length(),60)))
n0=2**17-37; allpairs=comb(2**17,2); hidpairs=comb(n0,2)
print("level-0 rows 2^17, unopened %d ; pairs of rows C(2^17,2) = 2^%.3f ; pairs of unopened rows = 2^%.3f"%(n0,l2(Fr(allpairs)),l2(Fr(hidpairs))))
print("== Lemma KP: Pr_s[rank((R_x+R_y)G) <= k-1] <= (k rho)^floor(16/k) ==")
tot=Fr(1,Q**16)
for k in range(1,17):
    pk=(k*rho)**(16//k); term=pk*Fr(1,Q**(k-1)); tot+=term
    print("  k=%2d: Pr[rank<=%2d] <= 2^%.2f ; contribution to E|F|^-rank <= 2^%.2f"%(k,k-1,l2(pk),l2(term)))
print("E[|F|^-rank] <= 2^%.3f   (rank<=1 alone: Pr <= 2^%.2f ; then E <= 2^-256 + 2^%.2f)"%(l2(tot),l2((2*rho)**8),l2((2*rho)**8)))
print("delta_0 := Pr[two distinct level-0 rows are equal] <= C(2^17,2) * E = 2^%.3f"%l2(allpairs*tot))
print("  with rank >= 2 only: C(2^17,2) (2^-256 + (2 rho)^8) = 2^%.3f ; unopened pairs only 2^%.3f"%(l2(allpairs*(Fr(1,Q**2)+(2*rho)**8)),l2(hidpairs*(Fr(1,Q**2)+(2*rho)**8))))
print("  event E_pair0 = {some pair has rank <= 1}: <= C(2^17,2)(2 rho)^8 = 2^%.2f"%l2(allpairs*(2*rho)**8))
print("  salted reference: n(n-1)/2^257 with n = 2^17 leaves and 256-bit salts: 2^%.3f ; both trees (196608): 2^%.3f"%(l2(Fr(allpairs,2**256)),l2(Fr(comb(196608,2),2**256))))
print("guess term per H_L query, position-free, level 0 only: %d * 2^-256 = 2^%.3f ; salted level 0: 2^17 * 2^-256 = 2^-239"%(n0,l2(Fr(n0,2**256))))
print("== Theorem PR: Pr[some pair of distinct unopened level-0 rows has pair rank <= 1] ==")
degED=6*4*61+5*2*61
coll=Fr(13*2**17,Q)+Fr(comb(13,2),Q)
PEDrow=Fr(degED*n0,Q)+coll; PEDpair=Fr(degED*hidpairs,Q)+coll
print("E_D pair: per pair %d/2^128 ; union over pairs 2^%.3f ; with point collisions 2^%.3f  (rows: 2^%.3f)"%(degED,l2(Fr(degED*hidpairs,Q)),l2(PEDpair),l2(PEDrow)))
k=1150+13+16
def Qj(j,n,kk=k+13): return n*comb(kk,j)*rho**j
print("Q^pair_1 = 2^%.2f  Q^pair_2 = 2^%.2f ; Q^row_1 = 2^%.2f"%(l2(Qj(1,hidpairs)),l2(Qj(2,hidpairs)),l2(Qj(1,n0))))
def tails(fn):
    d={0:Fr(1)}
    for line in open(fn):
        m=re.match(r"P=\d+ t=\s*(\d+)\s+bound=([0-9.e+-]+)",line)
        if m: d[int(m.group(1))]=Fr(float(m.group(2)))
    return d
bias=1+Fr(1,2**37)
D="/home/user/common/crates/hinoki/formal/experiments/models/t100/lvl0/"
for P,kmax in ((2048,109),(2560,105)):
    p=tails(D+"mbp_%d.log"%P)
    def pt(t):
        if t<=0: return Fr(1)
        if t in p: return p[t]
        return p[max(u for u in p if u<=t)]   # monotone: nearest smaller t available (upper bound)
    ch=Fr(60*119+kmax*60+39+15+18+14+2,Q-1)
    def tot(n,PED):
        main=sum(pt(14-j)*Qj(j,n) for j in range(1,15))
        ed=PED*pt(11)+sum(pt(11-j)*Qj(j,n) for j in range(1,12))
        return main,ed
    mr,er=tot(n0,PEDrow); mp,ep=tot(hidpairs,PEDpair)
    print("P=%d: challenge 2^%.3f | p_14 2^%.2f p_13 2^%.2f p_11 2^%.2f"%(P,l2(ch),l2(pt(14)),l2(pt(13)),l2(pt(11))))
    print("   rows  (L0+): sum_j p_(14-j)Q_j 2^%.2f | E_D branch 2^%.2f | TOTAL 2^%.3f"%(l2(mr),l2(er),l2(ch+bias*(pt(14)+mr+er))))
    print("   pairs (PR) : sum_j p_(14-j)Q^pair_j 2^%.2f | E_D pair branch 2^%.2f | TOTAL 2^%.3f"%(l2(mp),l2(ep),l2(ch+bias*(pt(14)+mp+ep))))
    print("   union of both bad events (challenge event and {t>=14} shared): TOTAL 2^%.3f"%(l2(ch+bias*(pt(14)+mr+er+mp+ep))))
    print("   pairs with NO bound on E_D pair (Pr := 1): 2^%.3f"%l2(ch+bias*(pt(14)+mp+pt(11)+sum(pt(11-j)*Qj(j,hidpairs) for j in range(1,12)))))
print("== inner nodes ==")
print("level-0 tree: 2^17 leaves, 2^17-1 inner nodes, path length 17; multiproof for 37 leaves shows at most 37*17 = 629 siblings (document: 434)")
