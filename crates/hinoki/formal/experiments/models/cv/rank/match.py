# Union bound for the matching deficiency of design (ii) of cv-rank.md (Theorem M).
# left: 129 pad words (16 private pads each), W = 8*B mixed words (16 coordinates each, in 16 distinct final lanes);
# right: the 2099 non-reserve pads; reserve 973 pads, at most RES=966 reserved candidates per final lane, 3048 candidates.
# p_t = sum over (i pad words, j mixed words) of C(129,i) C(W,j) C(2099-16i, tau-16i) min(1,((RES+tau)/3048)^(16 j)),
# tau = i+j-t, constraints tau>=16i, 2 tau - 16 i <= 16 j, tau <= 2099.
# Floats: log2 of each term from math.lgamma/log (relative error < 1e-12 on values < 1e6), each term's log2 raised by 1e-6,
# sum taken relative to the largest term (log-sum-exp), result raised by another 1e-6.  Spot check against exact integers below.
import sys, math
from fractions import Fraction
L2=math.log(2.0)
def lc(n,k):
    if k<0 or k>n: return -math.inf
    return (math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1))/L2
def p(t,B,RES=966,NRES=973,PADW=129):
    W=8*B; R=3072-NRES; terms=[]; big=(-math.inf,None)
    for i in range(0,PADW+1):
        ci=lc(PADW,i)
        for j in range(0,W+1):
            if i==0 and j==0: continue
            tau=i+j-t
            if tau<16*i or tau<0 or tau>R: continue
            if 2*tau-16*i>16*j: continue
            s=RES+tau
            A=0.0 if s>=3048 else 16*j*math.log(s/3048.0)/L2
            term=ci+lc(W,j)+lc(R-16*i,tau-16*i)+A+1e-6
            terms.append(term)
            if term>big[0]: big=(term,(i,j,tau))
    m=big[0]; tot=m+math.log(sum(2.0**(x-m) for x in terms))/L2+1e-6
    return tot,big,len(terms)
def exact_term(i,j,t,B,RES=966,NRES=973,PADW=129):
    W=8*B; R=3072-NRES; tau=i+j-t
    v=Fraction(math.comb(PADW,i)*math.comb(W,j)*math.comb(R-16*i,tau-16*i))*Fraction(RES+tau,3048)**(16*j)
    return math.log(v.numerator,2)-math.log(v.denominator,2)
if __name__=="__main__":
    B=int(sys.argv[1]); ts=[int(x) for x in sys.argv[2:]]
    for t in ts:
        tot,big,n=p(t,B)
        i,j,tau=big[1]
        print("B=%d t=%d: log2 p_t <= %.4f ; %d terms; largest term (i,j,tau)=%s log2 %.4f (exact rational: %.4f)"%(B,t,tot,n,big[1],big[0],exact_term(i,j,t,B)),flush=True)
