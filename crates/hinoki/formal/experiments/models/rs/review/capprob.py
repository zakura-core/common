from fractions import Fraction as Fr
from math import comb, log2
def l2(x):
    x=Fr(x); n,d=x.numerator,x.denominator
    L=lambda v: log2(v) if v.bit_length()<1000 else (v.bit_length()-60)+log2(v>>(v.bit_length()-60))
    return L(n)-L(d) if n>0 else float("-inf")
def sub(N,Q,k): return Fr(comb(N-k,Q-k),comb(N,Q))
def cap(P0,Q0,B,g,b):
    T=16<<b
    lanes=range(0,128>>g)   # live lanes when last g folds are 0: top g bits of the lane are 0
    p=Fr(1)
    for lam in lanes:
        c=T-len(range(lam,T,128)); p*=Fr(c,3048)
    blk=B*p-comb(B,2)*p*p
    return Fr(1,2**(128*g))*sub(P0,Q0,1<<b)*blk
for name,P0,Q0,B in [("3692",2**13,58,29),("30916",2**18,38,242),("62280",2**18,38,487),("69332",2**19,38,542),("114581",2**19,38,896)]:
    best=max(((l2(cap(P0,Q0,B,g,b)),g,b) for g in range(0,8) for b in range(0,6) if (1<<b)<=Q0))
    bestg0=max(((l2(cap(P0,Q0,B,0,b)),b) for b in range(0,6) if (1<<b)<=Q0))
    print(name,"best (log2,g,b):",tuple(round(x,2) if isinstance(x,float) else x for x in best)," generic best (log2,b):",(round(bestg0[0],2),bestg0[1]))
