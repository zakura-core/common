# exact probabilities (uniform distinct position sets) of the leading special families
from fractions import Fraction as Fr
from math import comb, log2
def none_in(R,Q,m):   # P[a uniform Q-subset of [0,R) misses a fixed m-set]
    return Fr(comb(R-m,Q),comb(R,Q))
def all_in(R,Q,m):    # P[contains a fixed m-set]
    return Fr(comb(R-m,Q-m),comb(R,Q))
G={"N=2^13":(1<<13,58,1<<13,33,6),"N=2^16":(1<<18,38,1<<17,28,9),"N=2^17":(1<<19,38,1<<18,28,10)}
for name,(R0,Q0,R1,Q1,kappa) in G.items():
    # L4: (q=0 and some p<8) or (q=1 and some p in [8,16))
    a=all_in(R1,Q1,1)*(1-none_in(R0,Q0,8))
    # union of the two (level-0 events on disjoint octets, level-1 on distinct points): inclusion-exclusion
    both1=all_in(R1,Q1,2)
    h8=1-none_in(R0,Q0,8); h16=1-2*none_in(R0,Q0,8)+none_in(R0,Q0,16)   # both octets hit
    only0=all_in(R1,Q1,1)-both1   # exactly: q=0 in, q=1 out  (= q=1 in, q=0 out)
    pL4=2*only0*h8+both1*(1-none_in(R0,Q0,16))
    print(name,"P[L4 family] = 2^%.3f"%log2(pL4), " (single event 2^%.3f)"%log2(a))
    # length-L families, L=2,3,4: all 2^(L-1) level-1 positions of length L opened and some level-0 position of class length L
    for L in (2,3,4):
        m=1<<(L-1); p=all_in(R1,Q1,m)*(1-none_in(R0,Q0,8*m))
        print("   length %d: all %d level-1 positions in [%d,%d) and a level-0 position in [%d,%d): 2^%.2f"%(L,m,m,2*m,8*m,16*m,log2(p)))
    # a full octet of level-0 positions (any class): union bound and first term
    p8=Fr(R0//8)*all_in(R0,Q0,8)
    print("   some full level-0 octet: <= 2^%.2f"%log2(p8))
    # low positions: expected numbers
    nb=1<<kappa
    print("   E[#level-0 positions with class < nb] = %.3f, E[#level-1 positions < nb] = %.4f"%(Q0*8*nb/R0,Q1*nb/R1))
    # at least j level-1 positions below 32 (they see only the 24 pad blocks when kb >= 32): j = 25 makes r1 drop
    for j in (9,25):
        p=sum(Fr(comb(32,i)*comb(R1-32,Q1-i),comb(R1,Q1)) for i in range(j,min(32,Q1)+1))
        print("   P[>= %d level-1 positions below 32] = 2^%.1f"%(j,log2(p)) if p>0 else "   P[>= %d level-1 positions below 32] = 0"%j)
