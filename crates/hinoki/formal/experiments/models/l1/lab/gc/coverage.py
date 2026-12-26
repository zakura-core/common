# exact hypergeometric coverage of the exhaustive GC minor checks.  Model: Q0 uniform 37-subset of 2^17, Q1 uniform 28-subset of 2^16, independent.
# Shell c (rows [2^c,2^(c+1)), octets [2^c,2^(c+1)) = positions [8*2^c,16*2^c)).  With all minors of size <= k of Theta_c and of
# Theta_c^{-1} nonzero, every set {b(P): P in R} u {c(y): y in J'} with |R|+|J'| <= 2^c is independent as soon as |R| <= k or |J'| <= k.
# J' = (Q1 n shell) u {x}.  Uncovered event U_c(k): (#opened level-0 positions in the shell region >= k+1) and (#opened level-1 rows in shell >= k).
from fractions import Fraction as Fr
from math import comb, log2
def tail(N,K,n,a): return sum(Fr(comb(K,i)*comb(N-K,n-i),comb(N,n)) for i in range(a,min(K,n)+1))
print("shell  k  Pr[>=k+1 positions]  Pr[>=k rows]  Pr[uncovered] (log2)")
tot={}
for c,ks in ((5,(4,5)),(6,(3,4)),(7,(2,3,4))):
    for k in ks:
        p0=tail(1<<17,8<<c,37,k+1); p1=tail(1<<16,1<<c,28,k); u=p0*p1
        print(f"  {c}    {k}   2^{log2(p0):8.2f}        2^{log2(p1):8.2f}    2^{log2(u):8.2f}")
        tot[(c,k)]=u
for sel in (((5,4),(6,3),(7,2)),((5,5),(6,3),(7,2)),((5,5),(6,3),(7,3))):
    s=sum(tot[t] for t in sel); print("union bound for",sel,": 2^%.2f"%log2(s))
# one-sided coverage (octet side only / row side only)
for c,k in ((5,5),(6,3),(7,3),(7,2)):
    print(f"shell {c} k={k}: Pr[>=k+1 positions in region] = 2^{log2(tail(1<<17,8<<c,37,k+1)):.2f} ; Pr[>=k rows in shell] = 2^{log2(tail(1<<16,1<<c,28,k)):.2f}")
# super-shell (shells -1,0,1,4 merge on K): generic count needs >= 12 points among rows 16..31 / occupied octets 16..31
# (>= 16 points among the 40 points rows 0-3,16-31, octets 0-3,16-31).  Bound on Pr[#rows in [16,32) + #positions in [128,256) >= 12]:
s=sum(tail(1<<16,16,28,j)*tail(1<<17,128,37,12-j) for j in range(0,13))
print("Pr[(opened rows in [16,32)) + (opened level-0 positions in [128,256)) >= 12] <= 2^%.1f (union over the split)"%log2(s))
s2=sum(tail(1<<16,16,28,j)*tail(1<<17,128,37,16-j) for j in range(0,17))
print("same with >= 16 (shell 4 alone saturated): <= 2^%.1f"%log2(s2))
