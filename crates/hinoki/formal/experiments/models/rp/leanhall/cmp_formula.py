# compare the paper's p_priv (rs-mixer 5.1) with the Lean definition pPriv, exactly, on small parameters,
# and float log2 of the full sum for the 8 rows (own code), vs leading term.
from fractions import Fraction as Fr
from math import comb, log2, lgamma, log
def paper(n,NMB,kmax,CAND):
    SP=16*n; tot=Fr(0)
    for i in range(0,n+1):
        for j in range(0,8*kmax+1):
            cj=-(-j//8)
            for h in range(0,NMB-cj+1):
                if (i,j,h)==(0,0,0): continue
                tau=i+j+h-1; E=16*j+128*h
                if not (16*i<=tau<=SP): continue
                if not (2*tau-16*i<=E): continue
                tot+=comb(n,i)*comb(8*NMB,j)*comb(NMB-cj,h)*comb(SP-16*i,tau-16*i)*min(Fr(1),Fr(tau,CAND)**E)
    return tot
def lean(n,NMB,kmax,CAND):
    tot=Fr(0)
    for i in range(0,n+1):
        for j in range(0,8*kmax+1):
            for h in range(0,NMB+1):
                s=i+j+h; tau=max(s-1,0)
                valid = (1<=s) and (16*i<=tau) and (2*tau<=16*i+16*j+128*h)
                if not valid: continue
                a=max(16*n-16*i,0); b=max(tau-16*i,0); m=max(NMB-(j+7)//8,0)
                tot+=comb(n,i)*comb(8*NMB,j)*comb(m,h)*comb(a,b)*min(Fr(1),Fr(tau,CAND)**(16*j+128*h))
    return tot
for (n,NMB,kmax,CAND) in [(1,1,1,15),(2,2,1,30),(2,2,2,31),(3,2,3,40),(1,3,2,12),(2,1,2,5),(4,3,1,60)]:
    a=paper(n,NMB,kmax,CAND); b=lean(n,NMB,kmax,CAND)
    print((n,NMB,kmax,CAND), a==b, float(a))
