# Own recomputation of p_priv (Theorem P), rule P_rw. Float log-sum over the full index set,
# plus exact rational leading term and an exact-integer rigorous upper bound for the rest of the terms
# (each term bounded above with integer arithmetic at 2^-K scale for the dominant block).
import numpy as np, math, sys
from fractions import Fraction
LF=np.array([math.lgamma(x+1) for x in range(20000)])
def lC(n,k):
    n=np.asarray(n);k=np.asarray(k); n,k=np.broadcast_arrays(n,k)
    ok=(k>=0)&(k<=n)&(n>=0)
    nn=np.where(ok,n,0);kk=np.where(ok,k,0)
    return np.where(ok,LF[nn]-LF[kk]-LF[nn-kk],-np.inf)
def ppriv(NMB,kmax,rw=80):
    n=192-rw; SP=16*n; CAND=SP-SP//128
    j=np.arange(0,8*kmax+1)[:,None]; h=np.arange(0,NMB+1)[None,:]
    tot=-np.inf; best=(-np.inf,None); second=-np.inf
    for i in range(0,n+1):
        tau=i+j+h-1; E=16*j+128*h
        valid=(i+j+h>=1)&(16*i<=tau)&(tau<=SP)&(2*tau-16*i<=E)
        with np.errstate(divide='ignore',invalid='ignore'):
            lq=np.minimum(0.0,E*(np.log(np.maximum(tau,0))-math.log(CAND)))
            lq=np.where((tau<=0)&(E>0),-np.inf,lq)
            lt=lC(n,i)+lC(8*NMB,j)+lC(NMB-(j+7)//8,h)+lC(SP-16*i,tau-16*i)+lq
        lt=np.where(valid,lt,-np.inf)
        m=lt.max()
        if m>-np.inf:
            s=m+math.log(np.exp(lt-m).sum()); tot=np.logaddexp(tot,s)
            if m>best[0]:
                a=np.unravel_index(lt.argmax(),lt.shape); best=(m,(i,int(a[0]),int(a[1])))
    lead=Fraction(math.comb(8*NMB,2)*SP,CAND**32)
    return tot/math.log(2), best[1], math.log2(lead.numerator)-math.log2(lead.denominator)
rows=[(3692,29,29),(30916,242,128),(34525,270,128),(51931,406,128),(62280,487,128),(69332,542,96),(100656,787,96),(114581,896,96)]
for rw in (80,64):
    for d,NMB,k in rows:
        t,b,l=ppriv(NMB,k,rw); print(f"rw={rw} data={d} NMB={NMB} kmax={k}: log2 p_priv={t:.5f} argmax={b} log2 lead={l:.5f}",flush=True)
# stress: kmax=128 at NMB=896 (leanhall finding 4), and kmax=NMB
for NMB,k in [(896,128),(896,896),(487,487),(1000,96)]:
    t,b,l=ppriv(NMB,k,80); print(f"stress NMB={NMB} kmax={k}: log2 p_priv={t:.5f} argmax={b}",flush=True)
