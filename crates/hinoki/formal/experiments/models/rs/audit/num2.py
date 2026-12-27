import numpy as np, sys
sys.argv=['x']; exec(open('num.py').read().split('print("== layouts')[0])
# (1) p_fix with no early break, all i
def tail_full(npw,nwords,B,rho,s,cand):
    tot=[]; h=np.arange(0,B+1)
    for i in range(0,npw+1):
        if 16*i>rho: break
        j=np.arange(0,nwords+1)[:,None]; hh=h[None,:]; tau=i+j+hh-1; E=16*j+128*hh
        ok=((i+j+hh)>0)&(tau>=16*i)&(tau<=rho)&(2*tau-16*i<=E)
        lt=float(lC(npw,i))+lC(nwords,j)+lC(B,hh)+lC(rho-16*i,tau-16*i)+E*np.minimum(0.0,np.log2((s+tau)/cand))
        tot.append(lse(np.where(ok,lt,-np.inf)))
    return lse(tot)
print("p_fix full, JS2 (B=242):",tail_full(129,672,242,2099,966,3048))
print("p_fix full, ksv (B=896):",tail_full(128,688,896,2090,975,3048))
# (2) Theorem P universal sum, rw=80: C(112,i) C(8NMB,j) C(NMB-ceil(j/8),h) C(SP-16i,tau-16i) min(1,(tau/CAND)^E), j<=8kmax, tau>=1 or E==0
def ppriv(NMB,kmax,rw=80):
    SP=3072-16*rw; CAND=SP-SP//128; tot=[]
    h=np.arange(0,NMB+1)
    for i in range(0,192-rw+1):
        if 16*i>SP: break
        j=np.arange(0,8*kmax+1)[:,None]; hh=h[None,:]; tau=i+j+hh-1; E=16*j+128*hh
        Bp=NMB-np.ceil(j/8).astype(int)
        ok=((i+j+hh)>0)&(tau>=16*i)&(tau<=SP)&(2*tau-16*i<=E)&(hh<=Bp)
        with np.errstate(divide='ignore',invalid='ignore'):
            lr=np.where(tau>0,np.log2(np.maximum(tau,1)/CAND),-np.inf)
            lt=float(lC(192-rw,i))+lC(8*NMB,j)+lC(Bp,hh)+lC(SP-16*i,tau-16*i)+np.where(E>0,E*np.minimum(0.0,lr),0.0)
        tot.append(lse(np.where(ok,lt,-np.inf)))
        if i>3 and tot[-1]<max(tot)-600: break
    return lse(tot)
for NMB,kmax in ((29,29),(242,128),(487,128),(542,96),(896,96)): print("p_priv rw=80 NMB",NMB,ppriv(NMB,kmax))
# (3) BOOL union over the four Boolean patterns of (x5,x6), b=2
from fractions import Fraction as Fr
from math import comb
def sub(N,Q,k): return Fr(comb(N-k,Q-k),comb(N,Q))
for data,nb,N0,Q0,b in ((3692,29,2**13,58,3),(30916,242,2**18,38,2),(34525,270,2**18,38,2),(51931,406,2**18,38,2),(62280,487,2**18,38,2),(69332,542,2**19,38,2),(100656,787,2**19,38,2),(114581,896,2**19,38,2)):
    T=16<<b; tot=Fr(0)
    for pat in range(4):
        lanes=[16*lp+l for lp in range(8) if (lp>>1)==pat for l in range(16)]
        p=Fr(1)
        for lam in lanes: p*=Fr(T-len(range(lam,T,128)),3048)
        tot+=nb*p-comb(nb,2)*p*p
    print(data,"BOOL(2,%d) union of 4 patterns: 2^%.2f"%(b,l2(sub(N0,Q0,1<<b)*tot*Fr(1,2**256))))
