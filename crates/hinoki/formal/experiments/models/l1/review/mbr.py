# mbr.py -- reviewer's own implementation of the matching union bound (row-condition.md section 6 / l1-match section 2.1, 5)
# deficiency >= t for some admissible K1. Written from the text of the argument, not from matchbound.py.
import math, sys
from math import lgamma, log, exp
def lC(n,k):
    if k<0 or k>n: return -math.inf
    return lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)
def lse(a,b):
    if a==-math.inf: return b
    if b==-math.inf: return a
    m=max(a,b); return m+math.log(exp(a-m)+exp(b-m))
def tailB(E,e0,p,q):
    # log sum_{e>=e0} C(E,e) p^e q^(E-e), p+q<=1
    if e0<=0: return E*log(p+q) if p+q>0 else -math.inf
    if e0>E or p<=0: return -math.inf
    lp=log(p); lq=log(q); best=-math.inf
    # terms unimodal; sum all from e0 while significant
    mode=int((E+1)*p/(p+q)); acc=-math.inf
    e=e0
    while e<=E:
        tterm=lC(E,e)+e*lp+(E-e)*lq
        acc=lse(acc,tterm)
        if e>mode and tterm<acc-60: break
        e+=1
    return acc
def bound(t,npw,Rl,right,jmax=736,nwords=1888,nblocks=236,fixed=None,verbose=False):
    # fixed=(NW,NB): one fixed K1 with NW mixed words and NB other blocks
    total=-math.inf; lead={}
    NWc = nwords if fixed is None else fixed[0]
    NBc = nblocks if fixed is None else fixed[1]
    jm = jmax if fixed is None else fixed[0]
    for i in range(0,npw+1):
        lci=lC(npw,i)
        for j in range(0,jm+1):
            lcj=lC(NWc,j)
            hmax = (nblocks-math.ceil(j/8)) if fixed is None else NBc
            for h in range(0,hmax+1):
                s=i+j+h
                T=s-t
                if T<16*i or T<0: continue
                if s==0: continue
                if T>right: continue
                E=16*j+128*h
                lA=E*log(min(1.0,(Rl+T)/2032.0)) if E>0 else 0.0
                pre=lci+lcj+lC(NBc,h)+lC(right-16*i,T-16*i)
                if pre+lA < total-45 and pre+lA< -60:
                    total=lse(total,pre+lA)
                    # early exit in h: terms decrease fast once tiny
                    if h>3 and pre+lA< total-200: break
                    continue
                D=2032-min(j+h,236)+1
                lB=tailB(E,2*T-16*i,T/D,Rl/D) if E>0 else (0.0 if 2*T-16*i<=0 else -math.inf)
                l=pre+min(lA,lB,0.0)
                total=lse(total,l)
                if verbose and l>-80: lead[(i,j,h)]=l
    return total,lead
if __name__=="__main__":
    which=sys.argv[1]
    ts=[int(x) for x in sys.argv[2].split(',')]
    for t in ts:
        if which=="old": l,lead=bound(t,66,985,1056,verbose=True)
        elif which=="new": l,lead=bound(t,77,658,1386,verbose=True)
        elif which=="oldfixed": l,lead=bound(t,66,985,1056,fixed=(8*91,145),verbose=True)
        elif which=="newfixed": l,lead=bound(t,77,658,1386,fixed=(8*91,145),verbose=True)
        top=sorted(lead.items(),key=lambda kv:-kv[1])[:3]
        print(which,"t=%d"%t,"bound=%.4e"%exp(l),"log2=%.3f"%(l/log(2)),"top terms (i,j,h):",[(k,"%.3e"%exp(v)) for k,v in top],flush=True)
