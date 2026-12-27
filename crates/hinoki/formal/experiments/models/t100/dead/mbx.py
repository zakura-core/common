# mbx.py -- matching tails for the adaptive (exchange) reserve.  Same union bound over minimal Hall violators as
# l1/match/mb2.py (row-condition.md section 6), with three additions:
#   OWN     : number of own pads a pad-word vertex is guaranteed to keep in the right side (16, or 15 after a column is reserved)
#   AB      : denominator used in bound B (2032 minus the number of conditioned words, taken as 8)
#   excl    : drop the single term (i,j,h) = (0,t,0), |T| = 0  ("t dead words")
import math, sys
import numpy as np
LF=np.concatenate(([0.0],np.cumsum(np.log(np.arange(1,70001,dtype=float)))))
def lC(n,k):
    n=np.asarray(n,dtype=np.int64); k=np.asarray(k,dtype=np.int64)
    bad=(k<0)|(k>n)|(n<0); kk=np.where(bad,0,k); nn=np.where(bad,0,n)
    return np.where(bad,-np.inf,LF[nn]-LF[kk]-LF[nn-kk])
ALLOWED=2032; NMB=236
def lB(i,j,h,t,RES,AB):
    T=i+j+h-t; E=16*j+128*h; emin=max(0,2*T-16*i)
    if emin>E: return -math.inf
    D=AB-min(j+h,NMB)+1
    if T==0: return E*math.log(RES/D)
    e=np.arange(emin,E+1)
    v=lC(E,e)+e*math.log(T/D)+(E-e)*math.log(RES/D)
    m=v.max(); return float(m+np.log(np.exp(v-m).sum()))
def bound(t,RES,SP,NP,NKMAX,OWN=16,AB=2032,excl=False,THR=-260.0):
    NW=8*NMB; NB=NMB; total=0.0; dead=0.0
    for i in range(0,NP+1):
        for h in range(0,NB+1):
            jmax=min(NW,8*NKMAX,8*(NMB-h)); j=np.arange(0,jmax+1)
            T=i+j+h-t
            ok=(T>=OWN*i)&(T<=SP)&(i+j+h>=t)&(T>=0)
            if not ok.any(): continue
            E=16*j+128*h
            lcount=lC(NP,i)+lC(NW,j)+lC(NB,h)+lC(SP-OWN*i,T-OWN*i)
            lA=E*np.log(np.minimum(1.0,(RES+np.maximum(T,0))/ALLOWED))
            emin=np.maximum(0,2*T-16*i); ok&=(emin<=E)
            lt=np.where(ok,lcount+np.minimum(lA,0.0),-np.inf)
            for jj in np.nonzero(lt>THR)[0]:
                b=lB(i,int(jj),h,t,RES,AB); lt[jj]=lcount[jj]+min(lA[jj],b,0.0)
            if i==0 and h==0 and t<=jmax and ok[t]:
                dead=math.exp(lt[t])
                if excl: lt[t]=-np.inf
            total+=float(np.exp(np.minimum(lt,50)).sum())
    return total*(1+1e-9), dead
def l2(x): return math.log2(x) if x>0 else float('-inf')
if __name__=="__main__":
    out={}
    base=dict(RES=658,SP=1386,NP=77,NKMAX=92)
    col =dict(RES=722,SP=1322,NP=77,NKMAX=92,OWN=15)
    for t in range(1,8):
        full,dead=bound(t,**base)
        q,_=bound(t,AB=2024,excl=True,**base)
        out[t]=(full,dead,q)
        print("base  t=%d  p'_t=%.4e (2^%.2f)   dead term (0,t,0)=%.4e (2^%.2f)   q_t (all other shapes, AB=2024)=%.4e (2^%.2f)"%(t,full,l2(full),dead,l2(dead),q,l2(q)),flush=True)
    qc,dc=bound(1,AB=2024,**col); qcb,_=bound(1,AB=2024,excl=True,**col)
    print("column graph (R + col(l): RES=722, SP=1322, OWN=15)  t=1  q_col=%.4e (2^%.2f)  single-word term=%.4e (2^%.2f)  q_col^beta=%.4e (2^%.2f)"%(qc,l2(qc),dc,l2(dc),qcb,l2(qcb)))
    import json; json.dump(dict(base={t:out[t] for t in out},qcol=qc,qcol_dead=dc,qcol_beta=qcb),open("mbx.json","w"))
