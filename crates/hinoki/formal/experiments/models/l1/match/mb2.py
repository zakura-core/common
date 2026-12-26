# mb2.py -- union bound over minimal Hall violators, parametrised by the reserve.
# Same argument as matchbound.py (row-condition.md section 6); parameters:
#   RES  = max over final lanes of the number of reserved pads allowed in that lane
#   SP   = number of spendable (non-reserved) pads,  NP = number of pad-word left vertices (own 16 pads, all spendable)
#   NKMAX = max number of mixed blocks in K1 (K_mix)
# Log-sum is done in float64 logs; each term is rounded up by a relative 1e-9 (see notes).
import math, sys
import numpy as np
LF=np.concatenate(([0.0],np.cumsum(np.log(np.arange(1,70001,dtype=float)))))
def lC(n,k):
    n=np.asarray(n,dtype=np.int64); k=np.asarray(k,dtype=np.int64)
    bad=(k<0)|(k>n)|(n<0); kk=np.where(bad,0,k); nn=np.where(bad,0,n)
    out=LF[nn]-LF[kk]-LF[nn-kk]
    return np.where(bad,-np.inf,out)
ALLOWED=2032; NMB=236
def lB(i,j,h,t,RES):
    T=i+j+h-t; E=16*j+128*h; emin=max(0,2*T-16*i)
    if emin>E: return -math.inf
    D=ALLOWED-min(j+h,NMB)+1
    if T==0: return E*math.log(RES/D)
    e=np.arange(emin,E+1)
    v=lC(E,e)+e*math.log(T/D)+(E-e)*math.log(RES/D)
    m=v.max(); return float(m+np.log(np.exp(v-m).sum()))
def bound(t,RES,SP,NP,NKMAX,THR=-230.0,fixed=False):
    NW=8*NKMAX if fixed else 8*NMB
    NB=NMB-NKMAX if fixed else NMB
    total=0.0; top=[]; nref=0; unref=0.0
    for i in range(0,NP+1):
        for h in range(0,NB+1):
            jmax = NW if fixed else min(NW, 8*NKMAX, 8*(NMB-h))
            j=np.arange(0,jmax+1)
            T=i+j+h-t
            ok=(T>=16*i)&(T<=SP)&(i+j+h>=t)&(T>=0)
            if not ok.any(): continue
            E=16*j+128*h
            lcount=lC(NP,i)+lC(NW,j)+lC(NB,h)+lC(SP-16*i,T-16*i)
            lA=E*np.log(np.minimum(1.0,(RES+np.maximum(T,0))/ALLOWED))
            emin=np.maximum(0,2*T-16*i)
            ok&=(emin<=E)
            lt=np.where(ok,lcount+np.minimum(lA,0.0),-np.inf)
            idx=np.nonzero(lt>THR)[0]
            for jj in idx:
                nref+=1
                b=lB(i,int(jj),h,t,RES)
                lt[jj]=lcount[jj]+min(lA[jj],b,0.0)
            tv=np.exp(np.minimum(lt,50))
            total+=float(tv.sum())
            if tv.max()>0:
                jj=int(tv.argmax()); top.append((float(tv[jj]),i,jj,h))
    top.sort(reverse=True)
    return total*(1+1e-9),top[:4],nref
CONF={ "old":  dict(RES=985,SP=1056,NP=66,NKMAX=92),
       "new":  dict(RES=658,SP=1386,NP=77,NKMAX=92),
       "new49":dict(RES=778,SP=1264,NP=79,NKMAX=92) }
if __name__=="__main__":
    name=sys.argv[1]; ts=[int(x) for x in sys.argv[2].split(",")]; c=dict(CONF[name])
    if len(sys.argv)>3: c["NKMAX"]=int(sys.argv[3])
    fixed = len(sys.argv)>4
    for t in ts:
        tot,top,nref=bound(t,fixed=fixed,**c)
        print("%s NK=%d %s t=%2d  bound=%.4e  log2=%8.2f  refined=%d  top(term,i,j,h): %s"%(name,c["NKMAX"],"fixedK1" if fixed else "allK1",t,tot,math.log2(tot),nref," ".join("%.2e/%d,%d,%d"%x for x in top[:3]))); sys.stdout.flush()
