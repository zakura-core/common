# mbm.py -- union bound over minimal Hall violators (row-condition.md section 6, l1-match.md 2.1),
# parametrised by the pad-region size.  Same argument and same code path as l1/match/mb2.py; the constants
# 2032, 236 and the configuration table are replaced by functions of the layout:
#   P      pad words (block aligned), B = P/128 pad blocks, ALLOWED = P - B pads a final lane may draw
#   NMB    number of mixed blocks (draws per final lane)
#   reserve "F"  (Theorem F,  level 0): pads [0,992);  RES = 985;  pad-word vertices: words 62..P/16-1
#   reserve "F'" (Theorem F', level 1): 662 pads;      RES = 658;  pad-word vertices: words 51..P/16-1
#   NKMAX  = 108 - min(B,28)   (D1 has rank min(B,28) on the pad blocks: 28 untwisted points, deg X_k = k)
import math, sys
import numpy as np
LF=np.concatenate(([0.0],np.cumsum(np.log(np.arange(1,90001,dtype=float)))))
def lC(n,k):
    n=np.asarray(n,dtype=np.int64); k=np.asarray(k,dtype=np.int64)
    bad=(k<0)|(k>n)|(n<0); kk=np.where(bad,0,k); nn=np.where(bad,0,n)
    out=LF[nn]-LF[kk]-LF[nn-kk]
    return np.where(bad,-np.inf,out)
def lB(i,j,h,t,RES,ALLOWED,NMB):
    T=i+j+h-t; E=16*j+128*h; emin=max(0,2*T-16*i)
    if emin>E: return -math.inf
    D=ALLOWED-min(j+h,NMB)+1
    if T==0: return E*math.log(RES/D)
    e=np.arange(emin,E+1)
    v=lC(E,e)+e*math.log(T/D)+(E-e)*math.log(RES/D)
    m=v.max(); return float(m+np.log(np.exp(v-m).sum()))
def bound(t,RES,SP,NP,NKMAX,ALLOWED,NMB,THR=-230.0):
    NW=8*NMB; NB=NMB
    total=0.0; top=[]; nref=0
    for i in range(0,NP+1):
        if 16*i>SP: break
        for h in range(0,NB+1):
            jmax=min(NW,8*NKMAX,8*(NMB-h))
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
                b=lB(i,int(jj),h,t,RES,ALLOWED,NMB)
                lt[jj]=lcount[jj]+min(lA[jj],b,0.0)
            tv=np.exp(np.minimum(lt,50))
            total+=float(tv.sum())
            if tv.max()>0:
                jj=int(tv.argmax()); top.append((float(tv[jj]),i,jj,h))
    top.sort(reverse=True)
    return total*(1+1e-9),top[:4],nref
def conf(P,NMB,res):
    B=P//128
    c=dict(ALLOWED=P-B,NMB=NMB,NKMAX=108-min(B,28))
    if res=="F": c.update(RES=985,SP=P-992,NP=P//16-62)
    else:        c.update(RES=658,SP=P-662,NP=P//16-51)
    return c
if __name__=="__main__":
    P=int(sys.argv[1]); NMB=int(sys.argv[2]); res=sys.argv[3]; ts=[int(x) for x in sys.argv[4].split(",")]
    c=conf(P,NMB,res)
    if len(sys.argv)>5: c["NKMAX"]=int(sys.argv[5])
    for t in ts:
        tot,top,nref=bound(t,**c)
        print("P=%d NMB=%d reserve=%s %s t=%2d  bound=%.4e  log2=%8.2f  refined=%d  top(term,i,j,h): %s"%(P,NMB,res,c,t,tot,math.log2(tot) if tot>0 else float('-inf'),nref," ".join("%.2e/%d,%d,%d"%x for x in top[:3]))); sys.stdout.flush()
