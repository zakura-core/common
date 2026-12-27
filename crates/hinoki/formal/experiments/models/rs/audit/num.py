# Final audit: own recomputation of the headline numbers of rankstmt.md (PAD_WORDS = 3072)
from fractions import Fraction as Fr
from math import comb, log2, ceil
import numpy as np
def l2(x):
    x=Fr(x); 
    def L(v):
        b=v.bit_length()
        return log2(v) if b<1000 else (b-60)+log2(v>>(b-60))
    return L(x.numerator)-L(x.denominator)
PADS=3072; RHO=Fr(1,2**128-1)
LF=np.concatenate([[0.0],np.cumsum(np.log2(np.arange(1,200001,dtype=np.float64)))])
def lC(n,k):
    n=np.asarray(n); k=np.asarray(k)
    ok=(k>=0)&(k<=n)
    kk=np.where(ok,k,0); nn=np.where(ok,n,0)
    return np.where(ok, LF[nn]-LF[kk]-LF[nn-kk], -np.inf)
def lse(a):
    a=np.asarray(a,dtype=np.float64).ravel(); m=a.max()
    if not np.isfinite(m): return -np.inf
    return m+np.log2(np.sum(np.exp2(a-m)))
circ=[("ks-auth",13,3692,(5,5,5,5,5,5,5),58,33),
      ("JS2",16,30916,(6,6,6,5,5,5,5),38,28),("Orchard",16,34525,(6,6,6,5,5,5,5),38,28),
      ("Sapling",16,51931,(6,6,6,5,5,5,5),38,28),("pay1",16,62280,(6,6,6,5,5,5,5),38,28),
      ("JS5",17,69332,(6,6,6,6,6,5,5),38,28),("pay2",17,100656,(6,6,6,6,6,5,5),38,28),("ksv",17,114581,(6,6,6,6,6,5,5),38,28)]
beta={13:2**-40.6,16:2**-36.5,17:2**-35.6}
def geom(n,data,s,Q0,Q1):
    N=1<<n; start=N-data; fb=start-start%128; kb=fb//128; NB=N//128; B=NB-kb; Z=kb-24
    rows=2+sum(2*x+2 for x in s)+2+16*Q0+NB+8*Q1
    kst=Q1+s[6]+Z+1
    nu=Q0+2+s[0]+s[1]+s[2]+s[3]; nu7=nu-s[3]
    R0=set(16*a+l for a in range(nu) for l in [0]+list(range(8,16)))|set(16*a+l for a in range(nu7) for l in range(1,8))
    smax=max(sum(1 for p in R0 if p%128!=lam) for lam in range(128))
    nsl=(2+s[0]+s[1]+s[2]+s[3]+2+s[4]+s[5]+s[6])+Q0+Q1
    sumc=2*8+s[0]*8+s[1]*32+s[2]*16+s[3]*8+2*8+s[4]*4+s[5]*2+s[6]
    return dict(N=N,kb=kb,Z=Z,B=B,NB=NB,n=rows,kst=kst,nu=nu,nu7=nu7,R0=len(R0),s=smax,nsl=nsl,kappa=nsl-24,sumc=sumc,rho=PADS-len(R0),
                dA=(nu-1)*(2+s[0]+4*s[1]+2*s[2]+s[3]),dA7=(nu7-1)*(2+s[0]+4*s[1]+2*s[2]))
def tail(npw,nwords,B,rho,s,cand,t=1,hcap=None,blockdep=False,reserve=True):
    # sum over (i,j,h): C(npw,i) C(nwords,j) C(B',h) C(rho-16i,tau-16i) min(1,((s+tau)/cand)^(16j+128h)), tau=i+j+h-t
    tot=[]; best=(-1e9,None)
    hmax=B if hcap is None else hcap
    h=np.arange(0,hmax+1)
    for i in range(0,npw+1):
        if 16*i>rho: break
        ci=float(lC(npw,i))
        j=np.arange(0,nwords+1)[:,None]; hh=h[None,:]
        tau=i+j+hh-t; E=16*j+128*hh
        ok=((i+j+hh)>0)&(tau>=16*i)&(tau<=rho)&(2*tau-16*i<=E)
        if not reserve: ok&=(tau>=1)|(E==0)
        Bp=(B-np.ceil(j/8).astype(int)) if blockdep else B+0*j
        lt=ci+lC(nwords,j)+lC(Bp,hh)+lC(rho-16*i,tau-16*i)+E*np.minimum(0.0,np.log2(np.maximum(s+tau,1e-300)/cand))
        lt=np.where(ok,lt,-np.inf)
        m=lt.max()
        if m>best[0]:
            idx=np.unravel_index(lt.argmax(),lt.shape); best=(m,(i,int(idx[0]),int(idx[1])))
        tot.append(lse(lt))
        if m<best[0]-400 and i>2: break
    return lse(tot),best
print("== layouts, constants, Theorem U ==")
G={}
for name,n,data,s,Q0,Q1 in circ:
    g=geom(n,data,s,Q0,Q1); G[data]=g
    print(name,data,{k:g[k] for k in ("kb","Z","B","NB","n","kst","nu","nu7","R0","s","rho","nsl","kappa","sumc","dA","dA7")},"n-k*",g["n"]-g["kst"])
for name,n,data,s,Q0,Q1 in circ:
    g=G[data]
    if n==13: continue
    dB7=60*(g["kb"]+g["kappa"]-1)
    cE=13+g["dA"]+dB7+39+15+18+2; cU=cE+g["dA7"]+(g["n"]-1)+13
    pf,best=tail(192-g["nu"],8*g["kappa"],g["B"],g["rho"],g["s"],3048)
    lead=8*g["kappa"]*Fr(g["s"],3048)**16
    tot=cU*RHO*1.0
    bound=log2(float(cU*RHO)+(1+beta[n])*2**pf)
    print(f"{name} {data}: c_E={cE} c_U={cU} log2(c_U rho)={l2(cU*RHO):.3f}  log2 p_fix={pf:.4f} argmax={best[1]} lead(exact)={l2(lead):.4f}  Theorem U bound log2={bound:.4f}")
    # Theorem C numbers at d=7 (conditional)
    for d in (7,8):
        j=np.arange(d,24*d+1)
        pn=lse(lC(8*g["B"],j)+lC(g["rho"],j-d)+16*j*np.log2((g["s"]+j-d)/3048))
        const=cU+g["sumc"]*(g["kb"]+g["kappa"]-2+d)
        print(f"     d={d}: const={const} log2={l2(const*RHO):.3f} p_nul={pn:.3f} lead={l2(comb(8*g['B'],d)*Fr(g['s'],3048)**(16*d)):.4f} bound(without p_big,p_IH)={log2(float(const*RHO)+(1+beta[n])*2**pn):.3f}")
    # rule P_80 (Theorem P universal; kmax 128 / 96)
    for rw in (80,):
        SP=PADS-16*rw; CAND=SP-SP//128; kmax=128 if n==16 else 96
        pp,bestp=tail(192-rw,8*kmax,g["B"],SP,0,CAND,blockdep=True,reserve=False)
        # nwords: C(8 NMB, j), j<=8kmax
        # redo with C(8B,j): handled below
        print(f"     ruleP80(approx with C(8kmax,j)): {pp:.3f} argmax={bestp[1]}")
        leadP=comb(8*g["B"],2)*SP*Fr(1,CAND)**32
        # c_P: system (F) with reserve [0,1024): (A) in undecimated degree form of r3k 10.4: c_E + 4464 for 2^16 ; P17: (A) 63*122
        if n==16: cP=cE+4464
        else: cP=13+63*122+dB7+39+15+18+2
        print(f"     ruleP80 lead (0,2,0) exact={l2(leadP):.4f}  c_P={cP}  P bound log2={l2((cP+g['n']-1+13)*RHO+Fr(2)**-310):.3f} (with 2^-310 for the mixer)")
print("== floor 1024-pad reserve, 672 words (Bonferroni) ==")
p=Fr(1016,3048)**16
# 672 words = 84 blocks x 8 lanes'; words in different lane' independent; same lane' negatively correlated: pair <= product
s1=672*p; s2=comb(672,2)*p*p
print("floor >=",l2(s1-s2), " s1=",l2(s1))
print("== N=2^13 Theorem 13 ==")
g=G[3692]
cT=132780
for d in range(1,9):
    pd,b=tail(192-g["nu"],232,0,g["rho"],g["s"],3048,t=d,hcap=0)
    c=7469+cT*(1+(d>1))
    print(f"d={d} p_def={pd:.3f} bound={log2(float(c*RHO)+(1+beta[13])*2**pd):.3f}")
print("140249 rho:",l2(140249*RHO), " dead word 2^13:",l2(Fr(g['s'],3048)**16), l2(232*Fr(g['s'],3048)**16))
print("== SZ'' ==")
for D in (216676,1828066,3678448): print(D,l2(D*RHO))
print("== seed rule 184642 rho, 187300 rho ==",l2(184642*RHO),l2(187300*RHO))
print("== special position sets F0 u F1 ==")
# level-0 position below 8 with level-1 position 0, or level-0 in 8..15 with level-1 position 1
def sub(N,Q,k): return Fr(comb(N-k,Q-k),comb(N,Q)) if Q>=k else Fr(0)
for n,(N0,Q0,N1,Q1) in {13:(2**13,58,2**13,33),16:(2**18,38,2**17,28),17:(2**19,38,2**18,28)}.items():
    a=1-Fr(comb(N0-8,Q0),comb(N0,Q0))   # some level-0 pos in a fixed set of 8
    p0=Fr(Q1,N1)                          # level-1 pos 0 in set
    # union: (A0&B0) or (A1&B1); A0,A1 events on level 0; B0,B1 on level 1
    a01=1-2*Fr(comb(N0-8,Q0),comb(N0,Q0))+Fr(comb(N0-16,Q0),comb(N0,Q0))
    b01=Fr(Q1*(Q1-1),N1*(N1-1))
    u=2*a*p0-a01*b01
    print(n,l2(u))
print("== SH(b), N=2^13 ==")
N0=N1=8192;Q0=58;Q1=33
psh=sub(N1,Q1,32); print("shell",l2(psh))
for b in range(6):
    T=16<<b
    def pw(lp):
        p=Fr(1)
        for l in range(16):
            lam=16*lp+l; c=T-len(range(lam,T,128)); p*=Fr(c,3048)
        return p
    words=[(k,lp) for k in range(56,64) for lp in range(8)]
    if b==5: words+=[(35,lp) for lp in range(1,8)]
    s1=sum(pw(lp) for k,lp in words); s2=sum(pw(x[1])*pw(y[1]) for i,x in enumerate(words) for y in words[i+1:])
    pp=sub(N0,Q0,1<<b)
    print(b,f"pos {l2(pp):.2f} pi in [{l2(s1-s2):.2f},{l2(s1):.2f}] joint >= {l2(psh*pp*(s1-s2)):.2f}")
print("== CAP(b)/BOOL(2,b) ==")
for name,n,data,s,Q0,Q1 in circ:
    g=G[data]; N0={13:2**13,16:2**18,17:2**19}[n]
    start=g["N"]-data
    # data-carrying blocks: all mixed blocks (the first one carries data unless start is a block boundary... it always carries some)
    nb=g["B"]
    res={}
    for gb in (0,2):
        bestv=None
        for b in range(0,6):
            T=16<<b
            if 1<<b>Q0: continue
            lanes=range(0,128,1<<gb) if gb else range(128)
            # BOOL with last g folds = 0: live final lanes are those with l' having the top g bits ... count = 128/2^g lanes; use lanes with l'<8/2^g
            lanes=[16*lp+l for lp in range(8>>gb) for l in range(16)]
            p=Fr(1)
            for lam in lanes:
                c=T-len(range(lam,T,128)); p*=Fr(c,3048)
            # union over blocks: Bonferroni lower bound, blocks in same lanes: negatively correlated
            s1=nb*p; s2=comb(nb,2)*p*p
            pr=sub(N0,Q0,1<<b)*(s1-s2)*(Fr(1,2**128)**gb)
            if bestv is None or pr>bestv[0]: bestv=(pr,b)
        res[gb]=bestv
    print(name,data,f"generic: 2^{l2(res[0][0]):.2f} (b={res[0][1]})  two last folds=0: 2^{l2(res[2][0]):.2f} (b={res[2][1]})  x4 patterns: 2^{l2(4*res[2][0]):.2f}")
