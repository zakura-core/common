# prob_r.py -- reviewer's recomputation (exact rationals for the position laws) of the probabilities in l1-rank.md and l1-alt.md,
# and of the combined bound l1-rank (positional) x l1-match (new reserve).  Model H-pos: Q0 uniform 37-subset of 2^17, Q1 independent uniform 28-subset of 2^16.
from fractions import Fraction as Fr
from math import comb, log2
def l2(x): return float('-inf') if x==0 else log2(x)
N0,q0,N1,q1=1<<17,37,1<<16,28
def hyp_ge(N,Kc,n,k):  # Pr[Hyp >= k]
    return Fr(sum(comb(Kc,i)*comb(N-Kc,n-i) for i in range(k,min(Kc,n)+1)),comb(N,n))
def hyp_eq(N,Kc,n,k): return Fr(comb(Kc,k)*comb(N-Kc,n-k),comb(N,n))
# ---- Pr[n_max >= j]: union over the 5 shells {0},{1},{2,3},{4..7},{8..15}
shells=[1,1,2,4,8]
print("Pr[n_max >= j], log2 (union bound over 5 shells):")
pn={}
for j in range(1,8):
    tot=Fr(0); parts=[]
    for sz in shells:
        pr_rows=hyp_eq(N1,sz,q1,sz-1)      # exactly sz-1 rows of the shell opened
        pr_pos=hyp_ge(N0,8*sz,q0,j)
        parts.append(pr_rows*pr_pos); tot+=pr_rows*pr_pos
    pn[j]=tot; print("  j=%d  %.2f   by shell: %s"%(j,l2(tot)," ".join("%.2f"%l2(p) for p in parts)))
PL1=hyp_ge(N1,16,q1,11); PL0=hyp_ge(N0,128,q0,13)
print("Pr[E_L1] = 2^%.1f ; Pr[L_0] = 2^%.1f"%(l2(PL1),l2(PL0)))
# ---- occupancy profiles
NO=1<<14
def partitions(n,maxpart):
    if n==0: yield []; return
    for p in range(min(n,maxpart),0,-1):
        for rest in partitions(n-p,p): yield [p]+rest
tot=Fr(0); cnt=0
PN={m:Fr(0) for m in range(2,9)}; PNp={m:Fr(0) for m in range(2,9)}; PNl={m:Fr(0) for m in range(2,9)}
C37=comb(N0,q0)
from collections import Counter
for part in partitions(37,8):
    cnt+=1; m=len(part); c=Counter(part)
    ways=1; rem=NO
    for size,mult in c.items():
        ways*=comb(rem,mult)*comb(8,size)**mult; rem-=mult
    pr=Fr(ways,C37); tot+=pr
    # Pr[at least two occupied octets < 32 | m occupied, uniform m-subset of 2^14]
    plow=1-Fr(comb(NO-32,m)+32*comb(NO-32,m-1),comb(NO,m))
    for mm in range(2,9):
        Nm=sum(part[:mm]); Np=sum(part[1:mm+1])
        if Nm>=8: PN[mm]+=pr; PNl[mm]+=pr*plow
        if Np>=8: PNp[mm]+=pr
print("profiles %d, total probability == 1: %s"%(cnt,tot==1))
print(" m   Pr[N_m>=8]  Pr[N'_m>=8]  Pr[N_m>=8 & E_2low]   (log2)")
for mm in range(2,8): print(" %d   %.2f      %.2f       %.2f"%(mm,l2(PN[mm]),l2(PNp[mm]),l2(PNl[mm])))
q=Fr(41,N1-27)
EGP=PL0+sum(comb(28,rho)*q**rho*(PNp[rho+2]+PNl[rho+2]) for rho in range(0,6))+comb(28,6)*q**6
EGP_unref=PL0+sum(comb(28,rho)*q**rho*PN[rho+2] for rho in range(0,6))+comb(28,6)*q**6
print("Pr[E_GP'] <= 2^%.2f  (unrefined: 2^%.2f)"%(l2(EGP),l2(EGP_unref)))
for rho in range(0,6): print("   rho=%d term 2^%.2f"%(rho,l2(comb(28,rho)*q**rho*(PNp[rho+2]+PNl[rho+2]))))
print("   rho>=6 tail 2^%.2f"%l2(comb(28,6)*q**6))
# ---- matching tails
bias=1+2.0**-38
tau_old=[None,1.7634e-2,1.5507e-4,9.0897e-7,3.9962e-9,1.4059e-11,4.1240e-14,1.0379e-16]   # reviewer's mbr.py, old reserve
tau_new=[None,2.7596e-5,3.8057e-10,3.4970e-15,2.4087e-20,1.3266e-25,6.0854e-31,2.3914e-36] # reviewer's mbr.py, new reserve
chal=2.0**-90.6+2.0**-94.0+2.0**-99.4+2.0**-99.9+2.0**-103.1+2.0**-113.7
def rank_bound(tau,label):
    a=tau[7]+sum(float(pn[j])*tau[7-j] for j in range(1,7))+float(pn[7])
    b=tau[1]*float(EGP+PL1)
    tot=(a+b)*bias+chal
    print("%s: alias/shell part 2^%.2f ; tau_1*(Pr[E_GP']+Pr[E_L1]) 2^%.2f ; challenge events 2^%.2f ; TOTAL %.3e = 2^%.2f"%(label,l2(a),l2(b),l2(chal),tot,l2(tot)))
rank_bound(tau_old,"l1-rank as written (old reserve)")
rank_bound(tau_new,"l1-rank positional theorem + l1-match reserve (combined, reviewer)")
# ---- l1-alt Lemma P: a_b + c dominated by independent Bernoulli((32+7(j-1))/M_j), m_c by Bin(28, 41/(2^16-27))
dist=[Fr(1)]
def conv_bern(dist,p):
    out=[Fr(0)]*(len(dist)+1)
    for k,v in enumerate(dist): out[k]+=v*(1-p); out[k+1]+=v*p
    return out
for j in range(1,38): dist=conv_bern(dist,Fr(32+7*(j-1),N0-(j-1)))
for i in range(28): dist=conv_bern(dist,q)
tail=[sum(dist[k:]) for k in range(len(dist))]
print("alt: Pr[a_b+c+m_c >= k], k=1..6:"," ".join("%.2f"%l2(tail[k]) for k in range(1,7)))
tau_f=[None,6.7788e-3,2.2926e-5,5.1626e-8,8.7090e-11,1.1740e-13,1.3176e-16]  # l1-alt's values (fixed K1); reviewer's own values are substituted below if available
import os,re
if os.path.exists("mbr_oldfixed.log"):
    mine=[None]+[float(re.search(r"bound=(\S+)",l).group(1)) for l in open("mbr_oldfixed.log") if "bound=" in l]
    print("tau_f reviewer:",mine[1:]," alt:",tau_f[1:]); 
    if len(mine)==7: tau_f=mine
def alt_bound(tf,ta7,label):
    # E[tau(max(1,7-N))], N=1+S, S=a_b+c+m_c
    e=sum(float(dist[s])*tf[max(1,6-s)] for s in range(len(dist)))
    tot=(ta7+e)*bias+2.0**-90.6+2.0**-94.0+2.0**-99.4+2.0**-115
    print("%s: exceptional rows E[tau(max(1,7-N))] = 2^%.3f ; generic rows 2^%.2f ; TOTAL %.3e = 2^%.2f"%(label,l2(e),l2(ta7),tot,l2(tot)))
alt_bound(tau_f,tau_old[7],"l1-alt Theorem L1 as written")
alt_bound(tau_new,tau_new[7],"l1-alt Theorem D + l1-match reserve (tau_all new in place of tau_f)")
