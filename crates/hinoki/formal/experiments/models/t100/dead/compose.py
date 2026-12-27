# compose.py -- composition for the adaptive (exchange) reserve; inputs mbx.json (matching tails) and the exact
# position probabilities recomputed here (hypergeometric) or quoted from l1/consolidate/l1numbers.log (E_GP').
import json, math
from fractions import Fraction as Fr
from math import comb, log2
def l2(x): return log2(float(x)) if x>0 else float('-inf')
J=json.load(open("mbx.json")); B={int(t):v for t,v in J["base"].items()}
bias=1+2.0**-38
W=1888
def pd(k): return comb(W,k)*(658/2032)**(16*k)          # k words dead (all 16 pads among <=658 allowed reserved pads)
pp={t:B[t][0]*bias for t in B}; q={t:B[t][2]*bias for t in B}
NC=255+11*8                                              # reserved pads that are never exchanged: lanes 0,1,2,4,8 of words <51 (255) and lanes in L* of words <8 (88)
rho0=W*(NC/2024)**16
rho1=W*11*((NC+29)/2024)**16*J["qcol"]
rho2=W*(658/2032)**16*(11*J["qcol_beta"]+55*(W*(722/2024)**16)**2)
rho=(rho0+rho1+rho2)*bias
print("pd_k (log2), k=1..8:"," ".join("%.2f"%l2(pd(k)) for k in range(1,9)))
print("q_t  (log2), t=1..7:"," ".join("%.2f"%l2(q[t]) for t in range(1,8)))
print("rho0 (dead word without candidate pad) = 2^%.2f ; rho1 (one candidate lane, it fails) = 2^%.2f ; rho2 (two candidate lanes fail) = 2^%.2f ; rho = 2^%.2f"%(l2(rho0),l2(rho1),l2(rho2),l2(rho)))
p2={}
for r in range(1,7):
    terms=[pd(r+1)*bias]+[pd(r-t)*q[t] for t in range(1,r+1)]+[pd(r-1)*rho]
    p2[r]=min(sum(terms),pp[r])
    print("p''_%d = 2^%.2f   (pd_{r+1} 2^%.2f ; sum_t pd_{r-t} q_t 2^%.2f ; pd_{r-1} rho 2^%.2f)   old p'_%d = 2^%.2f"%(r,l2(p2[r]),l2(terms[0]),l2(sum(terms[1:-1])),l2(terms[-1]),r,l2(pp[r])))
p2[7]=pp[7]
# positions
N0,Q0,N1,Q1=2**17,37,2**16,28
def hyp_ge(N,K,n,j): return sum(Fr(comb(K,i)*comb(N-K,n-i),comb(N,n)) for i in range(j,min(K,n)+1))
def hyp_eq(N,K,n,j): return Fr(comb(K,j)*comb(N-K,n-j),comb(N,n))
shells=[1,1,2,4,8]
nm=[None]+[float(sum(hyp_eq(N1,s,Q1,s-1)*hyp_ge(N0,8*s,Q0,j) for s in shells)) for j in range(1,8)]
print("Pr[n_max>=j] (log2), j=1..7:"," ".join("%.2f"%l2(x) for x in nm[1:]))
EGP=2.0**-42.97; EL1=float(hyp_ge(N1,16,Q1,11))
ESh=float(sum(Fr(comb(N0-n,Q0-n),comb(N0,Q0)) for n in (8,16,32)))
print("Pr[E_Sh] (a whole shell [8,16), [16,32) or [32,64) of level-0 positions opened) = 2^%.2f"%l2(ESh))
chal=2.0**-90.51
def comp(p,crit):
    # crit 1: bad needs t >= max(1,7-n_max);  crit 2: bad needs t >= max(0,6-n_max)
    if crit==1:
        alias=p[7]+sum(nm[j]*p[7-j] for j in range(1,7)); exc=p[1]*(EGP+EL1)
    else:
        alias=p[6]+sum(nm[j]*p[6-j] for j in range(1,6))+nm[6]; exc=EGP+EL1
    return alias,exc
for name,p in (("old fixed reserve p'",pp),("adaptive reserve p''",p2)):
    for crit in (1,2):
        alias,exc=comp(p,crit); extra=ESh*pp[1] if p is p2 else 0.0
        tot=alias+exc+chal+extra
        print("%-22s criterion d>=%d: alias line 2^%.2f ; exceptional positions 2^%.2f ; E_Sh fallback 2^%.2f ; challenges 2^-90.51 ; TOTAL 2^%.2f ; if E_GP' were replaced by its rho=0 part (NOT proved) 2^%.2f"%(name,crit,l2(alias),l2(exc),l2(extra),l2(tot),l2(alias+chal+extra+(p[1] if crit==1 else 1)*(2.0**-64.10+2.0**-99.2+EL1))))
        if crit==1 and p is p2:
            print("      alias terms: p_7 2^%.2f ;"%l2(p[7])," ".join("j=%d: 2^%.2f"%(j,l2(nm[j]*p[7-j])) for j in range(1,7)))
        if crit==2 and p is p2:
            print("      alias terms: p_6 2^%.2f ;"%l2(p[6])," ".join("j=%d: 2^%.2f"%(j,l2(nm[j]*p[6-j])) for j in range(1,6)),"; Pr[n_max>=6] 2^%.2f"%l2(nm[6]))
# genuine lower bound for criterion 2: row 0 (resp. 1) unopened and >= 6 of the level-0 positions 0..7 (resp. 8..15) opened
lb=2*float(hyp_ge(N0,8,Q0,6))*(1-28/2**16)-float(hyp_ge(N0,8,Q0,6))**2
print("lower bound, criterion d>=2: Pr[row 0 or row 1 of the level-1 tree is unopened and has >= 6 opened positions in its octet] >= 2^%.2f ; with exactly 6: 2^%.2f"%(l2(lb),l2(2*float(hyp_eq(N0,8,Q0,6))*(1-28/2**16))))
print("   same with >= 5 (rows with d <= 2): 2^%.2f ; >= 4 (d <= 3): 2^%.2f"%(l2(2*float(hyp_ge(N0,8,Q0,5))),l2(2*float(hyp_ge(N0,8,Q0,4)))))
# level 0 (row-condition.md section 6 table, reserve 992): t>=15 for d>=1, t>=14 for d>=2
for crit,tt,v in ((1,15,4.3463e-39),(2,14,3.5076e-36)):
    tot=v*bias+2.0**-111.1+2.0**-99.9+2.0**-99.4+30/2.0**128
    print("level 0, criterion d>=%d: needs t>=%d, matching 2^%.2f ; total with K0 2^-111.1, E_D 2^-99.9, Theorem R 2^-99.4: 2^%.2f"%(crit,tt,l2(v),l2(tot)))
