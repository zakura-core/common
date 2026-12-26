# joint.py -- joint bound  sum_r Pr[some unopened level-1 row has d_x^U = r] * Pr[t >= r].
# q_r is computed under the classification E2 of hall-exceptional.md (CONDITIONAL on GC, GC2, GC-high, GR):
#   rows 0,1: d = 7 - min(7, n_P), n_P = #Q0 in octet P = row index            (exact law)
#   rows 2,3: formulas of hall-exceptional 4.3 (S), as in exceptional/prob.py     (exact law)
#   shell c >= 2: a row of the shell has d <= r only if the shell is saturated (j + occ >= 2^c) and
#                 the positions outside the s-1 fullest octets number >= l = 7-r (s = 2^c - j), which forces
#                 n_c >= l + (s-1)*ceil(l/(j+1)), n_c = #Q0 in the shell region [8*2^c, 16*2^c); upper bound
#                 sum_j Pr[J=j] Pr[n_c >= l + (2^c-j-1)*ceil(l/(j+1))]
#   rows >= 256: never reduced (GC-high).
# Model: Q0 uniform 37-subset of 2^17, Q1 uniform 28-subset of 2^16, independent of each other and of pi (D_int).
import sys, json
from fractions import Fraction as Fr
from math import comb, log2
from itertools import product
N0,q0,N1,q1=1<<17,37,1<<16,28
def L(x): return "2^%.2f"%log2(x) if x>0 else "0"
def hyp_eq(N,q,M,i): return Fr(comb(M,i)*comb(N-M,q-i),comb(N,q)) if 0<=i<=min(M,q) else Fr(0)
def hyp_ge(N,q,M,k): return sum(hyp_eq(N,q,M,i) for i in range(max(k,0),min(M,q)+1))
def multi(counts):
    r=q0-sum(counts)
    if r<0: return Fr(0)
    num=comb(N0-32,r)
    for c in counts: num*=comb(8,c)
    return Fr(num,comb(N0,q0))
def patt(pat):
    k=sum(pat); return Fr(comb(N1-4,q1-k),comb(N1,q1))
# exact law of the set of reduced values among rows 0..3
qe=[Fr(0)]*8      # qe[r] = Pr[some unopened row among 0..3 has d = r]
qmin=[Fr(0)]*8    # qmin[r] = Pr[min positive d among rows 0..3 is r and r<7]
for cnt in product(range(9),repeat=4):
    pc=multi(cnt)
    if pc==0: continue
    n=[min(c,7) for c in cnt]
    for pat in product((0,1),repeat=4):
        p=pc*patt(pat); r=[]
        if not pat[0]: r.append(7-n[0])
        if not pat[1]: r.append(7-n[1])
        if pat[2]+pat[3]==1: r.append(7-min(7,n[2]+n[3]))
        elif pat[2]+pat[3]==0: r+= [7-max(0,n[2]+n[3]-7)]*2
        for v in set(r): qe[v]+=p
        pos=[v for v in r if 1<=v<=6]
        if pos: qmin[min(pos)]+=p
# shells >= 2
def shell(c,r):
    R=8<<c; S=1<<c; tot=Fr(0)
    for j in range(0,S):
        pj=hyp_eq(N1,q1,S,j)
        l=7-r; tot+=pj*hyp_ge(N0,q0,R,l+(S-j-1)*(-(-l//(j+1))))
    return tot
qs=[Fr(0)]*8
for r in range(1,7): qs[r]=sum(shell(c,r) for c in range(2,8))
print("r : Pr[some row 0..3 has d=r] (E2, exact) ; Pr[min positive d over rows 0..3 = r] ; shells>=2 bound for d<=r")
for r in range(1,7): print(r, L(qe[r]), L(qmin[r]), L(qs[r]))
print("Pr[some row 0..3 reduced, 1<=d<=6] =",L(sum(qmin[1:7])),"  d=0 (class S):",L(qe[0]))
if len(sys.argv)>1:
    for fn in sys.argv[1:]:
        p=json.load(open(fn)); name=p["name"]; pr={int(k):v for k,v in p["p"].items()}
        tot=pr[7]; print("\n== matching tail '%s' =="%name); print(" r=7 (generic rows): Pr[t>=7] = 2^%.2f"%log2(pr[7]))
        for r in range(1,7):
            q=float(qe[r]+qs[r]); term=q*pr[r]; tot+=term
            print(" r=%d: q_r <= %s ; Pr[t>=%d] <= 2^%.2f ; product 2^%.2f"%(r,L(qe[r]+qs[r]),r,log2(pr[r]),log2(term)))
        print(" CONDITIONAL (E2) total  sum_r q_r Pr[t>=r] <= 2^%.2f"%log2(tot))
        print(" UNCONDITIONAL in the positions (no information on d_x^U >= 1): Pr[t>=1] <= 2^%.2f"%log2(pr[1]))
