# Exhaustive small-field checks of the corank lemmas of t100-lvl0.md.
# (P)  W fixed k x k over F_p, D = diag(m), m uniform on (F_p^*)^k:   Pr[corank(W+D) >= d] <= C(k,d)/(p-1)^d
# (P-col) columns v_j = phi_j + sum_{pos in cluster j} s(pos) phi_pos, s uniform on (F_p^*)^M, a transversal with
#       independent columns u_j: Pr[rank(v) <= k-d] <= C(k,d)/(p-1)^d   (pad-type and mixed-type transversal elements)
# (T)  rows v_i = w_i(m_1..m_{i-1}) + m_i u_i, u_i independent, m uniform on F_p^k: Pr[rank <= k-d] <= C(k,d)/p^d
import itertools, random, sys
from math import comb
from fractions import Fraction
def rank_mod(M,p):
    M=[r[:] for r in M]; rk=0; rows=len(M); cols=len(M[0]) if rows else 0
    for c in range(cols):
        piv=None
        for r in range(rk,rows):
            if M[r][c]%p: piv=r;break
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]; inv=pow(M[rk][c],p-2,p)
        M[rk]=[x*inv%p for x in M[rk]]
        for r in range(rows):
            if r!=rk and M[r][c]%p:
                f=M[r][c]; M[r]=[(a-f*b)%p for a,b in zip(M[r],M[rk])]
        rk+=1
    return rk
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
viol=0; tests=0; tight=0
# (P): adversarial and random W
for p in (3,5,7):
  for k in (2,3,4):
    for trial in range(60 if p<7 else 25):
        kind=trial%4
        if kind==0: W=[[random.randrange(p) for _ in range(k)] for _ in range(k)]
        elif kind==1: W=[[(-1)%p if i==j else 0 for j in range(k)] for i in range(k)]            # W=-I: corank = #{m_i=1}
        elif kind==2: W=[[1]*k for _ in range(k)]
        else:
            r=[random.randrange(p) for _ in range(k)]; c=[random.randrange(p) for _ in range(k)]
            W=[[r[i]*c[j]%p for j in range(k)] for i in range(k)]
        cnt=[0]*(k+1); tot=0
        for m in itertools.product(range(1,p),repeat=k):
            M=[[ (W[i][j]+(m[i] if i==j else 0))%p for j in range(k)] for i in range(k)]
            cnt[k-rank_mod(M,p)]+=1; tot+=1
        for d in range(1,k+1):
            pr=Fraction(sum(cnt[d:]),tot); bd=Fraction(comb(k,d),(p-1)**d); tests+=1
            if pr>bd: viol+=1; print("VIOLATION P",p,k,d,pr,bd,W)
            if pr==bd: tight+=1
print("(P) diagonal perturbation: tests=%d violations=%d tight=%d"%(tests,viol,tight))
# (P-col): clusters; n rows, k clusters, each cluster: pad column phi_j plus c_j mixed columns.
viol=0; tests=0
for p in (3,5):
  for trial in range(120):
    k=random.choice((2,3)); n=k+random.choice((0,1)); csz=[random.choice((0,1,2)) for _ in range(k)]
    if sum(csz)>5: continue
    # build Phi: n x (k + sum csz) with a planted independent transversal: element j is pad-type or mixed-type
    while True:
        Phi=[[random.randrange(p) if random.random()<0.6 else 0 for _ in range(k+sum(csz))] for _ in range(n)]
        offs=[k+sum(csz[:j]) for j in range(k)]
        choice=[random.choice(['pad']+['mix%d'%t for t in range(csz[j])]) for j in range(k)]
        tcols=[j if choice[j]=='pad' else offs[j]+int(choice[j][3:]) for j in range(k)]
        sub=[[Phi[i][c] for c in tcols] for i in range(n)]
        kk=rank_mod(sub,p)
        if kk>=1: break
    cnt={}; tot=0
    for s in itertools.product(range(1,p),repeat=sum(csz)):
        V=[[ (Phi[i][j]+sum(s[offs[j]-k+t]*Phi[i][offs[j]+t] for t in range(csz[j])))%p for j in range(k)] for i in range(n)]
        r=rank_mod(V,p); cnt[r]=cnt.get(r,0)+1; tot+=1
    for d in range(1,kk+1):
        pr=Fraction(sum(v for r,v in cnt.items() if r<=kk-d),tot); bd=Fraction(comb(kk,d),(p-1)**d); tests+=1
        if pr>bd: viol+=1; print("VIOLATION Pcol",p,k,n,csz,choice,d,pr,bd)
print("(P-col) transversal/cluster form: tests=%d violations=%d"%(tests,viol))
# (T): triangular rows. w_i is an arbitrary function table of (m_1..m_{i-1}); rows live in F_p^n modulo nothing.
viol=0; tests=0
for p in (2,3,5):
  for k in (2,3):
    for trial in range(80):
        n=k+random.choice((0,1,2))
        while True:
            U=[[random.randrange(p) for _ in range(n)] for _ in range(k)]
            if rank_mod(U,p)==k: break
        tab=[{} for _ in range(k)]
        adversarial=(trial%2==0)
        cnt=[0]*(k+1); tot=0
        for m in itertools.product(range(p),repeat=k):
            rows=[]
            for i in range(k):
                key=m[:i]
                if key not in tab[i]:
                    if adversarial and i>0 and rows:
                        # try to cancel: w_i = -c*u_i + (combination of previous rows)
                        c=random.randrange(p); comb_=[random.randrange(p) for _ in rows]
                        tab[i][key]=[(-c*U[i][t]+sum(a*r[t] for a,r in zip(comb_,rows)))%p for t in range(n)]
                    else: tab[i][key]=[random.randrange(p) for _ in range(n)]
                rows.append([(tab[i][key][t]+m[i]*U[i][t])%p for t in range(n)])
            cnt[k-rank_mod(rows,p)]+=1; tot+=1
        for d in range(1,k+1):
            pr=Fraction(sum(cnt[d:]),tot); bd=Fraction(comb(k,d),p**d); tests+=1
            if pr>bd: viol+=1; print("VIOLATION T",p,k,n,d,pr,bd)
print("(T) triangular rows: tests=%d violations=%d"%(tests,viol))
