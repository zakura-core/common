# Exact-rational brute-force cross-check of the statements machine-checked in RankCheck.lean.
import itertools, random
from fractions import Fraction as Fr
random.seed(20261228)
def pr(coins, ev): return Fr(sum(1 for c in coins if ev(c)), len(coins))
def subsets(xs):
    for m in range(1<<len(xs)): yield [x for i,x in enumerate(xs) if m>>i&1]
stats=dict(trials=0, joint=0, cond=0, loop=0, trunc=0, exact=0, suff=0, tight_cond=Fr(0), tight_trunc=Fr(0))
for trial in range(400):
    P=list(range(random.randint(2,4))); Z=list(range(random.randint(2,3)))
    na=random.randint(3,7); nb=random.randint(3,7)
    A=[(random.choice(P),random.choice(Z)) for _ in range(na)]   # coin -> (datum, view)
    B=[(random.choice(P),random.choice(Z)) for _ in range(nb)]
    if trial%4==0:  # exact case: sim = real up to duplication
        B=[c for c in A for _ in range(2)]
    ia=list(range(len(A))); ib=list(range(len(B)))
    sel=set(random.sample(P, random.randint(1,len(P))))
    cv=set(p for p in P if random.random()<0.7)
    mu={p:pr(ia,lambda c:A[c][0]==p) for p in P}; nu={p:pr(ib,lambda c:B[c][0]==p) for p in P}
    delta=max(abs(sum(mu[p]-nu[p] for p in S)) for S in subsets(P))
    u=pr(ia,lambda c:A[c][0] in sel); v=pr(ib,lambda c:B[c][0] in sel)
    for D in subsets(Z):
        D=set(D)
        a={p:pr(ia,lambda c:A[c][1] in D and A[c][0]==p) for p in P}
        b={p:pr(ib,lambda c:B[c][1] in D and B[c][0]==p) for p in P}
        an={p:mu[p]-a[p] for p in P}; bn={p:nu[p]-b[p] for p in P}
        # smallest valid kappa_p for D and its complement (same value)
        kap={p:(abs(a[p]*nu[p]-b[p]*mu[p])/(mu[p]*nu[p]) if mu[p]*nu[p]>0 else Fr(0)) for p in P}
        aj=sum(a[p] for p in sel); bj=sum(b[p] for p in sel)
        bound=sum(kap[p]*mu[p] for p in sel)+delta
        assert abs(aj-bj)<=bound; stats['joint']+=1
        if u>0:
            lhs=abs(aj/u-(bj/v if v>0 else 0)); assert lhs<=bound/u; stats['cond']+=1
            if bound>0: stats['tight_cond']=max(stats['tight_cond'], lhs/(bound/u))
        # sufficient check: check=sel, property cv, kappa only on cv
        eps=sum(mu[p] for p in sel if p not in cv)
        kk=max([kap[p] for p in sel if p in cv]+[Fr(0)])
        if u>0:
            assert abs(aj/u-(bj/v if v>0 else 0))<=kk+(delta+eps)/u; stats['suff']+=1
        if trial%4==0:
            assert delta==0 and all(kap[p]==0 for p in P) and (u==0 or aj/u==bj/v); stats['exact']+=1
        # loop, n attempts, brute force
        n=random.randint(1,3) if len(A)<=5 and len(B)<=5 else random.randint(1,2)
        def loop(C,idx):
            res={}; tot=Fr(0)
            for cs in itertools.product(idx,repeat=n):
                k=next((i for i,c in enumerate(cs) if C[c][0] in sel),None)
                key=(k, None if k is None else (C[cs[k]][1] in D))
                res[key]=res.get(key,0)+1
            N=len(idx)**n
            return {kk_:Fr(vv,N) for kk_,vv in res.items()}
        la=loop(A,ia); lb=loop(B,ib)
        x=1-u; y=1-v
        for k in range(n):
            assert la.get((k,True),0)==x**k*aj and lb.get((k,True),0)==y**k*bj
            # retry law geometric and factorisation
            rk=la.get((k,True),0)+la.get((k,False),0); assert rk==x**k*u
            assert la.get((k,True),0)*u==rk*aj
        assert la.get((None,None),0)==x**n
        stats['loop']+=1
        relA=sum(la.get((k,True),0) for k in range(n)); relB=sum(lb.get((k,True),0) for k in range(n))
        termA=1-la.get((None,None),0)
        if u>0: assert relA/termA==aj/u
        ajn=sum(an[p] for p in sel); bjn=sum(bn[p] for p in sel)
        Dl=max(abs(aj-bj),abs(ajn-bjn))
        assert abs(relA-relB)<=n*Dl
        assert abs((relA+x**n)-(relB+y**n))<=n*Dl
        if Dl>0: stats['tight_trunc']=max(stats['tight_trunc'],abs(relA-relB)/(n*Dl))
        for pat in itertools.product([True,False,None],repeat=n):   # event on (retry count, view): per k: D, not D, or excluded
            ea=sum(la.get((k,pat[k]),0) for k in range(n) if pat[k] is not None)
            eb=sum(lb.get((k,pat[k]),0) for k in range(n) if pat[k] is not None)
            if None not in pat:
                assert abs(ea-eb)<=n*Dl; stats['countview']=stats.get('countview',0)+1
        stats['trunc']+=1
    stats['trials']+=1
print({k:(float(v) if isinstance(v,Fr) else v) for k,v in stats.items()})
# shared-secret loop: coins rho x gamma^n ; equals fresh loop
for trial in range(60):
    R=list(range(random.randint(1,3))); Gm=list(range(random.randint(2,4))); n=2
    pub={g:random.randint(0,2) for g in Gm}; sel={0,1} if trial%2 else {2}
    Dset={(r,g) for r in R for g in Gm if random.random()<0.5}
    for k in range(n):
        sh=Fr(sum(1 for r in R for gs in itertools.product(Gm,repeat=n)
              if all(pub[gs[i]] not in sel for i in range(k)) and pub[gs[k]] in sel and (r,gs[k]) in Dset), len(R)*len(Gm)**n)
        x=Fr(sum(1 for g in Gm if pub[g] not in sel),len(Gm))
        a=Fr(sum(1 for r in R for g in Gm if pub[g] in sel and (r,g) in Dset),len(R)*len(Gm))
        assert sh==x**k*a
print("shared-secret loop: ok")
