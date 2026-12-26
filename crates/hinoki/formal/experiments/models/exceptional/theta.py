import itertools, random, sys
from gf import *
def ML(pt):
    v=[1]
    for t in pt: v=v+[mul(a,t) for a in v]
    return v
def c_vec(y,n=8): return ML([Wv(b,y) for b in range(n)])          # (X_k(alpha_y))_{k<2^n}
def b_vec(P,n=8): return ML([Wv(b+3,8*P) for b in range(n)])     # (X_{8k}(alpha_{8P}))_{k<2^n}
def theta(P,y,n=8):
    r=1
    for b in range(n): r=mul(r,1^Wv(b,y)^Wv(b+3,8*P))
    return r
def lag(yp,y,n=8):
    r=1
    for b in range(n): r=mul(r,1^Wv(b,y)^Wv(b,yp))
    return r
# check Lagrange formulas on n=5 (32 coefficients) for arbitrary (also high) points
n=5; random.seed(1)
for P in [0,1,2,3,5,17,31,32,100,5000,16383]:
    lhs=b_vec(P,n); rhs=[0]*(1<<n)
    for y in range(1<<n):
        t=theta(P,y,n); cy=c_vec(y,n)
        rhs=[a^mul(t,b) for a,b in zip(rhs,cy)]
    assert lhs==rhs,P
for yp in [0,7,31,32,77,40000,65535]:
    lhs=c_vec(yp,n); rhs=[0]*(1<<n)
    for y in range(1<<n):
        t=lag(yp,y,n); cy=c_vec(y,n)
        rhs=[a^mul(t,b) for a,b in zip(rhs,cy)]
    assert lhs==rhs,yp
print("Lagrange product formulas verified (n=5): b(P)=sum_y Theta[P,y] c(y), c(y')=sum_y L[y',y] c(y), incl. high points")
def det(M):
    M=[r[:] for r in M]; n=len(M); d=1
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]),None)
        if p is None: return 0
        M[c],M[p]=M[p],M[c]; d=mul(d,M[c][c]); iv=inv(M[c][c])
        for i in range(c+1,n):
            if M[i][c]:
                f=mul(M[i][c],iv)
                M[i]=[a^mul(f,b) for a,b in zip(M[i],M[c])]
    return d
for c in (1,2,3):
    sh=list(range(1<<c,2<<c))
    T=[[theta(P,y) for y in sh] for P in sh]
    # block structure check: theta vanishes across shells
    for P in sh:
        for y in range(256):
            if not (1<<c)<=y<(2<<c): assert theta(P,y)==0
    bad=0; tot=0
    for k in range(1,(1<<c)+1):
        for rows in itertools.combinations(range(1<<c),k):
            for cols in itertools.combinations(range(1<<c),k):
                tot+=1
                if det([[T[r][cc] for cc in cols] for r in rows])==0: bad+=1
    print("shell c=%d: square minors of Theta_c: %d, vanishing: %d"%(c,tot,bad)); sys.stdout.flush()
random.seed(7)
for c in (4,5,6,7):
    sh=list(range(1<<c,2<<c)); bad=0; tot=0
    T={}
    def th(P,y):
        if (P,y) not in T: T[(P,y)]=theta(P,y)
        return T[(P,y)]
    for k in (1,2,3,4,5,6):
        for _ in range(60 if k>1 else 400):
            rows=random.sample(sh,k); cols=random.sample(sh,k); tot+=1
            if det([[th(r,cc) for cc in cols] for r in rows])==0: bad+=1
    print("shell c=%d: sampled minors (sizes 1..6) %d, vanishing %d"%(c,tot,bad)); sys.stdout.flush()
