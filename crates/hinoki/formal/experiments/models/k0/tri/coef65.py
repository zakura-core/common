# Exact GF(2^128) check that the position-free 6x5 coefficient matrix of the W_2 block has rank 5,
# and that rows (c0_0, c1_0, c0_1, c1_1, c0_2) already have rank 5.  Basis of columns: p'_1, q'_1, p'_2, q'_2, d_e.
import random
MOD=(1<<128)|0x87
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>128: a^=MOD
    return r
def inv(a):
    r=1; s=a
    for _ in range(127):
        s=mul(s,s); r=mul(r,s)
    return r
def rank(M):
    M=[r[:] for r in M]; rk=0
    for c in range(len(M[0])):
        p=next((i for i in range(rk,len(M)) if M[i][c]),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]; iv=inv(M[rk][c]); M[rk]=[mul(iv,v) for v in M[rk]]
        for i in range(len(M)):
            if i!=rk and M[i][c]:
                f=M[i][c]; M[i]=[v^mul(f,w) for v,w in zip(M[i],M[rk])]
        rk+=1
    return rk
for trial in range(5):
    rnd=random.Random(1000+trial); R=lambda: rnd.getrandbits(128)|1
    x0,x1,x2,g0,g1,gs,z=[R() for _ in range(7)]; zeta=[R(),R()]; g=[R(),R()]
    c2=mul(1^x2,inv(x2))
    rows=[[0]*5 for _ in range(6)]
    for k in range(2):
        zt=zeta[k]; z2=mul(zt,zt); z4=mul(z2,z2)
        nu=1^x0^mul(x0,inv(zt)); eps=1^x0^mul(x0,zt); eps1=1^x1^mul(x1,z2)
        pc=mul(g[k],inv(nu))                         # p_k = (p' + zeta^2 q')/nu
        rows[0][2*k]^=pc; rows[0][2*k+1]^=mul(pc,z2)
        f=mul(mul(1^zt,1^zt),inv(zt))                # (1+zeta)(1+1/zeta)
        rows[1][2*k]^=mul(f,pc); rows[1][2*k+1]^=mul(f,mul(pc,z2))
        ge=mul(g0,mul(g[k],eps))
        rows[2][2*k]^=ge
        rows[3][2*k]^=mul(ge,1^z2); rows[3][2*k+1]^=mul(ge,1^z2)
        ia=inv(1^mul(c2,z4)); t=mul(g1,mul(ge,mul(eps1,ia)))   # a_k = ((1+x1)p' + x1 q')/(1+c2 zeta^4)
        rows[4][2*k]^=mul(t,1^x1); rows[4][2*k+1]^=mul(t,x1)
        t2=mul(t,mul(1^c2,1^z4))
        rows[5][2*k]^=mul(t2,1^x1); rows[5][2*k+1]^=mul(t2,x1)
    zz=mul(z,z); iz=inv(z); eta=1^x1^mul(x1,z)
    rows[2][4]^=gs
    rows[3][4]^=mul(gs,mul(1^z,1^iz))
    astar=mul(1^x1^mul(x1,iz),inv(1^mul(c2,zz)))
    rows[4][4]^=mul(g1,mul(gs,mul(eta,astar)))
    rows[5][4]^=mul(mul(g1,mul(gs,mul(eta,astar))),mul(1^c2,1^zz))
    print("trial",trial,"rank of 6x5:",rank(rows),"; rank of rows c0_0,c1_0,c0_1,c1_1,c0_2:",rank(rows[:5]),"; rank of rows c0_0,c1_0:",rank(rows[:2]))
