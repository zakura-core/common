# Reviewer's own check of Step 1 of Theorem B (k0-tri section 7): the 6x5 matrix C, built from my own derivation.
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
    r=1; s=mul(a,a)
    for _ in range(127): r=mul(r,s); s=mul(s,s)
    return r
def rank(M):
    M=[r[:] for r in M]; rk=0; ncol=len(M[0])
    for c in range(ncol):
        p=None
        for i in range(rk,len(M)):
            if M[i][c]: p=i;break
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]; iv=inv(M[rk][c])
        for i in range(len(M)):
            if i!=rk and M[i][c]:
                f=mul(M[i][c],iv); M[i]=[a^mul(f,b) for a,b in zip(M[i],M[rk])]
        rk+=1
    return rk
def build(x0,x1,x2,z1,z2,z,g1,g2,gs,G0,G1):
    one=1
    c2=mul(1^x2,inv(x2))
    rows=[[0]*5 for _ in range(6)]
    for k,(ze,g) in enumerate(((z1,g1),(z2,g2))):
        nu=1^x0^mul(x0,inv(ze)); inu=inv(nu)
        ze2=mul(ze,ze); ze4=mul(ze2,ze2)
        # p_k = (p' + ze^2 q')/nu ; q_k = p_k/ze
        pk=[inu, mul(ze2,inu)]            # coefficients on (p'_k, q'_k)
        k1=mul(mul(1^ze,1^ze),inv(ze))    # (1+ze)(1+1/ze)
        eps=1^x0^mul(x0,ze); epsp=1^x1^mul(x1,ze2)
        for j in range(2):
            rows[0][2*k+j]^=mul(g,pk[j])
            rows[1][2*k+j]^=mul(g,mul(k1,pk[j]))
        rows[2][2*k]^=mul(G0,mul(g,eps))
        rows[3][2*k]^=mul(G0,mul(g,mul(eps,1^ze2)))
        rows[3][2*k+1]^=mul(G0,mul(g,mul(eps,1^ze2)))
        # a_k = ((1+x1)p' + x1 q')/(1+c2 ze^4)
        d=inv(1^mul(c2,ze4)); ak=[mul(1^x1,d),mul(x1,d)]
        co=mul(G1,mul(G0,mul(g,mul(eps,epsp))))
        for j in range(2):
            rows[4][2*k+j]^=mul(co,ak[j])
            rows[5][2*k+j]^=mul(mul(1^c2,co),mul(1^ze4,ak[j]))
    z2_=mul(z,z)
    rows[2][4]^=gs
    rows[3][4]^=mul(gs,mul(mul(1^z,1^z),inv(z)))
    eta=1^x1^mul(x1,z)
    astar=mul(1^x1^mul(x1,inv(z)),inv(1^mul(c2,z2_)))
    co=mul(G1,mul(gs,eta))
    rows[4][4]^=mul(co,astar)
    rows[5][4]^=mul(mul(1^c2,co),mul(1^z2_,astar))
    return rows
random.seed(20261226)
for t in range(6):
    v=[random.getrandbits(128) for _ in range(11)]
    C=build(*v); print("random point",t,"rank C",rank(C),"rank first five rows",rank(C[:5]))
# degenerate points, for information
v=[random.getrandbits(128) for _ in range(11)]
w=v[:]; w[4]=w[3]; C=build(*w); print("zeta2=zeta1: rank",rank(C),rank(C[:5]))
w=v[:]; w[4]=inv(w[3]); C=build(*w); print("zeta2=1/zeta1: rank",rank(C),rank(C[:5]))
w=v[:]; w[8]=0; C=build(*w); print("g*=0: rank",rank(C),rank(C[:5]))
w=v[:]; w[5]=mul(w[3],w[3]); C=build(*w); print("z=zeta1^2 (matrix only): rank",rank(C),rank(C[:5]))
