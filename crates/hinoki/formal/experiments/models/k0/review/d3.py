# alt (D3): 3x3 determinant at random points (position-free); and (D2) algebra check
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
n1=mul(2,3); in1=inv(n1)
X2=lambda z: mul(mul(z,z^1),in1)
random.seed(7)
def det3(M):
    a,b,c=M
    return mul(a[0],mul(b[1],c[2])^mul(b[2],c[1]))^mul(a[1],mul(b[0],c[2])^mul(b[2],c[0]))^mul(a[2],mul(b[0],c[1])^mul(b[1],c[0]))
for t in range(5):
    x5,x6=random.getrandbits(128),random.getrandbits(128)
    zs=[random.getrandbits(128) for _ in range(3)]
    A=[z^mul(mul(x5,x5^1),mul(z^1,z^1)) for z in zs]; B=[mul(z^1,z^1) for z in zs]
    r6=[X2(z) for z in zs]; D=[x6^mul(x6^1,r) for r in r6]
    M=[[mul(A[i],D[i]) for i in range(3)],[mul(B[i],D[i]) for i in range(3)],[mul(1^r6[i],A[i]) for i in range(3)]]
    print("D3 det at random point %d: %032x"%(t,det3(M)))
    # (D2): A_s B_s' + A_s' B_s == (rho+rho')(1+rho rho')
    z,zp=zs[0],zs[1]
    assert mul(A[0],B[1])^mul(A[1],B[0])==mul(z^zp,1^mul(z,zp))
    # (I1) scalar identity: (1+x+x rho)((1+x)rho+x) == rho + x(1+x)(1+rho)^2
    assert mul(1^x5^mul(x5,z),mul(1^x5,z)^x5)==A[0]
print("D2 and I1 scalar identities ok")
