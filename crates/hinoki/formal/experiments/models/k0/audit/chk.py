# final audit: own GF(2^128) arithmetic (x^128 = x^7+x^2+x+1), scalar identities of k0.md section 4, D3, bound arithmetic
import random, math
M=(1<<128)-1
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
    # reduce
    for i in range(r.bit_length()-1,127,-1):
        if (r>>i)&1: r^=(1<<i)^(0x87<<(i-128))
    return r
def inv(a):
    r=1; s=mul(a,a)
    for i in range(1,128): r=mul(r,s); s=mul(s,s)
    return r
rnd=lambda: random.getrandbits(128)
random.seed(20261226)
a=rnd(); assert mul(a,inv(a))==1
# X_2(z) = z(z+1)/n_1, n_1 = normalizer of index 1 = 2*(2+1)
n1=mul(2,2^1); X2=lambda z: mul(mul(z,z^1),inv(n1))
A=lambda r,x: r^mul(mul(x,x^1),mul(r^1,r^1))
B=lambda r: mul(r^1,r^1)
ok=True
for t in range(50):
    x,r,r2,E,O,x6=[rnd() for _ in range(6)]
    # (I1) l_{f+1} = (1+x+x r)((1+x)E + xO) == A O + (1+x+xr)(1+x) l, l = E + rO
    l=E^mul(r,O)
    lhs=mul(1^x^mul(x,r), mul(1^x,E)^mul(x,O))
    rhs=mul(A(r,x),O)^mul(mul(1^x^mul(x,r),1^x),l)
    ok&=(lhs==rhs)
    # (I2)
    ok&=(mul(1^r,E^O)==mul(B(r),O)^mul(1^r,l))
    # (D2)
    ok&=(mul(A(r,x),B(r2))^mul(A(r2,x),B(r))==mul(r^r2,1^mul(r,r2)))
    # (I3): D (1+r)(E+O) == (1+r) l + (1+r)^2 ((1+x6)E + x6 O)
    D=x6^mul(1^x6,r)
    ok&=(mul(D,mul(1^r,E^O))==mul(1^r,l)^mul(B(r),mul(1^x6,E)^mul(x6,O)))
    # H_f: (m0+x(m0+m1))(w0+x(w0+w1)) pairwise == c0 + x(L+(x+1)c1)
    m0,m1,w0,w1=[rnd() for _ in range(4)]
    c0=mul(m0,w0); c1=mul(m0^m1,w0^w1); L=mul(m0,w0)^mul(m1,w1)
    ok&=(mul(m0^mul(x,m0^m1),w0^mul(x,w0^w1))==c0^mul(x,L^mul(x^1,c1)))
print("identities I1 I2 I3 D2 H_f, 50 random points:", "OK" if ok else "FAIL")
def det3(m):
    return (mul(m[0][0],mul(m[1][1],m[2][2])^mul(m[1][2],m[2][1]))^mul(m[0][1],mul(m[1][0],m[2][2])^mul(m[1][2],m[2][0]))^mul(m[0][2],mul(m[1][0],m[2][1])^mul(m[1][1],m[2][0])))
nz=0
for t in range(10):
    x5,x6=rnd(),rnd(); zs=[rnd() for _ in range(3)]
    cols=[]
    for z in zs:
        r6=X2(z); Ds=x6^mul(1^x6,r6); As=A(z,x5); Bs=B(z)
        cols.append((mul(As,Ds),mul(Bs,Ds),mul(1^r6,As)))
    m=[[cols[s][i] for s in range(3)] for i in range(3)]
    nz+=det3(m)!=0
print("D3 determinant nonzero at", nz, "of 10 random points")
# degenerate: two equal points -> 0
z=rnd(); x5,x6=rnd(),rnd(); cols=[]
for zz in (z,z,rnd()):
    r6=X2(zz); Ds=x6^mul(1^x6,r6); As=A(zz,x5); Bs=B(zz); cols.append((mul(As,Ds),mul(Bs,Ds),mul(1^r6,As)))
print("D3 with two equal points:", det3([[cols[s][i] for s in range(3)] for i in range(3)]))
# degrees
dA=2*16*60+6*8*60+6*4*60+5*2*60+5*60
dB=109*(2*128+6*64+2*8+5*8+6*32+5*16+5*4+5*2+5)
tot=dA+dB+13*3+5*3+18+61
print("deg A",dA,"deg B",dB,"total",tot,"log2 Pr", math.log2(tot)-128)
print("PJ degree", 2*(1+2+3+4+6+7+8)-1, "lambda degree", 2*(0+1+2+3+4)+3*5)
tri=2689786
print("tri log2", math.log2(tri)-math.log2(2**128-1), " Kx union", math.log2(tri+160)+16-128)
print("lower", math.log2(17-2**-100)-128)
terms={'K0':tot/2**128,'t15':2**-127.44*(1+2**-38),'ED':2**-99.9,'R':2**-99.4,'N+scalars':200/2**128}
s=sum(terms.values()); print("level-0 total log2", math.log2(s), "inherited share", (terms['ED']+terms['R'])/s)
s2=s-terms['K0']+tri/(2**128-1); print("with tri", math.log2(s2))
