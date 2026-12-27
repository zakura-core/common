# numbers.py -- arithmetic of t100-lvl0.md (exact rationals for the field terms; matching tails read from mbp_*.log)
from fractions import Fraction as Fr
from math import log2, comb
import re, random
Q=2**128
def l2(x): return log2(float(x)) if x>0 else float('-inf')
print("== audit of the inherited terms ==")
n0=2**17-37; n1=2**16-28; nun=n0+n1
print("unopened rows: level 0 %d, level 1 %d, total %d"%(n0,n1,nun))
print("Theorem R as stated: 2048(1+n_un)/(2^128-1) = 2^%.3f ; with 2062: 2^%.3f ; with degree a'_gen<=1142: 2^%.3f"%(l2(Fr(2048*(1+nun),Q-1)),l2(Fr(2062*(1+nun),Q-1)),l2(Fr(1142*(1+nun),Q-1))))
degED=6*4*61+5*2*61
print("E_D: degree in the 11 twisted points 6*244+5*122 = %d ; per row %d/2^128 ; union over %d level-0 rows 2^%.3f"%(degED,degED,n0,l2(Fr(degED*n0,Q))))
coll=Fr(13*2**17,Q)+Fr(comb(13,2),Q)
print("     collisions of the 13 untwisted challenge values with the 2^17 row points or each other: 2^%.3f ; E_D total 2^%.3f"%(l2(coll),l2(Fr(degED*n0,Q)+coll)))
print("     all 24 points as variables: degree 61*119 = %d ; union 2^%.3f"%(61*119,l2(Fr(61*119*n0,Q))))
print("(K_x): (2689786+160)/(2^128-1) = 2^%.3f per row ; over 2^16 rows 2^%.3f ; over the level-0 rows 2^%.3f"%(l2(Fr(2689946,Q-1)),l2(Fr(2689946*2**16,Q-1)),l2(Fr(2689946*n0,Q-1))))
print("(B_x): 255*1003 = %d per row ; over 2^16 rows 2^%.3f"%(255*1003,l2(Fr(255*1003*2**16,Q))))
print("old level-0 total: 2^%.3f"%l2(Fr(116600,Q)+Fr(2)**Fr(-127)+Fr(degED*n0,Q)+coll+Fr(2048*(1+nun),Q-1)))
print("== new x-free challenge events (level 0) ==")
for name,kmax in (("P=2048 (K' = [0,16)u[20,110), max block index 109)",109),("P>=2560 (K' = [0,106), max block index 105)",105)):
    A=60*119; B7=kmax*(2*16+2*8+3*4); C=39; D2=15; D3=18; Nn=14; G=2
    tot=A+B7+C+D2+D3+Nn+G
    print("%s: (A) %d + (B7) %d + (C) %d + (D2) %d + (D3) %d + (N) %d + (G5, g') %d = %d ; /2^128 = 2^%.3f"%(name,A,B7,C,D2,D3,Nn,G,tot,l2(Fr(tot,Q-1))))
print("for comparison, (B) with all 41 block slices: 109*1003 = %d -> 2^%.3f"%(109*1003,l2(Fr(109*1003,Q))))
print("== per-row terms ==")
k=1150+13+16
def Qj(j,n,kk=k+13): return Fr(n*comb(kk,j),(Q-1)**j)
for j in (1,2,3): print("Q_%d (level 0, k+13=%d): 2^%.2f"%(j,k+13,l2(Qj(j,n0))))
print("pencil route (section 6.4): 13*n0/2^128 = 2^%.3f ; n0/2^128 = 2^%.3f ; 13*n_un/2^128 = 2^%.3f"%(l2(Fr(13*n0,Q)),l2(Fr(n0,Q)),l2(Fr(13*nun,Q))))
def tails(fn):
    d={0:Fr(1)}
    for line in open(fn):
        m=re.match(r"P=\d+ t=\s*(\d+)\s+bound=([0-9.e+-]+)",line)
        if m: d[int(m.group(1))]=Fr(float(m.group(2)))
    return d
bias=1+Fr(1,2**38)
PED=Fr(degED*n0,Q)+coll
print("== level-0 bad event (some unopened level-0 row with d_x <= 1) ==")
for P,kmax in ((2048,109),(2560,105),(3072,105),(4096,105)):
    p=tails("mbp_%d.log"%P)
    def pt(t):
        if t<=0: return Fr(1)
        if t in p: return p[t]
        return p[max(u for u in p if u<=t)]      # monotone: use the nearest smaller t available (upper bound)
    ch=Fr(60*119+kmax*60+39+15+18+14+2,Q-1)
    main=sum(pt(14-j)*Qj(j,n0) for j in range(1,15))
    ed=PED*pt(11)+sum(pt(11-j)*Qj(j,n0) for j in range(1,12))
    tot=ch+bias*(pt(14)+main+ed)
    print("P=%d: challenge 2^%.2f | p_14 2^%.2f | sum_j p_(14-j) Q_j 2^%.2f | E_D branch 2^%.2f (p_11 2^%.2f) | TOTAL 2^%.3f"%(P,l2(ch),l2(pt(14)),l2(main),l2(ed),l2(pt(11)),l2(tot)))
    print("        same without any bound on E_D (Pr[E_D] := 1): 2^%.3f ;  matching tails used: p_1 2^%.2f p_13 2^%.2f"%(l2(ch+bias*(pt(14)+main+pt(11)+sum(pt(11-j)*Qj(j,n0) for j in range(1,12)))),l2(pt(1)),l2(pt(13))))
# (D3) nonzero at random points, own GF(2^128) arithmetic (x^128+x^7+x^2+x+1)
def gmul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>128: a^=(1<<128)|0x87
    return r
def ginv(a):
    r=1; s=a
    for _ in range(127): s=gmul(s,s); r=gmul(r,s)
    return r
n1c=gmul(2,2^1); inv_n1=ginv(n1c)
def X2(z): return gmul(gmul(z,z^1),inv_n1)
def det3(M):
    return (gmul(M[0][0],gmul(M[1][1],M[2][2])^gmul(M[1][2],M[2][1]))^gmul(M[0][1],gmul(M[1][0],M[2][2])^gmul(M[1][2],M[2][0]))^gmul(M[0][2],gmul(M[1][0],M[2][1])^gmul(M[1][1],M[2][0])))
random.seed(5); nzd=0; nzk=0
for trial in range(20):
    x5=random.getrandbits(128); x6=random.getrandbits(128); cols=[]; cols2=[]
    for s in range(3):
        z=random.getrandbits(128); B=gmul(z^1,z^1); A=z^gmul(gmul(x5,x5^1),B); r6=X2(z); D=x6^gmul(x6^1,r6)
        cols.append((gmul(A,D),gmul(B,D),gmul(1^r6,A))); cols2.append((gmul(z,D),gmul(B,D),gmul(1^r6,A)))
    M=[[cols[s][i] for s in range(3)] for i in range(3)]; M2=[[cols2[s][i] for s in range(3)] for i in range(3)]
    nzd+= det3(M)!=0; nzk+= det3(M2)!=0
    assert det3(M)==det3(M2)
print("(D3): det[A D; B D; (1+rho6) A] nonzero at %d of 20 random points; equals det[rho D; B D; (1+rho6) A] (rows c0_5, c1_5, c1_6) at all 20: nonzero %d"%(nzd,nzk))
# (D2): rho_s B_s' + rho_s' B_s = (z+z')(1+zz')
ok=0
for trial in range(50):
    z=random.getrandbits(128); w=random.getrandbits(128)
    ok+= (gmul(z,gmul(w^1,w^1))^gmul(w,gmul(z^1,z^1))) == gmul(z^w,1^gmul(z,w))
print("(D2) identity z(1+z')^2 + z'(1+z)^2 = (z+z')(1+zz'): %d of 50"%ok)
