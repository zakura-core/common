from fractions import Fraction as Fr
from math import comb, log2
def L(x): 
    x=Fr(x); return log2(x.numerator)-log2(x.denominator)
F=2**128; rho=Fr(1,F-1)
# matching tails (upper bounds): mbp_2048.log values, rounded up
pl={1:-5.82,2:-12.65,3:-20.06,4:-27.89,5:-36.04,6:-44.46,7:-53.09,8:-61.92,9:-70.91,10:-80.05,11:-89.32,12:-98.70,13:-108.19,14:-117.7784}
def p(t,tab=pl):
    if t<=0: return Fr(1)
    return Fr(2)**0 * Fr(int(2**(tab[t]+300)*2**20)+1, 2**320) if t in tab else p(t-1,tab)
def L0(cP,n,k,pED,D=2,tab=pl,bias=Fr(1,2**37)):
    Q=lambda j: n*comb(k,j)*rho**j
    a=16-D; b=13-D
    s=p(a,tab)+sum(p(a-j,tab)*Q(j) for j in range(1,a+1))+pED*p(b,tab)+sum(p(b-j,tab)*Q(j) for j in range(1,b+1))
    return cP*rho+(1+bias)*s
pED=Fr(131035*2074+13*2**17+78,F)
print("Pr[E_D] log2",L(pED))
print("c_P term",L(13768*rho), " Q1",L(131035*1192*rho))
for D in (1,2,3,4):
    print("L0+ d>=%d:"%D, L(L0(13768,131035,1192,pED,D)))
print("L0+ d>=2 without E_D bound:",L(L0(13768,131035,1192,Fr(1),2)))
# pairs
npair=comb(131035,2)
pEDp=Fr(npair*2074,F)+Fr(13*2**17+78,F)
print("pairs:",npair,"E_D pair",L(pEDp),"Q'_1",L(npair*1192*rho))
print("PR total",L(L0(13768,npair,1192,pEDp,2)))
print("PR u L0+ (shared first-order):",L(13768*rho+(1+Fr(1,2**37))*(p(14)) + (L0(13768,npair,1192,pEDp,2)-13768*rho-(1+Fr(1,2**37))*p(14)) + (L0(13768,131035,1192,pED,2)-13768*rho-(1+Fr(1,2**37))*p(14))))
# Lemma KP
terms=[Fr(1,F**16)]+[ (k*rho)**(16//k)*Fr(1,F**(k-1)) for k in range(1,17)]
E=sum(terms); print("KP E|F|^-rho <=",L(E)," delta_0 <=",L(comb(2**17,2)*E)," Pr[rho<=1] per pair",L((2*rho)**8), " union",L(comb(2**17,2)*(2*rho)**8))
# leaf terms
print("salt1 per query",L(Fr(65508,2**256)),"const",L(Fr(comb(65508,2),2**256)),"28*65508",L(Fr(28*65508,2**256)))
print("pos-free L0 per query",L(Fr(131035,2**256)),"pair const (if needed)",L(Fr(comb(131035,2),2**256)))
print("salted full per query",L(Fr(196608,2**256)),"const",L(Fr(comb(196608,2),2**256)), " (65508+131072 split trees:",L(Fr(comb(65536,2)+comb(131072,2),2**256)),")")
for q in (64,100,128):
    Q=2**q; ns=6; ng=64; nf=2**20
    prg=Fr(ns*Q,2**256); fs=Fr(Q,2**256)*(1+Fr(1,2**760))+Fr(17*Q+(1+ng)*Q+nf*(Q+1),2**256)
    s1=Fr((Q+28)*65508+comb(65508,2),2**256); l0=Fr(Q+37,2**256)
    dh=prg+fs+s1+l0
    prgs=Fr((ns+1)*Q,2**256); fss=Fr(Q,2**256)+Fr(17*Q+(1+ng)*Q+nf*(Q+1),2**256); conv=Fr(2**17*Q+(2**17-1)*Q+Q+2,2**256)
    drel=dh+prgs+fss+conv
    l0pf=Fr((Q+37)*131035,2**256)+comb(2**17,2)*E
    print("Q=2^%d: Delta_h hash %.2f  Delta_rel %.2f  salted leaf terms %.2f | pos-free variant Delta_h %.2f ; leaf-only hybrid pos-bound %.2f pos-free %.2f"%(q,L(dh),L(drel),L(Fr((Q+65)*196608+comb(196608,2),2**256)),L(dh-l0+l0pf),L(s1+l0),L(s1+l0pf)))
# real profile constants (hyb-scope)
print("real16: c_P 29250 ->",L(29250*rho)," 28770 ->",L(28770*rho), " Q1 real", L(262106*1466*rho))
print("bytes", 37*32, 38*32)
