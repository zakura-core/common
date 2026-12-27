from fractions import Fraction as Fr
from math import comb, log2
def l2(x): 
    x=Fr(x); return log2(x.numerator)-log2(x.denominator) if x.numerator.bit_length()<1000 and x.denominator.bit_length()<1000 else (x.numerator.bit_length()-x.denominator.bit_length()+log2(x.numerator>>(x.numerator.bit_length()-60))-log2(x.denominator>>(x.denominator.bit_length()-60)))
rho=Fr(1,2**128-1)
print("dead-word leading terms:")
print(" cv-rank d=1,7:", l2(comb(1936,1)*Fr(966,3048)**16), l2(comb(1936,7)*Fr(966,3048)**112))
print(" S1F 672 words:", l2(672*Fr(966,3048)**16), " 2^17 688 words s=975:", l2(688*Fr(975,3048)**16))
print(" floor reserve 1024, 672 words Bonferroni:", l2(672*Fr(1,3)**16-comb(672,2)*Fr(1,3)**32))
print(" 2^13: 232*(1236/3048)^16:", l2(232*Fr(1236,3048)**16), " (W) 232*(1270/3048)^16:", l2(232*Fr(1270,3048)**16))
print(" B=896 d=7:", l2(comb(8*896,7)*Fr(975,3048)**112))
print("NEG prob:", l2(1-(1-Fr(508,3048)**16)**7))
# position events
def sub(N,Q,k): return Fr(comb(N-k,Q-k),comb(N,Q))
print("NEG positions: L0>[0,32) at 2^13:", l2(sub(8192,58,32)), " L1>[32,64):", l2(sub(8192,33,32)))
# constants
for name,c in [("CS 184642",184642),("d7 187300",187300)]: print(name, l2(c*rho))
cU={30916:28263,34525:26583,51931:18423,62280:13563,69332:41731,100656:27031,114581:20491}
for k,v in cU.items():
    print("c_U",k,v,"log2",round(l2(v*rho),3), " with p_fix:", round(l2(v*rho+Fr(2)**0*0)+0,3))
# recompute c_U from formulas
def cU_f(n17,kb):
    nu,nu7,s=(64,58,[6,6,6,6]) if n17 else (63,58,[6,6,6,5])
    A=(nu-1)*(2+s[0]+4*s[1]+2*s[2]+s[3]); A7=(nu7-1)*(2+s[0]+4*s[1]+2*s[2]); kap=(86 if n17 else 84)
    B7=60*(kb+kap-1); n=1954 if n17 else 1438
    cE=13+A+B7+39+15+18+2
    return A,A7,B7,cE,cE+A7+(n-1)+13
for d,(n17,kb) in {30916:(0,270),34525:(0,242),51931:(0,106),62280:(0,25),69332:(1,482),100656:(1,237),114581:(1,128)}.items():
    print(d,cU_f(n17,kb))
# layouts
for N,data in [(2**13,3692),(2**16,30916),(2**16,34525),(2**16,51931),(2**16,62280),(2**17,69332),(2**17,100656),(2**17,114581)]:
    start=N-data; fb=start-start%128; kb=fb//128; NB=N//128
    print(N,data,"start",start,"first_block",fb,"kb",kb,"Z",kb-24,"B",NB-kb)
# L4 prob: exists p<8 opened and q=0 opened, or p in 8..15 and q=1
def L4(R0,Q0,R1,Q1):
    a=1-Fr(comb(R0-8,Q0),comb(R0,Q0))  # some p<8
    b=Fr(Q1,R1)
    # union of two events (A0&q0),(A1&q1): inclusion-exclusion with exact joint
    pA=a; pq=Fr(Q1,R1); pqq=Fr(Q1*(Q1-1),R1*(R1-1))
    pAA=1-2*Fr(comb(R0-8,Q0),comb(R0,Q0))+Fr(comb(R0-16,Q0),comb(R0,Q0))
    return 2*pA*pq-pAA*pqq
print("L4:", l2(L4(2**13,58,2**13,33)), l2(L4(2**18,38,2**17,28)), l2(L4(2**19,38,2**18,28)))
# Rule P leading: C(W,2)*SP/CAND^32
for W in (232,7168): print("P lead W",W, l2(comb(W,2)*1792*Fr(1,1778)**32), l2(comb(W,2)*2048*Fr(1,2032)**32))
print("P16 bounds:", [round(l2((c+1437+13)*rho),3) for c in (28769,27089,18929,14069)])
print("geoms R bounds:", {k:round(l2(v*rho),3) for k,v in cU.items()})
print("2^13 Thm13 const:", l2((7469+132780)*rho), l2((7469+2*132780)*rho))
print("SZ D:", [round(l2((D+1)*rho),3) for D in (216676,1828066,3678448)])
