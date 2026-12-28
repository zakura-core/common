from math import comb, log2, factorial
from fractions import Fraction as Fr
L=lambda x: log2(x.numerator)-log2(x.denominator)
rho=Fr(1,2**128-1)
# (1) rank-statement corollaries
for name,c,p in [("30916",28769+1437+13,311.8),("34525",27089+1437+13,311.8),("51931",18929+1437+13,311.8),("62280",14069+1437+13,311.8),
                 ("69332",41793+1953+13,310),("100656",27093+1953+13,310),("114581",20553+1953+13,310),("3692 (H51)",7469+132780,319),("3692 KS13 (W51)",13+3318+15+12045+44+1343+13,319)]:
    print(f"RS {name}: c={c} log2 bound = {L(c*rho+Fr(1,2**int(p))*(1+Fr(1,2**36))):.4f}")
# c_P re-derivation: 13 + deg(A) unsubstituted + 60(kb+kappa-1) + 74
for kb,kap,dA,nm in [(270,84,62*121,"30916"),(242,84,62*121,"34525"),(106,84,62*121,"51931"),(25,84,62*121,"62280"),(482,86,63*122,"69332"),(237,86,63*122,"100656"),(128,86,63*122,"114581")]:
    print(f"c_P {nm}: 13+{dA}+60*({kb}+{kap}-1)+74 = {13+dA+60*(kb+kap-1)+74}")
print("deg(A) 2^16 unsubstituted 62*(2*16+6*8+6*4+6*2+5) =",62*(2*16+6*8+6*4+6*2+5),"; 2^17: 63*(32+48+24+12+6) =",63*(32+48+24+12+6),"; 2^13: 79*(32+40+20+10+5) =",79*107)
# (2) hybrid tier-1
for nm,c,rows,kk in [("worst circuit 69332",41793,524250,1982),("30916",28769,262106,1466),("114581",20553,524250,1982)]:
    Q=lambda n: min(Fr(1),rows*comb(kk,n)*rho**n)
    print(f"HYB {nm}: c_P rho = 2^{L(c*rho):.3f}; E_0 bound (k=1) = 2^{L(c*rho+(1+Fr(1,2**36))*Fr(1,2**310)+Q(11)):.3f}; k=10: 2^{L(c*rho+Fr(1,2**309)+Q(2)):.3f}; k=11: 2^{L(c*rho+Fr(1,2**309)+Q(1)):.3f}; Q1=2^{L(Q(1)):.2f} Q2=2^{L(Q(2)):.2f}")
cK=7+79*107+18+9; Q=lambda n: min(Fr(1),8192*comb(1422,n)*rho**n)
print(f"HYB 3692: c_K={cK} c_K rho=2^{L(cK*rho):.3f}; E_0 (k=1): 2^{L(cK*rho+(1+Fr(1,2**41))*Fr(1,2**319)+Q(9)):.3f}; k=8: 2^{L(cK*rho+Fr(1,2**319)+Q(2)):.3f}; k=9: 2^{L(cK*rho+Fr(1,2**319)+Q(1)):.3f}")
# p_1^KS exact (h=0, all words): sum_{i,j} C(112,i)C(232,j)C(1792-16i,tau-16i) min(1,(tau/1778)^(16j)), tau=i+j-1>=max(16i,1)
tot=Fr(0)
for i in range(0,113):
    for j in range(0,233):
        tau=i+j-1
        if tau<max(16*i,1) or tau>1792: continue
        q=min(Fr(1),Fr(tau,1778)**(16*j))
        tot+=comb(112,i)*comb(232,j)*comb(1792-16*i,tau-16*i)*q
print(f"p_1^KS exact rational: log2 = {L(tot):.6f}; lead C(232,2)*1792/1778^32: {L(Fr(comb(232,2)*1792,1778**32)):.6f}")
# (3) ks13 position probabilities
def hyp_tail(Ntot,K,n,kmin): return sum(Fr(comb(K,k)*comb(Ntot-K,n-k),comb(Ntot,n)) for k in range(kmin,min(n,K)+1))
a=hyp_tail(8192,256,58,56); b=hyp_tail(8192,32,33,16)
print(f"KS13: Pr[>=56 of 58 lvl-0 below 256]=2^{L(a):.2f}; Pr[>=16 of 33 lvl-1 below 32]=2^{L(b):.2f}; product 2^{L(a*b):.2f}")
a=hyp_tail(8192,128,58,56); print(f"KS13: Pr[>=56 of 58 below 128]=2^{L(a):.2f}")
for c in (9,10,11,12): print(f"   Pr[all 58 lvl-0 below 2^{c}] = 2^{L(hyp_tail(8192,2**c,58,58)):.2f}  (reviewer grid: W51 certified there)")
for b_ in (6,8,10,12): print(f"   Pr[all 33 lvl-1 below 2^{b_}] = 2^{L(hyp_tail(8192,2**b_,33,33)):.2f}")
# sampler factor
import math
print("sampler: 114688*1778/2^64 -> log2 =",math.log2(114688*1778/2**64), "; 3712*1778/2^64:",math.log2(3712*1778/2**64))
# (4) leak shapes at N=2^13 under P_80: probability of a FIXED configuration (J,T) and union over configurations
def lane_prob(m,t): 
    p=Fr(1)
    for c in range(m): p*=Fr(max(t-c,0),1778-c)
    return p
# TB(b,b+1): b whole blocks on b+1 pads with distinct residues mod 128: lanes equal to a pad residue have t=b, others t=b+1
for b in (7,8):
    c=b+1; p=lane_prob(b,b)**c*lane_prob(b,c)**(128-c); cnt=comb(29,b)*comb(1792,c)
    print(f"TB({b},{c}) fixed config 2^{L(p):.1f}; union over C(29,{b})*C(1792,{c}) <= 2^{L(p*cnt):.1f}")
# W(52,7): 7 words in each of 7 level-1 lane groups (distinct blocks per group) + 3 words in the 8th group, onto 7 pads whose residues lie in the 8th group, distinct level-0 lanes
p=lane_prob(7,7)**(16*7)*lane_prob(3,6)**7*lane_prob(3,7)**9
cnt=8*comb(29,7)**7*comb(29,3)*comb(1792,7)
print(f"W(52,7) fixed config 2^{L(p):.1f}; crude union (8*C(29,7)^7*C(29,3)*C(1792,7)) <= 2^{L(p*cnt):.1f}")
