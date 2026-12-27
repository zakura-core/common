# leading terms of Theorem P (two words on one pad), dead-word shares, eps_pre
from fractions import Fraction as Fr
from math import comb, log2
def l2(x):
    x=Fr(x); L=lambda v:(v.bit_length()-60)+log2(v>>(v.bit_length()-60)) if v.bit_length()>1000 else log2(v)
    return L(x.numerator)-L(x.denominator)
for rw in (64,80):
    SP=3072-16*rw; CAND=SP-SP//128
    print(rw,[round(l2(comb(8*B,2)*SP*Fr(1,CAND)**32),4) for B in (29,242,896)])
print("dead 2^16:",l2(Fr(966,3048)**16)," 2^17:",l2(Fr(975,3048)**16), "share of p_fix:",2**(-17.1320+17.1211),2**(-16.8840+16.8711))
print("n_P 2^-260.99:",[round(log2(n)-260.99,2) for n in (29,129,139)])
