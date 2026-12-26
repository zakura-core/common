# Arithmetic behind k0.md (consolidation). Exact integers / fractions, logs by math.log2.
from math import log2
from fractions import Fraction as Fr
F = 2**128
# --- proof 1 (k0-alt): degrees of the excluded polynomials
A = 2*16*60 + 6*8*60 + 6*4*60 + 5*2*60 + 5*1*60          # Delta_A: 61x61, a<=60
B = 109*(2*128 + 6*64 + 2*8 + 5*8 + 6*32 + 5*16 + 5*4 + 5*2 + 5*1)   # M_B: blocks k<=109
C = 13*3; D2 = 5*3; D3 = 18
PJ = 2*(1+2+3+4+6+7+8) - 1
tot = A + B + C + D2 + D3 + PJ
print("alt: A", A, "B", B, "C", C, "D2", D2, "D3", D3, "PJ", PJ, "total", tot, "log2 Pr <=", log2(tot) - 128)
assert (A, B, PJ, tot) == (7140, 109327, 61, 116600)
# lambda-degree of the witness minor: two rows of degree f for f=0..4, three of degree 5
assert 2*(0+1+2+3+4) + 3*5 == 35
# counts of challenge slice vectors
assert 2+6+6+5+5 == 24 and 24 + 37 == 61 and 24 + 2 + 5+5+5 == 41 and 65 + 40 == 105
# nc row count
assert 2 + 2*37 + 37*16 + 2 + 28*8 + 256 == 1150 and 6+6+5+5+5+5+5 == 37
# --- proof 2 (k0-tri)
Dtri = 2689786
print("tri: log2 Pr <", log2(Dtri) - 128, "; with x0 != 0 conditioning", log2(Dtri) - log2(F-1))
print("tri K_x union over 2^16 level-1 rows:", log2((Dtri+160)*2**16) - 128)
# --- lower bound (C1..C4 of k0-lab, review R4)
lo = Fr(17, F) - Fr(2**28, F*F)       # generous allowance for pairwise intersections and side conditions
print("lower bound log2:", log2(lo))
# --- level-0 class-B bound, Recovery stand-in (row-condition Cor. 6.2 with (K0) proved)
t15 = 2**-127.44 * (1 + 2**-38)
ED = 2**-99.9; R = 2**-99.4
small = 20 / F                         # not-N (14 values), a zero batching scalar: a few multiples of 2^-128
K0 = tot / F
total = K0 + t15 + ED + R + small
print("level-0: K0 %.2f  t>=15 %.2f  E_D %.2f  R %.2f  total %.3f" % (log2(K0), log2(t15), log2(ED), log2(R), log2(total)))
print("level-0 with the tri bound instead:", log2(Dtri/F + t15 + ED + R + small))
print("share of inherited terms:", (ED + R)/total)
