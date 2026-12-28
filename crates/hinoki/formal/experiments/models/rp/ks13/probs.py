from fractions import Fraction as Fr
from math import comb, log2
N=8192
def atleast(n,m,k0): return sum(Fr(comb(m,k)*comb(N-m,n-k),comb(N,n)) for k in range(k0,min(n,m)+1))
A=atleast(58,256,56); B=atleast(33,32,16)
print("Pr[>=56 of 58 level-0 positions below 256] = 2^%.2f"%log2(A)); print("Pr[>=16 of 33 level-1 positions below 32] = 2^%.2f"%log2(B)); print("product 2^%.2f"%log2(A*B))
p1=Fr(comb(N-16,33-16),comb(N,33)); p0=atleast(58,128,56)
print("Pr[level-1 set contains [16,32)] = 2^%.2f; Pr[>=56 of 58 below 128] = 2^%.2f; product 2^%.2f"%(log2(p1),log2(p0),log2(p1*p0)))
for name,c in [("Theorem KS13",13+3318+15+12045+44+1343+13),("with the word-level check",13+3318+15+44+1343+13),("unsubstituted (A_80)",13+8453+15+12045+44+1343+13)]:
    print(name,c,"rho_F = 2^%.3f"%(log2(Fr(c,2**128-1))))
print("c_W =",7*511+10*255+10*128+10*65+53*3+2*1022+2*510+3*255, " D_A =",79*(2*16+5*8+5*4+5*2+5),79*(2+5+20+10+5))
