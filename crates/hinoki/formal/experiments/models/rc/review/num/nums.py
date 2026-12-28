from fractions import Fraction as Fr
from math import log2, comb, lgamma, log, exp
rho = Fr(1, 2**128-1)
L = lambda x: log2(x)
print("4733 rho", L(4733*rho), " 4746 rho", L(4746*rho), " 12045 rho", L(12045*rho))
# Lemma PASS
p = Fr(1)
for i in range(58): p *= 1 - Fr(511, 8192-i)
for i in range(33): p *= 1 - Fr(441, 8192-i)
print("PASS product", L(p), " with challenge terms", L(p*(1-12045*rho) - 13*rho))
# my own degree count for the alpha/beta degrees: alpha_p occurs in one row with entries X_{8k+l'} up to k=63,l'=7 => 511. beta_q in 7 rows deg<=63 => 441
print("deg alpha", 8*63+7, "deg beta total", 7*63)
# retry residual forms
for name, d in [("wallet RC13", 4733*rho)]:
    print(name, "delta", L(d), "delta/p_proved", L(d/p), "16*(delta)", L(16*d))
eps_pre = lambda nP: nP * 2**-260.99
for nP in (29,129,139,4096): print("eps_pre nP",nP, L(eps_pre(nP)), "x16", L(16*eps_pre(nP)))
# c_U rho
for c in (28263,26583,18423,13563,41731,27031,20491): print("c_U",c, round(L(c*rho),4))
# (D+1) rho given in notes: back out D
for e in (-110.275,-107.198,-106.189): print("D+1 ~", 2**(128+e))
# G0: 15/2^128
print("15/2^128", L(Fr(15,2**128)))
# M13 Hall bound (rc-cheap 4.2), own evaluation in exact rationals for leading terms and float log-sum for all
def lc(n,k): return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2) if 0<=k<=n else float('-inf')
tot = Fr(0); terms=[]
import math
acc=[]
for i in range(0,113):
    for j in range(0,233):
        tau=i+j-1
        if tau<0 or 16*i>tau or 2*tau-16*i>16*j: continue
        if tau-16*i > 1792-16*i: continue
        base=(1270+tau)/3048
        lp = lc(112,i)+lc(232,j)+lc(1792-16*i,tau-16*i)+min(0.0,16*j*log2(base))
        acc.append(lp)
m=max(acc); s=sum(2**(a-m) for a in acc); print("M13 Hall bound log2", m+log2(s), "terms", len(acc), "lead (0,1):", L(232*Fr(1270,3048)**16))
# position-event probabilities
def hyp_ge(N,K,n,k):  # P[at least k of n uniform distinct positions lie in a set of size K]
    return sum(Fr(comb(K,t)*comb(N-K,n-t), comb(N,n)) for t in range(k,min(n,K)+1))
print(">=56 of 58 below 256:", L(hyp_ge(8192,256,58,56)))
print(">=54 of 58 below 64:", L(hyp_ge(8192,64,58,54)))
# non-general positions prob at 2^13 (clearview L4) not recomputed here
# F2 probability
print("F2:", L(Fr(23548*1536, 2032**32)), " pairs", comb(232,2)-8*comb(29,2))
# liveness examples
print("Pr[CAP] R=16 if fail rate 2^-11.13:", 16*-11.13, " if 2^-12.1:", 16*-12.1)
