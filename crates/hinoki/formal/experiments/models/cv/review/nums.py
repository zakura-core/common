# reviewer: recompute (1) the matching tail p_t of cv-rank section 4, (2) the degree D of cv-geoms Theorem SZ, (3) misc probabilities
from math import lgamma, log, log2, comb
from fractions import Fraction
def lC(n,k):
    if k<0 or k>n: return float('-inf')
    return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2)
def lse(a,b):
    if a==float('-inf'): return b
    if b==float('-inf'): return a
    m=max(a,b); return m+log2(2**(a-m)+2**(b-m))
def p_t(t, PW=129, MW=1936, RIGHT=2099, RES=966, CAND=3048):
    tot=float('-inf'); best=(float('-inf'),None)
    for i in range(0,PW+1):
        for j in range(0,MW+1):
            if i==0 and j==0: continue
            tau=i+j-t
            if tau<16*i or tau>RIGHT or tau<0: continue
            if 2*tau-16*i>16*j: continue
            pr=min(0.0,16*j*log2((RES+tau)/CAND)) if RES+tau<CAND else 0.0
            term=lC(PW,i)+lC(MW,j)+lC(RIGHT-16*i,tau-16*i)+pr
            if term>best[0]: best=(term,(i,j,tau))
            tot=lse(tot,term)
    return tot,best
for t in range(1,9):
    v,b=p_t(t); lead=Fraction(comb(1936,t))*Fraction(966,3048)**(16*t)
    print("t=%d log2 p_t=%.4f largest term %.4f at (i,j,tau)=%s ; exact lead C(1936,t)(966/3048)^(16t): %.4f"%(t,v,b[0],b[1],log2(lead.numerator)-log2(lead.denominator)))
# (2) degree bound of Theorem SZ: sum over rows of (d_i+1)
def D(logN,f,q0,q1,first=4,second=3):
    N=1<<logN; tot=0
    tot+=2*(N-1+1)                       # header binding rows
    for k,fk in enumerate(f):
        tot+=2*fk*(N//(1<<(k+1))-1+k+1)  # DEEP rows of fold k
        tot+=2*(N+22+1)                  # coefficient rows
    tot+=2*(N//16+3+1)                   # level-1 binding rows
    tot+=(N//128)*(7+1)                  # final words
    tot+=q0*16*(0+1)+q1*8*(4+1)
    return tot
for name,logN,f,q0,q1 in [("ks13",13,[5]*7,58,33),("N16",16,[6,6,6,5,5,5,5],38,28),("N17",17,[6,6,6,6,6,5,5],38,28)]:
    d=D(logN,f,q0,q1); print(name,"D<=",d,"log2(D/(2^128-1))=%.2f"%(log2(d)-128))
# (3) Boolean configurations under Fiat-Shamir
print("all seven folds Boolean (x_0=1 forced): log2 =", 6-7*128, "; with level-0 position 0 among 38 of 2^18: %.1f"%(6-7*128+log2(38/2**18)))
print("Pr[some level-0 position < 256] N=2^16:", 1-(1-256/2**18)**38, " ks13 (58 of 2^17):", 1-(1-256/2**17)**58)
