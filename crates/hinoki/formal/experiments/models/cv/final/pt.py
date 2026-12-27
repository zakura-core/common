# independent recomputation of the matching tail p_t and the CV-rank bound (final audit); log-domain doubles
from math import lgamma, log, log2, exp
from fractions import Fraction
def lc(n,k): return lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)
def p(t):
    terms=[]; 
    for i in range(0,130):
        for j in range(0,1937):
            if i==0 and j==0: continue
            tau=i+j-t
            if tau<16*i or tau>2099: continue
            if 2*tau-16*i>16*j: continue
            base=(966+tau)/3048
            lp=0.0 if base>=1 else 16*j*log(base)
            terms.append((lc(129,i)+lc(1936,j)+lc(2099-16*i,tau-16*i)+lp,(i,j,tau)))
    m=max(terms); s=sum(exp(x-m[0]) for x,_ in terms)
    return (m[0]+log(s))/log(2), m
from math import comb
for t in range(1,9):
    lp,m=p(t)
    dom=Fraction(comb(1936,t))*Fraction(966,3048)**(16*t)
    ldom=log2(dom.numerator)-log2(dom.denominator)
    ch=24305+2508+443*(352+t)+1437+13
    lch=log2(ch)-128
    tot=2**lch+ (1+2**-37.5)*2**lp
    print(t,'log2 p_t %.4f'%lp,'dominant',m[1],'%.4f'%(m[0]/log(2)),'exact dominant %.4f'%ldom,'const',ch,'%.3f'%lch,'log2 bound %.3f'%log2(tot))
for D in (216676,1828066,3678448): print(D,'%.2f'%(log2(D+1)-128))
# seven Boolean folds: x0 in {1} of 2^128-1, six others in {0,1} of 2^128
print('7 bool folds log2 %.1f'%(-(log2(2**128-1)) + 6*(1-128)))
