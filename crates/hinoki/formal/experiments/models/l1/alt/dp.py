# Joint bound: E[ tau_f(max(1, 7-N)) ] with N <= 1 + a + c + 2 c'  (notes l1-alt.md section 5)
#  a  = # steps where the new position opens a new octet that is Bad      (cond. prob <= 32*8/M_j)
#  c  = # steps landing in an already occupied Good octet                  (cond. prob <= 7 (j-1)/M_j)
#  c' = # steps landing in an already occupied Bad octet                   (cond. prob <= 7 a/M_j)
from fractions import Fraction as Fr
import math
tau_f={1:6.7788e-3,2:2.2926e-5,3:5.1626e-8,4:8.7090e-11,5:1.1740e-13,6:1.3176e-16}   # mb_fixed.log, fixed K1, 91 mixed blocks
tau_all={1:1.7634e-2,2:1.5507e-4,3:9.0897e-07,4:3.9962e-09,5:1.4059e-11,6:4.1240e-14,7:1.0379e-16}
def run(tau,roots=32,label=""):
    # state: (n, a) with n = min(N,7) (1..7), a = min(#Bad octets, 6)
    V={(n,a):Fr(tau[max(1,7-n)]).limit_denominator(10**40) for n in range(1,8) for a in range(0,7)}
    for j in range(37,0,-1):
        M=2**17-(j-1); pA=Fr(roots*8,M); pC=Fr(7*(j-1),M)
        W={}
        for n in range(1,8):
            for a in range(0,7):
                pC2=Fr(7*a,M)
                up=lambda dn,da: V[(min(7,n+dn),min(6,a+da))]
                W[(n,a)]=pA*up(1,1)+pC*up(1,0)+pC2*up(2,0)+(1-pA-pC-pC2)*V[(n,a)]
        V=W
    return float(V[(1,0)])
def dist(roots=32):
    # tail Pr[N >= n] bound (same domination), for reporting
    out=[]
    for thr in range(1,8):
        V={(n,a):Fr(1 if n>=thr else 0) for n in range(1,8) for a in range(0,7)}
        for j in range(37,0,-1):
            M=2**17-(j-1); pA=Fr(roots*8,M); pC=Fr(7*(j-1),M); W={}
            for n in range(1,8):
                for a in range(0,7):
                    pC2=Fr(7*a,M); up=lambda dn,da: V[(min(7,n+dn),min(6,a+da))]
                    W[(n,a)]=pA*up(1,1)+pC*up(1,0)+pC2*up(2,0)+(1-pA-pC-pC2)*V[(n,a)]
            V=W
        out.append(float(V[(1,0)]))
    return out
d=dist(); print("Pr[N>=n] bounds, n=1..7:"," ".join("2^%.2f"%math.log2(x) for x in d))
d0=dist(0); print("  (with no spurious Bad octets, roots=0):"," ".join("2^%.2f"%math.log2(x) if x>0 else "0" for x in d0))
bias=1+2**-38
ef=run(tau_f)*bias; ea=run(tau_all)*bias
print("E[tau_f(max(1,7-N))]   = %.4e = 2^%.2f"%(ef,math.log2(ef)))
print("E[tau_all(max(1,7-N))] = %.4e = 2^%.2f"%(ea,math.log2(ea)))
other=tau_all[7]*bias + 2**-90.6 + 255765*2**16/2**128 + 7140/2**128 + 2**-111.1 + 2**-99.4 + 14/2**128
print("other terms: tau_all(7)+K_x+CH+Delta_A+K0+R+N = %.4e = 2^%.2f"%(other,math.log2(other)))
tot=ef+other; print("TOTAL (Theorem L1)            = %.4e = 2^%.2f"%(tot,math.log2(tot)))
tot2=ea+other; print("TOTAL with all-K1 tails only  = %.4e = 2^%.2f"%(tot2,math.log2(tot2)))
# conditional: if no Bad octet ever occurred (hypothesis NB), roots=0
e0=run(tau_f,0)*bias; print("conditional on 'no Bad octets' (not proved): E = 2^%.2f, total 2^%.2f"%(math.log2(e0),math.log2(e0+other)))
for r in (1,4,8,16):
    e=run(tau_f,r)*bias; print("  sensitivity: %2d extra roots per step: total 2^%.2f"%(r,math.log2(e+other)))
# alias lower bounds (exact hypergeometric): n of the 37 positions in octet 0 (positions 0..7)
from math import comb
T=comb(2**17,37)
for n in range(1,8):
    p=Fr(comb(8,n)*comb(2**17-8,37-n),T); print("Pr[n_0 = %d] = 2^%.2f   (d_x^U <= %d for row 0 when unopened)"%(n,math.log2(float(p)),7-n))
p56=Fr((comb(8,5)*comb(2**17-8,32)+comb(8,6)*comb(2**17-8,31)),T)
print("Pr[n_0 in {5,6}] = 2^%.2f ; rows 0 and 1 (union, minus intersection<=square) ~ 2^%.2f"%(math.log2(float(p56)),math.log2(2*float(p56))))
