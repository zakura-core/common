# Joint bound, refined accounting (notes l1-alt.md section 6):  N - 1 <= a_b + c + m_c
#  a_b = # new octets whose b(P) lies in the span of the EARLIER b's   (cond. prob <= 4*8/M_j, M_j = 2^17-(j-1))
#  c   = # positions landing in an already occupied octet               (cond. prob <= 7 (j-1)/M_j)
#  m_c = # level-1 positions y_i with c(y_i) in span(c(y_<i)) + B        (cond. prob <= 41/(2^16-27)), independent of Q0
from fractions import Fraction as Fr
from math import comb, log2
tau_f={1:6.7788e-3,2:2.2926e-5,3:5.1626e-8,4:8.7090e-11,5:1.1740e-13,6:1.3176e-16}
tau_all={1:1.7634e-2,2:1.5507e-4,3:9.0897e-07,4:3.9962e-09,5:1.4059e-11,6:4.1240e-14,7:1.0379e-16}
CAP=6
def q0dist(rootsA=4):
    # upper-bounding (dominating) distribution of min(a_b + c, 6): exact DP with the maximal conditional probabilities
    D=[Fr(0)]*(CAP+1); D[0]=Fr(1)
    for j in range(1,38):
        M=2**17-(j-1); p=Fr(rootsA*8,M)+Fr(7*(j-1),M)
        E=[Fr(0)]*(CAP+1)
        for n in range(CAP+1):
            E[min(CAP,n+1)]+=D[n]*p; E[n]+=D[n]*(1-p)
        D=E
    return D
def q1dist(roots=41):
    p=Fr(roots,2**16-27); D=[Fr(0)]*(CAP+1)
    for k in range(0,29):
        D[min(CAP,k)]+=comb(28,k)*p**k*(1-p)**(28-k)
    return D
def expect(tau,rootsA=4,roots1=41):
    A=q0dist(rootsA); B=q1dist(roots1); tot=Fr(0); tail=[Fr(0)]*(CAP+2)
    for i in range(CAP+1):
        for k in range(CAP+1):
            n=min(CAP,i+k); N=1+n
            tot+=A[i]*B[k]*Fr(tau[max(1,7-N)]).limit_denominator(10**40)
            for thr in range(CAP+1):
                if n>=thr: tail[thr]+=A[i]*B[k]
    return float(tot),[float(x) for x in tail[:CAP+1]]
bias=1+2**-38
ef,tail=expect(tau_f); ea,_=expect(tau_all)
print("Pr[N-1 >= k] bounds, k=0..6:"," ".join("2^%.2f"%log2(x) for x in tail))
A=q0dist(); B=q1dist()
print("  Q0 part Pr[a_b+c = k]:"," ".join("2^%.2f"%log2(float(x)) for x in A)); print("  Q1 part Pr[m_c = k]:"," ".join("2^%.2f"%log2(float(x)) for x in B))
print("E[tau_f(max(1,7-N))]   = %.4e = 2^%.3f"%(ef*bias,log2(ef*bias)))
print("E[tau_all(max(1,7-N))] = %.4e = 2^%.3f"%(ea*bias,log2(ea*bias)))
other=tau_all[7]*bias + 2**-90.6 + 255765*2**16/2**128 + 7140/2**128 + 2**-111.1 + 2**-99.4 + 14/2**128
print("other terms = %.4e = 2^%.2f"%(other,log2(other)))
print("TOTAL (Theorem L1) = %.4e = 2^%.3f"%(ef*bias+other,log2(ef*bias+other)))
print("TOTAL, all-K1 tails only = 2^%.3f"%log2(ea*bias+other))
# term table
for n in range(CAP+1):
    pn=sum(float(A[i]*B[k]) for i in range(CAP+1) for k in range(CAP+1) if min(CAP,i+k)==n)
    print("  N=%d%s: Pr<=2^%.2f  tau_f(%d)=2^%.2f  product 2^%.2f"%(1+n,"+" if n==CAP else "",log2(pn),max(1,6-n),log2(tau_f[max(1,6-n)]),log2(pn*tau_f[max(1,6-n)])))
e0,_=expect(tau_f,0,0); print("no spurious dependencies at all (a_b = m_c = 0; NOT proved): 2^%.2f"%log2(e0*bias+other))
