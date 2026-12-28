#!/usr/bin/env python3
"""Consolidation check for rankcheck.md: every number quoted there, recomputed.
Exact rationals where stated; the M13 Hall sum is a float log-sum (leading term exact).
Also a small exact-rational test of Lemma LOOP (joint law of retry count and release, with cap)."""
from fractions import Fraction as Fr
from math import comb, log2, lgamma, log, exp
import random

def lg(x):
    x = Fr(x)
    return log2(x.numerator) - log2(x.denominator)

rho = Fr(1, 2**128 - 1)
print("== eps_pre = n_P * 2^-260.99 and 16 * eps_pre")
for nP in (29, 129, 139, 4096):
    e = log2(nP) - 260.99
    print(f"  n_P={nP:5d}: eps_pre=2^{e:.2f}   16*eps_pre=2^{e+4:.2f}")

print("== residual constants")
for c in (4733, 4746):
    print(f"  {c} rho = 2^{lg(c*rho):.4f}")
g0 = Fr(31, 2**128)
print(f"  31/2^128 = 2^{lg(g0):.3f}   15/2^128 = 2^{lg(Fr(15,2**128)):.3f}")
eps_pre_w = Fr(29) / Fr(2)**260 / Fr(1986, 1000)   # 2^-260.99 < 2^-260/1.986 (2^0.99=1.9862): upper bound
delta = 4746*rho + g0 + eps_pre_w
print(f"  wallet per-attempt delta_F <= eps_pre + 4746 rho + 31/2^128 = 2^{lg(delta):.4f}")
print(f"  capped, R=16: 16*delta = 2^{lg(16*delta):.4f}")
print(f"  without the G0 term: 16*(eps_pre+4746 rho) = 2^{lg(16*(4746*rho+eps_pre_w)):.4f}")

print("== Lemma PASS product")
p = Fr(1)
for i in range(58): p *= 1 - Fr(511, 8192 - i)
for i in range(33): p *= 1 - Fr(441, 8192 - i)
p_pass = p * (1 - 12045*rho) - 13*rho
print(f"  Pr[RC13 passes] >= 2^{lg(p_pass):.4f}")
# nonzero tests on the 9 leading batching scalars (fold challenges are already tested by RC13 step 0)
p_good = p_pass - Fr(31, 2**128)
print(f"  with the G0 nonzero tests: >= 2^{lg(p_good):.4f}")
print(f"  uncapped: delta/p = 2^{lg(delta/p_good):.4f}")
print(f"  proved Pr[all 16 attempts fail] <= (1-p)^16 = {float((1-p_good)**16):.4f}  (no proved liveness)")
print(f"  if the pass rate were >= 1/2: Pr[CAP] <= 2^-16; 7000 passes of 7000 has probability <= 2^-7000 then")

print("== M13 Hall bound (stock law), float log-sum")
def lcomb(n, k):
    if k < 0 or k > n: return None
    return lgamma(n+1) - lgamma(k+1) - lgamma(n-k+1)
terms = []
for i in range(0, 113):
    for j in range(0, 233):
        tau = i + j - 1
        if i + j == 0 or tau < 0: continue
        if 16*i > tau: continue
        if 2*tau - 16*i > 16*j: continue
        a = lcomb(112, i); b = lcomb(232, j); c = lcomb(1792 - 16*i, tau - 16*i)
        if a is None or b is None or c is None: continue
        r = (1270 + tau) / 3048
        terms.append(a + b + c + 16*j*min(0.0, log(r)))
m = max(terms); s = m + log(sum(exp(t - m) for t in terms))
print(f"  sum = 2^{s/log(2):.3f}  ({len(terms)} terms)")
lead = 232 * Fr(1270, 3048)**16
print(f"  leading term 232*(1270/3048)^16 = 2^{lg(lead):.4f}")
print(f"  Monte-Carlo figures quoted: 184/1e6 = 2^{log2(184/1e6):.2f}, 211/1e6 = 2^{log2(211/1e6):.2f}")

print("== c_U rho, seven large circuits (Theorem U constants), and 16x")
for n, c in ((30916, 28263), (34525, 26583), (51931, 18423), (62280, 13563), (69332, 41731), (100656, 27031), (114581, 20491)):
    print(f"  data {n:6d}: c_U rho = 2^{lg(c*rho):.4f}   16x = 2^{lg(16*c*rho):.4f}")

print("== exact check, retry and cap")
for e in (17.12, 16.87):
    print(f"  Pr[not (CV)] <= 2^-{e}: Pr[CAP at R=16] <= 2^-{16*e:.1f}")

print("== F2 at 2,048 pads")
pairs = comb(232, 2) - 8*comb(29, 2)
print(f"  pairs {pairs}; E = pairs*1536/2032^32 = 2^{lg(Fr(pairs*1536, 2032**32)):.2f}")

print("== failing position families (honest probability, N = 2^13, 58 level-0 positions)")
def hyper_tail(N, K, n, kmin):
    return sum(Fr(comb(K, k)*comb(N-K, n-k), comb(N, n)) for k in range(kmin, n+1))
print(f"  >=56 of 58 below 256: 2^{lg(hyper_tail(8192,256,58,56)):.2f}")
print(f"  >=54 of 58 below 64 : 2^{lg(hyper_tail(8192,64,58,54)):.2f}")

print("== RC13 memory (bytes)")
print("  echelon 102 x 140 x 16 =", 102*140*16, "; worst 102 x 203 x 16 =", 102*203*16, "; B1 =", 33*53*16)

print("== Lemma LOOP, exact rationals: SD((T,z) or CAP) <= min(R, 1/max(p,p')) * delta_F")
random.seed(20261228)
viol = 0; worst = Fr(0); cases = 0
for _ in range(3000):
    n = random.randint(2, 6)
    def law():
        w = [random.randint(0, 9) for _ in range(n)]
        if sum(w) == 0: w[0] = 1
        return [Fr(x, sum(w)) for x in w]
    mu, nu = law(), law()
    if random.random() < 0.3:
        nu = list(mu); k = random.randrange(n); l = random.randrange(n)
        e = min(nu[k], Fr(1, random.randint(50, 500))); nu[k] -= e; nu[l] += e
    G = [random.random() < 0.6 for _ in range(n)]
    pm = sum(m for m, g in zip(mu, G) if g); pn = sum(m for m, g in zip(nu, G) if g)
    dF = (sum(abs(a - b) for a, b, g in zip(mu, nu, G) if g) + abs(pm - pn)) / 2
    for R in (1, 2, 3, 5, 16):
        sd = Fr(0)
        for k in range(R):
            for a, b, g in zip(mu, nu, G):
                if g: sd += abs((1-pm)**k * a - (1-pn)**k * b)
        sd += abs((1-pm)**R - (1-pn)**R)
        sd /= 2
        mx = max(pm, pn)
        bound = min(Fr(R), 1/mx if mx > 0 else Fr(R)) * dF
        cases += 1
        if sd > bound: viol += 1
        if bound > 0: worst = max(worst, sd/bound)
print(f"  cases {cases}, violations {viol}, max SD/bound = {float(worst):.6f}")
