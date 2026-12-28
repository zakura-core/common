# Consolidation check: every number quoted in rulep.md, recomputed in exact rationals.
from fractions import Fraction as Fr
from math import comb, log2
rho = Fr(1, 2**128 - 1)
def lg(x):  # log2 of a positive Fraction, safe for tiny values
    n, d = x.numerator, x.denominator
    sh = max(0, d.bit_length() - n.bit_length() + 80)
    return log2((n << sh) // d) - sh
def lead(B):  # leading term of p_priv, rule P_80: C(8B,2)*1792/1778^32
    return Fr(comb(8*B, 2) * 1792, 1778**32)
rows = [("ks-auth",13,3692,29),("js2",16,30916,242),("orchard",16,34525,270),("sapling",16,51931,406),
        ("pay1",16,62280,487),("js5",17,69332,542),("pay2",17,100656,787),("ksv",17,114581,896)]
print("leading terms log2:")
for n,N,d,B in rows:
    assert B == -(-d // 128)
    print(f"  {n:8s} B={B:4d} {lg(lead(B)):.5f}")
# c_P = 13 + deg(A) + 60 (kb + kappa - 1) + 74
def cP(N, d):
    words = 2**N; start = words - d; kb = start // 128
    degA, kappa = (7502, 84) if N == 16 else (7686, 86)
    return 13 + degA + 60*(kb + kappa - 1) + 74, kb
print("eps_CV = (c_P + k + 13) rho + (1+2^-36) 2^-311 / 2^-310:")
for n,N,d,B in rows[1:]:
    c, kb = cP(N, d); k = 1437 if N == 16 else 1953
    tail = Fr(1, 2**(311 if N == 16 else 310))
    tot = (c + k + 13)*rho + tail
    print(f"  {d:7d} kb={kb:3d} c_P={c:6d} sum={c+k+13:6d} log2={lg(tot):.4f}   tier1 c_P rho={lg(c*rho):.3f}")
    # sampler factor times table value stays below the Lean threshold
    assert (1 + Fr(1, 2**36)) * lead(B) * (1 + Fr(1, 2**40)) < tail
print("N=2^13:", f"{lg(140249*rho + Fr(1,2**319)):.4f} (H51 route)", f"{lg(16791*rho + Fr(1,2**319)):.4f} (W51 route)",
      f"{lg((13+3318+15+44+1343+13)*rho + Fr(1,2**319)):.4f} (with word-level prover check)")
assert 13+3318+15+12045+44+1343+13 == 16791
assert 7*511+10*255+10*128+10*65+53*3+2*1022+2*510+3*255 == 12045
cK = 7 + 79*107 + 18 + 9
print("c_K =", cK, "c_K rho =", f"{lg(cK*rho):.3f}")
print("Q_1:", f"{lg(262106*1466*rho):.2f} {lg(524250*1982*rho):.2f} {lg(8192*1422*rho):.2f}")
# guard conditions of repair 5
for n,N,d,B in rows:
    kappa = {13: B, 16: 84, 17: 86}[N]
    groups = 112 + 8*B if N == 13 else 112 + 8*kappa + (B - kappa)
    print(f"  {d:7d} groups={groups:5d} <= 1792: {groups <= 1792}; lane fill {B}/1778")
print("candidates per lane:", sum(1 for p in range(1280, 3072) if p % 128 != 5), sum(1 for p in range(1280,3072) if p % 256 != 5))
print("capacity: 2^16-3072 =", 65536-3072, "room pay1:", 65536-3072-62280, "; 2^18 lane limit:", 1778*128)
# sampler factor
from math import exp
print("sampler: log2(exp(128*896*1778/2^64)-1) =", f"{log2(128*896*1778/2**64):.2f}", "; 2^13:", f"{log2(128*29*1778/2**64):.2f}")
# hypergeometric tails for the failing families at 2^13
def tail(Nn, K, n, k0):
    return sum(Fr(comb(K, k)*comb(Nn-K, n-k), comb(Nn, n)) for k in range(k0, min(K, n)+1))
print("Pr[>=56 of 58 below 256] =", f"{lg(tail(8192,256,58,56)):.2f}", "; Pr[>=16 of 33 below 32] =", f"{lg(tail(8192,32,33,16)):.2f}",
      "; Pr[>=56 of 58 below 128] =", f"{lg(tail(8192,128,58,56)):.2f}")
