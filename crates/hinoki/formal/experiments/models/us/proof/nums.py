from math import log2
from fractions import Fraction as Fr
geoms = {"rec16 (N=2^16, 6-8~14-10)": (18, 17, 38, 28), "rec17 (N=2^17, 6-8~14-10)": (19, 18, 38, 28), "ks13 (N=2^13, 4-7~12-11)": (13, 13, 58, 33)}
def l(x): return "%.2f" % log2(x)
for name, (h0, h1, q0, q1) in geoms.items():
    n0 = 2**h0
    qV_B = q0; qV_A = q1; qV_N = q0*h0 + q1*h1   # upper bounds on the verifier's tree-hash calls
    print(name, "n0=2^%d n1=2^%d q0=%d q1=%d verifier: <=%d node, %d B1-leaf, %d A1-leaf hashes" % (h0, h1, q0, q1, qV_N, qV_B, qV_A))
    for e in (64, 100, 128):
        Q = 2**e
        dR = Fr(Q * min(n0, Q + q0), 2**256)            # Theorem R, position-bound
        dRf = Fr(Q, 2**256)                              # Theorem R, position-free
        # Lemma A with Q queries to each of H_N, H_A, H_B (hybrid) and Q_R = 2Q registrations
        QN = Q + qV_N; QA = Q + qV_A; QB = Q + qV_B; QR = 2*Q
        col_h = Fr(QN*(QN-1)//2 + QA*(QA-1)//2 + QB*(QB-1)//2, 2**256)
        inv_h = Fr((QN + QA + QB) * (2*QN + QR), 2**256)
        # salted P with the same total leaf budget 2Q on the one oracle H_A
        QA2 = 2*Q + q0 + q1
        col_s = Fr(QN*(QN-1)//2 + QA2*(QA2-1)//2, 2**256)
        inv_s = Fr((QN + QA2) * (2*QN + QR), 2**256)
        print("  Q=2^%d: delta_R=2^%s  delta_R(position-free)=2^%s | Merkle terms: hybrid col 2^%s inv 2^%s sum 2^%s ; salted col 2^%s inv 2^%s sum 2^%s ; hybrid<=salted: %s"
              % (e, l(dR), l(dRf), l(col_h), l(inv_h), l(col_h+inv_h), l(col_s), l(inv_s), l(col_s+inv_s), col_h+inv_h <= col_s+inv_s))
