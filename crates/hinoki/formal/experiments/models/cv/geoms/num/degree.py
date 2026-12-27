#!/usr/bin/env python3
"""Upper bound on the total degree of any minor of V G as a polynomial in (scales, field challenges, q).

Row degree bounds (see cv-geoms.md, section 3.3); N = 2^L message words, stage k = 0..6 (4 folds of
level 0, 3 of level 1), f_k DEEP points in stage k, q0 / q1 opened rows, 16 / 8 lanes.
  header binding rows (2):      N            (interleaved evaluation weights, degree < N in the point)
  DEEP rows, stage k (2 f_k):   N/2^(k+1) + k   (evaluation weights of degree < N/2^(k+1); fold table multilinear in x_0..x_(k-1))
  coefficient rows (2 per stage): deg W_k + k with deg W_k <= N + 2k + 1 <= N + 15, so <= N + 22
  level-1 binding rows (2):     N/16 + 4
  final words (N/128):          7
  level-0 rows (16 q0):         0
  level-1 rows (8 q1):          4
Each row of V G gets +1 for the scale. D = sum over ALL rows (a minor uses a subset)."""
from fractions import Fraction
import math
def D(L, f, q0, q1):
    N = 1 << L
    rows = []
    rows += [N + 1] * 2
    for k, fk in enumerate(f):
        rows += [N // 2 ** (k + 1) + k + 1] * (2 * fk)
        rows += [N + 22 + 1] * 2
    rows += [N // 16 + 4 + 1] * 2
    rows += [7 + 1] * (N // 128)
    rows += [0 + 1] * (16 * q0)
    rows += [4 + 1] * (8 * q1)
    return len(rows), sum(rows)
for name, L, f, q0, q1 in [("N=2^13 key-switch authorization 4-7~12-11", 13, [5] * 7, 58, 33),
                           ("N=2^16 Recovery 6-8~14-10", 16, [6, 6, 6, 5, 5, 5, 5], 38, 28),
                           ("N=2^17 Recovery 6-8~14-10", 17, [6, 6, 6, 6, 6, 5, 5], 38, 28)]:
    n, d = D(L, f, q0, q1)
    eps = Fraction(d, 2 ** 128 - 1)
    print(f"{name}: rows n = {n}, degree bound D = {d} = 2^{math.log2(d):.3f}, D/(2^128-1) = 2^{math.log2(eps):.3f}")
