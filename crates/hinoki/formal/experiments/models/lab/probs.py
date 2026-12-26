from math import comb, log2
from fractions import Fraction as Fr
N0, q0 = 131072, 37
N1, q1 = 65536, 28
def hyper_at_least(N, q, m, k):
    # q distinct uniform positions out of N; at least k of a fixed set of m
    return sum(Fr(comb(m, j) * comb(N - m, q - j), comb(N, q)) for j in range(k, min(m, q) + 1))
pS = hyper_at_least(N0, q0, 8, 7)
print("P[>=7 of the 8 level-0 positions {0..7} opened] = 2^%.2f" % log2(pS))
un1 = 1 - Fr(q1, N1)
print("  x P[level-1 row 0 unopened] -> 2^%.2f ; both events (rows 0 and 1, positions {0..7} / {8..15}) union <= 2^%.2f" % (log2(pS * un1), log2(2 * pS * un1)))
for k in range(1, 8):
    p = hyper_at_least(N0, q0, 8, k)
    print("  P[>=%d of {0..7}] = 2^%.2f  (level-1 row 0 has d <= %d)" % (k, log2(p), 7 - k))
print("P[a level-0 position < 16 opened] = %.5f ; P[level-0 position 0] = 2^%.2f ; P[level-1 position 0] = 2^%.2f" % (float(hyper_at_least(N0, q0, 16, 1)), log2(Fr(q0, N0)), log2(Fr(q1, N1))))
print("P[all 28 level-1 positions in [0,32)] = 2^%.1f" % log2(Fr(comb(32, 28), comb(N1, 28))))
# class B constructions: k level-0 positions pin pads, n occupied blocks draw all 128 pads from a pad set of size |I|
def blocks(n, size, total=236):
    # per word: (size - [own residue excluded])/2032 ~ size/2048 ; upper bound (size/2032)^128 per block, C(total, n) choices
    return log2(comb(total, n)) + n * 128 * log2(size / 2032)
print("B via into:0:127 (no positions):                        2^%.0f" % (log2(16) + blocks(127, 127)))
print("B via 6 of {0..7} + 31 blocks into pad block 0:            2^%.0f" % (log2(hyper_at_least(N0, q0, 8, 6)) + blocks(31, 127)))
print("B via 5 of {0..7} + 47 blocks into pad block 0:            2^%.0f" % (log2(hyper_at_least(N0, q0, 8, 5)) + blocks(47, 127)))
print("B via 7 of {0..7} + 15 blocks into pad block 0 (L0 row):   2^%.0f" % (log2(pS) + blocks(15, 127)))
print("B via L1 row 0 + 15 blocks into pads<16 (L0 row 0):        2^%.0f" % (log2(Fr(q1, N1)) + blocks(15, 16)))
print("B via 31 of [0,32) + 15 blocks into pads<512 (L0 row):     2^%.0f" % (log2(hyper_at_least(N0, q0, 32, 31)) + blocks(15, 508)))
# S events (see r3_sfamily): minimal ones
p7_8 = hyper_at_least(N0, q0, 8, 7)
p7_16 = hyper_at_least(N0, q0, 16, 7)
row = Fr(q1, N1)
tot = 2 * p7_8 + 2 * row * p7_16
print("S: row 0 / row 1 each 2^%.2f ; rows 2,3 (one opened) each 2^%.2f ; total 2^%.2f" % (log2(p7_8), log2(row * p7_16), log2(tot)))
# identities
print("identity I1: level-1 row j in {0,1} opened and a level-0 position in [8j,8j+8): each 2^%.2f" % log2(row * hyper_at_least(N0, q0, 8, 1)))
oct8 = Fr(comb(N0 - 8, q0 - 8), comb(N0, q0))
oct7 = hyper_at_least(N0, q0, 8, 7)
print("octet rule: 7 of an aligned octet (one level-0 row with d = 15): <= 2^%.2f ; all 8 (one extra identity): <= 2^%.2f" % (log2(16384 * oct7), log2(16384 * oct8)))
