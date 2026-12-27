// hyb-inherit: certified upper bound for the matching tail p_t (union bound over minimal Hall violators),
// own derivation (notes section 6). Fixed-point logs (scale 2^40) from certified tables; every rounding is upward.
// usage: cert P [mixed_blocks]   P = pad words (2048 default)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef int64_t fx;
#define SC 1099511627776.0L
static fx *L2UP, *L2DN, *LFUP, *LFDN; static int NMAX;
static inline fx lCup(int n, int k) { if (k < 0 || k > n) return INT64_MIN / 4; return LFUP[n] - LFDN[k] - LFDN[n - k]; }
static inline fx l2up_ld(long double v) { return (fx)ceill(log2l(v) * SC) + 4096; }   // margin 2^-28 bits for libm
int main(int argc, char **argv) {
    int P = argc > 1 ? atoi(argv[1]) : 2048;
    int MB = argc > 2 ? atoi(argv[2]) : (P == 2048 ? 236 : 256 - P / 128);   // mixed blocks
    int KMIX = 92, RES = 992;
    int NW_PAD = P / 16 - 62;           // pad words outside the reserve
    int SP = P - RES;                   // spendable pads
    int ALLOWED = P - P / 128;          // allowed pads per final lane
    int RESL = RES - 7;                 // reserved pads allowed in a lane, at most (residues >= 96 occur 7 times in [0,992))
    int JMAX = 8 * KMIX, NWM = 8 * MB;
    FILE *f = fopen("l2tab.bin", "rb"); int64_t nm; if (fread(&nm, 8, 1, f) != 1) return 1; NMAX = (int)nm;
    L2UP = malloc(8 * (NMAX + 1)); L2DN = malloc(8 * (NMAX + 1)); LFUP = malloc(8 * (NMAX + 1)); LFDN = malloc(8 * (NMAX + 1));
    if (fread(L2UP, 8, NMAX + 1, f) != (size_t)NMAX + 1 || fread(L2DN, 8, NMAX + 1, f) != (size_t)NMAX + 1) return 1; fclose(f);
    LFUP[0] = LFDN[0] = 0; for (int n = 1; n <= NMAX; n++) { LFUP[n] = LFUP[n - 1] + L2UP[n]; LFDN[n] = LFDN[n - 1] + L2DN[n]; }
    printf("P=%d mixed_blocks=%d pad_words_left=%d spendable=%d allowed/lane=%d reserved/lane<=%d  jmax=%d\n", P, MB, NW_PAD, SP, ALLOWED, RESL, JMAX);
    long double cheap[40]; 
    for (int pass = 0; pass < 2; pass++) {
        for (int t = 1; t <= 16; t++) {
            long double sum = 0, best = -1e30L, sdead = 0; int bi = 0, bj = 0, bh = 0; long nterm = 0, nref = 0;
            long double thr = pass ? log2l(cheap[t]) - 70 : 0;
            for (int i = 0; i <= NW_PAD; i++) for (int j = 0; j <= JMAX; j++) {
                fx cij = lCup(NW_PAD, i) + lCup(NWM, j);
                int hb = MB - (j + 7) / 8;   /* the blocks holding the j word vertices are in K_mix and are not block vertices */
                for (int h = 0; h <= hb; h++) {
                    int S = i + j + h, T = S - t;
                    if (T < 0 || T < 16 * i || T > SP) continue;
                    int E = 16 * j + 128 * h; if (E == 0) continue;          // then N(S) has 16 i > |S| - t vertices
                    int e0 = 2 * T - 16 * i; if (e0 < 0) e0 = 0;
                    if (e0 > E) continue;                                       // impossible
                    fx cnt = cij + lCup(hb, h) + lCup(SP - 16 * i, T - 16 * i);
                    fx A = (RESL + T < ALLOWED) ? (fx)E * (L2UP[RESL + T] - L2DN[ALLOWED]) : 0;
                    fx B = 0; int D = ALLOWED + 1 - (j + h < MB ? j + h : MB);
                    int needref = 0;
                    if (T > 0 && e0 > 0) {
                        long double num = (long double)(E - e0) * T, den = (long double)(e0 + 1) * RESL;
                        if (num < den) { B = lCup(E, e0) + (fx)e0 * (L2UP[T] - L2DN[D]) + (fx)(E - e0) * (L2UP[RESL] - L2DN[D]) + l2up_ld(den / (den - num)); if (num * 2 > den) needref = 1; }
                        else needref = 1;
                    } else if (T == 0) B = 0; /* A is the exact-form bound here */
                    fx m = A < B ? A : B; if (m > 0) m = 0;
                    long double x = (long double)(cnt + m) / SC;
                    if (pass && needref && x > thr) {
                        // explicit tail: sum_{e>=e0} C(E,e) (T/D)^e (RESL/D)^(E-e), terms while ratio >= 1/2, then geometric
                        long double s = 0; int e = e0;
                        for (;; e++) {
                            fx lt = lCup(E, e) + (fx)e * (L2UP[T] - L2DN[D]) + (fx)(E - e) * (L2UP[RESL] - L2DN[D]);
                            long double term = exp2l((long double)lt / SC) * (1 + 1e-15L);
                            long double num = (long double)(E - e) * T, den = (long double)(e + 1) * RESL;
                            if (e == E) { s += term; break; }
                            if (num * 2 < den) { s += term * den / (den - num) * (1 + 1e-15L); break; }
                            s += term;
                        }
                        s *= (1 + 1e-12L);
                        fx Bx = s >= 1 ? 0 : l2up_ld(s);
                        m = A < Bx ? A : Bx; if (m > 0) m = 0;
                        x = (long double)(cnt + m) / SC; nref++;
                    }
                    long double v = exp2l(x) * (1 + 1e-15L);
                    sum += v; nterm++;
                    if (i == 0 && h == 0 && T == 0) sdead += v;
                    if (x > best) { best = x; bi = i; bj = j; bh = h; }
                }
            }
            sum *= (1 + 1e-9L);   // summation rounding (nterm * 2^-63) and exp2l
            if (!pass) cheap[t] = sum;
            else printf("t=%2d  p_t <= 2^%.4Lf  (%.6Le)  cheap bound 2^%.4Lf  dead-word family share %.6Lf  largest term 2^%.3Lf at (i,j,h)=(%d,%d,%d)  terms %ld refined %ld\n",
                        t, log2l(sum) + 1e-9L, sum, log2l(cheap[t]), sdead / sum, best, bi, bj, bh, nterm, nref);
            fflush(stdout);
        }
    }
    return 0;
}
