// Own GF(2^128) arithmetic (x^128 + x^7 + x^2 + x + 1), novel basis, written from
// crates/hinoki/src/binary_field.rs (reduce, l.245) and pcs/commitment.rs (NovelBasis, l.266-304).
#ifndef GF_H
#define GF_H
#include <immintrin.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
typedef __m128i F;
static inline F f_set(uint64_t hi, uint64_t lo) { return _mm_set_epi64x((long long)hi, (long long)lo); }
static inline F f_bits(uint64_t lo) { return f_set(0, lo); }
#define FZERO _mm_setzero_si128()
#define FONE f_bits(1)
static inline F fadd(F a, F b) { return _mm_xor_si128(a, b); }
static inline int fis0(F a) { return _mm_testz_si128(a, a); }
static inline int feq(F a, F b) { return fis0(fadd(a, b)); }
static inline F fmul(F a, F b) {
    __m128i t0 = _mm_clmulepi64_si128(a, b, 0x00);
    __m128i t2 = _mm_clmulepi64_si128(a, b, 0x11);
    __m128i t1 = _mm_xor_si128(_mm_clmulepi64_si128(a, b, 0x10), _mm_clmulepi64_si128(a, b, 0x01));
    __m128i lo = _mm_xor_si128(t0, _mm_slli_si128(t1, 8));
    __m128i hi = _mm_xor_si128(t2, _mm_srli_si128(t1, 8));
    const __m128i P = _mm_set_epi64x(0, 0x87);
    __m128i up = _mm_clmulepi64_si128(hi, P, 0x01);                 // hi.high64 * 0x87
    __m128i hl = _mm_xor_si128(hi, _mm_srli_si128(up, 8));          // low64 of hi ^ (up >> 64)
    __m128i lw = _mm_clmulepi64_si128(hl, P, 0x00);
    return _mm_xor_si128(_mm_xor_si128(lo, _mm_slli_si128(up, 8)), lw);
}
static inline F fsq(F a) { return fmul(a, a); }
static F finv(F a) { // a^(2^128-2)
    F r = FONE, s = a;
    for (int i = 1; i < 128; i++) { s = fsq(s); r = fmul(r, s); }
    return r;
}
// deterministic own PRNG (splitmix64)
static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint64_t rng64(void) {
    uint64_t z = (rng_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static F frand(void) { uint64_t a = rng64(), b = rng64(); return f_set(a, b); }
// novel basis
#define MAXLOG 15
static F nb_norm[MAXLOG], nb_inv[MAXLOG];
static void nb_init(void) {
    for (int i = 0; i < MAXLOG; i++) {
        F v = f_bits(1ULL << i);
        for (int j = 0; j < i; j++) v = fmul(v, fadd(v, nb_norm[j]));
        nb_norm[i] = v; nb_inv[i] = finv(v);
    }
}
// out[n] = X_n(point), n < 2^log
static void nb_at(int log, F point, F *out) {
    out[0] = FONE; size_t len = 1; F value = point;
    for (int i = 0; i < log; i++) {
        F normalized = fmul(value, nb_inv[i]);
        for (size_t j = 0; j < len; j++) out[len + j] = fmul(out[j], normalized);
        len <<= 1;
        value = fmul(value, fadd(value, nb_norm[i]));
    }
}
static F *falloc(size_t n) { F *p = (F *)aligned_alloc(64, ((n * sizeof(F) + 63) / 64) * 64); if (!p) { fprintf(stderr, "oom\n"); exit(1); } memset(p, 0, n * sizeof(F)); return p; }

// incremental echelon over a compact column set; sparse pivot rows keep an index list
typedef struct { size_t ncols; int n, cap; F **rows; size_t *piv; int **sidx; int *snn; } Ech;
static Ech *ech_new(size_t ncols, int cap) { Ech *e = malloc(sizeof(Ech)); e->ncols = ncols; e->n = 0; e->cap = cap; e->rows = calloc(cap, sizeof(F *)); e->piv = calloc(cap, sizeof(size_t)); e->sidx = calloc(cap, sizeof(int *)); e->snn = calloc(cap, sizeof(int)); return e; }
static void ech_trunc(Ech *e, int n) { while (e->n > n) { --e->n; free(e->rows[e->n]); free(e->sidx[e->n]); e->sidx[e->n] = NULL; } }
static void ech_free(Ech *e) { ech_trunc(e, 0); free(e->rows); free(e->piv); free(e->sidx); free(e->snn); free(e); }
// reduce row in place against the echelon; returns 1 if the remainder is nonzero
static int ech_reduce(const Ech *e, F *row) {
    size_t nc = e->ncols;
    for (int i = 0; i < e->n; i++) {
        F c = row[e->piv[i]];
        if (fis0(c)) continue;
        const F *p = e->rows[i];
        if (e->sidx[i]) { const int *ix = e->sidx[i]; int nn = e->snn[i]; for (int k = 0; k < nn; k++) { int j = ix[k]; row[j] = fadd(row[j], fmul(c, p[j])); } }
        else for (size_t j = e->piv[i]; j < nc; j++) row[j] = fadd(row[j], fmul(c, p[j]));
    }
    for (size_t j = 0; j < nc; j++) if (!fis0(row[j])) return 1;
    return 0;
}
// insert a copy of row; returns 1 if rank grew
static int ech_add(Ech *e, const F *row_in) {
    size_t nc = e->ncols;
    F *row = falloc(nc); memcpy(row, row_in, nc * sizeof(F));
    if (!ech_reduce(e, row)) { free(row); return 0; }
    size_t pc = 0; while (fis0(row[pc])) pc++;
    F iv = finv(row[pc]);
    size_t nn = 0;
    for (size_t j = pc; j < nc; j++) if (!fis0(row[j])) { row[j] = fmul(row[j], iv); nn++; }
    if (e->n == e->cap) { fprintf(stderr, "ech cap\n"); exit(1); }
    e->rows[e->n] = row; e->piv[e->n] = pc; e->sidx[e->n] = NULL;
    if (nn * 6 < nc) { int *ix = malloc(nn * sizeof(int)); size_t k = 0; for (size_t j = pc; j < nc; j++) if (!fis0(row[j])) ix[k++] = (int)j; e->sidx[e->n] = ix; e->snn[e->n] = (int)nn; }
    e->n++;
    return 1;
}
#endif
