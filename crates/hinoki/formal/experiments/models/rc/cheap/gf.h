// gf.h: GF(2^128) = GF(2)[t]/(t^128+t^7+t^2+t+1), element = 128 bits, bit i = t^i (hinoki binary_field.rs).
// Own code of the rc-cheap line.  Carry-less multiply (PCLMUL) with a bit-serial reference for the self-test.
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <wmmintrin.h>
#include <emmintrin.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef struct { u64 a, b; } G;            // a = bits 0..63, b = bits 64..127
static unsigned long long MULCNT = 0;      // counts field multiplications (cost accounting)
static inline G g0(void){ G r = {0,0}; return r; }
static inline G g1(void){ G r = {1,0}; return r; }
static inline G gbits(u64 x){ G r = {x,0}; return r; }
static inline G gadd(G x, G y){ G r = { x.a ^ y.a, x.b ^ y.b }; return r; }
static inline int gz(G x){ return (x.a | x.b) == 0; }
static inline int geq(G x, G y){ return x.a == y.a && x.b == y.b; }
static inline G gmul(G x, G y){
  MULCNT++;
  __m128i X = _mm_set_epi64x((long long)x.b,(long long)x.a), Y = _mm_set_epi64x((long long)y.b,(long long)y.a);
  __m128i lo = _mm_clmulepi64_si128(X,Y,0x00), hi = _mm_clmulepi64_si128(X,Y,0x11);
  __m128i m  = _mm_xor_si128(_mm_clmulepi64_si128(X,Y,0x10), _mm_clmulepi64_si128(X,Y,0x01));
  lo = _mm_xor_si128(lo, _mm_slli_si128(m, 8)); hi = _mm_xor_si128(hi, _mm_srli_si128(m, 8));
  // reduce the 256-bit product hi:lo; t^128 = t^7+t^2+t+1 = 0x87
  const __m128i P = _mm_set_epi64x(0, 0x87);
  __m128i h1 = _mm_clmulepi64_si128(hi, P, 0x01);      // (high 64 of hi) * 0x87 -> bits 64..(64+71)
  __m128i h0 = _mm_clmulepi64_si128(hi, P, 0x00);      // (low 64 of hi) * 0x87  -> bits 0..71
  lo = _mm_xor_si128(lo, h0); lo = _mm_xor_si128(lo, _mm_slli_si128(h1, 8));
  __m128i ov = _mm_srli_si128(h1, 8);                  // overflow above bit 127 (at most 8 bits)
  lo = _mm_xor_si128(lo, _mm_clmulepi64_si128(ov, P, 0x00));
  G r; r.a = (u64)_mm_cvtsi128_si64(lo); r.b = (u64)_mm_cvtsi128_si64(_mm_srli_si128(lo, 8)); return r;
}
static G gmul_ref(G x, G y){ G r = g0();
  for (int i = 0; i < 128; i++){ u64 bit = i < 64 ? (y.a >> i) & 1 : (y.b >> (i-64)) & 1; if (bit) r = gadd(r, x);
    u64 c = x.b >> 63; x.b = (x.b << 1) | (x.a >> 63); x.a = (x.a << 1) ^ (c ? 0x87 : 0); } return r; }
static G ginv(G x){ G r = g1(), s = gmul(x,x); for (int i = 1; i < 128; i++){ r = gmul(r,s); s = gmul(s,s); } return r; } // x^(2^128-2)
// splitmix64 (same generator and seeding convention as rp/ks13/ks13.c, so that position sets and challenge points can be
// compared instance by instance with that line's logs; this is data provenance, not shared model code)
static u64 RS;
static u64 rnd64(void){ u64 z = (RS += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static G grand(void){ G r; r.a = rnd64(); r.b = rnd64(); return r; }
static G grand_nz(void){ G r; do r = grand(); while (gz(r)); return r; }
static G grand_gen(void){ G r; do r = grand(); while (gz(r) || geq(r, g1())); return r; }
// novel basis: W_0(x) = x, W_{i+1}(x) = W_i(x)(W_i(x)+W_i(t^i)); S_i = W_i / W_i(t^i); X_n = prod of S_b over the bits b of n
#define MAXLOG 20
static G NRM[MAXLOG], NINV[MAXLOG];
static void basis_init(void){ for (int i = 0; i < MAXLOG; i++){ G v = gbits(1ULL << i); for (int j = 0; j < i; j++) v = gmul(v, gadd(v, NRM[j])); NRM[i] = v; NINV[i] = ginv(v); } }
static void sub_vals(G z, G *S, int n){ G v = z; for (int i = 0; i < n; i++){ S[i] = gmul(v, NINV[i]); v = gmul(v, gadd(v, NRM[i])); } }
// table X_n(z) for n = 0..2^bits-1 from S[0..bits)
static void x_table(const G *S, int bits, G *out){ out[0] = g1(); for (int b = 0; b < bits; b++) for (int n = 0; n < (1 << b); n++) out[(1 << b) + n] = gmul(out[n], S[b]); }
static int gf_selftest(void){ RS = 4242; for (int i = 0; i < 4000; i++){ G x = grand(), y = grand(); if (!geq(gmul(x,y), gmul_ref(x,y))) return 0; }
  G x = grand_nz(); if (!geq(gmul(x, ginv(x)), g1())) return 0;
  G S[MAXLOG]; for (int b = 0; b < 19; b++){ sub_vals(gbits(1ULL << b), S, 19); if (!geq(S[b], g1())) return 0; for (int c = b+1; c < 19; c++) if (!gz(S[c])) return 0; }
  return 1; }
// incremental echelon basis over GF(2^128): rows of length C, pivot = lowest nonzero column, rows normalised, not back-reduced
typedef struct { int C, n, cap; G *B; int *pc; } Ech;
static void ech_new(Ech *e, int C, int cap){ e->C = C; e->n = 0; e->cap = cap; e->B = malloc(sizeof(G) * (size_t)C * cap); e->pc = malloc(sizeof(int) * cap); }
static void ech_free(Ech *e){ free(e->B); free(e->pc); }
// reduces v in place; returns 1 if independent (and stores it when commit != 0)
static int ech_add(Ech *e, G *v, int commit){ int C = e->C;
  for (int i = 0; i < e->n; i++){ G f = v[e->pc[i]]; if (gz(f)) continue; const G *b = &e->B[(size_t)i * C]; for (int j = e->pc[i]; j < C; j++) v[j] = gadd(v[j], gmul(f, b[j])); }
  int p = -1; for (int j = 0; j < C; j++) if (!gz(v[j])){ p = j; break; }
  if (p < 0) return 0; if (!commit) return 1;
  if (e->n >= e->cap){ fprintf(stderr, "ech overflow\n"); exit(3); }
  G iv = ginv(v[p]); G *b = &e->B[(size_t)e->n * C]; for (int j = 0; j < C; j++) b[j] = j < p ? g0() : gmul(iv, v[j]);
  e->pc[e->n++] = p; return 1; }
