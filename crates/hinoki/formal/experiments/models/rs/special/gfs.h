// rs-special: GF(2^128) = F_2[X]/(X^128 + X^7 + X^2 + X + 1); bit i of the 128-bit value = X^i
// (the convention of crates/hinoki binary_field.rs: F::from_bits). Written for this task.
#ifndef GFS_H
#define GFS_H
#include <stdint.h>
#include <string.h>
#include <wmmintrin.h>
#include <emmintrin.h>
typedef __m128i gf;
typedef uint64_t u64;
static inline gf gzero(void){ return _mm_setzero_si128(); }
static inline gf gmk(u64 lo,u64 hi){ return _mm_set_epi64x((long long)hi,(long long)lo); }
static inline gf gone(void){ return gmk(1,0); }
static inline gf gadd(gf a,gf b){ return _mm_xor_si128(a,b); }
static inline int giszero(gf a){ return _mm_movemask_epi8(_mm_cmpeq_epi8(a,_mm_setzero_si128()))==0xffff; }
static inline int gequal(gf a,gf b){ return giszero(_mm_xor_si128(a,b)); }
// carry-less 128x128 -> 256, then two folding steps with X^128 = X^7 + X^2 + X + 1 (0x87)
static inline gf gmul(gf a,gf b){
  __m128i p00=_mm_clmulepi64_si128(a,b,0x00);
  __m128i p11=_mm_clmulepi64_si128(a,b,0x11);
  __m128i mid=_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x10),_mm_clmulepi64_si128(a,b,0x01));
  __m128i lo=_mm_xor_si128(p00,_mm_slli_si128(mid,8));
  __m128i hi=_mm_xor_si128(p11,_mm_srli_si128(mid,8));
  const __m128i R=_mm_set_epi64x(0,0x87);
  __m128i t=_mm_clmulepi64_si128(hi,R,0x01);      // (upper limb of hi) * 0x87, weight X^(128+64) -> X^64 after folding
  lo=_mm_xor_si128(lo,_mm_slli_si128(t,8));
  hi=_mm_xor_si128(hi,_mm_srli_si128(t,8));       // overflow of t joins the lower limb of hi
  return _mm_xor_si128(lo,_mm_clmulepi64_si128(hi,R,0x00));
}
static gf ginv(gf a){ // a^(2^128-2)
  gf r=gone(), p=gmul(a,a); for(int i=1;i<128;i++){ r=gmul(r,p); p=gmul(p,p);} return r; }
static gf gmul_slow(gf a,gf b){ // bit-serial reference
  u64 A[2],B[2]; memcpy(A,&a,16); memcpy(B,&b,16); u64 r0=0,r1=0;
  for(int i=127;i>=0;i--){ u64 c=r1>>63; r1=(r1<<1)|(r0>>63); r0<<=1; if(c) r0^=0x87;
    if((B[i>>6]>>(i&63))&1){ r0^=A[0]; r1^=A[1]; } }
  return gmk(r0,r1); }
// xoshiro256** seeded by splitmix64
typedef struct { u64 s[4]; } rng_t;
static u64 splitmix(u64*x){ u64 z=(*x+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31); }
static void rng_seed(rng_t*r,u64 seed){ for(int i=0;i<4;i++) r->s[i]=splitmix(&seed); }
static inline u64 rol64(u64 x,int k){ return (x<<k)|(x>>(64-k)); }
static u64 rng64(rng_t*r){ u64*s=r->s; u64 res=rol64(s[1]*5,7)*9, t=s[1]<<17; s[2]^=s[0]; s[3]^=s[1]; s[1]^=s[2]; s[0]^=s[3]; s[2]^=t; s[3]=rol64(s[3],45); return res; }
static u64 rng_below(rng_t*r,u64 n){ u64 lim=UINT64_MAX-(UINT64_MAX%n); u64 x; do x=rng64(r); while(x>=lim); return x%n; }
static gf rng_gf(rng_t*r){ u64 a=rng64(r), b=rng64(r); return gmk(a,b); }
static gf rng_gfnz(rng_t*r){ gf x; do x=rng_gf(r); while(giszero(x)); return x; }
#endif
