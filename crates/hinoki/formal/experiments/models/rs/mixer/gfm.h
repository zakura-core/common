// rs-mixer: own GF(2^128) arithmetic, F_2[X]/(X^128 + X^7 + X^2 + X + 1); bit i <-> X^i (hinoki from_bits).
// Written for this note; shares no code with earlier rounds (the carry-less multiply is the standard
// schoolbook 4-product form with a two-step fold by 0x87); self-test against a bit-serial reference in mx.c.
#include <stdint.h>
#include <string.h>
#include <wmmintrin.h>
#include <emmintrin.h>
typedef __m128i gf;
typedef uint64_t u64;
static inline gf gzero(void){ return _mm_setzero_si128(); }
static inline gf gset(u64 lo,u64 hi){ return _mm_set_epi64x((long long)hi,(long long)lo); }
static inline gf gone(void){ return gset(1,0); }
static inline gf gadd(gf a,gf b){ return _mm_xor_si128(a,b); }
static inline int giszero(gf a){ return _mm_movemask_epi8(_mm_cmpeq_epi8(a,_mm_setzero_si128()))==0xffff; }
static inline gf gmul(gf a,gf b){
  __m128i ll=_mm_clmulepi64_si128(a,b,0x00), hh=_mm_clmulepi64_si128(a,b,0x11);
  __m128i lh=_mm_clmulepi64_si128(a,b,0x10), hl=_mm_clmulepi64_si128(a,b,0x01);
  __m128i mid=_mm_xor_si128(lh,hl);
  __m128i lo=_mm_xor_si128(ll,_mm_slli_si128(mid,8));
  __m128i hi=_mm_xor_si128(hh,_mm_srli_si128(mid,8));
  const __m128i R=_mm_set_epi64x(0,0x87);
  // hi = h1*X^64 + h0 ; X^128 = 0x87, X^192 = 0x87*X^64
  __m128i t1=_mm_clmulepi64_si128(hi,R,0x01);          // h1*0x87 (<= 72 bits), to be placed at X^64
  lo=_mm_xor_si128(lo,_mm_slli_si128(t1,8));
  __m128i carry=_mm_srli_si128(t1,8);                  // overflow of h1*0x87 beyond X^128, weight X^128
  __m128i h0=_mm_xor_si128(hi,carry);                  // low limb: h0 + overflow
  __m128i t0=_mm_clmulepi64_si128(h0,R,0x00);
  return _mm_xor_si128(lo,t0);
}
static gf ginv(gf a){ gf r=gone(), p=gmul(a,a); for(int i=1;i<128;i++){ r=gmul(r,p); p=gmul(p,p);} return r; }
static gf gmul_bitserial(gf a,gf b){ u64 x[2],y[2]; memcpy(x,&a,16); memcpy(y,&b,16); u64 r0=0,r1=0;
  for(int i=0;i<128;i++){ if((y[i>>6]>>(i&63))&1){ r0^=x[0]; r1^=x[1]; }
    u64 c=x[1]>>63; x[1]=(x[1]<<1)|(x[0]>>63); x[0]<<=1; if(c) x[0]^=0x87; }
  return gset(r0,r1); }
// PRNG: xorshift64* stream seeded by splitmix
typedef struct { u64 s; } prng;
static u64 pr64(prng*r){ u64 z=(r->s+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31); }
static u64 prbelow(prng*r,u64 n){ u64 lim=UINT64_MAX-(UINT64_MAX%n),x; do x=pr64(r); while(x>=lim); return x%n; }
static gf prgf(prng*r){ u64 a=pr64(r),b=pr64(r); return gset(a,b); }
static gf prgfnz(prng*r){ gf x; do x=prgf(r); while(giszero(x)); return x; }
