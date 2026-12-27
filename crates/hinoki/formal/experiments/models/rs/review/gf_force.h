// cv-rank: own GF(2^128) arithmetic. Field F_2[X]/(X^128+X^7+X^2+X+1); element = 128 coefficient bits,
// bit i of the low limb = X^i (same convention as crates/hinoki binary field: from_bits).
#include <stdint.h>
#include <string.h>
#include <wmmintrin.h>
#include <emmintrin.h>
typedef __m128i gf;
typedef uint64_t u64;
static inline gf G0(void){ return _mm_setzero_si128(); }
static inline gf GF(u64 lo,u64 hi){ return _mm_set_epi64x((long long)hi,(long long)lo); }
static inline gf G1(void){ return GF(1,0); }
static inline gf gadd(gf a,gf b){ return _mm_xor_si128(a,b); }
static inline int gz(gf a){ return _mm_movemask_epi8(_mm_cmpeq_epi8(a,_mm_setzero_si128()))==0xffff; }
static inline int geq(gf a,gf b){ return gz(gadd(a,b)); }
static inline gf gmul(gf a,gf b){
  __m128i z0=_mm_clmulepi64_si128(a,b,0x00), z2=_mm_clmulepi64_si128(a,b,0x11);
  __m128i z1=_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x10),_mm_clmulepi64_si128(a,b,0x01));
  __m128i lo=_mm_xor_si128(z0,_mm_slli_si128(z1,8)), hi=_mm_xor_si128(z2,_mm_srli_si128(z1,8));
  const __m128i P=_mm_set_epi64x(0,0x87);
  __m128i t=_mm_clmulepi64_si128(hi,P,0x01);            // (hi.high)*0x87 placed at X^64
  lo=_mm_xor_si128(lo,_mm_slli_si128(t,8));
  __m128i h2=_mm_xor_si128(hi,_mm_srli_si128(t,8));     // low limb of hi + overflow of t
  return _mm_xor_si128(lo,_mm_clmulepi64_si128(h2,P,0x00));
}
static inline gf gsq(gf a){ return gmul(a,a); }
static gf ginv(gf a){ gf r=G1(), p=gsq(a); for(int i=1;i<128;i++){ r=gmul(r,p); p=gsq(p);} return r; }
// bit-serial reference multiplication for the self test
static gf gmul_ref(gf a,gf b){ u64 A[2],B[2]; memcpy(A,&a,16); memcpy(B,&b,16); u64 r0=0,r1=0;
  for(int i=127;i>=0;i--){ u64 c=r1>>63; r1=(r1<<1)|(r0>>63); r0<<=1; if(c) r0^=0x87;
    if((B[i>>6]>>(i&63))&1){ r0^=A[0]; r1^=A[1]; } }
  return GF(r0,r1); }
// splitmix64 / xoshiro256** PRNG
typedef struct { u64 s[4]; } rng;
static u64 sm64(u64*x){ u64 z=(*x+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31); }
static void rseed(rng*r,u64 seed){ for(int i=0;i<4;i++) r->s[i]=sm64(&seed); }
static inline u64 rotl(u64 x,int k){ return (x<<k)|(x>>(64-k)); }
static u64 r64(rng*r){ u64*s=r->s; u64 res=rotl(s[1]*5,7)*9, t=s[1]<<17; s[2]^=s[0]; s[3]^=s[1]; s[1]^=s[2]; s[0]^=s[3]; s[2]^=t; s[3]=rotl(s[3],45); return res; }
static u64 rbelow(rng*r,u64 n){ u64 lim=UINT64_MAX-(UINT64_MAX%n); u64 x; do x=r64(r); while(x>=lim); return x%n; }
static gf rgf(rng*r){ u64 a=r64(r), b=r64(r); return GF(a,b); }
static gf rgfnz(rng*r){ gf x; do x=rgf(r); while(gz(x)); return x; }
