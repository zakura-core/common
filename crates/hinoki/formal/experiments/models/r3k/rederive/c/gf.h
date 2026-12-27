// Own GF(2^128) arithmetic for the r3k-rederive model. Field: F_2[X]/(X^128+X^7+X^2+X+1),
// element = 128 coefficient bits (binary_field.rs: reduce, from_bits). Written for this note.
#include <stdint.h>
#include <string.h>
#include <wmmintrin.h>
#include <emmintrin.h>
typedef __m128i gf;
static inline gf gf_zero(void){ return _mm_setzero_si128(); }
static inline gf gf_from(uint64_t lo, uint64_t hi){ return _mm_set_epi64x((long long)hi,(long long)lo); }
static inline gf gf_one(void){ return gf_from(1,0); }
static inline gf gf_add(gf a, gf b){ return _mm_xor_si128(a,b); }
static inline int gf_iszero(gf a){ return _mm_movemask_epi8(_mm_cmpeq_epi8(a,_mm_setzero_si128()))==0xffff; }
static inline int gf_eq(gf a, gf b){ return gf_iszero(gf_add(a,b)); }
static inline gf gf_mul(gf a, gf b){
  __m128i lo=_mm_clmulepi64_si128(a,b,0x00), hi=_mm_clmulepi64_si128(a,b,0x11);
  __m128i m1=_mm_clmulepi64_si128(a,b,0x10), m2=_mm_clmulepi64_si128(a,b,0x01);
  __m128i mid=_mm_xor_si128(m1,m2);
  lo=_mm_xor_si128(lo,_mm_slli_si128(mid,8)); hi=_mm_xor_si128(hi,_mm_srli_si128(mid,8));
  // reduce hi*X^128 with X^128 = X^7+X^2+X+1 (0x87), twice
  const __m128i poly=_mm_set_epi64x(0,0x87);
  __m128i t=_mm_clmulepi64_si128(hi,poly,0x01);      // hi.high * 0x87 -> up to 72 bits, at X^64
  lo=_mm_xor_si128(lo,_mm_slli_si128(t,8));
  __m128i carry=_mm_srli_si128(t,8);                 // bits above 128
  __m128i hl=_mm_xor_si128(hi,carry);                // low limb of hi plus carry
  __m128i u=_mm_clmulepi64_si128(hl,poly,0x00);
  return _mm_xor_si128(lo,u);
}
static inline gf gf_sqr(gf a){ return gf_mul(a,a); }
static gf gf_inv(gf a){ // a^(2^128-2)
  gf r=gf_one(), p=gf_sqr(a);
  for(int i=1;i<128;i++){ r=gf_mul(r,p); p=gf_sqr(p);} return r; }
// slow reference multiplication (bit by bit), used once for a self test
static gf gf_mul_ref(gf a, gf b){
  uint64_t A[2],B[2]; memcpy(A,&a,16); memcpy(B,&b,16);
  uint64_t r0=0,r1=0;
  for(int i=127;i>=0;i--){ // r = r*X + (bit i of b)*a
    uint64_t top=r1>>63; r1=(r1<<1)|(r0>>63); r0<<=1; if(top) r0^=0x87;
    if((B[i>>6]>>(i&63))&1){ r0^=A[0]; r1^=A[1]; } }
  return gf_from(r0,r1);
}
