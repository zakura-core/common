// GF(2^128) = F_2[x]/(x^128+x^7+x^2+x+1); own arithmetic (PCLMUL) with bit-serial self test.
#include <stdint.h>
#include <string.h>
#include <wmmintrin.h>
#include <emmintrin.h>
#include <smmintrin.h>
typedef __m128i F;
static inline F fz(void){return _mm_setzero_si128();}
static inline F fone(void){return _mm_set_epi64x(0,1);}
static inline F fbits(uint64_t lo){return _mm_set_epi64x(0,(long long)lo);}
static inline F fadd(F a,F b){return _mm_xor_si128(a,b);}
static inline int fis0(F a){return _mm_testz_si128(a,a);}
static inline int feq(F a,F b){return fis0(fadd(a,b));}
static inline F fmul(F a,F b){
  F t00=_mm_clmulepi64_si128(a,b,0x00), t11=_mm_clmulepi64_si128(a,b,0x11);
  F t01=_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x10),_mm_clmulepi64_si128(a,b,0x01));
  F lo=_mm_xor_si128(t00,_mm_slli_si128(t01,8)), hi=_mm_xor_si128(t11,_mm_srli_si128(t01,8));
  const F P=_mm_set_epi64x(0,0x87);
  F v=_mm_clmulepi64_si128(hi,P,0x01);           // h1*0x87, 72 bits
  lo=_mm_xor_si128(lo,_mm_slli_si128(v,8));
  hi=_mm_xor_si128(hi,_mm_srli_si128(v,8));      // h0 ^= v1
  F w=_mm_clmulepi64_si128(hi,P,0x00);
  return _mm_xor_si128(lo,w);
}
static inline F fsq(F a){return fmul(a,a);}
static F finv(F a){ // a^(2^128-2)
  F r=fone(), s=fsq(a); for(int i=1;i<128;i++){ r=fmul(r,s); s=fsq(s);} return r; }
static F fmul_ref(F a,F b){ // bit-serial reference
  uint64_t al=_mm_extract_epi64(a,0), ah=_mm_extract_epi64(a,1), bl=_mm_extract_epi64(b,0), bh=_mm_extract_epi64(b,1);
  uint64_t rl=0,rh=0;
  for(int i=0;i<128;i++){ uint64_t bit=(i<64)?(bl>>i)&1:(bh>>(i-64))&1; if(bit){rl^=al;rh^=ah;}
    uint64_t c=ah>>63; ah=(ah<<1)|(al>>63); al=(al<<1)^(c?0x87:0); }
  return _mm_set_epi64x((long long)rh,(long long)rl);
}
