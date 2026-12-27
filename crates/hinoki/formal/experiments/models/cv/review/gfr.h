// reviewer's own GF(2^128) arithmetic: F_2[X]/(X^128+X^7+X^2+X+1); element = two uint64 limbs (lo, hi).
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <wmmintrin.h>
#include <smmintrin.h>
typedef struct { uint64_t lo, hi; } F;
static inline F fz(void){ F r={0,0}; return r; }
static inline F fone(void){ F r={1,0}; return r; }
static inline F fadd(F a, F b){ F r={a.lo^b.lo,a.hi^b.hi}; return r; }
static inline int fis0(F a){ return (a.lo|a.hi)==0; }
static inline int feq(F a,F b){ return a.lo==b.lo && a.hi==b.hi; }
// schoolbook 64x64 carryless via pclmul, then two-step reduction written with shifts (not clmul) for independence
static inline void clmul64(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi){
  __m128i r=_mm_clmulepi64_si128(_mm_set_epi64x(0,(long long)a),_mm_set_epi64x(0,(long long)b),0);
  *lo=(uint64_t)_mm_cvtsi128_si64(r); *hi=(uint64_t)_mm_extract_epi64(r,1);
}
static inline F fmul(F a, F b){
  uint64_t z0,z1,z2,z3,t0,t1,u0,u1;
  clmul64(a.lo,b.lo,&z0,&z1); clmul64(a.hi,b.hi,&z2,&z3);
  clmul64(a.lo^a.hi,b.lo^b.hi,&t0,&t1);       // Karatsuba middle
  t0^=z0^z2; t1^=z1^z3; z1^=t0; z2^=t1;
  // reduce: X^128 = X^7+X^2+X+1. fold z3 then z2.
  // word w at position 64*k contributes w*(X^7+X^2+X+1) at position 64*(k-2)
  u0 = z3 ^ (z3<<1) ^ (z3<<2) ^ (z3<<7);            // low part -> into z1
  u1 = (z3>>63) ^ (z3>>62) ^ (z3>>57);              // carry -> into z2
  z1 ^= u0; z2 ^= u1;
  u0 = z2 ^ (z2<<1) ^ (z2<<2) ^ (z2<<7);
  u1 = (z2>>63) ^ (z2>>62) ^ (z2>>57);
  z0 ^= u0; z1 ^= u1;
  F r={z0,z1}; return r;
}
static F fmul_ref(F a, F b){ // bit-serial reference
  F r=fz();
  for(int i=127;i>=0;i--){
    uint64_t top=r.hi>>63; r.hi=(r.hi<<1)|(r.lo>>63); r.lo<<=1; if(top) r.lo^=0x87;
    uint64_t bit = i<64 ? (b.lo>>i)&1 : (b.hi>>(i-64))&1;
    if(bit){ r.lo^=a.lo; r.hi^=a.hi; }
  } return r;
}
static F finv(F a){ F r=fone(), p=fmul(a,a); for(int i=1;i<128;i++){ r=fmul(r,p); p=fmul(p,p);} return r; }
static uint64_t rs_state=0x9E3779B97F4A7C15ULL;
static uint64_t rnd64(void){ uint64_t z=(rs_state+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static F frand(void){ F r={rnd64(),rnd64()}; return r; }
// in-place row echelon on an R x C matrix (row-major). returns rank; pivcol[r] = pivot column of row r of the echelon form.
// if T != NULL (R x R, identity on entry) the same row operations are applied to it (so T*A_original = echelon).
static int echelon(F *A, int R, int C, F *T, int *pivcol){
  int rank=0;
  for(int c=0;c<C && rank<R;c++){
    int p=-1; for(int r=rank;r<R;r++) if(!fis0(A[(size_t)r*C+c])){p=r;break;}
    if(p<0) continue;
    if(p!=rank){ for(int j=0;j<C;j++){F t=A[(size_t)p*C+j];A[(size_t)p*C+j]=A[(size_t)rank*C+j];A[(size_t)rank*C+j]=t;}
      if(T) for(int j=0;j<R;j++){F t=T[(size_t)p*R+j];T[(size_t)p*R+j]=T[(size_t)rank*R+j];T[(size_t)rank*R+j]=t;} }
    F inv=finv(A[(size_t)rank*C+c]);
    for(int j=c;j<C;j++) A[(size_t)rank*C+j]=fmul(A[(size_t)rank*C+j],inv);
    if(T) for(int j=0;j<R;j++) T[(size_t)rank*R+j]=fmul(T[(size_t)rank*R+j],inv);
    for(int r=rank+1;r<R;r++){ F f=A[(size_t)r*C+c]; if(fis0(f)) continue;
      for(int j=c;j<C;j++) A[(size_t)r*C+j]=fadd(A[(size_t)r*C+j],fmul(f,A[(size_t)rank*C+j]));
      if(T) for(int j=0;j<R;j++) T[(size_t)r*R+j]=fadd(T[(size_t)r*R+j],fmul(f,T[(size_t)rank*R+j])); }
    if(pivcol) pivcol[rank]=c;
    rank++;
  }
  return rank;
}
