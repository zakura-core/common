// own field code for the review: GF(2)[t]/(t^128+t^7+t^2+t+1), from_bits = identity (binary_field.rs l.14, 245-250)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
typedef __m128i F;
static inline F Z(void){return _mm_setzero_si128();}
static inline F ONE(void){return _mm_set_epi64x(0,1);}
static inline F fb(uint64_t v){return _mm_set_epi64x(0,(long long)v);}
static inline int is0(F a){return _mm_testz_si128(a,a);}
static inline F add(F a,F b){return _mm_xor_si128(a,b);}
static inline int eq(F a,F b){return is0(add(a,b));}
static inline F mul(F a,F b){
  // schoolbook 2x2 clmul, then fold the high 128 bits twice with 0x87
  __m128i lo=_mm_clmulepi64_si128(a,b,0x00), hi=_mm_clmulepi64_si128(a,b,0x11);
  __m128i m=_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x01),_mm_clmulepi64_si128(a,b,0x10));
  lo=_mm_xor_si128(lo,_mm_slli_si128(m,8)); hi=_mm_xor_si128(hi,_mm_srli_si128(m,8));
  const __m128i P=_mm_set_epi64x(0,0x87);
  __m128i h1=_mm_clmulepi64_si128(hi,P,0x01); // hi.high64*0x87 -> bits 64..(64+71)
  __m128i h0=_mm_clmulepi64_si128(hi,P,0x00); // hi.low64*0x87 -> bits 0..71
  lo=_mm_xor_si128(lo,h0); lo=_mm_xor_si128(lo,_mm_slli_si128(h1,8));
  __m128i ov=_mm_srli_si128(h1,8);            // overflow beyond bit 128 (at most 8 bits)
  lo=_mm_xor_si128(lo,_mm_clmulepi64_si128(ov,P,0x00));
  return lo;
}
static F inv(F a){F r=ONE(),s=mul(a,a);for(int i=1;i<128;i++){r=mul(r,s);s=mul(s,s);}return r;}
static uint64_t RS=88172645463325252ULL;
static uint64_t r64(void){RS^=RS<<13;RS^=RS>>7;RS^=RS<<17;return RS*0x2545F4914F6CDD1DULL;}
static F frand(void){return _mm_set_epi64x((long long)r64(),(long long)r64());}
static F NRM[20],NIN[20];
static void binit(void){ // NovelBasis::new, commitment.rs l.271-285
  for(int i=0;i<17;i++){F v=fb(1ULL<<i);for(int j=0;j<i;j++)v=mul(v,add(v,NRM[j]));NRM[i]=v;NIN[i]=inv(v);}
}
// W[b] = normalised subspace polynomial values of a point, b<nb  (commitment.rs l.291-300)
static void wvals(F pt,int nb,F*W){F v=pt;for(int i=0;i<nb;i++){W[i]=mul(v,NIN[i]);v=mul(v,add(v,NRM[i]));}}
static void selftest(void){
  F x64=mul(fb(1ULL<<63),fb(2)); if(!eq(mul(x64,x64),fb(0x87))){puts("FIELD FAIL");exit(1);}
  // x^127 * x^2 = x^129 = x*(0x87)
  F x127=_mm_set_epi64x((long long)(1ULL<<63),0); if(!eq(mul(x127,fb(4)),fb(0x87<<1))){puts("FIELD FAIL2");exit(1);}
  for(int i=0;i<50;i++){F a=frand(),b=frand(),c=frand(); if(!eq(mul(a,inv(a)),ONE())||!eq(mul(a,add(b,c)),add(mul(a,b),mul(a,c)))||!eq(mul(mul(a,b),c),mul(a,mul(b,c)))){puts("FIELD FAIL3");exit(1);}}
  binit(); F W[17];
  for(int b=0;b<17;b++){ wvals(fb(1ULL<<b),17,W); if(!eq(W[b],ONE())){puts("BASIS FAIL1");exit(1);} for(int c=b+1;c<17;c++) if(!is0(W[c])){puts("BASIS FAIL2");exit(1);} }
  // W_b vanishes on V_b = {p<2^b}; F2-linearity on random pairs
  for(int t=0;t<200;t++){uint64_t p=r64()&0x1ffff,q=r64()&0x1ffff;F A[17],B[17],C[17];wvals(fb(p),17,A);wvals(fb(q),17,B);wvals(fb(p^q),17,C);
    for(int b=0;b<17;b++){ if(!eq(add(A[b],B[b]),C[b])){puts("LIN FAIL");exit(1);} if((p>>b)==0&&!is0(A[b])){puts("KER FAIL");exit(1);} if((p>>b)==1&&!eq(A[b],ONE())){puts("ONE FAIL");exit(1);} if((p>>b)!=0&&is0(A[b])){puts("NZ FAIL");exit(1);} } }
}
// c(y)_k, k<256 ; b(P)_k = X_{8k}(alpha_{8P}) ; a(p)_l, l<8
static void cvec(uint32_t y,F*o){F W[8];wvals(fb(y),8,W);o[0]=ONE();int len=1;for(int i=0;i<8;i++){for(int j=0;j<len;j++)o[len+j]=mul(o[j],W[i]);len*=2;}}
static void bvec(uint32_t P,F*o){F W[11];wvals(fb(8ULL*P),11,W);o[0]=ONE();int len=1;for(int i=0;i<8;i++){for(int j=0;j<len;j++)o[len+j]=mul(o[j],W[i+3]);len*=2;}}
static void avec(uint32_t p,F*o){F W[3];wvals(fb(p),3,W);o[0]=ONE();int len=1;for(int i=0;i<3;i++){for(int j=0;j<len;j++)o[len+j]=mul(o[j],W[i]);len*=2;}}
// generic rank / echelon on small dense matrices (rows x cols, row-major), in place; returns rank; piv[r]=pivot col
static int echelon(F*M,int rows,int cols,int*piv){
  int r=0; for(int c=0;c<cols&&r<rows;c++){ int p=-1; for(int i=r;i<rows;i++) if(!is0(M[i*cols+c])){p=i;break;} if(p<0)continue;
    if(p!=r) for(int k=0;k<cols;k++){F t=M[r*cols+k];M[r*cols+k]=M[p*cols+k];M[p*cols+k]=t;}
    F iv=inv(M[r*cols+c]); for(int k=c;k<cols;k++) M[r*cols+k]=mul(M[r*cols+k],iv);
    for(int i=0;i<rows;i++){ if(i==r)continue; F f=M[i*cols+c]; if(is0(f))continue; for(int k=c;k<cols;k++) M[i*cols+k]=add(M[i*cols+k],mul(f,M[r*cols+k])); }
    if(piv)piv[r]=c; r++; }
  return r; }
