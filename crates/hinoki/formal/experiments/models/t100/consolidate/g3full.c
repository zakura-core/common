/* Consolidation check of the corrected EXH-G3 (t100-review 2.2), written from the Rust source
   (binary_field.rs: GF(2^128) mod x^128+x^7+x^2+x+1; commitment.rs NovelBasis), sharing no code with
   t100/gp or t100/review.  Build: gcc -O3 -march=native -fopenmp g3full.c -o g3full
   Statement checked, by direct determinants over ALL triples (no reduction formula):
   among the 1,277 pairwise distinct nonzero class vectors (a,b,ab) of level 6
   (rows: a=W_6(y), b=W_7(y), class y>>6 in 1..1023; octets: a=W_9(8P), b=W_10(8P), class P>>6 in 1..255;
   row class 1 = octet class 1), a triple is linearly dependent iff all three are among the four
   vectors of the classes 2,3 (points in [128,256)). Also re-checks that W_b is constant on classes. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <wmmintrin.h>
#include <emmintrin.h>
typedef __m128i gf;
static inline gf gmul(gf a, gf b){
  __m128i t0=_mm_clmulepi64_si128(a,b,0x00), t3=_mm_clmulepi64_si128(a,b,0x11);
  __m128i t1=_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x10),_mm_clmulepi64_si128(a,b,0x01));
  __m128i lo=_mm_xor_si128(t0,_mm_slli_si128(t1,8)), hi=_mm_xor_si128(t3,_mm_srli_si128(t1,8));
  /* reduce hi*x^128 with x^128 = x^7+x^2+x+1 (0x87) */
  const __m128i R=_mm_set_epi64x(0,0x87);
  __m128i h1=_mm_clmulepi64_si128(hi,R,0x01);            /* hi.high * 0x87 -> bits 64.. */
  __m128i h0=_mm_clmulepi64_si128(hi,R,0x00);            /* hi.low  * 0x87 -> bits 0..  */
  lo=_mm_xor_si128(lo,h0); lo=_mm_xor_si128(lo,_mm_slli_si128(h1,8));
  __m128i ov=_mm_srli_si128(h1,8);                        /* overflow above bit 127 */
  lo=_mm_xor_si128(lo,_mm_clmulepi64_si128(ov,R,0x00));
  return lo;
}
static inline gf gx(gf a, gf b){return _mm_xor_si128(a,b);}
static inline int gz(gf a){return _mm_movemask_epi8(_mm_cmpeq_epi8(a,_mm_setzero_si128()))==0xFFFF;}
static inline int geq(gf a, gf b){return gz(gx(a,b));}
static gf fromu(uint64_t v){return _mm_set_epi64x(0,(long long)v);}
static gf gpow_inv(gf a){ /* a^(2^128-2) */
  gf r=fromu(1), base=a; /* exponent = 2^128-2 : bits 1..127 set */
  base=gmul(base,base);
  for(int i=1;i<128;i++){ r=gmul(r,base); base=gmul(base,base);} return r; }
#define LOG 11
static gf norm[LOG], inv[LOG];
static gf W(int b, uint64_t point){ gf v=fromu(point); for(int i=0;i<b;i++) v=gmul(v,gx(v,norm[i])); return gmul(v,inv[b]); }
typedef struct { gf a,b,ab; int kind,cls; } vec;
int main(void){
  for(int i=0;i<LOG;i++){ gf v=fromu(1ull<<i); for(int j=0;j<i;j++) v=gmul(v,gx(v,norm[j])); norm[i]=v; inv[i]=gpow_inv(v);
    if(!geq(gmul(v,inv[i]),fromu(1))){printf("inverse self-test FAILED\n");return 1;} }
  /* field self-test: x^127 * x = x^7+x^2+x+1 ; associativity/distributivity on pseudo-random elements */
  { gf x127=_mm_set_epi64x((long long)(1ull<<63),0); gf r=gmul(x127,fromu(2));
    if(!geq(r,fromu(0x87))){printf("reduction self-test FAILED\n");return 1;}
    uint64_t s=88172645463325252ull; int bad=0;
    for(int t=0;t<100000;t++){ uint64_t w[6]; for(int k=0;k<6;k++){s^=s<<13;s^=s>>7;s^=s<<17;w[k]=s;}
      gf a=_mm_set_epi64x(w[0],w[1]),b=_mm_set_epi64x(w[2],w[3]),c=_mm_set_epi64x(w[4],w[5]);
      if(!geq(gmul(gmul(a,b),c),gmul(a,gmul(b,c)))) bad++;
      if(!geq(gmul(a,gx(b,c)),gx(gmul(a,b),gmul(a,c)))) bad++;
      if(!geq(gmul(a,b),gmul(b,a))) bad++; }
    printf("field self-tests: %d failures in 300000 identities\n",bad); if(bad) return 1; }
  /* W_b(2^b)=1, W_b constant on classes y>>b and zero iff class 0 (sampled exhaustively for the b used) */
  { long bad=0;
    for(int b=6;b<=7;b++) for(uint64_t y=0;y<(1u<<16);y++){ gf w=W(b,y), w0=W(b,(y>>b)<<b); if(!geq(w,w0)) bad++; if(gz(w)!=((y>>b)==0)) bad++; }
    for(int b=9;b<=10;b++) for(uint64_t P=0;P<(1u<<14);P++){ gf w=W(b,8*P), w0=W(b,8*((P>>(b-3))<<(b-3))); if(!geq(w,w0)) bad++; if(gz(w)!=((P>>(b-3))==0)) bad++; }
    printf("class-constancy / zero-set checks (W_6,W_7 on 2^16 rows; W_9,W_10 on 2^14 octets): %ld failures\n",bad);
    printf("W_6(64)=1:%d W_7(128)=1:%d W_9(8*64)=1:%d W_10(8*128)=1:%d\n",geq(W(6,64),fromu(1)),geq(W(7,128),fromu(1)),geq(W(9,512),fromu(1)),geq(W(10,1024),fromu(1))); }
  static vec V[1300]; int n=0;
  for(int c=1;c<1024;c++){ V[n].a=W(6,64ull*c); V[n].b=W(7,64ull*c); V[n].ab=gmul(V[n].a,V[n].b); V[n].kind=0; V[n].cls=c; n++; }
  int nrow=n, coinc=0;
  for(int c=1;c<256;c++){ vec v; v.a=W(9,512ull*c); v.b=W(10,512ull*c); v.ab=gmul(v.a,v.b); v.kind=1; v.cls=c;
    int dup=-1; for(int i=0;i<nrow;i++) if(geq(V[i].a,v.a)&&geq(V[i].b,v.b)) dup=i;
    if(dup>=0){ coinc++; printf("octet class %d has the class vector of row class %d\n",c,V[dup].cls); } else V[n++]=v; }
  printf("distinct nonzero class vectors: %d (rows %d, octets added %d, coincidences %d)\n",n,nrow,n-nrow,coinc);
  { long eq=0, za=0; for(int i=0;i<n;i++){ if(gz(V[i].a)) za++; for(int j=i+1;j<n;j++) if(geq(V[i].a,V[j].a)) eq++; }
    printf("pairs with equal a: %ld ; vectors with a=0: %ld\n",eq,za); }
  long ntrip=0, ndep=0, nprop=0;
  #pragma omp parallel for schedule(dynamic,8) reduction(+:ntrip,ndep,nprop)
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){
    gf n0=gx(gmul(V[i].b,V[j].ab),gmul(V[i].ab,V[j].b));
    gf n1=gx(gmul(V[i].ab,V[j].a),gmul(V[i].a,V[j].ab));
    gf n2=gx(gmul(V[i].a,V[j].b),gmul(V[i].b,V[j].a));
    if(gz(n0)&&gz(n1)&&gz(n2)) nprop++;
    for(int k=j+1;k<n;k++){ gf d=gx(gx(gmul(n0,V[k].a),gmul(n1,V[k].b)),gmul(n2,V[k].ab)); ntrip++;
      if(gz(d)){ ndep++;
        #pragma omp critical
        printf("dependent triple: %s%d %s%d %s%d\n",V[i].kind?"octet":"row",V[i].cls,V[j].kind?"octet":"row",V[j].cls,V[k].kind?"octet":"row",V[k].cls); } } }
  printf("proportional pairs: %ld\n",nprop);
  printf("triples checked: %ld ; dependent: %ld\n",ntrip,ndep);
  return 0;
}
