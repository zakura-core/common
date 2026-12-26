// Rank experiment for the unsalted-leaf entropy condition (*) of Hinoki BEEP + compact mask.
// Structure-faithful model of crates/hinoki/src/pcs/beep/{mod.rs,compact_mask.rs}:
//  - F = GF(2^128) mod x^128+x^7+x^2+x+1, novel basis as in commitment.rs NovelBasis
//  - compact mixer: per final lane partial Fisher-Yates over pads j with j%FL != lane, nonzero scales
//    (randomness from a local PRNG instead of BLAKE2Xs; challenges/positions also from the PRNG)
//  - every clear BEEP disclosure as an F-linear functional on the message, pulled back to the pads.
// Parameters are generic: PL (packed_log), L0 (lanes_log level 0 = 4), L1 (second fold log), rate logs.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <wmmintrin.h>
#include <emmintrin.h>
#include <smmintrin.h>
#include <omp.h>

typedef __m128i F;
static inline F fz(void){return _mm_setzero_si128();}
static inline F fone(void){return _mm_set_epi64x(0,1);}
static inline F fadd(F a,F b){return _mm_xor_si128(a,b);}
static inline int fis0(F a){return _mm_testz_si128(a,a);}
static inline F fmul(F a,F b){
  F t0=_mm_clmulepi64_si128(a,b,0x00);
  F t1=_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x10),_mm_clmulepi64_si128(a,b,0x01));
  F t2=_mm_clmulepi64_si128(a,b,0x11);
  F lo=_mm_xor_si128(t0,_mm_slli_si128(t1,8));
  F hi=_mm_xor_si128(t2,_mm_srli_si128(t1,8));
  const F P=_mm_set_epi64x(0,0x87);
  F u=_mm_clmulepi64_si128(hi,P,0x01);           // hi.high * 0x87
  lo=_mm_xor_si128(lo,_mm_slli_si128(u,8));
  F h2=_mm_xor_si128(hi,_mm_srli_si128(u,8));    // low 64 bits matter
  F v=_mm_clmulepi64_si128(h2,P,0x00);
  return _mm_xor_si128(lo,v);
}
static F finv(F a){ // a^(2^128-2)
  F r=fone(); F s=a;
  for(int i=1;i<128;i++){ s=fmul(s,s); r=fmul(r,s);} return r;
}
static inline F fbits(uint64_t x){return _mm_set_epi64x(0,(long long)x);}

static uint64_t rs[2];
static uint64_t rnd64(void){ // xoroshiro128+
  uint64_t s0=rs[0],s1=rs[1],r=s0+s1; s1^=s0;
  rs[0]=((s0<<24)|(s0>>40))^s1^(s1<<16); rs[1]=(s1<<37)|(s1>>27); return r; }
static void seedrng(uint64_t s){ rs[0]=s*0x9E3779B97F4A7C15ULL+1; rs[1]=s^0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++)rnd64(); }
static F frand(void){ uint64_t a=rnd64(),b=rnd64(); return _mm_set_epi64x((long long)a,(long long)b); }
static F frandnz(void){ F x; do x=frand(); while(fis0(x)); return x; }

#define MAXLOG 20
static F norm[MAXLOG], ninv[MAXLOG];
static void basis_init(void){
  for(int i=0;i<MAXLOG;i++){ F v=fbits(1ULL<<i); for(int j=0;j<i;j++) v=fmul(v,fadd(v,norm[j])); norm[i]=v; ninv[i]=finv(v);} }
static void basis_at(int log,F point,F w,F*out){
  out[0]=w; F value=point; size_t len=1;
  for(int i=0;i<log;i++){ F n=fmul(value,ninv[i]); for(size_t j=0;j<len;j++) out[len+j]=fmul(out[j],n); len*=2; value=fmul(value,fadd(value,norm[i])); }
}
// interleaved_evaluation_weights(basis, log, lanes_log, z): out[i*lanes+j] = B_i(z^lanes) z^j
static void iew(int log,int lanes_log,F z,F*out){
  int lanes=1<<lanes_log; F lp=z; for(int i=0;i<lanes_log;i++) lp=fmul(lp,lp);
  size_t n=(size_t)1<<(log-lanes_log); F*outer=malloc(n*sizeof(F)); basis_at(log-lanes_log,lp,fone(),outer);
  F pw[64]; F p=fone(); for(int j=0;j<lanes;j++){pw[j]=p;p=fmul(p,z);}
  for(size_t i=0;i<n;i++) for(int j=0;j<lanes;j++) out[i*lanes+j]=fmul(outer[i],pw[j]);
  free(outer);
}
static int rank_small(F*M,int r,int c){ // M r x c, destroys
  int rk=0; for(int col=0;col<c&&rk<r;col++){ int p=-1; for(int i=rk;i<r;i++) if(!fis0(M[i*c+col])){p=i;break;} if(p<0)continue;
    if(p!=rk) for(int j=0;j<c;j++){F t=M[p*c+j];M[p*c+j]=M[rk*c+j];M[rk*c+j]=t;}
    F iv=finv(M[rk*c+col]); for(int i=rk+1;i<r;i++){ F f=fmul(M[i*c+col],iv); if(fis0(f))continue; for(int j=col;j<c;j++) M[i*c+j]=fadd(M[i*c+j],fmul(f,M[rk*c+j])); } rk++; }
  return rk; }
// Lemma-X experiment: n evaluation functionals at random distinct level-0 positions (< 2^17),
// restricted to coefficient indices I = [0,W) minus random holes (each index a hole with prob rho). rank == n ?
int main(int argc,char**argv){
  int n=37,W=128,trials=2000,mode=0; double rho=0.116; uint64_t seed=1; int npos=1<<17;
  for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-n"))n=atoi(argv[++i]); else if(!strcmp(argv[i],"-W"))W=atoi(argv[++i]); else if(!strcmp(argv[i],"-rho"))rho=atof(argv[++i]);
    else if(!strcmp(argv[i],"-trials"))trials=atoi(argv[++i]); else if(!strcmp(argv[i],"-seed"))seed=strtoull(argv[++i],0,10); else if(!strcmp(argv[i],"-mode"))mode=atoi(argv[++i]); else if(!strcmp(argv[i],"-npos"))npos=atoi(argv[++i]); }
  basis_init(); seedrng(seed); int lg=0; while((1<<lg)<W) lg++;
  F*M=aligned_alloc(16,(size_t)n*W*sizeof(F)); F*row=aligned_alloc(16,(size_t)(1<<lg)*sizeof(F)); int*pos=malloc(n*sizeof(int)); int*keep=malloc(W*sizeof(int));
  long fail=0, defsum=0, small=0; int hist[64]={0};
  for(int t=0;t<trials;t++){
    int c=0; while(c<n){ int p=(int)(rnd64()%(uint64_t)npos); if(mode==3 && p<128) continue; if(mode==1 && c%2==1) p=pos[c-1]^1; if(mode==2 && c%4) p=pos[c-c%4]^(c%4); int dup=0; for(int i=0;i<c;i++) if(pos[i]==p)dup=1; if(!dup)pos[c++]=p; }
    int nk=0; for(int i=0;i<W;i++) if((double)(rnd64()>>11)/9007199254740992.0>=rho) keep[nk++]=i;
    if(nk<n){ small++; continue; }
    for(int r=0;r<n;r++){ basis_at(lg,fbits((uint64_t)pos[r]),fone(),row); for(int j=0;j<nk;j++) M[r*nk+j]=row[keep[j]]; }
    int rk=rank_small(M,n,nk); if(rk<n){ fail++; defsum+=n-rk; if(n-rk<64)hist[n-rk]++; }
  }
  printf("n=%d W=%d rho=%.3f mode=%d trials=%d skipped(|I|<n)=%ld rank-deficient=%ld (total deficiency %ld)",n,W,rho,mode,trials,small,fail,defsum);
  for(int i=1;i<8;i++) if(hist[i]) printf(" def%d:%d",i,hist[i]); printf("\n"); return 0; }
