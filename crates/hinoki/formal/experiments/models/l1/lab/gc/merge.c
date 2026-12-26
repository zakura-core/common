// gc.c: exhaustive checks of the positional general-position hypotheses of hall-exceptional.md section 5.
//  mode "theta c kmax inv": all square minors of size <= kmax of Theta_c (inv=0) or of Theta_c^{-1} (inv=1),
//      Theta_c[P,y] = prod_{b<c} (1 + W_b(y) + W_{b+3}(8P)),  P, y in [2^c, 2^(c+1)),  W_b(p) = S_b(alpha_p).
//      Minor Theta_c[R,S] != 0  <=>  {b(P): P in R} u {c(y): y in shell \ S} is a basis of E_c.
//      Minor Theta_c^{-1}[S,R] != 0 <=> {c(y): y in S} u {b(P): P in shell \ R} is a basis of E_c.
//  mode "gc2": for every D = P xor P' in [1,2^14): all 12869 minors of the 8x8 transition matrix
//      M[i][i'] = prod_{b<3} (1 + W_b(8D + i) + W_b(i'))   (a(8P'+i) = sum_i' M[i][i'] a(8P+i'), depends on D only).
// build: gcc -O3 -march=native -fopenmp -o gc gc.c
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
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
  F u=_mm_clmulepi64_si128(hi,P,0x01);
  lo=_mm_xor_si128(lo,_mm_slli_si128(u,8));
  F h2=_mm_xor_si128(hi,_mm_srli_si128(u,8));
  F v=_mm_clmulepi64_si128(h2,P,0x00);
  return _mm_xor_si128(lo,v);
}
static F finv(F a){ F r=fone(); F s=a; for(int i=1;i<128;i++){ s=fmul(s,s); r=fmul(r,s);} return r; }
static inline F fbits(uint64_t x){return _mm_set_epi64x(0,(long long)x);}
#define MAXLOG 20
static F norm[MAXLOG], ninv[MAXLOG];
static void basis_init(void){ for(int i=0;i<MAXLOG;i++){ F v=fbits(1ULL<<i); for(int j=0;j<i;j++) v=fmul(v,fadd(v,norm[j])); norm[i]=v; ninv[i]=finv(v);} }
static F Wv(int b,uint64_t p){ F point=fbits(p); for(int j=0;j<b;j++) point=fmul(point,fadd(point,norm[j])); return fmul(point,ninv[b]); }


// merge.c: the 32 shell-4 points (rows y in [16,32): (X_k(alpha_y))_k ; octets P in [16,32): (X_{8k}(alpha_{8P}))_k) restricted to K,
// modulo L = span(delta_0..delta_3)|K.  E_4|K = {(v|[0,16), v|[4,16))}, so the quotient is v -> (v_4..v_15) in F^12.
// Check: all C(32,12) maximal minors of the 32 x 12 matrix are nonzero  <=>  any 12 shell-4 points are independent on K modulo L.
// Also verifies the structural facts used: X_k(alpha_y) = X_{k-16}(alpha_y) for k in [16,32) (same for octets), zero for k >= 32.
#define NR 32
#define NC 12
static F A[NR][NC]; static long binom[40][14]; static long cnt12, zero12; 
static F Xk(int k,uint64_t p){ F t=fone(); for(int b=0;b<8;b++) if((k>>b)&1) t=fmul(t,Wv(b,p)); return t; }
static F X8k(int k,uint64_t p){ F t=fone(); for(int b=0;b<8;b++) if((k>>b)&1) t=fmul(t,Wv(b+3,p)); return t; }
static void rec(int d,int start,const F*Dprev,F**tabs,int*rows,long*c,long*z){
  int m=d+1; long cnt=binom[NC][m]; F*Dc=tabs[m];
  for(int r=start;r<=NR-(NC-d);r++){
    rows[d]=r; const F*th=A[r];
    int S[14]; for(int i=0;i<m;i++) S[i]=i;
    for(long rank=0;rank<cnt;rank++){
      F v;
      if(m==1) v=th[S[0]];
      else { long suf=0,pre=0; long prearr[14]; for(int i=0;i<m;i++){ prearr[i]=pre; pre+=binom[S[i]][i+1]; }
        v=fz(); for(int i=m-1;i>=0;i--){ v=fadd(v,fmul(th[S[i]],Dprev[prearr[i]+suf])); suf+=binom[S[i]][i]; } }
      Dc[rank]=v;
      int i=0; while(i<m-1 && S[i]+1==S[i+1]){ S[i]=i; i++; } S[i]++;
    }
    if(m==NC){ (*c)++; if(fis0(Dc[0])){ (*z)++; 
      #pragma omp critical
      { printf("  DEPENDENT 12-set:"); for(int i=0;i<NC;i++) printf(" %s%d",rows[i]<16?"c":"b",16+(rows[i]&15)); printf("\n"); } } }
    else rec(m,r+1,Dc,tabs,rows,c,z);
  }
}
int main(int argc,char**argv){
  basis_init(); for(int i=0;i<40;i++){ binom[i][0]=1; for(int j=1;j<14;j++) binom[i][j]= i==0?0: binom[i-1][j-1]+binom[i-1][j]; }
  long bad=0;
  for(int i=0;i<16;i++){ uint64_t y=16+i, p=8*(16+(uint64_t)i);
    for(int k=0;k<256;k++){ F a=Xk(k,y), b=X8k(k,p);
      if(k>=32){ if(!fis0(a)||!fis0(b)) bad++; }
      else if(k>=16){ F a0=Xk(k-16,y), b0=X8k(k-16,p); if(!fis0(fadd(a,a0))||!fis0(fadd(b,b0))) bad++; } }
    for(int k=4;k<16;k++){ A[i][k-4]=Xk(k,y); A[16+i][k-4]=X8k(k,p); } }
  printf("structural check (shell-4 points have the form (v,v,0,...)): violations %ld\n",bad);
  if(argc>1){ for(int k=0;k<NC;k++) A[5][k]=fadd(A[3][k],A[20][k]); printf("NEGATIVE CONTROL: c21 := c19 + b20\n"); }
  long c=0,z=0;
  #pragma omp parallel for schedule(dynamic,1) reduction(+:c,z)
  for(int r0=0;r0<=NR-NC;r0++){
    F*tabs[14]; for(int m=1;m<=NC;m++) tabs[m]=aligned_alloc(64,((size_t)binom[NC][m]+4)*sizeof(F)); int rows[14];
    rows[0]=r0; for(int s=0;s<NC;s++) tabs[1][s]=A[r0][s];
    rec(1,r0+1,tabs[1],tabs,rows,&c,&z);
  }
  printf("MERGE: maximal minors of the 32 x 12 matrix (shell-4 points modulo span(delta_0..delta_3) on K): %ld (C(32,12) = 225792840), vanishing %ld\n",c,z);
  return 0; }
