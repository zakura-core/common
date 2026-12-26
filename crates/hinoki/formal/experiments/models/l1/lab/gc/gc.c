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

static int n; static F *TH; static long binom[130][18];
typedef struct { long count, zeros; } Stat;
static int kmax;
// DFS over row subsets; Dprev: minors of the chosen rows (depth d) over all column d-subsets (colex rank)
static void rec(int d,int start,const F*Dprev,F**tabs,Stat*st,int*rows){
  int m=d+1; long cnt=binom[n][m]; F*Dc=tabs[m];
  for(int r=start;r<n;r++){
    rows[d]=r; const F*th=TH+(size_t)r*n;
    int S[18]; for(int i=0;i<m;i++) S[i]=i;
    for(long rank=0;rank<cnt;rank++){
      F v;
      if(m==1) v=th[S[0]];
      else { long suf=0; long pre=0; long prearr[18]; for(int i=0;i<m;i++){ prearr[i]=pre; pre+=binom[S[i]][i+1]; }
        v=fz(); for(int i=m-1;i>=0;i--){ v=fadd(v,fmul(th[S[i]],Dprev[prearr[i]+suf])); suf+=binom[S[i]][i]; } }
      Dc[rank]=v;
      if(fis0(v)){ st[m].zeros++; if(st[m].zeros<=5){
        #pragma omp critical
        { printf("  VANISHING minor size %d rows:",m); for(int i=0;i<m;i++) printf(" %d",rows[i]); printf(" cols:"); for(int i=0;i<m;i++) printf(" %d",S[i]); printf("\n"); } } }
      // next colex subset
      int i=0; while(i<m-1 && S[i]+1==S[i+1]){ S[i]=i; i++; } S[i]++;
    }
    st[m].count+=cnt;
    if(m<kmax && r+1<n) rec(m,r+1,Dc,tabs,st,rows);
  }
}
static void invert(F*Mx,int nn){ F*A=malloc((size_t)nn*2*nn*sizeof(F)); for(int i=0;i<nn;i++) for(int j=0;j<2*nn;j++) A[(size_t)i*2*nn+j]= j<nn? Mx[(size_t)i*nn+j]: (j-nn==i?fone():fz());
  for(int c=0;c<nn;c++){ int p=-1; for(int i=c;i<nn;i++) if(!fis0(A[(size_t)i*2*nn+c])){p=i;break;} if(p<0){ printf("SINGULAR\n"); exit(1);} 
    if(p!=c) for(int j=0;j<2*nn;j++){ F t=A[(size_t)p*2*nn+j]; A[(size_t)p*2*nn+j]=A[(size_t)c*2*nn+j]; A[(size_t)c*2*nn+j]=t; }
    F iv=finv(A[(size_t)c*2*nn+c]); for(int j=0;j<2*nn;j++) A[(size_t)c*2*nn+j]=fmul(A[(size_t)c*2*nn+j],iv);
    for(int i=0;i<nn;i++){ if(i==c) continue; F f=A[(size_t)i*2*nn+c]; if(fis0(f)) continue; for(int j=0;j<2*nn;j++) A[(size_t)i*2*nn+j]=fadd(A[(size_t)i*2*nn+j],fmul(f,A[(size_t)c*2*nn+j])); } }
  for(int i=0;i<nn;i++) for(int j=0;j<nn;j++) Mx[(size_t)i*nn+j]=A[(size_t)i*2*nn+nn+j]; free(A); }
static void run_minors(const char*label){
  Stat tot[18]; memset(tot,0,sizeof tot);
  #pragma omp parallel
  { Stat st[18]; memset(st,0,sizeof st); F*tabs[18]; for(int m=1;m<=kmax;m++) tabs[m]=aligned_alloc(64,((size_t)binom[n][m]+4)*sizeof(F)); int rows[18];
    #pragma omp for schedule(dynamic,1)
    for(int r0=0;r0<n;r0++){
      // first row fixed = r0
      rows[0]=r0; const F*th=TH+(size_t)r0*n; for(int s=0;s<n;s++){ tabs[1][s]=th[s]; if(fis0(th[s])){ st[1].zeros++; printf("  VANISHING entry %d %d\n",r0,s);} } st[1].count+=n;
      if(kmax>1 && r0+1<n) rec(1,r0+1,tabs[1],tabs,st,rows);
    }
    #pragma omp critical
    for(int m=1;m<=kmax;m++){ tot[m].count+=st[m].count; tot[m].zeros+=st[m].zeros; }
  }
  long c=0,z=0; for(int m=1;m<=kmax;m++){ printf("  %s size %d: minors %ld vanishing %ld (expected count C(%d,%d)^2 = %.0f)\n",label,m,tot[m].count,tot[m].zeros,n,m,(double)binom[n][m]*(double)binom[n][m]); c+=tot[m].count; z+=tot[m].zeros; }
  printf("%s TOTAL sizes 1..%d: minors %ld vanishing %ld\n",label,kmax,c,z); fflush(stdout);
}
int main(int argc,char**argv){
  basis_init(); for(int i=0;i<130;i++){ binom[i][0]=1; for(int j=1;j<18;j++) binom[i][j]= i==0?0: binom[i-1][j-1]+binom[i-1][j]; }
  if(argc>=5 && !strcmp(argv[1],"theta")){
    int c=atoi(argv[2]); kmax=atoi(argv[3]); int inv=atoi(argv[4]); n=1<<c; if(kmax>n) kmax=n; if(kmax>17){ fprintf(stderr,"kmax\n"); return 1; }
    TH=aligned_alloc(64,(size_t)n*n*sizeof(F));
    for(int P=0;P<n;P++) for(int y=0;y<n;y++){ F t=fone(); for(int b=0;b<c;b++) t=fmul(t,fadd(fone(),fadd(Wv(b,(uint64_t)(n+y)),Wv(b+3,(uint64_t)8*(n+P))))); TH[(size_t)P*n+y]=t; }
    // cross-shell vanishing check: Theta[P,y] with full 8 factors is zero for y < 256 outside the shell
    long bad=0; for(int P=n;P<2*n&&c<8;P++) for(int y=0;y<256;y++){ if(y>=n&&y<2*n) continue; F t=fone(); for(int b=0;b<8;b++) t=fmul(t,fadd(fone(),fadd(Wv(b,(uint64_t)y),Wv(b+3,(uint64_t)8*P)))); if(!fis0(t)) bad++; }
    printf("shell c=%d n=%d: cross-shell Theta entries nonzero (must be 0): %ld\n",c,n,bad);
    char label[64]; snprintf(label,64,"Theta_%d%s",c,inv?"^-1":"");
    if(inv) invert(TH,n);
    if(getenv("GC_CTRL")){ for(int j=0;j<n;j++) TH[(size_t)1*n+j]=fadd(TH[j],TH[(size_t)2*n+j]); printf("NEGATIVE CONTROL: row 1 := row 0 + row 2\n"); }
    run_minors(label);
  } else if(argc>=2 && !strcmp(argv[1],"gc2")){
    int Dmax= argc>2? atoi(argv[2]): 1<<14; n=8; kmax=8; long totc=0,totz=0; int badD=0;
    #pragma omp parallel for schedule(dynamic,64) reduction(+:totc,totz,badD)
    for(int D=1;D<Dmax;D++){
      F M[64]; for(int i=0;i<8;i++) for(int j=0;j<8;j++){ F t=fone(); for(int b=0;b<3;b++) t=fmul(t,fadd(fone(),fadd(Wv(b,(uint64_t)(8*D+i)),Wv(b,(uint64_t)j)))); M[i*8+j]=t; }
      // all minors by subset DP over (row prefix subsets): enumerate row subsets via masks, column subsets via masks
      static __thread F tab[256][256]; long z=0,cn=0;
      for(int rm=1;rm<256;rm++){ int r=31-__builtin_clz(rm); int rest=rm^(1<<r); int k=__builtin_popcount(rm);
        for(int cm=1;cm<256;cm++){ if(__builtin_popcount(cm)!=k) continue; F v;
          if(k==1) v=M[r*8+__builtin_ctz(cm)]; else { v=fz(); for(int t=cm;t;t&=t-1){ int cc=__builtin_ctz(t); v=fadd(v,fmul(M[r*8+cc],tab[rest][cm^(1<<cc)])); } }
          tab[rm][cm]=v; cn++; if(fis0(v)) z++; } }
      totc+=cn; totz+=z; if(z){ badD++;
        #pragma omp critical
        printf("  GC2 D=%d: vanishing minors %ld\n",D,z); }
    }
    printf("GC2: D in [1,%d): matrices %d, minors %ld, vanishing %ld, D with a vanishing minor %d\n",Dmax,Dmax-1,totc,totz,badD);
  }
  return 0;
}
