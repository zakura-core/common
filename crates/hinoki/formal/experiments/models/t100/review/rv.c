// Reviewer's exact checks over GF(2^128), x^128 = x^7+x^2+x+1 (binary_field.rs), novel basis of commitment.rs.
// Written for this review; shares no code with the other models.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <wmmintrin.h>
#include <emmintrin.h>
#include <smmintrin.h>
typedef __m128i gf;
static inline gf gmul(gf a, gf b){
    __m128i lo = _mm_clmulepi64_si128(a,b,0x00), hi = _mm_clmulepi64_si128(a,b,0x11);
    __m128i m1 = _mm_clmulepi64_si128(a,b,0x10), m2 = _mm_clmulepi64_si128(a,b,0x01);
    __m128i mid = _mm_xor_si128(m1,m2);
    lo = _mm_xor_si128(lo,_mm_slli_si128(mid,8)); hi = _mm_xor_si128(hi,_mm_srli_si128(mid,8));
    // reduce hi*x^128 with x^128 = 0x87
    __m128i poly = _mm_set_epi64x(0,0x87);
    __m128i t = _mm_clmulepi64_si128(hi,poly,0x01);            // hi.high * 0x87  (up to 72 bits)
    hi = _mm_xor_si128(hi,_mm_srli_si128(t,8));                // fold spill into hi.low
    lo = _mm_xor_si128(lo,_mm_slli_si128(t,8));
    __m128i u = _mm_clmulepi64_si128(hi,poly,0x00);            // hi.low * 0x87
    return _mm_xor_si128(lo,u);
}
static inline int gz(gf a){ return _mm_testz_si128(a,a); }
static inline gf gx(gf a, gf b){ return _mm_xor_si128(a,b); }
static gf gone(void){ return _mm_set_epi64x(0,1); }
static gf gfrom(uint64_t v){ return _mm_set_epi64x(0,(long long)v); }
static gf ginv(gf a){ gf r=gone(), b=a; // a^(2^128-2)
    for(int i=0;i<128;i++){ if(i>=1) r=gmul(r,b); b=gmul(b,b);} return r; }
#define LOG 14
static gf NORM[LOG], INV[LOG];
static void init(void){ for(int i=0;i<LOG;i++){ gf v=gfrom(1ull<<i); for(int k=0;k<i;k++) v=gmul(v,gx(v,NORM[k])); NORM[i]=v; INV[i]=ginv(v);} }
static void Wall(uint64_t pt, gf*w){ gf v=gfrom(pt); for(int i=0;i<LOG;i++){ w[i]=gmul(v,INV[i]); v=gmul(v,gx(v,NORM[i])); } }
static void cvec(uint64_t y, gf*o){ gf w[LOG]; Wall(y,w); o[0]=gone(); int n=1; for(int i=0;i<8;i++){ for(int j=0;j<n;j++) o[n+j]=gmul(o[j],w[i]); n*=2; } }
static void bvec(uint64_t P, gf*o){ gf w[LOG]; Wall(8*P,w); o[0]=gone(); int n=1; for(int i=0;i<8;i++){ for(int j=0;j<n;j++) o[n+j]=gmul(o[j],w[3+i]); n*=2; } }
// invert n x n (row-major) ; returns 0 if singular
static int matinv(gf*A,gf*Ai,int n){
    gf*M=malloc(sizeof(gf)*n*2*n);
    for(int i=0;i<n;i++) for(int j=0;j<n;j++){ M[i*2*n+j]=A[i*n+j]; M[i*2*n+n+j]=(i==j)?gone():_mm_setzero_si128(); }
    for(int c=0;c<n;c++){ int p=-1; for(int i=c;i<n;i++) if(!gz(M[i*2*n+c])){p=i;break;} if(p<0){free(M);return 0;}
        if(p!=c) for(int j=0;j<2*n;j++){ gf t=M[c*2*n+j]; M[c*2*n+j]=M[p*2*n+j]; M[p*2*n+j]=t; }
        gf iv=ginv(M[c*2*n+c]); for(int j=0;j<2*n;j++) M[c*2*n+j]=gmul(M[c*2*n+j],iv);
        for(int i=0;i<n;i++) if(i!=c && !gz(M[i*2*n+c])){ gf f=M[i*2*n+c]; for(int j=0;j<2*n;j++) M[i*2*n+j]=gx(M[i*2*n+j],gmul(f,M[c*2*n+j])); } }
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) Ai[i*n+j]=M[i*2*n+n+j];
    free(M); return 1; }
static gf Th[8][128*128], Thi[8][128*128];
static int build_theta(int c){
    int lo=1<<c, n=lo; gf*Cm=malloc(sizeof(gf)*n*n), *Ci=malloc(sizeof(gf)*n*n); gf v[256];
    for(int y=0;y<n;y++){ cvec(lo+y,v); for(int k=0;k<n;k++) Cm[y*n+k]=v[lo+k]; }
    if(!matinv(Cm,Ci,n)) return 0;
    int ok=1;
    for(int P=0;P<n;P++){ gf bv[256]; bvec(lo+P,bv);
        for(int y=0;y<n;y++){ gf t=_mm_setzero_si128(); for(int k=0;k<n;k++) t=gx(t,gmul(bv[lo+k],Ci[k*n+y])); Th[c][P*n+y]=t; }
        gf acc[256]; memset(acc,0,sizeof acc);
        for(int y=0;y<n;y++){ cvec(lo+y,v); for(int k=0;k<256;k++) acc[k]=gx(acc[k],gmul(Th[c][P*n+y],v[k])); }
        for(int k=0;k<256;k++) if(!gz(gx(acc[k],bv[k]))) ok=0; }
    if(!matinv(Th[c],Thi[c],n)) ok=0;
    free(Cm); free(Ci); return ok; }
static long zeros(gf*A,int n){ long z=0; for(int i=0;i<n*n;i++) z+=gz(A[i]); return z; }
static long minors2(gf*A,int n){ long z=0;
    #pragma omp parallel for reduction(+:z) schedule(dynamic)
    for(int r1=0;r1<n;r1++) for(int r2=r1+1;r2<n;r2++) for(int a=0;a<n;a++){ gf x=A[r1*n+a], y=A[r2*n+a];
        for(int b=a+1;b<n;b++){ gf d=gx(gmul(x,A[r2*n+b]),gmul(y,A[r1*n+b])); z+=gz(d);} }
    return z; }
static long minors3(gf*A,int n){ long z=0; int np=n*(n-1)/2;
    #pragma omp parallel for reduction(+:z) schedule(dynamic)
    for(int r1=0;r1<n;r1++){ gf*M=malloc(sizeof(gf)*np);
      for(int r2=r1+1;r2<n;r2++){ int idx=0;
        for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) M[idx++]=gx(gmul(A[r1*n+a],A[r2*n+b]),gmul(A[r2*n+a],A[r1*n+b]));
        for(int r3=r2+1;r3<n;r3++){ gf*t=&A[r3*n];
          // index of pair (a,b): a*n - a(a+1)/2 + (b-a-1)
          for(int a=0;a<n;a++){ int ia=a*n-a*(a+1)/2-a-1; for(int b=a+1;b<n;b++){ gf mab=M[ia+b]; int ib=b*n-b*(b+1)/2-b-1;
              for(int c=b+1;c<n;c++){ gf d=gx(gx(gmul(mab,t[c]),gmul(M[ia+c],t[b])),gmul(M[ib+c],t[a])); z+=gz(d);} } } } }
      free(M); }
    return z; }
// determinant-zero test of k x k (k<=12)
static int singular(gf*M,int k){ gf A[12][12]; for(int i=0;i<k;i++) for(int j=0;j<k;j++) A[i][j]=M[i*12+j];
    for(int c=0;c<k;c++){ int p=-1; for(int i=c;i<k;i++) if(!gz(A[i][c])){p=i;break;} if(p<0) return 1;
        if(p!=c) for(int j=c;j<k;j++){ gf t=A[c][j];A[c][j]=A[p][j];A[p][j]=t; }
        if(c==k-1) break; gf iv=ginv(A[c][c]);
        for(int i=c+1;i<k;i++) if(!gz(A[i][c])){ gf f=gmul(A[i][c],iv); for(int j=c+1;j<k;j++) A[i][j]=gx(A[i][j],gmul(f,A[c][j])); } }
    return 0; }
int main(int argc,char**argv){
    init();
    // self-test: field vector of the crate (2^127 * 2 = 0x87), (F4)
    { gf a=_mm_set_epi64x((long long)0x8000000000000000ull,0); gf r=gmul(a,gfrom(2)); uint64_t o[2]; _mm_storeu_si128((__m128i*)o,r); if(o[0]!=0x87||o[1]) {printf("FIELD FAIL\n");return 1;}
      gf w[LOG]; for(uint64_t y=1;y<70000;y+=977){ Wall(y,w); for(int b=0;b<LOG;b++){ int z=gz(w[b]); if(z!=((y>>b)==0)){printf("F4 FAIL\n");return 1;} if((y>>b)==1 && !gz(gx(w[b],gone()))){printf("F4b FAIL\n");return 1;} } }
      gf x=gfrom(0x123456789abcdefull); x=gmul(x,x); x=gmul(x,gfrom(77)); if(!gz(gx(gmul(x,ginv(x)),gone()))){printf("INV FAIL\n");return 1;} }
    printf("self-test ok\n");
    int do3 = argc>1 ? atoi(argv[1]) : 0;
    for(int c=1;c<=7;c++){ int n=1<<c; int ok=build_theta(c);
        printf("Theta_%d (%dx%d): shell expansion on all 256 coordinates and invertible: %s; zero entries %ld; zero entries of inverse %ld; zero 2x2 minors %ld; of inverse %ld\n",
               c,n,n,ok?"ok":"FAIL",zeros(Th[c],n),zeros(Thi[c],n),minors2(Th[c],n),minors2(Thi[c],n)); fflush(stdout);
        if(c>=2 && c<=do3){ printf("   zero 3x3 minors: Theta_%d %ld, inverse %ld\n",c,minors3(Th[c],n),minors3(Thi[c],n)); fflush(stdout);} }
    // X2: code C = {(mu, mu*Theta_4 + n)}, n in N_4 = N restricted to [16,32); MDS [32,20]
    { gf C32[32*32], C32i[32*32], v[256]; for(int y=0;y<32;y++){ cvec(y,v); for(int k=0;k<32;k++) C32[y*32+k]=v[k]; }
      matinv(C32,C32i,32);   // e_k = sum_y C32i[k][y] c(y)
      gf G[20][32]; memset(G,0,sizeof G);
      for(int i=0;i<16;i++){ G[i][i]=gone(); for(int j=0;j<16;j++) G[i][16+j]=Th[4][i*16+j]; }
      for(int i=0;i<4;i++) for(int j=0;j<16;j++) G[16+i][16+j]=C32i[(16+i)*32+16+j];
      // support of N
      int sup[32]={0}; for(int i=0;i<4;i++) for(int y=0;y<32;y++) if(!gz(C32i[(16+i)*32+y])) sup[y]=1;
      printf("N support:"); for(int y=0;y<32;y++) if(sup[y]) printf(" %d",y); printf("\n");
      // systematic form on columns 0..19
      for(int c=0;c<20;c++){ int p=-1; for(int i=c;i<20;i++) if(!gz(G[i][c])){p=i;break;} if(p<0){printf("X2: first 20 columns dependent\n"); return 1;}
        if(p!=c) for(int j=0;j<32;j++){ gf t=G[c][j];G[c][j]=G[p][j];G[p][j]=t; }
        gf iv=ginv(G[c][c]); for(int j=0;j<32;j++) G[c][j]=gmul(G[c][j],iv);
        for(int i=0;i<20;i++) if(i!=c&&!gz(G[i][c])){ gf f=G[i][c]; for(int j=0;j<32;j++) G[i][j]=gx(G[i][j],gmul(f,G[c][j])); } }
      // A = G[:,20..31] (20 x 12). MDS iff all square minors of A nonzero.
      long tot=0,bad=0;
      #pragma omp parallel for reduction(+:tot,bad) schedule(dynamic,64)
      for(int cm=1;cm<4096;cm++){ int cols[12],k=0; for(int j=0;j<12;j++) if(cm>>j&1) cols[k++]=j;
        // all k-subsets of 20 rows (Gosper)
        uint32_t rm=(1u<<k)-1; while(rm<(1u<<20)){ gf M[144]; int r=0; for(int i=0;i<20;i++) if(rm>>i&1){ for(int j=0;j<k;j++) M[r*12+j]=G[i][20+cols[j]]; r++; }
            tot++; bad+=singular(M,k); uint32_t c2=rm&-rm, r2=rm+c2; rm=(((r2^rm)>>2)/c2)|r2; } }
      printf("X2: [32,20] code {(mu, mu Theta_4 + n)}: %ld square minors of the 20x12 systematic part, %ld zero (MDS iff 0)\n",tot,bad); }
    return 0; }
