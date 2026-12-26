// pos.c -- exact positional computations for the level-1 rank bound (notes: l1-rank.md).
// Field GF(2^128) mod x^128+x^7+x^2+x+1 and novel basis as in crates/hinoki/src/binary_field.rs l.245-250
// and pcs/commitment.rs l.266-304 (field/basis routines follow formal/experiments/models/k0/consolidate/kr.c).
// build: gcc -O3 -march=native pos.c -o pos
// modes: kernel | low | theoremc <seed> <trials> | kpos <seed> -pos0 a,b,.. -pos1 .. -x x1,x2,.. | rand <seed> <trials>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
typedef __m128i F;
static inline F fz(void){return _mm_setzero_si128();}
static inline F f1(void){return _mm_set_epi64x(0,1);}
static inline F fbits(uint64_t v){return _mm_set_epi64x(0,(long long)v);}
static inline int fis0(F a){return _mm_testz_si128(a,a);}
static inline int feq(F a,F b){F c=_mm_xor_si128(a,b);return _mm_testz_si128(c,c);}
static inline F fadd(F a,F b){return _mm_xor_si128(a,b);}
static inline F fmul(F a,F b){
  F p00=_mm_clmulepi64_si128(a,b,0x00), p11=_mm_clmulepi64_si128(a,b,0x11);
  F p01=_mm_clmulepi64_si128(a,b,0x10), p10=_mm_clmulepi64_si128(a,b,0x01);
  F mid=_mm_xor_si128(p01,p10);
  F lo=_mm_xor_si128(p00,_mm_slli_si128(mid,8));
  F hi=_mm_xor_si128(p11,_mm_srli_si128(mid,8));
  F k=_mm_set_epi64x(0,0x87);
  F t=_mm_clmulepi64_si128(hi,k,0x01);
  F u=_mm_xor_si128(hi,_mm_srli_si128(t,8));
  F v=_mm_clmulepi64_si128(u,k,0x00);
  return _mm_xor_si128(_mm_xor_si128(lo,_mm_slli_si128(t,8)),v);
}
static F finv(F a){F r=f1(); F s=fmul(a,a); for(int i=1;i<128;i++){r=fmul(r,s); s=fmul(s,s);} return r;}
static uint64_t rs;
static uint64_t rnd64(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static F frnd(void){uint64_t a=rnd64(),b=rnd64();return _mm_set_epi64x((long long)a,(long long)b);}
static void fget(F a,uint64_t*o){_mm_storeu_si128((__m128i*)o,a);}

#define LOGMAX 17
static F nrm[LOGMAX], nin[LOGMAX];
static void basis_init(void){
  for(int i=0;i<LOGMAX;i++){F v=fbits(1ULL<<i); for(int j=0;j<i;j++) v=fmul(v,fadd(v,nrm[j])); nrm[i]=v; nin[i]=finv(v);}
}
// basis.at(log, point) exactly as commitment.rs l.292-304
static void basis_at(int log,F point,F*out){
  out[0]=f1(); int len=1; F value=point;
  for(int i=0;i<log;i++){F nz=fmul(value,nin[i]); for(int j=0;j<len;j++) out[len+j]=fmul(out[j],nz); len*=2; value=fmul(value,fadd(value,nrm[i]));}
}
// W_b(p) = S_b(from_bits(p)) (normalised subspace polynomial)
static F Wv(int b,uint64_t p){F v=fbits(p); for(int j=0;j<b;j++) v=fmul(v,fadd(v,nrm[j])); return fmul(v,nin[b]);}

// K = nonzero final blocks = [0,16) u [20,256)
static int Kidx[256], nK=0;
static void cvec(uint64_t y,F*out){ F w[8]; for(int b=0;b<8;b++) w[b]=Wv(b,y); out[0]=f1(); int len=1; for(int b=0;b<8;b++){for(int j=0;j<len;j++) out[len+j]=fmul(out[j],w[b]); len*=2;} }
static void bvec(uint64_t P,F*out){ F w[8]; for(int b=0;b<8;b++) w[b]=Wv(b+3,8*P); out[0]=f1(); int len=1; for(int b=0;b<8;b++){for(int j=0;j<len;j++) out[len+j]=fmul(out[j],w[b]); len*=2;} }
static void avec(uint64_t p,F*out){ F w[3]; for(int b=0;b<3;b++) w[b]=Wv(b,p); out[0]=f1(); int len=1; for(int b=0;b<3;b++){for(int j=0;j<len;j++) out[len+j]=fmul(out[j],w[b]); len*=2;} }

// ---------- generic echelon basis over F
typedef struct { int nc; int n; F **row; int *piv; F *pinv; } Ech;
static Ech* ech_new(int nc){Ech*e=calloc(1,sizeof(Ech)); e->nc=nc; e->row=malloc(sizeof(F*)*8192); e->piv=malloc(sizeof(int)*8192); e->pinv=aligned_alloc(16,sizeof(F)*8192); return e;}
static void ech_free(Ech*e){for(int i=0;i<e->n;i++) free(e->row[i]); free(e->row); free(e->piv); free(e->pinv); free(e);}
// reduce v in place against e; returns first nonzero column or -1
static int ech_reduce(Ech*e,F*v){
  for(int i=0;i<e->n;i++){ int p=e->piv[i]; if(fis0(v[p])) continue; F c=fmul(v[p],e->pinv[i]); F*r=e->row[i]; for(int k=p;k<e->nc;k++) v[k]=fadd(v[k],fmul(c,r[k])); }
  for(int k=0;k<e->nc;k++) if(!fis0(v[k])) return k;
  return -1;
}
// add v (copied); returns 1 if independent
static int ech_add(Ech*e,const F*v){
  F*t=aligned_alloc(16,sizeof(F)*((e->nc+1)&~1)); memcpy(t,v,sizeof(F)*e->nc);
  int p=ech_reduce(e,t); if(p<0){free(t);return 0;}
  e->row[e->n]=t; e->piv[e->n]=p; e->pinv[e->n]=finv(t[p]); e->n++; return 1;
}

// ---------- mode kernel: F_2-kernel of (y,P) -> (W_b(y) + W_{b+3}(8P))_{b=j..7}
static void mode_kernel(void){
  printf("== F_2-kernels of Lambda_j : (y,P) in F_2^16 x F_2^14 -> F^(8-j), (W_b(y)+W_{b+3}(8P))_{b=j..7}\n");
  for(int j=0;j<=7;j++){
    int m=8-j; // images: 128*m bits
    uint64_t img[30][16]; uint32_t comb[30]; memset(img,0,sizeof img);
    for(int g=0;g<30;g++){ comb[g]=1u<<g;
      for(int b=j;b<8;b++){ F w = (g<16)? Wv(b,1ULL<<g) : Wv(b+3,8ULL<<(g-16)); uint64_t o[2]; fget(w,o); img[g][2*(b-j)]=o[0]; img[g][2*(b-j)+1]=o[1]; } }
    // Gaussian elimination over F_2
    int used[30]; memset(used,0,sizeof used); int rank=0;
    for(int bit=0;bit<128*m;bit++){
      int w=bit/64, s=bit%64; int pr=-1;
      for(int g=0;g<30;g++) if(!used[g] && ((img[g][w]>>s)&1)){pr=g;break;}
      if(pr<0) continue; used[pr]=1; rank++;
      for(int g=0;g<30;g++) if(g!=pr && ((img[g][w]>>s)&1)){ for(int q=0;q<2*m;q++) img[g][q]^=img[pr][q]; comb[g]^=comb[pr]; }
    }
    printf("j=%d: rank %d, kernel dim %d (structural 2j+1 = %d); kernel basis (y,P):",j,rank,30-rank,2*j+1);
    int ok=(30-rank==2*j+1);
    for(int g=0;g<30;g++) if(!used[g]){ uint32_t c=comb[g]; unsigned y=c&0xffff, P=c>>16; printf(" (%u,%u)",y,P);
       // structural kernel: y>>j == P>>j in {0,1}
       if(!((y>>j)==(P>>j) && (y>>j)<=1)) ok=0; }
    printf("  => kernel == {(y,P): y>>j = P>>j in {0,1}} : %s\n",ok?"YES":"NO");
  }
  // facts used in the proportionality step: W_b(2^b)=1, W_b(p)=0 for p<2^b (b<=10)
  int ok=1; for(int b=0;b<=10;b++){ if(!feq(Wv(b,1ULL<<b),f1())) ok=0; for(uint64_t p=0;p<(1ULL<<b);p++) if(!fis0(Wv(b,p))) ok=0; }
  printf("P1 check (W_b(2^b)=1, W_b=0 below 2^b, b<=10): %s\n",ok?"ok":"FAIL");
  // cross-check of cvec/bvec against basis.at
  { static F o8[256], o11[2048], cv[256], bv[256]; int ok2=1; rs=777;
    for(int t=0;t<50;t++){ uint64_t y=rnd64()&0xffff, P=rnd64()&0x3fff; basis_at(8,fbits(y),o8); cvec(y,cv); for(int k=0;k<256;k++) if(!feq(o8[k],cv[k])) ok2=0;
      uint64_t p=8*P+(rnd64()&7); basis_at(11,fbits(p),o11); bvec(P,bv); F a[8]; avec(p,a); for(int k=0;k<256;k++) for(int l=0;l<8;l++) if(!feq(o11[8*k+l],fmul(a[l],bv[k]))) ok2=0; }
    printf("tensor form check: basis.at(8,y)=c(y); basis.at(11,p)[8k+l]=a(p)_l b(p>>3)_k, 50 random: %s\n",ok2?"ok":"FAIL"); }
}

// ---------- mode low: the low region y,P < 64 on K60 = K n [0,64)
static int det_nonzero(F*M,int n){ // M n x n row-major, destroyed
  for(int i=0;i<n;i++){ int p=-1; for(int r=i;r<n;r++) if(!fis0(M[r*n+i])){p=r;break;} if(p<0) return 0;
    if(p!=i) for(int k=0;k<n;k++){F t=M[i*n+k];M[i*n+k]=M[p*n+k];M[p*n+k]=t;}
    F iv=finv(M[i*n+i]); for(int r=i+1;r<n;r++){ if(fis0(M[r*n+i])) continue; F c=fmul(M[r*n+i],iv); for(int k=i;k<n;k++) M[r*n+k]=fadd(M[r*n+k],fmul(c,M[i*n+k])); } }
  return 1;
}
// left null space of an nr x nc matrix (rows = vectors): returns basis of coefficient vectors (dimension), each of length nr
static int left_null(F*M,int nr,int nc,F*out){
  // augment with identity, eliminate
  int W=nc+nr; F*A=aligned_alloc(16,sizeof(F)*nr*W); for(int i=0;i<nr;i++){ for(int k=0;k<nc;k++) A[i*W+k]=M[i*nc+k]; for(int k=0;k<nr;k++) A[i*W+nc+k]=(k==i)?f1():fz(); }
  int *used=calloc(nr,sizeof(int));
  for(int k=0;k<nc;k++){ int p=-1; for(int i=0;i<nr;i++) if(!used[i] && !fis0(A[i*W+k])){p=i;break;} if(p<0) continue; used[p]=1; F iv=finv(A[p*W+k]);
    for(int i=0;i<nr;i++) if(i!=p && !fis0(A[i*W+k])){ F c=fmul(A[i*W+k],iv); for(int q=0;q<W;q++) A[i*W+q]=fadd(A[i*W+q],fmul(c,A[p*W+q])); } }
  int d=0; for(int i=0;i<nr;i++) if(!used[i]){ for(int k=0;k<nr;k++) out[d*nr+k]=A[i*W+nc+k]; d++; }
  free(A); free(used); return d;
}
static void mode_low(void){
  int K60[64], n60=0; for(int k=0;k<64;k++) if(!(k>=16&&k<20)) K60[n60++]=k;
  static F C[64][256], B[64][256]; for(int y=0;y<64;y++){cvec(y,C[y]); bvec(y,B[y]);}
  // (0) vanishing above: c(y)_k = b(P)_k = 0 for k>=64 when y,P<64
  { int ok=1; for(int y=0;y<64;y++) for(int k=64;k<256;k++) if(!fis0(C[y][k])||!fis0(B[y][k])) ok=0; printf("low: c(y),b(P) vanish on k>=64 for y,P<64: %s\n",ok?"ok":"FAIL"); }
  static F Cr[64][60], Br[64][60]; for(int y=0;y<64;y++) for(int i=0;i<60;i++){Cr[y][i]=C[y][K60[i]]; Br[y][i]=B[y][K60[i]];}
  // (1) Theta: expansion of b(P) in the basis c(y), y<64 (full 64 coordinates); support by shell
  { // solve: b(P) = sum_y Theta[P][y] c(y): matrix of c's (64x64, triangular by shells) inverted via elimination
    static F A[64*128]; for(int y=0;y<64;y++){ for(int k=0;k<64;k++) A[y*128+k]=C[y][k]; for(int k=0;k<64;k++) A[y*128+64+k]=(k==y)?f1():fz(); }
    // row-reduce rows(c) to identity on the left: then right block R satisfies R * Cmat = I, i.e. e_k = sum_y R[k][y] c(y)
    int perm_ok=1;
    for(int k=0;k<64;k++){ int p=-1; for(int i=k;i<64;i++) if(!fis0(A[i*128+k])){p=i;break;} if(p<0){perm_ok=0;break;}
      if(p!=k) for(int q=0;q<128;q++){F t=A[k*128+q];A[k*128+q]=A[p*128+q];A[p*128+q]=t;}
      F iv=finv(A[k*128+k]); for(int q=0;q<128;q++) A[k*128+q]=fmul(A[k*128+q],iv);
      for(int i=0;i<64;i++) if(i!=k && !fis0(A[i*128+k])){F c=A[i*128+k]; for(int q=0;q<128;q++) A[i*128+q]=fadd(A[i*128+q],fmul(c,A[k*128+q]));} }
    printf("low: c(y), y<64 basis of F^64: %s\n",perm_ok?"ok":"FAIL");
    // Theta[P][y] = sum_k b(P)_k R[k][y]
    static F Th[64][64]; int shell_ok=1, full_ok=1;
    for(int P=0;P<64;P++) for(int y=0;y<64;y++){ F s=fz(); for(int k=0;k<64;k++) s=fadd(s,fmul(B[P][k],A[k*128+64+y])); Th[P][y]=s; }
    for(int P=0;P<64;P++) for(int y=0;y<64;y++){ int sp=(P==0)?-1:31-__builtin_clz(P), sy=(y==0)?-1:31-__builtin_clz(y);
      if(sp!=sy){ if(!fis0(Th[P][y])) shell_ok=0; } else if(fis0(Th[P][y])) { full_ok=0; printf("  zero Theta entry inside shell: P=%d y=%d\n",P,y); } }
    printf("low: Theta[P,y]=0 across shells: %s ; all entries inside a shell nonzero (shells -1..5): %s\n",shell_ok?"ok":"FAIL",full_ok?"ok":"FAIL");
    printf("low: alias check b(0)=c(0): %d  b(1)=c(1): %d\n",feq(Th[0][0],f1()),feq(Th[1][1],f1()));
  }
  // (2) relations among c(y)|K60, y<64, and among b(P)|K60, P<64
  for(int which=0;which<2;which++){
    static F M[64*60], Nl[8*64]; for(int y=0;y<64;y++) for(int i=0;i<60;i++) M[y*60+i]= which? Br[y][i]:Cr[y][i];
    int d=left_null(M,64,60,Nl);
    printf("low: relation space among %s|K, index<64: dim %d ; support:",which?"b(P)":"c(y)",d);
    int sup[64]; memset(sup,0,sizeof sup); for(int r=0;r<d;r++) for(int y=0;y<64;y++) if(!fis0(Nl[r*64+y])) sup[y]=1;
    int insup=1; for(int y=0;y<64;y++) if(sup[y]){ printf(" %d",y); if(!(y<4||(y>=16&&y<32))) insup=0; } printf("  (inside [0,4)u[16,32): %s)\n",insup?"yes":"NO");
    // MDS check on coordinates [16,32): every 4 columns of the d x 16 matrix independent => nonzero relation has >= 13 nonzero entries in [16,32)
    if(d==4){ int bad=0, cnt=0; for(int a=16;a<32;a++) for(int b=a+1;b<32;b++) for(int c=b+1;c<32;c++) for(int e=c+1;e<32;e++){ F D[16]; int cols[4]={a,b,c,e}; for(int r=0;r<4;r++) for(int q=0;q<4;q++) D[r*4+q]=Nl[r*64+cols[q]]; cnt++; if(!det_nonzero(D,4)) bad++; }
      printf("low: %s relations restricted to [16,32): %d of %d 4x4 minors nonzero => every nonzero relation has weight >= 13 there: %s\n",which?"b":"c",cnt-bad,cnt,bad?"NO":"YES");
      if(which==0){ // coset check: for P in [16,32), Theta'[P] + nu N has >= 12 nonzero entries in [16,32): all 5x5 minors of [N;theta_P] on [16,32) nonzero
        // theta_P on [16,32): solve b(P)|K = sum_{y in [16,32)} th_y c(y)|K + (stuff on y<16): use full expansion: b(P) in E_4 => coefficients on y in [16,32) from 16x16 system on coordinates [16,32) (full C)
        long cnt5=0,bad5=0;
        for(int P=16;P<32;P++){ // solve sum_y th_y C[y][k] = B[P][k] for k in [16,32), y in [16,32)
          F S[16*17]; for(int k=0;k<16;k++){ for(int y=0;y<16;y++) S[k*17+y]=C[16+y][16+k]; S[k*17+16]=B[P][16+k]; }
          for(int c=0;c<16;c++){ int p=-1; for(int r=c;r<16;r++) if(!fis0(S[r*17+c])){p=r;break;} if(p<0){printf("singular\n");exit(1);} if(p!=c) for(int q=0;q<17;q++){F t=S[c*17+q];S[c*17+q]=S[p*17+q];S[p*17+q]=t;}
            F iv=finv(S[c*17+c]); for(int q=0;q<17;q++) S[c*17+q]=fmul(S[c*17+q],iv); for(int r=0;r<16;r++) if(r!=c&&!fis0(S[r*17+c])){F cc=S[r*17+c]; for(int q=0;q<17;q++) S[r*17+q]=fadd(S[r*17+q],fmul(cc,S[c*17+q]));} }
          F th[16]; for(int y=0;y<16;y++) th[y]=S[y*17+16];
          int z[5]; for(z[0]=0;z[0]<16;z[0]++) for(z[1]=z[0]+1;z[1]<16;z[1]++) for(z[2]=z[1]+1;z[2]<16;z[2]++) for(z[3]=z[2]+1;z[3]<16;z[3]++) for(z[4]=z[3]+1;z[4]<16;z[4]++){
            F D[25]; for(int r=0;r<4;r++) for(int q=0;q<5;q++) D[r*5+q]=Nl[r*64+16+z[q]]; for(int q=0;q<5;q++) D[20+q]=th[z[q]]; cnt5++; if(!det_nonzero(D,5)) bad5++; } }
        printf("low: for P in [16,32): 5x5 minors of [N ; Theta[P]] on [16,32): %ld of %ld nonzero => any representation of b(P)|K by c(y)|K, y<64, uses >= 12 rows of [16,32): %s\n",cnt5-bad5,cnt5,bad5?"NO":"YES");
      }
    }
  }
  // (3) brute force: all J subset [0,64) with |J|<=2, x not in J, P<64: is b(P)|K in span(c(J u x)|K) \ span(c(J)|K)
  { long tests=0, hits=0, unexpected=0, zhits=0; long expect_alias=0, expect_shell1=0;
    // enumerate J: j1=-1 (empty); j1>=0,j2=-1 (singleton); j1<j2 (pair)
    for(int j1=-1;j1<64;j1++) for(int j2c=(j1<0?0:j1); j2c<(j1<0?1:64); j2c++){
      int j2=(j1<0||j2c==j1)?-1:j2c;
      int J[2],nJ=0; if(j1>=0) J[nJ++]=j1; if(j2>=0) J[nJ++]=j2;
      Ech*e=ech_new(60); for(int i=0;i<nJ;i++) ech_add(e,Cr[J[i]]);
      // Z-type: b(P) in span c(J)
      for(int P=0;P<64;P++){ F t[60]; memcpy(t,Br[P],sizeof t); if(ech_reduce(e,t)<0){ zhits++; int exp=(nJ>=1&&((P==0&&(J[0]==0||(nJ==2&&J[1]==0)))||(P==1&&(J[0]==1||(nJ==2&&J[1]==1)))))||(nJ==2&&J[0]==2&&J[1]==3&&(P==2||P==3)); if(!exp){unexpected++; printf("  unexpected Z: J={%d,%d} P=%d\n",j1,j2,P);} } }
      for(int x=0;x<64;x++){ int inJ=0; for(int i=0;i<nJ;i++) if(J[i]==x) inJ=1; if(inJ) continue;
        int n0=e->n; int added=ech_add(e,Cr[x]);
        for(int P=0;P<64;P++){ tests++; F t[60]; memcpy(t,Br[P],sizeof t);
          // in span(J u x)?
          int in1=(ech_reduce(e,t)<0);
          if(!in1) continue;
          // in span(J)? temporarily test with first n0 rows
          int save=e->n; e->n=n0; memcpy(t,Br[P],sizeof t); int in0=(ech_reduce(e,t)<0); e->n=save;
          if(in0) continue;
          hits++;
          int isalias=(x<=1 && P==x); int other=-1; if(x==2) other=3; if(x==3) other=2; int inJo=0; for(int i=0;i<nJ;i++) if(J[i]==other) inJo=1;
          int isshell1=((x==2||x==3) && inJo && (P==2||P==3));
          if(isalias) expect_alias++; else if(isshell1) expect_shell1++; else { unexpected++; printf("  unexpected Al: J={%d,%d} x=%d P=%d\n",j1,j2,x,P); }
        }
        if(added){ free(e->row[e->n-1]); e->n--; }
      }
      ech_free(e);
    }
    printf("low: brute force |J|<=2: tests %ld, Al hits %ld (alias x=P in {0,1}: %ld ; shell 1 {x,q}={2,3}, P in {2,3}: %ld), Z hits %ld, unexpected %ld\n",tests,hits,expect_alias,expect_shell1,zhits,unexpected);
  }
}


// ---------- mode c2: exhaustive classification for the 2-vs-many flattening (Theorem C2):
// all (cy, c1 <= c2), cy < 2^11 (class y>>5), c1,c2 < 2^9 (class P>>5), with
// w_+(y) in span( w'_+(P1), w'_+(P2) ),  w_+ = ML(W_5,W_6,W_7)(y) without the constant coordinate (7 entries),
// w'_+ = ML(W_8,W_9,W_10)(8P) without the constant coordinate.
static void ml7(F t0,F t1,F t2,F*o){ o[0]=t0;o[1]=t1;o[2]=fmul(t0,t1);o[3]=t2;o[4]=fmul(t0,t2);o[5]=fmul(t1,t2);o[6]=fmul(o[2],t2); }
static void mode_c2(int quick){
  static F wy[2048][7], wp[512][7];
  for(int c=0;c<2048;c++) ml7(Wv(5,32ULL*c),Wv(6,32ULL*c),Wv(7,32ULL*c),wy[c]);
  for(int c=0;c<512;c++) ml7(Wv(8,256ULL*c),Wv(9,256ULL*c),Wv(10,256ULL*c),wp[c]);
  long tests=0, hits=0, hits_low=0, exotic=0;
  for(int c1=0;c1<(quick?0:512);c1++) for(int c2=c1;c2<512;c2++){
    // echelon of the two vectors
    F e[2][7]; int piv[2]; F pin[2]; int n=0;
    for(int s=0;s<2;s++){ F t[7]; memcpy(t,s?wp[c2]:wp[c1],sizeof t);
      for(int i=0;i<n;i++){ if(fis0(t[piv[i]])) continue; F c=fmul(t[piv[i]],pin[i]); for(int k=0;k<7;k++) t[k]=fadd(t[k],fmul(c,e[i][k])); }
      int p=-1; for(int k=0;k<7;k++) if(!fis0(t[k])){p=k;break;} if(p<0) continue; memcpy(e[n],t,sizeof t); piv[n]=p; pin[n]=finv(t[p]); n++; }
    for(int cy=0;cy<2048;cy++){ tests++; F t[7]; memcpy(t,wy[cy],sizeof t);
      for(int i=0;i<n;i++){ if(fis0(t[piv[i]])) continue; F c=fmul(t[piv[i]],pin[i]); for(int k=0;k<7;k++) t[k]=fadd(t[k],fmul(c,e[i][k])); }
      int z=1; for(int k=0;k<7;k++) if(!fis0(t[k])) z=0;
      if(!z) continue; hits++;
      if(cy<=1) hits_low++; else { exotic++; if(exotic<=40) printf("  membership with cy>=2: cy=%d c1=%d c2=%d\n",cy,c1,c2); } } }
  printf("c2: %ld tests (cy<2^11, c1<=c2<2^9); memberships %ld; with cy in {0,1} (y<64): %ld; with cy>=2: %ld\n",tests,hits,hits_low,exotic);
  // 2x2 minors of Theta_5 (rows P in [32,64), columns y in [32,64)) all nonzero?
  { static F C[64][256], B[64][256]; for(int y=0;y<64;y++){cvec(y,C[y]); bvec(y,B[y]);}
    // Theta_5: solve b(P)|[32,64) = sum_y Th[P][y] c(y)|[32,64), y in [32,64)
    static F Th[32][32]; static F A[32*64];
    for(int y=0;y<32;y++){ for(int k=0;k<32;k++) A[y*64+k]=C[32+y][32+k]; for(int k=0;k<32;k++) A[y*64+32+k]=(k==y)?f1():fz(); }
    for(int k=0;k<32;k++){ int p=-1; for(int i=k;i<32;i++) if(!fis0(A[i*64+k])){p=i;break;} if(p<0){printf("singular\n");exit(1);} if(p!=k) for(int q=0;q<64;q++){F t=A[k*64+q];A[k*64+q]=A[p*64+q];A[p*64+q]=t;}
      F iv=finv(A[k*64+k]); for(int q=0;q<64;q++) A[k*64+q]=fmul(A[k*64+q],iv); for(int i=0;i<32;i++) if(i!=k&&!fis0(A[i*64+k])){F c=A[i*64+k]; for(int q=0;q<64;q++) A[i*64+q]=fadd(A[i*64+q],fmul(c,A[k*64+q]));} }
    for(int P=0;P<32;P++) for(int y=0;y<32;y++){ F s=fz(); for(int k=0;k<32;k++) s=fadd(s,fmul(B[32+P][32+k],A[k*64+32+y])); Th[P][y]=s; }
    long cnt=0,bad=0; for(int p1=0;p1<32;p1++) for(int p2=p1+1;p2<32;p2++) for(int y1=0;y1<32;y1++) for(int y2=y1+1;y2<32;y2++){ cnt++; if(feq(fmul(Th[p1][y1],Th[p2][y2]),fmul(Th[p1][y2],Th[p2][y1]))) bad++; }
    printf("c2: Theta_5 (shell 5): %ld of %ld 2x2 minors nonzero\n",cnt-bad,cnt); }
  // Theta_6 (shell 6: rows P in [64,128), columns y in [64,128)): all 2x2 minors nonzero?
  { static F Cc[64][256], Bb[64][256]; for(int y=0;y<64;y++){cvec(64+y,Cc[y]); bvec(64+y,Bb[y]);}
    int van=1; for(int y=0;y<64;y++) for(int k=128;k<256;k++) if(!fis0(Cc[y][k])||!fis0(Bb[y][k])) van=0;
    static F Th[64][64]; static F A[64*128];
    for(int y=0;y<64;y++){ for(int k=0;k<64;k++) A[y*128+k]=Cc[y][64+k]; for(int k=0;k<64;k++) A[y*128+64+k]=(k==y)?f1():fz(); }
    for(int k=0;k<64;k++){ int p=-1; for(int i=k;i<64;i++) if(!fis0(A[i*128+k])){p=i;break;} if(p<0){printf("singular\n");exit(1);} if(p!=k) for(int q=0;q<128;q++){F t=A[k*128+q];A[k*128+q]=A[p*128+q];A[p*128+q]=t;}
      F iv=finv(A[k*128+k]); for(int q=0;q<128;q++) A[k*128+q]=fmul(A[k*128+q],iv); for(int i=0;i<64;i++) if(i!=k&&!fis0(A[i*128+k])){F c=A[i*128+k]; for(int q=0;q<128;q++) A[i*128+q]=fadd(A[i*128+q],fmul(c,A[k*128+q]));} }
    for(int P=0;P<64;P++) for(int y=0;y<64;y++){ F s=fz(); for(int k=0;k<64;k++) s=fadd(s,fmul(Bb[P][64+k],A[k*128+64+y])); Th[P][y]=s; }
    // consistency: b(P) = sum_y Th[P][y] c(y) on all coordinates (P, y in shell 6)
    int cons=1; for(int P=0;P<64;P+=7) for(int k=0;k<128;k++){ F s=fz(); for(int y=0;y<64;y++) s=fadd(s,fmul(Th[P][y],Cc[y][k])); if(!feq(s,Bb[P][k])) cons=0; }
    long cnt=0,bad=0; for(int p1=0;p1<64;p1++) for(int p2=p1+1;p2<64;p2++) for(int y1=0;y1<64;y1++) for(int y2=y1+1;y2<64;y2++){ cnt++; if(feq(fmul(Th[p1][y1],Th[p2][y2]),fmul(Th[p1][y2],Th[p2][y1]))) bad++; }
    printf("c2: shell 6: vectors vanish on k>=128: %s ; b(P) in span c(shell 6) (checked rows): %s ; Theta_6: %ld of %ld 2x2 minors nonzero\n",van?"ok":"FAIL",cons?"ok":"FAIL",cnt-bad,cnt); }
}

// ---------- Theorem C sanity: b(P)|K in span(c(Q1 u x)|K)?  random and adversarial low sets
static void restrictK(F*full,F*out){ for(int i=0;i<nK;i++) out[i]=full[Kidx[i]]; }
static void mode_theoremc(uint64_t seed,int trials){
  rs=seed*7919+13; long viol=0, dep=0, tested=0;
  static F v[256], r[256];
  for(int t=0;t<trials;t++){
    int kind=t%4; unsigned Y[29]; int n=0;
    while(n<29){ unsigned y; if(kind==0) y=rnd64()&0xffff; else if(kind==1) y=rnd64()&0xff; else if(kind==2) y=rnd64()&0x7f; else y=(rnd64()%3==0)?(rnd64()&0xffff):(rnd64()&0x3f);
      int dup=0; for(int i=0;i<n;i++) if(Y[i]==y) dup=1; if(!dup) Y[n++]=y; }
    Ech*e=ech_new(nK); for(int i=0;i<n;i++){ cvec(Y[i],v); restrictK(v,r); ech_add(e,r); }
    for(int s=0;s<64;s++){ unsigned P; if(s<16) P=rnd64()&0x3fff; else if(s<32) P=rnd64()&0xff; else P=s-32+((kind>=2)?0:32);
      bvec(P,v); restrictK(v,r); tested++; if(ech_reduce(e,r)<0){ dep++;
        // Theorem C: then P<64 and (support in [0,64)); check the weaker visible consequence: P<64 and b(P)|K in span of the Y's below 64
        int ok=(P<64); if(ok){ Ech*e2=ech_new(nK); for(int i=0;i<n;i++) if(Y[i]<64){ F v2[256],r2[256]; cvec(Y[i],v2); restrictK(v2,r2); ech_add(e2,r2);} bvec(P,v); restrictK(v,r); ok=(ech_reduce(e2,r)<0); ech_free(e2); }
        if(!ok){ viol++; printf("  VIOLATION trial %d P=%u\n",t,P); } } }
    ech_free(e);
  }
  printf("theoremc seed %llu: %ld membership tests (29 level-1 points vs one octet, on K), %ld dependent, violations of Theorem C: %ld\n",(unsigned long long)seed,tested,dep,viol);
}


// ---------- mode rdef: R = (|occ| + 28) - rank{ b(P)|K : P occupied ; c(q)|K : q in Q1 } for random position sets
static void mode_rdef(uint64_t seed,int trials,int lowbias){
  rs=seed*65537+3; long hist[8]; memset(hist,0,sizeof hist); static F v[256], r[256];
  for(int t=0;t<trials;t++){ int Q0[37],Q1[28],q0=0,q1=0;
    while(q0<37){ uint64_t rr=rnd64(); int p=(lowbias && rr%3==0)?(int)((rr>>8)%2048):(int)((rr>>8)%131072); int dup=0; for(int i=0;i<q0;i++) if(Q0[i]==p) dup=1; if(!dup) Q0[q0++]=p; }
    while(q1<28){ uint64_t rr=rnd64(); int y=(lowbias && rr%3==0)?(int)((rr>>8)%256):(int)((rr>>8)%65536); int dup=0; for(int i=0;i<q1;i++) if(Q1[i]==y) dup=1; if(!dup) Q1[q1++]=y; }
    Ech*e=ech_new(nK); int n=0;
    for(int i=0;i<q0;i++){ int first=1; for(int j=0;j<i;j++) if((Q0[j]>>3)==(Q0[i]>>3)) first=0; if(!first) continue; n++; bvec(Q0[i]>>3,v); restrictK(v,r); ech_add(e,r); }
    for(int i=0;i<q1;i++){ n++; cvec(Q1[i],v); restrictK(v,r); ech_add(e,r); }
    int R=n-e->n; hist[R>7?7:R]++; if(R){ printf("  R=%d at trial %d: Q0:",R,t); for(int i=0;i<q0;i++) if(Q0[i]<2048) printf(" %d",Q0[i]); printf(" | Q1 low:"); for(int i=0;i<q1;i++) if(Q1[i]<256) printf(" %d",Q1[i]); printf("\n"); }
    ech_free(e); }
  printf("rdef seed %llu lowbias %d: %d position sets; histogram of R:",(unsigned long long)seed,lowbias,trials); for(int k=0;k<8;k++) printf(" %d:%ld",k,hist[k]); printf("\n");
}

// ---------- positional model: k_pos(x) = 7 - [rank(S + lanes x) - rank(S)],
// S = { a(p) (x) b(p>>3) : p in Q0 } u { e_l (x) c(q) : q in Q1, l<8 } u { e1 (x) delta_k : k in K }  in  F^8 (x) F^K
static int parse_list(const char*s,int*out){int n=0; const char*p=s; while(*p){ char*e; long a=strtol(p,&e,10); long b=a; if(*e=='-'){b=strtol(e+1,&e,10);} for(long v=a;v<=b;v++) out[n++]=(int)v; p=e; if(*p==',')p++; } return n;}
static Ech* build_S(int*Q0,int q0,int*Q1,int q1,F*e1){
  int nc=8*nK; Ech*e=ech_new(nc); F*t=aligned_alloc(16,sizeof(F)*nc); static F v[256], r[256];
  for(int k=0;k<nK;k++){ memset(t,0,sizeof(F)*nc); for(int l=0;l<8;l++) t[l*nK+k]=e1[l]; ech_add(e,t); }
  for(int i=0;i<q1;i++){ cvec(Q1[i],v); restrictK(v,r); for(int l=0;l<8;l++){ memset(t,0,sizeof(F)*nc); for(int k=0;k<nK;k++) t[l*nK+k]=r[k]; ech_add(e,t);} }
  for(int i=0;i<q0;i++){ F a[8]; avec(Q0[i],a); bvec(Q0[i]>>3,v); restrictK(v,r); for(int l=0;l<8;l++) for(int k=0;k<nK;k++) t[l*nK+k]=fmul(a[l],r[k]); ech_add(e,t); }
  free(t); return e;
}
static int kpos(Ech*S,int x){
  int nc=8*nK; static F v[256], r[256]; cvec(x,v); restrictK(v,r); Ech*e2=ech_new(nc); F*t=aligned_alloc(16,sizeof(F)*nc); int d=0;
  for(int l=0;l<8;l++){ memset(t,0,sizeof(F)*nc); for(int k=0;k<nK;k++) t[l*nK+k]=r[k]; ech_reduce(S,t); d+=ech_add(e2,t); }
  free(t); ech_free(e2); return 7-d;
}
static void make_e1(F*e1){ F x[3]; for(int i=0;i<3;i++) x[i]=frnd(); e1[0]=f1(); int len=1; for(int g=0;g<3;g++){ for(int i=0;i<len;i++){F hi=fmul(e1[i],x[g]); e1[i]=fadd(e1[i],hi); e1[len+i]=hi;} len*=2; } }
// predicted n(x) from the explicit rule of Theorem D (notes section 5): x<16, all other rows of the shell of x opened;
// n = number of opened level-0 positions whose octet lies in the shell of x (capped at 7).
// returns -1 if the rule's exceptional event E_L1 (>= 11 opened rows in [16,32)) holds.
static int shell_lo(int x){ return x<2? x : 1<<(31-__builtin_clz(x)); }
static int shell_hi(int x){ return x<2? x+1 : 2<<(31-__builtin_clz(x)); }
static int predict(int*Q0,int q0,int*Q1,int q1,int x){
  int c16=0; for(int i=0;i<q1;i++) if(Q1[i]>=16&&Q1[i]<32) c16++; if(c16>=11) return -1;
  if(x>=16) return 0;
  int lo=shell_lo(x), hi=shell_hi(x); int have=0; for(int i=0;i<q1;i++) if(Q1[i]>=lo&&Q1[i]<hi) have++;
  if(have!=hi-lo-1) return 0;
  int n=0; for(int i=0;i<q0;i++){ int P=Q0[i]>>3; if(P>=lo&&P<hi) n++; }
  return n>7?7:n;
}
// sum of the two largest octet occupancies, and number of occupied octets below 32 (to recognise E_GP' with R = 0)
static void occstat(int*Q0,int q0,int*N2,int*low){ int best=0,second=0; *low=0;
  for(int i=0;i<q0;i++){ int P=Q0[i]>>3; int first=1; for(int j=0;j<i;j++) if((Q0[j]>>3)==P) first=0; if(!first) continue; int c=0; for(int j=0;j<q0;j++) if((Q0[j]>>3)==P) c++;
    if(P<32) (*low)++; if(c>best){second=best;best=c;} else if(c>second) second=c; } *N2=best+second; }
int main(int argc,char**argv){
  basis_init(); for(int k=0;k<256;k++) if(!(k>=16&&k<20)) Kidx[nK++]=k;
  if(argc<2){printf("mode?\n");return 1;}
  if(!strcmp(argv[1],"kernel")) mode_kernel();
  else if(!strcmp(argv[1],"low")) mode_low();
  else if(!strcmp(argv[1],"c2")) mode_c2(argc>2);
  else if(!strcmp(argv[1],"rdef")) mode_rdef(strtoull(argv[2],0,10),atoi(argv[3]),atoi(argv[4]));
  else if(!strcmp(argv[1],"theoremc")) mode_theoremc(strtoull(argv[2],0,10),atoi(argv[3]));
  else if(!strcmp(argv[1],"kpos")){
    static int Q0[64],Q1[64],X[70000]; int q0=0,q1=0,nx=0; rs=strtoull(argv[2],0,10)*104729+5; int fill=1;
    for(int i=3;i<argc;i++){ if(!strcmp(argv[i],"-pos0")) q0=parse_list(argv[++i],Q0); else if(!strcmp(argv[i],"-pos1")) q1=parse_list(argv[++i],Q1); else if(!strcmp(argv[i],"-x")) nx=parse_list(argv[++i],X); else if(!strcmp(argv[i],"-nofill")) fill=0; }
    // fill up to 37 / 28 with random high positions (>= 2^12 resp. >= 2^9, distinct octets from each other)
    if(fill){ while(q0<37){ int p=4096+rnd64()%(131072-4096); int dup=0; for(int i=0;i<q0;i++) if((Q0[i]>>3)==(p>>3)) dup=1; if(!dup) Q0[q0++]=p; }
      while(q1<28){ int y=512+rnd64()%(65536-512); int dup=0; for(int i=0;i<q1;i++) if(Q1[i]==y) dup=1; if(!dup) Q1[q1++]=y; } }
    F e1[8]; make_e1(e1); Ech*S=build_S(Q0,q0,Q1,q1,e1);
    printf("# kpos"); for(int i=2;i<argc;i++) printf(" %s",argv[i]); printf("\nrank S = %d (q0 %d q1 %d; generic 252+7*%d+%d = %d)\n",S->n,q0,q1,q1,q0,252+7*q1+q0);
    for(int i=0;i<nx;i++){ int op=0; for(int j=0;j<q1;j++) if(Q1[j]==X[i]) op=1; if(op){printf("x=%d opened\n",X[i]);continue;} printf("x=%d  k_pos=%d  d=7-k=%d  predicted n(x)=%d\n",X[i],kpos(S,X[i]),7-kpos(S,X[i]),predict(Q0,q0,Q1,q1,X[i])); }
    if(nx==0){ // all unopened rows below 256 plus 512 random rows: report histogram and mismatches
      int hist[9]; memset(hist,0,sizeof hist); int mism=0, cnt=0;
      for(int i=0;i<768;i++){ int x=(i<256)?i:(int)(rnd64()&0xffff); int op=0; for(int j=0;j<q1;j++) if(Q1[j]==x) op=1; if(op) continue; int k=kpos(S,x); hist[k]++; cnt++; int pr=predict(Q0,q0,Q1,q1,x); if(pr>=0 && pr!=k){ mism++; printf("  x=%d k_pos=%d predicted %d\n",x,k,pr);} }
      printf("rows tested %d ; histogram of k_pos:",cnt); for(int k=0;k<=7;k++) printf(" %d:%d",k,hist[k]); printf(" ; mismatches with prediction: %d\n",mism); }
  }
  else if(!strcmp(argv[1],"rand")){ // random position sets drawn with low-biased distributions; compare k_pos with prediction
    uint64_t seed=strtoull(argv[2],0,10); int trials=atoi(argv[3]); rs=seed*31337+1; long rows=0, mism=0, nonzero=0, inapplicable=0, egp=0; int hist[9]; memset(hist,0,sizeof hist);
    for(int t=0;t<trials;t++){
      static int Q0[64],Q1[64]; int q0=0,q1=0; int kind=t%6;
      while(q0<37){ int p; uint64_t r=rnd64();
        if(kind==0) p=r%131072; else if(kind==1) p=(r%4==0)?(int)((r>>8)%64):(int)((r>>8)%131072); else if(kind==2) p=(r%3==0)?(int)((r>>8)%512):(int)((r>>8)%131072);
        else if(kind==3){ if(q0>0 && r%3==0) p=(Q0[rnd64()%q0]&~7)|((r>>8)&7); else p=(r>>8)%131072; }   // many multiply-occupied octets
        else if(kind==4){ if(q0>0 && r%2==0) p=(Q0[rnd64()%q0]&~7)|((r>>8)&7); else p=(r%4==0)?(int)((r>>8)%256):(int)((r>>8)%131072); }
        else p=(r%2==0)?(int)((r>>8)%32):(int)((r>>8)%2048);
        int dup=0; for(int i=0;i<q0;i++) if(Q0[i]==p) dup=1; if(!dup) Q0[q0++]=p; }
      while(q1<28){ int y; uint64_t r=rnd64(); if(kind==0||kind==3) y=r%65536; else if(kind==5) y=(r%2==0)?(int)((r>>8)%8):(int)((r>>8)%65536); else y=(r%14==0)?(int)((r>>8)%4):(int)((r>>8)%65536);
        int dup=0; for(int i=0;i<q1;i++) if(Q1[i]==y) dup=1; if(!dup) Q1[q1++]=y; }
      F e1[8]; make_e1(e1); Ech*S=build_S(Q0,q0,Q1,q1,e1);
      for(int i=0;i<40;i++){ int x=(i<16)?i:((i<24)?(int)(rnd64()%256):(int)(rnd64()&0xffff)); int op=0; for(int j=0;j<q1;j++) if(Q1[j]==x) op=1; if(op) continue;
        int k=kpos(S,x); rows++; hist[k]++; if(k) nonzero++; int pr=predict(Q0,q0,Q1,q1,x); if(pr<0) inapplicable++; else if(pr!=k){ int N2,low; occstat(Q0,q0,&N2,&low); if(N2>=8 && low>=2){ egp++; } else { mism++; printf("  trial %d kind %d x=%d k_pos=%d predicted %d (N_2=%d, octets below 32: %d)\n",t,kind,x,k,pr,N2,low);} } }
      ech_free(S);
    }
    printf("rand seed %llu: %d position sets, %ld rows, k_pos>0 in %ld, rule inapplicable (E_L1) %ld, differences inside E_GP' (N_2>=8 and two octets below 32) %ld, mismatches outside %ld ; histogram",(unsigned long long)seed,trials,rows,nonzero,inapplicable,egp,mism); for(int k=0;k<=7;k++) printf(" %d:%d",k,hist[k]); printf("\n");
  }
  return 0;
}
