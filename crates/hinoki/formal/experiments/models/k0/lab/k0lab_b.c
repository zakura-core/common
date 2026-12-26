// k0lab.c -- numeric lab for (K0): exact GF(2^128) ranks of the gamma_0 = 0 view T_0 of the Hinoki BEEP opening
// (Recovery stand-in Policy::new(15,[6,8],18,3,30100,Some([14,10]))).  Row builder follows
// formal/experiments/models/consolidate/rk2.c (itself written from src/pcs/beep/mod.rs prove_or_verify,
// l.769-1005), with every challenge drawn up front so that it can be overridden.
// All ranks are ranks of functionals on F^U (U = pads [0,2048) + mixed region [2560,N)); pi and the scales do
// not occur.  Ranks are computed on a column set S (Theorem-F set: all 16 lanes of the words a < PW, one lane
// with nonzero e0 weight for every other nonzero word) and, with -full, every linear relation found on S is
// verified on all of U, which makes the row matroid on S equal to the row matroid on U (exact, no hypothesis).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
typedef struct { uint64_t l, h; } F;
static inline F mk(uint64_t l, uint64_t h){ F r={l,h}; return r; }
static inline F add(F a, F b){ return mk(a.l^b.l, a.h^b.h); }
static inline int isz(F a){ return (a.l|a.h)==0; }
static inline int feq(F a, F b){ return a.l==b.l && a.h==b.h; }
static inline void cl(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi){
  __m128i r=_mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)a),_mm_cvtsi64_si128((long long)b),0);
  *lo=(uint64_t)_mm_cvtsi128_si64(r); *hi=(uint64_t)_mm_extract_epi64(r,1); }
static inline F mul(F a, F b){            // x^128 = x^7+x^2+x+1
  uint64_t p0l,p0h,p1l,p1h,p2l,p2h,p3l,p3h;
  cl(a.l,b.l,&p0l,&p0h); cl(a.l,b.h,&p1l,&p1h); cl(a.h,b.l,&p2l,&p2h); cl(a.h,b.h,&p3l,&p3h);
  uint64_t w0=p0l, w1=p0h^p1l^p2l, w2=p1h^p2h^p3l, w3=p3h;
  uint64_t tl,th; cl(w3,0x87,&tl,&th); w1^=tl; w2^=th;
  cl(w2,0x87,&tl,&th); w0^=tl; w1^=th;
  return mk(w0,w1); }
static F inv(F a){ F r=mk(1,0), s=a; for(int i=1;i<128;i++){ s=mul(s,s); r=mul(r,s);} return r; }

// dst[0..n) ^= f * src[0..n)   (AVX-512 VPCLMULQDQ, 4 field elements per vector; scalar tail)
static inline __m512i vmul(__m512i a, __m512i b){ const __m512i K=_mm512_set1_epi64(0x87);
  __m512i p00=_mm512_clmulepi64_epi128(a,b,0x00), p11=_mm512_clmulepi64_epi128(a,b,0x11);
  __m512i mid=_mm512_xor_si512(_mm512_clmulepi64_epi128(a,b,0x10),_mm512_clmulepi64_epi128(a,b,0x01));
  __m512i lo=_mm512_xor_si512(p00,_mm512_bslli_epi128(mid,8)), hi=_mm512_xor_si512(p11,_mm512_bsrli_epi128(mid,8));
  __m512i t1=_mm512_clmulepi64_epi128(hi,K,0x01);
  lo=_mm512_xor_si512(lo,_mm512_bslli_epi128(t1,8)); hi=_mm512_xor_si512(hi,_mm512_bsrli_epi128(t1,8));
  return _mm512_xor_si512(lo,_mm512_clmulepi64_epi128(hi,K,0x00)); }
static void axpy(F *dst, const F *src, F f, long n){ long c=0; __m512i b=_mm512_broadcast_i32x4(_mm_set_epi64x((long long)f.h,(long long)f.l));
  for(;c+4<=n;c+=4){ __m512i a=_mm512_loadu_si512((const void*)(src+c)); __m512i d=_mm512_loadu_si512((const void*)(dst+c));
    _mm512_storeu_si512((void*)(dst+c),_mm512_xor_si512(d,vmul(a,b))); }
  for(;c<n;c++) dst[c]=add(dst[c],mul(f,src[c])); }
static void scal(F *dst, F f, long n){ long c=0; __m512i b=_mm512_broadcast_i32x4(_mm_set_epi64x((long long)f.h,(long long)f.l));
  for(;c+4<=n;c+=4){ __m512i a=_mm512_loadu_si512((const void*)(dst+c)); _mm512_storeu_si512((void*)(dst+c),vmul(a,b)); }
  for(;c<n;c++) dst[c]=mul(f,dst[c]); }
static uint64_t st;
static uint64_t r64(void){ uint64_t z=(st+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static F frnd(void){ F x; do { x=mk(r64(),r64()); } while(isz(x)); return x; }
static F fsub(int k){ F y,t; do { y=frnd(); t=mk(0,0); F s=y; for(int i=0;i<128/k;i++){ t=add(t,s); for(int j=0;j<k;j++) s=mul(s,s); } } while(isz(t)||feq(t,mk(1,0))); return t; }
#define ML 18
static F nrm[ML], nin[ML];
static void binit(void){ for(int i=0;i<ML;i++){ F v=mk(1ULL<<i,0); for(int j=0;j<i;j++) v=mul(v,add(v,nrm[j])); nrm[i]=v; nin[i]=inv(v);} }
static void bat(int log, F pt, F *o){ o[0]=mk(1,0); size_t len=1; F v=pt;
  for(int i=0;i<log;i++){ F n=mul(v,nin[i]); for(size_t j=0;j<len;j++) o[len+j]=mul(o[j],n); len*=2; v=mul(v,add(v,nrm[i])); } }

enum { N=32768, PADS=2048, FL=128, PW=96, MAXR=1500 };
static long A=30100; static int start_, fb;
static F *R; static int nr=0; static int kind[MAXR], lvl[MAXR], cfold[MAXR], pidx[MAXR];
enum { K_NC=0, K_COEF=1, K_X0=2, K_X1=3 };
// challenges
static F hz[2], hg[2], dz[7][6], xs[7], fg[7], dg[7][6], sw, lz[2], lg[2], qg[64];
static const int NS[7]={6,6,5,5,5,5,5};
static F *tmp;
static void addrow(const F *w, int f, int kd, int cf, int pi_){
  F eq[128]; eq[0]=mk(1,0); int n=1;
  for(int g=0;g<f;g++){ for(int i=0;i<n;i++){ F hi=mul(eq[i],xs[g]); eq[i]=add(eq[i],hi); eq[n+i]=hi; } n*=2; }
  F *row=R+(size_t)nr*N;
  for(int j=0;j<N;j++) row[j]=mul(eq[j&(n-1)], w[j>>f]);
  kind[nr]=kd; lvl[nr]=f; cfold[nr]=cf; pidx[nr]=pi_; nr++; if(nr>MAXR){fprintf(stderr,"rows\n");exit(1);} }
static void bindlow(F *w, size_t len, F x){ for(size_t i=0;i<len/2;i++) w[i]=add(w[2*i],mul(x,add(w[2*i+1],w[2*i]))); }

static int npts_u, npts_t1, npts_t2; static F pu[160], pt1[16], pt2[16];
static int q0n=37, q1n=28, P0[64], P1[64], nforce0=0, nforce1=0, force0[64], force1[64];
static void positions(int cnt, int npos, int *out, int *forced, int nforced){
  int n=0; for(int i=0;i<nforced;i++) out[n++]=forced[i];
  while(n<cnt){ int p=(int)(r64()&(uint64_t)(npos-1)); int d=0; for(int i=0;i<n;i++) if(out[i]==p) d=1; if(!d) out[n++]=p; } }
static int parse(const char *s, int *o){ int n=0; char *e; const char *p=s; while(*p){ long a=strtol(p,&e,10); long b=a; if(*e=='-'){ b=strtol(e+1,&e,10);} for(long v=a;v<=b;v++) o[n++]=(int)v; p=(*e==',')?e+1:e; } return n; }

// ---- challenge overrides -------------------------------------------------------------------------------
static F* chal(const char *nm){ // single names
  int a,b;
  if(sscanf(nm,"hz%d",&a)==1) return &hz[a]; if(sscanf(nm,"hg%d",&a)==1) return &hg[a];
  if(sscanf(nm,"dz%d.%d",&a,&b)==2) return &dz[a][b]; if(sscanf(nm,"dg%d.%d",&a,&b)==2) return &dg[a][b];
  if(sscanf(nm,"fg%d",&a)==1) return &fg[a]; if(sscanf(nm,"lz%d",&a)==1) return &lz[a]; if(sscanf(nm,"lg%d",&a)==1) return &lg[a];
  if(sscanf(nm,"qg%d",&a)==1) return &qg[a]; if(!strcmp(nm,"sw")) return &sw; if(sscanf(nm,"x%d",&a)==1) return &xs[a];
  fprintf(stderr,"bad challenge name %s\n",nm); exit(1); }
static int expand(const char *nm, F **out){ int n=0; int a;
  if(!strcmp(nm,"hz*")){ out[n++]=&hz[0]; out[n++]=&hz[1]; }
  else if(!strcmp(nm,"hg*")){ out[n++]=&hg[0]; out[n++]=&hg[1]; }
  else if(!strcmp(nm,"lz*")){ out[n++]=&lz[0]; out[n++]=&lz[1]; }
  else if(!strcmp(nm,"lg*")){ out[n++]=&lg[0]; out[n++]=&lg[1]; }
  else if(!strcmp(nm,"dz*")){ for(int f=0;f<7;f++) for(int s=0;s<NS[f];s++) out[n++]=&dz[f][s]; }
  else if(!strcmp(nm,"dg*")){ for(int f=0;f<7;f++) for(int s=0;s<NS[f];s++) out[n++]=&dg[f][s]; }
  else if(!strcmp(nm,"fg*")){ for(int f=0;f<7;f++) out[n++]=&fg[f]; }
  else if(!strcmp(nm,"x*")){ for(int f=0;f<7;f++) out[n++]=&xs[f]; }
  else if(!strcmp(nm,"qg*")){ for(int q=0;q<q0n;q++) out[n++]=&qg[q]; }
  else if(sscanf(nm,"dz%d.*",&a)==1 && strchr(nm,'*')){ for(int s=0;s<NS[a];s++) out[n++]=&dz[a][s]; }
  else if(sscanf(nm,"dg%d.*",&a)==1 && strchr(nm,'*')){ for(int s=0;s<NS[a];s++) out[n++]=&dg[a][s]; }
  else if(!strcmp(nm,"allz")){ out[n++]=&hz[0]; out[n++]=&hz[1]; out[n++]=&lz[0]; out[n++]=&lz[1]; for(int f=0;f<7;f++) for(int s=0;s<NS[f];s++) out[n++]=&dz[f][s]; }
  else if(!strcmp(nm,"allg")){ out[n++]=&hg[0]; out[n++]=&hg[1]; out[n++]=&lg[0]; out[n++]=&lg[1]; out[n++]=&sw; for(int f=0;f<7;f++){ out[n++]=&fg[f]; for(int s=0;s<NS[f];s++) out[n++]=&dg[f][s]; } for(int q=0;q<q0n;q++) out[n++]=&qg[q]; }
  else out[n++]=chal(nm);
  return n; }
static void apply_ov(char *spec){ // name=val,name=val ; val: 0 | 1 | @name | subK | #int | ^name (square) | pK@name (2^K-th power)
  char *save; for(char *tok=strtok_r(spec,",",&save); tok; tok=strtok_r(NULL,",",&save)){
    char *e=strchr(tok,'='); if(!e){ fprintf(stderr,"bad override %s\n",tok); exit(1);} *e=0; const char *v=e+1;
    F *tg[256]; int n=expand(tok,tg);
    for(int i=0;i<n;i++){
      if(!strcmp(v,"0")) *tg[i]=mk(0,0); else if(!strcmp(v,"1")) *tg[i]=mk(1,0);
      else if(v[0]=='@') *tg[i]=*chal(v+1);
      else if(v[0]=='^'){ F y=*chal(v+1); *tg[i]=mul(y,y); }
      else if(v[0]=='/'){ *tg[i]=inv(*chal(v+1)); }
      else if(v[0]=='p'){ int k=atoi(v+1); const char *at=strchr(v,'@'); F y=*chal(at+1); for(int j=0;j<k;j++) y=mul(y,y); *tg[i]=y; }
      else if(!strncmp(v,"sub",3)) *tg[i]=fsub(atoi(v+3));
      else if(v[0]=='#') *tg[i]=mk(strtoull(v+1,0,10),0);
      else if(!strcmp(v,"rnd")) *tg[i]=frnd();
      else { fprintf(stderr,"bad value %s\n",v); exit(1);} } } }

// ---- linear algebra ------------------------------------------------------------------------------------
typedef struct { int j,p; F cf; } Col;
static inline F val(const F *row, Col c){ F v=row[c.j]; if(c.p>=0 && !isz(row[c.p])) v=add(v,mul(c.cf,row[c.p])); return v; }
// M: m rows, width Wd = nS + m (augmentation = identity).  Rows < nbase are inserted (pivots); rows >= nbase are
// reduced against the base pivots only and left in place as residuals.  inc[i] (i<nbase) = independent.
static int elim(F *M, int m, int nS, int nbase, char *inc){
  size_t Wd=(size_t)nS+m; int *pc=malloc(m*sizeof(int)), *pr=malloc(m*sizeof(int)); int np=0;
  for(int i=0;i<m;i++){ F *ri=M+(size_t)i*Wd;
    for(int j=0;j<np;j++){ F f=ri[pc[j]]; if(isz(f)) continue; F *pj=M+(size_t)pr[j]*Wd;
      axpy(ri+pc[j],pj+pc[j],f,nS-pc[j]); axpy(ri+nS,pj+nS,f,pr[j]+1); }
    if(i>=nbase) continue;
    int p=0; while(p<nS && isz(ri[p])) p++;
    inc[i]=(p<nS); if(p==nS) continue;
    F iv=inv(ri[p]); scal(ri+p,iv,nS-p); scal(ri+nS,iv,i+1);
    pc[np]=p; pr[np]=i; np++; }
  free(pc); free(pr); return np; }
// plain insertion elimination on n rows of full width Wd, pivots searched in the first nS columns.
static int elim2(F *T, int n, int nS, size_t Wd, char *inc){
  int pc[512], pr[512]; int np=0;
  for(int i=0;i<n;i++){ F *ri=T+(size_t)i*Wd;
    for(int j=0;j<np;j++){ F f=ri[pc[j]]; if(isz(f)) continue; F *pj=T+(size_t)pr[j]*Wd; axpy(ri,pj,f,(long)Wd); }
    int p=0; while(p<nS && isz(ri[p])) p++;
    if(inc) inc[i]=(p<nS); if(p==nS) continue;
    F iv=inv(ri[p]); scal(ri,iv,(long)Wd);
    pc[np]=p; pr[np]=i; np++; }
  return np; }
static F *SCR; // scratch for small eliminations
static int srank(F *M, int nS, size_t Wd, int *idx, int n, char *inc){ // rank of residual rows idx[0..n) in order, main part only
  for(int i=0;i<n;i++) memcpy(SCR+(size_t)i*nS, M+(size_t)idx[i]*Wd, (size_t)nS*sizeof(F));
  return elim2(SCR,n,nS,nS,inc); }
// verify relation lam (length m over ord) on columns V
static F *acc;
static int verify_rel(const F *lam, int m, const int *ord, const Col *V, int nV){
  memset(acc,0,N*sizeof(F));
  for(int k=0;k<m;k++){ if(isz(lam[k])) continue; const F *row=R+(size_t)ord[k]*N; F l=lam[k];
    axpy(acc,row,l,N); }
  int bad=0; for(int c=0;c<nV;c++) if(!isz(val(acc,V[c]))) bad++;
  return bad; }
// kernel parametrisation of {m supported on coords L : m_{f+1}=0}; f<0 => plain columns
static int kercols(const int *L, int nL, int f, Col *out){
  int n=0; if(f<0){ for(int i=0;i<nL;i++){ out[n].j=L[i]; out[n].p=-1; out[n].cf=mk(0,0); n++; } return n; }
  int G=1<<(f+1); F eq[128]; eq[0]=mk(1,0); int e=1;
  for(int g=0;g<=f;g++){ for(int i=0;i<e;i++){ F hi=mul(eq[i],xs[g]); eq[i]=add(eq[i],hi); eq[e+i]=hi; } e*=2; }
  int i=0; while(i<nL){ int k=i; while(k<nL && L[k]/G==L[i]/G) k++;
    int p=-1; for(int t=k-1;t>=i;t--) if(!isz(eq[L[t]&(G-1)])){ p=t; break; }
    F ip=mk(0,0); if(p>=0) ip=inv(eq[L[p]&(G-1)]);
    for(int t=i;t<k;t++){ if(t==p) continue; out[n].j=L[t]; if(p>=0){ out[n].p=L[p]; out[n].cf=mul(eq[L[t]&(G-1)],ip); } else { out[n].p=-1; out[n].cf=mk(0,0);} n++; }
    i=k; }
  return n; }

int main(int argc, char **argv){
  uint64_t seed=1; int full=0; char *ov=NULL; const char *tagname="rnd"; int notri=0;
  int bruteU=0; int condonly=0; int nx0=0, nx1=0, X0[32], X1[32], nrx0=2, nrx1=2, autox=1; int verbose=0;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-p0")) nforce0=parse(argv[++i],force0);
    else if(!strcmp(argv[i],"-p1")) nforce1=parse(argv[++i],force1);
    else if(!strcmp(argv[i],"-x0")) nx0=parse(argv[++i],X0); else if(!strcmp(argv[i],"-x1")) nx1=parse(argv[++i],X1);
    else if(!strcmp(argv[i],"-nrx0")) nrx0=atoi(argv[++i]); else if(!strcmp(argv[i],"-nrx1")) nrx1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-noauto")) autox=0;
    else if(!strcmp(argv[i],"-full")) full=1; else if(!strcmp(argv[i],"-bruteU")) bruteU=1; else if(!strcmp(argv[i],"-condonly")) condonly=1; else if(!strcmp(argv[i],"-notri")) notri=1;
    else if(!strcmp(argv[i],"-ov")) ov=strdup(argv[++i]); else if(!strcmp(argv[i],"-tag")) tagname=argv[++i];
    else if(!strcmp(argv[i],"-A")) A=atol(argv[++i]); else if(!strcmp(argv[i],"-v")) verbose=1;
    else { fprintf(stderr,"unknown option %s\n",argv[i]); return 1; }
  }
  st=seed*0x1234567ULL+4242; binit();
  start_=N-(int)A; fb=start_-start_%FL;
  // draw every challenge and the positions, then apply overrides
  for(int s=0;s<2;s++){ hz[s]=frnd(); hg[s]=frnd(); lz[s]=frnd(); lg[s]=frnd(); }
  for(int f=0;f<7;f++){ xs[f]=frnd(); fg[f]=frnd(); for(int s=0;s<6;s++){ dz[f][s]=frnd(); dg[f][s]=frnd(); } }
  sw=frnd(); for(int q=0;q<64;q++) qg[q]=frnd();
  positions(q0n,1<<17,P0,force0,nforce0); positions(q1n,1<<16,P1,force1,nforce1);
  if(ov){ char *c=strdup(ov); apply_ov(c); free(c); }

  { int c1=isz(hg[0])||isz(hg[1]); int c2=feq(hz[0],hz[1])||feq(mul(hz[0],hz[1]),mk(1,0)); int c3=0;
    for(int s=0;s<6;s++) for(int t=0;t<2;t++) if(feq(dz[0][s],mul(hz[t],hz[t]))) c3=1;
    int c4=isz(fg[5]); int c5=isz(lg[0])&&isz(lg[1]); for(int f=0;f<5;f++) for(int s=0;s<NS[f];s++) if(!isz(dg[f][s])) c5=0; for(int q=0;q<q0n;q++) if(!isz(qg[q])) c5=0;
    printf("COND tag=%s C1(hg zero)=%d C2(hz1 in {hz0,1/hz0})=%d C3(dz0.s=hz_t^2)=%d C4(fg5=0)=%d C5(dg0..4=qg=lg=0)=%d any=%d\n",tagname,c1,c2,c3,c4,c5,c1|c2|c3|c4|c5);
    if(condonly) return 0; }
  // probes
  { int n=nx0; if(autox){ X0[n++]=P0[0]^1; }
    for(int k=0;k<nrx0;k++) X0[n++]=(int)(r64()&131071);
    int m=0; for(int i=0;i<n;i++){ int d=0; for(int q=0;q<q0n;q++) if(P0[q]==X0[i]) d=1; for(int t=0;t<m;t++) if(X0[t]==X0[i]) d=1; if(!d) X0[m++]=X0[i]; } nx0=m; }
  { int n=nx1; if(autox){ X1[n++]=0; X1[n++]=1; X1[n++]=P0[0]>>3; }
    for(int k=0;k<nrx1;k++) X1[n++]=(int)(r64()&65535);
    int m=0; for(int i=0;i<n;i++){ int d=0; for(int q=0;q<q1n;q++) if(P1[q]==X1[i]) d=1; for(int t=0;t<m;t++) if(X1[t]==X1[i]) d=1; if(!d) X1[m++]=X1[i]; } nx1=m; }
  R=aligned_alloc(64,(size_t)MAXR*N*sizeof(F)); tmp=malloc(N*sizeof(F)); acc=malloc(N*sizeof(F));
  F *W=calloc(N,sizeof(F)); F *dw[8]; for(int i=0;i<8;i++) dw[i]=malloc(N*sizeof(F));
  F *bq=malloc(8192*sizeof(F));
  // ---- rows (gamma_0 = 0: W starts at 0) ----
  for(int s=0;s<2;s++){ F z=hz[s]; F lp=z; for(int i=0;i<4;i++) lp=mul(lp,lp); bat(11,lp,bq); F pw=mk(1,0);
    for(int j=0;j<16;j++){ for(int i=0;i<2048;i++) tmp[16*i+j]=mul(bq[i],pw); pw=mul(pw,z); }
    addrow(tmp,0,K_NC,-1,-1); for(int i=0;i<N;i++) W[i]=add(W[i],mul(hg[s],tmp[i])); pu[npts_u++]=lp; }
  int log=15, nf=0;
  for(int level=0;level<2;level++){ int ll= level?3:4;
    for(int fold=0;fold<ll;fold++){ log--; size_t half=(size_t)1<<log; int ns=NS[nf];
      for(int s=0;s<ns;s++){ F z=dz[nf][s];
        if(nf==0){ F lp=z; for(int i=0;i<3;i++) lp=mul(lp,lp); bat(11,lp,bq); F pw=mk(1,0);
          for(int j=0;j<8;j++){ for(int i=0;i<2048;i++) dw[s][8*i+j]=mul(bq[i],pw); pw=mul(pw,z); } pu[npts_u++]=lp; }
        else { bat(log,z,dw[s]); if(nf==1) pt2[npts_t2++]=z; else if(nf==2) pt1[npts_t1++]=z; else if(nf==3) pu[npts_u++]=z; }
        for(int b=0;b<2;b++){ for(size_t t=0;t<half;t++){ tmp[2*t+b]=dw[s][t]; tmp[2*t+1-b]=mk(0,0);} addrow(tmp,nf,K_NC,-1,-1); } }
      for(size_t t=0;t<half;t++){ tmp[2*t]=W[2*t]; tmp[2*t+1]=mk(0,0);} addrow(tmp,nf,K_COEF,nf,0);
      for(size_t t=0;t<half;t++){ F u=add(W[2*t],W[2*t+1]); tmp[2*t]=u; tmp[2*t+1]=u; } addrow(tmp,nf,K_COEF,nf,1);
      bindlow(W,2*half,xs[nf]);
      for(size_t i=0;i<half;i++) W[i]=mul(fg[nf],W[i]);
      for(int s=0;s<ns;s++) for(size_t i=0;i<half;i++) W[i]=add(W[i],mul(dg[nf][s],dw[s][i]));
      nf++; }
    size_t len=(size_t)1<<log;
    if(level==1){ for(size_t i=0;i<len;i++){ memset(tmp,0,len*sizeof(F)); tmp[i]=mk(1,0); addrow(tmp,7,K_NC,-1,-1);} }
    else { for(size_t i=0;i<len;i++) W[i]=mul(sw,W[i]);
      for(int s=0;s<2;s++){ bat(11,lz[s],tmp); addrow(tmp,4,K_NC,-1,-1); for(size_t i=0;i<len;i++) W[i]=add(W[i],mul(lg[s],tmp[i])); } }
    if(level==0){
      for(int q=0;q<q0n;q++){ F al=mk((uint64_t)P0[q],0); bat(11,al,bq);
        for(int l=0;l<16;l++){ memset(tmp,0,N*sizeof(F)); for(int i=0;i<2048;i++) tmp[16*i+l]=bq[i]; addrow(tmp,0,K_NC,-1,-1); }
        for(int i=0;i<2048;i++) W[i]=add(W[i],mul(qg[q],bq[i])); pu[npts_u++]=al; } }
    else {
      for(int q=0;q<q1n;q++){ F be=mk((uint64_t)P1[q],0); bat(8,be,bq);
        for(int l=0;l<8;l++){ memset(tmp,0,2048*sizeof(F)); for(int k=0;k<256;k++) tmp[8*k+l]=bq[k]; addrow(tmp,4,K_NC,-1,-1); } } }
  }
  int nview=nr;
  for(int t=0;t<nx0;t++){ F al=mk((uint64_t)X0[t],0); bat(11,al,bq); for(int l=0;l<16;l++){ memset(tmp,0,N*sizeof(F)); for(int i=0;i<2048;i++) tmp[16*i+l]=bq[i]; addrow(tmp,0,K_X0,-1,t);} pu[npts_u++]=al; }
  for(int t=0;t<nx1;t++){ F be=mk((uint64_t)X1[t],0); bat(8,be,bq); for(int l=0;l<8;l++){ memset(tmp,0,2048*sizeof(F)); for(int k=0;k<256;k++) tmp[8*k+l]=bq[k]; addrow(tmp,4,K_X1,-1,t);} }
  printf("RUN tag=%s seed=%llu ov=%s A=%ld rows=%d(view %d) full=%d\n",tagname,(unsigned long long)seed,ov?ov:"-",A,nr,nview,full);
  printf(" P0:"); for(int i=0;i<q0n;i++) printf(" %d",P0[i]); printf("\n P1:"); for(int i=0;i<q1n;i++) printf(" %d",P1[i]); printf("\n");
  // ---- column sets ----
  F e0[16]; { e0[0]=mk(1,0); int n=1; for(int g=0;g<4;g++){ for(int i=0;i<n;i++){ F hi=mul(e0[i],xs[g]); e0[i]=add(e0[i],hi); e0[n+i]=hi; } n*=2; } }
  int *Ucoord=malloc(N*sizeof(int)), nU=0; for(int j=0;j<N;j++) if(j<PADS||j>=fb) Ucoord[nU++]=j;
  int *Scoord=malloc(N*sizeof(int)), nSc=0; { uint64_t save=st; st=seed*777+5;
    for(int a=0;a<2048;a++){ if(16*a>=PADS && 16*a<fb) continue;
      if(a<PW){ for(int l=0;l<16;l++) Scoord[nSc++]=16*a+l; }
      else { int l; do { l=(int)(r64()&15); } while(isz(e0[l])); Scoord[nSc++]=16*a+l; } }
    st=save; }
  if(bruteU){ nSc=0; for(int i=0;i<nU;i++) Scoord[nSc++]=Ucoord[i]; printf(" BRUTE: column set = all %d U coordinates (no Theorem-F reduction)\n",nSc); }
  Col *cols=malloc(N*sizeof(Col)), *vcols=malloc(N*sizeof(Col));
  int m=nr; size_t maxW=(size_t)nSc+m; F *M=malloc((size_t)m*maxW*sizeof(F)); SCR=malloc((size_t)400*maxW*sizeof(F));
  int *ord=malloc(m*sizeof(int)); char *inc=malloc(m+16); char inc2[512];
  int verfail=0, nver=0;
  // ---- main analysis: base = nc rows; tails = coef rows, probe lanes ----
  { int nS=kercols(Scoord,nSc,-1,cols); int nV=kercols(Ucoord,nU,-1,vcols); size_t Wd=(size_t)nS+m;
    int k=0; for(int i=0;i<nview;i++) if(kind[i]==K_NC) ord[k++]=i; int nbase=k;
    for(int i=0;i<nview;i++) if(kind[i]==K_COEF) ord[k++]=i;
    for(int i=nview;i<nr;i++) ord[k++]=i;
    for(int i=0;i<m;i++){ const F *row=R+(size_t)ord[i]*N; F *mi=M+(size_t)i*Wd; for(int c=0;c<nS;c++) mi[c]=val(row,cols[c]); memset(mi+nS,0,(size_t)m*sizeof(F)); mi[nS+i]=mk(1,0); }
    int rnc=elim(M,m,nS,nbase,inc);
    int idx[512]; int cbase=nbase; // coef rows at M-index cbase + 2f + b
    for(int i=0;i<14;i++) idx[i]=cbase+i; char asc[15]={0}, desc[15]={0};
    int rkC=srank(M,nS,Wd,idx,14,inc2); for(int i=0;i<14;i++) asc[i]='0'+inc2[i];
    for(int f=0;f<7;f++){ idx[2*f]=cbase+2*(6-f); idx[2*f+1]=cbase+2*(6-f)+1; } srank(M,nS,Wd,idx,14,inc2);
    for(int f=0;f<7;f++){ desc[2*(6-f)]='0'+inc2[2*f]; desc[2*(6-f)+1]='0'+inc2[2*f+1]; }
    char pair[8]={0}, wo[8]={0}, c0s[8]={0}, c1s[8]={0};
    for(int f=0;f<7;f++){ idx[0]=cbase+2*f; idx[1]=cbase+2*f+1; pair[f]='0'+srank(M,nS,Wd,idx,2,NULL);
      int n=0; for(int i=0;i<14;i++) if(i/2!=f) idx[n++]=cbase+i; int r=srank(M,nS,Wd,idx,n,NULL); wo[f]=(char)('a'+r); }
    int ev[7], od[7]; for(int f=0;f<7;f++){ ev[f]=cbase+2*f; od[f]=cbase+2*f+1; }
    int rev=srank(M,nS,Wd,ev,7,NULL), rod=srank(M,nS,Wd,od,7,NULL);
    printf(" MAIN cols=%d rank_nc=%d (of %d) rank_coef_mod_nc=%d kappa0=%d asc=%s desc=%s pair=%s rank_without_fold(a=0)=%s rank_c0s=%d rank_c1s=%d\n",nS,rnc,nbase,rkC,13-rkC,asc,desc,pair,wo,rev,rod);

    { // claim relation: D_0=0, H_f = c0_f + x_f D_f + x_f(x_f+1) c1_f, D_{f+1} = fg_f H_f (times sw after f=3); D_7 = 0 mod nc
      F co[14]; for(int i=0;i<14;i++) co[i]=mk(0,0);
      for(int f=0;f<7;f++){ for(int i=0;i<14;i++) co[i]=mul(co[i],xs[f]); co[2*f]=add(co[2*f],mk(1,0)); co[2*f+1]=add(co[2*f+1],mul(xs[f],add(xs[f],mk(1,0))));
        if(f<6) for(int i=0;i<14;i++){ co[i]=mul(co[i],fg[f]); if(f==3) co[i]=mul(co[i],sw); } }   /* co = coefficients of H_6 (not multiplied by fg_6) */
      F *v=calloc(nS,sizeof(F)); for(int i=0;i<14;i++) if(!isz(co[i])) axpy(v,M+(size_t)(cbase+i)*Wd,co[i],nS);
      int bad=0, nzc=0; for(int c=0;c<nS;c++) if(!isz(v[c])) bad++; for(int i=0;i<14;i++) if(!isz(co[i])) nzc++; free(v);
      printf(" CLAIMREL(H6): H_6 = 0 mod nc with the coefficients of section 3.1: %s (%d nonzero coefficients)\n",bad?"VIOLATED":"holds",nzc); }
    // probes
    int off=cbase+14;
    for(int t=0;t<nx0+nx1;t++){ int isx0=t<nx0; int nl=isx0?16:8; int base=isx0? off+16*t : off+16*nx0+8*(t-nx0);
      int n=0; for(int l=0;l<nl;l++) idx[n++]=base+l; int dnc=srank(M,nS,Wd,idx,n,NULL);
      for(int i=0;i<14;i++) idx[n++]=cbase+i; int tot=srank(M,nS,Wd,idx,n,NULL);
      // order coef | lanes : d over T0
      int kx=tot-dnc; int dT0=tot-rkC;
      printf(" PROBE level=%d row=%d d_nc=%d rank_coef_mod_nc+x=%d Kx=%s d_T0=%d\n",isx0?0:1,isx0?X0[t]:X1[t-nx0],dnc,kx,kx==13?"ok":"FAIL",dT0); }
    if(full){ // verify every relation on U
      for(int i=0;i<nbase;i++) if(!inc[i]){ nver++; int b=verify_rel(M+(size_t)i*Wd+nS,m,ord,vcols,nV); if(b){ verfail++; if(verbose) printf("  verify: base row %d relation fails on %d U columns\n",i,b); } }
      int nt=m-nbase; for(int i=0;i<nt;i++) memcpy(SCR+(size_t)i*Wd,M+(size_t)(nbase+i)*Wd,Wd*sizeof(F));
      char *inc3=malloc(nt); elim2(SCR,nt,nS,Wd,inc3);
      for(int i=0;i<nt;i++) if(!inc3[i]){ nver++; int b=verify_rel(SCR+(size_t)i*Wd+nS,m,ord,vcols,nV); if(b){ verfail++; if(verbose) printf("  verify: tail row %d relation fails on %d U columns\n",i,b); } }
      free(inc3); printf(" VERIFY main: %d relations checked on all %d U coordinates, %d failed\n",nver,nV,verfail); }
    fflush(stdout); }
  // ---- TRI: rank of the coefficient rows on W_f = {m in F^U : nc(m)=0, m_{f+1}=0} ----
  char tri[8]={0}, cum[8]={0}, hi[8]={0};
  if(!notri){ int mt=nview; // nc + 14 coef
    for(int f=0;f<7;f++){ int nS=kercols(Scoord,nSc,f,cols); size_t Wd=(size_t)nS+mt;
      int k=0; for(int i=0;i<nview;i++) if(kind[i]==K_NC) ord[k++]=i; int nbase=k; for(int i=0;i<nview;i++) if(kind[i]==K_COEF) ord[k++]=i;
      for(int i=0;i<mt;i++){ const F *row=R+(size_t)ord[i]*N; F *mi=M+(size_t)i*Wd; for(int c=0;c<nS;c++) mi[c]=val(row,cols[c]); memset(mi+nS,0,(size_t)mt*sizeof(F)); mi[nS+i]=mk(1,0); }
      int rN=elim(M,mt,nS,nbase,inc); int idx[16];
      idx[0]=nbase+2*f; idx[1]=nbase+2*f+1; int rf=srank(M,nS,Wd,idx,2,NULL);
      int n=0; for(int i=0;i<2*(f+1);i++) idx[n++]=nbase+i; int rc=srank(M,nS,Wd,idx,n,NULL);
      n=0; for(int i=2*(f+1);i<14;i++) idx[n++]=nbase+i; int rh= n? srank(M,nS,Wd,idx,n,NULL):0;
      tri[f]='0'+rf; cum[f]=(char)('a'+rc); hi[f]='0'+rh;
      int vf=0, nv=0;
      if(full){ int nV=kercols(Ucoord,nU,f,vcols);
        for(int i=0;i<nbase;i++) if(!inc[i]){ nv++; if(verify_rel(M+(size_t)i*Wd+nS,mt,ord,vcols,nV)) vf++; }
        for(int i=0;i<14;i++) memcpy(SCR+(size_t)i*Wd,M+(size_t)(nbase+i)*Wd,Wd*sizeof(F));
        char inc3[16]; elim2(SCR,14,nS,Wd,inc3);
        for(int i=0;i<14;i++) if(!inc3[i]){ nv++; if(verify_rel(SCR+(size_t)i*Wd+nS,mt,ord,vcols,nV)) vf++; }
        nver+=nv; verfail+=vf; }
      printf(" TRI f=%d cols=%d rank_nc_on_ker=%d rank_coef_f=%d rank_coef_folds<=f=%d rank_coef_folds>f=%d%s",f,nS,rN,rf,rc,rh,full?"":"\n");
      if(full) printf(" verify: %d relations, %d failed\n",nv,vf);
      fflush(stdout); } }
  // ---- D: lane-slice vectors, rank on the prefix a < PW versus on all nonzero words ----
  int dpre, dall, nD;
  { int n=npts_u+npts_t1+npts_t2; nD=n; int nw=0; int *wl=malloc(2048*sizeof(int)); for(int a=0;a<2048;a++){ if(16*a>=PADS && 16*a<fb) continue; wl[nw++]=a; }
    F *Dm=malloc((size_t)n*nw*sizeof(F)); F *b13=malloc(8192*sizeof(F)); int r=0;
    for(int i=0;i<npts_u;i++,r++){ bat(11,pu[i],b13); for(int c=0;c<nw;c++) Dm[(size_t)r*nw+c]=b13[wl[c]]; }
    for(int i=0;i<npts_t1;i++,r++){ bat(12,pt1[i],b13); for(int c=0;c<nw;c++) Dm[(size_t)r*nw+c]=b13[2*wl[c]]; }
    for(int i=0;i<npts_t2;i++,r++){ bat(13,pt2[i],b13); for(int c=0;c<nw;c++) Dm[(size_t)r*nw+c]=b13[4*wl[c]]; }
    F *D2=malloc((size_t)n*nw*sizeof(F)); memcpy(D2,Dm,(size_t)n*nw*sizeof(F)); dall=elim2(D2,n,nw,nw,NULL);
    for(int i=0;i<n;i++) for(int c=0;c<PW;c++) D2[(size_t)i*PW+c]=Dm[(size_t)i*nw+c]; dpre=elim2(D2,n,PW,PW,NULL);
    printf(" D: %d slice vectors (incl. %d probes); rank on prefix a<%d = %d; rank on all nonzero words = %d  => Theorem-F column set %s\n",n,nx0,PW,dpre,dall,dpre==dall?"exact":"NOT JUSTIFIED"); }
  printf("RES tag=%s seed=%llu ov=%s Dok=%d full=%d verify=%s tri=%s cum=%s hi=%s\n",tagname,(unsigned long long)seed,ov?ov:"-",dpre==dall,full, full?(verfail?"FAIL":"ok"):"-", tri,cum,hi);
  return 0; }
