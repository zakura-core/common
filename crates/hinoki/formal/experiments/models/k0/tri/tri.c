// k0/tri: per-fold triangular ranks for (K0).  Row builder follows consolidate/rk.c (checked against
// src/pcs/beep/mod.rs prove_or_verify); gamma_0 = 0 throughout (view T_0).  No pads/mixer: ranks on F^U only.
// -spec 0: all batching scalars random nonzero.
// -spec 1: private scalars zero except the two header pins and fold-0 DEEP point 0 (proof's specialisation).
// -spec 2: private scalars zero except the two header pins.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
#include <omp.h>
typedef struct { uint64_t l, h; } F;
static inline F mk(uint64_t l, uint64_t h){ F r={l,h}; return r; }
static inline F add(F a, F b){ return mk(a.l^b.l, a.h^b.h); }
static inline int isz(F a){ return (a.l|a.h)==0; }
static inline void cl(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi){
  __m128i r=_mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)a),_mm_cvtsi64_si128((long long)b),0);
  *lo=(uint64_t)_mm_cvtsi128_si64(r); *hi=(uint64_t)_mm_extract_epi64(r,1); }
static inline F mul(F a, F b){
  uint64_t p0l,p0h,p1l,p1h,p2l,p2h,p3l,p3h;
  cl(a.l,b.l,&p0l,&p0h); cl(a.l,b.h,&p1l,&p1h); cl(a.h,b.l,&p2l,&p2h); cl(a.h,b.h,&p3l,&p3h);
  uint64_t w0=p0l, w1=p0h^p1l^p2l, w2=p1h^p2h^p3l, w3=p3h;
  uint64_t tl,th; cl(w3,0x87,&tl,&th); w1^=tl; w2^=th;
  cl(w2,0x87,&tl,&th); w0^=tl; w1^=th;
  return mk(w0,w1); }
static F inv(F a){ F r=mk(1,0), s=a; for(int i=1;i<128;i++){ s=mul(s,s); r=mul(r,s);} return r; }
static uint64_t st;
static uint64_t r64(void){ uint64_t z=(st+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static F frnd(void){ F x; do { x=mk(r64(),r64()); } while(isz(x)); return x; }
#define ML 18
static F nrm[ML], nin[ML];
static void binit(void){ for(int i=0;i<ML;i++){ F v=mk(1ULL<<i,0); for(int j=0;j<i;j++) v=mul(v,add(v,nrm[j])); nrm[i]=v; nin[i]=inv(v);} }
static void bat(int log, F pt, F *o){ o[0]=mk(1,0); size_t len=1; F v=pt;
  for(int i=0;i<log;i++){ F n=mul(v,nin[i]); for(size_t j=0;j<len;j++) o[len+j]=mul(o[j],n); len*=2; v=mul(v,add(v,nrm[i])); } }
enum { N=32768, PADS=2048, FL=128 };
static long A=30100; static int start_, fb;
static F *R; static int nr=0, maxr=1300; static int tag[1300]; // tag: -1 nc, 2f / 2f+1 coefficient rows of fold f
static F xs[8]; static int nf=0;
static F *tmp;
static void addrow(const F *w, int f, int tg){
  F eq[128]; eq[0]=mk(1,0); int n=1;
  for(int g=0;g<f;g++){ for(int i=0;i<n;i++){ F hi=mul(eq[i],xs[g]); eq[i]=add(eq[i],hi); eq[n+i]=hi; } n*=2; }
  F *row=R+(size_t)nr*N;
  for(int j=0;j<N;j++) row[j]=mul(eq[j&(n-1)], w[j>>f]);
  tag[nr]=tg; nr++; if(nr>maxr){fprintf(stderr,"rows\n");exit(1);} }
static void bindlow(F *w, size_t len, F x){ for(size_t i=0;i<len/2;i++) w[i]=add(w[2*i],mul(x,add(w[2*i+1],w[2*i]))); }
static int rank(F *M, int nrow, size_t nc, char *inc){
  int *pc=malloc(nrow*sizeof(int)), *pr=malloc(nrow*sizeof(int)); int np=0;
  for(int i=0;i<nrow;i++){ F *ri=M+(size_t)i*nc;
    for(int j=0;j<np;j++){ F f=ri[pc[j]]; if(isz(f)) continue; F *pj=M+(size_t)pr[j]*nc; size_t c0=pc[j];
      #pragma omp parallel for schedule(static) if(0)
      for(size_t c=c0;c<nc;c++) ri[c]=add(ri[c],mul(f,pj[c])); }
    size_t p=0; while(p<nc && isz(ri[p])) p++;
    if(inc) inc[i]=(p<nc);
    if(p==nc) continue;
    F iv=inv(ri[p]); for(size_t c=p;c<nc;c++) ri[c]=mul(ri[c],iv);
    pc[np]=(int)p; pr[np]=i; np++; }
  free(pc); free(pr); return np; }
static int q0n=37, q1n=28, P0[128], P1[128], nforce0=0, nforce1=0, force0[128], force1[128];
static void positions(int cnt, int npos, int *out, int *forced, int nforced){
  int n=0; for(int i=0;i<nforced;i++) out[n++]=forced[i];
  while(n<cnt){ int p=(int)(r64()&(uint64_t)(npos-1)); int d=0; for(int i=0;i<n;i++) if(out[i]==p) d=1; if(!d) out[n++]=p; } }
static int parse(const char *s, int *o){ int n=0; char *e; const char *p=s; while(*p){ long a=strtol(p,&e,10); long b=a; if(*e=='-'){ b=strtol(e+1,&e,10);} for(long v=a;v<=b;v++) o[n++]=(int)v; p=(*e==',')?e+1:e; } return n; }
static int spec=0;
static F priv(int keep){ F g=frnd(); return (spec==0||keep)? g : mk(0,0); }   // always consumes randomness
int main(int argc, char **argv){
  uint64_t seed=1; int fmask=0x7e; int check=0; long ncsub=0;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-p0")) nforce0=parse(argv[++i],force0);
    else if(!strcmp(argv[i],"-p1")) nforce1=parse(argv[++i],force1);
    else if(!strcmp(argv[i],"-A")) A=atol(argv[++i]);
    else if(!strcmp(argv[i],"-q0n")) q0n=atoi(argv[++i]); else if(!strcmp(argv[i],"-q1n")) q1n=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-spec")) spec=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-folds")) fmask=(int)strtol(argv[++i],0,0);
    else if(!strcmp(argv[i],"-check")) check=1;
    else if(!strcmp(argv[i],"-cols")) ncsub=atol(argv[++i]);
  }
  st=seed*0x1234567ULL+99; binit();
  start_=N-(int)A; fb=start_-start_%FL;
  R=aligned_alloc(64,(size_t)maxr*N*sizeof(F)); tmp=malloc(N*sizeof(F));
  F *W=calloc(N,sizeof(F)); F *dw[8]; for(int i=0;i<8;i++) dw[i]=malloc(N*sizeof(F));
  F *bq=malloc(8192*sizeof(F));
  // header pins (mod.rs l.265-272, 803-811): weight[16 i + j] = X_i(z^16) z^j ; gamma_0 = 0
  for(int s=0;s<2;s++){ F z=frnd(); F lp=z; for(int i=0;i<4;i++) lp=mul(lp,lp); bat(11,lp,bq); F pw=mk(1,0);
    for(int j=0;j<16;j++){ for(int i=0;i<2048;i++) tmp[16*i+j]=mul(bq[i],pw); pw=mul(pw,z); }
    addrow(tmp,0,-1); F g=priv(1); for(int i=0;i<N;i++) W[i]=add(W[i],mul(g,tmp[i])); }
  int log=15; int ns0[4]={6,6,5,5}, ns1[3]={5,5,5};
  for(int level=0;level<2;level++){ int ll= level?3:4;
    for(int fold=0;fold<ll;fold++){ log--; size_t half=(size_t)1<<log; int ns= level? ns1[fold]: ns0[fold];
      for(int s=0;s<ns;s++){ F z=frnd();
        if(level==0&&fold==0){ F lp=z; for(int i=0;i<3;i++) lp=mul(lp,lp); bat(11,lp,bq); F pw=mk(1,0);
          for(int j=0;j<8;j++){ for(int i=0;i<2048;i++) dw[s][8*i+j]=mul(bq[i],pw); pw=mul(pw,z); } }
        else bat(log,z,dw[s]);
        for(int b=0;b<2;b++){ for(size_t t=0;t<half;t++){ tmp[2*t+b]=dw[s][t]; tmp[2*t+1-b]=mk(0,0);} addrow(tmp,nf,-1); } }
      for(size_t t=0;t<half;t++){ tmp[2*t]=W[2*t]; tmp[2*t+1]=mk(0,0);} addrow(tmp,nf,2*nf);
      for(size_t t=0;t<half;t++){ F u=add(W[2*t],W[2*t+1]); tmp[2*t]=u; tmp[2*t+1]=u; } addrow(tmp,nf,2*nf+1);
      F x=frnd(); int isfold0=(nf==0); xs[nf++]=x; bindlow(W,2*half,x);
      F g=frnd(); for(size_t i=0;i<half;i++) W[i]=mul(g,W[i]);
      for(int s=0;s<ns;s++){ F gs=priv(spec==1 && isfold0 && s==0); for(size_t i=0;i<half;i++) W[i]=add(W[i],mul(gs,dw[s][i])); } }
    size_t len=(size_t)1<<log;
    if(level==1){ for(size_t i=0;i<len;i++){ memset(tmp,0,len*sizeof(F)); tmp[i]=mk(1,0); addrow(tmp,nf,-1);} }
    else { F g=frnd(); for(size_t i=0;i<len;i++) W[i]=mul(g,W[i]);
      for(int s=0;s<2;s++){ F z=frnd(); bat(11,z,tmp); addrow(tmp,nf,-1); F gs=priv(0); for(size_t i=0;i<len;i++) W[i]=add(W[i],mul(gs,tmp[i])); } }
    if(level==0){ positions(q0n,1<<17,P0,force0,nforce0);
      for(int q=0;q<q0n;q++){ F al=mk((uint64_t)P0[q],0); bat(11,al,bq);
        for(int l=0;l<16;l++){ memset(tmp,0,N*sizeof(F)); for(int i=0;i<2048;i++) tmp[16*i+l]=bq[i]; addrow(tmp,0,-1); }
        F gs=priv(0); for(int i=0;i<2048;i++) W[i]=add(W[i],mul(gs,bq[i])); } }
    else { positions(q1n,1<<16,P1,force1,nforce1);
      for(int q=0;q<q1n;q++){ F be=mk((uint64_t)P1[q],0); bat(8,be,bq);
        for(int l=0;l<8;l++){ memset(tmp,0,2048*sizeof(F)); for(int k=0;k<256;k++) tmp[8*k+l]=bq[k]; addrow(tmp,4,-1); } } }
  }
  printf("seed=%llu spec=%d A=%ld first_block=%d rows=%d q0n=%d q1n=%d\n",(unsigned long long)seed,spec,A,fb,nr,q0n,q1n);
  printf(" P0:"); for(int i=0;i<q0n;i++) printf(" %d",P0[i]); printf("\n P1:"); for(int i=0;i<q1n;i++) printf(" %d",P1[i]); printf("\n");
  char *inc=malloc(nr);
  for(int f=0;f<7;f++){ if(!((fmask>>f)&1)) continue; int Fd=f+1, G=1<<Fd; F eq[128]; eq[0]=mk(1,0); int n=1;
    for(int g=0;g<Fd;g++){ for(int i=0;i<n;i++){ F hi=mul(eq[i],xs[g]); eq[i]=add(eq[i],hi); eq[n+i]=hi; } n*=2; }
    F il=inv(eq[G-1]); F rat[128]; for(int c=0;c<G-1;c++) rat[c]=mul(eq[c],il);
    int *cols=malloc(N*sizeof(int)); size_t ncol=0;
    for(int j=0;j<N;j++){ if(j>=PADS && j<fb) continue; if((j&(G-1))==G-1) continue; cols[ncol++]=j; }
    if(check){ // validate the parametrisation: a random parameter vector expands to m in F^U with m_{f+1}=0
      F *m=calloc(N,sizeof(F)); for(size_t c=0;c<ncol;c++) m[cols[c]]=frnd();
      for(int j=G-1;j<N;j+=G){ if(j>=PADS && j<fb) continue; F s=mk(0,0); for(int c=0;c<G-1;c++) s=add(s,mul(rat[c],m[j-(G-1)+c])); m[j]=s; }
      int bad=0, zr=0; for(int j=PADS;j<fb;j++) if(!isz(m[j])) zr++;
      size_t L=N; for(int g=0;g<Fd;g++){ bindlow(m,L,xs[g]); L/=2; } for(size_t i=0;i<L;i++) if(!isz(m[i])) bad++;
      printf(" CHECK fold %d: parameters %zu = |U|(1-2^-%d) = %d ; nonzero entries of m_%d: %d ; nonzero in zero region: %d\n",f,ncol,Fd,(PADS+N-fb)/G*(G-1),Fd,bad,zr); free(m); }
    if(ncsub>0 && (size_t)ncsub<ncol){ uint64_t sv=st; st=seed*777+f; for(size_t c=0;c<(size_t)ncsub;c++){ size_t j=c+(size_t)(r64()%(ncol-c)); int t=cols[c]; cols[c]=cols[j]; cols[j]=t; } ncol=ncsub; st=sv; }
    int *ord=malloc(nr*sizeof(int)); int m=0; for(int i=0;i<nr;i++) if(tag[i]<0) ord[m++]=i; int nN=m;
    for(int g=f;g>=0;g--) for(int i=0;i<nr;i++) if(tag[i]==2*g||tag[i]==2*g+1) ord[m++]=i;
    F *M=malloc((size_t)m*ncol*sizeof(F));
    for(int i=0;i<m;i++){ F *row=R+(size_t)ord[i]*N; for(size_t c=0;c<ncol;c++){ int j=cols[c]; int last=j|(G-1); F v=row[j]; if(!isz(row[last])) v=add(v,mul(rat[j&(G-1)],row[last])); M[(size_t)i*ncol+c]=v; } }
    rank(M,m,ncol,inc); int a0=0; for(int i=0;i<nN;i++) a0+=inc[i]; int cum=0; for(int i=nN;i<m;i++) cum+=inc[i];
    printf(" TRI fold %d: cols %zu; rank nc on {m_%d=0} = %d; fold-%d rows independent on W_%d: %d of 2; folds 0..%d rows on W_%d: rank %d of %d  [",f,ncol,Fd,a0,f,f,inc[nN]+inc[nN+1],f,f,cum,m-nN);
    for(int i=nN;i<m;i++) printf("%d",inc[i]); printf("]\n"); fflush(stdout);
    free(M); free(cols); free(ord); }
  return 0; }
