// k0alt.c -- exact GF(2^128) checks for proof attempt B of (K0) ("freshest source" route).
// Row builder written from crates/hinoki/src/pcs/beep/mod.rs l.769-1005 (prove_or_verify), l.499-528
// (interleaved weights), commitment.rs l.207-219 (rows), l.271-304 (NovelBasis), binary_field.rs l.373-388.
// Field arithmetic and PRNG taken from formal/experiments/models/consolidate/rk.c.
// View at gamma_0 = 0 (T_0). All ranks are ranks of functionals restricted to the coordinates U.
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
static const F ONE={1,0}, ZERO={0,0};
static uint64_t st;
static uint64_t r64(void){ uint64_t z=(st+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static F frnd(void){ F x; do { x=mk(r64(),r64()); } while(isz(x)); return x; }
#define ML 18
static F nrm[ML], nin[ML];
static void binit(void){ for(int i=0;i<ML;i++){ F v=mk(1ULL<<i,0); for(int j=0;j<i;j++) v=mul(v,add(v,nrm[j])); nrm[i]=v; nin[i]=inv(v);} }
static void bat(int log, F pt, F *o){ o[0]=ONE; size_t len=1; F v=pt;
  for(int i=0;i<log;i++){ F n=mul(v,nin[i]); for(size_t j=0;j<len;j++) o[len+j]=mul(o[j],n); len*=2; v=mul(v,add(v,nrm[i])); } }
static F X2(F z){ return mul(mul(z,add(z,nrm[0])),nin[1]); }   // basis polynomial of index 2

enum { N=32768, PADS=2048 };
static int fb=2560;                      // first mixed block start; zero region [2048, fb)
static F xs[8]; static int nf=0;
// pull a functional on m_f (length N>>f) back to m_0 (mod.rs l.742-747 bind_low, binary_field.rs l.373)
static void pull(const F *w, int f, F *row){
  F eq[128]; eq[0]=ONE; int n=1;
  for(int g=0;g<f;g++){ for(int i=0;i<n;i++){ F hi=mul(eq[i],xs[g]); eq[i]=add(eq[i],hi); eq[n+i]=hi; } n*=2; }
  for(int j=0;j<N;j++) row[j]=mul(eq[j&(n-1)], w[j>>f]); }
static void bindlow(F *w, size_t len, F x){ for(size_t i=0;i<len/2;i++) w[i]=add(w[2*i],mul(x,add(w[2*i+1],w[2*i]))); }

// ---- incremental eliminator on a column set ----
static int *cols; static size_t ncol; static F *M; static int *pc; static int np=0, maxp;
static void el_init(int maxrows){ maxp=maxrows; M=aligned_alloc(64,(size_t)maxrows*ncol*sizeof(F)); pc=malloc(maxrows*sizeof(int)); np=0; }
static int insert(const F *full){
  if(np>=maxp){ fprintf(stderr,"too many rows\n"); exit(1); }
  F *ri=M+(size_t)np*ncol; for(size_t c=0;c<ncol;c++) ri[c]=full[cols[c]];
  for(int j=0;j<np;j++){ F f=ri[pc[j]]; if(isz(f)) continue; F *pj=M+(size_t)j*ncol; size_t c0=pc[j];
    for(size_t c=c0;c<ncol;c++) ri[c]=add(ri[c],mul(f,pj[c])); }
  size_t p=0; while(p<ncol && isz(ri[p])) p++;
  if(p==ncol) return 0;
  F iv=inv(ri[p]); for(size_t c=p;c<ncol;c++) ri[c]=mul(ri[c],iv);
  pc[np++]=(int)p; return 1; }
static int rank_small(F *A, int nrow, int nc){ int r=0;   // plain Gaussian elimination, destroys A
  for(int c=0;c<nc && r<nrow;c++){ int p=-1; for(int i=r;i<nrow;i++) if(!isz(A[i*nc+c])){p=i;break;} if(p<0) continue;
    for(int j=0;j<nc;j++){ F t=A[r*nc+j]; A[r*nc+j]=A[p*nc+j]; A[p*nc+j]=t; }
    F iv=inv(A[r*nc+c]); for(int j=0;j<nc;j++) A[r*nc+j]=mul(A[r*nc+j],iv);
    for(int i=0;i<nrow;i++) if(i!=r && !isz(A[i*nc+c])){ F f=A[i*nc+c]; for(int j=0;j<nc;j++) A[i*nc+j]=add(A[i*nc+j],mul(f,A[r*nc+j])); }
    r++; }
  return r; }

// ---- sources ----
typedef struct { int lvl; F *u; int kind; F pt; F d; } Src; static F gmul[8]; static int wbad=0, wtested=0;   // kind 0 header pin, 1 DEEP, 2 level-1 pin, 3 query
static Src src[200]; static int nsrc=0;
static void addsrc(int lvl, const F *u, int kind, F pt, F d){ src[nsrc].d=d; size_t len=(size_t)N>>lvl; src[nsrc].lvl=lvl; src[nsrc].u=malloc(len*sizeof(F)); memcpy(src[nsrc].u,u,len*sizeof(F)); src[nsrc].kind=kind; src[nsrc].pt=pt; nsrc++; }
// u_s transported to level f >= lvl
static void uat(const Src *s, int f, F *out){ size_t len=(size_t)N>>s->lvl; memcpy(out,s->u,len*sizeof(F)); for(int g=s->lvl;g<f;g++){ bindlow(out,len,xs[g]); len/=2; } }
static F *t1,*t2,*t3;
// derived functionals of source s at level f, as rows on m_0
static void rowO(const Src *s,int f,F *row){ uat(s,f,t1); size_t len=(size_t)N>>f; for(size_t i=0;i<len/2;i++){ t2[2*i]=ZERO; t2[2*i+1]=t1[2*i]; } pull(t2,f,row); }
static void rowL(const Src *s,int f,F *row){ uat(s,f,t1); pull(t1,f,row); }
static void rowK(const Src *s,int f,F *row){ uat(s,f,t1); size_t len=(size_t)N>>f; for(size_t i=0;i<len/2;i++){ F v=add(t1[2*i],t1[2*i+1]); t2[2*i]=v; t2[2*i+1]=v; } pull(t2,f,row); }
static F rho_at(const Src *s,int f){ uat(s,f,t1); return mul(t1[1],inv(t1[0])); }
static void axpy(F *y, F a, const F *x){ for(int j=0;j<N;j++) y[j]=add(y[j],mul(a,x[j])); }

static int q0n=37, q1n=28, P0[64], P1[64], nforce0=0, nforce1=0, force0[64], force1[64];
static void positions(int cnt, int npos, int *out, int *forced, int nforced){
  int n=0; for(int i=0;i<nforced;i++) out[n++]=forced[i];
  while(n<cnt){ int p=(int)(r64()&(uint64_t)(npos-1)); int d=0; for(int i=0;i<n;i++) if(out[i]==p) d=1; if(!d) out[n++]=p; } }
static int parse(const char *s, int *o){ int n=0; char *e; const char *p=s; while(*p){ long a=strtol(p,&e,10); long b=a; if(*e=='-'){ b=strtol(e+1,&e,10);} for(long v=a;v<=b;v++) o[n++]=(int)v; p=(*e==',')?e+1:e; } return n; }
static void pf(const char *nm, F v){ printf("%s=%016llx%016llx", nm,(unsigned long long)v.h,(unsigned long long)v.l); }

int main(int argc, char **argv){
  uint64_t seed=1; const char *deg="none"; int colmode=0; int dupfold=-1, dupn=0; int verbose=0;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-p0")) nforce0=parse(argv[++i],force0);
    else if(!strcmp(argv[i],"-p1")) nforce1=parse(argv[++i],force1);
    else if(!strcmp(argv[i],"-deg")) deg=argv[++i];           // degenerate challenge tweak
    else if(!strcmp(argv[i],"-dup")){ dupfold=atoi(argv[++i]); dupn=atoi(argv[++i]); } // fold F keeps only n distinct DEEP points
    else if(!strcmp(argv[i],"-cols")) colmode=atoi(argv[++i]);   // 0 all of U; 1 F-set: all lanes of words a<61, one lane of every other nonzero word; 2 same but only the first 106 nonzero blocks
    else if(!strcmp(argv[i],"-v")) verbose=1;
  }
  st=seed*0x1234567ULL+99; binit();
  // columns
  cols=malloc(N*sizeof(int)); ncol=0;
  { int lane_of[2048]; uint64_t sv=st; st=seed*77777ULL+5; for(int a=0;a<2048;a++) lane_of[a]=(int)(r64()&15); st=sv;
    for(int j=0;j<N;j++){ if(j>=PADS && j<fb) continue; int a=j>>4, k=j>>7; int kidx = k<16? k : k-4;
      if(colmode>=1 && a>=61 && (j&15)!=lane_of[a]) continue; if(colmode==2 && kidx>=106) continue; cols[ncol++]=j; } }
  el_init(1700);
  F *row=malloc(N*sizeof(F)), *tmp=malloc(N*sizeof(F)), *bq=malloc(8192*sizeof(F));
  t1=malloc(N*sizeof(F)); t2=malloc(N*sizeof(F)); t3=malloc(N*sizeof(F));
  F *W=calloc(N,sizeof(F)); F *dw[8]; for(int i=0;i<8;i++) dw[i]=malloc(N*sizeof(F));
  F *coef=malloc((size_t)14*N*sizeof(F)); int ncoef=0;
  int nnc=0, rnc=0;
  #define NC(wv,f) do{ pull(wv,f,row); nnc++; rnc+=insert(row); }while(0)
  // slice bookkeeping for conditions (A),(B)
  F apt[64]; int atw[64], ae[64]; int na=0;      // stage-1 slices: point, twist c (X_{2^c a}), all 61
  F bpt[128]; int bc[128]; int bpos[128]; int nb=0; // block slices: X_{2^c k}(pt); bpos=1 positional
  // header pins (mod.rs l.797-810): weight X_i(z^16) z^j on 16i+j, batched with gamma[1..]; gamma[0]=0 here
  F zh[2];
  for(int s=0;s<2;s++){ F z=frnd(); if(s==1 && !strcmp(deg,"hpin_eq")) z=zh[0]; if(s==1 && !strcmp(deg,"hpin_inv")) z=inv(zh[0]); zh[s]=z;
    F lp=z; for(int i=0;i<4;i++) lp=mul(lp,lp); bat(11,lp,bq); F pw=ONE;
    for(int j=0;j<16;j++){ for(int i=0;i<2048;i++) tmp[16*i+j]=mul(bq[i],pw); pw=mul(pw,z); }
    NC(tmp,0); F g=frnd(); for(int i=0;i<N;i++) W[i]=add(W[i],mul(g,tmp[i])); addsrc(0,tmp,0,z,g);
    apt[na]=lp; atw[na]=0; na++; bpt[nb]=lp; bc[nb]=3; bpos[nb]=0; nb++; }
  int log=15; int ns0[4]={6,6,5,5}, ns1[3]={5,5,5}; F zdeep[7][8];
  for(int level=0;level<2;level++){ int ll= level?3:4;
    for(int fold=0;fold<ll;fold++){ log--; size_t half=(size_t)1<<log; int ns= level? ns1[fold]: ns0[fold];
      for(int s=0;s<ns;s++){ F z=frnd(); if(nf==dupfold && s>=dupn) z=zdeep[nf][0]; zdeep[nf][s]=z;
        if(level==0&&fold==0){ F lp=z; for(int i=0;i<3;i++) lp=mul(lp,lp); bat(11,lp,bq); F pw=ONE;      // l.830, l.499-528
          for(int j=0;j<8;j++){ for(int i=0;i<2048;i++) dw[s][8*i+j]=mul(bq[i],pw); pw=mul(pw,z); }
          apt[na]=lp; atw[na]=0; na++; bpt[nb]=lp; bc[nb]=3; bpos[nb]=0; nb++; }
        else { bat(log,z,dw[s]);                                                                        // l.832
          if(level==0){ int c= fold==1?2: fold==2?1:0; apt[na]=z; atw[na]=c; na++; bpt[nb]=z; bc[nb]=3+c; bpos[nb]=0; nb++; }
          else { bpt[nb]=z; bc[nb]=2-fold; bpos[nb]=0; nb++; } }
        for(int b=0;b<2;b++){ for(size_t t=0;t<half;t++){ tmp[2*t+b]=dw[s][t]; tmp[2*t+1-b]=ZERO;} NC(tmp,nf); } }   // l.837-850
      // check w_f = sum_s d_s (prod of gmul) fold^{f-lvl}(u_s), exactly
      { F *rec=calloc(2*half,sizeof(F)); for(int i=0;i<nsrc;i++){ if(src[i].lvl>nf) continue; F c=src[i].d; for(int g2=src[i].lvl;g2<nf;g2++) c=mul(c,gmul[g2]);
          uat(&src[i],nf,t1); for(size_t t=0;t<2*half;t++) rec[t]=add(rec[t],mul(c,t1[t])); }
        int e=0; for(size_t t=0;t<2*half;t++) if(!isz(add(rec[t],W[t]))) e=1; wtested++; wbad+=e; free(rec); }
      // fold coefficients (l.851-859)
      for(size_t t=0;t<half;t++){ tmp[2*t]=W[2*t]; tmp[2*t+1]=ZERO;} pull(tmp,nf,coef+(size_t)ncoef*N); ncoef++;
      for(size_t t=0;t<half;t++){ F u=add(W[2*t],W[2*t+1]); tmp[2*t]=u; tmp[2*t+1]=u; } pull(tmp,nf,coef+(size_t)ncoef*N); ncoef++;
      F x=frnd();
      if(nf==6 && !strcmp(deg,"x6_one")) x=ONE;
      if(nf==6 && !strcmp(deg,"x6_zero")) x=ZERO;
      if(nf==3 && !strcmp(deg,"x3_one")) x=ONE;
      if(nf==0 && !strcmp(deg,"x0_one")) x=ONE;
      if(nf==6 && !strcmp(deg,"c5fail")){ F r=X2(zdeep[4][0]); x=mul(r,inv(add(ONE,r))); }   // x6=(1+x6)X_2(z) for fold-4 point 0
      if(nf==5 && !strcmp(deg,"c4fail")){ F r=X2(zdeep[3][0]); x=mul(r,inv(add(ONE,r))); }
      if(nf==1 && !strcmp(deg,"c0fail")){ F r=mul(zh[0],zh[0]); x=mul(r,inv(add(ONE,r))); }
      xs[nf++]=x; bindlow(W,2*half,x);
      F g=frnd(); gmul[nf-1]=g; for(size_t i=0;i<half;i++) W[i]=mul(g,W[i]);                               // l.880-896
      for(int s=0;s<ns;s++){ F gs=frnd(); for(size_t i=0;i<half;i++) W[i]=add(W[i],mul(gs,dw[s][i])); addsrc(nf,dw[s],1,zdeep[nf-1][s],gs); } }
    size_t len=(size_t)1<<log;
    if(level==1){ for(size_t i=0;i<len;i++){ memset(tmp,0,len*sizeof(F)); tmp[i]=ONE; NC(tmp,nf);} }   // final message l.900-905
    else { F g=frnd(); gmul[3]=mul(gmul[3],g); for(int i=0;i<nsrc;i++) if(src[i].lvl==4) src[i].d=mul(src[i].d,g); for(size_t i=0;i<len;i++) W[i]=mul(g,W[i]);                                    // l.983-988
      for(int s=0;s<2;s++){ F z=frnd(); bat(11,z,tmp); NC(tmp,nf); F gs=frnd(); for(size_t i=0;i<len;i++) W[i]=add(W[i],mul(gs,tmp[i])); addsrc(4,tmp,2,z,gs);
        bpt[nb]=z; bc[nb]=3; bpos[nb]=0; nb++; } }
    if(level==0){ positions(q0n,1<<17,P0,force0,nforce0);
      for(int q=0;q<q0n;q++){ F al=mk((uint64_t)P0[q],0); bat(11,al,bq);
        for(int l=0;l<16;l++){ memset(tmp,0,N*sizeof(F)); for(int i=0;i<2048;i++) tmp[16*i+l]=bq[i]; NC(tmp,0); }
        F gs=frnd(); for(int i=0;i<2048;i++) W[i]=add(W[i],mul(gs,bq[i])); addsrc(4,bq,3,al,gs);       // l.989-997
        apt[na]=al; atw[na]=0; na++; bpt[nb]=al; bc[nb]=3; bpos[nb]=1; nb++; } }
    else { positions(q1n,1<<16,P1,force1,nforce1);
      for(int q=0;q<q1n;q++){ F be=mk((uint64_t)P1[q],0); bat(8,be,bq);
        for(int l=0;l<8;l++){ memset(tmp,0,2048*sizeof(F)); for(int k=0;k<256;k++) tmp[8*k+l]=bq[k]; NC(tmp,4); }
        bpt[nb]=be; bc[nb]=0; bpos[nb]=1; nb++; } }
  }
  printf("### seed=%llu deg=%s dup=(%d,%d) cols=%zu (%s)\n",(unsigned long long)seed,deg,dupfold,dupn,ncol,colmode==0?"all of U":colmode==1?"F-set, all nonzero blocks":"F-set, first 106 nonzero blocks");
  printf(" P0:"); for(int i=0;i<q0n;i++) printf(" %d",P0[i]); printf("\n P1:"); for(int i=0;i<q1n;i++) printf(" %d",P1[i]); printf("\n");
  printf(" nc rows=%d rank_U(nc)=%d ; sources=%d ; coef rows=%d\n",nnc,rnc,nsrc,ncoef);
  printf(" source decomposition of w_f (f=0..6) as exact vector equality: %d tested, %d FAIL\n",wtested,wbad);
  int base=np;
  // ---- chosen sources: first two challenge sources of levels 0..4, first three of level 5 ----
  int chosen[13], nch=0, cnt[8]={0};
  for(int i=0;i<nsrc;i++){ int l=src[i].lvl; if(l>5 || src[i].kind==3 || src[i].kind==2) continue; int want= l==5?3:2; if(cnt[l]<want){ chosen[nch++]=i; cnt[l]++; } }
  // ---- scalar conditions ----
  { int ok=1; F r;
    // C0..C5 for the chosen sources
    for(int c=0;c<nch;c++){ const Src *s=&src[chosen[c]]; F z=s->pt, v;
      switch(s->lvl){ case 0: r=mul(z,z); v=add(xs[1],mul(add(ONE,xs[1]),r)); break;
        case 1: r=mul(z,z); v=add(xs[2],mul(add(ONE,xs[2]),r)); break;
        default: r=X2(z); v=add(xs[s->lvl+1],mul(add(ONE,xs[s->lvl+1]),r)); }
      if(isz(v)){ ok=0; printf(" lane condition C%d FAILS for chosen source %d\n",s->lvl,c); } }
    // pair determinants (rho+rho')(1+rho rho'), levels 0..4
    for(int c=0;c<10;c+=2){ const Src *s=&src[chosen[c]], *s2=&src[chosen[c+1]]; F a=rho_at(s,s->lvl), b=rho_at(s2,s2->lvl);
      F d=mul(add(a,b),add(ONE,mul(a,b))); if(isz(d)){ ok=0; printf(" pair determinant ZERO at level %d\n",s->lvl); } }
    // triple determinant at level 5
    { F m[9]; for(int c=0;c<3;c++){ const Src *s=&src[chosen[10+c]]; F r5=rho_at(s,5), r6=rho_at(s,6);
        F B=mul(add(ONE,r5),add(ONE,r5)); F A=add(r5,mul(mul(xs[5],add(ONE,xs[5])),B)); F D=add(xs[6],mul(add(ONE,xs[6]),r6));
        m[0*3+c]=mul(A,D); m[1*3+c]=mul(B,D); m[2*3+c]=mul(add(ONE,r6),A);
        if(isz(add(r6,X2(s->pt)))==0){ ok=0; printf(" rho6 != X_2(z) ??\n"); } }
      F det=ZERO; int pm[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
      for(int p=0;p<6;p++) det=add(det,mul(m[pm[p][0]],mul(m[3+pm[p][1]],m[6+pm[p][2]])));
      printf(" level-5 3x3 determinant: "); pf("det",det); printf(" (%s)\n",isz(det)?"ZERO":"nonzero"); if(isz(det)) ok=0; }
    if(isz(xs[6])||isz(add(xs[6],ONE))){ ok=0; printf(" x6 in {0,1}\n"); }
    printf(" scalar conditions (C),(D): %s\n",ok?"all hold":"SOME FAIL"); }
  // ---- condition (A): 61 slice vectors on the prefix a<61 ----
  { F *A=malloc(61*61*sizeof(F)); F *b=malloc(8192*sizeof(F)); if(na!=61){ printf(" na=%d ??\n",na); }
    for(int i=0;i<na;i++){ bat(8+atw[i],apt[i],b); for(int a=0;a<61;a++) A[i*61+a]=b[(size_t)a<<atw[i]]; }
    printf(" (A) rank of the %d level-0 slice vectors on words a<61: %d\n",na,rank_small(A,na,61)); free(A); free(b); }
  // ---- condition (B): 41 challenge block slices independent modulo positional ones ----
  { F *b=malloc(8192*sizeof(F)); int npos=0,nchal=0; for(int i=0;i<nb;i++){ if(bpos[i]) npos++; else nchal++; }
    for(int pass=0;pass<2;pass++){ int nk= pass? 252:106; F *B=malloc((size_t)nb*nk*sizeof(F)); int r=0;
      for(int i=0;i<nb;i++) if(bpos[i]){ bat(13,bpt[i],b); for(int c=0;c<nk;c++){ int k= c<16? c: c+4; B[r*nk+c]=b[(size_t)k<<bc[i]]; } r++; }
      int rp=rank_small(B,r,nk); r=0;
      for(int i=0;i<nb;i++) if(bpos[i]){ bat(13,bpt[i],b); for(int c=0;c<nk;c++){ int k= c<16? c: c+4; B[r*nk+c]=b[(size_t)k<<bc[i]]; } r++; }
      for(int i=0;i<nb;i++) if(!bpos[i]){ bat(13,bpt[i],b); for(int c=0;c<nk;c++){ int k= c<16? c: c+4; B[r*nk+c]=b[(size_t)k<<bc[i]]; } r++; }
      int ra=rank_small(B,r,nk);
      printf(" (B) on %s: positional block slices %d (rank %d); with the %d challenge block slices: rank %d (need %d)\n", pass?"all 252 nonzero blocks":"the first 106 nonzero blocks",npos,rp,nchal,ra,rp+nchal); free(B); }
    free(b); }
  // ---- identities, checked as exact equalities of weight vectors on all N coordinates ----
  { int bad=0, tested=0; F *v=malloc(N*sizeof(F)), *o=malloc(N*sizeof(F)), *lf=malloc(N*sizeof(F));
    #define EQCHK(name) do{ int e=0; for(int j=0;j<N;j++) if(!isz(add(row[j],v[j]))){ e=1; break; } tested++; if(e){ bad++; if(bad<10) printf("  identity %s fails for source %d (lvl %d kind %d)\n",name,i,f,s->kind); } }while(0)
    for(int i=0;i<nsrc;i++){ const Src *s=&src[i]; int f=s->lvl; size_t len=(size_t)N>>f;
      F rho=rho_at(s,f); rowL(s,f,lf); rowO(s,f,o);
      // (I0) l_{f,s} = <m_f,u_s> is an explicit combination of nc rows
      if(s->kind==1){ // (1+x_{f-1}) E + x_{f-1} O of the DEEP rows of fold f-1 (rows on m_{f-1})
        memset(v,0,N*sizeof(F)); for(int b=0;b<2;b++){ for(size_t t=0;t<len;t++){ tmp[2*t+b]=s->u[t]; tmp[2*t+1-b]=ZERO; } pull(tmp,f-1,row); axpy(v, b? xs[f-1]: add(ONE,xs[f-1]), row); }
        memcpy(row,lf,N*sizeof(F)); EQCHK("I0-deep"); }
      if(s->kind==3){ // sum_l e0(l) * (opened lane row l)
        memset(v,0,N*sizeof(F)); F e0[16]; e0[0]=ONE; int n=1; for(int g=0;g<4;g++){ for(int a=0;a<n;a++){ F hi=mul(e0[a],xs[g]); e0[a]=add(e0[a],hi); e0[n+a]=hi; } n*=2; }
        for(int l=0;l<16;l++) for(int a=0;a<2048;a++) v[16*a+l]=mul(e0[l],s->u[a]);
        memcpy(row,lf,N*sizeof(F)); EQCHK("I0-query"); }
      if(f<=5){ F B=mul(add(ONE,rho),add(ONE,rho)); F A=add(rho,mul(mul(xs[f],add(ONE,xs[f])),B)); F c=add(ONE,mul(xs[f],add(ONE,rho)));
        // (I1) l_{f+1,s} + A_s O_s = (1+x_f+x_f rho)(1+x_f) l_{f,s}
        rowL(s,f+1,row); axpy(row,A,o); for(int j=0;j<N;j++) v[j]=mul(mul(c,add(ONE,xs[f])),lf[j]); EQCHK("I1");
        // (I2) kappa_{f,s} + B_s O_s = (1+rho) l_{f,s}
        rowK(s,f,row); axpy(row,B,o); for(int j=0;j<N;j++) v[j]=mul(add(ONE,rho),lf[j]); EQCHK("I2"); }
      if(f==5){ // (I3) D_s kappa_{6,s} + (1+rho6) l_{6,s} = c (1+rho6)^2 <m_7, T_6>,  a combination of final words
        F r6=rho_at(s,6); F D=add(xs[6],mul(add(ONE,xs[6]),r6)); F c=add(ONE,mul(xs[5],add(ONE,rho)));
        rowK(s,6,row); for(int j=0;j<N;j++) row[j]=mul(D,row[j]); rowL(s,6,t3); axpy(row,add(ONE,r6),t3);
        uat(s,6,t1); for(int k=0;k<256;k++) t2[k]=mul(mul(c,mul(add(ONE,r6),add(ONE,r6))), mul(t1[2*k],inv(c))); pull(t2,7,v); EQCHK("I3"); }
      if(f==6){ // (I4) for a source fresh at level 6: (x6+(1+x6)rho) kappa_{6,s} = (1+rho)[ l_{6,s} + (1+rho) <m_7,T> ]
        F D=add(xs[6],mul(add(ONE,xs[6]),rho)); rowK(s,6,row); for(int j=0;j<N;j++) row[j]=mul(D,row[j]);
        for(int k=0;k<256;k++) t2[k]=mul(add(ONE,rho),s->u[2*k]); pull(t2,7,v); axpy(v,ONE,lf); for(int j=0;j<N;j++) v[j]=mul(add(ONE,rho),v[j]); EQCHK("I4"); } }
    printf(" identities I0-I4 as exact vector equalities on all %d coordinates: %d tested, %d FAIL\n",N,tested,bad); free(v); free(o); free(lf); }
  // ---- tensor (lane x lane' x block) form of every row used in the proof, checked entrywise on all N coordinates ----
  { int bad=0, tested=0; F L0[16], L1[8], Bk[256]; F *b=malloc(8192*sizeof(F));
    F eps[7][2]; for(int g=0;g<7;g++){ eps[g][0]=add(ONE,xs[g]); eps[g][1]=xs[g]; }
    F e10[2]={ONE,ZERO}, e01[2]={ZERO,ONE};
    #define T4(o,a,b_,c,d) do{ for(int l=0;l<16;l++) o[l]=mul(mul((a)[l&1],(b_)[(l>>1)&1]),mul((c)[(l>>2)&1],(d)[(l>>3)&1])); }while(0)
    #define T3(o,a,b_,c) do{ for(int l=0;l<8;l++) o[l]=mul((a)[l&1],mul((b_)[(l>>1)&1],(c)[(l>>2)&1])); }while(0)
    #define SL(pt,c) do{ bat(13,pt,b); for(int l=0;l<8;l++) L1[l]=b[(size_t)l<<(c)]; for(int k=0;k<256;k++) Bk[k]=b[(size_t)(8*k)<<(c)]; }while(0)
    #define TCHK(name) do{ int e=0; for(int j=0;j<N && !e;j++) if(!isz(add(row[j],mul(L0[j&15],mul(L1[(j>>4)&7],Bk[j>>7]))))) e=1; tested++; if(e){ bad++; if(bad<12) printf("  tensor form %s fails (source %d)\n",name,i); } }while(0)
    #define PW(v,z) F v[2]={ONE,z}
    F e0[16]; T4(e0,eps[0],eps[1],eps[2],eps[3]); F e1[8]; T3(e1,eps[4],eps[5],eps[6]);
    for(int i=0;i<nsrc;i++){ const Src *s=&src[i]; int f=s->lvl; F z=s->pt; size_t len=(size_t)N>>f;
      F z2=mul(z,z), z4=mul(z2,z2), z8=mul(z4,z4), z16=mul(z8,z8); PW(p1,z); PW(p2,z2); PW(p4,z4); PW(p8,z8);
      F x1v[2]={ONE,z}, x2v[2]={ONE,X2(z)}; bat(3,z,b); F x4v[2]={ONE,b[4]};
      // E,O rows of the DEEP point (rows on m_{f-1}); for kind 0/2 the nc row itself
      if(s->kind==1){ for(int bb=0;bb<2;bb++){ for(size_t t=0;t<len;t++){ tmp[2*t+bb]=s->u[t]; tmp[2*t+1-bb]=ZERO; } pull(tmp,f-1,row);
          F *sel= bb? e01: e10;
          switch(f-1){ case 0: T4(L0,sel,p1,p2,p4); SL(z8,0); break;
            case 1: T4(L0,eps[0],sel,x1v,x2v); SL(z,2); break;
            case 2: T4(L0,eps[0],eps[1],sel,x1v); SL(z,1); break;
            case 3: T4(L0,eps[0],eps[1],eps[2],sel); SL(z,0); break;
            case 4: memcpy(L0,e0,sizeof e0); bat(13,z,b); T3(L1,sel,x1v,x2v); for(int k=0;k<256;k++) Bk[k]=b[4*k]; break;
            case 5: memcpy(L0,e0,sizeof e0); bat(13,z,b); T3(L1,eps[4],sel,x1v); for(int k=0;k<256;k++) Bk[k]=b[2*k]; break;
            default: memcpy(L0,e0,sizeof e0); bat(13,z,b); T3(L1,eps[4],eps[5],sel); for(int k=0;k<256;k++) Bk[k]=b[k]; }
          TCHK("DEEP E/O"); } }
      if(s->kind==0){ rowL(s,0,row); T4(L0,p1,p2,p4,p8); SL(z16,0); TCHK("header pin"); }
      if(s->kind==2){ rowL(s,4,row); memcpy(L0,e0,sizeof e0); SL(z,0); TCHK("level-1 pin"); }
      if(s->kind==3){ rowL(s,4,row); memcpy(L0,e0,sizeof e0); SL(z,0); TCHK("folded query"); }
      // O_s at its own level
      if(f<=5){ rowO(s,f,row);
        switch(f){ case 0: T4(L0,e01,p2,p4,p8); SL(z16,0); break;
          case 1: T4(L0,eps[0],e01,p2,p4); SL(z8,0); break;
          case 2: T4(L0,eps[0],eps[1],e01,x2v); SL(z,2); break;
          case 3: T4(L0,eps[0],eps[1],eps[2],e01); SL(z,1); break;
          case 4: memcpy(L0,e0,sizeof e0); bat(13,z,b); T3(L1,e01,x2v,x4v); for(int k=0;k<256;k++) Bk[k]=b[8*k]; break;
          default: memcpy(L0,e0,sizeof e0); bat(13,z,b); T3(L1,eps[4],e01,x2v); for(int k=0;k<256;k++) Bk[k]=b[4*k]; }
        TCHK("O_s"); }
      // stage-2 form of the stage-1 slice vectors: e0 (x) (X_{2^c a}(pt))_a
      if(f<=4 && s->kind!=2 && s->kind!=3){ int c= f==2?2: f==3?1:0; F pt= f==0? z16: f==1? z8: z; bat(13,pt,b);
        for(int j=0;j<N;j++) row[j]=mul(e0[j&15],b[(size_t)(j>>4)<<c]); memcpy(L0,e0,sizeof e0); SL(pt,c); TCHK("slice vector"); } }
    printf(" tensor forms (lane x lane' x block) of nc rows, O_s and slice vectors: %d tested, %d FAIL\n",tested,bad); free(b); }
  // ---- the 13 chosen O_s, then every other challenge-source O_s (levels 0..5), then query O_s ----
  { int a=0,b=0,c=0,n2=0,n3=0;
    for(int i=0;i<nch;i++){ rowO(&src[chosen[i]],src[chosen[i]].lvl,row); a+=insert(row); }
    for(int i=0;i<nsrc;i++){ if(src[i].lvl>5||src[i].kind==3) continue; int isch=0; for(int j=0;j<nch;j++) if(chosen[j]==i) isch=1; if(isch) continue;
      rowO(&src[i],src[i].lvl,row); b+=insert(row); n2++; }
    for(int i=0;i<nsrc;i++){ if(src[i].kind!=3) continue; rowO(&src[i],4,row); c+=insert(row); n3++; }
    printf(" O_s modulo nc: 13 chosen -> %d ; then the other %d challenge sources -> +%d ; then the %d query sources -> +%d\n",a,n2,b,n3,c); np=base; }
  // ---- the 13 leading forms (delta_s = 1 on chosen sources) ----
  { int a=0; for(int f=0;f<=5;f++){ memset(tmp,0,N*sizeof(F)); memset(t3,0,N*sizeof(F));
      for(int i=0;i<nch;i++) if(src[chosen[i]].lvl==f){ rowL(&src[chosen[i]],f+1,row); axpy(tmp,ONE,row); rowK(&src[chosen[i]],f,row); axpy(t3,ONE,row); }
      a+=insert(tmp); a+=insert(t3); }
    memset(tmp,0,N*sizeof(F)); for(int i=0;i<nch;i++) if(src[chosen[i]].lvl==5){ rowK(&src[chosen[i]],6,row); axpy(tmp,ONE,row); } a+=insert(tmp);
    printf(" leading forms Lambda_0..5, K_0..5, K'_6 modulo nc: rank %d of 13\n",a); np=base; }
  // ---- the coefficient rows themselves ----
  { int a=0; char pat[20]; for(int i=0;i<ncoef;i++){ int r=insert(coef+(size_t)i*N); a+=r; pat[i]=r?'1':'0'; } pat[ncoef]=0;
    printf(" (K0): coefficient rows modulo nc: rank %d of %d (pattern %s) -> kappa_0=%d\n",a,ncoef,pat,13-a); np=base; }
  if(verbose){ for(int g=0;g<7;g++){ printf("  "); char nm[8]; sprintf(nm,"x%d",g); pf(nm,xs[g]); printf("\n"); } }
  return 0; }
