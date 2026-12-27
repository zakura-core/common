// rkp.c: PAIR model, derived from models/t100/lvl0/rkx.c (row builder unchanged; pair section new).
// build: gcc -O3 -march=native -fopenmp -o rkp rkp.c
// Independent reviewer model of the Hinoki BEEP view (written from src/pcs/beep/mod.rs,
// compact_mask.rs, commitment.rs; shares no code with la/rank.c or its derivatives).
// Rows are kept as functionals on the full message (N words); ranks are taken on
// pads (through pi, scales), on the message space (pads | data), on U coordinates, on a set Sigma.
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
static inline F mul(F a, F b){            // schoolbook 4 clmul, then fold twice with x^128 = x^7+x^2+x+1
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
static int padof[N]; static F sc[N];
static F *R; static int nr=0, maxr=1500; static int tag[1500], tlane[1500]; // tag: 0 other, 1 row1 lane, 4 coef, 5 O_s, 6 identity, 7 scratch
static int zeroS[16], nzero=0, coll=0, chosenIdx=0; static F Opt[16]; static int Olvl[16], Orow[16], k6row[3]; static F *ksrc[3];
static int isZeroed(int c){ for(int i=0;i<nzero;i++) if(zeroS[i]==c) return 1; return 0; }
static F xs[8]; static int nf=0; static F zpt[8], G5;
static F *tmp;
static void addrow(const F *w, int f, int tg, int ln){
  F eq[128]; eq[0]=mk(1,0); int n=1;
  for(int g=0;g<f;g++){ for(int i=0;i<n;i++){ F hi=mul(eq[i],xs[g]); eq[i]=add(eq[i],hi); eq[n+i]=hi; } n*=2; }
  F *row=R+(size_t)nr*N;
  for(int j=0;j<N;j++) row[j]=mul(eq[j&(n-1)], w[j>>f]);
  tag[nr]=tg; tlane[nr]=ln; nr++; if(nr>maxr){fprintf(stderr,"rows\n");exit(1);} }
static void bindlow(F *w, size_t len, F x){ for(size_t i=0;i<len/2;i++) w[i]=add(w[2*i],mul(x,add(w[2*i+1],w[2*i]))); }

// rank by row insertion; M is nrow x nc (destroyed). If inc!=NULL, inc[i]=1 when row i is independent of rows < i.
static int rank(F *M, int nrow, size_t nc, char *inc){
  int *pc=malloc(nrow*sizeof(int)), *pr=malloc(nrow*sizeof(int)); int np=0;
  for(int i=0;i<nrow;i++){ F *ri=M+(size_t)i*nc;
    for(int j=0;j<np;j++){ F f=ri[pc[j]]; if(isz(f)) continue; F *pj=M+(size_t)pr[j]*nc; size_t c0=pc[j];
      #pragma omp parallel for schedule(static) if(nc>8000)
      for(size_t c=c0;c<nc;c++) ri[c]=add(ri[c],mul(f,pj[c])); }
    size_t p=0; while(p<nc && isz(ri[p])) p++;
    if(inc) inc[i]=(p<nc);
    if(p==nc) continue;
    F iv=inv(ri[p]); for(size_t c=p;c<nc;c++) ri[c]=mul(ri[c],iv);
    pc[np]=(int)p; pr[np]=i; np++; }
  free(pc); free(pr); return np; }
// NOTE: reducing against pivots in creation order with pivot rows not mutually reduced is still correct:
// each pivot row j is zero at pivot columns of earlier pivots (it was reduced against them) -- but may be
// nonzero at pivot columns of LATER pivots, which is harmless because later pivots are applied afterwards.

static int npts_u, npts_t1, npts_t2; static F pu[128], pt1[16], pt2[16];   // points for D (level-0 slices)
static F d1pt[128]; static int d1c[128]; static int nd1=0;
static void d1add(F p,int c){ d1pt[nd1]=p; d1c[nd1]=c; nd1++; }

static int x0=-1, x1=-1;
static int q0n=37, q1n=28, P0[64], P1[64], nforce0=0, nforce1=0, force0[64], force1[64];
static void positions(int cnt, int npos, int *out, int *forced, int nforced){
  int n=0; for(int i=0;i<nforced;i++) out[n++]=forced[i];
  while(n<cnt){ int p=(int)(r64()&(uint64_t)(npos-1)); int d=0; for(int i=0;i<n;i++) if(out[i]==p) d=1; if(!d) out[n++]=p; } }
static int parse(const char *s, int *o){ int n=0; char *e; const char *p=s; while(*p){ long a=strtol(p,&e,10); long b=a; if(*e=='-'){ b=strtol(e+1,&e,10);} for(long v=a;v<=b;v++) o[n++]=(int)v; p=(*e==',')?e+1:e; } return n; }

static int nrnd=20, nxs=0, verbose=0; static int xslist[4096];
#define xsl xslist
int main(int argc, char **argv){
  uint64_t seed=1; int qzero=0, g0z=0; long boolm=-1; int domsg=0, doU=0, dosig=0, nk=120; int lane7=-1; int doK=0; int fullU=0;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-q0")) qzero=1; else if(!strcmp(argv[i],"-g0z")) g0z=1;
    else if(!strcmp(argv[i],"-bool")) boolm=atol(argv[++i]);
    else if(!strcmp(argv[i],"-p0")) nforce0=parse(argv[++i],force0);
    else if(!strcmp(argv[i],"-p1")) nforce1=parse(argv[++i],force1);
    else if(!strcmp(argv[i],"-x0")) x0=atoi(argv[++i]); else if(!strcmp(argv[i],"-x1")) x1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-msg")) domsg=1; else if(!strcmp(argv[i],"-U")) doU=1;
    else if(!strcmp(argv[i],"-sigma")) dosig=1; else if(!strcmp(argv[i],"-nk")) nk=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-lane7")) lane7=atoi(argv[++i]);   // also report the 7-lane view omitting this level-1 lane
    else if(!strcmp(argv[i],"-A")) A=atol(argv[++i]);
    else if(!strcmp(argv[i],"-zero")) nzero=parse(argv[++i],zeroS);
    else if(!strcmp(argv[i],"-coll")) coll=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-fullU")) fullU=1;
    else if(!strcmp(argv[i],"-nrnd")) nrnd=atoi(argv[++i]); else if(!strcmp(argv[i],"-xs")) nxs=parse(argv[++i],xsl); else if(!strcmp(argv[i],"-v")) verbose=1;
    else if(!strcmp(argv[i],"-K")) doK=1; else if(!strcmp(argv[i],"-KF")) doK=2; else if(!strcmp(argv[i],"-q0n")) q0n=atoi(argv[++i]); else if(!strcmp(argv[i],"-q1n")) q1n=atoi(argv[++i]);
  }
  st=seed*0x1234567ULL+99; binit();
  start_=N-(int)A; fb=start_-start_%FL;
  for(int i=0;i<N;i++){ padof[i]=-1; sc[i]=mk(0,0); }
  { int av[PADS]; for(int lane=0;lane<FL;lane++){ int na=0; for(int i=0;i<PADS;i++) if(i%FL!=lane) av[na++]=i; int i=0;
      for(int pos=fb+lane;pos<N;pos+=FL,i++){ int j=i+(int)(r64()%(uint64_t)(na-i)); int t=av[i]; av[i]=av[j]; av[j]=t; padof[pos]=av[i]; sc[pos]=frnd(); } } }
  R=aligned_alloc(64,(size_t)maxr*N*sizeof(F)); tmp=malloc(N*sizeof(F));
  F *W=calloc(N,sizeof(F)); F *dw[8]; for(int i=0;i<8;i++) dw[i]=malloc(N*sizeof(F));
  F *bq=malloc(8192*sizeof(F));
  if(!qzero) for(int pos=start_;pos<N;pos++){ F q=frnd(); W[pos]=q; W[padof[pos]]=add(W[padof[pos]],mul(sc[pos],q)); }
  { F g0=frnd(); if(g0z) g0=mk(0,0); for(int i=0;i<N;i++) W[i]=mul(g0,W[i]); }
  for(int s=0;s<2;s++){ F z=frnd(); if(coll==2&&s==0){ z=mk((uint64_t)x0,0); for(int i=0;i<124;i++) z=mul(z,z); } F lp=z; for(int i=0;i<4;i++) lp=mul(lp,lp); bat(11,lp,bq); F pw=mk(1,0);
    for(int j=0;j<16;j++){ for(int i=0;i<2048;i++) tmp[16*i+j]=mul(bq[i],pw); pw=mul(pw,z); }
    addrow(tmp,0,0,0); F g=frnd(); { int c=chosenIdx++; if(isZeroed(c)) g=mk(0,0); Opt[c]=z; Olvl[c]=0;
      F *t2=malloc(N*sizeof(F)); for(int i=0;i<N/2;i++){ t2[2*i]=mk(0,0); t2[2*i+1]=tmp[2*i]; } Orow[c]=nr; addrow(t2,0,5,c);
      for(int i=0;i<N/2;i++){ t2[2*i]=tmp[2*i]; t2[2*i+1]=mul(z,tmp[2*i]); } addrow(t2,0,6,c);
      F B=mul(add(z,mk(1,0)),add(z,mk(1,0))); for(int i=0;i<N/2;i++){ F u=add(tmp[2*i],tmp[2*i+1]); t2[2*i]=u; t2[2*i+1]=add(u,mul(B,tmp[2*i])); } addrow(t2,0,6,c); free(t2); }
    for(int i=0;i<N;i++) W[i]=add(W[i],mul(g,tmp[i])); pu[npts_u++]=lp; d1add(lp,3); }
  int log=15; int ns0[4]={6,6,5,5}, ns1[3]={5,5,5};
  for(int level=0;level<2;level++){ int ll= level?3:4;
    for(int fold=0;fold<ll;fold++){ log--; size_t half=(size_t)1<<log; int ns= level? ns1[fold]: ns0[fold];
      for(int s=0;s<ns;s++){ F z=frnd();
        if(coll==1&&level==0&&fold==3&&s==0) z=mk((uint64_t)x0,0);
        if(coll==4&&level==0&&fold==3&&s==4) z=mk((uint64_t)x0,0);
        if(coll==3&&level==0&&fold==0&&s==0){ z=mk((uint64_t)x0,0); for(int i=0;i<125;i++) z=mul(z,z); }
        if(coll==5&&level==1&&fold==2&&s==0) z=mk((uint64_t)x1,0);
        zpt[s]=z;
        if(level==0&&fold==0){ F lp=z; for(int i=0;i<3;i++) lp=mul(lp,lp); bat(11,lp,bq); F pw=mk(1,0);
          for(int j=0;j<8;j++){ for(int i=0;i<2048;i++) dw[s][8*i+j]=mul(bq[i],pw); pw=mul(pw,z); } pu[npts_u++]=lp; d1add(lp,3); }
        else { bat(log,z,dw[s]);
          if(level==0){ if(fold==1){ pt2[npts_t2++]=z; d1add(z,5);} else if(fold==2){ pt1[npts_t1++]=z; d1add(z,4);} else { pu[npts_u++]=z; d1add(z,3);} }
          else d1add(z,2-fold); }
        for(int b=0;b<2;b++){ for(size_t t=0;t<half;t++){ tmp[2*t+b]=dw[s][t]; tmp[2*t+1-b]=mk(0,0);} addrow(tmp,nf,0,0); } }
      for(size_t t=0;t<half;t++){ tmp[2*t]=W[2*t]; tmp[2*t+1]=mk(0,0);} addrow(tmp,nf,4,0);
      for(size_t t=0;t<half;t++){ F u=add(W[2*t],W[2*t+1]); tmp[2*t]=u; tmp[2*t+1]=u; } addrow(tmp,nf,4,1);
      if(nf==6){ // kappa_{6,s} of the three chosen level-5 sources (functionals of m_6), scratch rows
        for(int s=0;s<3;s++){ for(size_t t=0;t<half;t++){ F u=add(ksrc[s][2*t],ksrc[s][2*t+1]); tmp[2*t]=u; tmp[2*t+1]=u; } k6row[s]=nr; addrow(tmp,nf,7,s); } }
      F x=frnd(); if(boolm>=0) x=mk((boolm>>nf)&1,0); xs[nf++]=x; bindlow(W,2*half,x);
      if(nf==6){ for(int s=0;s<3;s++) bindlow(ksrc[s],2*half,x); }   // u_s^(6) for the chosen fold-4 sources
      F g=frnd(); if(nf==6) G5=g; for(size_t i=0;i<half;i++) W[i]=mul(g,W[i]);
      int nch = (nf<=4)?2:((nf==5)?3:0);
      for(int s=0;s<ns;s++){ F gs=frnd();
        if(s<nch){ int c=chosenIdx++; if(isZeroed(c)) gs=mk(0,0); Opt[c]=zpt[s]; Olvl[c]=nf; F z=zpt[s];
          F *t2=malloc(half*sizeof(F)); for(size_t t=0;t<half/2;t++){ t2[2*t]=mk(0,0); t2[2*t+1]=dw[s][2*t]; } Orow[c]=nr; addrow(t2,nf,5,c);
          for(size_t t=0;t<half/2;t++){ t2[2*t]=dw[s][2*t]; t2[2*t+1]=mul(z,dw[s][2*t]); } addrow(t2,nf,6,c);
          F B=mul(add(z,mk(1,0)),add(z,mk(1,0))); for(size_t t=0;t<half/2;t++){ F u=add(dw[s][2*t],dw[s][2*t+1]); t2[2*t]=u; t2[2*t+1]=add(u,mul(B,dw[s][2*t])); } addrow(t2,nf,6,c); free(t2);
          if(nf==5){ ksrc[s]=malloc(half*sizeof(F)); memcpy(ksrc[s],dw[s],half*sizeof(F)); } }
        for(size_t i=0;i<half;i++) W[i]=add(W[i],mul(gs,dw[s][i])); } }
    size_t len=(size_t)1<<log;
    if(level==1){ for(size_t i=0;i<len;i++){ memset(tmp,0,len*sizeof(F)); tmp[i]=mk(1,0); addrow(tmp,nf,0,0);} }
    else { F g=frnd(); for(size_t i=0;i<len;i++) W[i]=mul(g,W[i]);
      for(int s=0;s<2;s++){ F z=frnd(); bat(11,z,tmp); addrow(tmp,nf,0,0); F gs=frnd(); for(size_t i=0;i<len;i++) W[i]=add(W[i],mul(gs,tmp[i])); d1add(z,3); } }
    if(level==0){ positions(q0n,1<<17,P0,force0,nforce0);
      for(int q=0;q<q0n;q++){ F al=mk((uint64_t)P0[q],0); bat(11,al,bq);
        for(int l=0;l<16;l++){ memset(tmp,0,N*sizeof(F)); for(int i=0;i<2048;i++) tmp[16*i+l]=bq[i]; addrow(tmp,0,0,0); }
        F gs=frnd(); for(int i=0;i<2048;i++) W[i]=add(W[i],mul(gs,bq[i])); pu[npts_u++]=al; d1add(al,3); } }
    else { positions(q1n,1<<16,P1,force1,nforce1);
      for(int q=0;q<q1n;q++){ F be=mk((uint64_t)P1[q],0); bat(8,be,bq);
        for(int l=0;l<8;l++){ memset(tmp,0,2048*sizeof(F)); for(int k=0;k<256;k++) tmp[8*k+l]=bq[k]; addrow(tmp,4,1,l); } d1add(be,0); } }
  }
  int nview=nr;
  // probe rows
  for(;;){ if(x0<0) x0=(int)(r64()&131071); int d=0; for(int i=0;i<q0n;i++) if(P0[i]==x0) d=1; if(!d) break; x0=-1; }
  for(;;){ if(x1<0) x1=(int)(r64()&65535); int d=0; for(int i=0;i<q1n;i++) if(P1[i]==x1) d=1; if(!d) break; x1=-1; }
  { F al=mk((uint64_t)x0,0); bat(11,al,bq); for(int l=0;l<16;l++){ memset(tmp,0,N*sizeof(F)); for(int i=0;i<2048;i++) tmp[16*i+l]=bq[i]; addrow(tmp,0,2,l);} pu[npts_u++]=al; d1add(al,3); }
  int n0end=nr;
  { F be=mk((uint64_t)x1,0); bat(8,be,bq); for(int l=0;l<8;l++){ memset(tmp,0,2048*sizeof(F)); for(int k=0;k<256;k++) tmp[8*k+l]=bq[k]; addrow(tmp,4,3,l);} d1add(be,0); }
  printf("seed=%llu q=%s gamma0=%s bool=%ld A=%ld first_block=%d rows(view, 8 lanes)=%d x0=%d x1=%d\n",(unsigned long long)seed,qzero?"0":"rnd",g0z?"0":"rnd",boolm,A,fb,nview,x0,x1);
  printf(" P0:"); for(int i=0;i<q0n;i++) printf(" %d",P0[i]); printf("\n P1:"); for(int i=0;i<q1n;i++) printf(" %d",P1[i]); printf("\n");

  // (I3) rows: D_s kappa_{6,s} + (1+rho6_s) A_s O_s for the three chosen level-5 sources
  { F one=mk(1,0); F x5=xs[5], x6=xs[6];
    for(int s=0;s<3;s++){ int c=10+s; F z=Opt[c]; F b2[4]; bat(2,z,b2); F rho6=b2[2];
      F A_=add(z,mul(mul(x5,add(x5,one)),mul(add(z,one),add(z,one)))); F D_=add(x6,mul(add(x6,one),rho6));
      F cO=mul(add(one,rho6),A_); F *row=R+(size_t)nr*N, *kr=R+(size_t)k6row[s]*N, *orow=R+(size_t)Orow[c]*N;
      for(int j=0;j<N;j++) row[j]=add(mul(D_,kr[j]),mul(cO,orow[j])); tag[nr]=6; tlane[nr]=c; nr++; } }
  printf("xseed=%llu q=%s gamma0=%s coll=%d zeroed:",(unsigned long long)seed,qzero?"0":"rnd",g0z?"0":"rnd",coll); for(int i=0;i<nzero;i++) printf(" %d",zeroS[i]); printf("  x0=%d x1=%d chosen=%d\n",x0,x1,chosenIdx);
  printf(" P0:"); for(int i=0;i<q0n;i++) printf(" %d",P0[i]); printf("\n P1:"); for(int i=0;i<q1n;i++) printf(" %d",P1[i]); printf("\n");
  // row groups
  int *g_nc=malloc(nr*sizeof(int)), *g_co=malloc(nr*sizeof(int)), *g_O=malloc(nr*sizeof(int)), *g_id=malloc(nr*sizeof(int)), *g_x0=malloc(nr*sizeof(int)), *g_x1=malloc(nr*sizeof(int));
  int n_nc=0,n_co=0,n_O=0,n_id=0,n_x0=0,n_x1=0;
  for(int i=0;i<nr;i++){ int t=tag[i];
    if(t==0||t==1) g_nc[n_nc++]=i; else if(t==4) g_co[n_co++]=i; else if(t==5) g_O[n_O++]=i; else if(t==6) g_id[n_id++]=i; else if(t==2) g_x0[n_x0++]=i; else if(t==3) g_x1[n_x1++]=i; }
  printf(" rows: nc=%d coef=%d O=%d identity=%d lanes x0=%d lanes x1=%d\n",n_nc,n_co,n_O,n_id,n_x0,n_x1);
  // pad matrix
  F *PM=malloc((size_t)nr*PADS*sizeof(F));
  for(int i=0;i<nr;i++){ F *row=R+(size_t)i*N, *pm=PM+(size_t)i*PADS; memcpy(pm,row,PADS*sizeof(F));
    for(int pos=fb;pos<N;pos++) if(!isz(row[pos])) pm[padof[pos]]=add(pm[padof[pos]],mul(sc[pos],row[pos])); }
  F *T=malloc((size_t)nr*PADS*sizeof(F)); char *inc=malloc(nr);
  #define SEQ(M_,ncol_,res_,...) do{ int *gl[]={__VA_ARGS__}; int ng=(int)(sizeof(gl)/sizeof(gl[0]))/2; int m=0; int bd[8]; \
      for(int g=0;g<ng;g++){ int *lst=gl[2*g]; int cnt=*(gl[2*g+1]); for(int i=0;i<cnt;i++){ memcpy(T2+(size_t)m*(ncol_),(M_)+(size_t)lst[i]*(ncol_),(ncol_)*sizeof(F)); m++; } bd[g]=m; } \
      rank(T2,m,(ncol_),inc); int p=0; for(int g=0;g<ng;g++){ int c=0; for(;p<bd[g];p++) c+=inc[p]; (res_)[g]=c; } }while(0)
  F *T2=T; int r[8];
  SEQ(PM,PADS,r,g_nc,&n_nc,g_co,&n_co); int rncG=r[0], a=r[0]+r[1];
  printf(" PAD: rank(nc G)=%d  coef mod nc=%d  a=%d\n",r[0],r[1],a);

  (void)rncG; (void)doU; (void)dosig; (void)nk; (void)lane7; (void)doK; (void)domsg; (void)g_id; (void)g_x1; (void)n_x1; (void)n0end;
  // ---------------- pair section ----------------
  // row set
  static int X[8192]; int nX=0; char *isop=calloc(1<<17,1); for(int i=0;i<q0n;i++) isop[P0[i]]=1; char *inX=calloc(1<<17,1);
  #define ADDX(v_) do{ int v__=(v_); if(v__>=0 && v__<(1<<17) && !isop[v__] && !inX[v__]){ inX[v__]=1; X[nX++]=v__; } }while(0)
  ADDX(x0);
  for(int i=0;i<nxs;i++) ADDX(xslist[i]);
  if(!nxs){
    int b=(int)(r64()&131071);
    for(int h=0;h<17;h++) ADDX(b^(1<<h));
    for(int e=0;e<16;e++) ADDX(b^e);
    for(int i=0;i<q0n;i++) ADDX(P0[i]^1);                       // siblings of opened leaves
    for(int i=0;i<3&&i<q0n;i++) for(int e=0;e<8;e++) ADDX(P0[i]^e);   // octet mates of three opened leaves
    for(int e=0;e<16;e++) ADDX(e);                               // low rows (alias region)
    for(int i=0;i<nrnd;i++) ADDX((int)(r64()&131071));
  }
  // echelon bases
  typedef struct { F *B; int *pc; int np; size_t nc; } Ech;
  #define ECH_BUILD(E_,M_,ncol_,...) do{ int *gl[]={__VA_ARGS__}; int ng=(int)(sizeof(gl)/sizeof(gl[0]))/2; int m=0; for(int g=0;g<ng;g++) m+=*(gl[2*g+1]); \
      (E_).nc=(ncol_); (E_).B=malloc((size_t)m*(ncol_)*sizeof(F)); (E_).pc=malloc(m*sizeof(int)); (E_).np=0; F *v=malloc((ncol_)*sizeof(F)); \
      for(int g=0;g<ng;g++){ int *lst=gl[2*g]; int cnt=*(gl[2*g+1]); for(int i=0;i<cnt;i++){ memcpy(v,(M_)+(size_t)lst[i]*(ncol_),(ncol_)*sizeof(F)); \
        for(int j=0;j<(E_).np;j++){ F f=v[(E_).pc[j]]; if(isz(f)) continue; F *pj=(E_).B+(size_t)j*(ncol_); for(size_t c=(E_).pc[j];c<(ncol_);c++) v[c]=add(v[c],mul(f,pj[c])); } \
        size_t p=0; while(p<(ncol_) && isz(v[p])) p++; if(p==(ncol_)) continue; F iv=inv(v[p]); for(size_t c=p;c<(ncol_);c++) v[c]=mul(v[c],iv); \
        memcpy((E_).B+(size_t)(E_).np*(ncol_),v,(ncol_)*sizeof(F)); (E_).pc[(E_).np++]=(int)p; } } free(v); }while(0)
  Ech EV, EU;
  ECH_BUILD(EV,PM,PADS,g_nc,&n_nc,g_co,&n_co);
  if(EV.np!=a){ printf("ECH MISMATCH\n"); return 1; }
  // U column set (Theorem-F type set: all lanes of words < 62, one coordinate of every other nonzero word)
  size_t nu=PADS+(N-fb); int *cols=malloc(nu*sizeof(int)); size_t ncol=0;
  for(int aa=0;aa<2048;aa++){ if(16*aa>=PADS && 16*aa<fb) continue;
    if(aa<62) for(int l=0;l<16;l++) cols[ncol++]=16*aa+l; else cols[ncol++]=16*aa+(int)(r64()&15); }
  F *M=malloc((size_t)nr*ncol*sizeof(F)); for(int i=0;i<nr;i++) for(size_t c=0;c<ncol;c++) M[(size_t)i*ncol+c]=R[(size_t)i*N+cols[c]];
  ECH_BUILD(EU,M,ncol,g_nc,&n_nc,g_O,&n_O);
  printf(" U (Sigma*-type set, %zu columns): rank(nc+O)=%d   rows in X: %d\n",ncol,EU.np,nX);
  free(R); free(M);
  // residuals
  F *raw=malloc((size_t)nX*16*PADS*sizeof(F)), *resV=malloc((size_t)nX*16*PADS*sizeof(F)), *resU=malloc((size_t)nX*16*ncol*sizeof(F));
  int *dX=malloc(nX*sizeof(int)), *dUX=malloc(nX*sizeof(int));
  #pragma omp parallel
  { F *bqq=malloc(2048*sizeof(F)); F *scr=malloc((size_t)16*(ncol>PADS?ncol:PADS)*sizeof(F));
    #pragma omp for schedule(dynamic)
    for(int ix=0;ix<nX;ix++){ bat(11,mk((uint64_t)X[ix],0),bqq);
      for(int l=0;l<16;l++){ F *rw=raw+((size_t)ix*16+l)*PADS; memset(rw,0,PADS*sizeof(F));
        for(int i=0;i<2048;i++){ int pos=16*i+l; if(pos<PADS) rw[pos]=add(rw[pos],bqq[i]); else if(pos>=fb) rw[padof[pos]]=add(rw[padof[pos]],mul(sc[pos],bqq[i])); }
        F *v=resV+((size_t)ix*16+l)*PADS; memcpy(v,rw,PADS*sizeof(F));
        for(int j=0;j<EV.np;j++){ F f=v[EV.pc[j]]; if(isz(f)) continue; F *pj=EV.B+(size_t)j*PADS; for(size_t c=EV.pc[j];c<PADS;c++) v[c]=add(v[c],mul(f,pj[c])); }
        F *u=resU+((size_t)ix*16+l)*ncol; for(size_t c=0;c<ncol;c++) u[c]=((cols[c]&15)==l)?bqq[cols[c]>>4]:mk(0,0);
        for(int j=0;j<EU.np;j++){ F f=u[EU.pc[j]]; if(isz(f)) continue; F *pj=EU.B+(size_t)j*ncol; for(size_t c=EU.pc[j];c<ncol;c++) u[c]=add(u[c],mul(f,pj[c])); } }
      memcpy(scr,resV+(size_t)ix*16*PADS,(size_t)16*PADS*sizeof(F)); dX[ix]=rank(scr,16,PADS,NULL);
      memcpy(scr,resU+(size_t)ix*16*ncol,(size_t)16*ncol*sizeof(F)); dUX[ix]=rank(scr,16,ncol,NULL); }
    free(bqq); free(scr); }
  { int hd[18]={0}, hu[18]={0}; for(int i=0;i<nX;i++){ hd[dX[i]]++; hu[dUX[i]]++; if(verbose||dX[i]<16||dUX[i]<16) printf(" ROW x=%d d_x=%d laneU=%d\n",X[i],dX[i],dUX[i]); }
    printf(" ROWHIST d:"); for(int i=0;i<=16;i++) if(hd[i]) printf(" %d:%d",i,hd[i]); printf("  laneU:"); for(int i=0;i<=16;i++) if(hu[i]) printf(" %d:%d",i,hu[i]); printf("\n"); }
  // pairs
  enum { NC=7 }; const char *cn[NC]={"adjacent","octet","hex16","onebit>=4","other","sib-of-open","low<16"};
  static long hist[NC][17][33][17][17]; long npairs=0; int minpr=99, minj=99, minun=99, minpu=99;
  #pragma omp parallel
  { F *scr=malloc((size_t)32*(ncol>PADS?ncol:PADS)*sizeof(F));
    #pragma omp for schedule(dynamic,4)
    for(int i=0;i<nX;i++) for(int j=i+1;j<nX;j++){ int x=X[i], y=X[j]; int xr=x^y;
      const F *ax=resV+(size_t)i*16*PADS, *ay=resV+(size_t)j*16*PADS;
      for(size_t c=0;c<(size_t)16*PADS;c++) scr[c]=add(ax[c],ay[c]); int pr=rank(scr,16,PADS,NULL);
      memcpy(scr,ax,(size_t)16*PADS*sizeof(F)); memcpy(scr+(size_t)16*PADS,ay,(size_t)16*PADS*sizeof(F)); int jo=rank(scr,32,PADS,NULL);
      const F *rx=raw+(size_t)i*16*PADS, *ry=raw+(size_t)j*16*PADS;
      for(size_t c=0;c<(size_t)16*PADS;c++) scr[c]=add(rx[c],ry[c]); int un=rank(scr,16,PADS,NULL);
      const F *ux=resU+(size_t)i*16*ncol, *uy=resU+(size_t)j*16*ncol;
      for(size_t c=0;c<(size_t)16*ncol;c++) scr[c]=add(ux[c],uy[c]); int pu=rank(scr,16,ncol,NULL);
      int cat = (xr==1)?0 : ((x>>3)==(y>>3))?1 : ((x>>4)==(y>>4))?2 : ((xr&(xr-1))==0)?3 : 4;
      int sib = (isop[x^1]||isop[y^1]); int low=(x<16||y<16);
      #pragma omp critical
      { hist[cat][pr][jo][un][pu]++; if(sib) hist[5][pr][jo][un][pu]++; if(low) hist[6][pr][jo][un][pu]++; npairs++;
        if(pr<minpr) minpr=pr; if(jo<minj) minj=jo; if(un<minun) minun=un; if(pu<minpu) minpu=pu;
        if(verbose || pr<16 || jo<32 || un<16 || pu<16) printf(" PAIR x=%d y=%d xor=%d  pr=%d joint=%d uncond=%d prU=%d  d_x=%d d_y=%d\n",x,y,xr,pr,jo,un,pu,dX[i],dX[j]); } }
    free(scr); }
  for(int c=0;c<NC;c++) for(int p=0;p<=16;p++) for(int jo=0;jo<=32;jo++) for(int un=0;un<=16;un++) for(int pu=0;pu<=16;pu++) if(hist[c][p][jo][un][pu])
    printf(" HIST cat=%s pr=%d joint=%d uncond=%d prU=%d count=%ld\n",cn[c],p,jo,un,pu,hist[c][p][jo][un][pu]);
  printf(" SUMMARY seed=%llu pairs=%ld min_pr=%d min_joint=%d min_uncond=%d min_prU=%d a=%d\n",(unsigned long long)seed,npairs,minpr,minj,minun,minpu,a);
  return 0; }
