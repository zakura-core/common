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
static F *R; static int nr=0, maxr=1400; static int tag[1400], tlane[1400]; // tag: 0 other, 1 row1 lane
static F xs[8]; static int nf=0;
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

static int q0n=37, q1n=28, P0[64], P1[64], nforce0=0, nforce1=0, force0[64], force1[64];
static void positions(int cnt, int npos, int *out, int *forced, int nforced){
  int n=0; for(int i=0;i<nforced;i++) out[n++]=forced[i];
  while(n<cnt){ int p=(int)(r64()&(uint64_t)(npos-1)); int d=0; for(int i=0;i<n;i++) if(out[i]==p) d=1; if(!d) out[n++]=p; } }
static int parse(const char *s, int *o){ int n=0; char *e; const char *p=s; while(*p){ long a=strtol(p,&e,10); long b=a; if(*e=='-'){ b=strtol(e+1,&e,10);} for(long v=a;v<=b;v++) o[n++]=(int)v; p=(*e==',')?e+1:e; } return n; }

static int nx=0, xa[16], xl[16], xcol=1, xlo=37, xhi=101;
static uint64_t r64(void);
static int rl(void){ int l; for(;;){ l=(int)(r64()&15); int bad=0; for(int e=0;e<nx;e++) if(xl[e]==l) bad=1; if(!bad) return l; } }
int main(int argc, char **argv){
  uint64_t seed=1; int qzero=0, g0z=0; long boolm=-1; int domsg=0, doU=0, dosig=0, nk=120; int x0=-1, x1=-1; int lane7=-1; int doK=0; int doTRI=0; int trif=-1; int doS=0, sn=37, sy=14; unsigned smask=0x117; int sx0=0, sfull=0; int cn[32],cy[32]; unsigned cm[32]; int nopad=0; int doD=0, dfull=0; int smin=0; int wit=0;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-X")){ xa[nx]=atoi(argv[++i]); xl[nx]=atoi(argv[++i]); nx++; }
    else if(!strcmp(argv[i],"-nocol")) xcol=0;
    else if(!strcmp(argv[i],"-xrange")){ xlo=atoi(argv[++i]); xhi=atoi(argv[++i]); }
    else if(!strcmp(argv[i],"-q0")) qzero=1; else if(!strcmp(argv[i],"-g0z")) g0z=1;
    else if(!strcmp(argv[i],"-bool")) boolm=atol(argv[++i]);
    else if(!strcmp(argv[i],"-p0")) nforce0=parse(argv[++i],force0);
    else if(!strcmp(argv[i],"-p1")) nforce1=parse(argv[++i],force1);
    else if(!strcmp(argv[i],"-x0")) x0=atoi(argv[++i]); else if(!strcmp(argv[i],"-x1")) x1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-msg")) domsg=1; else if(!strcmp(argv[i],"-U")) doU=1;
    else if(!strcmp(argv[i],"-sigma")) dosig=1; else if(!strcmp(argv[i],"-nk")) nk=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-lane7")) lane7=atoi(argv[++i]);   // also report the 7-lane view omitting this level-1 lane
    else if(!strcmp(argv[i],"-A")) A=atol(argv[++i]);
    else if(!strcmp(argv[i],"-S")){ cn[doS]=atoi(argv[++i]); cy[doS]=atoi(argv[++i]); cm[doS]=(unsigned)strtoul(argv[++i],0,0); doS++; } else if(!strcmp(argv[i],"-nopad")) nopad=1; else if(!strcmp(argv[i],"-D")) doD=1; else if(!strcmp(argv[i],"-wit")) wit=1; else if(!strcmp(argv[i],"-smin")) smin=atoi(argv[++i]); else if(!strcmp(argv[i],"-Dfull")) dfull=1; else if(!strcmp(argv[i],"-sx0")) sx0=1; else if(!strcmp(argv[i],"-sfull")) sfull=1; else if(!strcmp(argv[i],"-K")) doK=1; else if(!strcmp(argv[i],"-TRI")) doTRI=1; else if(!strcmp(argv[i],"-trif")) trif=atoi(argv[++i]); else if(!strcmp(argv[i],"-KF")) doK=2; else if(!strcmp(argv[i],"-q0n")) q0n=atoi(argv[++i]); else if(!strcmp(argv[i],"-q1n")) q1n=atoi(argv[++i]);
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
  for(int s=0;s<2;s++){ F z=frnd(); F lp=z; for(int i=0;i<4;i++) lp=mul(lp,lp); bat(11,lp,bq); F pw=mk(1,0);
    for(int j=0;j<16;j++){ for(int i=0;i<2048;i++) tmp[16*i+j]=mul(bq[i],pw); pw=mul(pw,z); }
    addrow(tmp,0,0,0); F g=frnd(); for(int i=0;i<N;i++) W[i]=add(W[i],mul(g,tmp[i])); pu[npts_u++]=lp; d1add(lp,3); }
  int log=15; int ns0[4]={6,6,5,5}, ns1[3]={5,5,5};
  for(int level=0;level<2;level++){ int ll= level?3:4;
    for(int fold=0;fold<ll;fold++){ log--; size_t half=(size_t)1<<log; int ns= level? ns1[fold]: ns0[fold];
      for(int s=0;s<ns;s++){ F z=frnd();
        if(level==0&&fold==0){ F lp=z; for(int i=0;i<3;i++) lp=mul(lp,lp); bat(11,lp,bq); F pw=mk(1,0);
          for(int j=0;j<8;j++){ for(int i=0;i<2048;i++) dw[s][8*i+j]=mul(bq[i],pw); pw=mul(pw,z); } pu[npts_u++]=lp; d1add(lp,3); }
        else { bat(log,z,dw[s]);
          if(level==0){ if(fold==1){ pt2[npts_t2++]=z; d1add(z,5);} else if(fold==2){ pt1[npts_t1++]=z; d1add(z,4);} else { pu[npts_u++]=z; d1add(z,3);} }
          else d1add(z,2-fold); }
        for(int b=0;b<2;b++){ for(size_t t=0;t<half;t++){ tmp[2*t+b]=dw[s][t]; tmp[2*t+1-b]=mk(0,0);} addrow(tmp,nf,0,0); } }
      for(size_t t=0;t<half;t++){ tmp[2*t]=W[2*t]; tmp[2*t+1]=mk(0,0);} addrow(tmp,nf,4,0);
      for(size_t t=0;t<half;t++){ F u=add(W[2*t],W[2*t+1]); tmp[2*t]=u; tmp[2*t+1]=u; } addrow(tmp,nf,4,1);
      F x=frnd(); if(boolm>=0) x=mk((boolm>>nf)&1,0); xs[nf++]=x; bindlow(W,2*half,x);
      F g=frnd(); for(size_t i=0;i<half;i++) W[i]=mul(g,W[i]);
      for(int s=0;s<ns;s++){ F gs=frnd(); if(wit && level==0 && ((fold==0&&s>=1)||fold==1||fold==2)) gs=mk(0,0); for(size_t i=0;i<half;i++) W[i]=add(W[i],mul(gs,dw[s][i])); } }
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
  // pad matrix
  F *PM=malloc((size_t)nr*PADS*sizeof(F));
  for(int i=0;i<nr;i++){ F *row=R+(size_t)i*N, *pm=PM+(size_t)i*PADS; memcpy(pm,row,PADS*sizeof(F));
    for(int pos=fb;pos<N;pos++) if(!isz(row[pos])) pm[padof[pos]]=add(pm[padof[pos]],mul(sc[pos],row[pos])); }
  F *T=malloc((size_t)nr*PADS*sizeof(F)); char *inc=malloc(nr);
  memcpy(T,PM,(size_t)nr*PADS*sizeof(F)); int rk=0; if(!nopad) rk=rank(T,nr,PADS,inc);
  int a=0,d0=0,d1=0; for(int i=0;i<nr;i++){ if(i<nview) a+=inc[i]; else if(i<n0end) d0+=inc[i]; else d1+=inc[i]; }
  // d1 measured after x0's lanes; recompute x1 alone
  if(!nopad){ int m=0; for(int i=0;i<nr;i++) if(i<nview||i>=n0end){ memcpy(T+(size_t)m*PADS,PM+(size_t)i*PADS,PADS*sizeof(F)); m++; } int r2=rank(T,m,PADS,NULL); d1=r2-a; }
  printf(" PAD: rank(view)=%d  d(x0)=%d  d(x1)=%d   (total with both %d)\n",a,d0,d1,rk);
  if(lane7>=0){ int m=0; for(int i=0;i<nview;i++) if(!(tag[i]==1&&tlane[i]==lane7)){ memcpy(T+(size_t)m*PADS,PM+(size_t)i*PADS,PADS*sizeof(F)); m++; }
    printf(" PAD: 7-lane view omitting level-1 lane %d: rows=%d rank=%d\n",lane7,m,rank(T,m,PADS,NULL)); }
  if(domsg){ size_t nc=PADS+A; F *M=malloc((size_t)nr*nc*sizeof(F));
    for(int i=0;i<nr;i++){ memcpy(M+(size_t)i*nc,PM+(size_t)i*PADS,PADS*sizeof(F)); memcpy(M+(size_t)i*nc+PADS,R+(size_t)i*N+start_,A*sizeof(F)); }
    rank(M,nr,nc,inc); int b=0,e0=0,e1=0; for(int i=0;i<nr;i++){ if(i<nview) b+=inc[i]; else if(i<n0end) e0+=inc[i]; else e1+=inc[i]; }
    printf(" MSG (pads|data): rank(view)=%d  +x0 lanes=%d  then +x1 lanes=%d\n",b,e0,e1); free(M); }
  if(doU||dosig){ size_t nu=PADS+(N-fb); int *cols=malloc(nu*sizeof(int)); size_t ncol=0; char *insig=calloc(N,1);
    if(dosig){ for(int aa=0;aa<62;aa++) for(int l=0;l<16;l++) insig[16*aa+l]=1;
      int cnt=0; for(int k=0;k<256;k++){ if(k>=16&&k<fb/FL) continue; int inK=(cnt<nk); cnt++;
        if(inK){ for(int lp=0;lp<8;lp++){ int aa=8*k+lp; if(aa<62) continue; insig[16*aa+(int)(r64()&15)]=1; } }
        else if(8*k>=62){ int lp=(int)(r64()&7); insig[16*(8*k+lp)+(int)(r64()&15)]=1; } }
      for(int j=0;j<N;j++) if(insig[j]) cols[ncol++]=j;
      F *M=malloc((size_t)nr*ncol*sizeof(F)); for(int i=0;i<nr;i++) for(size_t c=0;c<ncol;c++) M[(size_t)i*ncol+c]=R[(size_t)i*N+cols[c]];
      rank(M,nr,ncol,inc); int b=0,e=0; for(int i=0;i<nr;i++){ if(i<nview) b+=inc[i]; else e+=inc[i]; }
      printf(" SIGMA (|Sigma|=%zu, nk=%d, not a transversal): rank(view)=%d  rank(view+24 lanes)=%d\n",ncol,nk,b,b+e); free(M); }
    if(doU){ ncol=0; for(int j=0;j<PADS;j++) cols[ncol++]=j; for(int j=fb;j<N;j++) cols[ncol++]=j;
      F *M=malloc((size_t)nr*ncol*sizeof(F)); for(int i=0;i<nr;i++) for(size_t c=0;c<ncol;c++) M[(size_t)i*ncol+c]=R[(size_t)i*N+cols[c]];
      rank(M,nr,ncol,inc); int b=0,e=0; for(int i=0;i<nr;i++){ if(i<nview) b+=inc[i]; else e+=inc[i]; }
      printf(" UCOORD (all %zu coordinates of U): rank(view)=%d  rank(view+24 lanes)=%d\n",ncol,b,b+e); free(M); } }


  if(doD){ // direct check of (a'): delta = class of each row modulo e0 (x) (anything): d_l(a) = e0[0] f(a,l) + e0[l] f(a,0), l=1..15.
    F e0[16]; for(int l=0;l<16;l++){ F v=mk(1,0); for(int g=0;g<4;g++) v=mul(v, ((l>>g)&1)? xs[g] : add(mk(1,0),xs[g])); e0[l]=v; }
    int m=nview; // view rows only (type-1 rows give zero classes); probe lanes of x1 are type 1
    for(int pass=-2;pass<doS;pass++){ if(pass==-2 && !dfull) continue;
      int *wa=malloc(2048*16*sizeof(int)), *wl=malloc(2048*16*sizeof(int)); size_t ncol=0;
      if(pass==-2){ for(int aa=0;aa<2048;aa++){ if(16*aa>=PADS && 16*aa<fb) continue; for(int l=1;l<16;l++){ wa[ncol]=aa; wl[ncol]=l; ncol++; } } }
      else if(pass==-1){ for(int aa=0;aa<128;aa++) for(int l=1;l<16;l++){ wa[ncol]=aa; wl[ncol]=l; ncol++; } }
      else { sn=cn[pass]; sy=cy[pass]; smask=cm[pass];
        for(int aa=0;aa<sn;aa++) for(int l=1;l<16;l++){ wa[ncol]=aa; wl[ncol]=l; ncol++; }
        for(int aa=sn;aa<sn+sy;aa++) for(int l=1;l<16;l++) if((smask>>l)&1){ wa[ncol]=aa; wl[ncol]=l; ncol++; } }
      F *M=malloc((size_t)m*ncol*sizeof(F));
      for(int i=0;i<m;i++){ F *row=R+(size_t)i*N; for(size_t c=0;c<ncol;c++) M[(size_t)i*ncol+c]=add(mul(e0[0],row[16*wa[c]+wl[c]]),mul(e0[wl[c]],row[16*wa[c]])); }
      int r=rank(M,m,ncol,NULL);
      if(pass==-2) printf(" DCHECK delta on all U words (cols %zu): rank=%d\n",ncol,r);
      else if(pass==-1) printf(" DCHECK delta on the 128 pad words (cols %zu): rank=%d\n",ncol,r);
      else printf(" DCHECK eps (n=%d y=%d mask=0x%x, cols %zu): rank=%d\n",sn,sy,smask,ncol,r);
      fflush(stdout); free(M); free(wa); free(wl); } doS=0; }
  if(doS){ // reduced Theorem-F' set: words a<sn all lanes; words sn..sn+sy-1 lanes in smask; one coordinate of every other nonzero word.
    size_t nu=PADS+(N-fb); int *cols=malloc(nu*sizeof(int));
    int *ord=malloc(nr*sizeof(int)); int m=0, nnc=0, nl1=0, nl0=0, nco=0;
    for(int i=0;i<nview;i++) if(tag[i]!=4) ord[m++]=i; nnc=m;
    for(int i=0;i<nview;i++) if(tag[i]==4) ord[m++]=i; nco=m-nnc;
    for(int i=n0end;i<nr;i++) ord[m++]=i; nl1=m-nnc-nco;
    if(sx0){ for(int i=nview;i<n0end;i++) ord[m++]=i; nl0=m-nnc-nco-nl1; }
    for(int pass=0;pass<doS+(sfull?1:0);pass++){ size_t ncol=0; if(pass<doS){ sn=cn[pass]; sy=cy[pass]; smask=cm[pass]; }
      if(pass<doS){ for(int aa=0;aa<2048;aa++){ if(16*aa>=PADS && 16*aa<fb) continue;
          if(aa<sn){ for(int l=0;l<16;l++){ int sk=0; for(int e=0;e<nx;e++) if(xa[e]==aa&&xl[e]==l) sk=1; if(!sk) cols[ncol++]=16*aa+l; } }
          else if(aa<sn+sy){ for(int l=0;l<16;l++) if((smask>>l)&1) cols[ncol++]=16*aa+l;
            if(xcol && aa>=xlo && aa<xhi) for(int e=0;e<nx;e++) cols[ncol++]=16*aa+xl[e]; }
          else if(!smin || aa<128){ int l; for(;;){ l=(int)(r64()&15); int bad=0; for(int e=0;e<nx;e++) if(xl[e]==l) bad=1; if(!bad) break; } cols[ncol++]=16*aa+l;
            if(xcol && aa>=xlo && aa<xhi) for(int e=0;e<nx;e++) cols[ncol++]=16*aa+xl[e]; }
          else { int k=aa>>3; if(k<fb/FL+smin) cols[ncol++]=16*aa+rl(); else if((aa&7)==(int)((k*2654435761u>>7)&7)) cols[ncol++]=16*aa+rl(); } } }
      else { for(int j=0;j<PADS;j++) cols[ncol++]=j; for(int j=fb;j<N;j++) cols[ncol++]=j; }
      F *M=malloc((size_t)m*ncol*sizeof(F)); for(int i=0;i<m;i++) for(size_t c=0;c<ncol;c++) M[(size_t)i*ncol+c]=R[(size_t)ord[i]*N+cols[c]];
      rank(M,m,ncol,inc); int a0=0,cc=0,b1=0,b0=0; for(int i=0;i<m;i++){ if(i<nnc) a0+=inc[i]; else if(i<nnc+nco) cc+=inc[i]; else if(i<nnc+nco+nl1) b1+=inc[i]; else b0+=inc[i]; }
      printf(" SCHECK %s cols=%zu (n=%d y=%d mask=0x%x): nc=%d coef=%d dimT0=%d +x1=%d +x0=%d total=%d\n",pass>=doS?"FULLU":"SIGMA",ncol,sn,sy,smask,a0,cc,a0+cc,b1,b0,a0+cc+b1+b0); fflush(stdout); free(M); } }
  if(doK){ size_t nu=PADS+(N-fb); int *cols=malloc(nu*sizeof(int)); size_t ncol=0;
    if(doK==1){ for(int j=0;j<PADS;j++) cols[ncol++]=j; for(int j=fb;j<N;j++) cols[ncol++]=j; }
    else { // Theorem-F set: all 16 lanes of words a<62, one coordinate of every other nonzero word (K1 = all nonzero blocks)
      for(int aa=0;aa<2048;aa++){ if(16*aa>=PADS && 16*aa<fb) continue;
        if(aa<62) for(int l=0;l<16;l++) cols[ncol++]=16*aa+l; else cols[ncol++]=16*aa+(int)(r64()&15); } }
    printf(" KCHECK columns: %zu (%s)\n",ncol,doK==1?"all U coordinates":"Theorem-F set, K1 = all nonzero blocks");
    int *ord=malloc(nr*sizeof(int)); int m=0, nnc=0, nl1=0, nl0=0, nco=0;
    for(int i=0;i<nview;i++) if(tag[i]!=4) ord[m++]=i; nnc=m;
    for(int i=n0end;i<nr;i++) ord[m++]=i; nl1=m-nnc;          // lanes of x1
    for(int i=nview;i<n0end;i++) ord[m++]=i; nl0=m-nnc-nl1;    // lanes of x0
    for(int i=0;i<nview;i++) if(tag[i]==4) ord[m++]=i; nco=m-nnc-nl1-nl0;
    F *M=malloc((size_t)nr*ncol*sizeof(F)); for(int i=0;i<nr;i++) for(size_t c=0;c<ncol;c++) M[(size_t)i*ncol+c]=R[(size_t)ord[i]*N+cols[c]];
    rank(M,nr,ncol,inc); int a0=0,b1=0,b0=0,cc=0; for(int i=0;i<nr;i++){ if(i<nnc) a0+=inc[i]; else if(i<nnc+nl1) b1+=inc[i]; else if(i<nnc+nl1+nl0) b0+=inc[i]; else cc+=inc[i]; }
    printf(" KCHECK (U coords, order nc|x1|x0|coef): rank(nc view rows, %d)=%d  +x1 lanes=%d  +x0 lanes=%d  coef rows (%d) independent mod all of these=%d\n",nnc,a0,b1,b0,nco,cc);
    // second pass: nc | coef  (kappa of the view alone)
    m=0; for(int i=0;i<nview;i++) if(tag[i]!=4) ord[m++]=i; for(int i=0;i<nview;i++) if(tag[i]==4) ord[m++]=i;
    for(int i=0;i<m;i++) for(size_t c=0;c<ncol;c++) M[(size_t)i*ncol+c]=R[(size_t)ord[i]*N+cols[c]];
    rank(M,m,ncol,inc); cc=0; for(int i=nnc;i<m;i++) cc+=inc[i];
    printf(" KCHECK (U coords, order nc|coef): coef rows independent mod nc view rows=%d  (dim_U T0=%d)\n",cc,a0+cc); free(M); }
  if(doTRI){ // per-fold triangular check: rank of the two coefficient rows of fold f on {m in F^U : N(m)=0, m_{f+1}=0},
    // N = all non-coefficient view rows + 24 probe lanes.  Subspace m_{f+1}=0 is parametrised by dropping the last
    // coordinate of every group of 2^(f+1) words.
    int cidx[14], nc4=0; for(int i=0;i<nview;i++) if(tag[i]==4) cidx[nc4++]=i;
    for(int f=0;f<7;f++){ if(trif>=0 && f!=trif) continue; int Fd=f+1, G=1<<Fd; F eq[128]; eq[0]=mk(1,0); int n=1;
      for(int g=0;g<Fd;g++){ for(int i=0;i<n;i++){ F hi=mul(eq[i],xs[g]); eq[i]=add(eq[i],hi); eq[n+i]=hi; } n*=2; }
      F il=inv(eq[G-1]); F rat[128]; for(int c=0;c<G-1;c++) rat[c]=mul(eq[c],il);
      int *cols=malloc(N*sizeof(int)); size_t ncol=0;
      for(int j=0;j<N;j++){ if(j>=PADS && j<fb) continue; if((j&(G-1))==G-1) continue; cols[ncol++]=j; }
      int *ord=malloc(nr*sizeof(int)); int m=0; for(int i=0;i<nr;i++) if(!(i<nview && tag[i]==4)) ord[m++]=i; int nN=m;
      ord[m++]=cidx[2*f]; ord[m++]=cidx[2*f+1];
      F *M=malloc((size_t)m*ncol*sizeof(F));
      for(int i=0;i<m;i++){ F *row=R+(size_t)ord[i]*N; for(size_t c=0;c<ncol;c++){ int j=cols[c]; int last=j|(G-1); F v=row[j]; if(!isz(row[last])) v=add(v,mul(rat[j&(G-1)],row[last])); M[(size_t)i*ncol+c]=v; } }
      rank(M,m,ncol,inc); int a0=0; for(int i=0;i<nN;i++) a0+=inc[i];
      printf(" TRI fold %d: columns %zu; rank of N on {m_%d=0} = %d; coefficient rows of fold %d independent there: %d of 2\n",f,ncol,Fd,a0,f,inc[nN]+inc[nN+1]); fflush(stdout);
      free(M); free(cols); free(ord); } }
  // D: lane slices on prefix
  { int n=npts_u+npts_t1+npts_t2; F *M=malloc((size_t)n*64*sizeof(F)); F *b8=malloc(256*sizeof(F)); int r=0;
    for(int i=0;i<npts_u;i++,r++){ bat(8,pu[i],b8); for(int aa=0;aa<64;aa++) M[r*64+aa]=b8[aa]; }
    for(int i=0;i<npts_t1;i++,r++){ bat(8,pt1[i],b8); for(int aa=0;aa<64;aa++) M[r*64+aa]=b8[2*aa]; }
    for(int i=0;i<npts_t2;i++,r++){ bat(8,pt2[i],b8); for(int aa=0;aa<64;aa++) M[r*64+aa]=b8[4*aa]; }
    F *M2=malloc((size_t)n*n*sizeof(F)); for(int i=0;i<n;i++) for(int j=0;j<n;j++) M2[i*n+j]=M[i*64+j];
    printf(" D: %d slice points (%d untwisted, %d twist-1, %d twist-2); rank on prefix a<%d = %d\n",n,npts_u,npts_t1,npts_t2,n,rank(M2,n,n,NULL)); }
  { F *b13=malloc(8192*sizeof(F)); F *M=malloc((size_t)nd1*252*sizeof(F));
    for(int i=0;i<nd1;i++){ bat(13,d1pt[i],b13); int c=0; for(int k=0;k<256;k++){ if(k>=16&&k<fb/FL) continue; M[i*252+c]=b13[k<<d1c[i]]; c++; } }
    { F *M16=malloc((size_t)nd1*16*sizeof(F)); int nu=0; for(int i=0;i<nd1;i++) if(d1c[i]==0){ for(int c=0;c<16;c++) M16[nu*16+c]=M[i*252+c]; nu++; }
      printf(" D1: untwisted slice points %d; their rank on the 16 pad blocks = %d\n",nu,rank(M16,nu,16,NULL)); free(M16); }
    if(smin){ int nkc=16+smin; F *MK=malloc((size_t)nd1*nkc*sizeof(F)); for(int i=0;i<nd1;i++) for(int c=0;c<nkc;c++) MK[i*nkc+c]=M[i*252+c];
      printf(" D1: rank on K1 = 16 pad blocks + first %d mixed blocks = %d\n",smin,rank(MK,nd1,nkc,NULL)); free(MK); }
    printf(" D1: %d slice points; rank on the nonzero blocks = %d\n",nd1,rank(M,nd1,256-(fb/FL-16),NULL)); }
  return 0; }
