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

#ifndef PADS
#define PADS 2048
#endif
#ifndef MIXLO
#define MIXLO 0   /* lead only: the mixer draws from the pads [MIXLO, PADS) */
#endif
enum { N=32768, FL=128 };
static long A=30100; static int start_, fb;
static int padof[N]; static F sc[N];
static F *R; static int nr=0, maxr=1800; static int tag[1800], tlane[1800]; // tag: 0 other, 1 row1 lane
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



// rj[c] ^= f * ri[c], c in [0,n): 4 field elements per 512-bit register (VPCLMULQDQ); scalar tail.
static inline void axpy(F *rj, const F *ri, F f, size_t n){
  size_t c=0;
#ifdef __VPCLMULQDQ__
  const __m512i b=_mm512_broadcast_i32x4(_mm_set_epi64x((long long)f.h,(long long)f.l));
  const __m512i k=_mm512_broadcast_i32x4(_mm_set_epi64x(0,0x87));
  for(;c+4<=n;c+=4){
    __m512i a=_mm512_loadu_si512((const void*)(ri+c));
    __m512i p00=_mm512_clmulepi64_epi128(a,b,0x00), p11=_mm512_clmulepi64_epi128(a,b,0x11);
    __m512i mid=_mm512_xor_si512(_mm512_clmulepi64_epi128(a,b,0x10),_mm512_clmulepi64_epi128(a,b,0x01));
    __m512i lo=_mm512_xor_si512(p00,_mm512_bslli_epi128(mid,8));
    __m512i hi=_mm512_xor_si512(p11,_mm512_bsrli_epi128(mid,8));
    __m512i t=_mm512_clmulepi64_epi128(hi,k,0x01);
    __m512i u=_mm512_xor_si512(hi,_mm512_bsrli_epi128(t,8));
    __m512i v=_mm512_clmulepi64_epi128(u,k,0x00);
    __m512i r=_mm512_xor_si512(_mm512_xor_si512(lo,_mm512_bslli_epi128(t,8)),v);
    _mm512_storeu_si512((void*)(rj+c),_mm512_xor_si512(_mm512_loadu_si512((const void*)(rj+c)),r)); }
#endif
  for(;c<n;c++) rj[c]=add(rj[c],mul(f,ri[c])); }
// Right-looking elimination without row swaps. Rows: nnc nc rows | nco coef rows | probe blocks.
// Returns rank of the nc rows (*rA), number of coef rows independent modulo them (*rB), and for each probe the
// rank of its lanes modulo the nc rows (dA) and modulo nc + coef (dB). Probes do not eliminate each other.
static int lrank(const F *M, int start, int len, size_t nc){ F *T=malloc((size_t)len*nc*sizeof(F)); memcpy(T,M+(size_t)start*nc,(size_t)len*nc*sizeof(F)); int r=rank(T,len,nc,NULL); free(T); return r; }
static void ech_rl(F *M, int nrow, size_t nc, int nnc, int nco, int npr, int *pstart, int *plen, int *pos_in, int *rA, int *rB, int *dA, int *dB){
  int a=0,b=0;
  for(int i=0;i<nnc+nco;i++){
    if(i==nnc){ 
      #pragma omp parallel for schedule(dynamic,1)
      for(int u=0;u<npr;u++) dA[u]=lrank(M,pos_in[pstart[u]],plen[u],nc); }
    F *ri=M+(size_t)i*nc; size_t p=0; while(p<nc && isz(ri[p])) p++;
    if(p==nc) continue;
    if(i<nnc) a++; else b++;
    F iv=inv(ri[p]); for(size_t c=p;c<nc;c++) ri[c]=mul(ri[c],iv);
    #pragma omp parallel for schedule(dynamic,8)
    for(int j=i+1;j<nrow;j++){ F *rj=M+(size_t)j*nc; F f=rj[p]; if(isz(f)) continue; axpy(rj+p,ri+p,f,nc-p); } }
  #pragma omp parallel for schedule(dynamic,1)
  for(int u=0;u<npr;u++) dB[u]=lrank(M,pos_in[pstart[u]],plen[u],nc);
  *rA=a; *rB=b; }


// sum_k a[k]*b[k] with one reduction at the end (products accumulated unreduced)
static inline F dotf(const F *a, const F *b, int n){
  F acc=mk(0,0); int k=0;
#ifdef __VPCLMULQDQ__
  __m512i s00=_mm512_setzero_si512(), s11=s00, smid=s00;
  for(;k+4<=n;k+=4){ __m512i x=_mm512_loadu_si512((const void*)(a+k)), y=_mm512_loadu_si512((const void*)(b+k));
    s00=_mm512_xor_si512(s00,_mm512_clmulepi64_epi128(x,y,0x00)); s11=_mm512_xor_si512(s11,_mm512_clmulepi64_epi128(x,y,0x11));
    smid=_mm512_xor_si512(smid,_mm512_xor_si512(_mm512_clmulepi64_epi128(x,y,0x10),_mm512_clmulepi64_epi128(x,y,0x01))); }
  uint64_t t00[8],t11[8],tm[8]; _mm512_storeu_si512((void*)t00,s00); _mm512_storeu_si512((void*)t11,s11); _mm512_storeu_si512((void*)tm,smid);
  uint64_t p0l=0,p0h=0,p3l=0,p3h=0,ml=0,mh=0; for(int i=0;i<4;i++){ p0l^=t00[2*i]; p0h^=t00[2*i+1]; p3l^=t11[2*i]; p3h^=t11[2*i+1]; ml^=tm[2*i]; mh^=tm[2*i+1]; }
  uint64_t w0=p0l, w1=p0h^ml, w2=mh^p3l, w3=p3h, tl,th; cl(w3,0x87,&tl,&th); w1^=tl; w2^=th; cl(w2,0x87,&tl,&th); w0^=tl; w1^=th; acc=mk(w0,w1);
#endif
  for(;k<n;k++) acc=add(acc,mul(a[k],b[k])); return acc; }
// Blocked elimination, same semantics as the right-looking version of rkm.c (rows in order, no row swaps):
// rows nnc nc rows | nco coef rows | probe blocks; probes are reduced by the view pivots only.
// A block of rows is first reduced by all earlier pivots: the multipliers are found on the pivot columns alone
// (f_i = r[p_i] + sum_{i'<i} f_i' * Piv_i'[p_i]), then applied column chunk by column chunk; then the block is
// eliminated internally.  Pm[i'*ld+i] = value of pivot row i' at the pivot column of pivot i.
#define BLK 64
#define CHK 256
static void reduce_rows(F *M, size_t nc, const int *rows, int nb, F **prow, const int *pcol, int lo, int hi, const F *Pm, int ld){
  int np=hi-lo; if(np<=0||nb<=0) return; F *f=malloc((size_t)nb*np*sizeof(F));
  #pragma omp parallel for schedule(dynamic,1)
  for(int b=0;b<nb;b++){ const F *rj=M+(size_t)rows[b]*nc; F *fb=f+(size_t)b*np;
    for(int i=lo;i<hi;i++){ fb[i-lo]=add(rj[pcol[i]],dotf(fb,Pm+(size_t)i*ld+lo,i-lo)); } }
  size_t nch=(nc+CHK-1)/CHK;
  #pragma omp parallel for schedule(dynamic,4)
  for(size_t ch=0;ch<nch;ch++){ size_t c0=ch*CHK, len=(c0+CHK<=nc)?CHK:nc-c0;
    for(int i=lo;i<hi;i++){ const F *ri=prow[i]+c0; for(int b=0;b<nb;b++){ F m_=f[(size_t)b*np+(i-lo)]; if(isz(m_)) continue; axpy(M+(size_t)rows[b]*nc+c0,ri,m_,len); } } }
  free(f); }
static void ech(F *M, int nrow, size_t nc, int nnc, int nco, int npr, int *pstart, int *plen, int *pos_in, int *rA, int *rB, int *dA, int *dB){
  if(nc<8192 || getenv("ECH_RL")){ ech_rl(M,nrow,nc,nnc,nco,npr,pstart,plen,pos_in,rA,rB,dA,dB); return; }
  int nv=nnc+nco; F **prow=malloc(nv*sizeof(F*)); int *pcol=malloc(nv*sizeof(int)); F *Pm=malloc((size_t)nv*nv*sizeof(F)); int n=0, a=0, npivA=-1; int rows[BLK];
  for(int i0=0;i0<nv;){ int lim=(i0<nnc)?nnc:nv; int nb=(lim-i0<BLK)?lim-i0:BLK; for(int b=0;b<nb;b++) rows[b]=i0+b;
    reduce_rows(M,nc,rows,nb,prow,pcol,0,n,Pm,nv);
    for(int b=0;b<nb;b++){ F *ri=M+(size_t)(i0+b)*nc; size_t p=0; while(p<nc && isz(ri[p])) p++;
      if(p==nc) continue;
      F iv=inv(ri[p]); for(size_t c=p;c<nc;c++) ri[c]=mul(ri[c],iv);
      for(int k=0;k<n;k++) Pm[(size_t)n*nv+k]=prow[k][p];
      prow[n]=ri; pcol[n]=(int)p; n++; if(i0<nnc) a++;
      #pragma omp parallel for schedule(dynamic,2)
      for(int j=i0+b+1;j<i0+nb;j++){ F *rj=M+(size_t)j*nc; F f=rj[p]; if(isz(f)) continue; axpy(rj+p,ri+p,f,nc-p); } }
    i0+=nb; if(i0==nnc) npivA=n; }
  if(npivA<0) npivA=n;
  // probes: all probe rows reduced by the nc pivots, local ranks; then by the coef pivots, local ranks
  int ntot=0; for(int u=0;u<npr;u++) ntot+=plen[u]; int *pr=malloc((ntot+1)*sizeof(int)); int m_=0; for(int u=0;u<npr;u++) for(int l=0;l<plen[u];l++) pr[m_++]=pos_in[pstart[u]]+l;
  for(int s=0;s<ntot;s+=BLK) reduce_rows(M,nc,pr+s,(ntot-s<BLK)?ntot-s:BLK,prow,pcol,0,npivA,Pm,nv);
  #pragma omp parallel for schedule(dynamic,1)
  for(int u=0;u<npr;u++) dA[u]=lrank(M,pos_in[pstart[u]],plen[u],nc);
  for(int s=0;s<ntot;s+=BLK) reduce_rows(M,nc,pr+s,(ntot-s<BLK)?ntot-s:BLK,prow,pcol,npivA,n,Pm,nv);
  #pragma omp parallel for schedule(dynamic,1)
  for(int u=0;u<npr;u++) dB[u]=lrank(M,pos_in[pstart[u]],plen[u],nc);
  *rA=a; *rB=n-a; free(prow); free(pcol); free(Pm); free(pr); (void)nrow; }

static int npts_u, npts_t1, npts_t2; static F pu[128], pt1[16], pt2[16];   // points for D (level-0 slices)
static F d1pt[128]; static int d1c[128]; static int nd1=0;
static void d1add(F p,int c){ d1pt[nd1]=p; d1c[nd1]=c; nd1++; }

static int q0n=37, q1n=28, P0[64], P1[64], nforce0=0, nforce1=0, force0[64], force1[64];
static void positions(int cnt, int npos, int *out, int *forced, int nforced){
  int n=0; for(int i=0;i<nforced;i++) out[n++]=forced[i];
  while(n<cnt){ int p=(int)(r64()&(uint64_t)(npos-1)); int d=0; for(int i=0;i<n;i++) if(out[i]==p) d=1; if(!d) out[n++]=p; } }
static int parse(const char *s, int *o){ int n=0; char *e; const char *p=s; while(*p){ long a=strtol(p,&e,10); long b=a; if(*e=='-'){ b=strtol(e+1,&e,10);} for(long v=a;v<=b;v++) o[n++]=(int)v; p=(*e==',')?e+1:e; } return n; }

int main(int argc, char **argv){
  uint64_t seed=1; int qzero=0, g0z=0; long boolm=-1; int domsg=0, doU=0, dosig=0, nk=120; int X0[64],X1[64],nfx0=0,nfx1=0,nx0=4,nx1=6; int lane7=-1; int doK=0; int doTRI=0; int trif=-1;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-q0")) qzero=1; else if(!strcmp(argv[i],"-g0z")) g0z=1;
    else if(!strcmp(argv[i],"-bool")) boolm=atol(argv[++i]);
    else if(!strcmp(argv[i],"-p0")) nforce0=parse(argv[++i],force0);
    else if(!strcmp(argv[i],"-p1")) nforce1=parse(argv[++i],force1);
    else if(!strcmp(argv[i],"-x0")) nfx0=parse(argv[++i],X0); else if(!strcmp(argv[i],"-x1")) nfx1=parse(argv[++i],X1); else if(!strcmp(argv[i],"-nx0")) nx0=atoi(argv[++i]); else if(!strcmp(argv[i],"-nx1")) nx1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-msg")) domsg=1; else if(!strcmp(argv[i],"-U")) doU=1;
    else if(!strcmp(argv[i],"-sigma")) dosig=1; else if(!strcmp(argv[i],"-nk")) nk=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-lane7")) lane7=atoi(argv[++i]);   // also report the 7-lane view omitting this level-1 lane
    else if(!strcmp(argv[i],"-A")) A=atol(argv[++i]);
    else if(!strcmp(argv[i],"-K")) doK=1; else if(!strcmp(argv[i],"-TRI")) doTRI=1; else if(!strcmp(argv[i],"-trif")) trif=atoi(argv[++i]); else if(!strcmp(argv[i],"-KF")) doK=2; else if(!strcmp(argv[i],"-q0n")) q0n=atoi(argv[++i]); else if(!strcmp(argv[i],"-q1n")) q1n=atoi(argv[++i]);
  }
  st=seed*0x1234567ULL+99; binit();
  if(getenv("AXPY_TEST")){ F a[37],b[37],c[37]; long bad=0; for(int rep=0;rep<200000;rep++){ F f=frnd(); for(int i=0;i<37;i++){a[i]=mk(r64(),r64()); b[i]=mk(r64(),r64()); c[i]=add(b[i],mul(f,a[i]));} axpy(b,a,f,37); for(int i=0;i<37;i++) if(b[i].l!=c[i].l||b[i].h!=c[i].h) bad++; } printf("axpy self-test: %ld mismatches in 7,400,000 products\n",bad); bad=0; for(int rep=0;rep<200000;rep++){ F r=mk(0,0); for(int i=0;i<37;i++){a[i]=mk(r64(),r64()); b[i]=mk(r64(),r64()); r=add(r,mul(a[i],b[i]));} F d=dotf(a,b,37); if(d.l!=r.l||d.h!=r.h) bad++; } printf("dot self-test: %ld mismatches in 200,000 dot products of length 37\n",bad); return 0; }
  start_=N-(int)A; fb=start_-start_%FL;
  for(int i=0;i<N;i++){ padof[i]=-1; sc[i]=mk(0,0); }
  { int av[PADS]; for(int lane=0;lane<FL;lane++){ int na=0; for(int i=MIXLO;i<PADS;i++) if(i%FL!=lane) av[na++]=i; int i=0;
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
      for(int s=0;s<ns;s++){ F gs=frnd(); for(size_t i=0;i<half;i++) W[i]=add(W[i],mul(gs,dw[s][i])); } }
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
  // ---- probe rows: forced ones first (dropped if opened), then random unopened ones
  { int n=0; for(int i=0;i<nfx0;i++){ int d=0; for(int q=0;q<q0n;q++) if(P0[q]==X0[i]) d=1; if(!d) X0[n++]=X0[i]; }
    while(n<nx0){ int x=(int)(r64()&131071); int d=0; for(int q=0;q<q0n;q++) if(P0[q]==x) d=1; for(int i=0;i<n;i++) if(X0[i]==x) d=1; if(!d) X0[n++]=x; } nx0=n;
    n=0; for(int i=0;i<nfx1;i++){ int d=0; for(int q=0;q<q1n;q++) if(P1[q]==X1[i]) d=1; if(!d) X1[n++]=X1[i]; }
    while(n<nx1){ int x=(int)(r64()&65535); int d=0; for(int q=0;q<q1n;q++) if(P1[q]==x) d=1; for(int i=0;i<n;i++) if(X1[i]==x) d=1; if(!d) X1[n++]=x; } nx1=n; }
  int npr=nx0+nx1; int pstart[130], plen[130], pid[130], plev[130];
  for(int i=0;i<nx0;i++){ F al=mk((uint64_t)X0[i],0); bat(11,al,bq); pstart[i]=nr; plen[i]=16; pid[i]=X0[i]; plev[i]=0;
    for(int l=0;l<16;l++){ memset(tmp,0,N*sizeof(F)); for(int a=0;a<2048;a++) tmp[16*a+l]=bq[a]; addrow(tmp,0,2,l);} }
  for(int i=0;i<nx1;i++){ F be=mk((uint64_t)X1[i],0); bat(8,be,bq); int u=nx0+i; pstart[u]=nr; plen[u]=8; pid[u]=X1[i]; plev[u]=1;
    for(int l=0;l<8;l++){ memset(tmp,0,2048*sizeof(F)); for(int k=0;k<256;k++) tmp[8*k+l]=bq[k]; addrow(tmp,4,3,l);} }
  int PB=PADS/FL, ZB=fb/FL-PB, NZB=256-ZB;   // pad blocks, zero blocks, nonzero blocks
  printf("seed=%llu PADS=%d q=%s gamma0=%s A=%ld start=%d first_block=%d pad_blocks=%d zero_blocks=%d mixed_blocks=%d rows(view, 8 lanes)=%d probes %d+%d\n",
    (unsigned long long)seed,PADS,qzero?"0":"rnd",g0z?"0":"rnd",A,start_,fb,PB,ZB,(N-fb)/FL,nview,nx0,nx1);
  printf(" P0:"); for(int i=0;i<q0n;i++) printf(" %d",P0[i]); printf("\n P1:"); for(int i=0;i<q1n;i++) printf(" %d",P1[i]); printf("\n");
  // ---- dead words of this pad selection: mixed words all of whose 16 pads lie in the reserve
  { char r992[PADS], r662[PADS]; memset(r992,0,PADS); memset(r662,0,PADS); for(int p=0;p<992;p++) r992[p]=1;
    for(int a=0;a<37;a++) for(int l=0;l<16;l++) r662[16*a+l]=1; for(int a=37;a<51;a++){ r662[16*a]=r662[16*a+1]=r662[16*a+2]=r662[16*a+4]=r662[16*a+8]=1; }
    int d992=0,d662=0,mn992=16,mn662=16; for(int a=fb/16;a<2048;a++){ int c1=0,c2=0; for(int l=0;l<16;l++){ c1+=!r992[padof[16*a+l]]; c2+=!r662[padof[16*a+l]]; } d992+=(c1==0); d662+=(c2==0); if(c1<mn992) mn992=c1; if(c2<mn662) mn662=c2; }
    printf(" PI: dead words (all 16 pads reserved): reserve 992 -> %d, reserve 662 -> %d ; least number of spendable pads of a mixed word: %d / %d\n",d992,d662,mn992,mn662); }
  // ---- row order: nc | coef | probes
  int *ord=malloc(nr*sizeof(int)); int m=0; for(int i=0;i<nview;i++) if(tag[i]!=4) ord[m++]=i; int nnc=m; for(int i=0;i<nview;i++) if(tag[i]==4) ord[m++]=i; int nco=m-nnc;
  int *pos_in=malloc(nr*sizeof(int)); for(int i=nview;i<nr;i++){ pos_in[i]=m; ord[m++]=i; }
  F *PM=malloc((size_t)nr*PADS*sizeof(F));
  #pragma omp parallel for
  for(int i=0;i<nr;i++){ F *row=R+(size_t)ord[i]*N, *pm=PM+(size_t)i*PADS; memcpy(pm,row,PADS*sizeof(F));
    for(int pos=fb;pos<N;pos++) if(!isz(row[pos])) pm[padof[pos]]=add(pm[padof[pos]],mul(sc[pos],row[pos])); }
  int *dpad=malloc(npr*sizeof(int)), *dmsg=malloc(npr*sizeof(int)), *dU=malloc(npr*sizeof(int)), *dnc=malloc(npr*sizeof(int)), *dS=malloc(npr*sizeof(int)), *dS1=malloc(npr*sizeof(int));
  int rA,rB; int *d1=malloc(npr*sizeof(int));
  // PAD
  { F *T=malloc((size_t)nr*PADS*sizeof(F)); memcpy(T,PM,(size_t)nr*PADS*sizeof(F));
    ech(T,nr,PADS,nnc,nco,npr,pstart,plen,pos_in,&rA,&rB,d1,dpad);
    printf(" PAD (%d pads, through pi and scales): rank(nc)=%d  +coef=%d  rank(view)=%d\n",PADS,rA,rB,rA+rB); free(T); }
  int apad=rA+rB, bmsg=-1;
  if(domsg){ size_t nc=PADS+A; F *M=malloc((size_t)nr*nc*sizeof(F));
    for(int i=0;i<nr;i++){ memcpy(M+(size_t)i*nc,PM+(size_t)i*PADS,PADS*sizeof(F)); memcpy(M+(size_t)i*nc+PADS,R+(size_t)ord[i]*N+start_,A*sizeof(F)); }
    ech(M,nr,nc,nnc,nco,npr,pstart,plen,pos_in,&rA,&rB,d1,dmsg); bmsg=rA+rB;
    printf(" MSG (pads|data, %zu columns): rank(view)=%d   b-a=%d\n",nc,bmsg,bmsg-apad); free(M); }
  int rUnc=-1,rUco=-1;
  if(doU){ size_t ncol=0; int *cols=malloc(N*sizeof(int)); for(int j=0;j<PADS;j++) cols[ncol++]=j; for(int j=fb;j<N;j++) cols[ncol++]=j;
    F *M=malloc((size_t)nr*ncol*sizeof(F));
    #pragma omp parallel for
    for(int i=0;i<nr;i++) for(size_t c=0;c<ncol;c++) M[(size_t)i*ncol+c]=R[(size_t)ord[i]*N+cols[c]];
    ech(M,nr,ncol,nnc,nco,npr,pstart,plen,pos_in,&rUnc,&rUco,dnc,dU);
    printf(" UCOORD (all %zu coordinates of U): rank_U(nc)=%d (of %d rows; %d identities)  coef mod nc=%d  dim_U(view)=%d\n",ncol,rUnc,nnc,nnc-rUnc,rUco,rUnc+rUco); free(M); free(cols); }
  // ---- D1 slice points: view + first level-0 probe + first level-1 probe
  int NK1=PB+(108-(PB<28?PB:28)); if(nk!=120) NK1=nk;
  { for(int i=0;i<nx0&&i<1;i++) d1add(mk((uint64_t)X0[i],0),3); for(int i=0;i<nx1&&i<1;i++) d1add(mk((uint64_t)X1[i],0),0);
    F *b13=malloc(8192*sizeof(F)); F *M=malloc((size_t)nd1*256*sizeof(F)), *M2=malloc((size_t)nd1*256*sizeof(F));
    for(int i=0;i<nd1;i++){ bat(13,d1pt[i],b13); int c=0; for(int k=0;k<256;k++){ if(k>=PB&&k<fb/FL) continue; M[i*NZB+c]=b13[k<<d1c[i]]; c++; } }
    int nu=0; for(int i=0;i<nd1;i++) if(d1c[i]==0){ for(int c=0;c<PB;c++) M2[nu*PB+c]=M[i*NZB+c]; nu++; }
    int ru=rank(M2,nu,PB,NULL);
    for(int i=0;i<nd1;i++) for(int c=0;c<PB;c++) M2[i*PB+c]=M[i*NZB+c]; int rp=rank(M2,nd1,PB,NULL);
    for(int i=0;i<nd1;i++) for(int c=0;c<NK1;c++) M2[i*NK1+c]=M[i*NZB+c]; int rk1=rank(M2,nd1,NK1,NULL);
    int rall=rank(M,nd1,NZB,NULL);
    printf(" D1: %d slice points (%d untwisted); rank on %d nonzero blocks=%d; untwisted on the %d pad blocks=%d; all on pad blocks=%d; on K1 (first %d nonzero blocks)=%d [(b) %s]\n",nd1,nu,NZB,rall,PB,ru,rp,NK1,rk1,rk1==rall?"ok":"FAILS"); }
  // D: lane slices on prefix (view points + first level-0 probe)
  { if(nx0>0) pu[npts_u++]=mk((uint64_t)X0[0],0);
    int n=npts_u+npts_t1+npts_t2; F *M=malloc((size_t)n*64*sizeof(F)); F *b8=malloc(256*sizeof(F)); int r=0;
    for(int i=0;i<npts_u;i++,r++){ bat(8,pu[i],b8); for(int aa=0;aa<64;aa++) M[r*64+aa]=b8[aa]; }
    for(int i=0;i<npts_t1;i++,r++){ bat(8,pt1[i],b8); for(int aa=0;aa<64;aa++) M[r*64+aa]=b8[2*aa]; }
    for(int i=0;i<npts_t2;i++,r++){ bat(8,pt2[i],b8); for(int aa=0;aa<64;aa++) M[r*64+aa]=b8[4*aa]; }
    F *M2=malloc((size_t)n*n*sizeof(F)); for(int i=0;i<n;i++) for(int j=0;j<n;j++) M2[i*n+j]=M[i*64+j];
    printf(" D: %d slice points; rank on prefix a<%d = %d\n",n,n,rank(M2,n,n,NULL)); }
  if(dosig){ // Sigma* of Theorem F (res=0: 62 full words) and of Theorem F' (res=1: 37 full words + 14 words x lanes {0,1,2,4,8})
    for(int res=0;res<2;res++){ char *insig=calloc(N,1); int w0= res?51:62;
      if(!res){ for(int aa=0;aa<62;aa++) for(int l=0;l<16;l++) insig[16*aa+l]=1; }
      else { for(int aa=0;aa<37;aa++) for(int l=0;l<16;l++) insig[16*aa+l]=1; int rl[5]={0,1,2,4,8}; for(int aa=37;aa<51;aa++) for(int t=0;t<5;t++) insig[16*aa+rl[t]]=1; }
      int cnt=0; for(int k=0;k<256;k++){ if(k>=PB&&k<fb/FL) continue; int inK=(cnt<NK1); cnt++;
        if(inK){ for(int lp=0;lp<8;lp++){ int aa=8*k+lp; if(aa<w0) continue; insig[16*aa+(int)(r64()&15)]=1; } }
        else { int lp=(int)(r64()&7); insig[16*(8*k+lp)+(int)(r64()&15)]=1; } }
      size_t ncol=0; int *cols=malloc(N*sizeof(int)); for(int j=0;j<N;j++) if(insig[j]) cols[ncol++]=j;
      F *M=malloc((size_t)nr*ncol*sizeof(F)); for(int i=0;i<nr;i++) for(size_t c=0;c<ncol;c++) M[(size_t)i*ncol+c]=R[(size_t)ord[i]*N+cols[c]];
      ech(M,nr,ncol,nnc,nco,npr,pstart,plen,pos_in,&rA,&rB,d1,res?dS1:dS);
      printf(" SIGMA%s (|Sigma*|=%zu; K1 = first %d nonzero blocks): rank(view)=%d", res?"' (662 reserved)":" (992 reserved)",ncol,NK1,rA+rB);
      if(doU){ printf("  [rank_U=%d: %s]",rUnc+rUco,(rA+rB==rUnc+rUco)?"EQUAL":"DIFFERENT"); int bad=0,chk=0; for(int u=0;u<npr;u++){ if(res&&plev[u]==0) continue; chk++; if((res?dS1:dS)[u]!=dU[u]) bad++; }
        printf("  probes with d_Sigma != d_U: %d of %d%s",bad,chk,res?" (level-1 probes only)":""); }
      printf("\n"); free(M); free(cols); free(insig); } }
  for(int u=0;u<npr;u++){ printf(" ROW L%d x=%d: d_pad=%d",plev[u],pid[u],dpad[u]);
    if(domsg){ const char *cls = dpad[u]>0 ? "H" : (dmsg[u]==0 ? "S" : "B"); printf(" msg_excess=%d class=%s",dmsg[u],cls); }
    if(doU){ printf(" d_nc=%d d_U=%d (K_x)=%d%s",dnc[u],dU[u],rUco+dU[u]-dnc[u], dpad[u]==dU[u]?"":"  [d_pad != d_U]"); }
    printf("\n"); }
  return 0; }
