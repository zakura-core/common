// rs-special: own model of the BEEP opening view (compact mask, PAD_WORDS = 3072) for the kernel
// classification on the message space.  Rows are built from crates/hinoki/src/pcs/beep/mod.rs
// (prove_or_verify) and commitment.rs (NovelBasis) as read; q = 0 (weights start at 0).
//
//   km selftest
//   km inv  <geom> <fam> <seed> <count> [verbose]     positional invariants r1, rx for many position sets
//   km full <geom> <fam> <seed> <count> [padexact]    full row model: rank_U(nc) (sketch), rank(nc G), rank(V_0 G)
//   km consts                                          constants of the two towers at the bottom
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
#include "gfs.h"

#define MAXLOG 20
#define PADS 3072
static gf NORM[MAXLOG], INV[MAXLOG];
static void basis_init(void){
  for(int i=0;i<MAXLOG;i++){ gf v=gmk((u64)1<<i,0); for(int j=0;j<i;j++) v=gmul(v,gadd(v,NORM[j])); NORM[i]=v; INV[i]=ginv(v); } }
// S[i] = S_i(pt), i < L  (NovelBasis::scaled_at)
static void subs(gf pt, gf*S, int L){ gf v=pt; for(int i=0;i<L;i++){ S[i]=gmul(v,INV[i]); v=gmul(v,gadd(v,NORM[i])); } }
// out[j] = X_{j << shift}(pt) for j < 2^logn, given S
static void xtab(const gf*S,int shift,int logn,gf*out){ out[0]=gone(); for(int b=0;b<logn;b++){ int h=1<<b; for(int j=0;j<h;j++) out[j+h]=gmul(out[j],S[b+shift]); } }
static gf frombits(u64 p){ return gmk(p,0); }

typedef struct{ const char*name; int n; long A; int Q0,Q1; int lr0,lr1; int s[7]; } gspec;
static gspec GS[]={
 {"ks13",13,3692,58,33,13,13,{5,5,5,5,5,5,5}},
 {"js2",16,30916,38,28,18,17,{6,6,6,5,5,5,5}},
 {"orc",16,34525,38,28,18,17,{6,6,6,5,5,5,5}},
 {"sap",16,51931,38,28,18,17,{6,6,6,5,5,5,5}},
 {"pay1",16,62280,38,28,18,17,{6,6,6,5,5,5,5}},
 {"k69",17,69332,38,28,19,18,{6,6,6,6,6,5,5}},
 {"p100",17,100656,38,28,19,18,{6,6,6,6,6,5,5}},
 {"ksv",17,114581,38,28,19,18,{6,6,6,6,6,5,5}},
 // F^N variants (no zero region is modelled by data = N - 3072: kb = 24)
 {"full13",13,8192-3072,58,33,13,13,{5,5,5,5,5,5,5}},
 {"full16",16,65536-3072,38,28,18,17,{6,6,6,5,5,5,5}},
 {"full17",17,131072-3072,38,28,19,18,{6,6,6,6,6,5,5}},
};
typedef struct{ gspec sp; long N; int nb,kappa; long start,fb; int kb,nub; int *ub2k,*k2ub; long R0,R1; int Q0,Q1; long nU; } geom;
static int geom_init(geom*g,const char*name){
  int found=0; for(unsigned i=0;i<sizeof(GS)/sizeof(GS[0]);i++) if(!strcmp(GS[i].name,name)){ g->sp=GS[i]; found=1; }
  if(!found) return 0;
  g->N=1L<<g->sp.n; g->nb=g->N/128; g->kappa=g->sp.n-7; g->start=g->N-g->sp.A; g->fb=g->start-g->start%128; g->kb=g->fb/128;
  g->nub=24+g->nb-g->kb; g->ub2k=malloc(sizeof(int)*g->nub); g->k2ub=malloc(sizeof(int)*g->nb);
  for(int k=0;k<g->nb;k++) g->k2ub[k]=-1;
  for(int u=0;u<24;u++){ g->ub2k[u]=u; g->k2ub[u]=u; }
  for(int k=g->kb;k<g->nb;k++){ int u=24+k-g->kb; g->ub2k[u]=k; g->k2ub[k]=u; }
  g->R0=1L<<g->sp.lr0; g->R1=1L<<g->sp.lr1; g->Q0=g->sp.Q0; g->Q1=g->sp.Q1; g->nU=(long)g->nub*128;
  return 1; }

// ---------------------------------------------------------------- elimination
// Online elimination of the rows of M (n x c, row-major) in row order. Returns the rank; prow/pcol list the pivots
// (pivot rows normalised to pivot entry 1, zero in the pivot columns of earlier pivots and left of their own pivot).
// rank_at (optional): rank after each row.
typedef struct{ __m128i lo,hi; } g2;
static inline void mulacc(g2*acc,gf a,gf b){
  __m128i p00=_mm_clmulepi64_si128(a,b,0x00), p11=_mm_clmulepi64_si128(a,b,0x11);
  __m128i mid=_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x10),_mm_clmulepi64_si128(a,b,0x01));
  acc->lo=_mm_xor_si128(acc->lo,_mm_xor_si128(p00,_mm_slli_si128(mid,8)));
  acc->hi=_mm_xor_si128(acc->hi,_mm_xor_si128(p11,_mm_srli_si128(mid,8))); }
static inline gf red2(g2 v){ const __m128i R=_mm_set_epi64x(0,0x87);
  __m128i t=_mm_clmulepi64_si128(v.hi,R,0x01); __m128i lo=_mm_xor_si128(v.lo,_mm_slli_si128(t,8)); __m128i hi=_mm_xor_si128(v.hi,_mm_srli_si128(t,8));
  return _mm_xor_si128(lo,_mm_clmulepi64_si128(hi,R,0x00)); }
#include <immintrin.h>
static void row_mulacc(__m128i*lo,__m128i*hi,const gf*pr,gf f,int from,int c){
  int j=from;
#if defined(__VPCLMULQDQ__) && defined(__AVX512BW__)
  __m512i F=_mm512_broadcast_i32x4(f);
  for(;j+4<=c;j+=4){ __m512i b=_mm512_loadu_si512((const void*)(pr+j));
    __m512i p00=_mm512_clmulepi64_epi128(F,b,0x00), p11=_mm512_clmulepi64_epi128(F,b,0x11);
    __m512i mid=_mm512_xor_si512(_mm512_clmulepi64_epi128(F,b,0x10),_mm512_clmulepi64_epi128(F,b,0x01));
    __m512i L=_mm512_loadu_si512((const void*)(lo+j)), H=_mm512_loadu_si512((const void*)(hi+j));
    L=_mm512_xor_si512(L,_mm512_xor_si512(p00,_mm512_bslli_epi128(mid,8)));
    H=_mm512_xor_si512(H,_mm512_xor_si512(p11,_mm512_bsrli_epi128(mid,8)));
    _mm512_storeu_si512((void*)(lo+j),L); _mm512_storeu_si512((void*)(hi+j),H); }
#endif
  for(;j<c;j++){ g2 a; a.lo=lo[j]; a.hi=hi[j]; mulacc(&a,f,pr[j]); lo[j]=a.lo; hi[j]=a.hi; } }
static int eliminate(gf*M,int n,int c,int*prow,int*pcol,int*rank_at){
  int r=0; __m128i*lo=malloc(sizeof(__m128i)*(c+8)),*hi=malloc(sizeof(__m128i)*(c+8));
  for(int i=0;i<n;i++){
    gf*row=M+(long)i*c; int any=0;
    for(int j=0;j<c;j++){ lo[j]=row[j]; hi[j]=_mm_setzero_si128(); if(!giszero(row[j])) any=1; }
    if(any){
      for(int t=0;t<r;t++){ g2 a; a.lo=lo[pcol[t]]; a.hi=hi[pcol[t]]; gf f=red2(a); if(giszero(f)) continue; row_mulacc(lo,hi,M+(long)prow[t]*c,f,pcol[t],c); }
      for(int j=0;j<c;j++){ g2 a; a.lo=lo[j]; a.hi=hi[j]; row[j]=red2(a); }
      int p=-1; for(int j=0;j<c;j++) if(!giszero(row[j])){ p=j; break; }
      if(p>=0){ gf iv=ginv(row[p]); for(int j=p;j<c;j++) row[j]=gmul(row[j],iv); prow[r]=i; pcol[r]=p; r++; }
    }
    if(rank_at) rank_at[i]=r;
  }
  free(lo); free(hi); return r; }
static void reduce_vec(gf*v,const gf*M,int c,const int*prow,const int*pcol,int r){
  for(int t=0;t<r;t++){ gf f=v[pcol[t]]; if(giszero(f)) continue; const gf*pr=M+(long)prow[t]*c; for(int j=pcol[t];j<c;j++) v[j]=gadd(v[j],gmul(f,pr[j])); } }

// ---------------------------------------------------------------- positions
static int has(const long*P,int cnt,long v){ for(int i=0;i<cnt;i++) if(P[i]==v) return 1; return 0; }
static void addp(long*P,int*cnt,int max,long v,long R){ if(*cnt<max && v>=0 && v<R && !has(P,*cnt,v)) P[(*cnt)++]=v; }
static int clog2(long x){ int l=0; while((1L<<l)<x) l++; return l; }
static void genpos(const geom*g,int fam,rng_t*r,long*P0,long*P1){
  int c0=0,c1=0; int Q0=g->Q0,Q1=g->Q1; long R0=g->R0,R1=g->R1;
  switch(fam){
   case 0: break;
   case 1: addp(P0,&c0,Q0,rng_below(r,8),R0); addp(P1,&c1,Q1,0,R1); break;
   case 2: addp(P0,&c0,Q0,8+rng_below(r,8),R0); addp(P1,&c1,Q1,1,R1); break;
   case 3: { int t=1+rng_below(r,3); for(int i=0;i<t;i++) addp(P0,&c0,Q0,rng_below(r,8),R0);
             int u=rng_below(r,3); for(int i=0;i<u;i++) addp(P0,&c0,Q0,8+rng_below(r,8),R0);
             addp(P1,&c1,Q1,0,R1); if(rng_below(r,2)) addp(P1,&c1,Q1,1,R1); } break;
   case 4: for(int i=0;i<Q0;i++) if(rng_below(r,2)){ int j=rng_below(r,g->sp.lr0+1); addp(P0,&c0,Q0,rng_below(r,1L<<j),R0); }
           for(int i=0;i<Q1;i++) if(rng_below(r,2)){ int j=rng_below(r,g->sp.lr1+1); addp(P1,&c1,Q1,rng_below(r,1L<<j),R1); } break;
   case 5: { int j0=clog2(Q0)+rng_below(r,5), j1=clog2(Q1)+rng_below(r,5); if(j0>g->sp.lr0) j0=g->sp.lr0; if(j1>g->sp.lr1) j1=g->sp.lr1;
             while(c0<Q0) addp(P0,&c0,Q0,rng_below(r,1L<<j0),R0); while(c1<Q1) addp(P1,&c1,Q1,rng_below(r,1L<<j1),R1); } break;
   case 6: { int t=1+rng_below(r,4); for(int i=0;i<t;i++){ long b=8*rng_below(r,R0/8); for(int j=0;j<8;j++) addp(P0,&c0,Q0,b+j,R0); } } break;
   case 7: for(int i=0;i<Q0;i++) addp(P0,&c0,Q0,i,R0); for(int i=0;i<Q1;i++) addp(P1,&c1,Q1,i,R1); break;
   case 17: for(int i=0;i<Q0;i++) addp(P0,&c0,Q0,i,R0); break;
   case 18: for(int i=0;i<Q1;i++) addp(P1,&c1,Q1,i,R1); break;
   case 8: { int t=1+rng_below(r,12); for(int i=0;i<t;i++) addp(P0,&c0,Q0,rng_below(r,128),R0);
             int u=1+rng_below(r,8); for(int i=0;i<u;i++) addp(P1,&c1,Q1,rng_below(r,16),R1); } break;
   case 9: { int t=1+rng_below(r,Q0); for(int i=0;i<t;i++) addp(P0,&c0,Q0,rng_below(r,8L*g->nb),R0);
             int u=1+rng_below(r,Q1); for(int i=0;i<u;i++) addp(P1,&c1,Q1,rng_below(r,g->nb),R1); } break;
   case 10: for(int i=0;i<Q0;i++) addp(P0,&c0,Q0,8L*i,R0); for(int i=0;i<Q1;i++) addp(P1,&c1,Q1,i,R1); break;
   case 11: { long base=32*rng_below(r,R0/8/32); for(int i=0;i<32;i++) addp(P0,&c0,Q0,8*(base+i)+rng_below(r,8),R0);
              for(int i=0;i<16;i++) addp(P1,&c1,Q1,i,R1); } break;
   case 12: addp(P0,&c0,Q0,16+rng_below(r,8),R0); addp(P0,&c0,Q0,24+rng_below(r,8),R0);
            if(rng_below(r,4)) addp(P1,&c1,Q1,2,R1); if(rng_below(r,4)) addp(P1,&c1,Q1,3,R1); break;
   case 13: while(c0<Q0) addp(P0,&c0,Q0,rng_below(r,128),R0); { int u=Q1<16?Q1:16; while(c1<u) addp(P1,&c1,Q1,rng_below(r,16),R1); } break;
   case 14: // seven positions of several octets, low classes; level 1 low
            { int t=1+rng_below(r,5); for(int i=0;i<t;i++){ long b=8*rng_below(r,32); int k=1+rng_below(r,8); for(int j=0;j<k;j++) addp(P0,&c0,Q0,b+j,R0); }
              int u=rng_below(r,6); for(int i=0;i<u;i++) addp(P1,&c1,Q1,rng_below(r,32),R1); } break;
   case 15: // all level-1 positions below nb (length <= kappa), level 0 honest
            while(c1<Q1) addp(P1,&c1,Q1,rng_below(r,g->nb),R1); break;
   case 16: // all level-0 classes below nb, level 1 honest
            while(c0<Q0) addp(P0,&c0,Q0,rng_below(r,8L*g->nb),R0); break;
   default: break;
  }
  while(c0<Q0) addp(P0,&c0,Q0,rng_below(r,R0),R0);
  while(c1<Q1) addp(P1,&c1,Q1,rng_below(r,R1),R1);
}

// ---------------------------------------------------------------- positional invariants
typedef struct{ int r1,rx,pred_rx,nlow0,nlow1,dec_rx,dec_r1; } inv_t;
// rank r1 of the level-1 block slices and Khatri-Rao rank rx of the level-0 folded rows modulo F^8 (x) L1 + e1 (x) F^K,
// on the block list blk[0..nub) (block indices < 2^kappa), for n0 level-0 and n1 level-1 positions
static void inv_core(int kappa,int nub,const int*blk,const long*P0,int Q0,const long*P1,int Q1,const gf*e1,int*r1o,int*rxo){
  int nb=1<<kappa; gf S[MAXLOG]; gf*tab=malloc(sizeof(gf)*nb);
  gf*L=malloc(sizeof(gf)*(long)(Q1+1)*nub); int*pr=malloc(sizeof(int)*(Q0+Q1+1)),*pc=malloc(sizeof(int)*(Q0+Q1+1));
  for(int i=0;i<Q1;i++){ subs(frombits(P1[i]),S,kappa); xtab(S,0,kappa,tab); for(int u=0;u<nub;u++) L[(long)i*nub+u]=tab[blk[u]]; }
  int r1=eliminate(L,Q1,nub,pr,pc,NULL);
  gf*W=malloc(sizeof(gf)*(long)(Q0+1)*nub), *W2=malloc(sizeof(gf)*(long)(Q0+1)*nub); gf xb[64][7];
  gf e0i=ginv(e1[0]);
  for(int i=0;i<Q0;i++){ subs(frombits(P0[i]),S,kappa+3); xtab(S,3,kappa,tab);
    gf*w=W+(long)i*nub; for(int u=0;u<nub;u++) w[u]=tab[blk[u]]; reduce_vec(w,L,nub,pr,pc,r1);
    gf x[8]; xtab(S,0,3,x); for(int j=1;j<8;j++) xb[i][j-1]=gadd(x[j],gmul(gmul(e1[j],e0i),x[0])); }
  memcpy(W2,W,sizeof(gf)*(long)Q0*nub);
  int*pr2=malloc(sizeof(int)*(Q0+1)),*pc2=malloc(sizeof(int)*(Q0+1));
  int rw=eliminate(W2,Q0,nub,pr2,pc2,NULL);           // pivot columns of span{w_p}: restriction to them is injective on the span
  int kc=7*rw; gf*KR=malloc(sizeof(gf)*(long)(Q0+1)*(kc>0?kc:1));
  for(int i=0;i<Q0;i++) for(int j=0;j<7;j++) for(int t=0;t<rw;t++) KR[(long)i*kc+j*rw+t]=gmul(xb[i][j],W[(long)i*nub+pc2[t]]);
  int rx=0; if(kc>0) rx=eliminate(KR,Q0,kc,pr2,pc2,NULL);
  *r1o=r1; *rxo=rx;
  free(tab); free(L); free(pr); free(pc); free(W); free(W2); free(pr2); free(pc2); free(KR); }
// e1: the 8 entries of eps_4 (x) eps_5 (x) eps_6 (must have e1[0] != 0)
static void invariants(const geom*g,const long*P0,const long*P1,const gf*e1,inv_t*o){
  int Q0=g->Q0,Q1=g->Q1,nb=g->nb;
  inv_core(g->kappa,g->nub,g->ub2k,P0,Q0,P1,Q1,e1,&o->r1,&o->rx);
  // simple prediction: classes not swallowed by a bottom coincidence contribute min(n_c,7)
  int in0=has(P1,Q1,0), in1=has(P1,Q1,1); int pred=0; int nl0=0,nl1=0;
  for(int i=0;i<Q0;i++){ long c=P0[i]>>3; int first=1; for(int j=0;j<i;j++) if((P0[j]>>3)==c) first=0; if(!first) continue;
    int nc=0; for(int j=0;j<Q0;j++) if((P0[j]>>3)==c) nc++;
    if((c==0&&in0)||(c==1&&in1)) continue; pred+=nc<7?nc:7; }
  for(int i=0;i<Q0;i++) if((P0[i]>>3)<nb) nl0++;
  for(int i=0;i<Q1;i++) if(P1[i]<nb) nl1++;
  o->pred_rx=pred; o->nlow0=nl0; o->nlow1=nl1;
  // decoupled prediction: the tiny positions (classes < 16, level-1 positions < 16) on the blocks [0,16); every other class min(n_c,7)
  long T0[64],T1[64]; int n0=0,n1=0; int blk16[16]; for(int i=0;i<16;i++) blk16[i]=i;
  for(int i=0;i<Q0;i++) if((P0[i]>>3)<16) T0[n0++]=P0[i];
  for(int i=0;i<Q1;i++) if(P1[i]<16) T1[n1++]=P1[i];
  int tr1=0,trx=0; if(n0>0||n1>0) inv_core(4,16,blk16,T0,n0,T1,n1,e1,&tr1,&trx);
  int big=0;
  for(int i=0;i<Q0;i++){ long c=P0[i]>>3; if(c<16) continue; int first=1; for(int j=0;j<i;j++) if((P0[j]>>3)==c) first=0; if(!first) continue;
    int nc=0; for(int j=0;j<Q0;j++) if((P0[j]>>3)==c) nc++; big+=nc<7?nc:7; }
  o->dec_rx=trx+big; o->dec_r1=tr1+(Q1-n1); }

static void rand_eps(rng_t*r,gf eps[7][2],gf*x){ for(int gi=0;gi<7;gi++){ gf v; do v=rng_gf(r); while(giszero(v)||gequal(v,gone())); x[gi]=v; eps[gi][0]=gadd(gone(),v); eps[gi][1]=v; } }
static void mk_e(gf eps[7][2],gf*e0,gf*e1){
  for(int l=0;l<16;l++){ gf v=gone(); for(int b=0;b<4;b++) v=gmul(v,eps[b][(l>>b)&1]); e0[l]=v; }
  for(int l=0;l<8;l++){ gf v=gone(); for(int b=0;b<3;b++) v=gmul(v,eps[4+b][(l>>b)&1]); e1[l]=v; } }

static int cmpl(const void*a,const void*b){ long x=*(const long*)a,y=*(const long*)b; return x<y?-1:x>y; }
static void print_low(const geom*g,const long*P0,const long*P1){
  long a[64],b[64]; memcpy(a,P0,sizeof(long)*g->Q0); memcpy(b,P1,sizeof(long)*g->Q1); qsort(a,g->Q0,sizeof(long),cmpl); qsort(b,g->Q1,sizeof(long),cmpl);
  printf("   L0 low:"); for(int i=0;i<g->Q0;i++) if(a[i]<8L*g->nb) printf(" %ld",a[i]); printf(" | L1 low:"); for(int i=0;i<g->Q1;i++) if(b[i]<g->nb) printf(" %ld",b[i]); printf("\n"); }

static int mode_inv(const geom*g,int fam,u64 seed,long count,int verbose){
  rng_t r; rng_seed(&r,seed*1000003ULL+fam*7919ULL+17);
  long hist[8][8]; memset(hist,0,sizeof hist); long nexc=0,ngen=0,npred=0,ndec=0,ndexc=0; long P0[64],P1[64];
  for(long it=0;it<count;it++){
    genpos(g,fam,&r,P0,P1); gf eps[7][2],x[7],e0[16],e1[8]; rand_eps(&r,eps,x); mk_e(eps,e0,e1);
    inv_t o; invariants(g,P0,P1,e1,&o); int d1=g->Q1-o.r1, dx=g->Q0-o.rx, dp=g->Q0-o.pred_rx;
    if(d1==0&&dx==0) ngen++;
    if(o.r1==o.dec_r1&&o.rx==o.dec_rx) ndec++; else { ndexc++; if(ndexc<=25){ printf("DECEXC it=%ld d1=%d dx=%d dec_d1=%d dec_dx=%d\n",it,d1,dx,g->Q1-o.dec_r1,g->Q0-o.dec_rx); print_low(g,P0,P1);} }
    if(d1==0&&dx==dp) npred++; else { nexc++; if((nexc<=40&&verbose>=0)||verbose>0){ printf("EXC it=%ld d1=%d dx=%d pred_dx=%d\n",it,d1,dx,dp); print_low(g,P0,P1);} }
    if(verbose>1) { printf("SET it=%ld d1=%d dx=%d pred_dx=%d low0=%d low1=%d\n",it,d1,dx,dp,o.nlow0,o.nlow1); }
    hist[d1>7?7:d1][dx>7?7:dx]++;
  }
  printf("INV geom=%s fam=%d seed=%llu count=%ld generic(d1=0,dx=0)=%ld simple_prediction_ok=%ld exceptions=%ld decoupled_ok=%ld decoupled_exceptions=%ld\n",g->sp.name,fam,(unsigned long long)seed,count,ngen,npred,nexc,ndec,ndexc);
  for(int a=0;a<8;a++) for(int b=0;b<8;b++) if(hist[a][b]) printf("   d1=%d%s dx=%d%s : %ld\n",a,a==7?"+":"",b,b==7?"+":"",hist[a][b]);
  return 0; }

// ---------------------------------------------------------------- full model
typedef struct{
  const geom*g; int nnc,nall; int cS,cP;           // sketch columns, pad-matrix columns
  gf*MS,*MP; int*bkt; gf*bco; int*pi; gf*sc;       // per U coordinate (>= 1024 for the sketch; >= 3072 for the mixer)
  int*padmap; gf*padco; } model;
static inline void emit(model*m,int row,long c,gf v){
  if(giszero(v)) return;
  if(row<m->nnc){ gf*rs=m->MS+(long)row*m->cS; if(c<1024) rs[c]=gadd(rs[c],v); else { int b=1024+m->bkt[c]; rs[b]=gadd(rs[b],gmul(v,m->bco[c])); } }
  gf*rp=m->MP+(long)row*m->cP; long pad; gf w=v;
  if(c<PADS) pad=c; else { pad=m->pi[c]; w=gmul(v,m->sc[c]); }
  if(m->padco){ int b=m->padmap[pad]; rp[b]=gadd(rp[b],gmul(w,m->padco[pad])); } else rp[pad]=gadd(rp[pad],w); }
// tensor row: weight L[l] * Lp[l'] * B[ub]
static void emit_tensor(model*m,int row,const gf*L,const gf*Lp,const gf*B){
  int nub=m->g->nub;
  for(int u=0;u<nub;u++){ if(giszero(B[u])) continue; for(int lp=0;lp<8;lp++){ if(giszero(Lp[lp])) continue; gf t=gmul(B[u],Lp[lp]);
      for(int l=0;l<16;l++){ if(giszero(L[l])) continue; emit(m,row,(long)u*128+16*lp+l,gmul(t,L[l])); } } } }
// functional u on m_f (per U block: 128>>f entries), pulled back to m_0 with the fold weights eqf (2^f entries)
static void emit_pull(model*m,int row,const gf*u,int f,const gf*eqf){
  int nub=m->g->nub; int len=128>>f;
  for(int b=0;b<nub;b++) for(int j=0;j<128;j++){ gf uv=u[(long)b*len+(j>>f)]; if(giszero(uv)) continue; emit(m,row,(long)b*128+j,gmul(uv,eqf[j&((1<<f)-1)])); } }

static int mode_full(const geom*g,int fam,u64 seed,long count,int padexact){
  rng_t r; rng_seed(&r,seed*1000003ULL+fam*7919ULL+99);
  int nub=g->nub,Q0=g->Q0,Q1=g->Q1,nb=g->nb,n=g->sp.n; const int*s=g->sp.s; long nU=g->nU;
  int sums=0; for(int f=0;f<7;f++) sums+=s[f];
  int nnc=2+2*sums+2+16*Q0+nb+8*Q1, nall=nnc+14;
  model m; m.g=g; m.nnc=nnc; m.nall=nall; m.cS=1024+nnc+192; m.cP=padexact?PADS:(nall+256);
  m.MS=malloc(sizeof(gf)*(long)nnc*m.cS); m.MP=malloc(sizeof(gf)*(long)nall*m.cP);
  m.bkt=malloc(sizeof(int)*nU); m.bco=malloc(sizeof(gf)*nU); m.pi=malloc(sizeof(int)*nU); m.sc=malloc(sizeof(gf)*nU);
  m.padmap=malloc(sizeof(int)*PADS); m.padco=padexact?NULL:malloc(sizeof(gf)*PADS);
  int*prow=malloc(sizeof(int)*nall),*pcol=malloc(sizeof(int)*nall),*rat=malloc(sizeof(int)*nall);
  gf*tab=malloc(sizeof(gf)*(1L<<17)); gf*Bv=malloc(sizeof(gf)*nub);
  gf*w=malloc(sizeof(gf)*nU), *u=malloc(sizeof(gf)*nU); gf*dw=malloc(sizeof(gf)*6*(nU/2));
  long P0[64],P1[64];
  for(long it=0;it<count;it++){
    clock_t t0=clock();
    genpos(g,fam,&r,P0,P1);
    memset(m.MS,0,sizeof(gf)*(long)nnc*m.cS); memset(m.MP,0,sizeof(gf)*(long)nall*m.cP);
    for(long c=1024;c<nU;c++){ m.bkt[c]=rng_below(&r,m.cS-1024); m.bco[c]=rng_gfnz(&r); }
    if(!padexact) for(int p=0;p<PADS;p++){ m.padmap[p]=rng_below(&r,m.cP); m.padco[p]=rng_gfnz(&r); }
    // ideal mixer: per final lane a uniform injection of its mixed positions into the pads not congruent to the lane; uniform nonzero scales
    { int avail[PADS]; int nmix=nb-g->kb;
      for(int lane=0;lane<128;lane++){ int na=0; for(int p=0;p<PADS;p++) if(p%128!=lane) avail[na++]=p;
        for(int i=0;i<nmix;i++){ int j=i+rng_below(&r,na-i); int tmp=avail[i]; avail[i]=avail[j]; avail[j]=tmp;
          long c=(long)(24+i)*128+lane; m.pi[c]=avail[i]; m.sc[c]=rng_gfnz(&r); } } }
    gf eps[7][2],x[7],e0[16],e1[8]; rand_eps(&r,eps,x); mk_e(eps,e0,e1);
    gf eq[8][128]; for(int f=0;f<=7;f++) for(int t=0;t<(1<<f);t++){ gf v=gone(); for(int b=0;b<f;b++) v=gmul(v,eps[b][(t>>b)&1]); eq[f][t]=v; }
    gf S[MAXLOG]; int row=0;
    // weights w_0 on U (q = 0): sum_h gamma_h z_h^l X_a(z_h^16)
    memset(w,0,sizeof(gf)*nU);
    for(int h=0;h<2;h++){ gf z=rng_gf(&r), gam=rng_gf(&r); gf z16=z; for(int i=0;i<4;i++) z16=gmul(z16,z16);
      gf L[16],Lp[8]; L[0]=gone(); for(int l=1;l<16;l++) L[l]=gmul(L[l-1],z);
      subs(z16,S,n-4); xtab(S,0,3,Lp); xtab(S,3,g->kappa,tab); for(int b=0;b<nub;b++) Bv[b]=tab[g->ub2k[b]];
      emit_tensor(&m,row++,L,Lp,Bv);
      for(int b=0;b<nub;b++) for(int lp=0;lp<8;lp++){ gf t=gmul(gmul(Bv[b],Lp[lp]),gam); for(int l=0;l<16;l++){ long c=(long)b*128+16*lp+l; w[c]=gadd(w[c],gmul(t,L[l])); } } }
    int crow=nnc;   // coefficient rows go last
    for(int f=0;f<7;f++){
      int len=128>>f, half=len>>1;   // m_f has len entries per block, pairs half
      // DEEP weight vectors on the pair index
      for(int i=0;i<s[f];i++){ gf z=rng_gf(&r); gf*d=dw+(long)i*(nU/2);
        if(f==0){ gf z8=gmul(z,z); z8=gmul(z8,z8); z8=gmul(z8,z8); subs(z8,S,n-4); gf Lp[8]; xtab(S,0,3,Lp); xtab(S,3,g->kappa,tab);
          gf pw[8]; pw[0]=gone(); for(int c=1;c<8;c++) pw[c]=gmul(pw[c-1],z);
          for(int b=0;b<nub;b++){ gf bv=tab[g->ub2k[b]]; for(int lp=0;lp<8;lp++){ gf t=gmul(bv,Lp[lp]); for(int c=0;c<8;c++) d[(long)b*half+8*lp+c]=gmul(t,pw[c]); } } }
        else { subs(z,S,n-1-f); gf lo[64]; xtab(S,0,6-f,lo); xtab(S,6-f,g->kappa,tab);
          for(int b=0;b<nub;b++){ gf bv=tab[g->ub2k[b]]; for(int rr=0;rr<half;rr++) d[(long)b*half+rr]=gmul(bv,lo[rr]); } }
        for(int par=0;par<2;par++){ for(int b=0;b<nub;b++) for(int t=0;t<len;t++) u[(long)b*len+t]=((t&1)==par)?d[(long)b*half+(t>>1)]:gzero();
          emit_pull(&m,row++,u,f,eq[f]); } }
      // coefficient rows
      for(int b=0;b<nub;b++) for(int t=0;t<len;t++) u[(long)b*len+t]=(t&1)?gzero():w[(long)b*len+t];
      emit_pull(&m,crow++,u,f,eq[f]);
      for(int b=0;b<nub;b++) for(int t=0;t<len;t++) u[(long)b*len+t]=gadd(w[(long)b*len+(t|1)],w[(long)b*len+(t&~1)]);
      emit_pull(&m,crow++,u,f,eq[f]);
      // bind and batch
      gf G=rng_gf(&r); gf gam[6]; for(int i=0;i<s[f];i++) gam[i]=rng_gf(&r);
      for(int b=0;b<nub;b++) for(int rr=0;rr<half;rr++){ gf lo=w[(long)b*len+2*rr], hi=w[(long)b*len+2*rr+1]; gf v=gadd(lo,gmul(x[f],gadd(hi,lo)));
        v=gmul(v,G); for(int i=0;i<s[f];i++) v=gadd(v,gmul(gam[i],dw[(long)i*(nU/2)+(long)b*half+rr])); u[(long)b*half+rr]=v; }
      memcpy(w,u,sizeof(gf)*(long)nub*half);
      if(f==3){ // level-1 pins, opened level-0 rows; weights update (w now on m_4: 8 entries per block)
        gf gp=rng_gf(&r); for(long i=0;i<(long)nub*8;i++) w[i]=gmul(w[i],gp);
        for(int h=0;h<2;h++){ gf z=rng_gf(&r), co=rng_gf(&r); gf Lp[8]; subs(z,S,n-4); xtab(S,0,3,Lp); xtab(S,3,g->kappa,tab); for(int b=0;b<nub;b++) Bv[b]=tab[g->ub2k[b]];
          emit_tensor(&m,row++,e0,Lp,Bv);
          for(int b=0;b<nub;b++) for(int lp=0;lp<8;lp++) w[(long)b*8+lp]=gadd(w[(long)b*8+lp],gmul(co,gmul(Bv[b],Lp[lp]))); }
        for(int i=0;i<Q0;i++){ gf co=rng_gf(&r); gf Lp[8]; subs(frombits(P0[i]),S,n-4); xtab(S,0,3,Lp); xtab(S,3,g->kappa,tab); for(int b=0;b<nub;b++) Bv[b]=tab[g->ub2k[b]];
          for(int l0=0;l0<16;l0++){ gf L[16]; for(int l=0;l<16;l++) L[l]=gzero(); L[l0]=gone(); emit_tensor(&m,row++,L,Lp,Bv); }
          for(int b=0;b<nub;b++) for(int lp=0;lp<8;lp++) w[(long)b*8+lp]=gadd(w[(long)b*8+lp],gmul(co,gmul(Bv[b],Lp[lp]))); }
      }
    }
    // final words (zero-region words are zero rows: they only count in the row total) and opened level-1 rows
    for(int k=0;k<nb;k++){ if(g->k2ub[k]>=0){ for(int b=0;b<nub;b++) Bv[b]=gzero(); Bv[g->k2ub[k]]=gone(); emit_tensor(&m,row,e0,e1,Bv); } row++; }
    for(int i=0;i<Q1;i++){ subs(frombits(P1[i]),S,g->kappa); xtab(S,0,g->kappa,tab); for(int b=0;b<nub;b++) Bv[b]=tab[g->ub2k[b]];
      for(int l0=0;l0<8;l0++){ gf Lp[8]; for(int l=0;l<8;l++) Lp[l]=gzero(); Lp[l0]=gone(); emit_tensor(&m,row++,e0,Lp,Bv); } }
    if(row!=nnc||crow!=nall){ printf("row count mismatch %d %d / %d %d\n",row,nnc,crow,nall); return 1; }
    inv_t o; invariants(g,P0,P1,e1,&o);
    int formula=4+2*(sums-s[6])+s[6]+15*Q0+nub+7*o.r1+o.rx;
    int generic=nnc-(g->kb-24)-Q1-s[6];
    int rU=eliminate(m.MS,nnc,m.cS,prow,pcol,NULL);
    int rP=eliminate(m.MP,nall,m.cP,prow,pcol,rat); int rncG=rat[nnc-1];
    printf("FULL geom=%s fam=%d seed=%llu it=%ld n=%d d1=%d dx=%d pred_dx=%d formula=%d generic=%d rankU_nc=%d rank_ncG=%d rank_V0G=%d  K=%s  O=%s  t=%.1fs\n",
      g->sp.name,fam,(unsigned long long)seed,it,nall,Q1-o.r1,Q0-o.rx,Q0-o.pred_rx,formula,generic,rU,rncG,rP,
      rU==formula?"OK":(rU<formula?"LOW":"VIOLATION"), rP==formula+13?"OK":(rP<formula+13?"LOW":"VIOLATION"),(double)(clock()-t0)/CLOCKS_PER_SEC);
    if(Q1-o.r1||Q0-o.rx) print_low(g,P0,P1);
    fflush(stdout);
  }
  return 0; }


// tower coincidences at length L (1 <= L <= 4): for every proper subset J of the level-1 positions [2^(L-1), 2^L) and every
// level-0 class c of length L: is the block slice of c in the span of the slices of J (on the blocks [0,16))?
static void mode_coinc(void){
  rng_t r; rng_seed(&r,4242); gf eps[7][2],x[7],e0[16],e1[8]; rand_eps(&r,eps,x); mk_e(eps,e0,e1);
  int blk16[16]; for(int i=0;i<16;i++) blk16[i]=i;
  for(int L=1;L<=4;L++){ int m=1<<(L-1); long found=0,tested=0;
    for(int J=0;J<(1<<m);J++){ long P1[16]; int n1=0; for(int i=0;i<m;i++) if((J>>i)&1) P1[n1++]=m+i;
      for(int c=m;c<2*m;c++){ long P0[1]; P0[0]=8L*c+3; int r1,rx; inv_core(4,16,blk16,P0,1,P1,n1,e1,&r1,&rx); tested++;
        if(r1!=n1) printf("L=%d J=%x: level-1 slices dependent (r1=%d of %d)\n",L,J,r1,n1);
        if(rx==0){ found++; if(J!=(1<<m)-1) printf("L=%d: class %d in the span of the level-1 positions J=0x%x (proper subset)\n",L,c,J); } } }
    printf("COINC L=%d: %ld (J,c) pairs tested, %ld with the class slice in span(J); structural (J full) = %d\n",L,tested,found,m); }
  // two-class sums: V'_c + V'_c' in span(J)?  (pairs of classes of the same length, single position each)
  for(int L=2;L<=4;L++){ int m=1<<(L-1); long cnt=0;
    for(int J=0;J<(1<<m)-1;J++){ long P1[16]; int n1=0; for(int i=0;i<m;i++) if((J>>i)&1) P1[n1++]=m+i;
      for(int c=m;c<2*m;c++) for(int d=c+1;d<2*m;d++){ long P0[2]; P0[0]=8L*c+3; P0[1]=8L*d+5; int r1,rx; inv_core(4,16,blk16,P0,2,P1,n1,e1,&r1,&rx);
        if(rx<2){ cnt++; if(cnt<=20) printf("L=%d: classes %d,%d dependent modulo J=0x%x (rx=%d)\n",L,c,d,J,rx); } } }
    printf("COINC2 L=%d: %ld (J proper, pair) with a two-class relation modulo span(J)\n",L,cnt); }
}
static void pg(const char*s,gf a){ u64 A[2]; memcpy(A,&a,16); printf("%s%016llx%016llx\n",s,(unsigned long long)A[1],(unsigned long long)A[0]); }
int main(int argc,char**argv){
  basis_init();
  if(argc>=2&&!strcmp(argv[1],"selftest")){
    rng_t r; rng_seed(&r,1); int bad=0; for(int i=0;i<5000;i++){ gf a=rng_gf(&r),b=rng_gf(&r); if(!gequal(gmul(a,b),gmul_slow(a,b))) bad++; }
    gf a=rng_gfnz(&r); if(!gequal(gmul(a,ginv(a)),gone())) bad++;
    gf xx=gmk(2,0), p=gone(); for(int i=0;i<128;i++) p=gmul(p,xx); if(!gequal(p,gmk(0x87,0))) bad++;
    // S_i(X^i) = 1 and S_i vanishes on span(1..X^(i-1)); S_i(X^j), j > i
    gf S[MAXLOG]; for(int i=0;i<18;i++){ subs(gmk((u64)1<<i,0),S,i+1); if(!gequal(S[i],gone())) bad++; if(i>0){ subs(gmk(((u64)1<<i)-1,0),S,i+1); if(!giszero(S[i])) bad++; } }
    printf("selftest: %d failures\n",bad); return bad; }
  if(argc>=2&&!strcmp(argv[1],"consts")){
    gf S[MAXLOG];
    for(int c=0;c<8;c++){ subs(frombits(8*c),S,8); printf("class %d: y=S_3 ",c); pg("",S[3]); pg("    S_4 ",S[4]); pg("    S_5 ",S[5]); }
    for(int q=0;q<8;q++){ subs(frombits(q),S,8); printf("q %d: S_0 ",q); pg("",S[0]); pg("    S_1 ",S[1]); pg("    S_2 ",S[2]); }
    return 0; }
  if(argc>=2&&!strcmp(argv[1],"coinc")){ mode_coinc(); return 0; }
  if(argc<6){ fprintf(stderr,"usage\n"); return 2; }
  geom g; if(!geom_init(&g,argv[2])){ fprintf(stderr,"unknown geometry\n"); return 2; }
  int fam=atoi(argv[3]); u64 seed=strtoull(argv[4],0,10); long count=atol(argv[5]); int opt=argc>6?atoi(argv[6]):0;
  if(!strcmp(argv[1],"inv")) return mode_inv(&g,fam,seed,count,opt);
  if(!strcmp(argv[1],"full")) return mode_full(&g,fam,seed,count,opt);
  return 2; }
