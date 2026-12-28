// rs-force: exact GF(2^128) decision tool for (CV) of the BEEP opening view, PAD_WORDS = 3072,
// geometries N = 2^13 / 2^16 / 2^17 (Policy 4-7~12-11 grind 13; 6-8~14-10 grind 18), any data size.
// Row model generalised from cv/rank/cv.c (validated there at N = 2^16), re-validated here against
// prover dumps (HNKX4) for all three N.  Own elimination (AVX-512 carry-less), own forcing code.
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <immintrin.h>
#include "gf_force.h"
#define DIE(...) do{fprintf(stderr,__VA_ARGS__);exit(1);}while(0)
static gf *gvec(size_t n){ size_t b=(n*16+63)&~(size_t)63; gf*p=aligned_alloc(64,b?b:64); if(!p) DIE("oom\n"); memset(p,0,b?b:64); return p; }
#define LOGMAX 20
static gf NORM[LOGMAX], NINV[LOGMAX];
static void basis_init(void){ for(int i=0;i<LOGMAX;i++){ gf v=GF(1ULL<<i,0); for(int k=0;k<i;k++) v=gmul(v,gadd(v,NORM[k])); NORM[i]=v; NINV[i]=ginv(v);} }
static void sub_at(gf z,gf*S,int log){ gf v=z; for(int i=0;i<log;i++){ S[i]=gmul(v,NINV[i]); v=gmul(v,gadd(v,NORM[i])); } }
static gf Xn(const gf*S,u64 n){ gf r=G1(); for(int b=0;n;b++,n>>=1) if(n&1) r=gmul(r,S[b]); return r; }
static void basis_at(gf z,int log,gf*out){ gf S[LOGMAX]; sub_at(z,S,log); out[0]=G1(); size_t len=1; for(int i=0;i<log;i++){ for(size_t j=0;j<len;j++) out[len+j]=gmul(out[j],S[i]); len*=2; } }
static void eqtab(const gf*x,int n,gf*out){ out[0]=G1(); int len=1; for(int g=0;g<n;g++){ for(int i=0;i<len;i++){ gf hi=gmul(out[i],x[g]); out[len+i]=hi; out[i]=gadd(out[i],hi);} len*=2; } }

// ---------------- geometry
#ifndef PADS_
#define PADS_ 3072
#endif
enum { PADS=PADS_, MAXQ=64 };
static int LOGN,N,NW,NBLK,Q0,Q1,LP0,LP1; static u64 P0,P1; static int fs[7];
static int DATA,START,FB,KB,NMB,NV,KSTAR;
static void set_geometry(int logn,int data){ LOGN=logn; N=1<<logn; NW=N/16; NBLK=N/128;
  if(logn==13){ Q0=58;Q1=33;LP0=13;LP1=13; for(int i=0;i<7;i++) fs[i]=5; }
  else if(logn==16){ Q0=38;Q1=28;LP0=18;LP1=17; int f[7]={6,6,6,5,5,5,5}; memcpy(fs,f,sizeof f); }
  else if(logn==17){ Q0=38;Q1=28;LP0=19;LP1=18; int f[7]={6,6,6,6,6,5,5}; memcpy(fs,f,sizeof f); }
  else DIE("logn\n");
  P0=1ULL<<LP0; P1=1ULL<<LP1; DATA=data; START=N-DATA; FB=START-START%128; KB=FB/128; NMB=NBLK-KB; if(FB<PADS) DIE("layout\n");
  NV=2+8+2+16*Q0+6+NBLK+8*Q1; for(int f=0;f<7;f++) NV+=2*fs[f];
  KSTAR=Q1+fs[6]+(KB-PADS/128)+1; }
// ---------------- transcript (public datum)
static gf hz[2],g0[3],pts[7][8],xf[7],gam[7][9],pinz[2],gsw[3+MAXQ];
static u64 idx0[MAXQ], idx1[MAXQ];
static int *pi_of; static gf *sc_of; static gf *qv; static int qzero=1;
// ---------------- matrix: columns [0,NP) pad columns (exact: NP=PADS; fast: NP buckets), [NP,NP+NS) data sketch
static int NP,NS,NCOL; static int *tgt,*dtgt; static gf *mulc,*dmul; static int EXACT;
static gf **M; static int *isnc; static int coef_idx[14];
static inline void put(gf*row,int j,gf w){ int t=tgt[j]; if(t<0) return;
  if(EXACT&&j<PADS) row[t]=gadd(row[t],w); else row[t]=gadd(row[t],gmul(mulc[j],w));
  if(NS&&j>=START){ int d=dtgt[j]; row[d]=gadd(row[d],gmul(dmul[j],w)); } }
static void setup_cols(int exact,int npb,int ns,rng*R){ EXACT=exact; NP=exact?PADS:npb; NS=ns; NCOL=NP+NS;
  static int padb[PADS]; static gf padc[PADS];
  if(exact){ for(int p=0;p<PADS;p++){ padb[p]=p; padc[p]=G1(); } }
  else { int perm[PADS]; for(int p=0;p<PADS;p++) perm[p]=p; for(int p=PADS-1;p>0;p--){ int k=(int)rbelow(R,p+1); int t=perm[p]; perm[p]=perm[k]; perm[k]=t; }
    for(int p=0;p<PADS;p++){ padb[p]=perm[p]%NP; padc[p]=rgfnz(R); } }
  for(int j=0;j<N;j++){ tgt[j]=-1; if(j<PADS){ tgt[j]=padb[j]; mulc[j]=padc[j]; } else if(j>=FB){ int pd=pi_of[j]; tgt[j]=padb[pd]; mulc[j]=gmul(sc_of[j],padc[pd]); }
    if(NS&&j>=START){ dtgt[j]=NP+(int)rbelow(R,NS); dmul[j]=rgfnz(R); } } }
static void pull(const gf*u,int f,gf*row){ gf eq[128]; eqtab(xf,f,eq); int mask=(1<<f)-1;
  for(int j=0;j<N;j++){ if(tgt[j]<0) continue; put(row,j,gmul(u[j>>f],eq[j&mask])); } }
#define FORU(j) for(int j=0;j<N;j=(j==PADS-1? FB : j+1))
static void build_rows(void){
  gf e0[16],e1[8]; eqtab(xf,4,e0); eqtab(xf+4,3,e1);
  for(int i=0;i<NV;i++) memset(M[i],0,(size_t)NCOL*16);
  gf *Xa=gvec((size_t)1<<LOGN); gf S[LOGMAX]; int r=0;
  #define ROW(nc_) (isnc[r]=(nc_),M[r++])
  for(int t=0;t<2;t++){ gf z=hz[t], z16=z; for(int i=0;i<4;i++) z16=gsq(z16); basis_at(z16,LOGN-4,Xa);
    gf zp[16]; zp[0]=G1(); for(int l=1;l<16;l++) zp[l]=gmul(zp[l-1],z);
    gf*w=ROW(1); FORU(j) put(w,j,gmul(zp[j&15],Xa[j>>4])); }
  for(int f=0;f<4;f++){
    for(int i=0;i<fs[f];i++){ gf z=pts[f][i];
      for(int b=0;b<2;b++){ gf*w=ROW(1);
        if(f==0){ gf z8=z; for(int k=0;k<3;k++) z8=gsq(z8); if(b==0) basis_at(z8,LOGN-4,Xa);
          gf zp[8]; zp[0]=G1(); for(int l=1;l<8;l++) zp[l]=gmul(zp[l-1],z);
          FORU(j){ int l=j&15; if((l&1)==b) put(w,j,gmul(zp[l>>1],Xa[j>>4])); } }
        else { sub_at(z,S,LOGN); gf eq[8]; eqtab(xf,f,eq); gf lt[16]; for(int l=0;l<16;l++) lt[l]=gmul(eq[l&((1<<f)-1)],Xn(S,l>>(f+1)));
          int lastA=-1; gf xa=G0();
          FORU(j){ int l=j&15, a=j>>4; if(((l>>f)&1)!=b) continue;
            if(a!=lastA){ xa=Xn(S,(u64)a<<(3-f)); lastA=a; }
            put(w,j,gmul(lt[l],xa)); } } } }
    coef_idx[2*f]=r; ROW(0); coef_idx[2*f+1]=r; ROW(0); }
  for(int t=0;t<2;t++){ basis_at(pinz[t],LOGN-4,Xa); gf*w=ROW(1); FORU(j) put(w,j,gmul(e0[j&15],Xa[j>>4])); }
  for(int p=0;p<Q0;p++){ basis_at(GF(idx0[p],0),LOGN-4,Xa); for(int l0=0;l0<16;l0++){ gf*w=ROW(1); for(int a=0;a<NW;a++){ int j=16*a+l0; if(tgt[j]>=0) put(w,j,Xa[a]); } } }
  for(int f=4;f<7;f++){
    for(int i=0;i<fs[f];i++){ gf z=pts[f][i]; sub_at(z,S,LOGN); gf eq[4]; eqtab(xf+4,f-4,eq);
      for(int b=0;b<2;b++){ gf*w=ROW(1);
        gf lt[8]; for(int lq=0;lq<8;lq++) lt[lq]=gmul(eq[lq&((1<<(f-4))-1)],Xn(S,lq>>(f-3)));
        for(int k=0;k<NBLK;k++){ if(k>=PADS/128&&k<KB) continue; gf xk=Xn(S,(u64)k<<(6-f));
          for(int lq=0;lq<8;lq++){ if(((lq>>(f-4))&1)!=b) continue; gf v=gmul(lt[lq],xk);
            for(int l=0;l<16;l++) put(w,128*k+16*lq+l,gmul(e0[l],v)); } } } }
    coef_idx[2*f]=r; ROW(0); coef_idx[2*f+1]=r; ROW(0); }
  for(int k0=0;k0<NBLK;k0++){ gf*w=ROW(1); if(k0>=PADS/128&&k0<KB) continue; for(int j=128*k0;j<128*k0+128;j++) put(w,j,gmul(e0[j&15],e1[(j>>4)&7])); }
  for(int p=0;p<Q1;p++){ basis_at(GF(idx1[p],0),LOGN-7,Xa); for(int l0=0;l0<8;l0++){ gf*w=ROW(1);
      for(int k=0;k<NBLK;k++){ if(k>=PADS/128&&k<KB) continue; for(int l=0;l<16;l++) put(w,128*k+16*l0+l,gmul(e0[l],Xa[k])); } } }
  if(r!=NV) DIE("row count %d vs %d\n",r,NV);
  // coefficient rows: weight recursion (mod.rs: extend_weights, batch_interleaved, fold loop, switch batching)
  gf *w=gvec(N), *u=gvec(N);
  if(!qzero){ for(int i=0;i<DATA;i++) w[START+i]=qv[i];
    for(int j=START;j<N;j++) w[pi_of[j]]=gadd(w[pi_of[j]],gmul(sc_of[j],qv[j-START]));
    for(int j=0;j<N;j++) w[j]=gmul(g0[0],w[j]); }
  for(int t=0;t<2;t++){ gf z=hz[t], z16=z; for(int i=0;i<4;i++) z16=gsq(z16); basis_at(z16,LOGN-4,Xa); gf zp=g0[1+t];
    for(int l=0;l<16;l++){ for(int a=0;a<NW;a++) w[16*a+l]=gadd(w[16*a+l],gmul(zp,Xa[a])); zp=gmul(zp,z);} }
  int len=N;
  for(int f=0;f<7;f++){
    for(int i=0;i<len/2;i++){ u[2*i]=w[2*i]; u[2*i+1]=G0(); } pull(u,f,M[coef_idx[2*f]]);
    for(int i=0;i<len/2;i++){ gf s=gadd(w[2*i],w[2*i+1]); u[2*i]=s; u[2*i+1]=s; } pull(u,f,M[coef_idx[2*f+1]]);
    gf x=xf[f]; for(int i=0;i<len/2;i++) w[i]=gadd(w[2*i],gmul(x,gadd(w[2*i],w[2*i+1]))); len/=2;
    for(int i=0;i<len;i++) w[i]=gmul(gam[f][0],w[i]);
    for(int t=0;t<fs[f];t++){ gf z=pts[f][t], cf=gam[f][1+t];
      if(f==0){ gf z8=z; for(int k=0;k<3;k++) z8=gsq(z8); basis_at(z8,LOGN-4,Xa); gf zp=cf; for(int c=0;c<8;c++){ for(int a=0;a<NW;a++) w[8*a+c]=gadd(w[8*a+c],gmul(zp,Xa[a])); zp=gmul(zp,z);} }
      else { basis_at(z,LOGN-1-f,Xa); for(int i=0;i<len;i++) w[i]=gadd(w[i],gmul(cf,Xa[i])); } }
    if(f==3){ for(int i=0;i<len;i++) w[i]=gmul(gsw[0],w[i]);
      for(int t=0;t<2;t++){ basis_at(pinz[t],LOGN-4,Xa); for(int i=0;i<len;i++) w[i]=gadd(w[i],gmul(gsw[1+t],Xa[i])); }
      for(int p=0;p<Q0;p++){ basis_at(GF(idx0[p],0),LOGN-4,Xa); for(int i=0;i<len;i++) w[i]=gadd(w[i],gmul(gsw[3+p],Xa[i])); } }
  }
  free(w); free(u); free(Xa);
}
// ---------------- elimination
static inline void axpy(gf*dst,const gf*src,gf c,int from,int to){ int j=from;
  for(;j<to&&(j&3);j++) dst[j]=gadd(dst[j],gmul(c,src[j]));
  const __m512i C=_mm512_broadcast_i32x4(c), P=_mm512_broadcast_i32x4(_mm_set_epi64x(0,0x87));
  for(;j+4<=to;j+=4){ __m512i a=_mm512_load_si512((const void*)(src+j));
    __m512i z0=_mm512_clmulepi64_epi128(a,C,0x00), z2=_mm512_clmulepi64_epi128(a,C,0x11);
    __m512i z1=_mm512_xor_si512(_mm512_clmulepi64_epi128(a,C,0x10),_mm512_clmulepi64_epi128(a,C,0x01));
    __m512i lo=_mm512_xor_si512(z0,_mm512_bslli_epi128(z1,8)), hi=_mm512_xor_si512(z2,_mm512_bsrli_epi128(z1,8));
    __m512i t=_mm512_clmulepi64_epi128(hi,P,0x01);
    lo=_mm512_xor_si512(lo,_mm512_bslli_epi128(t,8));
    __m512i h2=_mm512_xor_si512(hi,_mm512_bsrli_epi128(t,8));
    lo=_mm512_xor_si512(lo,_mm512_clmulepi64_epi128(h2,P,0x00));
    _mm512_store_si512((void*)(dst+j),_mm512_xor_si512(_mm512_load_si512((const void*)(dst+j)),lo)); }
  for(;j<to;j++) dst[j]=gadd(dst[j],gmul(c,src[j])); }
// eliminate rows in the given order, pivoting on columns [0,npiv) only; all NCOL columns take part in the row operations.
// Returns rank; ker[] = indices (into order) of rows that became zero on the pivot columns; pre_nc = rank after the first nfirst rows.
static int PANEL=12;
static int eliminate(gf **R,int nr,int npiv,int ncol,int nfirst,int *rank_first,int *ker,int *nker){
  int rk=0,nk=0; int pc[64]; gf pinv[64]; int prow[64];
  for(int i0=0;i0<nr;i0+=PANEL){ int i1=i0+PANEL<nr? i0+PANEL:nr; int np=0;
    for(int i=i0;i<i1;i++){ if(i==nfirst&&rank_first) *rank_first=rk; gf*ri=R[i];
      for(int t=0;t<np;t++){ gf c=ri[pc[t]]; if(gz(c)) continue; axpy(ri,R[prow[t]],gmul(c,pinv[t]),pc[t],ncol); }
      int p=-1; for(int j=0;j<npiv;j++) if(!gz(ri[j])){p=j;break;}
      if(p<0){ if(ker) ker[nk++]=i; continue; }
      rk++; pc[np]=p; pinv[np]=ginv(ri[p]); prow[np]=i; np++; }
    for(int k=i1;k<nr;k++){ gf*rk_=R[k]; for(int t=0;t<np;t++){ gf c=rk_[pc[t]]; if(gz(c)) continue; axpy(rk_,R[prow[t]],gmul(c,pinv[t]),pc[t],ncol); } } }
  if(nfirst>=nr&&rank_first) *rank_first=rk; if(nker) *nker=nk; return rk; }

// ---------------- generation of a synthetic public datum
static int forced_bool1=0, forced_bool0=0;
static void gen_challenges(rng*R){
  for(int i=0;i<2;i++) hz[i]=rgf(R); for(int i=0;i<3;i++) g0[i]=rgf(R);
  for(int f=0;f<7;f++){ for(int i=0;i<fs[f];i++) pts[f][i]=rgf(R); xf[f]=rgfnz(R); for(int i=0;i<=fs[f];i++) gam[f][i]=rgf(R); }
  for(int i=0;i<2;i++) pinz[i]=rgf(R); for(int i=0;i<3+Q0;i++) gsw[i]=rgf(R);
  for(int f=0;f<7;f++){ if((forced_bool1>>f)&1) xf[f]=G1(); if((forced_bool0>>f)&1) xf[f]=G0(); } }
static void gen_mixer(rng*R){ // ideal law of Layout::visit: per final lane a uniform injection of the mixed positions into the 3048 candidates
  for(int j=0;j<N;j++){ pi_of[j]=-1; sc_of[j]=G0(); }
  int cand[PADS];
  for(int lam=0;lam<128;lam++){ int n=0; for(int p=0;p<PADS;p++) if(p%128!=lam) cand[n++]=p;
    for(int i=0;i<NMB;i++){ int k=i+(int)rbelow(R,n-i); int t=cand[i]; cand[i]=cand[k]; cand[k]=t; int j=FB+lam+128*i; pi_of[j]=cand[i]; sc_of[j]=rgfnz(R); } } }
static int n0,n1;
static void ADD0(u64 v){ u64 x=v%P0; for(int i=0;i<n0;i++) if(idx0[i]==x) return; if(n0<Q0) idx0[n0++]=x; }
static void ADD1(u64 v){ u64 x=v%P1; for(int i=0;i<n1;i++) if(idx1[i]==x) return; if(n1<Q1) idx1[n1++]=x; }
static int cmpu(const void*a,const void*b){ u64 x=*(const u64*)a,y=*(const u64*)b; return x<y?-1:x>y; }
static int posarg=0, posarg2=0;
static void gen_positions(rng*R,int mode){ n0=n1=0;
  int lw=LOGN-4, lb=LOGN-7; // log words, log blocks
  switch(mode){
  case 1: { u64 b0=rbelow(R,P0-64), b1=rbelow(R,P1-64); for(int i=0;i<Q0;i++) ADD0(b0+i); for(int i=0;i<Q1;i++) ADD1(b1+i); } break; // clusters
  case 2: for(int i=0;i<Q0;i++) ADD0(i); for(int i=0;i<Q1;i++) ADD1(i); break;                       // lowest positions
  case 3: while(n0<Q0) ADD0(rbelow(R,1ULL<<(lw-1))); { u64 b1=1ULL<<(lb-1); while(b1<2*(u64)Q1) b1*=2; while(n1<Q1) ADD1(rbelow(R,b1)); } break; // low positions
  case 4: { for(int g=0;g<Q0/8;g++){ u64 b=rbelow(R,P0>>3)<<3; for(int i=0;i<8;i++) ADD0(b+i);} } break;  // full octets level 0 (fibres), level 1 random
  case 5: { while(n1<Q1) ADD1(rbelow(R,P1)); for(int i=0;i<Q1;i++) ADD0(8*idx1[i]+rbelow(R,8)); } break; // related p>>3 = q
  case 6: { u64 b1=(rbelow(R,P1>>5)|8)<<5, b0=(rbelow(R,P0>>6)|32)<<6; while(n1<Q1) ADD1(b1+rbelow(R,Q1>32?64:32)); while(n0<Q0) ADD0(b0+rbelow(R,64)); } break; // cosets
  case 7: for(int i=0;i<Q0;i++) ADD0((1ULL<<(lw-1))+i); for(int i=0;i<Q1;i++) ADD1((1ULL<<(lb-1))+i); break; // first positions that see all words / blocks
  case 9: for(int i=0;i<Q0;i++) ADD0(P0-1-i); for(int i=0;i<Q1;i++) ADD1(P1-1-i); break;              // top positions
  case 10: { for(int i=0;i<Q0/2;i++) ADD0(i); for(int i=0;i<Q1/2;i++) ADD1(i); } break;               // half lowest, half random
  case 11: { for(int i=0;i<Q0;i++) ADD0((u64)i<<3); for(int i=0;i<Q1;i++) ADD1(i); } break;          // p = 8 i, q = i (towers aligned)
  case 12: { for(int i=0;i<24;i++) ADD1(i); } break;                                                  // 24 lowest level-1 positions + random
  case 17: { u64 c0=(rbelow(R,P0>>9)|8)<<5; for(int i=0;i<32;i++) ADD0(8*(c0+i)+rbelow(R,8)); for(int i=0;i<16;i++) ADD1(i); } break; // full 32-coset of level-0 classes; q = 0..15 (d_pos = 7 family)
  case 18: { u64 c0=(rbelow(R,P0>>9)|8)<<5; for(int i=0;i<32;i++) ADD0(8*(c0+i)+rbelow(R,8)); } break;
  case 19: { int nf=(Q0<8*Q1?Q0:8*Q1)/8; while(n1<Q1) ADD1(rbelow(R,P1)); for(int i=0;i<nf;i++) for(int c=0;c<8;c++) ADD0(8*idx1[i]+c); } break; // fibres fully opened over opened level-1 rows
  case 30: { for(int i=0;i<(1<<posarg);i++) ADD0(i); for(int i=0;i<posarg2;i++) ADD1(posarg2+i); } break; // REVIEW: clear pads + full level-1 shell
  case 31: { for(int i=0;i<posarg2;i++) ADD1(posarg2+i); } break; // REVIEW: full level-1 shell only, level 0 random
  case 20: { for(int i=0;i<(1<<posarg);i++) ADD0(i); } break;                                         // level-0 positions 0..2^b-1 (clear pad words), rest random
  case 21: { ADD0(rbelow(R,8)); ADD1(0); } break;                                                     // L4: level-0 position < 8 with level-1 position 0
  case 22: { ADD0(8+rbelow(R,8)); ADD1(1); } break;                                                   // L4: 8..15 with 1
  case 23: { for(int i=0;i<posarg;i++) ADD0(i); for(int i=0;i<posarg2;i++) ADD1(i); } break;         // n lowest level-0, n2 lowest level-1, rest random
  case 24: { u64 b=rbelow(R,P0>>6)<<6; for(int i=0;i<Q0;i++) ADD0(b+i); u64 c=(b>>3); for(int i=0;i<Q1;i++) ADD1(c+i); } break; // both towers aligned cluster: q-range = p-range >> 3
  case 25: { for(int i=0;i<Q0;i++) ADD0(rbelow(R,(u64)posarg)); for(int i=0;i<Q1;i++) ADD1(rbelow(R,(u64)posarg2)); } break; // random below bounds
  default: break; }
  while(n0<Q0) ADD0(rbelow(R,P0)); while(n1<Q1) ADD1(rbelow(R,P1));
  qsort(idx0,Q0,8,cmpu); qsort(idx1,Q1,8,cmpu); }
// ---------------- forcing the pad selection (keeps the two mixer rules: injective per final lane, pad mod 128 != lane)
static void set_pad(int j,int p){ int lam=j&127; if(p%128==lam) DIE("set_pad: forbidden pad %d for lane %d\n",p,lam); if(pi_of[j]==p) return;
  for(int i=0;i<NMB;i++){ int j2=FB+lam+128*i; if(pi_of[j2]==p){ pi_of[j2]=pi_of[j]; break; } } pi_of[j]=p; }
// reserve of Theorem CV-rank (cv-rank.md section 3): (a,l) with a<63 and l in {0,8..15}, or a<58 and l in 1..7  (973 pads)
static inline int in_reserve(int pad){ int a=pad>>4,l=pad&15; return (l==0||l>=8)? a<63 : a<58; }
static char *locked; // coordinates whose pad was forced
static void force_dead_word(int a,rng*R){ for(int l=0;l<16;l++){ int j=16*a+l; int lam=j&127; int p; int tries=0;
    do{ p=(int)rbelow(R,PADS); if(++tries>1000000) DIE("dead\n"); } while(!in_reserve(p)||p%128==lam||({int u=0; for(int i=0;i<NMB;i++){int j2=FB+lam+128*i; if(j2!=j&&pi_of[j2]==p&&locked[j2]) u=1;} u;}));
    set_pad(j,p); locked[j]=1; } }
// put coordinate j on a uniformly random admissible pad of the set T (size nt) not used by a locked coordinate of its lane; returns 0 if impossible
static int force_into(int j,const int*T,int nt,rng*R){ int lam=j&127; int ok[PADS]; int no=0;
  for(int t=0;t<nt;t++){ int p=T[t]; if(p%128==lam) continue; int u=0; for(int i=0;i<NMB;i++){int j2=FB+lam+128*i; if(j2!=j&&pi_of[j2]==p&&locked[j2]) u=1;} if(!u) ok[no++]=p; }
  if(!no) return 0; set_pad(j,ok[rbelow(R,no)]); locked[j]=1; return 1; }
static int check_mixer(void){ for(int lam=0;lam<128;lam++){ static char used[PADS]; memset(used,0,PADS); for(int i=0;i<NMB;i++){ int j=FB+lam+128*i; int p=pi_of[j]; if(p<0||p>=PADS||p%128==lam||used[p]) return 0; used[p]=1; } } return 1; }
static int count_dead(void){ int d=0; for(int a=FB/16;a<NW;a++){ int all=1; for(int l=0;l<16;l++) if(!in_reserve(pi_of[16*a+l])) all=0; d+=all; } return d; }

// ---------------- dump loader (HNKX4, written by the replay harness from the executing prover)
static gf *MH; static int nrh;
static void load_dump(const char*fn){ FILE*fp=fopen(fn,"rb"); if(!fp) DIE("open %s\n",fn); char magic[8]; if(fread(magic,8,1,fp)!=1||memcmp(magic,"HNKX4",5)) DIE("magic\n");
  #define RDU() ({u64 x_; if(fread(&x_,8,1,fp)!=1) DIE("eof\n"); x_;})
  #define RDF() ({u64 x_[2]; if(fread(x_,8,2,fp)!=2) DIE("eof\n"); GF(x_[0],x_[1]);})
  int logn=RDU(), ll0=RDU(), ll1=RDU(); int data=RDU(); int pads=RDU(); int start=RDU(); int fb=RDU(); int fl=RDU(); u64 p0=RDU(), p1=RDU(); int nb=RDU(), lp=RDU(); int nf=RDU();
  set_geometry(logn,data);
  if(ll0!=4||ll1!=3||fl!=128||nb!=2||lp!=2||nf!=7||pads!=PADS||p0!=P0||p1!=P1) DIE("geometry\n");
  for(int i=0;i<7;i++) if((int)RDU()!=fs[i]) DIE("fs\n");
  if(start!=START||fb!=FB) DIE("layout mismatch\n");
  pi_of=malloc(N*sizeof(int)); sc_of=gvec(N); qv=gvec(DATA); for(int j=0;j<N;j++) pi_of[j]=-1;
  int nmix=RDU(); if(nmix!=N-FB) DIE("nmix\n"); for(int i=0;i<nmix;i++){ int pos=RDU(), pad=RDU(); gf s=RDF(); pi_of[pos]=pad; sc_of[pos]=s; }
  qzero=1; for(int i=0;i<DATA;i++){ qv[i]=RDF(); if(!gz(qv[i])) qzero=0; }
  int nch=RDU(); int want=2+3+2+3+Q0; for(int f=0;f<7;f++) want+=2*fs[f]+2; if(nch!=want) DIE("nchal %d vs %d\n",nch,want);
  gf *ch=gvec(nch); for(int i=0;i<nch;i++) ch[i]=RDF();
  if((int)RDU()!=Q0) DIE("q0\n"); for(int i=0;i<Q0;i++) idx0[i]=RDU(); if((int)RDU()!=Q1) DIE("q1\n"); for(int i=0;i<Q1;i++) idx1[i]=RDU();
  int nr=RDU(); int hrank=RDU(); MH=gvec((size_t)nr*PADS); for(size_t i=0;i<(size_t)nr*PADS;i++) MH[i]=RDF(); fclose(fp); nrh=nr;
  int c=0; hz[0]=ch[c++]; hz[1]=ch[c++]; for(int i=0;i<3;i++) g0[i]=ch[c++];
  for(int f=0;f<4;f++){ for(int i=0;i<fs[f];i++) pts[f][i]=ch[c++]; xf[f]=ch[c++]; for(int i=0;i<=fs[f];i++) gam[f][i]=ch[c++]; }
  pinz[0]=ch[c++]; pinz[1]=ch[c++]; for(int i=0;i<3+Q0;i++) gsw[i]=ch[c++];
  for(int f=4;f<7;f++){ for(int i=0;i<fs[f];i++) pts[f][i]=ch[c++]; xf[f]=ch[c++]; for(int i=0;i<=fs[f];i++) gam[f][i]=ch[c++]; }
  if(c!=nch) DIE("chal order\n"); free(ch);
  printf("# dump %s: N=2^%d data=%d q=%s harness rows=%d harness pad-rank=%d mixer_ok=%d\n",fn,LOGN,DATA,qzero?"zero":"nonzero",nr,hrank,check_mixer()); }

// ---------------- the decision
typedef struct { int rho_nc, rho, L_nc, L, Lq, nker, fast_ok; } res_t;
static gf **Rord; static int *ker;
// fast certificate: rank of a bucket sketch of V_0 G with NP = n-k*+slack columns; if it reaches n-k* the rank is exactly n-k* (upper bound proved)
static int fast_cert(rng*R,int slack){ setup_cols(0,NV-KSTAR+slack,0,R); build_rows(); int nn=0; for(int i=0;i<NV;i++) if(isnc[i]) Rord[nn++]=M[i]; for(int k=0;k<14;k++) Rord[nn++]=M[coef_idx[k]];
  return eliminate(Rord,NV,NP,NCOL,NV,NULL,NULL,NULL); }
static void exact_run(rng*R,int ns,res_t*o){ setup_cols(1,0,ns,R); build_rows(); int nn=0; for(int i=0;i<NV;i++) if(isnc[i]) Rord[nn++]=M[i]; int nnc=nn; for(int k=0;k<14;k++) Rord[nn++]=M[coef_idx[k]];
  if(MH){ long bad=0; if(nrh!=NV) DIE("harness rows %d\n",nrh); for(int i=0;i<NV;i++) for(int p=0;p<PADS;p++) if(!geq(M[i][p],MH[(size_t)i*PADS+p])) bad++;
    printf("VALIDATE own rows o G against the executing prover's matrix (%d x %d entries): %ld mismatches\n",NV,PADS,bad); }
  int nk; o->rho=eliminate(Rord,NV,PADS,NCOL,nnc,&o->rho_nc,ker,&nk); o->nker=nk;
  // leak: rank of the data-sketch parts of the kernel rows
  gf **K=malloc((nk+1)*sizeof(gf*)); int nknc=0; for(int t=0;t<nk;t++){ K[t]=gvec(ns); memcpy(K[t],Rord[ker[t]]+PADS,(size_t)ns*16); if(ker[t]<nnc) nknc++; }
  gf **K2=malloc((nk+1)*sizeof(gf*)); K2[0]=gvec(ns); if(!qzero) for(int i=0;i<DATA;i++){ int j=START+i; int d=dtgt[j]-NP; K2[0][d]=gadd(K2[0][d],gmul(dmul[j],qv[i])); }
  for(int t=0;t<nk;t++){ K2[t+1]=gvec(ns); memcpy(K2[t+1],K[t],(size_t)ns*16); }
  o->L=eliminate(K,nk,ns,ns,nknc,&o->L_nc,NULL,NULL);
  int r2=eliminate(K2,nk+1,ns,ns,nk+1,NULL,NULL,NULL); o->Lq=r2-(qzero?0:1);
  for(int t=0;t<nk;t++) free(K[t]); for(int t=0;t<=nk;t++) free(K2[t]); free(K); free(K2); }
static void report(const char*tag,u64 sd,const res_t*o){
  int rM_nc=o->rho_nc+o->L_nc, rM=o->rho+o->L; int Oprime=(o->rho==rM_nc+13);
  printf("%s seed=%llu N=2^%d data=%d n=%d k*=%d | rank_pads(V)=%d rank_pads(nc)=%d | rank_M(V)=%d rank_M(nc)=%d | deficit vs n-k*=%d of which extra data-free identities=%d | dim Lambda (data functionals of pad-free combinations)=%d (nc rows alone: %d) | LEAK dim (Lambda mod q)=%d | (O') rank_pads(V)=rank_M(nc)+13: %s | CV(q=%s): %s\n",
    tag,(unsigned long long)sd,LOGN,DATA,NV,KSTAR,o->rho,o->rho_nc,rM,rM_nc,NV-KSTAR-o->rho,NV-KSTAR-o->rho-o->Lq,o->L,o->L_nc,o->Lq,Oprime?"yes":"NO",qzero?"0":"random",o->Lq==0?"holds":"FAILS"); }


// RED TEAM (rc-redteam): Remark N1 / L3 executed. For the public datum just generated (honest law), construct a claim vector q
// (q_A = 1) for which (CV)(q) FAILS although the q = 0 certificate rank(V_0 G) = n - k* holds at the same datum:
// choose q so that  (first fold-coefficient row) + sum_i a_i (nc row i)  has zero pad part.
static int adv_q(rng*R){
  qzero=1; setup_cols(1,0,0,R); build_rows(); const gf*c=M[coef_idx[0]];
  int *jp=malloc(PADS*sizeof(int)); for(int p=0;p<PADS;p++) jp[p]=-1;
  for(int j=START;j<N-1;j++){ int p=pi_of[j]; if(((j^p)&1)&&jp[p]<0) jp[p]=j; }
  for(int i=0;i<DATA;i++) qv[i]=rgf(R); qv[DATA-1]=G1();
  gf *S=gvec(PADS); // S_p = g0 * sum over users j of p with parity(j)!=parity(p), j != jp[p], of sc_j q_j
  for(int j=START;j<N;j++){ int p=pi_of[j]; if(((j^p)&1)&&j!=jp[p]) S[p]=gadd(S[p],gmul(g0[0],gmul(sc_of[j],qv[j-START]))); }
  int nb=0; static int bad[PADS]; for(int p=0;p<PADS;p++) if(jp[p]<0) bad[nb++]=p;
  int *nci=malloc(NV*sizeof(int)); int nnc=0; for(int i=0;i<NV;i++) if(isnc[i]) nci[nnc++]=i;
  // solve sum_i a_i nc_i[p] = c_p + S_p for p in bad: nb equations, nnc unknowns
  gf **E=malloc(nb*sizeof(gf*)); for(int e=0;e<nb;e++){ E[e]=gvec(nnc+1); for(int i=0;i<nnc;i++) E[e][i]=M[nci[i]][bad[e]]; E[e][nnc]=gadd(c[bad[e]],S[bad[e]]); }
  int *piv=malloc((nb+1)*sizeof(int)); int ok=1;
  for(int e=0;e<nb;e++){ int pc=-1; for(int i=0;i<nnc;i++) if(!gz(E[e][i])){pc=i;break;}
    if(pc<0){ if(!gz(E[e][nnc])) ok=0; piv[e]=-1; continue; }
    piv[e]=pc; gf iv=ginv(E[e][pc]); for(int i=0;i<=nnc;i++) E[e][i]=gmul(E[e][i],iv);
    for(int f=0;f<nb;f++){ if(f==e) continue; gf m=E[f][pc]; if(gz(m)) continue; for(int i=0;i<=nnc;i++) E[f][i]=gadd(E[f][i],gmul(m,E[e][i])); } }
  gf *a=gvec(nnc); for(int e=0;e<nb;e++) if(piv[e]>=0) a[piv[e]]=E[e][nnc];
  int nset=0;
  for(int p=0;p<PADS;p++){ gf t=gadd(c[p],S[p]); for(int e=0;e<nb;e++) if(piv[e]>=0) t=gadd(t,gmul(a[piv[e]],M[nci[piv[e]]][p]));
    if(jp[p]<0){ if(!gz(t)) ok=0; continue; }
    qv[jp[p]-START]=gmul(t,ginv(gmul(g0[0],sc_of[jp[p]]))); nset++; }
  printf("  ADVQ: pads without a usable data position (bad pads)=%d, solved by %d nc rows, q entries set=%d of %d, consistent=%d\n",nb,nb,nset,DATA,ok);
  qzero=0; return ok; }
static double now(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+1e-9*t.tv_nsec; }
int main(int argc,char**argv){
  setvbuf(stdout,NULL,_IOLBF,0);
  { gf a=GF(0x123456789abcdef1ULL,0xfedcba9876543217ULL), b=GF(0x0f1e2d3c4b5a6978ULL,0x8796a5b4c3d2e1f0ULL);
    for(int i=0;i<3000;i++){ gf c=gmul(a,b); if(!geq(c,gmul_ref(a,b))) DIE("field self test\n"); a=gadd(c,b); b=gadd(gsq(b),GF(i,i*77+1)); }
    gf y=G1(); for(int i=0;i<128;i++) y=gmul(y,GF(2,0)); if(!geq(y,GF(0x87,0))) DIE("X^128\n"); if(!geq(gmul(a,ginv(a)),G1())) DIE("inv\n");
    gf *s=gvec(37),*d=gvec(37),*e=gvec(37); for(int i=0;i<37;i++){ s[i]=gmul(a,GF(i+1,i*i)); d[i]=e[i]=gmul(b,GF(7*i,3)); } for(int i=1;i<36;i++) e[i]=gadd(e[i],gmul(a,s[i])); axpy(d,s,a,1,36); for(int i=0;i<37;i++) if(!geq(d[i],e[i])) DIE("axpy self test\n"); }
  basis_init();
  int advq=0; int logn=16,data=30916,posmode=0,count=1,ns=256,exact=0,slack=24,qrand=0,verbose=0; u64 seed=1; const char*dumpfn=NULL;
  int f_dead=0,f_deadsame=0,f_capb=-1,f_capn=128,f_capblocks=1,f_wordcap=-1,f_wordn=16,f_tj=0,f_tt=0,f_tmode=0,f_blkj=0,f_blkt=0,f_tclear=-1,f_capset=0,f_wordlq=-1; int f_wordblock=-1;
  for(int i=1;i<argc;i++){ char*a=argv[i]; char*e=strchr(a,'='); if(!e) DIE("arg %s\n",a); int v=atoi(e+1);
    #define IS(k) (!strncmp(a,k "=",strlen(k)+1))
    if(IS("n")) logn=v; else if(IS("data")) data=v; else if(IS("pos")) posmode=v; else if(IS("posarg")) posarg=v; else if(IS("posarg2")) posarg2=v; else if(IS("count")) count=v; else if(IS("seed")) seed=strtoull(e+1,0,10);
    else if(IS("ns")) ns=v; else if(IS("exact")) exact=v; else if(IS("slack")) slack=v; else if(IS("q")) qrand=v; else if(IS("dump")) dumpfn=e+1; else if(IS("v")) verbose=v; else if(IS("panel")) PANEL=v; else if(IS("advq")) advq=v;
    else if(IS("bool1")) forced_bool1=v; else if(IS("bool0")) forced_bool0=v;
    else if(IS("dead")) f_dead=v; else if(IS("deadsame")) f_deadsame=v;
    else if(IS("capb")) f_capb=v; else if(IS("capn")) f_capn=v; else if(IS("capblocks")) f_capblocks=v; else if(IS("capset")) f_capset=v;
    else if(IS("wordcap")) f_wordcap=v; else if(IS("wordn")) f_wordn=v; else if(IS("wordlq")) f_wordlq=v; else if(IS("wordblock")) f_wordblock=v;
    else if(IS("tj")) f_tj=v; else if(IS("tt")) f_tt=v; else if(IS("tmode")) f_tmode=v; else if(IS("tclear")) f_tclear=v;
    else if(IS("blkj")) f_blkj=v; else if(IS("blkt")) f_blkt=v;
    else DIE("arg %s\n",a); }
  if(dumpfn){ load_dump(dumpfn); count=1; exact=1; }
  else { set_geometry(logn,data); pi_of=malloc(N*sizeof(int)); sc_of=gvec(N); qv=gvec(DATA); }
  tgt=malloc(N*sizeof(int)); dtgt=malloc(N*sizeof(int)); mulc=gvec(N); dmul=gvec(N); locked=calloc(N,1);
  M=malloc(NV*sizeof(gf*)); for(int i=0;i<NV;i++) M[i]=gvec(PADS+ns+8); isnc=malloc(NV*sizeof(int)); Rord=malloc(NV*sizeof(gf*)); ker=malloc(NV*sizeof(int));
  printf("# N=2^%d pads %d data %d start %d first_block %d (block %d) mixed blocks %d ; view rows n=%d k*=%d target rank n-k*=%d ; Q0=%d of 2^%d, Q1=%d of 2^%d\n",LOGN,PADS,DATA,START,FB,KB,NMB,NV,KSTAR,NV-KSTAR,Q0,LP0,Q1,LP1);
  long n_fast=0,n_exact=0,n_fail=0,n_oprime_fail=0,n_nongen=0; double t0=now();
  for(int it=0;it<count;it++){ rng R; u64 sd=seed+it; rseed(&R,sd);
    if(!dumpfn){ gen_challenges(&R); gen_positions(&R,posmode); gen_mixer(&R); qzero=!qrand; if(qrand) for(int i=0;i<DATA;i++) qv[i]=rgf(&R);
      memset(locked,0,N); int forced=0; char desc[512]=""; int dl=0;
      if(f_dead||f_deadsame){ int k=f_dead?f_dead:f_deadsame; int a0=8*KB+8*(int)rbelow(&R,NMB); char*fw=calloc(NW,1);
        for(int d=0;d<k;d++){ int a; if(f_deadsame) a=a0+d; else do a=8*KB+(int)rbelow(&R,8*NMB); while(fw[a]); fw[a]=1; force_dead_word(a,&R); } free(fw); forced=1; dl+=sprintf(desc+dl," dead=%d%s",k,f_deadsame?"(consecutive words)":""); }
      if(f_capb>=0||f_capset>0){ // capture: f_capblocks mixed blocks, the first f_capn lanes of each get pads inside C = [0,16*2^b) (or [0,f_capset))
        int nt=f_capset>0?f_capset:16<<f_capb; int *T=malloc(nt*sizeof(int)); for(int t=0;t<nt;t++) T[t]=t; int k0=KB+(int)rbelow(&R,NMB-f_capblocks+1); int okc=1;
        for(int b=0;b<f_capblocks;b++) for(int lam=0;lam<f_capn;lam++) okc&=force_into(128*(k0+b)+lam,T,nt,&R);
        free(T); forced=1; dl+=sprintf(desc+dl," capture: %d block(s) from %d, %d lanes each, pads forced into [0,%d) ok=%d",f_capblocks,k0,f_capn,nt,okc); }
      if(f_wordcap>=0){ int nt=16<<f_wordcap; int *T=malloc(nt*sizeof(int)); for(int t=0;t<nt;t++) T[t]=t; int a=f_wordblock>=0? 8*f_wordblock+(f_wordlq>=0?f_wordlq:3) : f_wordlq>=0? 8*(KB+(int)rbelow(&R,NMB))+f_wordlq : 8*KB+(int)rbelow(&R,8*NMB); int okc=1; for(int l=0;l<f_wordn;l++) okc&=force_into(16*a+l,T,nt,&R); free(T); forced=1;
        dl+=sprintf(desc+dl," wordcapture: word %d (block %d lane' %d), %d coords into [0,%d) ok=%d",a,a>>3,a&7,f_wordn,nt,okc); }
      if(f_tj){ // Hall-tight words: tj mixed words onto a set T of tt pads. tmode 0: same l', different blocks; 1: same block (tj<=8), different l'; 2: random words
        int *T=malloc(f_tt*sizeof(int)); int nt=0; while(nt<f_tt){ int p=f_tclear>=0? (int)rbelow(&R,16<<f_tclear) : 192*16>3072?0:(int)rbelow(&R,PADS); int d=0; for(int t=0;t<nt;t++) if(T[t]==p) d=1; if(!d) T[nt++]=p; }
        int okc=1; int k0=KB+(int)rbelow(&R,NMB), lq=(int)rbelow(&R,8); char*fw=calloc(NW,1);
        for(int w=0;w<f_tj;w++){ int a; if(f_tmode==0){ do a=8*(KB+(int)rbelow(&R,NMB))+lq; while(fw[a]); } else if(f_tmode==1) a=8*k0+w; else { do a=8*KB+(int)rbelow(&R,8*NMB); while(fw[a]); } fw[a]=1;
          for(int l=0;l<16;l++) okc&=force_into(16*a+l,T,nt,&R); }
        free(fw); free(T); forced=1; dl+=sprintf(desc+dl," tight words: %d words (mode %d) onto %d pads%s ok=%d",f_tj,f_tmode,f_tt,f_tclear>=0?" (inside the clear set)":"",okc); }
      if(f_blkj){ // blkj whole blocks onto blkt pads
        int *T=malloc(f_blkt*sizeof(int)); int nt=0; int rperm[128]; for(int i=0;i<128;i++) rperm[i]=i; for(int i=127;i>0;i--){ int k=(int)rbelow(&R,i+1); int t=rperm[i]; rperm[i]=rperm[k]; rperm[k]=t; }
        while(nt<f_blkt){ int res=rperm[nt%128]; int lim=f_tclear>=0? (16<<f_tclear) : PADS; int p=128*(int)rbelow(&R,(lim+127)/128)+res; if(p>=lim) continue; int d=0; for(int t=0;t<nt;t++) if(T[t]==p) d=1; if(!d) T[nt++]=p; } // residues mod 128 balanced
        int okc=1; char*fb=calloc(NBLK,1); for(int b=0;b<f_blkj;b++){ int k; do k=KB+(int)rbelow(&R,NMB); while(fb[k]); fb[k]=1; for(int lam=0;lam<128;lam++) okc&=force_into(128*k+lam,T,nt,&R); }
        free(fb); free(T); forced=1; dl+=sprintf(desc+dl," tight blocks: %d blocks onto %d pads%s ok=%d",f_blkj,f_blkt,f_tclear>=0?" (inside the clear set)":"",okc); }
      if(!check_mixer()) DIE("mixer rules violated after forcing\n");
      if(forced||verbose) printf("  forced:%s ; dead words (reserve of Thm CV-rank)=%d ; pos=%d bool1=%d bool0=%d\n",desc,count_dead(),posmode,forced_bool1,forced_bool0);
      if(verbose){ printf("  positions L0:"); for(int i=0;i<Q0;i++) printf(" %llu",(unsigned long long)idx0[i]); printf("\n  positions L1:"); for(int i=0;i<Q1;i++) printf(" %llu",(unsigned long long)idx1[i]); printf("\n"); } }
    int done=0;
    if(advq){ int r=fast_cert(&R,slack); printf("  ADVQ: q = 0 certificate at this datum: sketch rank %d, n-k* = %d: %s\n",r,NV-KSTAR,r==NV-KSTAR?"PASSES":"fails");
      res_t o0; qzero=1; exact_run(&R,ns,&o0); report("ADVQ-q0",sd,&o0);
      adv_q(&R); res_t o; exact_run(&R,ns,&o); report("ADVQ-qadv",sd,&o); if(o.Lq!=0) n_fail++; n_exact++;
      { gf keep=g0[0]; int nf=0; for(int t=0;t<advq-1;t++){ g0[0]=rgfnz(&R); res_t o2; exact_run(&R,ns,&o2); report("ADVQ-qadv-other-gamma0",sd,&o2); if(o2.Lq!=0) nf++; } g0[0]=keep; printf("  ADVQ: same q, same datum except the first batching scalar gamma0 redrawn %d times: (CV)(q) fails in %d\n",advq-1,nf); }
      continue; }
    if(!exact&&qzero){ int r=fast_cert(&R,slack); if(r==NV-KSTAR){ n_fast++; done=1; if(verbose) printf("FAST seed=%llu sketch rank=%d = n-k*: certificate (rank_pads(V_0)=n-k*, leak 0)\n",(unsigned long long)sd,r); }
      else printf("  seed=%llu fast sketch rank %d < n-k* = %d: exact path\n",(unsigned long long)sd,r,NV-KSTAR); }
    if(!done){ res_t o; exact_run(&R,ns,&o); n_exact++; report(exact?"EXACT":"NONGEN",sd,&o); if(o.rho!=NV-KSTAR) n_nongen++; if(o.Lq!=0) n_fail++; if(o.rho!=o.rho_nc+o.L_nc+13) n_oprime_fail++; }
    if(count>=20&&(it+1)%(count/20)==0) fprintf(stderr,"[%d/%d] %.0fs fast=%ld exact=%ld nongen=%ld fail=%ld\n",it+1,count,now()-t0,n_fast,n_exact,n_nongen,n_fail);
  }
  printf("SUMMARY N=2^%d data=%d pos=%d count=%d seed0=%llu : fast certificates=%ld exact runs=%ld (rank below n-k*: %ld) ; (CV) failures (leak dim>0)=%ld ; (O') failures=%ld ; %.1fs\n",LOGN,DATA,posmode,count,(unsigned long long)seed,n_fast,n_exact,n_nongen,n_fail,n_oprime_fail,now()-t0);
  return 0; }
