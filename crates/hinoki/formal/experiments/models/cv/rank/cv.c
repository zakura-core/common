// cv-rank: exact model of the BEEP opening view for N = 2^16, PAD_WORDS = 3072 (Policy 15|16,[6,8],18,3,data,[14,10]).
// Rows from the closed forms (re-read from src/pcs/beep/mod.rs prove_or_verify), own code.
// Modes: see main().
#include <stdio.h>
#include <stdlib.h>
#include <omp.h>
#include "gf.h"
#define DIE(...) do{fprintf(stderr,__VA_ARGS__);exit(1);}while(0)
static gf *gvec(size_t n){ gf*p=aligned_alloc(16,n*16); if(!p) DIE("oom\n"); memset(p,0,n*16); return p; }
#define LOGMAX 20
static gf NORM[LOGMAX], NINV[LOGMAX];
static void basis_init(void){ for(int i=0;i<LOGMAX;i++){ gf v=GF(1ULL<<i,0); for(int k=0;k<i;k++) v=gmul(v,gadd(v,NORM[k])); NORM[i]=v; NINV[i]=ginv(v);} }
static void sub_at(gf z,gf*S,int log){ gf v=z; for(int i=0;i<log;i++){ S[i]=gmul(v,NINV[i]); v=gmul(v,gadd(v,NORM[i])); } }
static gf Xn(const gf*S,u64 n){ gf r=G1(); for(int b=0;n;b++,n>>=1) if(n&1) r=gmul(r,S[b]); return r; }
static void basis_at(gf z,int log,gf*out){ gf S[LOGMAX]; sub_at(z,S,log); out[0]=G1(); size_t len=1; for(int i=0;i<log;i++){ for(size_t j=0;j<len;j++) out[len+j]=gmul(out[j],S[i]); len*=2; } }
static void eqtab(const gf*x,int n,gf*out){ out[0]=G1(); int len=1; for(int g=0;g<n;g++){ for(int i=0;i<len;i++){ gf hi=gmul(out[i],x[g]); out[len+i]=hi; out[i]=gadd(out[i],hi);} len*=2; } }

// ---------------- geometry
enum { LOGN=16, N=1<<16, PADS=3072, NFOLD=7, Q0=38, Q1=28, NBLK=512, NW=4096 };
static const int fs[7]={6,6,6,5,5,5,5};
static int DATA, START, FB, KB, NU, NMB; // NMB mixed blocks
static inline int ucol(int j){ return j<PADS? j : (j>=FB? PADS+(j-FB) : -1); }
// ---------------- transcript (public datum)
static gf hz[2],g0[3],pts[7][8],xf[7],gam[7][9],pinz[2],gsw[64];
static u64 idx0[Q0], idx1[Q1];
static int *pi_of; static gf *sc_of; static gf *qv;
static gf eps_[7][2], e0[16], e1[8];
// ---------------- rows
enum { K_HDR, K_DEEP0, K_COEF, K_PIN1, K_OPEN0, K_DEEP1, K_FINAL, K_OPEN1 };
#define NV 1438
static gf *VU[NV]; static int kind[NV], isnc[NV]; static int rowinfo[NV][3];
static int coef_idx[14];
static void pull(const gf*u,int f,gf*outU){ gf eq[128]; eqtab(xf,f,eq); int mask=(1<<f)-1;
  for(int j=0;j<N;j++){ int c=ucol(j); if(c<0) continue; outU[c]=gmul(u[j>>f],eq[j&mask]); } }
static void applyG(const gf*rowU,gf*out){ for(int p=0;p<PADS;p++) out[p]=rowU[p];
  for(int j=FB;j<N;j++){ int c=PADS+(j-FB); int pd=pi_of[j]; out[pd]=gadd(out[pd],gmul(sc_of[j],rowU[c])); } }

static void build_rows(void){
  for(int g=0;g<7;g++){ eps_[g][0]=gadd(G1(),xf[g]); eps_[g][1]=xf[g]; }
  eqtab(xf,4,e0); eqtab(xf+4,3,e1);
  for(int i=0;i<NV;i++){ if(!VU[i]) VU[i]=gvec(NU); else memset(VU[i],0,(size_t)NU*16); }
  gf *Xa=gvec(1<<16); gf S[LOGMAX]; int r=0;
  #define ROW(k,a,b,c) (kind[r]=(k),isnc[r]=((k)!=K_COEF),rowinfo[r][0]=(a),rowinfo[r][1]=(b),rowinfo[r][2]=(c),VU[r++])
  // header binding values: weight z^l X_a(z^16)
  for(int t=0;t<2;t++){ gf z=hz[t], z16=z; for(int i=0;i<4;i++) z16=gsq(z16); basis_at(z16,12,Xa);
    gf zp[16]; zp[0]=G1(); for(int l=1;l<16;l++) zp[l]=gmul(zp[l-1],z);
    gf*w=ROW(K_HDR,t,0,0); for(int j=0;j<N;j++){ int c=ucol(j); if(c>=0) w[c]=gmul(zp[j&15],Xa[j>>4]); } }
  for(int f=0;f<4;f++){
    for(int i=0;i<fs[f];i++){ gf z=pts[f][i];
      for(int b=0;b<2;b++){ gf*w=ROW(K_DEEP0,f,i,b);
        if(f==0){ gf z8=z; for(int k=0;k<3;k++) z8=gsq(z8); if(b==0) basis_at(z8,12,Xa);
          gf zp[8]; zp[0]=G1(); for(int l=1;l<8;l++) zp[l]=gmul(zp[l-1],z);
          for(int j=0;j<N;j++){ int c=ucol(j); int l=j&15; if(c>=0&&(l&1)==b) w[c]=gmul(zp[l>>1],Xa[j>>4]); } }
        else { sub_at(z,S,16); gf eq[8]; eqtab(xf,f,eq); gf lt[16]; for(int l=0;l<16;l++) lt[l]=gmul(eq[l&((1<<f)-1)],Xn(S,l>>(f+1)));
          int lastA=-1; gf xa=G0();
          for(int j=0;j<N;j++){ int c=ucol(j); int l=j&15, a=j>>4; if(c<0||((l>>f)&1)!=b) continue;
            if(a!=lastA){ xa=Xn(S,(u64)a<<(3-f)); lastA=a; }
            w[c]=gmul(lt[l],xa); } } } }
    coef_idx[2*f]=r; ROW(K_COEF,f,0,0); coef_idx[2*f+1]=r; ROW(K_COEF,f,1,0); }
  for(int t=0;t<2;t++){ basis_at(pinz[t],12,Xa); gf*w=ROW(K_PIN1,t,0,0); for(int j=0;j<N;j++){ int c=ucol(j); if(c>=0) w[c]=gmul(e0[j&15],Xa[j>>4]); } }
  for(int p=0;p<Q0;p++){ basis_at(GF(idx0[p],0),12,Xa); for(int l0=0;l0<16;l0++){ gf*w=ROW(K_OPEN0,p,l0,0); for(int a=0;a<NW;a++){ int c=ucol(16*a+l0); if(c>=0) w[c]=Xa[a]; } } }
  for(int f=4;f<7;f++){
    for(int i=0;i<fs[f];i++){ gf z=pts[f][i]; sub_at(z,S,16); gf eq[4]; eqtab(xf+4,f-4,eq);
      for(int b=0;b<2;b++){ gf*w=ROW(K_DEEP1,f,i,b);
        gf lt[8]; for(int lq=0;lq<8;lq++) lt[lq]=gmul(eq[lq&((1<<(f-4))-1)],Xn(S,lq>>(f-3)));
        for(int k=0;k<NBLK;k++){ if(k>=PADS/128&&k<KB) continue; gf xk=Xn(S,(u64)k<<(6-f));
          for(int lq=0;lq<8;lq++){ if(((lq>>(f-4))&1)!=b) continue; gf v=gmul(lt[lq],xk);
            for(int l=0;l<16;l++){ int c=ucol(128*k+16*lq+l); w[c]=gmul(e0[l],v); } } } } }
    coef_idx[2*f]=r; ROW(K_COEF,f,0,0); coef_idx[2*f+1]=r; ROW(K_COEF,f,1,0); }
  for(int k0=0;k0<NBLK;k0++){ gf*w=ROW(K_FINAL,k0,0,0); for(int j=128*k0;j<128*k0+128;j++){ int c=ucol(j); if(c>=0) w[c]=gmul(e0[j&15],e1[(j>>4)&7]); } }
  for(int p=0;p<Q1;p++){ basis_at(GF(idx1[p],0),9,Xa); for(int l0=0;l0<8;l0++){ gf*w=ROW(K_OPEN1,p,l0,0);
      for(int k=0;k<NBLK;k++){ if(k>=PADS/128&&k<KB) continue; for(int l=0;l<16;l++){ int c=ucol(128*k+16*l0+l); w[c]=gmul(e0[l],Xa[k]); } } } }
  if(r!=NV) DIE("row count %d\n",r);
  // coefficient rows: weight recursion (mod.rs: extend_weights, batch_interleaved, fold loop, switch batching)
  gf *w=gvec(N), *u=gvec(N);
  for(int i=0;i<DATA;i++) w[START+i]=qv[i];
  for(int j=START;j<N;j++) w[pi_of[j]]=gadd(w[pi_of[j]],gmul(sc_of[j],qv[j-START]));
  for(int j=0;j<N;j++) w[j]=gmul(g0[0],w[j]);
  for(int t=0;t<2;t++){ gf z=hz[t], z16=z; for(int i=0;i<4;i++) z16=gsq(z16); basis_at(z16,12,Xa); gf zp=g0[1+t];
    for(int l=0;l<16;l++){ for(int a=0;a<NW;a++) w[16*a+l]=gadd(w[16*a+l],gmul(zp,Xa[a])); zp=gmul(zp,z);} }
  int len=N;
  for(int f=0;f<7;f++){
    for(int i=0;i<len/2;i++){ u[2*i]=w[2*i]; u[2*i+1]=G0(); } pull(u,f,VU[coef_idx[2*f]]);
    for(int i=0;i<len/2;i++){ gf s=gadd(w[2*i],w[2*i+1]); u[2*i]=s; u[2*i+1]=s; } pull(u,f,VU[coef_idx[2*f+1]]);
    gf x=xf[f]; for(int i=0;i<len/2;i++) w[i]=gadd(w[2*i],gmul(x,gadd(w[2*i],w[2*i+1]))); len/=2;
    for(int i=0;i<len;i++) w[i]=gmul(gam[f][0],w[i]);
    for(int t=0;t<fs[f];t++){ gf z=pts[f][t], cf=gam[f][1+t];
      if(f==0){ gf z8=z; for(int k=0;k<3;k++) z8=gsq(z8); basis_at(z8,12,Xa); gf zp=cf; for(int c=0;c<8;c++){ for(int a=0;a<NW;a++) w[8*a+c]=gadd(w[8*a+c],gmul(zp,Xa[a])); zp=gmul(zp,z);} }
      else { basis_at(z,LOGN-1-f,Xa); for(int i=0;i<len;i++) w[i]=gadd(w[i],gmul(cf,Xa[i])); } }
    if(f==3){ for(int i=0;i<len;i++) w[i]=gmul(gsw[0],w[i]);
      for(int t=0;t<2;t++){ basis_at(pinz[t],12,Xa); for(int i=0;i<len;i++) w[i]=gadd(w[i],gmul(gsw[1+t],Xa[i])); }
      for(int p=0;p<Q0;p++){ basis_at(GF(idx0[p],0),12,Xa); for(int i=0;i<len;i++) w[i]=gadd(w[i],gmul(gsw[3+p],Xa[i])); } }
  }
  free(w); free(u); free(Xa);
}
// ---------------- exact rank by Gaussian elimination (destroys M). pre[i] = rank of the first i rows if pre != NULL
static int rank_elim(gf **M,int nr,int nc,int *pre){
  int rk=0; if(pre) pre[0]=0;
  for(int i=0;i<nr;i++){ gf*ri=M[i]; int p=-1; for(int j=0;j<nc;j++) if(!gz(ri[j])){p=j;break;}
    if(p>=0){ rk++; gf inv=ginv(ri[p]);
      #pragma omp parallel for schedule(dynamic,8)
      for(int k=i+1;k<nr;k++){ gf*rk_=M[k]; gf c=rk_[p]; if(gz(c)) continue; c=gmul(c,inv); for(int j=p;j<nc;j++) rk_[j]=gadd(rk_[j],gmul(c,ri[j])); } }
    if(pre) pre[i+1]=rk; }
  return rk;
}
static gf **copy_rows(gf **src,const int *sel,int nr,int nc,const int *cols){ gf**M=malloc(nr*sizeof(gf*));
  for(int i=0;i<nr;i++){ M[i]=gvec(nc); const gf*s=src[sel?sel[i]:i]; if(cols) for(int j=0;j<nc;j++) M[i][j]=s[cols[j]]; else memcpy(M[i],s,(size_t)nc*16); } return M; }
static void free_rows(gf**M,int nr){ for(int i=0;i<nr;i++) free(M[i]); free(M); }


// ---------------- exact rank of functionals on U: bucket sketch gives a lower bound rank(V R) and a candidate left kernel;
// every candidate kernel vector lambda is then verified exactly (lambda V = 0 on all of U).  If all verify,
// rank_U = nr - dim kernel = rank(V R) exactly.  Otherwise falls back to full elimination.
static int exact_rank_U(gf **rows,int nr){
  enum { NB=PADS+2048 }; static int *bucket; static gf *coef; static int initd=0; // pad coordinates kept, mixed coordinates bucketed
  if(initd!=NU){ rng R; rseed(&R,0xC0FFEEULL+NU); free(bucket); free(coef); bucket=malloc(NU*sizeof(int)); coef=gvec(NU); for(int j=0;j<NU;j++){ bucket[j]=j<PADS? j : PADS+(int)rbelow(&R,2048); coef[j]=j<PADS? G1() : rgfnz(&R);} initd=NU; }
  int W=NB+nr; gf**A=malloc(nr*sizeof(gf*));
  #pragma omp parallel for schedule(dynamic,16)
  for(int i=0;i<nr;i++){ A[i]=gvec(W); const gf*v=rows[i]; for(int j=0;j<NU;j++) if(!gz(v[j])) A[i][bucket[j]]=gadd(A[i][bucket[j]],gmul(coef[j],v[j])); A[i][NB+i]=G1(); }
  int nk=0; int *kr=malloc(nr*sizeof(int)); int rk=0;
  for(int i=0;i<nr;i++){ gf*ri=A[i]; int p=-1; for(int j=0;j<NB;j++) if(!gz(ri[j])){p=j;break;} if(p<0){ kr[nk++]=i; continue; } rk++; gf inv=ginv(ri[p]);
    #pragma omp parallel for schedule(dynamic,8)
    for(int k=i+1;k<nr;k++){ gf c=A[k][p]; if(gz(c)) continue; c=gmul(c,inv); for(int j=p;j<NB+i+1;j++) A[k][j]=gadd(A[k][j],gmul(c,ri[j])); } }
  int bad=0;
  int **nz=malloc(nr*sizeof(int*)); int *nzn=malloc(nr*sizeof(int));
  #pragma omp parallel for schedule(dynamic,16)
  for(int i=0;i<nr;i++){ const gf*v=rows[i]; int n=0; for(int j=0;j<NU;j++) if(!gz(v[j])) n++; nz[i]=malloc((n+1)*sizeof(int)); nzn[i]=n; n=0; for(int j=0;j<NU;j++) if(!gz(v[j])) nz[i][n++]=j; }
  #pragma omp parallel for schedule(dynamic,1) reduction(+:bad)
  for(int t=0;t<nk;t++){ const gf*lam=A[kr[t]]+NB; gf*w=gvec(NU); for(int i=0;i<=kr[t];i++){ gf c=lam[i]; if(gz(c)) continue; const gf*v=rows[i]; const int*z=nz[i]; int n=nzn[i]; for(int e=0;e<n;e++){ int j=z[e]; w[j]=gadd(w[j],gmul(c,v[j])); } }
    for(int j=0;j<NU;j++) if(!gz(w[j])){ bad++; break; } free(w); }
  for(int i=0;i<nr;i++) free(nz[i]); free(nz); free(nzn);
  free_rows(A,nr); free(kr);
  if(bad){ fprintf(stderr,"sketch kernel not exact (%d); full elimination\n",bad); gf**MU=copy_rows(rows,NULL,nr,NU,NULL); int r=rank_elim(MU,nr,NU,NULL); free_rows(MU,nr); return r; }
  return rk;
}
// ---------------- generation of a synthetic public datum
static void gen_positions(rng*R,int mode){
  u64 P0=1ULL<<18,P1=1ULL<<17; int n0=0,n1=0;
  #define ADD0(v) do{ u64 x=(v)%P0; int d=0; for(int i=0;i<n0;i++) if(idx0[i]==x) d=1; if(!d&&n0<Q0) idx0[n0++]=x; }while(0)
  #define ADD1(v) do{ u64 x=(v)%P1; int d=0; for(int i=0;i<n1;i++) if(idx1[i]==x) d=1; if(!d&&n1<Q1) idx1[n1++]=x; }while(0)
  switch(mode){
  case 1: { u64 b0=rbelow(R,P0-64), b1=rbelow(R,P1-64); for(int i=0;i<Q0;i++) ADD0(b0+i); for(int i=0;i<Q1;i++) ADD1(b1+i); } break; // clusters
  case 2: for(int i=0;i<Q0;i++) ADD0(i); for(int i=0;i<Q1;i++) ADD1(i); break;                       // lowest positions
  case 3: while(n0<Q0) ADD0(rbelow(R,1<<11)); while(n1<Q1) ADD1(rbelow(R,256)); break;                // low positions (vanish on mixed)
  case 4: { for(int g=0;g<5;g++){ u64 b=rbelow(R,P0>>3)<<3; for(int i=0;i<8;i++) ADD0(b+i);} } break;  // alias octets level 0
  case 5: { while(n1<Q1) ADD1(rbelow(R,1<<15)); for(int i=0;i<Q1;i++) ADD0(8*idx1[i]+rbelow(R,8)); } break; // related p>>3 = q
  case 6: { u64 b1=(rbelow(R,P1>>5)|8)<<5, b0=(rbelow(R,P0>>6)|32)<<6; while(n1<Q1) ADD1(b1+rbelow(R,32)); while(n0<Q0) ADD0(b0+rbelow(R,64)); } break; // cosets
  case 7: for(int i=0;i<Q0;i++) ADD0((1<<11)+i); for(int i=0;i<Q1;i++) ADD1(256+i); break;           // first high positions
  case 8: { u64 b1=(rbelow(R,1<<10)|8)<<5; while(n1<Q1) ADD1(b1+rbelow(R,32)); for(int i=0;i<Q1;i++) ADD0(8*idx1[i]+(i&7)); u64 b=8*b1; while(n0<Q0) ADD0(b+rbelow(R,256)); } break; // related + coset
  case 9: for(int i=0;i<Q0;i++) ADD0(P0-1-i); for(int i=0;i<Q1;i++) ADD1(P1-1-i); break;              // top positions
  case 10: { for(int i=0;i<19;i++) ADD0(i); for(int i=0;i<14;i++) ADD1(i); } break;                   // half lowest, half random
  case 11: { for(int i=0;i<Q0;i++) ADD0((u64)i<<3); for(int i=0;i<Q1;i++) ADD1(i); } break;          // p = 8 i (X_{8k}(alpha_p) = X_k(beta_i) for i<2), q = i
  case 12: { for(int i=0;i<24;i++) ADD1(i); } break;                                                  // 24 lowest level-1 positions + random
  case 13: { u64 b=rbelow(R,P0>>12)<<12; while(n0<Q0) ADD0(b+rbelow(R,1<<12)); u64 c=rbelow(R,P1>>9)<<9; while(n1<Q1) ADD1(c+rbelow(R,1<<9)); } break; // same top bits
  case 14: { for(int i=0;i<Q0;i++) ADD0(1ULL<<(i%18) | (u64)(i/18)<<1 | (i>=18? 1ULL<<17:0)); for(int i=0;i<Q1;i++) ADD1(1ULL<<(i%17) | (i>=17? 3:0)); } break; // sparse bit patterns
  case 15: { u64 b1=(rbelow(R,1<<10)|8)<<5; for(int c=0;c<7;c++) for(int r=0;r<4;r++) ADD1(b1+4*c+r);                 // level 1: 7 full 4-cosets inside a 32-coset (d_pos candidates of weight 16)
             u64 C0=(rbelow(R,1<<7)|4)<<6; for(int c=0;c<9;c++) for(int r=0;r<4;r++) ADD0(8*(C0+4*c+r)+rbelow(R,8)); } break; // level 0: 9 full 4-cosets of classes p>>3
  case 16: { u64 b1=(rbelow(R,1<<10)|8)<<5; for(int c=0;c<7;c++) for(int r=0;r<4;r++) ADD1(b1+4*c+r); for(int i=0;i<Q1;i++) ADD0(8*idx1[i]+(i&7)); } break; // 7 full 4-cosets, level 0 related
  case 17: { u64 c0=(rbelow(R,1<<10)|8)<<5; for(int i=0;i<32;i++) ADD0(8*(c0+i)+rbelow(R,8)); for(int i=0;i<16;i++) ADD1(i); } break; // level 0: a full 32-coset of classes p>>3 (>= 2^8); level 1: q = 0..15. d_pos = 7 (note 5.3)
  case 18: { u64 c0=(rbelow(R,1<<10)|8)<<5; for(int i=0;i<32;i++) ADD0(8*(c0+i)+rbelow(R,8)); } break; // level 0: a full 32-coset of classes, level 1 random: d_pos <= 8
  default: break; }
  while(n0<Q0) ADD0(rbelow(R,P0)); while(n1<Q1) ADD1(rbelow(R,P1));
}
static void gen_mixer(rng*R){ // ideal law: per final lane a uniform injection of the mixed positions into the 3048 candidates
  for(int j=0;j<N;j++){ pi_of[j]=-1; sc_of[j]=G0(); }
  int cand[PADS];
  for(int lam=0;lam<128;lam++){ int n=0; for(int p=0;p<PADS;p++) if(p%128!=lam) cand[n++]=p;
    for(int i=0;i<NMB;i++){ int k=i+(int)rbelow(R,n-i); int t=cand[i]; cand[i]=cand[k]; cand[k]=t; int j=FB+lam+128*i; pi_of[j]=cand[i]; sc_of[j]=rgfnz(R); } }
}
static void gen_challenges(rng*R){
  for(int i=0;i<2;i++) hz[i]=rgf(R); for(int i=0;i<3;i++) g0[i]=rgf(R);
  for(int f=0;f<7;f++){ for(int i=0;i<fs[f];i++) pts[f][i]=rgf(R); xf[f]=rgfnz(R); for(int i=0;i<=fs[f];i++) gam[f][i]=rgf(R); }
  for(int i=0;i<2;i++) pinz[i]=rgf(R); for(int i=0;i<3+Q0;i++) gsw[i]=rgf(R);
}
static void set_geometry(int data){ DATA=data; START=N-DATA; FB=START-START%128; KB=FB/128; NMB=NBLK-KB; NU=PADS+(N-FB); if(FB<PADS) DIE("layout\n"); }

// ---------------- reserve / matching design of Theorem M
// reserve: (a,l) with a<63 and l in {0,8..15}, or a<58 and l in 1..7   (973 pads)
static inline int in_reserve(int pad){ int a=pad>>4,l=pad&15; return (l==0||l>=8)? a<63 : a<58; }
static int *adjst,*adj; static int nleft; static int *matchL,*matchR,*matchCoord,*adjcoord; static char *seen;
static int try_aug(int u){ for(int e=adjst[u];e<adjst[u+1];e++){ int v=adj[e]; if(seen[v]) continue; seen[v]=1;
    if(matchR[v]<0||try_aug(matchR[v])){ matchR[v]=u; matchL[u]=v; matchCoord[u]=adjcoord[e]; return 1; } } return 0; }
// left vertices: pad words 63..191 (index a-63), then mixed words (KB*8 .. 4095) -> index 129 + (a - 8*KB)
static int nmw;
static int build_matching(int *unc,int maxunc){
  nmw=8*NMB; nleft=129+nmw; adjst=malloc((nleft+1)*sizeof(int)); adj=malloc((size_t)nleft*16*sizeof(int)); adjcoord=malloc((size_t)nleft*16*sizeof(int));
  matchL=malloc(nleft*sizeof(int)); matchR=malloc(PADS*sizeof(int)); matchCoord=malloc(nleft*sizeof(int)); seen=malloc(PADS);
  int ne=0;
  for(int u=0;u<nleft;u++){ adjst[u]=ne; if(u<129){ int a=63+u; for(int l=0;l<16;l++){ adj[ne]=16*a+l; adjcoord[ne]=16*a+l; ne++; } }
    else { int a=8*KB+(u-129); for(int l=0;l<16;l++){ int j=16*a+l; int pd=pi_of[j]; if(!in_reserve(pd)){ adj[ne]=pd; adjcoord[ne]=j; ne++; } } } }
  adjst[nleft]=ne; for(int u=0;u<nleft;u++) matchL[u]=-1; for(int v=0;v<PADS;v++) matchR[v]=-1;
  int def=0,nu=0;
  for(int u=0;u<nleft;u++){ memset(seen,0,PADS); if(!try_aug(u)){ def++; if(unc&&nu<maxunc) unc[nu++]=u; } }
  return def;
}
// ---------------- chosen sources and O_s rows
static gf chosen_z(int s){ if(s<2) return hz[s]; if(s<10) return pts[(s-2)/2][(s-2)%2]; return pts[4][s-10]; }
static int chosen_lvl(int s){ if(s<2) return 0; if(s<10) return (s-2)/2+1; return 5; }
static gf *OU[13];
static void build_O(void){ gf*u=gvec(N),*o=gvec(N),*Xa=gvec(1<<16);
  for(int s=0;s<13;s++){ int L=chosen_lvl(s); gf z=chosen_z(s); int len=N>>L;
    if(L==0){ gf z16=z; for(int i=0;i<4;i++) z16=gsq(z16); basis_at(z16,12,Xa); gf zp=G1(); for(int l=0;l<16;l++){ for(int a=0;a<NW;a++) u[16*a+l]=gmul(zp,Xa[a]); zp=gmul(zp,z);} }
    else if(L==1){ gf z8=z; for(int i=0;i<3;i++) z8=gsq(z8); basis_at(z8,12,Xa); gf zp=G1(); for(int c=0;c<8;c++){ for(int a=0;a<NW;a++) u[8*a+c]=gmul(zp,Xa[a]); zp=gmul(zp,z);} }
    else basis_at(z,LOGN-L,u);
    for(int i=0;i<len;i++) o[i]=(i&1)? u[i-1] : G0();
    if(!OU[s]) OU[s]=gvec(NU); pull(o,L,OU[s]); }
  free(u); free(o); free(Xa); }
// ---------------- slice vectors
// word slices on a<na: 25 challenge then 38 positional (column-major: out[v*na+a])
static void word_slices(gf*out,int na){ gf S[LOGMAX]; int v=0;
  for(int t=0;t<2;t++){ gf z=hz[t]; for(int i=0;i<4;i++) z=gsq(z); sub_at(z,S,16); for(int a=0;a<na;a++) out[v*na+a]=Xn(S,a); v++; }
  for(int i=0;i<6;i++){ gf z=pts[0][i]; for(int k=0;k<3;k++) z=gsq(z); sub_at(z,S,16); for(int a=0;a<na;a++) out[v*na+a]=Xn(S,a); v++; }
  for(int f=1;f<4;f++) for(int i=0;i<fs[f];i++){ sub_at(pts[f][i],S,16); for(int a=0;a<na;a++) out[v*na+a]=Xn(S,(u64)a<<(3-f)); v++; }
  for(int p=0;p<Q0;p++){ sub_at(GF(idx0[p],0),S,16); for(int a=0;a<na;a++) out[v*na+a]=Xn(S,a); v++; } }
// block slices on all 512 blocks: 42 challenge, then 38 level-0 positional, then 28 level-1 positional: out[v*512+k]
static void block_slices(gf*out){ gf S[LOGMAX]; int v=0;
  #define BS(z,sh) do{ sub_at((z),S,16); for(int k=0;k<NBLK;k++) out[v*NBLK+k]=Xn(S,(u64)k<<(sh)); v++; }while(0)
  for(int t=0;t<2;t++){ gf z=hz[t]; for(int i=0;i<4;i++) z=gsq(z); BS(z,3); }
  for(int i=0;i<6;i++){ gf z=pts[0][i]; for(int k=0;k<3;k++) z=gsq(z); BS(z,3); }
  for(int i=0;i<6;i++) BS(pts[1][i],5); for(int i=0;i<6;i++) BS(pts[2][i],4); for(int i=0;i<5;i++) BS(pts[3][i],3);
  for(int t=0;t<2;t++) BS(pinz[t],3);
  for(int i=0;i<5;i++) BS(pts[4][i],2); for(int i=0;i<5;i++) BS(pts[5][i],1); for(int i=0;i<5;i++) BS(pts[6][i],0);
  if(v!=42) DIE("bs\n");
  for(int p=0;p<Q0;p++) BS(GF(idx0[p],0),3); for(int q=0;q<Q1;q++) BS(GF(idx1[q],0),0); }
// rank of selected vectors (rows = vectors) restricted to selected columns of a table tab[v*stride+col]
static int rank_sel(const gf*tab,int stride,const int*vs,int nv,const int*cols,int ncol,int*pre){
  gf**M=malloc(nv*sizeof(gf*)); for(int i=0;i<nv;i++){ M[i]=gvec(ncol); for(int j=0;j<ncol;j++) M[i][j]=tab[(size_t)vs[i]*stride+cols[j]]; }
  int r=rank_elim(M,nv,ncol,pre); free_rows(M,nv); return r; }
// positional certificate: largest tau in tries such that P (66 positional block slices on K_U) has no nonzero element
// supported inside any tau of the 11 groups of mixed blocks. Returns certified lower bound for d_pos (tau+1), 1 if none.
static int ngrp=11, NSEL=0;
static int pos_cert(const gf*bs,int *rankP){ int vs[66]; for(int i=0;i<66;i++) vs[i]=42+i; int cols[NBLK]; int nc=0; int nsel=NSEL?NSEL:NMB;
  for(int k=0;k<24;k++) cols[nc++]=k; for(int k=KB;k<NBLK;k++) cols[nc++]=k; int rP=rank_sel(bs,NBLK,vs,66,cols,nc,NULL); if(rankP)*rankP=rP;
  int gsz=(nsel+ngrp-1)/ngrp; int best=0;
  for(int tau=ngrp-1;tau>=0;tau--){ // remove tau groups of K_sel = [KB,KB+nsel)
    if(24+(ngrp-tau)*gsz-(ngrp*gsz-nsel) < rP) continue; int ok=1;
    for(unsigned mask=0;mask<(1u<<ngrp)&&ok;mask++){ if(__builtin_popcount(mask)!=tau) continue; nc=0; for(int k=0;k<24;k++) cols[nc++]=k;
      for(int k=KB;k<KB+nsel;k++){ int g=(k-KB)/gsz; if(!((mask>>g)&1)) cols[nc++]=k; }
      if(rank_sel(bs,NBLK,vs,66,cols,nc,NULL)!=rP) ok=0; }
    if(ok){ best=tau+1; break; } }
  return best; }
// force a mixed word (word index a) to be dead: all 16 pads moved into the reserve (keeps per-lane injectivity)
static void force_dead(int a,const char*forced,rng*R){ for(int l=0;l<16;l++){ int j=16*a+l; if(in_reserve(pi_of[j])) continue; int lam=j&127;
    for(int tries=0;tries<100000;tries++){ int i=(int)rbelow(R,NMB); int j2=FB+lam+128*i; if(forced[j2>>4]) continue; if(!in_reserve(pi_of[j2])) continue;
      int t=pi_of[j]; pi_of[j]=pi_of[j2]; pi_of[j2]=t; break; }
    if(!in_reserve(pi_of[j])) DIE("force_dead failed\n"); } }
static void load_dump(const char*fn,gf**MHp,int*nrh){ FILE*fp=fopen(fn,"rb"); if(!fp) DIE("open %s\n",fn); char magic[8]; if(fread(magic,8,1,fp)!=1||memcmp(magic,"HNKX4",5)) DIE("magic\n");
  #define RDU() ({u64 x_; if(fread(&x_,8,1,fp)!=1) DIE("eof\n"); x_;})
  #define RDF() ({u64 x_[2]; if(fread(x_,8,2,fp)!=2) DIE("eof\n"); GF(x_[0],x_[1]);})
  int logn=RDU(), ll0=RDU(), ll1=RDU(); int data=RDU(); int pads=RDU(); int start=RDU(); int fb=RDU(); int fl=RDU(); u64 P0=RDU(), P1=RDU(); int nb=RDU(), lp=RDU(); int nf=RDU();
  if(logn!=LOGN||ll0!=4||ll1!=3||fl!=128||nb!=2||lp!=2||nf!=7||pads!=PADS||P0!=(1u<<18)||P1!=(1u<<17)) DIE("geometry\n");
  for(int i=0;i<7;i++) if((int)RDU()!=fs[i]) DIE("fs\n");
  set_geometry(data); if(start!=START||fb!=FB) DIE("layout mismatch\n");
  pi_of=malloc(N*sizeof(int)); sc_of=gvec(N); qv=gvec(DATA); for(int j=0;j<N;j++) pi_of[j]=-1;
  int nmix=RDU(); if(nmix!=N-FB) DIE("nmix\n"); for(int i=0;i<nmix;i++){ int pos=RDU(), pad=RDU(); gf s=RDF(); pi_of[pos]=pad; sc_of[pos]=s; }
  for(int i=0;i<DATA;i++) qv[i]=RDF();
  int nch=RDU(); if(nch!=138) DIE("nchal\n"); gf ch[138]; for(int i=0;i<138;i++) ch[i]=RDF();
  if((int)RDU()!=Q0) DIE("q0\n"); for(int i=0;i<Q0;i++) idx0[i]=RDU(); if((int)RDU()!=Q1) DIE("q1\n"); for(int i=0;i<Q1;i++) idx1[i]=RDU();
  int nr=RDU(); (void)RDU(); gf*MH=gvec((size_t)nr*PADS); for(size_t i=0;i<(size_t)nr*PADS;i++) MH[i]=RDF(); fclose(fp); *MHp=MH; *nrh=nr;
  int c=0; hz[0]=ch[c++]; hz[1]=ch[c++]; for(int i=0;i<3;i++) g0[i]=ch[c++];
  for(int f=0;f<4;f++){ for(int i=0;i<fs[f];i++) pts[f][i]=ch[c++]; xf[f]=ch[c++]; for(int i=0;i<=fs[f];i++) gam[f][i]=ch[c++]; }
  pinz[0]=ch[c++]; pinz[1]=ch[c++]; for(int i=0;i<3+Q0;i++) gsw[i]=ch[c++];
  for(int f=4;f<7;f++){ for(int i=0;i<fs[f];i++) pts[f][i]=ch[c++]; xf[f]=ch[c++]; for(int i=0;i<=fs[f];i++) gam[f][i]=ch[c++]; }
  if(c!=138) DIE("chal order\n"); }

int main(int argc,char**argv){
  setvbuf(stdout,NULL,_IOLBF,0);
  { gf a=GF(0x123456789abcdef1ULL,0xfedcba9876543217ULL), b=GF(0x0f1e2d3c4b5a6978ULL,0x8796a5b4c3d2e1f0ULL);
    for(int i=0;i<3000;i++){ gf c=gmul(a,b); if(!geq(c,gmul_ref(a,b))) DIE("field self test\n"); a=gadd(c,b); b=gadd(gsq(b),GF(i,i*77+1)); }
    gf y=G1(); for(int i=0;i<128;i++) y=gmul(y,GF(2,0)); if(!geq(y,GF(0x87,0))) DIE("X^128\n"); if(!geq(gmul(a,ginv(a)),G1())) DIE("inv\n"); }
  basis_init();
  if(argc<2) DIE("usage: cv mode ...\n");
  const char*mode=argv[1];
  int data=30916, posmode=0, count=1, full=0, dead=0, deadsame=0, kernel=0, uexact=0, deadres=-1, deadlanes=1; u64 seed=1; const char*dumpfn=NULL; int zeroq=0;
  for(int i=2;i<argc;i++){ if(!strncmp(argv[i],"data=",5)) data=atoi(argv[i]+5); else if(!strncmp(argv[i],"pos=",4)) posmode=atoi(argv[i]+4); else if(!strncmp(argv[i],"n=",2)) count=atoi(argv[i]+2);
    else if(!strncmp(argv[i],"seed=",5)) seed=strtoull(argv[i]+5,0,10); else if(!strncmp(argv[i],"full=",5)) full=atoi(argv[i]+5); else if(!strncmp(argv[i],"dead=",5)) dead=atoi(argv[i]+5);
    else if(!strncmp(argv[i],"deadsame=",9)) deadsame=atoi(argv[i]+9); else if(!strncmp(argv[i],"kernel=",7)) kernel=atoi(argv[i]+7); else if(!strncmp(argv[i],"uexact=",7)) uexact=atoi(argv[i]+7);
    else if(!strncmp(argv[i],"dump=",5)) dumpfn=argv[i]+5; else if(!strncmp(argv[i],"grp=",4)) ngrp=atoi(argv[i]+4); else if(!strncmp(argv[i],"zeroq=",6)) zeroq=atoi(argv[i]+6); else if(!strncmp(argv[i],"nsel=",5)) NSEL=atoi(argv[i]+5); else if(!strncmp(argv[i],"deadres=",8)) deadres=atoi(argv[i]+8); else if(!strncmp(argv[i],"deadlanes=",10)) deadlanes=atoi(argv[i]+10); else DIE("arg %s\n",argv[i]); }
  if(!strcmp(mode,"poscert")){ // positional certificate on many position sets (no transcript needed)
    set_geometry(data); gf*bs=gvec((size_t)108*NBLK); int hist[16]={0}; int minr=99,maxr=0; rng R;
    for(int it=0;it<count;it++){ rseed(&R,seed+it); gen_challenges(&R); gen_positions(&R,posmode); block_slices(bs); int rP; int d=pos_cert(bs,&rP); hist[d]++; if(rP<minr)minr=rP; if(rP>maxr)maxr=rP;
      if(d<9){ printf("LOWCERT seed %llu pos=%d rankP %d cert d_pos>=%d\n",(unsigned long long)(seed+it),posmode,rP,d); } }
    printf("poscert data=%d pos=%d seeds %llu..+%d groups=%d: rank P on K_U min %d max %d; certified d_pos >= d histogram:",data,posmode,(unsigned long long)seed,count,ngrp,minr,maxr); for(int d=0;d<=ngrp;d++) printf(" [%d]=%d",d,hist[d]); printf("\n"); return 0; }
  if(!strcmp(mode,"w16")){ // check of the 16-block positional codeword of note 5.3 (position family 16)
    set_geometry(data); gf*bs=gvec((size_t)108*NBLK); rng R;
    for(int it=0;it<count;it++){ rseed(&R,seed+it); gen_challenges(&R); gen_positions(&R,16); block_slices(bs); int vs[66]; for(int i=0;i<66;i++) vs[i]=42+i;
      int cols[NBLK]; int nc=0; for(int k=0;k<24;k++) cols[nc++]=k; for(int k=KB;k<NBLK;k++) cols[nc++]=k; int rP=rank_sel(bs,NBLK,vs,66,cols,nc,NULL);
      printf("w16 seed %llu: rank P on K_U %d ;",(unsigned long long)(seed+it),rP);
      for(int lo=0;lo<4;lo++){ nc=0; int rem=0; for(int k=0;k<24;k++) cols[nc++]=k; for(int k=KB;k<NBLK;k++){ int kh=k>>2; if((k&3)==lo&&((kh&7)>=6)){ rem++; continue; } cols[nc++]=k; }
        int r2=rank_sel(bs,NBLK,vs,66,cols,nc,NULL); printf(" k mod 4 = %d: remove %d blocks -> rank %d ;",lo,rem,r2);
        // and removing only 15 of them (drop the first) must not lose rank if the support is exactly these 16
        nc=0; int first=1,rem2=0; for(int k=0;k<24;k++) cols[nc++]=k; for(int k=KB;k<NBLK;k++){ int kh=k>>2; if((k&3)==lo&&((kh&7)>=6)){ if(first){ first=0; cols[nc++]=k; continue; } rem2++; continue; } cols[nc++]=k; }
        printf(" remove %d -> rank %d ;",rem2,rank_sel(bs,NBLK,vs,66,cols,nc,NULL)); }
      printf("\n"); }
    return 0; }
  if(!strcmp(mode,"w7")){ // positional codewords of note 5.3 for the families 17/18: blocks kappa0 + 32 h
    set_geometry(data); gf*bs=gvec((size_t)108*NBLK); rng R;
    for(int it=0;it<count;it++){ rseed(&R,seed+it); gen_challenges(&R); gen_positions(&R,posmode); block_slices(bs); int vs[66]; for(int i=0;i<66;i++) vs[i]=42+i;
      int cols[NBLK]; int nc=0; for(int k=0;k<24;k++) cols[nc++]=k; for(int k=KB;k<NBLK;k++) cols[nc++]=k; int rP=rank_sel(bs,NBLK,vs,66,cols,nc,NULL);
      printf("w7 pos=%d seed %llu: rank P on K_U %d ; residue kappa0: (blocks removed -> rank ; one fewer removed -> rank):",posmode,(unsigned long long)(seed+it),rP);
      for(int lo=0;lo<32;lo++){ nc=0; int rem=0; for(int k=0;k<24;k++) cols[nc++]=k; for(int k=KB;k<NBLK;k++){ if((k&31)==lo){ rem++; continue; } cols[nc++]=k; }
        int r2=rank_sel(bs,NBLK,vs,66,cols,nc,NULL);
        nc=0; int first=1; for(int k=0;k<24;k++) cols[nc++]=k; for(int k=KB;k<NBLK;k++){ if((k&31)==lo){ if(first){ first=0; cols[nc++]=k; } continue; } cols[nc++]=k; }
        int r3=rank_sel(bs,NBLK,vs,66,cols,nc,NULL); printf(" %d:(%d->%d;%d->%d)",lo,rem,r2,rem-1,r3); }
      printf("\n"); }
    return 0; }
  gf*MH=NULL; int nrh=0;
  if(dumpfn){ load_dump(dumpfn,&MH,&nrh); count=1; }
  else { set_geometry(data); pi_of=malloc(N*sizeof(int)); sc_of=gvec(N); qv=gvec(DATA); }
  int generic_expected=NV-(KB-24)-33-1;
  printf("# geometry N=2^16 pads %d data %d start %d first_block %d (block %d) mixed blocks %d |U|=%d ; generic rank_U(V)=%d, target rank(VG)=%d ; threads %d\n",PADS,DATA,START,FB,KB,NMB,NU,generic_expected+1,generic_expected,omp_get_max_threads());
  gf **VG=malloc(NV*sizeof(gf*)); for(int i=0;i<NV;i++) VG[i]=gvec(PADS);
  int order[NV+13]; int nnc=0; for(int pass=0;pass<2;pass++) ; 
  long nfail=0,nok=0;
  for(int it=0;it<count;it++){ rng R; u64 sd=seed+it;
    if(!dumpfn){ rseed(&R,sd); gen_challenges(&R); gen_positions(&R,posmode); gen_mixer(&R); for(int i=0;i<DATA;i++) qv[i]=zeroq?G0():rgf(&R);
      if(deadres>=0){ char*forced=calloc(NW,1); for(int k=KB;k<NBLK;k++) if((k&31)==deadres) for(int lq=0;lq<deadlanes;lq++) forced[8*k+lq]=1; for(int a=0;a<NW;a++) if(forced[a]) force_dead(a,forced,&R); free(forced); }
      if(dead||deadsame){ char*forced=calloc(NW,1); int k=dead?dead:deadsame; int a0=8*KB+8*(int)rbelow(&R,NMB);
        for(int d=0;d<k;d++){ int a; if(deadsame) a=a0+d; else do a=8*KB+(int)rbelow(&R,8*NMB); while(forced[a]); forced[a]=1; }
        for(int a=0;a<NW;a++) if(forced[a]) force_dead(a,forced,&R); free(forced); } }
    build_rows();
    nnc=0; for(int i=0;i<NV;i++) if(isnc[i]) order[nnc++]=i; int no=nnc; for(int k=0;k<14;k++) order[no++]=coef_idx[k];
    #pragma omp parallel for schedule(dynamic,16)
    for(int i=0;i<NV;i++) applyG(VU[i],VG[i]);
    if(MH){ long bad=0; if(nrh!=NV) DIE("harness rows %d\n",nrh); for(int i=0;i<NV;i++) for(int p=0;p<PADS;p++) if(!geq(VG[i][p],MH[(size_t)i*PADS+p])) bad++;
      printf("VALIDATE own rows o G against the real prover's harness matrix (%d x %d entries): %ld mismatches\n",NV,PADS,bad); }
    int *pre=malloc((NV+14)*sizeof(int));
    gf**M=copy_rows(VG,order,NV,PADS,NULL); int a=rank_elim(M,NV,PADS,pre); int a_nc=pre[nnc]; free_rows(M,NV);
    // positional certificate
    gf*bs=gvec((size_t)108*NBLK); block_slices(bs); int rP; int dcert=pos_cert(bs,&rP);
    int rU_nc=-1,rU_V=-1;
    int isgeneric=(a==generic_expected);
    if(uexact||(!isgeneric)){ gf**sel=malloc(NV*sizeof(gf*)); for(int i=0;i<NV;i++) sel[i]=VU[order[i]]; rU_nc=exact_rank_U(sel,nnc); rU_V=exact_rank_U(sel,NV); free(sel); }
    else { rU_V=generic_expected+1; rU_nc=generic_expected-13; } // squeeze: 279-type identities are proved, rank(VG)<=rank_U(V)-1
    int ok=(a==rU_V-1)&&(a_nc==rU_nc)&&(rU_V==rU_nc+14);
    printf("seed %llu pos=%d dead=%d: rank(ncG)=%d rank(VG)=%d ; rank_U(nc)=%d rank_U(V)=%d (%s) ; rankP=%d cert d_pos>=%d ; CV %s\n",(unsigned long long)sd,posmode,dead?dead:deadsame,a_nc,a,rU_nc,rU_V,(uexact||!isgeneric)?"exact: sketch + verified kernel":"squeeze",rP,dcert,ok?"holds":"VIOLATED");
    if(ok) nok++; else nfail++;
    if(full){ // step checks of the proof
      build_O(); gf**TU=malloc((nnc+13+14)*sizeof(gf*)); for(int i=0;i<nnc;i++) TU[i]=VU[order[i]]; for(int s=0;s<13;s++) TU[nnc+s]=OU[s]; for(int k=0;k<14;k++) TU[nnc+13+k]=VU[coef_idx[k]];
      int nT=nnc+13;
      int rUnc=exact_rank_U(TU,nnc), rUT=exact_rank_U(TU,nT), rUTV=exact_rank_U(TU,nT+14);
      printf("  [5.1] rank_U(nc)=%d rank_U(T=nc+O)=%d (+%d) rank_U(T+coef)=%d\n",rUnc,rUT,rUT-rUnc,rUTV);
      gf**TG=malloc(nT*sizeof(gf*)); for(int i=0;i<nT;i++){ TG[i]=gvec(PADS); applyG(TU[i],TG[i]); } int rTG=rank_elim(TG,nT,PADS,NULL); free_rows(TG,nT);
      int unc[64]; int def=build_matching(unc,64); int *cols=malloc(PADS*sizeof(int)); int ns=0; for(int p=0;p<PADS;p++) if(in_reserve(p)) cols[ns++]=p; int nres=ns;
      char *clus=calloc(PADS,1); for(int i=0;i<nres;i++) clus[cols[i]]=1; int tv=1;
      for(int u=0;u<nleft;u++) if(matchL[u]>=0){ int j=matchCoord[u]; int cl=j<PADS? j : pi_of[j]; if(clus[cl]) tv=0; clus[cl]=1; cols[ns++]=ucol(j); }
      int badblocks=0, deadblock=0; { char bb[NBLK]={0}; int cnt[NBLK]={0}; for(int i=0;i<def&&i<64;i++){ int u=unc[i]; int a_=u<129? 63+u : 8*KB+(u-129); bb[a_>>3]=1; cnt[a_>>3]++; } for(int k=0;k<NBLK;k++){ badblocks+=bb[k]; if(cnt[k]==8) deadblock=1; } }
      gf**MS=copy_rows(TU,NULL,nT,ns,cols); int rTS=rank_elim(MS,nT,ns,NULL); free_rows(MS,nT);
      printf("  [M] reserve %d pads; left %d (129 pad words + %d mixed words); matching deficiency t=%d (blocks with an uncovered word %d, dead block %d); |Sigma|=%d transversal %s ; rank(T|Sigma)=%d vs rank_U(T)=%d : %s ; rank(TG)=%d ; rank(VG)=%d\n",
        nres,nleft,nmw,def,badblocks,deadblock,ns,tv?"yes":"NO",rTS,rUT,rTS==rUT?"equal":"LOSS",rTG,a);
      // challenge conditions
      { gf*ws=gvec(63*63); word_slices(ws,63); int vs[63],cs[63]; for(int i=0;i<63;i++){vs[i]=i;cs[i]=i;} int rA=rank_sel(ws,63,vs,63,cs,63,NULL);
        int v7[58]; int n7=0; for(int i=0;i<20;i++) v7[n7++]=i; for(int i=25;i<63;i++) v7[n7++]=i; int rA7=rank_sel(ws,63,v7,58,cs,58,NULL); free(ws);
        // (B*): 42 challenge block slices independent modulo P on S' = pad blocks + first 84 mixed blocks with all 8 words covered
        char bb[NBLK]={0}; for(int i=0;i<def&&i<64;i++){ int u=unc[i]; int a_=u<129? 63+u : 8*KB+(u-129); bb[a_>>3]=1; }
        int sc[NBLK]; int nsc=0; for(int k=0;k<24;k++) sc[nsc++]=k; for(int k=KB;k<NBLK&&nsc<108;k++) if(!bb[k]) sc[nsc++]=k;
        int vb[108]; for(int i=0;i<66;i++) vb[i]=42+i; for(int i=0;i<42;i++) vb[66+i]=i; int pr[109]; int rB=rank_sel(bs,NBLK,vb,108,sc,nsc,pr);
        // (B7) as in r3k-rederive: K' = pad blocks + first 84 mixed; 7 chosen slices independent modulo the other 101
        int kp[108]; int nk=0; for(int k=0;k<24;k++) kp[nk++]=k; for(int k=KB;k<KB+84;k++) kp[nk++]=k; int seven[7]={20,21,26,27,33,34,35}; // fold2 pts 0,1; fold3 pts 0,1; fold4 pts 0,1,2
        int vo[108]; int n=0; for(int i=0;i<108;i++){ int is7=0; for(int t=0;t<7;t++) if(seven[t]==i) is7=1; if(!is7) vo[n++]=i; } for(int t=0;t<7;t++) vo[n++]=seven[t];
        int pr2[109]; rank_sel(bs,NBLK,vo,108,kp,nk,pr2);
        printf("  [cond] (A) rank of 63 word slices on [0,63): %d ; (A7) 58 slices on [0,58): %d ; (B*) on S' (%d blocks, max %d): rank P|S'=%d, the 42 challenge slices add %d ; (B7): S' rank %d, the 7 add %d\n",rA,rA7,nsc,sc[nsc-1],pr[66],rB-pr[66],pr2[101],pr2[108]-pr2[101]); }
      free(cols); free(clus); free(TU);
    }
    if(kernel){ // left kernel of VG and the check lambda V |data in F q
      int W=PADS+NV; gf**A=malloc(NV*sizeof(gf*)); for(int i=0;i<NV;i++){ A[i]=gvec(W); memcpy(A[i],VG[i],(size_t)PADS*16); A[i][PADS+i]=G1(); }
      int nk=0; int *kr=malloc(NV*sizeof(int));
      for(int i=0;i<NV;i++){ gf*ri=A[i]; int p=-1; for(int j=0;j<PADS;j++) if(!gz(ri[j])){p=j;break;} if(p<0){ kr[nk++]=i; continue; } gf inv=ginv(ri[p]);
        #pragma omp parallel for schedule(dynamic,8)
        for(int k=i+1;k<NV;k++){ gf c=A[k][p]; if(gz(c)) continue; c=gmul(c,inv); for(int j=p;j<W;j++) A[k][j]=gadd(A[k][j],gmul(c,ri[j])); } }
      long nzero=0,nprop=0,nbad=0,nfill=0;
      #pragma omp parallel for schedule(dynamic,1) reduction(+:nzero,nprop,nbad,nfill)
      for(int t=0;t<nk;t++){ const gf*lam=A[kr[t]]+PADS; gf*w=gvec(NU); for(int i=0;i<NV;i++){ gf c=lam[i]; if(gz(c)) continue; const gf*v=VU[i]; int ka=kind[i];
          if(ka==K_FINAL){ int k0=rowinfo[i][0]; if(k0>=24&&k0<KB) continue; int c0=ucol(128*k0); for(int j=c0;j<c0+128;j++) w[j]=gadd(w[j],gmul(c,v[j])); }
          else if(ka==K_OPEN0){ int l0=rowinfo[i][1]; for(int a=0;a<NW;a++){ int j=ucol(16*a+l0); if(j>=0) w[j]=gadd(w[j],gmul(c,v[j])); } }
          else for(int j=0;j<NU;j++) w[j]=gadd(w[j],gmul(c,v[j])); }
        // data coordinates: columns PADS+(START-FB)+i ; filler columns PADS..PADS+(START-FB)
        const gf*wd=w+PADS+(START-FB); int i0=-1; for(int i=0;i<DATA;i++) if(!gz(qv[i])){i0=i;break;}
        int allz=1; for(int i=0;i<DATA;i++) if(!gz(wd[i])){allz=0;break;}
        if(allz) nzero++; else { int prop=(i0>=0); if(prop){ gf c=gmul(wd[i0],ginv(qv[i0])); for(int i=0;i<DATA;i++) if(!geq(wd[i],gmul(c,qv[i]))){prop=0;break;} } if(prop) nprop++; else nbad++; }
        int fz=1; for(int j=PADS;j<PADS+(START-FB);j++) if(!gz(w[j])) fz=0; for(int j=0;j<PADS;j++) if(!gz(w[j])) fz=0; if(!fz) nfill++;
        free(w); }
      printf("  [kernel] left kernel of VG: dim %d ; lambda V restricted to the data coordinates: zero for %ld, a nonzero multiple of q for %ld, OTHER (a leak) for %ld ; kernel vectors with a nonzero pad/filler part: %ld\n",nk,nzero,nprop,nbad,nfill);
      free_rows(A,NV); free(kr); }
    free(bs); free(pre);
  }
  printf("# summary mode=%s data=%d pos=%d count=%d: CV holds %ld, violated %ld\n",mode,DATA,posmode,count,nok,nfail);
  return 0;
}
