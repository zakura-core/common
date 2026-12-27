// rs-cross: positional core of Theorem M' (own model; arithmetic gf.h copied from cv/rank, self-tested here).
#include <stdio.h>
#include <stdlib.h>
#include "gf.h"
#define LOGMAX 20
static gf NORM[LOGMAX], NINV[LOGMAX];
static void basis_init(void){ for(int i=0;i<LOGMAX;i++){ gf v=GF(1ULL<<i,0); for(int k=0;k<i;k++) v=gmul(v,gadd(v,NORM[k])); NORM[i]=v; NINV[i]=ginv(v);} }
static void sub_at(gf z,gf*S,int log){ gf v=z; for(int i=0;i<log;i++){ S[i]=gmul(v,NINV[i]); v=gmul(v,gadd(v,NORM[i])); } }
static gf Xn(const gf*S,u64 n){ gf r=G1(); for(int b=0;n;b++,n>>=1) if(n&1) r=gmul(r,S[b]); return r; }
static int rank_inplace(gf*M,int R,int C){ // rows R, cols C, row-major
  int rk=0; for(int c=0;c<C&&rk<R;c++){ int p=-1; for(int r=rk;r<R;r++) if(!gz(M[(size_t)r*C+c])){p=r;break;} if(p<0) continue;
    if(p!=rk) for(int j=c;j<C;j++){ gf t=M[(size_t)p*C+j]; M[(size_t)p*C+j]=M[(size_t)rk*C+j]; M[(size_t)rk*C+j]=t; }
    gf iv=ginv(M[(size_t)rk*C+c]);
    for(int r=rk+1;r<R;r++){ gf f=M[(size_t)r*C+c]; if(gz(f)) continue; f=gmul(f,iv); for(int j=c;j<C;j++) M[(size_t)r*C+j]=gadd(M[(size_t)r*C+j],gmul(f,M[(size_t)rk*C+j])); }
    rk++; } return rk; }
int KB=270, NB=512, L0=18, L1=17, Q0=38, Q1=28;
int nblk; int blk[512];
// build generator matrix; cols = (block index i in blk, lane l'); dead[i*8+l']=1 -> column removed when rm=1
static int build_rank(const u64*P,const u64*Q,const gf*e1,const char*dead,int rm){
  int C=0; static int cmap[512*8]; for(int i=0;i<nblk*8;i++){ if(rm&&dead[i]) cmap[i]=-1; else cmap[i]=C++; }
  int R=Q0+Q1*8+nblk; gf*M=aligned_alloc(16,(size_t)R*C*16); memset(M,0,(size_t)R*C*16);
  for(int p=0;p<Q0;p++){ gf S[LOGMAX]; sub_at(GF(P[p],0),S,12); for(int i=0;i<nblk;i++){ gf v=Xn(S,(u64)blk[i]*8); for(int l=0;l<8;l++){ int c=cmap[i*8+l]; if(c>=0) M[(size_t)p*C+c]=gmul(v,Xn(S,l)); } } }
  for(int q=0;q<Q1;q++){ gf S[LOGMAX]; sub_at(GF(Q[q],0),S,9); for(int i=0;i<nblk;i++){ gf v=Xn(S,blk[i]); for(int l=0;l<8;l++){ int c=cmap[i*8+l]; if(c>=0) M[(size_t)(Q0+q*8+l)*C+c]=v; } } }
  for(int i=0;i<nblk;i++) for(int l=0;l<8;l++){ int c=cmap[i*8+l]; if(c>=0) M[(size_t)(Q0+Q1*8+i)*C+c]=e1[l]; }
  int rk=rank_inplace(M,R,C); free(M); return rk; }
// (XF): rank of high slices on mixed blocks; returns rank, sets *n to number of distinct high classes + high q
static int xf_rank(const u64*P,const u64*Q,int*nvec,int*nlev1){
  u64 cls[64]; int nc=0; for(int p=0;p<Q0;p++){ u64 c=P[p]>>3; if(c<256) continue; int f=0; for(int j=0;j<nc;j++) if(cls[j]==c) f=1; if(!f) cls[nc++]=c; }
  int nq=0; u64 qs[64]; for(int q=0;q<Q1;q++) if(Q[q]>=256) qs[nq++]=Q[q];
  int C=NB-KB, R=nc+nq; gf*M=aligned_alloc(16,(size_t)R*C*16);
  for(int j=0;j<nc;j++){ gf S[LOGMAX]; sub_at(GF(cls[j]<<3,0),S,12); for(int k=KB;k<NB;k++) M[(size_t)j*C+k-KB]=Xn(S,(u64)k*8); }
  for(int j=0;j<nq;j++){ gf S[LOGMAX]; sub_at(GF(qs[j],0),S,9); for(int k=KB;k<NB;k++) M[(size_t)(nc+j)*C+k-KB]=Xn(S,k); }
  int rk=rank_inplace(M,R,C); free(M); *nvec=R; *nlev1=nq; return rk; }
static void distinct(rng*r,u64*out,int n,u64 lim){ for(int i=0;i<n;){ u64 x=rbelow(r,lim); int f=0; for(int j=0;j<i;j++) if(out[j]==x) f=1; if(!f) out[i++]=x; } }
int main(int argc,char**argv){
  basis_init(); rng r; rseed(&r,12345);
  for(int i=0;i<3000;i++){ gf a=rgf(&r),b=rgf(&r); if(!geq(gmul(a,b),gmul_ref(a,b))){ printf("SELFTEST FAIL\n"); return 1; } }
  { gf a=rgfnz(&r); if(!geq(gmul(a,ginv(a)),G1())){printf("INV FAIL\n");return 1;} }
  printf("selftest ok (3000 products vs bit-serial, inverse)\n");
  const char*mode=argc>1?argv[1]:"xf"; int n=argc>2?atoi(argv[2]):100; u64 seed=argc>3?strtoull(argv[3],0,10):1; int fam=argc>4?atoi(argv[4]):0; int tdead=argc>5?atoi(argv[5]):6; int lanemode=argc>6?atoi(argv[6]):0;
  if(argc>7) KB=atoi(argv[7]);
  rseed(&r,seed); nblk=0; for(int k=0;k<24;k++) blk[nblk++]=k; for(int k=KB;k<NB;k++) blk[nblk++]=k;
  int fails=0, xffail=0;
  for(int it=0;it<n;it++){
    u64 P[64],Q[64]; distinct(&r,P,Q0,1ULL<<L0); distinct(&r,Q,Q1,1ULL<<L1);
    if(fam==17){ u64 base=(256+rbelow(&r,(1<<15)/32-8)*1)*32; base=(rbelow(&r,1000)+8)*32; for(int i=0;i<32;i++) P[i]=((base+i)<<3)|rbelow(&r,8); for(int i=0;i<16;i++) Q[i]=i; }
    if(fam==2){ P[1]=P[0]^1; }            // one pair in the same class differing in bit 0
    if(fam==3){ P[1]=P[0]^1; P[2]=P[0]^2; P[3]=P[0]^3; } // four in one class
    if(fam==5){ for(int i=0;i<28;i++) Q[i]=P[i]>>3; }     // related p>>3 = q (repeated q possible: artefact)
    if(fam==55){ int ok=0; while(!ok){ distinct(&r,P,Q0,1ULL<<L0); ok=1; for(int i=0;i<28;i++) for(int j=0;j<i;j++) if((P[i]>>3)==(P[j]>>3)) ok=0; } for(int i=0;i<28;i++) Q[i]=P[i]>>3; } // q = class of p, distinct q
    if(fam==6){ u64 b=(rbelow(&r,4000)+16)*32; for(int i=0;i<28;i++) Q[i]=b+i; u64 b0=(rbelow(&r,1000)+8)*32; for(int i=0;i<32;i++) P[i]=(b0+i)<<3; }
    int nv,nq; int xr=xf_rank(P,Q,&nv,&nq); int xfok=(xr==nv); if(!xfok) xffail++;
    if(!strcmp(mode,"xf")){ if(!xfok) printf("XF FAIL it=%d rank=%d of %d\n",it,xr,nv); continue; }
    gf x[3]; for(int i=0;i<3;i++) x[i]=rgfnz(&r); gf e1[8]; e1[0]=G1(); { int len=1; for(int g=0;g<3;g++){ for(int i=0;i<len;i++){ gf hi=gmul(e1[i],x[g]); e1[len+i]=hi; e1[i]=gadd(e1[i],hi);} len*=2; } }
    static char dead[512*8]; memset(dead,0,sizeof dead);
    int placed=0; int lanes_used=0;
    while(placed<tdead){ int i=24+rbelow(&r,nblk-24); int l=rbelow(&r,8);
      if(lanemode==1) l=placed%8;            // all distinct lanes
      if(lanemode==2) l=0;                   // all in lane 0
      if(lanemode==3) l=1+2*(placed%4);      // odd lanes
      if(lanemode==6){ i=24+5; l=placed%8; }  // positive control: all 8 words of one mixed block
      if(fam==17&&lanemode==7){ int k0=3+32*(9+placed/8); i=24+(k0-KB); l=placed%8; } // positive control: all 56 words of the 7 codeword blocks
      if(fam==17&&lanemode>=4&&lanemode<=5){ int k0=3+32*(9+placed); i=24+(k0-KB); l=(lanemode==4)?0:placed%8; }
      if(dead[i*8+l]) continue; dead[i*8+l]=1; placed++; lanes_used|=1<<l; }
    int r_all=build_rank(P,Q,e1,dead,0), r_rm=build_rank(P,Q,e1,dead,1);
    int loss=r_all-r_rm; if(loss) fails++;
    printf("it=%d fam=%d t=%d lanes=%d xf=%d(%d/%d) rank_all=%d rank_live=%d loss=%d\n",it,fam,tdead,__builtin_popcount(lanes_used),xfok,xr,nv,r_all,r_rm,loss);
  }
  printf("SUMMARY mode=%s n=%d fam=%d t=%d lanemode=%d KB=%d xf_fail=%d loss_cases=%d\n",mode,n,fam,tdead,lanemode,KB,xffail,fails);
  return 0; }
