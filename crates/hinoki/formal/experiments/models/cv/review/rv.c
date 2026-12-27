// reviewer: read an x4 dump (public datum + V G as extracted by the harness), own linear algebra.
#include "gfr.h"
static uint8_t *buf; static size_t off;
static uint64_t gu(void){ uint64_t v; memcpy(&v,buf+off,8); off+=8; return v; }
static F gf_(void){ F v; memcpy(&v,buf+off,16); off+=16; return v; }
int main(int argc,char**argv){
  // self test of arithmetic
  for(int i=0;i<20000;i++){ F a=frand(),b=frand(); if(!feq(fmul(a,b),fmul_ref(a,b))){puts("MUL MISMATCH");return 1;} }
  { F a=frand(); if(!feq(fmul(a,finv(a)),fone())){puts("INV FAIL");return 1;} F x={2,0},p=fone(); for(int i=0;i<128;i++)p=fmul(p,x); if(!(p.lo==0x87&&p.hi==0)){puts("POLY FAIL");return 1;} }
  FILE*f=fopen(argv[1],"rb"); fseek(f,0,SEEK_END); size_t len=ftell(f); fseek(f,0,SEEK_SET); buf=malloc(len); if(fread(buf,1,len,f)!=len) return 2; fclose(f);
  off=8; uint64_t h[13]; for(int i=0;i<13;i++) h[i]=gu();
  uint64_t packed_log=h[0],A=h[3],pads=h[4],start=h[5],first_block=h[6],nf=h[12];
  uint64_t fs[16]; for(uint64_t i=0;i<nf;i++) fs[i]=gu();
  uint64_t nm=gu(); uint64_t *mpos=malloc(8*nm),*mpad=malloc(8*nm); F *msc=malloc(16*nm);
  for(uint64_t i=0;i<nm;i++){ mpos[i]=gu(); mpad[i]=gu(); msc[i]=gf_(); }
  F *q=malloc(16*A); for(uint64_t i=0;i<A;i++) q[i]=gf_();
  uint64_t nc=gu(); F*chal=malloc(16*nc); for(uint64_t i=0;i<nc;i++) chal[i]=gf_();
  uint64_t np[2], *pos[2]; for(int l=0;l<2;l++){ np[l]=gu(); pos[l]=malloc(8*np[l]); for(uint64_t i=0;i<np[l];i++) pos[l][i]=gu(); }
  uint64_t n=gu(), harness_rank=gu();
  printf("packed_log=%lu A=%lu pads=%lu start=%lu first_block=%lu mixer=%lu chal=%lu q0=%lu q1=%lu rows=%lu harness_rank=%lu fold_samples=",packed_log,A,pads,start,first_block,nm,nc,np[0],np[1],n,harness_rank);
  for(uint64_t i=0;i<nf;i++) printf("%lu,",fs[i]); puts("");
  // mixer sanity (own check of the two rules and of the range)
  { uint64_t N=1ull<<packed_log; int bad=0; uint64_t maxuse=0; uint64_t *use=calloc(pads,8);
    if(nm!=N-first_block) bad++;
    for(uint64_t i=0;i<nm;i++){ if(mpad[i]>=pads||mpos[i]<first_block||mpos[i]>=N||(mpad[i]%128)==(mpos[i]%128)||fis0(msc[i])) bad++; use[mpad[i]]++; }
    // distinct within lane
    for(int lane=0;lane<128;lane++){ uint8_t *seen=calloc(pads,1); for(uint64_t i=0;i<nm;i++) if(mpos[i]%128==(uint64_t)lane){ if(seen[mpad[i]])bad++; seen[mpad[i]]=1;} free(seen);}
    uint64_t unused=0; for(uint64_t p=0;p<pads;p++){ if(use[p]>maxuse)maxuse=use[p]; if(!use[p])unused++; }
    printf("mixer rule violations=%d max pad uses=%lu unused pads=%lu\n",bad,maxuse,unused); }
  F *M=malloc((size_t)n*pads*16); for(size_t i=0;i<(size_t)n*pads;i++) M[i]=gf_();
  // row classes in wire order: 2 header, per fold (2*fs + 2), after level-0 folds: 2 pins, q0*16 rows; then level-1 folds; final words; q1*8.
  int *iscoef=calloc(n,4); { size_t r=2; for(uint64_t k=0;k<nf;k++){ r+=2*fs[k]; iscoef[r]=iscoef[r+1]=1; r+=2; if(k==h[1]-1){ r+=h[11]; r+=np[0]*16; } } 
    size_t fin=(1ull<<packed_log)/h[7]; printf("row layout: end of folds at %zu, final words %zu, level-1 rows %lu, total %zu (n=%lu)\n",r,fin,np[1]*8,r+fin+np[1]*8,n); }
  // rank of all rows, and of the non-coefficient rows
  F *W=malloc((size_t)n*pads*16); memcpy(W,M,(size_t)n*pads*16);
  int rk=echelon(W,n,pads,NULL,NULL);
  size_t nn=0; for(uint64_t r=0;r<n;r++) if(!iscoef[r]){ memcpy(W+nn*pads,M+r*pads,pads*16); nn++; }
  int rknc=echelon(W,nn,pads,NULL,NULL);
  printf("OWN: rank(VG)=%d kernel=%lu ; nc rows=%zu rank(ncG)=%d ; coefficient rows add %d\n",rk,n-rk,nn,rknc,rk-rknc);
  return 0;
}
