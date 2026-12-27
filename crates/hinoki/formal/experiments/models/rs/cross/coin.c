// rs-cross: F_2-subspace of tail coincidences {(q,c): S_b(beta_q)=S_{b+3}(alpha_{8c}) for all b in [w,nb)}; exhaustive by linear algebra.
#include <stdio.h>
#include <stdlib.h>
#include "gf.h"
#define LOGMAX 24
static gf NORM[LOGMAX], NINV[LOGMAX];
static void basis_init(void){ for(int i=0;i<LOGMAX;i++){ gf v=GF(1ULL<<i,0); for(int k=0;k<i;k++) v=gmul(v,gadd(v,NORM[k])); NORM[i]=v; NINV[i]=ginv(v);} }
static void sub_at(gf z,gf*S,int log){ gf v=z; for(int i=0;i<log;i++){ S[i]=gmul(v,NINV[i]); v=gmul(v,gadd(v,NORM[i])); } }
int main(int argc,char**argv){ basis_init();
  int L1=atoi(argv[1]), LC=atoi(argv[2]), nb=atoi(argv[3]); // level-1 bits, class bits, block bits
  for(int w=0;w<nb;w++){
    int n=L1+LC; u64 vec[64][2*16]; u64 comb[64]; int words=2*(nb-w);
    for(int i=0;i<n;i++){ gf S[LOGMAX]; comb[i]=1ULL<<i;
      if(i<L1){ sub_at(GF(1ULL<<i,0),S,nb); for(int b=w;b<nb;b++) memcpy(&vec[i][2*(b-w)],&S[b],16); }
      else { int j=i-L1; sub_at(GF(1ULL<<(j+3),0),S,nb+3); for(int b=w;b<nb;b++) memcpy(&vec[i][2*(b-w)],&S[b+3],16); } }
    int used[64]={0}; int rk=0;
    for(int wd=0;wd<words;wd++) for(int bit=0;bit<64;bit++){ int p=-1; for(int i=0;i<n;i++) if(!used[i]&&((vec[i][wd]>>bit)&1)){p=i;break;} if(p<0) continue; used[p]=1; rk++;
      for(int i=0;i<n;i++) if(i!=p&&((vec[i][wd]>>bit)&1)){ for(int k=0;k<words;k++) vec[i][k]^=vec[p][k]; comb[i]^=comb[p]; } }
    printf("w=%d: rank %d of %d, kernel dim %d (structural 2w+1=%d):",w,rk,n,n-rk,2*w+1);
    int extra=0; for(int i=0;i<n;i++) if(!used[i]){ u64 q=comb[i]&((1ULL<<L1)-1), c=comb[i]>>L1; printf(" (q=%llu,c=%llu)",(unsigned long long)q,(unsigned long long)c); if(q>=(2ULL<<w)||c>=(2ULL<<w)) extra++; }
    printf("  non-structural generators: %d\n",extra); }
  return 0; }
