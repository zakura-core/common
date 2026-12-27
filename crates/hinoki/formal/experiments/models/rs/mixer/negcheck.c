// rs-mixer: exhaustive checks of the fixed-field-constant facts used in Proposition NEG and Corollary P13/P16.
#include <stdio.h>
#include <stdlib.h>
#include "gfm.h"
#define LOGMAX 20
static gf NORM[LOGMAX],NINV[LOGMAX];
static void basis_init(void){ for(int i=0;i<LOGMAX;i++){ gf v=gset(1ULL<<i,0); for(int k=0;k<i;k++) v=gmul(v,gadd(v,NORM[k])); NORM[i]=v; NINV[i]=ginv(v);} }
static void sub_at(gf z,gf*S){ gf v=z; for(int i=0;i<LOGMAX;i++){ S[i]=gmul(v,NINV[i]); v=gmul(v,gadd(v,NORM[i])); } }
static gf Xn(const gf*S,u64 n){ gf r=gone(); for(int b=0;n;b++,n>>=1) if(n&1) r=gmul(r,S[b]); return r; }
static int rank(gf*M,int nr,int nc){ int rk=0; for(int c=0;c<nc&&rk<nr;c++){ int p=-1; for(int i=rk;i<nr;i++) if(!giszero(M[i*nc+c])){p=i;break;} if(p<0) continue;
  for(int cc=0;cc<nc;cc++){ gf t=M[p*nc+cc]; M[p*nc+cc]=M[rk*nc+cc]; M[rk*nc+cc]=t; } gf inv=ginv(M[rk*nc+c]);
  for(int i=rk+1;i<nr;i++){ gf f=gmul(M[i*nc+c],inv); if(giszero(f)) continue; for(int cc=c;cc<nc;cc++) M[i*nc+cc]=gadd(M[i*nc+cc],gmul(f,M[rk*nc+cc])); } rk++; } return rk; }
int main(void){ basis_init(); gf S[LOGMAX]; int bad=0;
  // (F4) S_b(from_bits(p)) = 0 iff p < 2^b, and S_b = 1 on [2^b, 2^(b+1)); all p < 2^19, b < 19
  for(u64 p=0;p<(1u<<19);p++){ sub_at(gset(p,0),S); for(int b=0;b<19;b++){ int z=giszero(S[b]); if(z!=(p<(1ull<<b))) bad++; if(p>=(1ull<<b)&&p<(2ull<<b)&&!giszero(gadd(S[b],gone()))) bad++; } }
  printf("(F4) S_b(alpha_p)=0 iff p<2^b, S_b=1 on shell b: all p<2^19, b<19: violations %d\n",bad);
  // NEG (1): (X_a(alpha_p))_{a<512,p<32} vanishes for a>=32, rank 32 on a<32
  { gf*M=aligned_alloc(16,32*32*16); int nz=0; for(int p=0;p<32;p++){ sub_at(gset(p,0),S); for(int a=0;a<512;a++){ gf v=Xn(S,a); if(a<32) M[p*32+a]=v; else if(!giszero(v)) nz++; } }
    printf("NEG(1) nonzero entries X_a(alpha_p), p<32, 32<=a<512: %d; rank on a<32: %d\n",nz,rank(M,32,32)); }
  // NEG (2): q in [32,64): X_{32+j}(beta_q) = X_j(beta_q), j<32; rank of (X_j(beta_q))_{j<32} = 32
  { gf*M=aligned_alloc(16,32*32*16); int ne=0; for(int q=32;q<64;q++){ sub_at(gset(q,0),S); for(int j=0;j<32;j++){ gf v=Xn(S,j); M[(q-32)*32+j]=v; if(!giszero(gadd(v,Xn(S,32+j)))) ne++; } }
    printf("NEG(2) mismatches X_{32+j}(beta_q) vs X_j(beta_q), q in [32,64), j<32: %d; rank: %d\n",ne,rank(M,32,32)); }
  // positional Vandermonde on the prefix for 3 random position sets of each size (sanity; the proof is deg X_a = a)
  { prng G={7}; int sizes[2]={38,58}; for(int t=0;t<2;t++){ int n=sizes[t]; for(int rep=0;rep<3;rep++){ int pos[64]; int k=0; while(k<n){ int p=(int)prbelow(&G,rep==0?64:(1<<13)); int ok=1; for(int i=0;i<k;i++) if(pos[i]==p) ok=0; if(ok) pos[k++]=p; }
      gf*M=aligned_alloc(16,n*n*16); for(int i=0;i<n;i++){ sub_at(gset(pos[i],0),S); for(int a=0;a<n;a++) M[i*n+a]=Xn(S,a); } printf("prefix Vandermonde n=%d rep=%d (positions %s): rank %d\n",n,rep,rep==0?"all below 64":"random below 2^13",rank(M,n,n)); free(M);} } }
  return 0; }
