// rp-hybrid: Monte Carlo of the matching graphs under the IDEAL selection law (uniform injection per final lane), own code.
// usage: mc B kappa lo res samples allwords
//   candidates of lane lam: pads in [lo, 3072) with pad mod 128 != lam   (stock: lo = 0; rule P_80: lo = 1280)
//   proof reserve: pads [0, res); right side: pads [res, 3072); pad words outside the reserve are left vertices
//   allwords=1: all mixed words are left vertices (KS graph); else K_mix = the first kappa blocks as words, other blocks as block vertices
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint64_t s[2]={0x9E3779B97F4A7C15ULL,0xD1B54A32D192ED03ULL};
static inline uint64_t nxt(void){ uint64_t a=s[0],b=s[1]; s[0]=b; a^=a<<23; s[1]=a^b^(a>>17)^(b>>26); return s[1]+b; }
static uint64_t unif(uint64_t n){ uint64_t x,lim=UINT64_MAX-UINT64_MAX%n; do x=nxt(); while(x>=lim); return x%n; }
static int nL,nR,*adjs,*adjo,*mr,*seen,stamp;
static int tryk(int u){ for(int e=adjo[u];e<adjo[u+1];e++){ int v=adjs[e]; if(seen[v]==stamp) continue; seen[v]=stamp; if(mr[v]<0||tryk(mr[v])){ mr[v]=u; return 1; } } return 0; }
int main(int argc,char**argv){ int B=atoi(argv[1]),kappa=atoi(argv[2]),lo=atoi(argv[3]),res=atoi(argv[4]); long n=atol(argv[5]); int allw=atoi(argv[6]); const int P=3072;
  int*pi=malloc(sizeof(int)*128*B); int av[3072]; nR=P-res; int npw=(P-res)/16;
  adjo=malloc(sizeof(int)*(npw+8*B+B+2)); adjs=malloc(sizeof(int)*(npw*16+128*B)); mr=malloc(sizeof(int)*nR); seen=calloc(nR,sizeof(int));
  long hist[8]={0},deadw=0,maxcl=0; long dead_trials=0; int*cl=malloc(sizeof(int)*P);
  for(long it=0;it<n;it++){
    for(int p=0;p<P;p++) cl[p]=0;
    for(int lam=0;lam<128;lam++){ int m=0; for(int p=lo;p<P;p++) if(p%128!=lam) av[m++]=p;
      for(int i=0;i<B;i++){ int j=i+unif(m-i); int t=av[i]; av[i]=av[j]; av[j]=t; pi[i*128+lam]=av[i]; cl[av[i]]++; } }
    for(int p=0;p<P;p++) if(cl[p]>maxcl) maxcl=cl[p];
    nL=0; int ne=0; int dead=0;
    for(int w=0;w<npw;w++){ adjo[nL++]=ne; for(int l=0;l<16;l++) adjs[ne++]=w*16+l; }
    for(int b=0;b<B;b++){ if(allw||b<kappa){ for(int w=0;w<8;w++){ adjo[nL++]=ne; int e0=ne; for(int l=0;l<16;l++){ int p=pi[b*128+w*16+l]; if(p>=res) adjs[ne++]=p-res; } if(ne==e0) dead++; } }
      else { adjo[nL++]=ne; for(int c=0;c<128;c++){ int p=pi[b*128+c]; if(p>=res) adjs[ne++]=p-res; } } }
    adjo[nL]=ne; for(int v=0;v<nR;v++) mr[v]=-1; int m=0; for(int u=0;u<nL;u++){ stamp++; m+=tryk(u); }
    int d=nL-m; hist[d>7?7:d]++; deadw+=dead; if(dead) dead_trials++; }
  printf("B=%d kappa=%d candidates=[%d,3072) reserve=[0,%d) right=%d left=%d %s samples=%ld: deficiency hist 0:%ld 1:%ld 2:%ld >=3:%ld ; dead words total %ld (trials with one: %ld) ; max cluster %ld\n",
    B,kappa,lo,res,nR,nL,allw?"all words":"K_mix=first kappa",n,hist[0],hist[1],hist[2],hist[3]+hist[4]+hist[5]+hist[6]+hist[7],deadw,dead_trials,maxcl);
  return 0; }
