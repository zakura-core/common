// matchmc.c -- Monte Carlo for the matching step of the fold-through recipe with a PRESCRIBED block set K1.
// K1 = random set of nk blocks among the nonzero blocks k>=7 (worst case: none of the free blocks 0..6).
// Left vertices: every m1-word (k,l') with 8k+l' >= n0 for k in K1 (candidates: its 16 coordinates whose cluster is a pad >= 16*n0);
//                one vertex per nonzero block k notin K1 with 8k >= n0 (candidates: all 128 coordinates).
#include "prelude.h"
static int *cand[2048], ncand[2048], nleft, matchR[4096], vis[4096], stamp;
static int kuhn(int u){ for(int i=0;i<ncand[u];i++){ int p=cand[u][i]; if(vis[p]==stamp)continue; vis[p]=stamp; if(matchR[p]<0||kuhn(matchR[p])){matchR[p]=u;return 1;} } return 0; }
int main(int argc,char**argv){ long trials=1000; uint64_t seed=1; int nk=108, n0=62;
  for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-trials")) trials=atol(argv[++i]); else if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10); else if(!strcmp(argv[i],"-nk")) nk=atoi(argv[++i]); else if(!strcmp(argv[i],"-n0")) n0=atoi(argv[++i]); else if(!strcmp(argv[i],"-A")) A=atol(argv[++i]); }
  basis_init(); for(int i=0;i<2048;i++) cand[i]=malloc(128*sizeof(int));
  long fail=0, fail_deg0=0, deg0=0; int maxleft=0;
  for(long t=0;t<trials;t++){ seedrng(seed+t); mixer(); int nb=N/FL, zb0=PADS/FL, zb1=first_block/FL; char inK[4096]={0}; int c=0;
    while(c<nk){ int k=7+(int)(rnd64()%(nb-7)); if(k>=zb0&&k<zb1) continue; if(inK[k]) continue; inK[k]=1; c++; }
    nleft=0; int has0=0; int lim=16*n0;
    for(int k=0;k<nb;k++){ if(k>=zb0&&k<zb1) continue;
      if(inK[k]){ for(int lp=0;lp<8;lp++){ if(8*k+lp<n0) continue; int u=nleft++; ncand[u]=0; for(int j=16*lp;j<16*lp+16;j++){ int co=k*FL+j; int cl= co<PADS?co:padof[co]; if(cl>=lim) cand[u][ncand[u]++]=cl; } if(ncand[u]==0) has0=1; } }
      else { if(8*k<n0) continue; int u=nleft++; ncand[u]=0; for(int j=0;j<FL;j++){ int co=k*FL+j; int cl= co<PADS?co:padof[co]; if(cl>=lim) cand[u][ncand[u]++]=cl; } } }
    if(nleft>maxleft) maxleft=nleft;
    for(int p=0;p<4096;p++) matchR[p]=-1; int ok=1; for(int u=0;u<nleft;u++){ stamp++; if(!kuhn(u)){ ok=0; break; } }
    if(has0) deg0++; if(!ok){ fail++; if(has0) fail_deg0++; }
    free(padof); free(scale);
  }
  printf("trials=%ld nk=%d n0=%d A=%ld: left vertices<=%d, spendable pads=%d ; matching failures=%ld (of which with a zero-candidate word: %ld) ; trials with a zero-candidate word=%ld\n",trials,nk,n0,A,maxleft,PADS-16*n0,fail,fail_deg0,deg0);
  return 0; }
