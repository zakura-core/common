// mcm.c -- Monte Carlo of the mixer (compact_mask.rs Layout::visit) for a pad region of PADS words, first mixed
// block at FB (no zero region when FB == PADS).  Adapted from l1/match/mc.c; parameters by -D.
// For each trial: per final lane a partial Fisher-Yates of NMB = (N-FB)/128 draws among the PADS - PADS/128 pads
// p with p%128 != lane.  Statistics, for the reserves of Theorem F (pads [0,992)) and Theorem F' (662 pads):
//   histogram over mixed words of the number of spendable (non-reserved) pads among the 16 pads of the word (0 = dead);
//   optionally (-match) the deficiency of M(pi,K1) for K_mix = the NK blocks with most dead words, by Kuhn's algorithm.
// build: gcc -O3 -march=native -DPADS=3072 -DFB=3072 mcm.c -o mcm3072
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static uint64_t st;
static inline uint64_t r64(void){ uint64_t z=(st+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
#ifndef PADS
#define PADS 2048
#endif
#ifndef FB
#define FB 2560
#endif
enum { N=32768, FL=128 };
static int padof[N]; static char res[2][PADS];
static int cand[1400][128], ncand[1400], nleft, matchR[PADS], vis[PADS], stamp;
static int kuhn(int u){ for(int i=0;i<ncand[u];i++){ int p=cand[u][i]; if(vis[p]==stamp)continue; vis[p]=stamp; if(matchR[p]<0||kuhn(matchR[p])){matchR[p]=u;return 1;} } return 0; }
int main(int argc,char**argv){ long trials=100000; uint64_t seed=1; int NK=-1, domatch=0;
  for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-trials")) trials=atol(argv[++i]); else if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-nk")) NK=atoi(argv[++i]); else if(!strcmp(argv[i],"-match")) domatch=1; }
  int PB=PADS/FL; if(NK<0) NK=108-(PB<28?PB:28);
  memset(res,0,sizeof res); int fpw[2]={62,51};
  for(int p=0;p<992;p++) res[0][p]=1;
  for(int a=0;a<37;a++) for(int l=0;l<16;l++) res[1][16*a+l]=1; for(int a=37;a<51;a++){ res[1][16*a]=res[1][16*a+1]=res[1][16*a+2]=res[1][16*a+4]=res[1][16*a+8]=1; }
  st=seed*0x9E3779B97F4A7C15ULL+12345;
  long hs[2][17]; memset(hs,0,sizeof hs); long hdead[2][8]; memset(hdead,0,sizeof hdead); long hdef[2][8]; memset(hdef,0,sizeof hdef); long defnodead[2]={0,0};
  static int av[PADS]; int nmb=(N-FB)/FL;
  for(long t=0;t<trials;t++){
    for(int lane=0;lane<FL;lane++){ int na=0; for(int i=0;i<PADS;i++) if(i%FL!=lane) av[na++]=i; int i=0;
      for(int pos=FB+lane;pos<N;pos+=FL,i++){ int j=i+(int)(r64()%(uint64_t)(na-i)); int tt=av[i]; av[i]=av[j]; av[j]=tt; padof[pos]=av[i]; } }
    for(int m=0;m<2;m++){
      int dead=0, bd[256]={0};
      for(int a=FB/16;a<2048;a++){ int c=0; for(int l=0;l<16;l++) c+=!res[m][padof[16*a+l]]; hs[m][c]++; if(c==0){ dead++; bd[a>>3]++; } }
      hdead[m][dead>7?7:dead]++;
      if(domatch){ char inK[256]={0}; int c=0, def=0;
        for(int want=8;want>=1&&c<NK;want--) for(int k=FB/FL;k<256&&c<NK;k++) if(bd[k]==want){ inK[k]=1; c++; }
        for(int k=FB/FL;k<256&&c<NK;k++) if(!inK[k]){ inK[k]=1; c++; }
        nleft=0;
        for(int a=fpw[m];a<PADS/16;a++){ int u=nleft++; ncand[u]=0; for(int l=0;l<16;l++) if(!res[m][16*a+l]) cand[u][ncand[u]++]=16*a+l; }
        for(int k=FB/FL;k<256;k++){
          if(inK[k]){ for(int lp=0;lp<8;lp++){ int u=nleft++; ncand[u]=0; for(int l=0;l<16;l++){ int p=padof[128*k+16*lp+l]; if(!res[m][p]) cand[u][ncand[u]++]=p; } } }
          else { int u=nleft++; ncand[u]=0; for(int j=0;j<128;j++){ int p=padof[128*k+j]; if(!res[m][p]) cand[u][ncand[u]++]=p; } } }
        for(int p=0;p<PADS;p++) matchR[p]=-1;
        for(int u=0;u<nleft;u++){ stamp++; if(!kuhn(u)) def++; }
        hdef[m][def>7?7:def]++; if(def>0&&dead==0) defnodead[m]++; }
    }
  }
  printf("PADS=%d FB=%d mixed blocks=%d mixed words=%d trials=%ld NK=%d seed=%llu\n",PADS,FB,nmb,8*nmb,trials,NK,(unsigned long long)seed);
  for(int m=0;m<2;m++){ printf(" reserve %s: trials by number of dead words (0..7+):",m?"662 (F')":"992 (F)"); for(int i=0;i<8;i++) printf(" %ld",hdead[m][i]); printf("\n");
    printf("   words by number of spendable pads (0..16):"); for(int i=0;i<=16;i++) printf(" %ld",hs[m][i]); printf("\n");
    if(domatch){ printf("   deficiency histogram (0..7+):"); for(int i=0;i<8;i++) printf(" %ld",hdef[m][i]); printf("   deficiency>0 without dead word: %ld\n",defnodead[m]); } }
  return 0; }
