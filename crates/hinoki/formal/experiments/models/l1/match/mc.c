// mc.c -- Monte Carlo for the matching M(pi,K1) of row-condition.md section 6 and for the reduced reserve.
// Mixer as in compact_mask.rs Layout::visit: per final lane (0..127) a partial Fisher-Yates of 236 draws among the
// 2032 pads p with p%128 != lane; coordinate pos = 128*k + lane, k = 20..255.
// mode 0: reserve = pads [0,992), pad-word vertices = words 62..127           (row-condition.md)
// mode 1: reserve = words a<37 all lanes + words 37..50 lanes {0,1,2,4,8}, pad-word vertices = words 51..127
// For each trial: dead = number of mixed words (of 1888) all of whose 16 pads are reserved;
// K_mix := the (up to) NK blocks containing most dead words, filled with the lowest-index other blocks;
// deficiency of the bipartite graph by Kuhn's algorithm.  (Lower bound for max over admissible K1.)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static uint64_t st;
static inline uint64_t r64(void){ uint64_t z=(st+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
enum { N=32768, PADS=2048, FL=128, FB=2560 };
static int padof[N]; static char res[PADS];
static int cand[1200][128], ncand[1200], nleft, matchR[PADS], vis[PADS], stamp;
static int kuhn(int u){ for(int i=0;i<ncand[u];i++){ int p=cand[u][i]; if(vis[p]==stamp)continue; vis[p]=stamp; if(matchR[p]<0||kuhn(matchR[p])){matchR[p]=u;return 1;} } return 0; }
int main(int argc,char**argv){ long trials=100000; uint64_t seed=1; int mode=0, NK=92, domatch=1, fixedK=0;
  for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-trials")) trials=atol(argv[++i]); else if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-mode")) mode=atoi(argv[++i]); else if(!strcmp(argv[i],"-nk")) NK=atoi(argv[++i]); else if(!strcmp(argv[i],"-nomatch")) domatch=0; else if(!strcmp(argv[i],"-fixedK")) fixedK=1; }
  int firstpadword;
  memset(res,0,sizeof res);
  if(mode==0){ for(int p=0;p<992;p++) res[p]=1; firstpadword=62; }
  else { for(int a=0;a<37;a++) for(int l=0;l<16;l++) res[16*a+l]=1; for(int a=37;a<51;a++){ res[16*a]=res[16*a+1]=res[16*a+2]=res[16*a+4]=res[16*a+8]=1; } firstpadword=51; }
  int nres=0; for(int p=0;p<PADS;p++) nres+=res[p];
  st=seed*0x9E3779B97F4A7C15ULL+12345;
  long hdead[8]={0}, hdef[8]={0}, defnodead=0; int av[PADS];
  for(long t=0;t<trials;t++){
    for(int lane=0;lane<FL;lane++){ int na=0; for(int i=0;i<PADS;i++) if(i%FL!=lane) av[na++]=i; int i=0;
      for(int pos=FB+lane;pos<N;pos+=FL,i++){ int j=i+(int)(r64()%(uint64_t)(na-i)); int tt=av[i]; av[i]=av[j]; av[j]=tt; padof[pos]=av[i]; } }
    int dead=0, bd[256]={0};
    for(int a=160;a<2048;a++){ int d=1; for(int l=0;l<16;l++) if(!res[padof[16*a+l]]){ d=0; break; } if(d){ dead++; bd[a>>3]++; } }
    hdead[dead>7?7:dead]++;
    int def=0;
    if(domatch){ char inK[256]={0}; int c=0;
      if(!fixedK){ for(int want=8;want>=1&&c<NK;want--) for(int k=20;k<256&&c<NK;k++) if(bd[k]==want){ inK[k]=1; c++; } }
      for(int k=20;k<256&&c<NK;k++) if(!inK[k]){ inK[k]=1; c++; }
      nleft=0;
      for(int a=firstpadword;a<128;a++){ int u=nleft++; ncand[u]=0; for(int l=0;l<16;l++) if(!res[16*a+l]) cand[u][ncand[u]++]=16*a+l; }
      for(int k=20;k<256;k++){
        if(inK[k]){ for(int lp=0;lp<8;lp++){ int u=nleft++; ncand[u]=0; for(int l=0;l<16;l++){ int p=padof[128*k+16*lp+l]; if(!res[p]) cand[u][ncand[u]++]=p; } } }
        else { int u=nleft++; ncand[u]=0; for(int j=0;j<128;j++){ int p=padof[128*k+j]; if(!res[p]) cand[u][ncand[u]++]=p; } } }
      for(int p=0;p<PADS;p++) matchR[p]=-1;
      for(int u=0;u<nleft;u++){ stamp++; if(!kuhn(u)) def++; }
      hdef[def>7?7:def]++; if(def>0&&dead==0) defnodead++; if(def!=dead && (dead>0||def>0)) { /* note */ static int pr=0; if(pr<5){ pr++; fprintf(stderr,"trial %ld: dead=%d def=%d\n",t,dead,def);} }
    }
  }
  printf("mode=%d reserved=%d trials=%ld NK=%d %s\n",mode,nres,trials,NK,fixedK?"fixed K_mix = first NK mixed blocks":"K_mix greedy on dead words");
  printf(" dead-word histogram (0..7+):"); for(int i=0;i<8;i++) printf(" %ld",hdead[i]); printf("\n");
  if(domatch){ printf(" deficiency histogram (0..7+):"); for(int i=0;i<8;i++) printf(" %ld",hdef[i]); printf("\n deficiency>0 without dead word: %ld\n",defnodead); }
  return 0; }
