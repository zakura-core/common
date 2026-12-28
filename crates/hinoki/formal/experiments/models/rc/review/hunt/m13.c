// REVIEW: own Monte-Carlo of M13 under the ideal stock law (per final lane: uniform injection of the 29 mixed
// positions of the lane into the 3048 pads not congruent to the lane mod 128). Own matching (Kuhn).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static uint64_t s[2]={0x9E3779B97F4A7C15ULL,0xD1B54A32D192ED03ULL};
static uint64_t rnd(void){ uint64_t a=s[0],b=s[1]; s[0]=b; a^=a<<23; s[1]=a^b^(a>>17)^(b>>26); return s[1]+b; }
#define P 3072
#define LO 1280
static int pi[29][128]; // block, final lane -> pad
static int mr[P], seen[P], st;
static int nb(int u,int e){ if(u<232){ int b=u/8,lp=u%8; return pi[b][16*lp+e]; } return 16*(80+u-232)+e; }
static int aug(int u){ for(int e=0;e<16;e++){ int p=nb(u,e); if(p<LO||seen[p]==st) continue; seen[p]=st; if(mr[p]<0||aug(mr[p])){ mr[p]=u; return 1; } } return 0; }
int main(int argc,char**argv){ long T=argc>1?atol(argv[1]):1000000; int lo=argc>2?atoi(argv[2]):0; if(argc>3) s[0]^=strtoull(argv[3],0,10)*0x2545F4914F6CDD1DULL;
  long fail=0,dead=0,failnodead=0; static int cand[P];
  for(long t=0;t<T;t++){
    for(int lane=0;lane<128;lane++){ int n=0; for(int i=lo;i<P;i++) if(i%128!=lane) cand[n++]=i;
      for(int b=0;b<29;b++){ int j=b+(int)(rnd()%(uint64_t)(n-b)); int x=cand[b]; cand[b]=cand[j]; cand[j]=x; pi[b][lane]=cand[b]; } }
    for(int p=0;p<P;p++) mr[p]=-1; int m=0; for(int u=0;u<344;u++){ st++; m+=aug(u); }
    int dw=0; for(int u=0;u<232;u++){ int any=0; for(int e=0;e<16;e++) if(nb(u,e)>=LO) any=1; dw+=!any; }
    if(m<344){ fail++; if(!dw) failnodead++; } if(dw) dead++;
  }
  printf("M13 own MC: trials=%ld law_lo=%d fail=%ld (dead-word samples %ld, failures without dead word %ld)\n",T,lo,fail,dead,failnodead); return 0; }
