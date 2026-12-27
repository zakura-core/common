// mc.c -- Monte Carlo of the matching deficiency of M(pi, K1) on a port of Layout::visit's pad selection.
// usage: mc P R NMB KM trials seed [file of u16 pads from the real visit]
// Port: per final lane, available = pads p with p % 128 != lane (ascending); for the i-th mixed position of the
// lane: j = i + r % (len - i); swap(i, j); pad = available[i].  r: 64-bit xoshiro256** (the real code reads 8 XOF
// bytes; the scales are not needed).  With a file, the pads are those of the real code.
// Graph: NP pad words (own 16 pads R+16a..), the 8 words of each K_mix block (16 coordinates 16w..16w+15 of the
// block), one vertex per other mixed block; right side pads >= R.  Deficiency by augmenting paths (exact).
// K_mix choices: (a) the first KM mixed blocks; (b) the KM blocks ranked by (dead words, then smallest number
// of spendable pads of a word) -- a heuristic lower bound for the maximum over K_mix.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nxt(void){uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static uint64_t sm(uint64_t*x){uint64_t z=(*x+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static int P,R,NMB,KM,NP,SP;
static uint16_t *pad;            // pad[b*128+lane]
static int *adjs,*adjn,*adj,nl,*matchR,*matchL,*vis,stamp;
static int dfs(int u){ for(int k=adjs[u];k<adjs[u]+adjn[u];k++){int v=adj[k]; if(vis[v]==stamp) continue; vis[v]=stamp;
    if(matchR[v]<0||dfs(matchR[v])){matchR[v]=u;matchL[u]=v;return 1;}} return 0;}
static int deficiency(const int*isK){
  nl=0;int ne=0;
  for(int a=0;a<NP;a++){adjs[nl]=ne;for(int l=0;l<16;l++)adj[ne++]=16*a+l;adjn[nl]=16;nl++;}
  for(int b=0;b<NMB;b++){ if(isK[b]){ for(int w=0;w<8;w++){adjs[nl]=ne;for(int l=0;l<16;l++){int p=pad[b*128+16*w+l];if(p>=R)adj[ne++]=p-R;}adjn[nl]=ne-adjs[nl];nl++;} }
    else {adjs[nl]=ne;for(int l=0;l<128;l++){int p=pad[b*128+l];if(p>=R)adj[ne++]=p-R;}adjn[nl]=ne-adjs[nl];nl++;} }
  memset(matchR,-1,sizeof(int)*SP); int m=0;
  // order: K words first is irrelevant for exactness; greedy then augment
  for(int u=0;u<nl;u++){matchL[u]=-1;for(int k=adjs[u];k<adjs[u]+adjn[u];k++){int v=adj[k];if(matchR[v]<0){matchR[v]=u;matchL[u]=v;m++;break;}}}
  for(int u=0;u<nl;u++) if(matchL[u]<0){stamp++; if(dfs(u)) m++;}
  return nl-m; }
int main(int argc,char**argv){
  P=atoi(argv[1]);R=atoi(argv[2]);NMB=atoi(argv[3]);KM=atoi(argv[4]);long trials=atol(argv[5]);uint64_t seed=strtoull(argv[6],0,10);
  FILE*fin=argc>7?fopen(argv[7],"rb"):NULL;
  if(KM>NMB)KM=NMB; SP=P-R;NP=SP/16; for(int k=0;k<4;k++)s[k]=sm(&seed);
  pad=malloc(2*NMB*128); int *avail=malloc(sizeof(int)*P);
  int maxl=NP+8*NMB+NMB; adjs=malloc(sizeof(int)*maxl);adjn=malloc(sizeof(int)*maxl);adj=malloc(sizeof(int)*(16*NP+128*NMB));
  matchR=malloc(sizeof(int)*SP);matchL=malloc(sizeof(int)*maxl);vis=calloc(SP,sizeof(int));
  int *isK=malloc(sizeof(int)*NMB),*key=malloc(sizeof(int)*NMB),*ord=malloc(sizeof(int)*NMB);
  long hDF[40]={0},mmA=0; long hA[40]={0},hB[40]={0},hDeadAll[40]={0},hDeadK[40]={0},mismatch=0,resv=0,tot=0,hmin[20]={0}; long t;
  for(t=0;t<trials;t++){
    if(fin){ if(fread(pad,2,NMB*128,fin)!=(size_t)NMB*128) break; }
    else for(int lane=0;lane<128;lane++){ int n=0; for(int p=0;p<P;p++) if(p%128!=lane) avail[n++]=p;
      for(int i=0;i<NMB;i++){ int j=i+(int)(nxt()%(uint64_t)(n-i)); int tmp=avail[i];avail[i]=avail[j];avail[j]=tmp; pad[i*128+lane]=avail[i]; } }
    int deadAll=0,deadFirst=0;
    for(int b=0;b<NMB;b++){ int dead=0,mn=16; for(int w=0;w<8;w++){int c=0;for(int l=0;l<16;l++){int p=pad[b*128+16*w+l]; if(p>=R)c++; else resv++; tot++;} if(c==0)dead++; if(c<mn)mn=c;}
      deadAll+=dead; if(b<KM) deadFirst+=dead; key[b]=dead*100+(16-mn); if(mn<20) hmin[mn<19?mn:19]++; }
    hDeadAll[deadAll<39?deadAll:39]++;
    for(int b=0;b<NMB;b++) isK[b]=b<KM;
    int dA=deficiency(isK); hA[dA<39?dA:39]++; hDF[deadFirst<39?deadFirst:39]++; if(dA!=deadFirst) mmA++;
    // heuristic adversarial K_mix: largest keys
    for(int b=0;b<NMB;b++){ord[b]=b;} 
    for(int a=0;a<KM;a++){int best=a;for(int b=a+1;b<NMB;b++) if(key[ord[b]]>key[ord[best]]) best=b; int tmp=ord[a];ord[a]=ord[best];ord[best]=tmp;}
    memset(isK,0,sizeof(int)*NMB); int deadK=0; for(int a=0;a<KM;a++){isK[ord[a]]=1;deadK+=key[ord[a]]/100;}
    int dB=deficiency(isK); hB[dB<39?dB:39]++; hDeadK[deadK<39?deadK:39]++; if(dB!=deadK) mismatch++;
  }
  printf("P=%d R=%d NMB=%d KM=%d trials=%ld source=%s\n",P,R,NMB,KM,t,fin?"real Layout::visit":"port+xoshiro");
  printf(" fraction of mixed coordinates on a reserved pad: %.6f (exact marginal %d/%d = %.6f for R %% 128 == 0)\n",(double)resv/tot,R-R/128,P-P/128,(double)(R-R/128)/(P-P/128));
  printf(" deficiency, K_mix = first KM blocks :"); for(int k=0;k<40;k++) if(hA[k]) printf(" %d:%ld",k,hA[k]); printf("\n");
  printf(" dead words in the first KM blocks   :"); for(int k=0;k<40;k++) if(hDF[k]) printf(" %d:%ld",k,hDF[k]); printf("   trials with deficiency != dead words: %ld\n",mmA);
  printf(" deficiency, heuristic worst K_mix   :"); for(int k=0;k<40;k++) if(hB[k]) printf(" %d:%ld",k,hB[k]); printf("\n");
  printf(" dead words in that K_mix            :"); for(int k=0;k<40;k++) if(hDeadK[k]) printf(" %d:%ld",k,hDeadK[k]); printf("   trials with deficiency != dead words: %ld\n",mismatch);
  printf(" dead words among all mixed words    :"); for(int k=0;k<40;k++) if(hDeadAll[k]) printf(" %d:%ld",k,hDeadAll[k]); printf("\n");
  printf(" min spendable pads of a word, per block:"); for(int k=0;k<20;k++) if(hmin[k]) printf(" %d:%ld",k,hmin[k]); printf("\n");
  return 0; }
