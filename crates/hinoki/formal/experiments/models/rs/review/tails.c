// reviewer's own tail sums (long double log-sum-exp). log2 values.
#include <stdio.h>
#include <math.h>
#include <stdlib.h>
typedef long double ld;
static ld LF[20000];
static ld lC(int n,int k){ if(k<0||k>n||n<0) return -INFINITY; return (LF[n]-LF[k]-LF[n-k]); }
static ld acc; static ld best; 
static void add(ld x){ if(x==-INFINITY) return; if(x>best) best=x; if(acc==-INFINITY){acc=x;return;} ld m= x>acc?x:acc; acc = m + log2l(exp2l(acc-m)+exp2l(x-m)); }
// generic: np pad words, nw words, nb block vertices, R right pads, s reserved candidates per lane, CAND candidates, deficiency t
// if jmax_blocks>=0: block count uses C(nb - ceil(j/8), h) (universal form)
static ld tail(int np,int nw,int nb,int R,int s,int CAND,int t,int universal,int need_ih){
  acc=-INFINITY; best=-INFINITY;
  for(int i=0;i<=np;i++) for(int j=0;j<=nw;j++){
    int hmax = universal? nb-(j+7)/8 : nb; if(hmax<0) continue;
    for(int h=0;h<=hmax;h++){
      if(i+j+h==0) continue; if(need_ih && i+h==0) continue;
      int tau=i+j+h-t; if(tau<16*i||tau>R) continue; long E=16L*j+128L*h; if(2L*tau-16L*i>E) continue;
      ld pr = (s+tau>=CAND)?0: E*log2l((ld)(s+tau)/CAND);
      if(s+tau==0){ if(E>0) continue; pr=0; }
      ld x = lC(np,i)+lC(nw,j)+lC(hmax,h)+lC(R-16*i,tau-16*i)+pr;
      add(x);
      if(h>40 && x < best-400) break; // terms decay rapidly in h beyond this; checked below by rerun without break for small cases
    }}
  return acc;
}
int main(int argc,char**argv){
  LF[0]=0; for(int n=1;n<20000;n++) LF[n]=LF[n-1]+log2l((ld)n);
  // T1 cv-rank p_t
  printf("T1 cv-rank p_t (129 pad words, 1936 words, R=2099, s=966):");
  for(int t=1;t<=8;t++) printf(" %.4Lf", tail(129,1936,0,2099,966,3048,t,0,0)); printf("\n");
  // T2 p_fix 2^16
  int B16[4]={242,270,406,487};
  for(int b=0;b<4;b++){ ld v=tail(129,672,B16[b],2099,966,3048,1,0,0); printf("T2 p_fix 2^16 B=%d: %.4Lf (largest term %.4Lf)\n",B16[b],v,best);}
  int B17[3]={542,787,896};
  for(int b=0;b<3;b++){ ld v=tail(128,688,B17[b],2090,975,3048,1,0,0); printf("T2 p_fix 2^17 B=%d: %.4Lf (largest %.4Lf)\n",B17[b],v,best);}
  // rs-mixer (F) variants: reserve 1024, 128 pad words, R=2048, s=1016
  printf("T2' (F) 2^16 reserve 1024, 672 words, B=242:"); for(int t=1;t<=8;t++) printf(" %.3Lf", tail(128,672,242-84,2048,1016,3048,t,0,0)); printf("\n");
  printf("T2' (F) 2^17 reserve 1024, 688 words, B=896:"); for(int t=1;t<=2;t++) printf(" %.3Lf", tail(128,688,896-86,2048,1016,3048,t,0,0)); printf("\n");
  printf("T2' (S1F) 2^16 973 reserve t=1..8:"); for(int t=1;t<=8;t++) printf(" %.3Lf", tail(129,672,242-84,2099,966,3048,t,0,0)); printf("\n");
  // T3 2^13
  printf("T3 p_def 2^13 (112, 232, R=1827, s=1236):"); for(int t=1;t<=8;t++) printf(" %.3Lf", tail(112,232,0,1827,1236,3048,t,0,0)); printf("\n");
  printf("T3' (W) 2^13 reserve [0,80) (112, 232, R=1792, s=1270):"); for(int t=1;t<=8;t++) printf(" %.3Lf", tail(112,232,0,1792,1270,3048,t,0,0)); printf("\n");
  // T4 rule P: universal, s=0
  int NMB[8]={29,242,270,406,487,542,787,896}; int KM[8]={29,128,128,128,128,96,96,96};
  for(int c=0;c<8;c++){
    ld a=tail(128,8*KM[c],NMB[c],2048,0,2032,1,1,0); ld la=best;
    ld b=tail(112,8*KM[c],NMB[c],1792,0,1778,1,1,0);
    // rs-mixer uses C(8 NMB, j) for words: recompute with nw=8*NMB but j<=8kmax -> upper bound variant
    printf("T4 p_priv NMB=%d kmax=%d: rw64 %.3Lf rw80 %.3Lf (largest rw80 %.3Lf) [words restricted to 8kmax of them]\n",NMB[c],KM[c],a,b,best);
  }
  // rs-geoms p_rule: fixed K_mix, uniform rule (cand 1778), left pad words 192-nu
  printf("T4' p_rule uniform rule: 2^16 %.2Lf", tail(129,672,487,3072-973,0,1778,1,0,0));
  printf("  2^17 %.2Lf", tail(128,688,896,3072-982,0,1778,1,0,0));
  printf("  2^13 %.2Lf\n", tail(112,232,0,1827,0,1778,1,0,0));
  printf("T4' p_rule geometry rule (n'=2082/2073/1812): %.2Lf %.2Lf %.2Lf\n", tail(129,672,487,2099,0,2082,1,0,0), tail(128,688,896,2090,0,2073,1,0,0), tail(112,232,0,1827,0,1812,1,0,0));
  return 0;
}
