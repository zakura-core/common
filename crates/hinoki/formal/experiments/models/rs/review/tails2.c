#include <stdio.h>
#include <math.h>
typedef long double ld;
static ld LF[20000];
static ld lC(int n,int k){ if(k<0||k>n||n<0) return -INFINITY; return (LF[n]-LF[k]-LF[n-k]); }
static ld acc,best;
static void add(ld x){ if(x==-INFINITY) return; if(x>best) best=x; if(acc==-INFINITY){acc=x;return;} ld m= x>acc?x:acc; acc = m + log2l(exp2l(acc-m)+exp2l(x-m)); }
// universal rule-P sum of rs-mixer Theorem P
static ld ppriv(int npw,int NMB,int kmax,int SP,int CAND){
  acc=best=-INFINITY;
  for(int i=0;i<=npw;i++) for(int j=0;j<=8*kmax;j++){ int hmax=NMB-(j+7)/8;
    for(int h=0;h<=hmax;h++){ if(i+j+h==0) continue; int tau=i+j+h-1; if(tau<16*i||tau>SP) continue; long E=16L*j+128L*h; if(2L*tau-16L*i>E) continue;
      if(tau==0) continue; ld pr= tau>=CAND?0:E*log2l((ld)tau/CAND);
      ld x=lC(npw,i)+lC(8*NMB,j)+lC(hmax,h)+lC(SP-16*i,tau-16*i)+pr; add(x); if(h>40&&x<best-500) break; }}
  return acc; }
// Theorem C pieces (rs-geoms): p_nul[d], p_big, p_IH
static ld pnul(int W,int rho,int s,int d,int c0){ acc=best=-INFINITY; for(int j=d;j<=c0*d;j++){ ld x=lC(W,j)+lC(rho,j-d)+16.0L*j*log2l((ld)(s+j-d)/3048); add(x);} return acc; }
static ld pbig(int W,int rho,int s,int c0,int kap){ acc=best=-INFINITY; for(int c=c0+1;c<=8*kap;c++){ ld q=(ld)(s+c-1)/3048; if(q>1)q=1; ld x=lC(W,c)+lC(rho,c-1)+16.0L*c*log2l(q); add(x);} return acc; }
static ld pIH(int np,int W,int kap,int B,int rho,int s){ acc=best=-INFINITY;
  for(int i=0;i<=np;i++) for(int j=0;j<=8*kap;j++) for(int h=0;h<=B;h++){ if(i+h==0) continue; int tau=i+j+h-1; if(tau<16*i||tau>rho) continue; long E=16L*j+128L*h; if(2L*tau-16L*i>E) continue;
     ld q=(ld)(s+tau)/3048; if(q>1) q=1; ld x=lC(np,i)+lC(W,j)+lC(B,h)+lC(rho-16*i,tau-16*i)+E*log2l(q); add(x); if(h>40&&x<best-500) break; }
  return acc; }
int main(){ LF[0]=0; for(int n=1;n<20000;n++) LF[n]=LF[n-1]+log2l((ld)n);
  int NMB[8]={29,242,270,406,487,542,787,896}; int KM[8]={29,128,128,128,128,96,96,96};
  for(int c=0;c<8;c++){ ld a=ppriv(128,NMB[c],KM[c],2048,2032); ld b=ppriv(112,NMB[c],KM[c],1792,1778); printf("p_priv NMB=%d: rw64 %.3Lf rw80 %.3Lf\n",NMB[c],a,b); }
  int B[7]={242,270,406,487,542,787,896};
  for(int c=0;c<7;c++){ int n17=c>=4; int rho=n17?2090:2099, s=n17?975:966, kap=n17?86:84, np=n17?128:129;
    printf("B=%d p_nul[1,6,7,8]= %.3Lf %.3Lf %.3Lf %.3Lf",B[c],pnul(8*B[c],rho,s,1,24),pnul(8*B[c],rho,s,6,24),pnul(8*B[c],rho,s,7,24),pnul(8*B[c],rho,s,8,24));
    printf("  p_big %.1Lf",pbig(8*B[c],rho,s,24,kap)); printf("  p_IH %.1Lf\n",pIH(np,8*B[c],kap,B[c],rho,s)); }
  return 0; }
