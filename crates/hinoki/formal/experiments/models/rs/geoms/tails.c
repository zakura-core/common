// tails.c: matching tails for the designs of rs-geoms.md.  log2 of upper bounds; long double log-sum-exp,
// every term's log2 raised by 1e-9 and the sum by a factor (1+1e-9).  Bound A only:
// Pr[all E mixed coordinates of S land in R0 u T] <= ((s+tau)/3048)^E, s = max over final lanes of reserved candidates.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define MX 9000
static long double lf[MX];
static long double lC(int n,int k){if(k<0||k>n)return -INFINITY;return (lf[n]-lf[k]-lf[n-k])/logl(2.0L);}
static long double acc; static int accinit;
static void add(long double x){x+=1e-9L;if(!accinit){acc=x;accinit=1;return;}long double hi=x>acc?x:acc,lo=x>acc?acc:x;acc=hi+log2l(1.0L+powl(2.0L,lo-hi));}
static void reset(void){accinit=0;acc=-INFINITY;}
static long double get(void){return accinit?acc+1e-8L:-INFINITY;}
int main(int argc,char**argv){
  lf[0]=0;for(int i=1;i<MX;i++)lf[i]=lf[i-1]+logl((long double)i);
  int B=atoi(argv[1]),nu=atoi(argv[2]),nu7=atoi(argv[3]),kappa=atoi(argv[4]);const char*tag=argv[5];
  // reserve and per-lane reserved candidates
  static char inR0[3072];int R=0;for(int a=0;a<nu;a++)for(int l=0;l<16;l++)if(l==0||l>=8||a<nu7){inR0[16*a+l]=1;R++;}
  int smax=0,nmin=1<<30;for(int lam=0;lam<128;lam++){int c=0,free_=0;for(int p=0;p<3072;p++){if(p%128==lam)continue;if(inR0[p])c++;else free_++;}if(c>smax)smax=c;if(free_<nmin)nmin=free_;}
  int rho=3072-R,padw=192-nu,W=8*B,WK=8*kappa; if(kappa>=B){kappa=B;WK=W;}
  printf("== %s: B=%d nu=%d nu7=%d reserve=%d rho=%d padwords=%d s_max=%d n'_min(rule)=%d kappa=%d\n",tag,B,nu,nu7,R,rho,padw,smax,nmin,kappa);
  int hmax=(kappa>=B)?0:B;
  if(argc>6){nmin=atoi(argv[6]);printf("override: candidates per lane >= %d\n",nmin);goto rule;}
  // (1) fixed K_mix: deficiency >= 1
  reset();long double dom=-INFINITY;
  for(int i=0;i<=padw;i++)for(int j=0;j<=WK;j++)for(int h=0;h<=hmax;h++){if(i+j+h==0)continue;int tau=i+j+h-1;if(tau<16*i||tau>rho)continue;long E=16L*j+128L*h;if(2L*tau-16*i>E)continue;
    long double pr=(smax+tau>=3048)?0:E*log2l((long double)(smax+tau)/3048.0L);
    long double t=lC(padw,i)+lC(WK,j)+lC(hmax,h)+lC(rho-16*i,tau-16*i)+pr;add(t);if(i==0&&h==0&&j==1)dom=t;}
  printf("p_fix1 (fixed K_mix of <= %d blocks, deficiency >= 1): log2 <= %.4Lf   [dead-word term %.4Lf]\n",kappa,get(),dom);
  // (2) circuits of the word graph on all 8B words: q_c, c0 = 24
  int c0=24;reset();for(int c=c0+1;c<=WK;c++){int tau=c-1;if(tau>rho)continue;long double pr=(smax+tau>=3048)?0:16.0L*c*log2l((long double)(smax+tau)/3048.0L);add(lC(W,c)+lC(rho,tau)+pr);}
  printf("p_big (some circuit of the word graph with %d < size <= %d): log2 <= %.4Lf\n",c0,WK,get());
  for(int d=1;d<=8;d++){reset();for(int j=d;j<=c0*d&&j<=W;j++){int tau=j-d;if(tau>rho)continue;long double pr=16.0L*j*log2l((long double)(smax+tau)/3048.0L);add(lC(W,j)+lC(rho,tau)+pr);}
    printf("p_nul[%d] (nullity of the union of circuits of size <= %d is >= %d): log2 <= %.4Lf   [dominant C(%d,%d)(s/3048)^(16*%d): %.4Lf]\n",d,c0,d,get(),W,d,d,lC(W,d)+16.0L*d*log2l(smax/3048.0L));}
  // (3) minimal violators with a pad word or a block vertex, words from all 8B (any K_mix of <= kappa blocks)
  reset();for(int i=0;i<=padw;i++)for(int h=0;h<=hmax;h++){if(i+h==0)continue;for(int j=0;j<=WK;j++){int tau=i+j+h-1;if(tau<16*i||tau>rho)continue;long E=16L*j+128L*h;if(2L*tau-16*i>E)continue;
    long double pr=(smax+tau>=3048)?0:E*log2l((long double)(smax+tau)/3048.0L);add(lC(padw,i)+lC(W,j)+lC(hmax,h)+lC(rho-16*i,tau-16*i)+pr);}}
  printf("p_IH (minimal violator containing a pad word or a block vertex, any K_mix): log2 <= %.4Lf\n",get());
  // (4) all-words deficiency tail (only meaningful when all mixed words are left vertices: kappa = B)
  if(kappa>=B)for(int d=1;d<=8;d++){reset();for(int i=0;i<=padw;i++)for(int j=0;j<=W;j++){if(i+j==0)continue;int tau=i+j-d;if(tau<0||tau<16*i||tau>rho)continue;long E=16L*j;if(2L*tau-16*i>E)continue;
      long double pr=(smax+tau>=3048)?0:E*log2l((long double)(smax+tau)/3048.0L);add(lC(padw,i)+lC(W,j)+lC(rho-16*i,tau-16*i)+pr);}
    printf("p_def[%d] (all %d mixed words as left vertices, deficiency >= %d): log2 <= %.4Lf\n",d,W,d,get());}
  rule:
  // (5) mixer rule (pads of the reserve are never selected): fixed K_mix, deficiency >= 1
  reset();for(int i=0;i<=padw;i++)for(int j=0;j<=WK;j++)for(int h=0;h<=hmax;h++){if(i+j+h==0)continue;int tau=i+j+h-1;if(tau<16*i||tau>rho)continue;long E=16L*j+128L*h;if(2L*tau-16*i>E)continue;if(E==0)continue;
    if(tau==0)continue; long double pr=(tau>=nmin)?0:E*log2l((long double)tau/(long double)nmin);add(lC(padw,i)+lC(WK,j)+lC(hmax,h)+lC(rho-16*i,tau-16*i)+pr);}
  printf("p_rule (mixer rule, fixed K_mix, deficiency >= 1): log2 <= %.4Lf\n",get());
  return 0;}
