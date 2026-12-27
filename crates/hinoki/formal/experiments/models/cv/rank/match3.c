// Union bound for the matching deficiency, general design of cv-rank.md section 6:
// left: 129 pad words (16 private pads), 8*nsel word vertices (16 coordinates), B-nsel block vertices (128 coordinates);
// right: 2099 non-reserve pads; at most 966 reserved candidates of 3048 per final lane.
// p_t = sum_{i,j,h} C(129,i) C(8 nsel,j) C(B-nsel,h) C(2099-16i,tau-16i) min(1,((966+tau)/3048)^(16j+128h)),
// tau=i+j+h-t, 16i<=tau<=2099, 2tau-16i<=16j+128h, (i,j,h)!=0.  log-sum-exp in long double; each term raised by 1e-6.
// mode "blk": only i,h (j=0), t=1: probability that pad words + block vertices cannot all be matched.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static long double lf[40000];
static long double lc(int n,int k){ if(k<0||k>n) return -INFINITY; return (lf[n]-lf[k]-lf[n-k]); }
int main(int argc,char**argv){ int B=atoi(argv[1]), nsel=atoi(argv[2]); int blk=argc>4&&!strcmp(argv[4],"blk"); int tmax=atoi(argv[3]);
  lf[0]=0; for(int n=1;n<40000;n++) lf[n]=lf[n-1]+log2l((long double)n);
  const int R=2099, RES=966, PW=129; int W=8*nsel, H=B-nsel;
  for(int t=1;t<=tmax;t++){ long double mx=-INFINITY; int bi=0,bj=0,bh=0; long double acc=0; // acc relative to 2^mxref
    // two passes: find max, then sum
    for(int pass=0;pass<2;pass++){ acc=0;
      for(int i=0;i<=PW;i++){ long double ci=lc(PW,i);
        for(int h=0;h<=H;h++){ long double ch=lc(H,h);
          for(int j=0;j<=(blk?0:W);j++){ if(!i&&!j&&!h) continue; int tau=i+j+h-t; if(tau<16*i||tau<0||tau>R) continue; long E=16L*j+128L*h; if(2L*tau-16L*i>E) continue;
            int s=RES+tau; long double A= s>=3048? 0 : E*log2l((long double)s/3048.0L);
            long double term=ci+ch+lc(W,j)+lc(R-16*i,tau-16*i)+A+1e-6L;
            if(pass==0){ if(term>mx){mx=term;bi=i;bj=j;bh=h;} } else acc+=powl(2.0L,term-mx); } } } }
    printf("B=%d nsel=%d%s t=%d: log2 p_t <= %.4Lf ; largest term (i,j,h)=(%d,%d,%d) log2 %.4Lf\n",B,nsel,blk?" [pad words + block vertices only]":"",t,mx+log2l(acc)+1e-6L,bi,bj,bh,mx); fflush(stdout); }
  return 0; }
