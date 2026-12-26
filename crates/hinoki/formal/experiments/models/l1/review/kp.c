// kp.c -- reviewer's positional tester. For a position set (Q0,Q1) and e1, computes for every unopened level-1 row x
//   k_pos(x) (l1-rank section 2 = n_Spec of l1-lab section 3), exactly from the definition, and compares with
//   (R) l1-rank Theorems B+D: outside E_GP' u E_L1: cbar(x)=0 or k_pos(x) <= n(x)
//   (A) l1-alt Theorem D:    cbar(x) notin span bbar => k_pos=0 ; else k_pos <= min_{P* Good, beta!=0} n_{P*} + n_Bad
#include "gf.h"
#define NK 252
static int Kidx[NK];
static int Q0[64],Q1[64],n0=37,n1=28;
static F e1[8];
static F C1[28*NK]; static int C1piv[28]; static int rC1;
static void restrictK(F*full,F*o){for(int i=0;i<NK;i++)o[i]=full[Kidx[i]];}
static void red(F*v,F*E,int*piv,int r,int cols){for(int i=0;i<r;i++){F f=v[piv[i]];if(!is0(f))for(int k=0;k<cols;k++)v[k]=add(v[k],mul(f,E[i*cols+k]));}}
static int isz(F*v,int n){for(int i=0;i<n;i++)if(!is0(v[i]))return 0;return 1;}
static int shell_lo(int x){ if(x<2)return x; int s=31-__builtin_clz(x); return 1<<s; }
static int shell_sz(int x){ if(x<2)return 1; return shell_lo(x); }
static int inQ1(int y){for(int i=0;i<n1;i++)if(Q1[i]==y)return 1;return 0;}
static int cmpd(const void*a,const void*b){return *(int*)b-*(int*)a;}
static long tot_sets=0,tot_nonexc=0,tot_rows_pos=0,viol_R=0,viol_A=0,viol_span=0,rows_checked_R=0,rows_checked_A=0,tightR=0,tightA=0,nonalias_pos=0,zero_rows=0,rpos_sets=0,bad_sets=0;
static int verbose=0;
static void run_set(const char*tag){
  tot_sets++;
  F full[256],v[NK];
  // C1
  for(int i=0;i<n1;i++){cvec(Q1[i],full);restrictK(full,&C1[i*NK]);} rC1=echelon(C1,n1,NK,C1piv);
  // occupied octets in order of first appearance
  int O[64],nP[64],m=0; for(int i=0;i<n0;i++){int P=Q0[i]>>3,j;for(j=0;j<m;j++)if(O[j]==P)break; if(j==m){O[m]=P;nP[m]=0;m++;} nP[j]++;}
  static F bb[64*NK]; for(int j=0;j<m;j++){bvec(O[j],full);restrictK(full,&bb[j*NK]);red(&bb[j*NK],C1,C1piv,rC1,NK);}
  // Good/Bad (alt): sequential; keep echelon EG of Good bbar with transformation to recover coefficients
  static F EG[64*(NK+64)]; int EGpiv[64]; int ng=0; int good[64],goodidx[64]; int nBad=0;
  int W=NK+64;
  for(int j=0;j<m;j++){ F row[NK+64]; memcpy(row,&bb[j*NK],sizeof(F)*NK); for(int k=0;k<64;k++)row[NK+k]=Z(); row[NK+j]=ONE();
    for(int i=0;i<ng;i++){F f=row[EGpiv[i]];if(!is0(f))for(int k=0;k<W;k++)row[k]=add(row[k],mul(f,EG[i*W+k]));}
    int p=-1;for(int k=0;k<NK;k++)if(!is0(row[k])){p=k;break;}
    if(p<0){good[j]=0;nBad+=nP[j];} else {good[j]=1; F iv=inv(row[p]); for(int k=0;k<W;k++)row[k]=mul(row[k],iv);
      for(int i=0;i<ng;i++){F f=EG[i*W+p];if(!is0(f))for(int k=0;k<W;k++)EG[i*W+k]=add(EG[i*W+k],mul(f,row[k]));}
      memcpy(&EG[ng*W],row,sizeof(F)*W); EGpiv[ng]=p; goodidx[ng]=j; ng++; } }
  int r=m-ng; // relations of occupied octets modulo C1
  // l1-rank exception flags
  int occ[64]; memcpy(occ,nP,sizeof(int)*m); qsort(occ,m,sizeof(int),cmpd);
  int Nm=0,Npm=0; for(int i=0;i<r+2&&i<m;i++)Nm+=occ[i]; for(int i=1;i<r+3&&i<m;i++)Npm+=occ[i];
  int low=0; for(int j=0;j<m;j++)if(O[j]<32)low++;
  int L1=0; for(int i=0;i<n1;i++)if(Q1[i]>=16&&Q1[i]<32)L1++;
  int exc=(Npm>=8)||(Nm>=8&&low>=2)||(L1>=11);
  if(!exc)tot_nonexc++; if(r>0)rpos_sets++; if(nBad>0)bad_sets++;
  // tensors abar(p) (x) bbar(P_p): abar = a - (a0/e1_0) e1, coords 1..7
  static F TT[44*7*NK]; int TW=7*NK; int Tpiv[44];
  F ie=inv(e1[0]);
  for(int i=0;i<n0;i++){ F a[8];avec(Q0[i],a); F f=mul(a[0],ie); int P=Q0[i]>>3,j; for(j=0;j<m;j++)if(O[j]==P)break;
    for(int l=1;l<8;l++){F al=add(a[l],mul(f,e1[l])); for(int k=0;k<NK;k++)TT[i*TW+(l-1)*NK+k]=mul(al,bb[j*NK+k]);} }
  int R37=echelon(TT,n0,TW,Tpiv);
  // two random annihilators of C1+B for the scan
  F h[2][NK]; for(int t=0;t<2;t++){ for(int k=0;k<NK;k++)h[t][k]=frand();
    // enforce h.(EG rows)=0 and h.(C1 rows)=0 : pivots of EG are outside C1 pivots (bb reduced); solve EG first? rows of EG have zeros at C1 pivots, C1 rows may be nonzero at EG pivots.
    for(int i=0;i<ng;i++){F s=Z();for(int k=0;k<NK;k++)if(k!=EGpiv[i])s=add(s,mul(h[t][k],EG[i*W+k])); int isp=0;for(int q=0;q<ng;q++)if(q!=i&&0)isp=1; (void)isp; h[t][EGpiv[i]]=s; }
    // EG is fully reduced among itself (pivot columns of other Good rows are zero), so the above is consistent
    for(int i=0;i<rC1;i++){F s=Z();for(int k=0;k<NK;k++)if(k!=C1piv[i])s=add(s,mul(h[t][k],C1[i*NK+k])); h[t][C1piv[i]]=s;}
    // C1 pivot columns are zero in EG rows, so EG equations stay valid
  }
  for(int x=0;x<65536;x++){ if(inQ1(x))continue;
    cvec(x,full); restrictK(full,v);
    F d0=Z(),d1=Z(); for(int k=0;k<NK;k++){d0=add(d0,mul(h[0][k],v[k]));d1=add(d1,mul(h[1][k],v[k]));}
    int cand=is0(d0)&&is0(d1);
    if(!cand) continue;            // cbar(x) not in span(bbar): k_pos = 0 by the functional argument (checked below on samples)
    red(v,C1,C1piv,rC1,NK);
    int kpos; F coef[64]; int inspan=1; int cz=isz(v,NK);
    if(cz){kpos=7; zero_rows++;}
    else {
      // coefficients in the Good basis
      F w[NK]; memcpy(w,v,sizeof w); for(int i=0;i<ng;i++){coef[i]=w[EGpiv[i]]; if(!is0(coef[i]))for(int k=0;k<NK;k++)w[k]=add(w[k],mul(coef[i],EG[i*W+k]));}
      inspan=isz(w,NK);
      static F M[44*7*NK]; memcpy(M,TT,sizeof(F)*R37*TW); 
      for(int l=0;l<7;l++){ for(int k=0;k<TW;k++)M[(R37+l)*TW+k]=Z(); for(int k=0;k<NK;k++)M[(R37+l)*TW+l*NK+k]=v[k]; }
      int R44=echelon(M,R37+7,TW,NULL); kpos=7+R37-R44;
    }
    if(!inspan){ if(kpos!=0)viol_span++; continue; }
    // n(x) of l1-rank
    int nx=0; if(x<16){ int lo=shell_lo(x),sz=shell_sz(x),ok=1; for(int y=lo;y<lo+sz;y++) if(y!=x&&!inQ1(y))ok=0;
      if(ok) for(int i=0;i<n0;i++){int P=Q0[i]>>3; if(P>=lo&&P<lo+sz)nx++;} }
    if(kpos>0&&!cz)tot_rows_pos++;
    if(!exc&&!cz){ rows_checked_R++; if(kpos>nx){viol_R++; printf("VIOL-R %s x=%d kpos=%d n(x)=%d r=%d\n",tag,x,kpos,nx,r);} if(kpos==(nx<7?nx:7))tightR++; }
    if(!cz){ rows_checked_A++; int best=1000; for(int j=0;j<m;j++){ if(!good[j])continue; F beta=Z(); for(int i=0;i<ng;i++) if(!is0(coef[i])) beta=add(beta,mul(coef[i],EG[i*W+NK+j])); if(!is0(beta)){int b=nP[j]+nBad; if(b<best)best=b;} }
      if(best==1000){ printf("ALT-ODD %s x=%d: in span but no Good coefficient (should be cbar=0)\n",tag,x); viol_A++; }
      else { if(kpos>best){viol_A++; printf("VIOL-A %s x=%d kpos=%d bound=%d nBad=%d\n",tag,x,kpos,best,nBad);} if(kpos==(best<7?best:7))tightA++; }
      if(x>=16&&kpos>0)nonalias_pos++;
      if(verbose) printf("ROW %s x=%d kpos=%d n(x)=%d altbound=%d r=%d nBad=%d exc=%d(N'=%d N=%d low=%d L1=%d)\n",tag,x,kpos,nx,best,r,nBad,exc,Npm,Nm,low,L1); }
    else if(verbose) printf("ROW %s x=%d cbar=0 (class S candidate) r=%d exc=%d\n",tag,x,r,exc);
  }
}
static int has(int*a,int n,int v){for(int i=0;i<n;i++)if(a[i]==v)return 1;return 0;}
static void fill0(int cnt,int range,int cap){ // add random positions < range with at most cap per octet
  int guard=0; while(n0<cnt&&guard++<100000){int p=r64()%range; if(has(Q0,n0,p))continue; int c=0;for(int i=0;i<n0;i++)if((Q0[i]>>3)==(p>>3))c++; if(c>=cap)continue; Q0[n0++]=p;} 
  while(n0<cnt){int p=r64()%(1<<17); if(!has(Q0,n0,p))Q0[n0++]=p;} }
static void fill1(int cnt,int range,int max1632){ int guard=0; while(n1<cnt&&guard++<100000){int y=r64()%range; if(has(Q1,n1,y))continue; if(y>=16&&y<32){int c=0;for(int i=0;i<n1;i++)if(Q1[i]>=16&&Q1[i]<32)c++; if(c>=max1632)continue;} Q1[n1++]=y;}
  while(n1<cnt){int y=4096+r64()%(65536-4096); if(!has(Q1,n1,y))Q1[n1++]=y;} }
static int plist(const char*s,int*out){int n=0;const char*p=s;while(*p){char*e;long a=strtol(p,&e,10),b=a;if(*e=='-')b=strtol(e+1,&e,10);for(long t=a;t<=b;t++)out[n++]=(int)t;p=e;if(*p==',')p++;}return n;}
int main(int argc,char**argv){
  selftest(); { int n=0; for(int k=0;k<256;k++) if(k<16||k>=20)Kidx[n++]=k; }
  int fam=0,cnt=10; const char*p0=0,*p1=0; uint64_t seed=1;
  for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-fam"))fam=atoi(argv[++i]); else if(!strcmp(argv[i],"-n"))cnt=atoi(argv[++i]); else if(!strcmp(argv[i],"-seed"))seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-pos0"))p0=argv[++i]; else if(!strcmp(argv[i],"-pos1"))p1=argv[++i]; else if(!strcmp(argv[i],"-v"))verbose=1; }
  RS=seed*0x9E3779B97F4A7C15ULL+12345; for(int i=0;i<10;i++)r64();
  for(int it=0;it<cnt;it++){
    F x[3]; for(int i=0;i<3;i++)x[i]=frand(); e1[0]=ONE(); int len=1; for(int g=0;g<3;g++){for(int i=0;i<len;i++){F hi=mul(e1[i],x[g]);e1[i]=add(e1[i],hi);e1[len+i]=hi;}len*=2;}
    n0=0;n1=0; char tag[64]; snprintf(tag,64,"f%d.s%llu.%d",fam,(unsigned long long)seed,it);
    if(p0||p1){ if(p0)n0=plist(p0,Q0); if(p1)n1=plist(p1,Q1); fill0(37,1<<17,8); fill1(28,65536,10); }
    else switch(fam){
      case 0: fill0(37,1<<17,8); while(n1<28){int y=r64()%65536; if(!has(Q1,n1,y))Q1[n1++]=y;} break;       // uniform
      case 1: { int rg[]={256,512,1024,2048,8192}; int rr[]={32,64,128,256,1024}; int cap=1+r64()%3; fill0(20+r64()%18,rg[r64()%5],cap); fill0(37,1<<17,cap); fill1(10+r64()%19,rr[r64()%5],10); fill1(28,65536,10);} break; // dense low, capped
      case 2: { int s=r64()%4; int lo=s==0?(int)(r64()%2):(1<<s), sz=s==0?1:(1<<s); int miss=lo+r64()%sz; for(int y=lo;y<lo+sz;y++)if(y!=miss)Q1[n1++]=y;
                int k=1+r64()%6; for(int i=0;i<k;i++){int p=8*lo+r64()%(8*sz); if(!has(Q0,n0,p))Q0[n0++]=p;} int cap=1+r64()%2; fill0(n0+r64()%12,256,cap); fill0(37,1<<17,8); fill1(n1+r64()%10,64,10); fill1(28,65536,10);} break; // shell saturation
      case 3: { int k=2+r64()%6; int P=r64()%64; for(int i=0;i<k;i++){int p=8*P+r64()%8; if(!has(Q0,n0,p))Q0[n0++]=p;} fill0(37,(r64()&1)?2048:(1<<17),2); fill1(r64()%29,128,10); fill1(28,65536,10);} break; // one crowded octet
      case 4: { fill0(37,512,8); fill1(28,64,16);} break; // very dense low, exceptions likely (tests the alt bound and the E_GP' regime)
      case 5: { // rows low and many, octets low single: tries to create relations (r>0) without crowded octets
                fill1(10,32,10); fill1(28,256,10); fill0(37,8*64,1);} break;
      case 6: { // octet index = row index patterns, and aligned cosets
                int base=r64()%4096; for(int i=0;i<28;i++)Q1[n1++]=base+i; for(int i=0;i<37;i++){int p=8*((base+ (int)(r64()%64))%16384)+r64()%8; if(!has(Q0,n0,p))Q0[n0++]=p;} fill0(37,1<<17,8);} break;
    }
    run_set(tag);
  }
  printf("SUMMARY fam %d seed %llu: sets %ld, non-exceptional (outside E_GP' u E_L1) %ld, sets with r>0 %ld, sets with a Bad octet %ld | rows with cbar(x) in span(bbar): cbar=0: %ld ; k_pos>0: %ld (x>=16: %ld)\n",fam,(unsigned long long)seed,tot_sets,tot_nonexc,rpos_sets,bad_sets,zero_rows,tot_rows_pos,nonalias_pos);
  printf("   (R) rank B+D checked on %ld rows, violations %ld, equality k_pos=min(7,n(x)) in %ld | (A) alt D checked on %ld rows, violations %ld, equality in %ld | k_pos!=0 with cbar(x) notin span: %ld\n",rows_checked_R,viol_R,tightR,rows_checked_A,viol_A,tightA,viol_span);
  return 0; }
