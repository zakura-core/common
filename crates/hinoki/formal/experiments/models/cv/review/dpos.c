// reviewer's own positional-distance tool for G16 (N=2^16): block slices of opened positions, K_U = [0,24) u [kb,512).
// level-0 slice of position p (< 2^18): k -> X_{8k}(alpha_p); level-1 slice of q (< 2^17): k -> X_k(beta_q).
#include "gfr.h"
static F nrm[18], inrm[18];
static void basis_init(void){ for(int i=0;i<18;i++){ F v; v.lo = 1ull<<i; v.hi=0; for(int j=0;j<i;j++) v=fmul(v,fadd(v,nrm[j])); nrm[i]=v; inrm[i]=finv(v);} }
// S[i] = normalised subspace polynomial S_i at point, i < 18
static void subs(F point, F *S){ F v=point; for(int i=0;i<18;i++){ S[i]=fmul(v,inrm[i]); v=fmul(v,fadd(v,nrm[i])); } }
static void slice(int level, uint64_t pos, F *out /*512*/){ F S[18]; F pt={pos,0}; subs(pt,S); int sh = level==0?3:0;
  out[0]=fone(); int len=1; for(int b=0;b<9;b++){ for(int j=0;j<len;j++) out[len+j]=fmul(out[j],S[b+sh]); len*=2; } }
static int kb=270;
static int rank_on(F *Pm, int rows, const uint8_t *keep){ // columns k in K_U with keep[k]
  static F W[66*512]; int C=0; int cols[512]; for(int k=0;k<512;k++) if((k<24||k>=kb)&&keep[k]) cols[C++]=k;
  for(int r=0;r<rows;r++) for(int c=0;c<C;c++) W[r*C+c]=Pm[r*512+cols[c]];
  return echelon(W,rows,C,NULL,NULL); }
// certificate: 11 consecutive groups of mixed blocks; all choices of tau groups removed keep the rank => d_pos >= tau+1
static int cert(F *Pm,int rows,int tau,int full){ int B=512-kb; int g=(B+10)/11; uint8_t keep[512];
  int idx[11]; for(int i=0;i<tau;i++) idx[i]=i;
  for(;;){ memset(keep,1,512); for(int i=0;i<tau;i++) for(int k=kb+idx[i]*g;k<kb+(idx[i]+1)*g&&k<512;k++) keep[k]=0;
    if(rank_on(Pm,rows,keep)!=full) return 0;
    int i=tau-1; while(i>=0&&idx[i]==11-tau+i) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<tau;j++) idx[j]=idx[j-1]+1; }
  return 1; }
static int distinct(uint64_t *a,int n,uint64_t v){ for(int i=0;i<n;i++) if(a[i]==v) return 0; return 1; }
int main(int argc,char**argv){
  basis_init();
  // self test: S_i vanishes on span(1..x^(i-1)), S_i(x^i)=1
  { F S[18]; for(int i=1;i<18;i++){ F pt={(1ull<<i)-1,0}; subs(pt,S); if(!fis0(S[i])){puts("S vanish FAIL");return 1;} F p2={1ull<<i,0}; subs(p2,S); if(!feq(S[i],fone())){puts("S norm FAIL");return 1;} } }
  const char*mode=argv[1]; int n=atoi(argv[2]); rs_state=strtoull(argv[3],0,10); if(argc>4) kb=atoi(argv[4]);
  static F Pm[66*512]; uint8_t keep[512]; int hist[12]={0}; int lowrank=0;
  for(int t=0;t<n;t++){
    uint64_t p0[38],p1[28]; int n0=0,n1=0; uint64_t c0=0;
    if(!strcmp(mode,"fam17")){ c0 = 256 + 32*(rnd64()%((1<<15)/32-8)); for(int j=0;j<32;j++) p0[n0++]=8*(c0+j)+(rnd64()&7); for(int j=0;j<16;j++) p1[n1++]=j; }
    if(!strcmp(mode,"fam18")){ c0 = 256 + 32*(rnd64()%((1<<15)/32-8)); for(int j=0;j<32;j++) p0[n0++]=8*(c0+j)+(rnd64()&7); }
    if(!strcmp(mode,"mix32")){ c0 = 256 + 32*(rnd64()%((1<<15)/32-8)); for(int j=0;j<32;j++) p0[n0++]=8*(c0+j)+(rnd64()&7);
      uint64_t q0=256+32*(rnd64()%4000); int skip[4]; for(int i=0;i<4;i++){ again: skip[i]=rnd64()%32; for(int j=0;j<i;j++) if(skip[j]==skip[i]) goto again; }
      for(int j=0;j<32;j++){ int sk=0; for(int i=0;i<4;i++) if(skip[i]==j) sk=1; if(!sk) p1[n1++]=q0+j; } }
    if(!strcmp(mode,"cos16")){ // two 16-cosets of level-0 classes, one 16-coset of level-1 positions (aligned or not)
      for(int r=0;r<2;r++){ c0=256+16*(rnd64()%2000); for(int j=0;j<16;j++){ uint64_t v=8*(c0+j)+(rnd64()&7); if(distinct(p0,n0,v)) p0[n0++]=v; } }
      uint64_t q0=256+16*(rnd64()%8000); for(int j=0;j<16;j++) p1[n1++]=q0+j; }
    if(!strcmp(mode,"alias")){ // level-0 classes equal to level-1 positions (p>>3 = q), cosets
      uint64_t q0=256+32*(rnd64()%4000); for(int j=0;j<28;j++){ p1[n1++]=q0+j; p0[n0++]=8*(q0+j)+(rnd64()&7);} }
    while(n0<38){ uint64_t v=rnd64()&((1<<18)-1); if(distinct(p0,n0,v)) p0[n0++]=v; }
    while(n1<28){ uint64_t v=rnd64()&((1<<17)-1); if(distinct(p1,n1,v)) p1[n1++]=v; }
    for(int i=0;i<38;i++) slice(0,p0[i],Pm+i*512); for(int i=0;i<28;i++) slice(1,p1[i],Pm+(38+i)*512);
    memset(keep,1,512); int full=rank_on(Pm,66,keep);
    int d=0; for(int tau=6;tau<=9;tau++){ if(cert(Pm,66,tau,full)) d=tau+1; else break; }
    // d = certified lower bound (0 means: not even tau=6 certified -> examine)
    if(d==0){ int lo=0; for(int tau=1;tau<=5;tau++){ if(cert(Pm,66,tau,full)) lo=tau+1; else break; } d=lo; lowrank++; printf("  LOW CERT t=%d certified d_pos>=%d full rank %d\n",t,d,full); }
    hist[d]++;
    if(!strcmp(mode,"mix32")){ int found=0; for(int kap=0;kap<32;kap++){ memset(keep,1,512); int cnt=0; for(int k=kb;k<512;k++) if(k%32==kap){keep[k]=0;cnt++;} int r=rank_on(Pm,66,keep);
        int worst=full; for(int k=kb;k<512;k++) if(k%32==kap){ keep[k]=1; int r2=rank_on(Pm,66,keep); if(r2<worst) worst=r2; keep[k]=0; }
        if(worst<full){ found=1; printf("  !!! t=%d kappa=%d: codeword on %d-1 blocks (rank after restoring one %d < %d)\n",t,kap,cnt,worst,full);} }
      if(!found) printf("  t=%d mix32: no codeword on (blocks = kappa mod 32) minus one, any kappa; full rank %d\n",t,full); }
    if(!strcmp(mode,"fam17")||!strcmp(mode,"fam18")){ // exhibit the short codeword: remove blocks = kappa0 mod 32 (>= kb)
      for(int kap=0;kap<32;kap+= (kap==0?13:(kap==13?11:8))){ memset(keep,1,512); int cnt=0; for(int k=kb;k<512;k++) if(k%32==kap){keep[k]=0;cnt++;} int r=rank_on(Pm,66,keep);
        // also all-but-one of them
        int worst=full; for(int k=kb;k<512;k++) if(k%32==kap){ keep[k]=1; int r2=rank_on(Pm,66,keep); if(r2<worst) worst=r2; keep[k]=0; }
        printf("  t=%d class base %lu: full rank %d; remove %d blocks = %d mod 32: rank %d; min rank after restoring one: %d\n",t,(unsigned long)c0,full,cnt,kap,r,worst); }
    }
  }
  printf("mode=%s n=%d kb=%d: certified lower bounds histogram (d_pos >= index):",mode,n,kb); for(int i=0;i<12;i++) if(hist[i]) printf(" [%d]:%d",i,hist[i]); printf(" ; sets not certified >=7: %d\n",lowrank);
  return 0; }
