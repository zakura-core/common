// kpos.c -- position-only core (K): the fixed vectors
//   sigma_beta (k) = X_k(beta)        beta  in A1 (n1 distinct level-1 positions, < 2^16)
//   sigma'_alpha(k) = X_{8k}(alpha)   alpha in A0 (n0 distinct level-0 positions, < 2^17)
// restricted to a block set K1; compare the rank on K1 with the rank on all nonzero blocks.
#include "prelude.h"
static int rank_mat(F*M,int r,int c){ int rk=0; for(int col=0;col<c&&rk<r;col++){ int p=-1; for(int i=rk;i<r;i++) if(!fis0(M[i*c+col])){p=i;break;} if(p<0)continue;
  if(p!=rk) for(int j=0;j<c;j++){F t=M[p*c+j];M[p*c+j]=M[rk*c+j];M[rk*c+j]=t;}
  F iv=finv(M[rk*c+col]); for(int i=rk+1;i<r;i++){ F f=fmul(M[i*c+col],iv); if(fis0(f))continue; for(int j=col;j<c;j++) M[i*c+j]=fadd(M[i*c+j],fmul(f,M[rk*c+j])); } rk++; } return rk; }
int main(int argc,char**argv){
  long trials=1000; uint64_t seed=1; int n0=38,n1=29; int nk=96; int mode=0; int lowbits0=17, lowbits1=16;
  for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-trials")) trials=atol(argv[++i]); else if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-nk")) nk=atoi(argv[++i]); else if(!strcmp(argv[i],"-mode")) mode=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-low0")) lowbits0=atoi(argv[++i]); else if(!strcmp(argv[i],"-low1")) lowbits1=atoi(argv[++i]); }
  basis_init(); long fail=0, alias=0; long hist[8]={0};
  #pragma omp parallel
  {
    uint64_t s0=seed*0x9E3779B97F4A7C15ULL+omp_get_thread_num()*7919+1, s1=seed^0xD1B54A32D192ED03ULL;
    #define R64 ({ uint64_t a=s0,b=s1,r=a+b; b^=a; s0=((a<<24)|(a>>40))^b^(b<<16); s1=(b<<37)|(b>>27); r; })
    for(int i=0;i<20;i++) (void)R64;
    F full[2048], l1[256]; int n=n0+n1; F*M=aligned_alloc(16,(size_t)n*256*sizeof(F)); F*Mk=aligned_alloc(16,(size_t)n*256*sizeof(F)); int cols[256];
    #pragma omp for schedule(dynamic,16)
    for(long t=0;t<trials;t++){
      int p0[64],p1[64];
      for(int i=0;i<n0;){ int p=(int)(R64&((1u<<lowbits0)-1)); int d=0; for(int j=0;j<i;j++) if(p0[j]==p)d=1; if(!d)p0[i++]=p; }
      for(int i=0;i<n1;){ int p=(int)(R64&((1u<<lowbits1)-1)); int d=0; for(int j=0;j<i;j++) if(p1[j]==p)d=1; if(!d)p1[i++]=p; }
      for(int i=0;i<n0;i++){ basis_at(11,fbits(p0[i]),fone(),full); for(int k=0;k<256;k++) M[i*256+k]=full[8*k]; }
      for(int i=0;i<n1;i++){ basis_at(8,fbits(p1[i]),fone(),l1); for(int k=0;k<256;k++) M[(n0+i)*256+k]=l1[k]; }
      for(int i=0;i<n;i++) for(int k=16;k<20;k++) M[i*256+k]=fz();
      // K1
      int nc=0; for(int k=0;k<16;k++) cols[nc++]=k;
      if(mode==0){ for(int k=20;k<20+nk;k++) cols[nc++]=k; }
      else { char used[256]={0}; int c=0; while(c<nk){ int k=20+(int)(R64%236); if(!used[k]){used[k]=1;c++;} } for(int k=20;k<256;k++) if(used[k]) cols[nc++]=k; }
      for(int i=0;i<n;i++) for(int c=0;c<nc;c++) Mk[i*nc+c]=M[i*256+cols[c]];
      int rk=rank_mat(Mk,n,nc); int rf=rank_mat(M,n,256);
      #pragma omp critical
      { if(rk!=rf){ fail++; if(fail<=5){ printf("FAIL trial %ld rankK1=%d rankfull=%d\n",t,rk,rf); } } if(rf<n) alias++; int d=n-rf; if(d>7)d=7; hist[d]++; }
    }
  }
  printf("trials=%ld n0=%d n1=%d mode=%d nk=%d low0=%d low1=%d : rank(K1)!=rank(all) in %ld trials ; full-space rank deficient (identities) in %ld trials ; deficiency histogram:",trials,n0,n1,mode,nk,lowbits0,lowbits1,fail,alias);
  for(int i=0;i<8;i++) printf(" %ld",hist[i]); printf("\n"); return 0; }
