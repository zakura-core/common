// pos.c -- positional structure for level-1 rows (attempt B). Exact GF(2^128).
// For position sets (Q0,Q1): generators c(y)|K (y in Q1), b(P)|K (P octet of Q0), K = [0,16) u [20,256).
// Classifies octets Good/Bad (Bad: b(P) in span of c(Q1) and earlier b), and searches ALL 2^16 level-1 rows x
// for exceptional rows: c(x)|K in S_pos = span(c(Q1), b(octets)). For exceptional x prints the coefficients' support.
// field / basis routines as in kr.c (commitment.rs l.266-304).
// build: gcc -O3 -march=native -fopenmp pos.c -o pos
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
typedef __m128i F;
static inline F fz(void){return _mm_setzero_si128();}
static inline F f1(void){return _mm_set_epi64x(0,1);}
static inline F fbits(uint64_t v){return _mm_set_epi64x(0,(long long)v);}
static inline int fis0(F a){return _mm_testz_si128(a,a);}
static inline F fadd(F a,F b){return _mm_xor_si128(a,b);}
static inline F fmul(F a,F b){
  F p00=_mm_clmulepi64_si128(a,b,0x00), p11=_mm_clmulepi64_si128(a,b,0x11);
  F p01=_mm_clmulepi64_si128(a,b,0x10), p10=_mm_clmulepi64_si128(a,b,0x01);
  F mid=_mm_xor_si128(p01,p10);
  F lo=_mm_xor_si128(p00,_mm_slli_si128(mid,8));
  F hi=_mm_xor_si128(p11,_mm_srli_si128(mid,8));
  F k=_mm_set_epi64x(0,0x87);
  F t=_mm_clmulepi64_si128(hi,k,0x01);
  F u=_mm_xor_si128(hi,_mm_srli_si128(t,8));
  F v=_mm_clmulepi64_si128(u,k,0x00);
  return _mm_xor_si128(_mm_xor_si128(lo,_mm_slli_si128(t,8)),v);
}
static F finv(F a){ F r=f1(); F s=fmul(a,a); for(int i=1;i<128;i++){r=fmul(r,s); s=fmul(s,s);} return r; }
static uint64_t rs;
static uint64_t rnd64(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static F nrm[18], nin[18];
static void basis_init(void){ for(int i=0;i<18;i++){F v=fbits(1ULL<<i); for(int j=0;j<i;j++) v=fmul(v,fadd(v,nrm[j])); nrm[i]=v; nin[i]=finv(v);} }
static void basis_at(int log,F point,F*out){ out[0]=f1(); int len=1; F value=point;
  for(int i=0;i<log;i++){F nz=fmul(value,nin[i]); for(int j=0;j<len;j++) out[len+j]=fmul(out[j],nz); len*=2; value=fmul(value,fadd(value,nrm[i]));} }
#define NK 252
static int Kidx[NK];
static void cvec(int y,F*o){ F t[256]; basis_at(8,fbits((uint64_t)y),t); for(int c=0;c<NK;c++) o[c]=t[Kidx[c]]; }
static void bvec(int P,F*o){ static __thread F t[2048]; basis_at(11,fbits((uint64_t)8*P),t); for(int c=0;c<NK;c++) o[c]=t[8*Kidx[c]]; }
// echelon basis with coefficient tracking
#define MAXG 80
static F E[MAXG][NK]; static F Co[MAXG][MAXG]; static int piv[MAXG]; static int ne=0; static int gid[MAXG]; // gid: generator index of row
static int ngen=0; static int gtype[MAXG], gval[MAXG]; // 0 = c(y), 1 = b(P)
// reduce v (with coefficient vector cf over generators); returns pivot or -1
static int reduce(F*v,F*cf){
  for(int i=0;i<ne;i++){ F f=v[piv[i]]; if(fis0(f)) continue; for(int c=0;c<NK;c++) v[c]=fadd(v[c],fmul(f,E[i][c])); for(int g=0;g<ngen;g++) cf[g]=fadd(cf[g],fmul(f,Co[i][g])); }
  for(int c=0;c<NK;c++) if(!fis0(v[c])) return c; return -1; }
static int addgen(int type,int val){ // returns 1 if independent (Good), 0 if dependent (Bad)
  F v[NK]; F cf[MAXG]; if(type==0) cvec(val,v); else bvec(val,v);
  for(int g=0;g<MAXG;g++) cf[g]=fz();
  int p=reduce(v,cf); if(p<0) return 0;
  gtype[ngen]=type; gval[ngen]=val; cf[ngen]=f1(); ngen++;
  F iv=finv(v[p]); for(int c=0;c<NK;c++) E[ne][c]=fmul(v[c],iv); for(int g=0;g<ngen;g++) Co[ne][g]=fmul(cf[g],iv); for(int g=ngen;g<MAXG;g++) Co[ne][g]=fz();
  piv[ne]=p; ne++; return 1; }
static int parse_list(const char*s,int*out){ int n=0; const char*p=s; while(*p){ char*e; long a=strtol(p,&e,10); long b=a; if(*e=='-'){b=strtol(e+1,&e,10);} for(long v=a;v<=b;v++) out[n++]=(int)v; p=e; if(*p==',')p++; } return n; }
int main(int argc,char**argv){
  uint64_t seed=1; int trials=1; const char*p0=NULL,*p1=NULL; int q0=37,q1=28; int verbose=0;
  for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10); else if(!strcmp(argv[i],"-trials")) trials=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-p0")) p0=argv[++i]; else if(!strcmp(argv[i],"-p1")) p1=argv[++i]; else if(!strcmp(argv[i],"-v")) verbose=1; }
  basis_init(); { int c=0; for(int k=0;k<256;k++){ if(k>=16&&k<20) continue; Kidx[c++]=k; } }
  rs=seed*0x9E3779B97F4A7C15ULL+7;
  long totbad=0, totexc=0, totcdep=0;
  for(int tr=0;tr<trials;tr++){
    int Q0[64],Q1[64],f0[64],f1n=0,f0n=0,f1l[64];
    if(p0) f0n=parse_list(p0,f0); if(p1) f1n=parse_list(p1,f1l);
    int n=0; for(int i=0;i<f0n;i++) Q0[n++]=f0[i]; while(n<q0){ int v=rnd64()&131071; int d=0; for(int i=0;i<n;i++) if(Q0[i]==v)d=1; if(!d) Q0[n++]=v; }
    n=0; for(int i=0;i<f1n;i++) Q1[n++]=f1l[i]; while(n<q1){ int v=rnd64()&65535; int d=0; for(int i=0;i<n;i++) if(Q1[i]==v)d=1; if(!d) Q1[n++]=v; }
    ne=0; ngen=0; int cdep=0, nbad=0, noct=0, oct[64], octbad[64], octn[64];
    for(int i=0;i<q1;i++) if(!addgen(0,Q1[i])){ cdep++; if(verbose) printf("  dependent c(%d)\n",Q1[i]); }
    for(int i=0;i<q0;i++){ int P=Q0[i]>>3; int j; for(j=0;j<noct;j++) if(oct[j]==P) break; if(j<noct){ octn[j]++; continue; }
      oct[noct]=P; octn[noct]=1; octbad[noct]=!addgen(1,P); if(octbad[noct]){ nbad++; if(verbose) printf("  Bad octet %d (position %d)\n",P,Q0[i]); } noct++; }
    int nmax=0, nBad=0; for(int j=0;j<noct;j++){ if(octn[j]>nmax) nmax=octn[j]; if(octbad[j]) nBad+=octn[j]; }
    // exceptional rows: exhaustive over all 2^16 rows
    int maxp=0; for(int i=0;i<ne;i++) if(piv[i]>maxp) maxp=piv[i]; int W=maxp+9; if(W>NK) W=NK;
    int nexc=0; int exc[4096];
    #pragma omp parallel for schedule(dynamic,256)
    for(int x=0;x<65536;x++){ int isq=0; for(int i=0;i<q1;i++) if(Q1[i]==x) isq=1; if(isq) continue;
      F t[256]; basis_at(8,fbits((uint64_t)x),t); F v[NK]; for(int c=0;c<W;c++) v[c]=t[Kidx[c]];
      for(int i=0;i<ne;i++){ F f=v[piv[i]]; if(fis0(f)) continue; for(int c=piv[i];c<W;c++) v[c]=fadd(v[c],fmul(f,E[i][c])); }
      int nz=0; for(int c=0;c<W;c++) if(!fis0(v[c])){nz=1;break;}
      if(!nz){
        #pragma omp critical
        { if(nexc<4096) exc[nexc++]=x; } } }
    int nconf=0;
    for(int e=0;e<nexc;e++){ int x=exc[e]; F v[NK],cf[MAXG]; cvec(x,v); for(int g=0;g<MAXG;g++) cf[g]=fz(); int p=reduce(v,cf);
      if(p>=0) continue; // false candidate (window only)
      nconf++; printf("  trial %d EXCEPTIONAL row x=%d : c(x) = comb of",tr,x); int nb=0,minn=99;
      for(int g=0;g<ngen;g++) if(!fis0(cf[g])){ printf(" %s%d",gtype[g]?"b":"c",gval[g]); if(gtype[g]){ nb++; for(int j=0;j<noct;j++) if(oct[j]==gval[g] && octn[j]<minn) minn=octn[j]; } }
      if(nb==0) printf("  => in span c(Q1): class S (d=0)\n"); else printf("  => Theorem D: d_x^U >= 7 - %d - %d\n",minn,nBad); }
    totbad+=nbad; totexc+=nconf; totcdep+=cdep;
    if(verbose||nbad||nconf||cdep||trials<=4) { printf("trial %d: dim S_pos=%d (c-dependent %d, octets %d, Bad octets %d, n_max %d, n_Bad %d), exceptional rows %d",tr,ne,cdep,noct,nbad,nmax,nBad,nconf);
      if(verbose){ printf("\n   Q0:"); for(int i=0;i<q0;i++) printf(" %d",Q0[i]); printf("\n   Q1:"); for(int i=0;i<q1;i++) printf(" %d",Q1[i]); } printf("\n"); }
    fflush(stdout);
  }
  printf("TOTAL over %d position sets: c-dependent %ld, Bad octets %ld, exceptional rows %ld\n",trials,totcdep,totbad,totexc);
  return 0; }
