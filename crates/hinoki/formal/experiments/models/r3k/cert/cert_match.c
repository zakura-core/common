// cert_match.c -- outward-rounded union bound for the matching deficiency (integer fixed point, unit 2^-32 bit).
// usage: cert_match tables.bin P R RES NMB KM mode(0 loose,1 unif,2 fixed) TMAX out.bin
// Every term is added to a histogram bucket whose exponent is >= the certified upper bound of its log2;
// sum_hist.py adds the buckets in exact rationals.  No floating point is used for any certified quantity.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
typedef int64_t i64; typedef unsigned __int128 u128;
#define U32 ((i64)1<<32)
#define NEG (-(((i64)1)<<61))
static i64 NMAX,BMAX,*L2UP,*L2DN,*LFUP,*LFDN,*LW,EXPUP[1024];
static inline i64 lCup(i64 n,i64 k){ if(k<0||k>n) return NEG; return LFUP[n]-LFDN[k]-LFDN[n-k]; }
// upper bound of log2(sum 2^(x_k/2^32))
static i64 lse(const i64*x,int n){
  i64 M=NEG; for(int k=0;k<n;k++) if(x[k]>M) M=x[k];
  if(M<=NEG/2) return NEG;
  u128 S=0;
  for(int k=0;k<n;k++){ if(x[k]<=NEG/2) continue; i64 d=M-x[k]; i64 s=d>>32; i64 f=d&(U32-1); int idx=(int)(f>>22);
    u128 w = s>=60 ? 1 : (u128)((EXPUP[idx]>>s)+1); S+=w; }
  int k=0; { u128 t=S; while(t){k++; t>>=1;} }            // S < 2^k , k>=61
  i64 top=(i64)(S>>(k-11));                                 // 1024..2047
  return M + ((i64)(k-11-60))*U32 + L2UP[top+1];
}
#define HLO (-2200)
#define HHI (600)
#define RES_ 64
#define NB ((HHI-HLO)*RES_+2)
static inline int bucket(i64 x){ // exponent bucket index b: value 2^(HLO + b/64) >= 2^(x/2^32)
  i64 q = x - (i64)HLO*U32; if(q<=0) return 0; i64 b=(q + (U32/RES_) - 1)/(U32/RES_); if(b>=NB-1) return NB-1; return (int)b; }
int main(int argc,char**argv){
  if(argc<10){fprintf(stderr,"usage\n");return 1;}
  FILE*f=fopen(argv[1],"rb"); i64 hdr[2]; if(fread(hdr,8,2,f)!=2) return 1; NMAX=hdr[0]; BMAX=hdr[1];
  L2UP=malloc(8*(NMAX+1)); L2DN=malloc(8*(NMAX+1)); LFUP=malloc(8*(NMAX+1)); LFDN=malloc(8*(NMAX+1));
  if(fread(L2UP,8,NMAX+1,f)!=(size_t)NMAX+1||fread(L2DN,8,NMAX+1,f)!=(size_t)NMAX+1) return 1;
  i64 JM=8*BMAX; LW=malloc(8*(BMAX+1)*(JM+1)); if(fread(LW,8,(BMAX+1)*(JM+1),f)!=(size_t)((BMAX+1)*(JM+1))) return 1;
  if(fread(EXPUP,8,1024,f)!=1024) return 1; fclose(f);
  LFUP[0]=LFDN[0]=0; for(i64 n=1;n<=NMAX;n++){ LFUP[n]=LFUP[n-1]+L2UP[n]; LFDN[n]=LFDN[n-1]+L2DN[n]; }
  i64 P=atol(argv[2]),R=atol(argv[3]),RES=atol(argv[4]),NMB=atol(argv[5]),KM=atol(argv[6]); int mode=atoi(argv[7]); int TMAX=atoi(argv[8]);
  i64 SP=P-R, NP=SP/16, ALLOWED=P-P/128;
  if(KM>NMB) KM=NMB; if(KM>BMAX){fprintf(stderr,"KM>BMAX\n");return 1;}
  i64 JMAX=8*KM, HMAX = (mode==2)? NMB-KM : NMB;
  if(((mode==2)?16*JMAX+128*HMAX:128*NMB)>NMAX||8*NMB>NMAX){fprintf(stderr,"NMAX too small\n");return 1;}
  // count table CNT[j][h]
  i64 *CNT=malloc(8*(JMAX+1)*(HMAX+1));
  #pragma omp parallel for schedule(dynamic,4)
  for(i64 j=0;j<=JMAX;j++){ i64 tmp[256];
    for(i64 h=0;h<=HMAX;h++){ i64 c=NEG; i64 bmin=(j+7)/8;
      if(mode==0){ if(h<=NMB-bmin) c=lCup(8*NMB,j)+lCup(NMB-bmin,h); }
      else if(mode==2){ c=lCup(8*KM,j)+lCup(NMB-KM,h); }
      else { int n=0; for(i64 b=bmin;b<=KM&&b<=j&&b<=NMB-h;b++){ i64 w=LW[b*(JM+1)+j]; if(w<0) continue; tmp[n++]=w+lCup(NMB-h,b); }
             if(j==0){ c=lCup(NMB,h); } else if(n>0) c=lCup(NMB,h)+lse(tmp,n); }
      CNT[j*(HMAX+1)+h]=c; } }
  int nth=omp_get_max_threads();
  uint64_t *H=calloc((size_t)nth*(TMAX+1)*NB,8);
  i64 *best=malloc(8*nth*(TMAX+1)*6); for(int k=0;k<nth*(TMAX+1)*6;k++) best[k]=NEG;
  uint64_t *nterms=calloc(nth*(TMAX+1),8), *nB=calloc(nth*(TMAX+1),8);
  i64 Dn_all=ALLOWED;
  #pragma omp parallel for schedule(dynamic,2)
  for(i64 j=0;j<=JMAX;j++){ int th=omp_get_thread_num(); i64 *xs=malloc(8*4100);
    for(i64 h=0;h<=HMAX;h++){ i64 cnt=CNT[j*(HMAX+1)+h]; if(cnt<=NEG/2) continue;
      i64 E=16*j+128*h; i64 nl=j+h; if(nl>NMB) nl=NMB; i64 D=ALLOWED-nl+1; i64 LDdn=L2DN[D];
      for(i64 i=0;i<=NP;i++){ if(i+j+h<1) continue; if(15*i>j+h) break;
        i64 ci=lCup(NP,i);
        for(int t=1;t<=TMAX;t++){ i64 T=i+j+h-t; if(T<16*i) break; if(T<0) break; if(T>SP) continue;
          i64 e0=2*T-16*i; if(e0<0) e0=0; if(e0>E) continue;
          i64 pre=ci+cnt+lCup(SP-16*i,T-16*i);
          i64 a=T,b=RES; i64 lA = (a+b>=Dn_all)? 0 : E*(L2UP[a+b]-L2DN[Dn_all]); if(lA>0) lA=0;
          i64 pr=lA; int usedB=0;
          if(e0>0 && a>0 && pre+lA > (i64)(HLO-50)*U32){
            i64 La=L2UP[a],Lb=L2UP[b];
            i64 f0=lCup(E,e0)+e0*La+(E-e0)*Lb-E*LDdn;
            if(f0<lA){ // explicit terms e0..es, es the first e with ratio (E-e)a/((e+1)b) <= 1/q; then sum_{e>es} <= term(es)/(q-1)
              for(int pass=0;pass<2&&!usedB;pass++){ i64 q = pass==0 ? 64 : 2;
                i64 es=(q*E*a-b)/(q*a+b); if(es<e0) es=e0; if(es>E) es=E;
                while(es>e0 && q*(E-(es-1))*a<=es*b) es--;
                while(es<E && q*(E-es)*a>(es+1)*b) es++;
                i64 n=es-e0+1;
                if(n<=4000){ int m=0; for(i64 e=e0;e<=es;e++) xs[m++]=lCup(E,e)+e*La+(E-e)*Lb-E*LDdn;
                  if(es<E){ xs[m]=xs[m-1]-L2DN[q-1]; m++; }
                  i64 lB=lse(xs,m); if(lB<pr){ pr=lB; usedB=1; } } } } }
          i64 x=pre+pr;
          H[((size_t)th*(TMAX+1)+t)*NB+bucket(x)]++; nterms[th*(TMAX+1)+t]++; nB[th*(TMAX+1)+t]+=usedB;
          i64 *bb=best+(th*(TMAX+1)+t)*6; if(x>bb[0]){bb[0]=x;bb[1]=i;bb[2]=j;bb[3]=h;bb[4]=T;bb[5]=usedB;}
        } } }
    free(xs); }
  f=fopen(argv[9],"wb"); i64 meta[12]={P,R,RES,NMB,KM,mode,TMAX,NB,HLO,RES_,SP,NP}; fwrite(meta,8,12,f);
  for(int t=1;t<=TMAX;t++){ uint64_t *acc=calloc(NB,8); i64 bst[6]={NEG,0,0,0,0,0}; uint64_t nt=0,nb=0;
    for(int th=0;th<nth;th++){ uint64_t*h=H+((size_t)th*(TMAX+1)+t)*NB; for(int k=0;k<NB;k++) acc[k]+=h[k];
      i64*bb=best+(th*(TMAX+1)+t)*6; if(bb[0]>bst[0]) memcpy(bst,bb,48); nt+=nterms[th*(TMAX+1)+t]; nb+=nB[th*(TMAX+1)+t]; }
    fwrite(acc,8,NB,f); fwrite(bst,8,6,f); fwrite(&nt,8,1,f); fwrite(&nb,8,1,f); free(acc); }
  fclose(f); return 0; }
