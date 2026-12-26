// krx.c -- kr.c (formal/experiments/models/k0/consolidate/kr.c) extended with level-1 probe rows (-probe1 list):
// for each unopened level-1 row x prints d_x^nc = rank_U(nc+lanes x)-rank_U(nc), d_x^U = rank_U(T_0+lanes x)-dim_U T_0,
// and rank_U(coef mod nc+lanes x). Only the probe routine and its option are new.
// build: gcc -O3 -march=native -fopenmp krx.c -o krx
// kr.c -- reviewer's independent exact model of the gamma_0 = 0 view T_0 of the BEEP opening
// (Recovery stand-in Policy::new(15,[6,8],18,3,30100,Some([14,10]))).
// Written from crates/hinoki/src/pcs/beep/mod.rs l.499-528, 742-747, 769-1005,
// pcs/commitment.rs l.204-219, 266-304, binary_field.rs l.245-250, 373-388, compact_mask.rs l.47-96.
// Shares no code with rk.c / rk2.c / tri.c / k0alt.c / k0lab.c.
// build: gcc -O3 -march=native -fopenmp kr.c -o kr
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>

typedef __m128i F;
#define N 32768
static inline F fz(void){return _mm_setzero_si128();}
static inline F f1(void){return _mm_set_epi64x(0,1);}
static inline F fbits(uint64_t v){return _mm_set_epi64x(0,(long long)v);}
static inline int fis0(F a){return _mm_testz_si128(a,a);}
static inline int feq(F a,F b){F c=_mm_xor_si128(a,b);return _mm_testz_si128(c,c);}
static inline F fadd(F a,F b){return _mm_xor_si128(a,b);}
static inline F fmul(F a,F b){
  F p00=_mm_clmulepi64_si128(a,b,0x00), p11=_mm_clmulepi64_si128(a,b,0x11);
  F p01=_mm_clmulepi64_si128(a,b,0x10), p10=_mm_clmulepi64_si128(a,b,0x01);
  F mid=_mm_xor_si128(p01,p10);
  F lo=_mm_xor_si128(p00,_mm_slli_si128(mid,8));
  F hi=_mm_xor_si128(p11,_mm_srli_si128(mid,8));
  // reduce mod x^128 + x^7 + x^2 + x + 1
  F k=_mm_set_epi64x(0,0x87);
  F t=_mm_clmulepi64_si128(hi,k,0x01);            // hi.hi64 * 0x87, sits at bit 64
  F u=_mm_xor_si128(hi,_mm_srli_si128(t,8));      // low64: hi.lo64 ^ t.hi64
  F v=_mm_clmulepi64_si128(u,k,0x00);
  return _mm_xor_si128(_mm_xor_si128(lo,_mm_slli_si128(t,8)),v);
}
static F fpow2k(F a,int k){while(k--)a=fmul(a,a);return a;}
static F finv(F a){ // a^(2^128-2)
  F r=f1(); F s=fmul(a,a); for(int i=1;i<128;i++){r=fmul(r,s); s=fmul(s,s);} return r;
}
static uint64_t rs;
static uint64_t rnd64(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static F frnd(void){uint64_t a=rnd64(),b=rnd64();return _mm_set_epi64x((long long)a,(long long)b);}
static void fpr(const char*s,F a){uint64_t o[2];_mm_storeu_si128((__m128i*)o,a);printf("%s%016llx%016llx",s,(unsigned long long)o[1],(unsigned long long)o[0]);}

// ---- novel basis (commitment.rs l.266-304)
static F nrm[16], nin[16];
static void basis_init(void){
  for(int i=0;i<15;i++){F v=fbits(1ULL<<i); for(int j=0;j<i;j++) v=fmul(v,fadd(v,nrm[j])); nrm[i]=v; nin[i]=finv(v);}
}
static void basis_at(int log,F point,F*out){ // out has 1<<log entries
  out[0]=f1(); int len=1; F value=point;
  for(int i=0;i<log;i++){F nz=fmul(value,nin[i]); for(int j=0;j<len;j++) out[len+j]=fmul(out[j],nz); len*=2; value=fmul(value,fadd(value,nrm[i]));}
}
static F Xn(int n,F point){ // X_n(point), direct
  F r=f1(); F value=point; for(int i=0;i<15;i++){ if((n>>i)&1) r=fmul(r,fmul(value,nin[i])); value=fmul(value,fadd(value,nrm[i])); } return r;
}
static void interleaved(int log,int lanes_log,F z,F*out){ // mod.rs l.499-528
  int lanes=1<<lanes_log; F lp=fpow2k(z,lanes_log); static F outer[N]; F pw[64]; F p=f1();
  for(int j=0;j<lanes;j++){pw[j]=p;p=fmul(p,z);}
  basis_at(log-lanes_log,lp,outer);
  for(int i=0;i<(1<<(log-lanes_log));i++) for(int j=0;j<lanes;j++) out[i*lanes+j]=fmul(outer[i],pw[j]);
}

// ---- challenges
static int NP[7]={6,6,5,5,5,5,5};
static F hz[2],hg[2],dz[7][6],dg[7][6],xx[7],fg[7],lz[2],lg[2],sw,qg[4096];
static int Q0[4096],Q1[4096],q0=37,q1=28;
static int unitrows=0; // replace opened level-0 row functionals by arbitrary (random or unit) lane functionals
static F *genfun[4096];

// ---- rows
#define MAXR 6000
static F *R[MAXR]; static char RN[MAXR][24]; static int nR=0;
static F* newrow(const char*name){F*r=aligned_alloc(64,sizeof(F)*N); memset(r,0,sizeof(F)*N); R[nR]=r; snprintf(RN[nR],24,"%s",name); nR++; return r;}
// pull back a functional on m_f (length N>>f, given in w) to m_0, by the transpose of bind_low (l.742-747)
static void pullback(F*w,int f,F*out){
  static F a[N],b[N]; int len=N>>f; memcpy(a,w,sizeof(F)*len);
  for(int g=f-1;g>=0;g--){ F x=xx[g], ox=fadd(x,f1()); for(int i=0;i<len;i++){b[2*i]=fmul(ox,a[i]); b[2*i+1]=fmul(x,a[i]);} len*=2; memcpy(a,b,sizeof(F)*len);}
  memcpy(out,a,sizeof(F)*N);
}
static void bind(F*w,int len,F x){ for(int i=0;i<len/2;i++) w[i]=fadd(w[2*i],fmul(x,fadd(w[2*i+1],w[2*i]))); }

// indices of row groups
static int i_pin[2], i_deep[7][6][2], i_c0[7], i_c1[7], i_lpin[2], i_open0, i_final, i_open1, n_nc_end;
static int nc_idx[MAXR], n_nc=0, coef_idx[14];
// alt sources
static int i_O[40], i_l1[40], i_kap[40], nsrc=0; static F srcA[40],srcB[40]; static int srclvl[40];

static void add_source_rows(F*u,int lvl,F rho){
  // u: source vector on m_lvl (length N>>lvl). O_s = <odd m_lvl, even u>; l_{lvl+1,s} = <m_{lvl+1}, bind(u,x_lvl)>;
  // kappa_{lvl,s} = <even+odd m_lvl, even+odd u>
  static F w[N]; int len=N>>lvl; char nm[24];
  memset(w,0,sizeof(F)*len); for(int n=0;n<len/2;n++) w[2*n+1]=u[2*n];
  snprintf(nm,24,"O%d",nsrc); i_O[nsrc]=nR; pullback(w,lvl,newrow(nm));
  for(int n=0;n<len/2;n++){F s=fadd(u[2*n],u[2*n+1]); w[2*n]=s; w[2*n+1]=s;}
  snprintf(nm,24,"kap%d",nsrc); i_kap[nsrc]=nR; pullback(w,lvl,newrow(nm));
  memcpy(w,u,sizeof(F)*len); bind(w,len,xx[lvl]);
  snprintf(nm,24,"l1_%d",nsrc); i_l1[nsrc]=nR; pullback(w,lvl+1,newrow(nm));
  F x=xx[lvl]; F op=fadd(f1(),rho); F B=fmul(op,op);
  srcA[nsrc]=fadd(rho,fmul(fmul(x,fadd(x,f1())),B)); srcB[nsrc]=B; srclvl[nsrc]=lvl; nsrc++;
}

static void build(int with_sources){
  static F W[N], D[6][N], tmp[N], pinw[2][N];
  memset(W,0,sizeof W); // gamma_0 = 0: statement weights dropped (l.802-810 with gamma[0]=0)
  for(int s=0;s<2;s++){ interleaved(15,4,hz[s],pinw[s]); char nm[24]; snprintf(nm,24,"pin%d",s); i_pin[s]=nR; memcpy(newrow(nm),pinw[s],sizeof(F)*N); nc_idx[n_nc++]=i_pin[s];
    for(int j=0;j<N;j++) W[j]=fadd(W[j],fmul(hg[s],pinw[s][j]));
    if(with_sources && s<2) add_source_rows(pinw[s],0,hz[s]); }
  int log=15;
  for(int f=0;f<7;f++){
    log--; int n=N>>f, half=n/2; char nm[24];
    for(int s=0;s<NP[f];s++){
      if(f==0) interleaved(14,3,dz[f][s],D[s]); else basis_at(log,dz[f][s],D[s]);
      for(int b=0;b<2;b++){ memset(tmp,0,sizeof(F)*n); for(int t=0;t<half;t++) tmp[2*t+b]=D[s][t];
        snprintf(nm,24,"deep%d.%d.%c",f,s,b?'o':'e'); i_deep[f][s][b]=nR; pullback(tmp,f,newrow(nm)); nc_idx[n_nc++]=i_deep[f][s][b]; }
    }
    for(int t=0;t<half;t++){tmp[2*t]=W[2*t]; tmp[2*t+1]=fz();}
    snprintf(nm,24,"c0_%d",f); i_c0[f]=nR; pullback(tmp,f,newrow(nm)); coef_idx[2*f]=i_c0[f];
    for(int t=0;t<half;t++){F s2=fadd(W[2*t],W[2*t+1]); tmp[2*t]=s2; tmp[2*t+1]=s2;}
    snprintf(nm,24,"c1_%d",f); i_c1[f]=nR; pullback(tmp,f,newrow(nm)); coef_idx[2*f+1]=i_c1[f];
    bind(W,n,xx[f]);
    for(int t=0;t<half;t++){ F v=fmul(fg[f],W[t]); for(int s=0;s<NP[f];s++) v=fadd(v,fmul(dg[f][s],D[s][t])); W[t]=v; }
    if(with_sources && f<=4){ int cnt=(f==4)?3:2; for(int s=0;s<cnt;s++) add_source_rows(D[s],f+1, f==0?dz[f][s]:dz[f][s]); }
    if(f==3){
      static F lp[2][2048], q[2048];
      for(int s=0;s<2;s++){ basis_at(11,lz[s],lp[s]); snprintf(nm,24,"lpin%d",s); i_lpin[s]=nR; pullback(lp[s],4,newrow(nm)); nc_idx[n_nc++]=i_lpin[s]; }
      i_open0=nR;
      for(int t=0;t<2048;t++) W[t]=fmul(sw,W[t]);
      for(int s=0;s<2;s++) for(int t=0;t<2048;t++) W[t]=fadd(W[t],fmul(lg[s],lp[s][t]));
      for(int p=0;p<q0;p++){
        if(unitrows){ memcpy(q,genfun[p],sizeof(F)*2048); } else basis_at(11,fbits((uint64_t)Q0[p]),q);
        for(int l=0;l<16;l++){ snprintf(nm,24,"op0.%d.%d",Q0[p],l); F*r=newrow(nm); for(int a=0;a<2048;a++) r[16*a+l]=q[a]; nc_idx[n_nc++]=nR-1; }
        for(int t=0;t<2048;t++) W[t]=fadd(W[t],fmul(qg[p],q[t]));
      }
    }
  }
  // final words (l.900-901): m_7 has 256 words
  i_final=nR; { static F e[256]; char nm[24]; for(int k=0;k<256;k++){ memset(e,0,sizeof e); e[k]=f1(); snprintf(nm,24,"fin%d",k); pullback(e,7,newrow(nm)); nc_idx[n_nc++]=nR-1; } }
  // opened level-1 rows: evaluate_rows on m_4 with 8 lanes, basis.at(8, from_bits(q)) (8-lane redundant view)
  i_open1=nR; { static F q[256], w[2048]; char nm[24];
    for(int p=0;p<q1;p++){ basis_at(8,fbits((uint64_t)Q1[p]),q);
      for(int l=0;l<8;l++){ memset(w,0,sizeof w); for(int k=0;k<256;k++) w[8*k+l]=q[k]; snprintf(nm,24,"op1.%d.%d",Q1[p],l); pullback(w,4,newrow(nm)); nc_idx[n_nc++]=nR-1; } } }
}

// ---- elimination on a column-restricted copy
static int ncols; static int colmap[N];
static F **M; static int nM;
static int *piv;
// Mode f<0: columns = U. Mode f>=0: restrict functionals to V_f = {m_{f+1}=0} (eliminate coordinate 0 of each group of 2^(f+1)).
static void setup_cols(int f,int ncolsub){
  ncols=0;
  for(int j=0;j<N;j++){ if(j>=2048&&j<2560) continue; if(f>=0 && (j&((1<<(f+1))-1))==0) continue; colmap[ncols++]=j; }
  if(ncolsub>0 && ncolsub<ncols){ // random subset (valid for LOWER bounds of ranks modulo a subspace)
    for(int i=0;i<ncolsub;i++){int j=i+rnd64()%(ncols-i); int t=colmap[i];colmap[i]=colmap[j];colmap[j]=t;} ncols=ncolsub; }
}
static F eqf[256];
static void make_eq(int f){ // equality table of x_0..x_f
  int len=1; eqf[0]=f1(); for(int g=0;g<=f;g++){ for(int i=0;i<len;i++){F hi=fmul(eqf[i],xx[g]); eqf[i]=fadd(eqf[i],hi); eqf[len+i]=hi;} len*=2; }
}
static F* restrict_row(F*r,int f){
  F*o=aligned_alloc(64,sizeof(F)*((ncols+3)&~3));
  if(f<0){ for(int c=0;c<ncols;c++) o[c]=r[colmap[c]]; }
  else { int G=1<<(f+1); F inv0=finv(eqf[0]); F rat[256]; for(int c=0;c<G;c++) rat[c]=fmul(eqf[c],inv0);
    for(int c=0;c<ncols;c++){int j=colmap[c]; int base=j&~(G-1); o[c]=fadd(r[j],fmul(rat[j-base],r[base]));} }
  return o;
}
static void addmul_row(F*dst,const F*src,F c,int from){
  for(int k=from;k<ncols;k++) dst[k]=fadd(dst[k],fmul(c,src[k]));
}
// eliminate rows in order; indep[i]=1 iff row i independent of rows before it
static void eliminate(int *indep){
  piv=malloc(sizeof(int)*nM);
  for(int i=0;i<nM;i++){
    int p=-1; for(int k=0;k<ncols;k++) if(!fis0(M[i][k])){p=k;break;}
    piv[i]=p; indep[i]=(p>=0);
    if(p<0) continue;
    F iv=finv(M[i][p]);
    #pragma omp parallel for schedule(dynamic,8)
    for(int j=i+1;j<nM;j++){ if(fis0(M[j][p])) continue; F c=fmul(M[j][p],iv); addmul_row(M[j],M[i],c,p); }
  }
  free(piv);
}
// rank of each consecutive group modulo all previous groups
static void run_groups(int f,int ncolsub,int **groups,int *gsz,int ng,int *out,char *pattern){
  setup_cols(f,ncolsub); if(f>=0) make_eq(f);
  nM=0; for(int g=0;g<ng;g++) nM+=gsz[g];
  M=malloc(sizeof(F*)*nM); int k=0;
  for(int g=0;g<ng;g++) for(int i=0;i<gsz[g];i++) M[k++]=restrict_row(R[groups[g][i]],f);
  int *ind=malloc(sizeof(int)*nM); eliminate(ind);
  k=0; int pp=0; for(int g=0;g<ng;g++){ out[g]=0; for(int i=0;i<gsz[g];i++){ out[g]+=ind[k]; if(g>0 && pattern) pattern[pp++]='0'+ind[k]; k++; } if(g>0&&pattern) pattern[pp++]=' '; }
  if(pattern) pattern[pp]=0;
  for(int i=0;i<nM;i++) free(M[i]); free(M); free(ind);
}


// ---- probes (new in krx.c)
static int mini_rank(F**v,int n){ // destroys v
  int r=0; for(int i=0;i<n;i++){ int p=-1; for(int k=0;k<ncols;k++) if(!fis0(v[i][k])){p=k;break;} if(p<0) continue; r++; F iv=finv(v[i][p]);
    for(int j=i+1;j<n;j++){ if(fis0(v[j][p])) continue; F c=fmul(v[j][p],iv); addmul_row(v[j],v[i],c,p);} } return r; }
static void probes(int *X,int nx){
  setup_cols(-1,0);
  nM=n_nc+14; M=malloc(sizeof(F*)*nM); for(int i=0;i<n_nc;i++) M[i]=restrict_row(R[nc_idx[i]],-1); for(int i=0;i<14;i++) M[n_nc+i]=restrict_row(R[coef_idx[i]],-1);
  int *pv=malloc(sizeof(int)*nM); F *piv_inv=aligned_alloc(64,sizeof(F)*((nM+3)&~3));
  for(int i=0;i<nM;i++){ int p=-1; for(int k=0;k<ncols;k++) if(!fis0(M[i][k])){p=k;break;} pv[i]=p; if(p<0) continue; F iv=finv(M[i][p]); piv_inv[i]=iv;
    #pragma omp parallel for schedule(dynamic,8)
    for(int j=i+1;j<nM;j++){ if(fis0(M[j][p])) continue; F c=fmul(M[j][p],iv); addmul_row(M[j],M[i],c,p); } }
  int rnc=0,rcoef=0; for(int i=0;i<n_nc;i++) rnc+=(pv[i]>=0); for(int i=n_nc;i<nM;i++) rcoef+=(pv[i]>=0);
  printf("PROBE base: cols %d rank nc %d | coef mod nc %d of 14 | dim_U T_0 %d\n",ncols,rnc,rcoef,rnc+rcoef);
  static F q[256], w[2048], full[N];
  for(int t=0;t<nx;t++){ int x=X[t]; int op=0; for(int p=0;p<q1;p++) if(Q1[p]==x) op=1; if(op){printf("PROBE x1=%d opened, skipped\n",x); continue;}
    basis_at(8,fbits((uint64_t)x),q); F *L[8], *L2[22], *L3[8];
    for(int l=0;l<8;l++){ memset(w,0,sizeof w); for(int k=0;k<256;k++) w[8*k+l]=q[k]; pullback(w,4,full); L[l]=restrict_row(full,-1);
      for(int i=0;i<n_nc;i++){ int p=pv[i]; if(p<0||fis0(L[l][p])) continue; F c=fmul(L[l][p],piv_inv[i]); addmul_row(L[l],M[i],c,p); } }
    // copies
    for(int l=0;l<8;l++){ L2[l]=aligned_alloc(64,sizeof(F)*((ncols+3)&~3)); memcpy(L2[l],L[l],sizeof(F)*ncols); L3[l]=aligned_alloc(64,sizeof(F)*((ncols+3)&~3)); memcpy(L3[l],L[l],sizeof(F)*ncols); }
    // d^U: reduce further against coef echelon rows
    for(int l=0;l<8;l++) for(int i=n_nc;i<nM;i++){ int p=pv[i]; if(p<0||fis0(L3[l][p])) continue; F c=fmul(L3[l][p],piv_inv[i]); addmul_row(L3[l],M[i],c,p); }
    for(int i=0;i<14;i++){ L2[8+i]=aligned_alloc(64,sizeof(F)*((ncols+3)&~3)); memcpy(L2[8+i],M[n_nc+i],sizeof(F)*ncols); }
    int dnc=mini_rank(L,8); int dU=mini_rank(L3,8); int both=mini_rank(L2,22);
    printf("PROBE x1=%d : d_nc %d | d_U %d | coef mod (nc+lanes x) %d of 14\n",x,dnc,dU,both-dnc); fflush(stdout);
    for(int l=0;l<8;l++){free(L[l]);free(L3[l]);} for(int l=0;l<22;l++) free(L2[l]);
  }
}

static int parse_list(const char*s,int*out){ // "a-b,c,d-e"
  int n=0; const char*p=s; while(*p){ char*e; long a=strtol(p,&e,10); long b=a; if(*e=='-'){b=strtol(e+1,&e,10);} for(long v=a;v<=b;v++) out[n++]=(int)v; p=e; if(*p==',')p++; } return n;
}
static void rand_subset(int *out,int cnt,int range){ int n=0; while(n<cnt){int v=rnd64()%range; int dup=0; for(int i=0;i<n;i++) if(out[i]==v)dup=1; if(!dup) out[n++]=v;} }

int main(int argc,char**argv){
  uint64_t seed=1; const char*p0=NULL,*p1=NULL,*pr1=NULL; static int PX[4096]; int npx=0; int fill=0; const char*mode=""; int dotri=0,dosrc=0,ncolsub=0,dofull=1; int big0=0;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-pos0")) p0=argv[++i];
    else if(!strcmp(argv[i],"-pos1")) p1=argv[++i];
    else if(!strcmp(argv[i],"-probe1")) pr1=argv[++i];
    else if(!strcmp(argv[i],"-fill")) fill=1;
    else if(!strcmp(argv[i],"-mode")) mode=argv[++i];
    else if(!strcmp(argv[i],"-tri")) dotri=1;
    else if(!strcmp(argv[i],"-src")) dosrc=1;
    else if(!strcmp(argv[i],"-nofull")) dofull=0;
    else if(!strcmp(argv[i],"-cols")) ncolsub=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-q0")) q0=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-q1")) q1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-unitrows")) unitrows=atoi(argv[++i]); // 1: unit functionals on words 0..q0-1 ; 2: random functionals ; 3: unit functionals on words 160.. ; 4: repeated functional
    else {fprintf(stderr,"bad arg %s\n",argv[i]);return 1;}
  }
  printf("# kr"); for(int i=1;i<argc;i++) printf(" %s",argv[i]); printf("\n");
  rs=seed*0x1234567ULL+99;
  // field self-test: x^128 == 0x87, inverse
  { F a=fbits(1ULL<<63); a=fmul(a,fbits(2)); /* x^64 */ F b=fmul(a,a); if(!feq(b,fbits(0x87))){printf("FIELD FAIL\n");return 1;}
    F r=frnd(); if(!feq(fmul(r,finv(r)),f1())){printf("INV FAIL\n");return 1;}
    F s=frnd(),t=frnd(); if(!feq(fmul(r,fadd(s,t)),fadd(fmul(r,s),fmul(r,t)))){printf("DIST FAIL\n");return 1;} }
  basis_init();
  { // basis self-test: S_i(2^i)=1, S_i vanishes on span below; X_n multiplicative; deg check X_1(z)=z
    F v=frnd(); static F o[2048]; basis_at(11,v,o); int ok=feq(o[1],v); for(int n=0;n<2048;n+=37) ok&=feq(o[n],Xn(n,v));
    basis_at(11,fbits(5),o); ok&=fis0(o[8]); ok&=feq(Xn(8,fbits(8)),f1()); if(!ok){printf("BASIS FAIL\n");return 1;} }
  for(int s=0;s<2;s++){hz[s]=frnd();hg[s]=frnd();lz[s]=frnd();lg[s]=frnd();}
  for(int f=0;f<7;f++){xx[f]=frnd();fg[f]=frnd();for(int s=0;s<6;s++){dz[f][s]=frnd();dg[f][s]=frnd();}}
  sw=frnd(); for(int i=0;i<4096;i++) qg[i]=frnd();
  
  if(p0){ int n=parse_list(p0,Q0); if(fill){ while(n<37){ int v=4096+rnd64()%(131072-4096); int dup=0; for(int i=0;i<n;i++) if((Q0[i]>>3)==(v>>3)) dup=1; if(!dup) Q0[n++]=v; } } q0=n; } else rand_subset(Q0,q0,1<<17);
  if(p1){ int n=parse_list(p1,Q1); if(fill){ while(n<28){ int v=512+rnd64()%(65536-512); int dup=0; for(int i=0;i<n;i++) if(Q1[i]==v) dup=1; if(!dup) Q1[n++]=v; } } q1=n; } else rand_subset(Q1,q1,1<<16);
  if(pr1) npx=parse_list(pr1,PX);
  if(unitrows){ for(int p=0;p<q0;p++){ genfun[p]=calloc(2048,sizeof(F));
      if(unitrows==1) genfun[p][p]=f1();
      else if(unitrows==2) for(int a=0;a<2048;a++) genfun[p][a]=frnd();
      else if(unitrows==3) genfun[p][160+p]=f1();
      else if(unitrows==4) { for(int a=0;a<2048;a++) genfun[p][a]=(p==0)?frnd():genfun[0][a]; } } }
  // modes (comma separated)
  F lam=frnd();
  if(strstr(mode,"hdronly")){ for(int f=0;f<7;f++)for(int s=0;s<6;s++)dg[f][s]=fz(); lg[0]=lg[1]=fz(); for(int i=0;i<4096;i++)qg[i]=fz(); }
  if(strstr(mode,"hdr1deep")){ for(int f=0;f<7;f++)for(int s=0;s<6;s++) if(!(f==0&&s==0)) dg[f][s]=fz(); lg[0]=lg[1]=fz(); for(int i=0;i<4096;i++)qg[i]=fz(); }
  if(strstr(mode,"witness")){ for(int f=0;f<7;f++){fg[f]=f1(); for(int s=0;s<6;s++) dg[f][s]=fz();} sw=f1(); lg[0]=lg[1]=fz(); for(int i=0;i<4096;i++)qg[i]=fz();
     hg[0]=hg[1]=f1(); F pw=lam; for(int f=0;f<=4;f++){ int cnt=(f==4)?3:2; for(int s=0;s<cnt;s++) dg[f][s]=pw; pw=fmul(pw,lam);} }
  if(strstr(mode,"ce1")) hz[1]=hz[0];
  if(strstr(mode,"ce2")) hz[1]=finv(hz[0]);
  if(strstr(mode,"c1")&&!strstr(mode,"ce1")&&!strstr(mode,"c1x")) hg[0]=fz();
  if(strstr(mode,"c3")) dz[0][0]=fmul(hz[0],hz[0]);
  if(strstr(mode,"c4")) fg[5]=fz();
  if(strstr(mode,"fg6z")) fg[6]=fz();
  if(strstr(mode,"allfg0")) for(int f=0;f<7;f++) fg[f]=fz();
  if(strstr(mode,"x6one")) xx[6]=f1();
  if(strstr(mode,"xzero")) for(int f=1;f<7;f++) xx[f]=fz();
  if(strstr(mode,"xbool")) for(int f=1;f<7;f++) xx[f]=f1();
  if(strstr(mode,"Cfail0")){ // violate alt's condition (C) for header source 0: x_1 = (1+x_1) hz0^2  => x_1 = z^2/(1+z^2)
     F z2=fmul(hz[0],hz[0]); xx[1]=fmul(z2,finv(fadd(f1(),z2))); }
  if(strstr(mode,"deepeq")) for(int f=0;f<7;f++) for(int s=1;s<6;s++) dz[f][s]=dz[f][0];
  if(strstr(mode,"deep2eq")) for(int f=0;f<5;f++) dz[f][1]=dz[f][0];   // the two chosen sources of each level coincide
  if(strstr(mode,"deepinv")) for(int f=0;f<5;f++) dz[f][1]=finv(dz[f][0]);
  build(dosrc);
  printf("rows %d  nc %d  q0 %d q1 %d\n",nR,n_nc,q0,q1);
  if(npx){ printf("Q0:"); for(int i=0;i<q0;i++) printf(" %d",Q0[i]); printf("\nQ1:"); for(int i=0;i<q1;i++) printf(" %d",Q1[i]); printf("\n"); probes(PX,npx); return 0; }
  int out[64]; char pat[256];
  if(dofull){
    int *groups[40]; int gsz[40]; int ng=0; groups[ng]=nc_idx; gsz[ng++]=n_nc; groups[ng]=coef_idx; gsz[ng++]=14;
    static int gO[40],gI[80]; int nI=0;
    static F *extra[80];
    if(dosrc){ for(int s=0;s<nsrc;s++) gO[s]=i_O[s];
      // identity rows l_{f+1,s}+A_s O_s and kappa_{f,s}+B_s O_s (expected in span(nc)); placed directly after nc
      for(int s=0;s<nsrc;s++){ F*a=newrow("idA"); F*b=newrow("idB"); for(int j=0;j<N;j++){ a[j]=fadd(R[i_l1[s]][j],fmul(srcA[s],R[i_O[s]][j])); b[j]=fadd(R[i_kap[s]][j],fmul(srcB[s],R[i_O[s]][j])); } gI[nI++]=nR-2; gI[nI++]=nR-1; }
      ng=0; groups[ng]=nc_idx; gsz[ng++]=n_nc; groups[ng]=gI; gsz[ng++]=nI; groups[ng]=gO; gsz[ng++]=nsrc; groups[ng]=coef_idx; gsz[ng++]=14;
      run_groups(-1,ncolsub,groups,gsz,ng,out,pat);
      printf("FULL cols %d: rank nc %d | identity rows indep mod nc %d of %d (expect 0) | chosen O_s mod nc %d of %d | coef mod (nc+O) %d | pattern %s\n",ncols,out[0],out[1],nI,out[2],nsrc,out[3],pat);
      ng=0; groups[ng]=nc_idx; gsz[ng++]=n_nc; groups[ng]=coef_idx; gsz[ng++]=14;
    }
    run_groups(-1,ncolsub,groups,gsz,ng,out,pat);
    printf("FULL cols %d: rank nc %d | coef mod nc %d of 14 | pattern %s\n",ncols,out[0],out[1],pat); fflush(stdout);
    (void)extra;
  }
  if(dotri){
    for(int f=0;f<=6;f++){
      int *groups[4]; int gsz[4]; static int own[2], cum[14], five[5];
      own[0]=i_c0[f]; own[1]=i_c1[f]; int nc2=0; for(int g=0;g<f;g++){cum[nc2++]=i_c0[g];cum[nc2++]=i_c1[g];}
      groups[0]=nc_idx; gsz[0]=n_nc; groups[1]=own; gsz[1]=2;
      run_groups(f,ncolsub,groups,gsz,2,out,pat);
      int ownr=out[1], ncr=out[0];
      // cumulative: earlier folds first then own
      groups[1]=cum; gsz[1]=nc2; groups[2]=own; gsz[2]=2;
      int cumr=ownr; if(f>0){ run_groups(f,ncolsub,groups,gsz,3,out,pat); cumr=out[1]+out[2]; }
      printf("TRI f=%d cols %d: rank nc on V_f %d | own %d of 2 | cum(folds<=f) %d of %d",f,ncols,ncr,ownr,cumr,2*f+2);
      if(f==2){ five[0]=i_c0[0];five[1]=i_c1[0];five[2]=i_c0[1];five[3]=i_c1[1];five[4]=i_c0[2]; groups[1]=five; gsz[1]=5; run_groups(f,ncolsub,groups,gsz,2,out,pat); printf(" | five rows J_2: %d of 5",out[1]); }
      printf("\n"); fflush(stdout);
    }
  }
  return 0;
}
