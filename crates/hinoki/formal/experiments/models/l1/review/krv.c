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

// ===================== reviewer's additions for the level-1 review (everything below is new) =====================
#include <omp.h>
static int parse_list(const char*s,int*out){int n=0;const char*p=s;while(*p){char*e;long a=strtol(p,&e,10);long b=a;if(*e=='-'){b=strtol(e+1,&e,10);}for(long v=a;v<=b;v++)out[n++]=(int)v;p=e;if(*p==',')p++;}return n;}
static int hasv(int*a,int n,int v){for(int i=0;i<n;i++)if(a[i]==v)return 1;return 0;}
static void fill_rand(int*out,int*n,int cnt,int range){while(*n<cnt){int v=rnd64()%range;if(!hasv(out,*n,v))out[(*n)++]=v;}}
// echelon store on a column list
typedef struct { int nc; int *cols; int nrows; F **rows; int *piv; } Ech;
static void ech_init(Ech*E,int nc,int*cols){E->nc=nc;E->cols=cols;E->nrows=0;E->rows=malloc(sizeof(F*)*MAXR);E->piv=malloc(sizeof(int)*MAXR);}
static F* take(Ech*E,F*full){F*o=aligned_alloc(64,sizeof(F)*((E->nc+7)&~7));for(int c=0;c<E->nc;c++)o[c]=full[E->cols[c]];return o;}
static void reduce_by(Ech*E,F*v,int from,int to){ // reduce v by echelon rows [from,to) (rows are mutually reduced only forward: process in order)
  for(int i=from;i<to;i++){int p=E->piv[i];F c=v[p];if(fis0(c))continue;F*r=E->rows[i];for(int k=p;k<E->nc;k++)v[k]=fadd(v[k],fmul(c,r[k]));}
}
static int ech_add(Ech*E,F*v){ // v already reduced by all rows; add if nonzero (normalised). returns 1 if added
  int p=-1;for(int k=0;k<E->nc;k++)if(!fis0(v[k])){p=k;break;} if(p<0){free(v);return 0;}
  F iv=finv(v[p]);for(int k=p;k<E->nc;k++)v[k]=fmul(v[k],iv);E->rows[E->nrows]=v;E->piv[E->nrows]=p;E->nrows++;return 1;}
// add a batch of rows (indices into R) to E, in order; returns number independent. Parallel: reduce all pending rows by each new pivot row.
static int ech_batch(Ech*E,int*idx,int n){
  F**pend=malloc(sizeof(F*)*n); 
  #pragma omp parallel for schedule(dynamic,4)
  for(int i=0;i<n;i++){pend[i]=take(E,R[idx[i]]);reduce_by(E,pend[i],0,E->nrows);}
  int added=0;
  for(int i=0;i<n;i++){ int before=E->nrows; if(ech_add(E,pend[i])){added++; F*r=E->rows[before];int p=E->piv[before];
      #pragma omp parallel for schedule(dynamic,8)
      for(int j=i+1;j<n;j++){F c=pend[j][p];if(fis0(c))continue;for(int k=p;k<E->nc;k++)pend[j][k]=fadd(pend[j][k],fmul(c,r[k]));} } }
  free(pend);return added;}
// rank of a small set of full rows modulo echelon rows [0,upto) of E (does not modify E)
static int rank_mod(Ech*E,F**full,int n,int upto){
  F**v=malloc(sizeof(F*)*n);
  #pragma omp parallel for
  for(int i=0;i<n;i++){v[i]=take(E,full[i]);reduce_by(E,v[i],0,upto);}
  int rk=0; for(int i=0;i<n;i++){int p=-1;for(int k=0;k<E->nc;k++)if(!fis0(v[i][k])){p=k;break;} if(p<0)continue; rk++; F iv=finv(v[i][p]);
    for(int j=i+1;j<n;j++){F c=fmul(v[j][p],iv);if(fis0(c))continue;for(int k=p;k<E->nc;k++)v[j][k]=fadd(v[j][k],fmul(c,v[i][k]));} }
  for(int i=0;i<n;i++)free(v[i]);free(v);return rk;}
static int small_rank(F*M,int rows,int cols){int r=0;for(int c=0;c<cols&&r<rows;c++){int p=-1;for(int i=r;i<rows;i++)if(!fis0(M[(size_t)i*cols+c])){p=i;break;}if(p<0)continue;
    if(p!=r)for(int k=c;k<cols;k++){F t=M[(size_t)r*cols+k];M[(size_t)r*cols+k]=M[(size_t)p*cols+k];M[(size_t)p*cols+k]=t;}
    F iv=finv(M[(size_t)r*cols+c]);
    #pragma omp parallel for
    for(int i=r+1;i<rows;i++){F f=fmul(M[(size_t)i*cols+c],iv);if(fis0(f))continue;for(int k=c;k<cols;k++)M[(size_t)i*cols+k]=fadd(M[(size_t)i*cols+k],fmul(f,M[(size_t)r*cols+k]));}
    r++;}return r;}
static F* lane_row(int x,int lam){ static F q[256],w[2048]; basis_at(8,fbits((uint64_t)x),q); memset(w,0,sizeof w); for(int k=0;k<256;k++)w[8*k+lam]=q[k]; char nm[24]; snprintf(nm,24,"x%d.%d",x,lam); F*r=newrow(nm); pullback(w,4,r); return r; }
int main(int argc,char**argv){
  uint64_t seed=1;const char*p0=NULL,*p1=NULL,*xs=NULL;int doU=1,doF=1,doA=1,extra=14,full37=37,kmixmode=0,lanemode=0,nvar=1;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-seed"))seed=strtoull(argv[++i],0,10);else if(!strcmp(argv[i],"-pos0"))p0=argv[++i];else if(!strcmp(argv[i],"-pos1"))p1=argv[++i];
    else if(!strcmp(argv[i],"-x"))xs=argv[++i];else if(!strcmp(argv[i],"-noU"))doU=0;else if(!strcmp(argv[i],"-noF"))doF=0;else if(!strcmp(argv[i],"-noA"))doA=0;
    else if(!strcmp(argv[i],"-extra"))extra=atoi(argv[++i]);else if(!strcmp(argv[i],"-full"))full37=atoi(argv[++i]);else if(!strcmp(argv[i],"-kmix"))kmixmode=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-lane"))lanemode=atoi(argv[++i]);else if(!strcmp(argv[i],"-nvar"))nvar=atoi(argv[++i]);
    else{fprintf(stderr,"bad arg %s\n",argv[i]);return 1;}}
  printf("# krv");for(int i=1;i<argc;i++)printf(" %s",argv[i]);printf("\n");
  rs=seed*0x1234567ULL+99; basis_init();
  for(int s=0;s<2;s++){hz[s]=frnd();hg[s]=frnd();lz[s]=frnd();lg[s]=frnd();}
  for(int f=0;f<7;f++){xx[f]=frnd();fg[f]=frnd();for(int s=0;s<6;s++){dz[f][s]=frnd();dg[f][s]=frnd();}}
  sw=frnd();for(int i=0;i<4096;i++)qg[i]=frnd();
  int n0=0,n1=0; if(p0)n0=parse_list(p0,Q0); fill_rand(Q0,&n0,37,1<<17); if(p1)n1=parse_list(p1,Q1); fill_rand(Q1,&n1,28,1<<16); q0=37;q1=28;
  build(0);
  int X[64],nx=0; if(xs)nx=parse_list(xs,X); if(nx==0){ X[nx++]=0; }
  for(int i=0;i<nx;i++) if(hasv(Q1,28,X[i])){printf("probe row %d is opened, skipped\n",X[i]); X[i]=X[--nx]; i--; }
  F *lanes[64][8]; for(int i=0;i<nx;i++)for(int l=0;l<8;l++)lanes[i][l]=lane_row(X[i],l);
  F e0[16]; { e0[0]=f1(); int len=1; for(int g=0;g<4;g++){for(int i=0;i<len;i++){F hi=fmul(e0[i],xx[g]);e0[i]=fadd(e0[i],hi);e0[len+i]=hi;}len*=2;} }
  // type-0 rows of T_0
  static int t0[700]; int nt0=0; t0[nt0++]=i_pin[0];t0[nt0++]=i_pin[1];
  for(int f=0;f<4;f++)for(int s=0;s<NP[f];s++){t0[nt0++]=i_deep[f][s][0];t0[nt0++]=i_deep[f][s][1];}
  for(int f=0;f<4;f++){t0[nt0++]=i_c0[f];t0[nt0++]=i_c1[f];}
  for(int i=0;i<37*16;i++)t0[nt0++]=i_open0+i;
  if(doA){ // (a') of l1-match: rank of eps on S versus rank of delta on the pad words (and on 400 random mixed words)
    int ncol=0; static int ca[4000],cl[4000];
    for(int a=0;a<full37;a++)for(int l=1;l<16;l++){ca[ncol]=a;cl[ncol]=l;ncol++;}
    for(int a=full37;a<full37+extra;a++)for(int g=0;g<4;g++){ca[ncol]=a;cl[ncol]=1<<g;ncol++;}
    F*M=malloc(sizeof(F)*(size_t)nt0*ncol);
    for(int i=0;i<nt0;i++){F*r=R[t0[i]];for(int c=0;c<ncol;c++)M[(size_t)i*ncol+c]=fadd(fmul(e0[0],r[16*ca[c]+cl[c]]),fmul(e0[cl[c]],r[16*ca[c]]));}
    int reps=small_rank(M,nt0,ncol); free(M);
    // delta on all pad words and 300 random mixed words
    int nw=0; static int wl[600]; for(int a=0;a<128;a++)wl[nw++]=a; while(nw<428){int a=160+rnd64()%(2048-160); if(!hasv(wl,nw,a))wl[nw++]=a;}
    int nc2=nw*15; M=malloc(sizeof(F)*(size_t)nt0*nc2);
    for(int i=0;i<nt0;i++){F*r=R[t0[i]];for(int w=0;w<nw;w++)for(int l=1;l<16;l++)M[(size_t)i*nc2+w*15+l-1]=fadd(fmul(e0[0],r[16*wl[w]+l]),fmul(e0[l],r[16*wl[w]]));}
    int rdel=small_rank(M,nt0,nc2); free(M);
    printf("APRIME type-0 rows %d | rank eps on S (%d full words + %d words x lanes{0,1,2,4,8}; %d equations) = %d | rank delta on 428 words (128 pad + 300 mixed) = %d | (a') %s\n",nt0,full37,extra,ncol,reps,rdel,reps==rdel?"holds":"FAILS"); fflush(stdout); }
  static int ucols[N]; int nu=0; for(int j=0;j<N;j++){if(j>=2048&&j<2560)continue;ucols[nu++]=j;}
  int rnc=-1,rT0=-1; int dnc[64],dU[64];
  if(doU){ Ech E; ech_init(&E,nu,ucols); rnc=ech_batch(&E,nc_idx,n_nc); int rcoef=ech_batch(&E,coef_idx,14); rT0=rnc+rcoef;
    printf("FULLU cols %d: rank nc %d | coef mod nc %d | dim_U T_0 %d\n",nu,rnc,rcoef,rT0); fflush(stdout);
    for(int i=0;i<nx;i++){ dnc[i]=rank_mod(&E,lanes[i],8,rnc); dU[i]=rank_mod(&E,lanes[i],8,E.nrows);
      // (K_x): rank of coef rows modulo nc + lanes(x): = rcoef + dU - dnc
      printf("ROW x=%d: d_nc=%d d_U=%d  (K_x) rank coef mod (nc+lanes) = %d\n",X[i],dnc[i],dU[i],rcoef+dU[i]-dnc[i]); fflush(stdout); }
    for(int i=0;i<E.nrows;i++)free(E.rows[i]); }
  if(doF){ // Theorem F' end to end: rank of T' = T_0 + lanes(x) on Sigma* against rank_U(T')
    for(int var=0;var<nvar;var++){
    static int scols[N]; int ns=0; static char incol[N]; memset(incol,0,sizeof incol);
    for(int a=0;a<full37;a++)for(int l=0;l<16;l++)incol[16*a+l]=1;
    int rl[5]={0,1,2,4,8}; for(int a=full37;a<full37+extra;a++)for(int t=0;t<5;t++)incol[16*a+rl[t]]=1;
    #define PICK(a) do{int l=(lanemode==0)?(int)(rnd64()%16):(lanemode==1?0:15); incol[16*(a)+l]=1;}while(0)
    for(int a=full37+extra;a<128;a++)PICK(a);
    // K_mix: 92 mixed blocks
    static char inK[256]; memset(inK,0,sizeof inK); int nk=0;
    if(kmixmode==0){for(int k=20;k<112;k++){inK[k]=1;nk++;}} else {while(nk<92){int k=20+rnd64()%236;if(!inK[k]){inK[k]=1;nk++;}}}
    for(int k=20;k<256;k++){ if(inK[k]){for(int lp=0;lp<8;lp++)PICK(8*k+lp);} else {int lp=rnd64()%8;PICK(8*k+lp);} }
    for(int j=0;j<N;j++)if(incol[j])scols[ns++]=j;
    // hypothesis (b): block slices of D1' on K1 (16 pad blocks + K_mix) versus on all nonzero blocks; D1' generators: 37 b(P), 28 c(q), c(x), 41 challenge slices
    for(int i=0;i<nx&&i<(var==0?nx:1);i++){
      static F G[120*256]; int ng=0; static F tmp[2048];
      for(int p=0;p<37;p++){basis_at(11,fbits((uint64_t)Q0[p]),tmp);for(int k=0;k<256;k++)G[ng*256+k]=tmp[8*k];ng++;}
      for(int p=0;p<28;p++){basis_at(8,fbits((uint64_t)Q1[p]),tmp);for(int k=0;k<256;k++)G[ng*256+k]=tmp[k];ng++;}
      basis_at(8,fbits((uint64_t)X[i]),tmp);for(int k=0;k<256;k++)G[ng*256+k]=tmp[k];ng++;
      for(int s=0;s<2;s++){F z16=fpow2k(hz[s],4);basis_at(11,z16,tmp);for(int k=0;k<256;k++)G[ng*256+k]=tmp[8*k];ng++;}
      for(int s=0;s<6;s++){F z8=fpow2k(dz[0][s],3);basis_at(11,z8,tmp);for(int k=0;k<256;k++)G[ng*256+k]=tmp[8*k];ng++;}
      for(int s=0;s<6;s++)for(int k=0;k<256;k++){G[ng*256+k]=Xn(32*k,dz[1][s]);} ng+=0; { int base=ng; for(int s=0;s<6;s++){for(int k=0;k<256;k++)G[(base+s)*256+k]=Xn(32*k,dz[1][s]);} ng+=6; }
      for(int s=0;s<5;s++){for(int k=0;k<256;k++)G[ng*256+k]=Xn(16*k,dz[2][s]);ng++;}
      for(int s=0;s<5;s++){for(int k=0;k<256;k++)G[ng*256+k]=Xn(8*k,dz[3][s]);ng++;}
      for(int s=0;s<2;s++){for(int k=0;k<256;k++)G[ng*256+k]=Xn(8*k,lz[s]);ng++;}
      for(int s=0;s<5;s++){for(int k=0;k<256;k++)G[ng*256+k]=Xn(4*k,dz[4][s]);ng++;}
      for(int s=0;s<5;s++){for(int k=0;k<256;k++)G[ng*256+k]=Xn(2*k,dz[5][s]);ng++;}
      for(int s=0;s<5;s++){for(int k=0;k<256;k++)G[ng*256+k]=Xn(k,dz[6][s]);ng++;}
      static F GA[120*256],GB[120*256]; int na=0,nb=0; 
      for(int g=0;g<ng;g++){int c=0;for(int k=0;k<256;k++){if(k>=16&&k<20)continue;GA[g*252+c]=G[g*256+k];c++;}} na=252;
      for(int g=0;g<ng;g++){int c=0;for(int k=0;k<256;k++){if(k<16||inK[k]){GB[g*108+c]=G[g*256+k];c++;}} nb=c;}
      int rA=small_rank(GA,ng,na), rB=small_rank(GB,ng,108);
      Ech E; ech_init(&E,ns,scols); int a1=ech_batch(&E,nc_idx,n_nc); int a2=ech_batch(&E,coef_idx,14); int a3=rank_mod(&E,lanes[i],8,E.nrows);
      int want=(doU)?(rT0+dU[i]):-1;
      printf("FPRIME var %d x=%d |Sigma*|=%d (reserve %d+%d words, kmix mode %d, lane mode %d): D1' rank on K %d, on K1 (%d blocks) %d [(b) %s] | rank T'|Sigma* = %d+%d+%d = %d | rank_U(T') = %d | %s\n",
        var,X[i],ns,full37,extra,kmixmode,lanemode,rA,nb,rB,rA==rB?"ok":"FAILS",a1,a2,a3,a1+a2+a3,want,(want<0)?"n/a":(a1+a2+a3==want?"EQUAL":"DIFFERENT")); fflush(stdout);
      for(int r=0;r<E.nrows;r++)free(E.rows[r]); }
    } }
  return 0; }
