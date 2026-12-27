// ksa.c -- exact GF(2^128) checks of Theorem KS (notes/r3k-circuits.md section 5) on real transcripts.
// Row builder: copied from formal/experiments/rank/model/mx.c (field, novel basis, fold tables, weight recursion,
// row table; mx.c is validated entry by entry against the harness matrices of the executing prover).  New here:
// the space B = { e0 (x) g }, the type split of the nc rows, the 6 sources of level <= 2, the "all words"
// matching, Sigma*, Sigma, and every rank of the chain of Theorem KS; options that replace positions,
// challenge points and parts of the pad selection by adversarial values.
//
// build: gcc -O3 -march=native -fopenmp -o ksa ksa.c
// run:   ./ksa dump.bin [-cluster] [-coll kind] [-dead k] [-x r1,r2,...] [-nx n]
//   -cluster     opened level-0 positions := 0..q0-1, level-1 positions := 0..q1-1 (probe rows start at q0)
//   -coll kind   force a challenge point onto the point of the first probe row x:
//                1: first fold-3 DEEP point z = alpha_x ; 2: first header point, z^16 = alpha_x ;
//                3: first fold-0 DEEP point, z^8 = alpha_x ; 5: third fold-0 point (carries no chosen source)
//   -dead k      re-route the pad selection so that k mixed words have all 16 pads in the reserve
//                (swaps inside a final lane, so the layout rule of Layout::visit still holds)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
#include <omp.h>
typedef struct { uint64_t l, h; } F;
static inline F mk(uint64_t l, uint64_t h){ F r={l,h}; return r; }
static inline F add(F a, F b){ return mk(a.l^b.l, a.h^b.h); }
static inline int isz(F a){ return (a.l|a.h)==0; }
static inline int feq(F a, F b){ return a.l==b.l && a.h==b.h; }
static inline void cl(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi){
  __m128i r=_mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)a),_mm_cvtsi64_si128((long long)b),0);
  *lo=(uint64_t)_mm_cvtsi128_si64(r); *hi=(uint64_t)_mm_extract_epi64(r,1); }
static inline F mul(F a, F b){
  uint64_t p0l,p0h,p1l,p1h,p2l,p2h,p3l,p3h;
  cl(a.l,b.l,&p0l,&p0h); cl(a.l,b.h,&p1l,&p1h); cl(a.h,b.l,&p2l,&p2h); cl(a.h,b.h,&p3l,&p3h);
  uint64_t w0=p0l, w1=p0h^p1l^p2l, w2=p1h^p2h^p3l, w3=p3h;
  uint64_t tl,th; cl(w3,0x87,&tl,&th); w1^=tl; w2^=th;
  cl(w2,0x87,&tl,&th); w0^=tl; w1^=th;
  return mk(w0,w1); }
static F inv(F a){ F r=mk(1,0), s=a; for(int i=1;i<128;i++){ s=mul(s,s); r=mul(r,s);} return r; }
#define ML 20
static F nrm[ML], nin[ML];
static void binit(void){ for(int i=0;i<ML;i++){ F v=mk(1ULL<<i,0); for(int j=0;j<i;j++) v=mul(v,add(v,nrm[j])); nrm[i]=v; nin[i]=inv(v);} }
static void bat(int log, F pt, F *o){ o[0]=mk(1,0); size_t len=1; F v=pt;
  for(int i=0;i<log;i++){ F n=mul(v,nin[i]); for(size_t j=0;j<len;j++) o[len+j]=mul(o[j],n); len*=2; v=mul(v,add(v,nrm[i])); } }

static size_t N, PADS; static int nlog, ll0, ll1, FL; static long A; static size_t start_, fb;
static int *padof; static F *sc;
static F *PM; static F *R=NULL; static int nr=0, maxr; static int *tag, *tlane, *rfold, *rsrc;
// tag: 0 nc (level-0 view rows), 1 nc (level-1 opened-row lanes), 4 coef, 5 O_s, 2 probe level 0, 6 B rows
static F xs[16]; static int nf=0;
static void addrow(const F *w, int f, int tg, int ln){
  F eq[512]; eq[0]=mk(1,0); int n=1;
  for(int g=0;g<f;g++){ for(int i=0;i<n;i++){ F hi=mul(eq[i],xs[g]); eq[i]=add(eq[i],hi); eq[n+i]=hi; } n*=2; }
  if(nr>=maxr){fprintf(stderr,"rows\n");exit(1);}
  F *row = R+(size_t)nr*N;
  for(size_t j=0;j<N;j++) row[j]=mul(eq[j&(size_t)(n-1)], w[j>>f]);
  F *pm=PM+(size_t)nr*PADS; memcpy(pm,row,PADS*sizeof(F));
  for(size_t pos=fb;pos<N;pos++) if(!isz(row[pos])) pm[padof[pos]]=add(pm[padof[pos]],mul(sc[pos],row[pos]));
  tag[nr]=tg; tlane[nr]=ln; rfold[nr]=f; rsrc[nr]=-1; nr++; }
static void bindlow(F *w, size_t len, F x){ for(size_t i=0;i<len/2;i++) w[i]=add(w[2*i],mul(x,add(w[2*i+1],w[2*i]))); }

// incremental echelon form over a fixed column count
typedef struct { F *B; int *pc; int n, cap; size_t nc; F *tmp; } Ech;
static Ech *ech_new(int cap, size_t nc){ Ech *e=malloc(sizeof(Ech)); e->B=malloc((size_t)cap*nc*sizeof(F)); e->pc=malloc(cap*sizeof(int)); e->n=0; e->cap=cap; e->nc=nc; e->tmp=malloc(nc*sizeof(F)); if(!e->B){fprintf(stderr,"memory\n");exit(1);} return e; }
static void ech_free(Ech *e){ free(e->B); free(e->pc); free(e->tmp); free(e); }
// add the row (given through a column map: value at column c is src[cols[c]], or src[c] if cols==NULL); returns 1 if independent
static int ech_add(Ech *e, const F *src, const int *cols){
  F *r=e->tmp; size_t nc=e->nc;
  if(cols) for(size_t c=0;c<nc;c++) r[c]=src[cols[c]]; else memcpy(r,src,nc*sizeof(F));
  for(int j=0;j<e->n;j++){ F f=r[e->pc[j]]; if(isz(f)) continue; const F *pj=e->B+(size_t)j*nc; size_t c0=e->pc[j];

    for(size_t c=c0;c<nc;c++) r[c]=add(r[c],mul(f,pj[c])); }
  size_t p=0; while(p<nc && isz(r[p])) p++;
  if(p==nc) return 0;
  if(e->n>=e->cap){fprintf(stderr,"echelon capacity\n");exit(1);}
  F iv=inv(r[p]); F *d=e->B+(size_t)e->n*nc; for(size_t c=0;c<p;c++) d[c]=mk(0,0); for(size_t c=p;c<nc;c++) d[c]=mul(r[c],iv);
  e->pc[e->n]=(int)p; e->n++; return 1; }

static FILE *fp;
static uint64_t gu(void){ uint64_t u; if(fread(&u,8,1,fp)!=1){fprintf(stderr,"short file\n");exit(1);} return u; }
static F gf(void){ F f; if(fread(&f,16,1,fp)!=1){fprintf(stderr,"short file\n");exit(1);} return f; }

// bipartite matching (Kuhn): left vertices with adjacency lists into right vertices [0,nR)
static int **adj, *adjn, *mR, *mL; static char *vis;
static int try_(int u){ for(int k=0;k<adjn[u];k++){ int v=adj[u][k]; if(vis[v]) continue; vis[v]=1; if(mR[v]<0 || try_(mR[v])){ mR[v]=u; mL[u]=v; return 1; } } return 0; }

int main(int argc, char **argv){
  const char *file=NULL; int cluster=0, coll=0, dead=0, nxmax=6; int xlist[64], nxl=0;
  for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-cluster")) cluster=1; else if(!strcmp(argv[i],"-coll")) coll=atoi(argv[++i]); else if(!strcmp(argv[i],"-dead")) dead=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-nx")) nxmax=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-x")){ char *s=argv[++i]; while(*s){ xlist[nxl++]=(int)strtol(s,&s,10); if(*s==',') s++; } } else file=argv[i]; }
  if(!file){ fprintf(stderr,"usage: ksa file.bin [-cluster] [-coll k] [-dead k] [-x rows] [-nx n]\n"); return 1; }
  fp=fopen(file,"rb"); if(!fp){perror(file);return 1;}
  char magic[8]; if(fread(magic,8,1,fp)!=1||memcmp(magic,"HNKX4",5)){fprintf(stderr,"bad magic\n");return 1;}
  nlog=(int)gu(); ll0=(int)gu(); ll1=(int)gu(); A=(long)gu(); PADS=gu(); start_=gu(); fb=gu(); FL=(int)gu();
  size_t npos0=gu(), npos1=gu(); int hp=(int)gu(), lp1=(int)gu(), nfolds=(int)gu(); int fs[16]; for(int i=0;i<nfolds;i++) fs[i]=(int)gu();
  N=(size_t)1<<nlog; binit();
  if(nfolds!=ll0+ll1 || start_!=N-(size_t)A || fb!=start_-start_%FL || FL!=(1<<(ll0+ll1)) || ll0!=4 || ll1!=3){fprintf(stderr,"geometry\n");return 1;}
  padof=malloc(N*sizeof(int)); sc=calloc(N,sizeof(F)); for(size_t i=0;i<N;i++) padof[i]=-1;
  size_t nmix=gu(); if(nmix!=N-fb){fprintf(stderr,"mixer length\n");return 1;}
  for(size_t i=0;i<nmix;i++){ size_t pos=gu(), pad=gu(); F s=gf(); padof[pos]=(int)pad; sc[pos]=s; }
  F *q=malloc((size_t)A*sizeof(F)); for(long i=0;i<A;i++) q[i]=gf();
  size_t nch=gu(); F *ch=malloc(nch*sizeof(F)); for(size_t i=0;i<nch;i++) ch[i]=gf(); size_t cp=0;
  #define TAKE() (cp<nch? ch[cp++] : (fprintf(stderr,"challenge log too short\n"),exit(1),mk(0,0)))
  int q0n=(int)gu(); int *P0=malloc(q0n*sizeof(int)); for(int i=0;i<q0n;i++) P0[i]=(int)gu();
  int q1n=(int)gu(); int *P1=malloc(q1n*sizeof(int)); for(int i=0;i<q1n;i++) P1[i]=(int)gu();
  size_t nview=gu(); int a_rust=(int)gu();
  F *RM=malloc(nview*PADS*sizeof(F)); if(fread(RM,16,nview*PADS,fp)!=nview*PADS){fprintf(stderr,"short matrix\n");return 1;}
  int lanes0=1<<ll0, lanes1=1<<ll1; int L0=nlog-ll0, L1=nlog-ll0-ll1; size_t n0=(size_t)1<<L0, n1=(size_t)1<<L1;
  int npr0=(int)gu(); int *prx=malloc((npr0+64)*sizeof(int)), *prd=malloc((npr0+64)*sizeof(int));
  for(int i=0;i<npr0;i++){ prx[i]=(int)gu(); prd[i]=(int)gu(); (void)gu(); fseek(fp,(long)((size_t)lanes0*PADS*16),SEEK_CUR); }
  fclose(fp);
  int modified = cluster||coll||dead;
  printf("file %s\n geometry: N=2^%d data_words=%ld pads=%zu start=%zu first_block=%zu rows %zu/%zu queries %d/%d fold samples",file,nlog,A,PADS,start_,fb,npos0,npos1,q0n,q1n);
  for(int i=0;i<nfolds;i++) printf(" %d",fs[i]); printf(" | options: cluster=%d coll=%d dead=%d\n",cluster,coll,dead);
  int nslice = hp; for(int i=0;i<ll0;i++) nslice+=fs[i]; nslice+=q0n; int A0=nslice+1; int RESV=16*A0;
  if((size_t)RESV>PADS){ printf("RESULT: reserve does not fit\n"); return 1; }
  // probe rows
  int xs_[64], nx=0;
  if(cluster){ for(int i=0;i<q0n;i++) P0[i]=i; for(int i=0;i<q1n;i++) P1[i]=i; }
  for(int i=0;i<nxl;i++) xs_[nx++]=xlist[i];
  if(cluster){ int c[]={q0n,q0n+1,q0n+7,300,8191}; for(int i=0;i<5&&nx<nxmax+nxl;i++) xs_[nx++]=c[i]; }
  else for(int k=0;k<nxmax&&k<npr0;k++){ int xi= k<2? k : (int)((long)(k-1)*(npr0-1)/(nxmax-2)); xs_[nx++]=prx[xi]; }
  { int m=0; for(int i=0;i<nx;i++){ int op=0; for(int k=0;k<q0n;k++) if(P0[k]==xs_[i]) op=1; for(int k=0;k<m;k++) if(xs_[k]==xs_[i]) op=1; if(!op) xs_[m++]=xs_[i]; } nx=m; }
  // challenge overrides
  if(coll){ F ax=mk((uint64_t)xs_[0],0); int per=0; (void)per;
    int idx_h=0, idx_f0=hp+hp+1, idx_f3=idx_f0; for(int g=0;g<3;g++) idx_f3+=2*fs[g]+2;
    if(coll==1) ch[idx_f3]=ax;
    else if(coll==2){ F z=ax; for(int i=0;i<124;i++) z=mul(z,z); ch[idx_h]=z; }      // z^16 = alpha_x
    else if(coll==3){ F z=ax; for(int i=0;i<125;i++) z=mul(z,z); ch[idx_f0]=z; }     // z^8 = alpha_x
    else if(coll==5){ F z=ax; for(int i=0;i<125;i++) z=mul(z,z); ch[idx_f0+2]=z; }
    else { fprintf(stderr,"coll kind\n"); return 1; } }
  // pad-selection override: k dead words
  if(dead){ int done=0; size_t firstw=fb/16;
    for(int w=0;w<dead;w++){ size_t wa=firstw+3+5*(size_t)w; int ok=1;
      for(int l=0;l<16&&ok;l++){ size_t pos=16*wa+l; if(padof[pos]<RESV) continue; int found=0;
        for(size_t p2=fb+(pos%FL); p2<N; p2+=FL){ size_t w2=p2/16; int tgt=0; for(int u=0;u<dead;u++) if(w2==firstw+3+5*(size_t)u) tgt=1; if(tgt) continue;
          if(padof[p2]<RESV){ int t_=padof[p2]; padof[p2]=padof[pos]; padof[pos]=t_; found=1; break; } }
        if(!found) ok=0; }
      done+=ok; }
    printf(" pad selection re-routed: %d words now have all 16 pads in the reserve [0,%d)\n",done,RESV); }
  { char *seen=calloc((size_t)PADS*FL,1); int bad=0; for(size_t pos=fb;pos<N;pos++){ int pad=padof[pos]; if(pad<0||(size_t)pad>=PADS||(int)(pad%FL)==(int)(pos%FL)||isz(sc[pos])||seen[(size_t)pad*FL+pos%FL]) bad++; else seen[(size_t)pad*FL+pos%FL]=1; }
    printf(" mixer: %zu entries, layout rule violations %d\n",nmix,bad); free(seen); if(bad) return 1; }

  size_t nUw=0; int *uw=malloc(n0*sizeof(int)); for(size_t aa=0;aa<n0;aa++){ size_t c0=16*aa; if(c0>=PADS&&c0<fb) continue; uw[nUw++]=(int)aa; }
  maxr=(int)nview+64+16*nx+(int)nUw+64; tag=malloc(maxr*sizeof(int)); tlane=malloc(maxr*sizeof(int)); rfold=malloc(maxr*sizeof(int)); rsrc=malloc(maxr*sizeof(int));
  PM=malloc((size_t)maxr*PADS*sizeof(F)); R=malloc((size_t)maxr*N*sizeof(F)); if(!R||!PM){fprintf(stderr,"memory\n");return 1;}
  F *tmp=malloc(N*sizeof(F)), *t2=malloc(N*sizeof(F)); F *W=calloc(N,sizeof(F)); F *dw[16]; for(int i=0;i<16;i++) dw[i]=malloc(N*sizeof(F));
  F *bq=malloc(N*sizeof(F));
  for(size_t pos=start_;pos<N;pos++){ F qq=q[pos-start_]; W[pos]=qq; W[padof[pos]]=add(W[padof[pos]],mul(sc[pos],qq)); }
  int chosen=0; static F spt[64]; static int stw[64]; int nsp=0;
  #define OROW(vec,len_,f_) do{ for(size_t i_=0;i_<(len_)/2;i_++){ t2[2*i_]=mk(0,0); t2[2*i_+1]=(vec)[2*i_]; } addrow(t2,(f_),5,chosen); rsrc[nr-1]=chosen; chosen++; }while(0)
  { F z[8], g[9]; for(int s=0;s<hp;s++) z[s]=TAKE(); for(int s=0;s<=hp;s++) g[s]=TAKE();
    for(size_t i=0;i<N;i++) W[i]=mul(g[0],W[i]);
    for(int s=0;s<hp;s++){ F lp=z[s]; for(int i=0;i<ll0;i++) lp=mul(lp,lp); spt[nsp]=lp; stw[nsp++]=1; bat(L0,lp,bq); F pw=mk(1,0);
      for(int j=0;j<lanes0;j++){ for(size_t i=0;i<n0;i++) tmp[lanes0*i+j]=mul(bq[i],pw); pw=mul(pw,z[s]); }
      addrow(tmp,0,0,0); for(size_t i=0;i<N;i++) W[i]=add(W[i],mul(g[1+s],tmp[i]));
      memcpy(dw[s],tmp,N*sizeof(F)); }
    for(int s=0;s<hp&&s<2;s++) OROW(dw[s],N,0); }
  int log=nlog, fold_i=0;
  for(int level=0;level<2;level++){ int ll= level?ll1:ll0;
    for(int fold=0;fold<ll;fold++,fold_i++){ log--; size_t half=(size_t)1<<log; int ns=fs[fold_i]; F zpt[16];
      for(int s=0;s<ns;s++) zpt[s]=TAKE();
      for(int s=0;s<ns;s++){ F z=zpt[s];
        if(level==0){ if(fold==0){ F lp2=z; for(int i=0;i<ll0-1;i++) lp2=mul(lp2,lp2); spt[nsp]=lp2; stw[nsp++]=1; } else { spt[nsp]=z; stw[nsp++]=1<<(ll0-1-fold); } }
        if(level==0&&fold==0){ F lp=z; for(int i=0;i<ll0-1;i++) lp=mul(lp,lp); bat(L0,lp,bq); F pw=mk(1,0); int hl=lanes0/2;
          for(int j=0;j<hl;j++){ for(size_t i=0;i<n0;i++) dw[s][hl*i+j]=mul(bq[i],pw); pw=mul(pw,z); } }
        else bat(log,z,dw[s]);
        for(int b=0;b<2;b++){ for(size_t t=0;t<half;t++){ tmp[2*t+b]=dw[s][t]; tmp[2*t+1-b]=mk(0,0);} addrow(tmp,nf,0,0); } }
      for(size_t t=0;t<half;t++){ tmp[2*t]=W[2*t]; tmp[2*t+1]=mk(0,0);} addrow(tmp,nf,4,0);
      for(size_t t=0;t<half;t++){ F u=add(W[2*t],W[2*t+1]); tmp[2*t]=u; tmp[2*t+1]=u; } addrow(tmp,nf,4,1);
      F x=TAKE(); xs[nf++]=x; bindlow(W,2*half,x);
      F g[17]; for(int s=0;s<=ns;s++) g[s]=TAKE();
      for(size_t i=0;i<half;i++) W[i]=mul(g[0],W[i]);
      for(int s=0;s<ns;s++) for(size_t i=0;i<half;i++) W[i]=add(W[i],mul(g[1+s],dw[s][i]));
      { int nchs = (nf<=4)?2:((nf==5)?3:0); for(int s=0;s<nchs&&s<ns;s++) OROW(dw[s],half,nf); } }
    size_t len=(size_t)1<<log;
    if(level==1){ for(size_t i=0;i<len;i++){ memset(tmp,0,len*sizeof(F)); tmp[i]=mk(1,0); addrow(tmp,nf,0,0);}
      for(int qi=0;qi<q1n;qi++){ F be=mk((uint64_t)P1[qi],0); bat(L1,be,bq);
        for(int l=0;l<lanes1;l++){ memset(tmp,0,n0*sizeof(F)); for(size_t k=0;k<n1;k++) tmp[lanes1*k+l]=bq[k]; addrow(tmp,ll0,1,l); } } }
    else { F zp[8]; for(int s=0;s<lp1;s++) zp[s]=TAKE();
      for(int s=0;s<lp1;s++){ bat(log,zp[s],dw[s]); addrow(dw[s],nf,0,0); }
      for(int qi=0;qi<q0n;qi++){ F al=mk((uint64_t)P0[qi],0); bat(L0,al,bq);
        for(int l=0;l<lanes0;l++){ memset(tmp,0,N*sizeof(F)); for(size_t i=0;i<n0;i++) tmp[lanes0*i+l]=bq[i]; addrow(tmp,0,0,0); } }
      F g0=TAKE(); for(size_t i=0;i<len;i++) W[i]=mul(g0,W[i]);
      for(int s=0;s<lp1;s++){ F gs=TAKE(); for(size_t i=0;i<len;i++) W[i]=add(W[i],mul(gs,dw[s][i])); }
      for(int qi=0;qi<q0n;qi++){ F gs=TAKE(); F al=mk((uint64_t)P0[qi],0); bat(L0,al,bq); for(size_t i=0;i<n0;i++) W[i]=add(W[i],mul(gs,bq[i])); } }
  }
  if(cp!=nch){ fprintf(stderr,"challenge log not consumed: %zu of %zu\n",cp,nch); return 1; }
  int nall=nr;
  for(int g=0;g<4;g++){ F x1=add(xs[g],mk(1,0)); if(isz(xs[g])||isz(x1)) printf(" (N) FAILS at fold %d\n",g); }
  // model against the harness matrix (only when nothing was overridden)
  if(!modified){ size_t bad=0; int nv=0; for(int i=0;i<nall;i++){ if(tag[i]==5) continue; F *m=PM+(size_t)i*PADS, *h=RM+(size_t)nv*PADS; for(size_t j=0;j<PADS;j++) if(!feq(m[j],h[j])) bad++; nv++; }
    printf(" VIEW MATRIX model vs harness (executing prover's functional path): %d x %zu entries, mismatches %zu ; harness pad-rank %d\n",nv,PADS,bad,a_rust); }
  // B rows: e0 (x) delta_a for every word a of U
  int Bstart=nr; for(size_t i=0;i<nUw;i++){ memset(tmp,0,n0*sizeof(F)); tmp[uw[i]]=mk(1,0); addrow(tmp,4,6,0); }
  // probe rows
  int pstart=nr; for(int i=0;i<nx;i++){ bat(L0,mk((uint64_t)xs_[i],0),bq); for(int l=0;l<lanes0;l++){ memset(tmp,0,N*sizeof(F)); for(size_t k=0;k<n0;k++) tmp[lanes0*k+l]=bq[k]; addrow(tmp,0,2,l);} }
  // U columns
  size_t nU=PADS+(N-fb); int *ucol=malloc(nU*sizeof(int)); { size_t c=0; for(size_t j=0;j<PADS;j++) ucol[c++]=(int)j; for(size_t j=fb;j<N;j++) ucol[c++]=(int)j; }
  #define ISNC(i) (tag[i]==0||tag[i]==1)
  #define TYPE0(i) (ISNC(i)&&rfold[i]<4)
  int n_nc0=0,n_nc1=0; for(int i=0;i<nall;i++){ if(TYPE0(i)) n_nc0++; else if(ISNC(i)) n_nc1++; }
  printf(" rows: nc type 0: %d, nc type 1: %d, coef 14, O 13, B (words of U): %zu ; |U|=%zu ; slice vectors %d, A0=[0,%d) words, reserve [0,%d) pads\n",n_nc0,n_nc1,nUw,nU,nslice,A0,RESV);

  // ---- (A) and E_D(x)
  { F *SV=malloc((size_t)(nslice+1)*A0*sizeof(F));
    for(int i=0;i<nsp;i++){ int sh=0; while((1<<sh)<stw[i]) sh++; bat(L0+sh,spt[i],bq); for(int aa=0;aa<A0;aa++) SV[(size_t)i*A0+aa]=bq[(size_t)aa<<sh]; }
    for(int qi=0;qi<q0n;qi++){ bat(L0,mk((uint64_t)P0[qi],0),bq); for(int aa=0;aa<A0;aa++) SV[(size_t)(nsp+qi)*A0+aa]=bq[aa]; }
    Ech *e=ech_new(nslice+2,(size_t)(A0-1)); int rA=0; for(int i=0;i<nslice;i++) rA+=ech_add(e,SV+(size_t)i*A0,NULL); ech_free(e);
    printf(" (A): rank of the %d slice vectors on the words a<%d = %d %s\n",nslice,A0-1,rA,rA==nslice?"(holds)":"(FAILS)");
    for(int xi=0;xi<nx;xi++){ Ech *e2=ech_new(nslice+2,(size_t)A0); int r=0; for(int i=0;i<nslice;i++) r+=ech_add(e2,SV+(size_t)i*A0,NULL); bat(L0,mk((uint64_t)xs_[xi],0),bq); int ex=ech_add(e2,bq,NULL); ech_free(e2);
      printf(" E_D(x=%d): %s (rank of slices on A0 %d, ev_x independent %d)\n",xs_[xi],ex?"no":"YES",r,ex); } }

  // ---- ranks on U
  Ech *eu=ech_new(n_nc0+(int)nUw+64,nU);
  int rB=0; for(int i=Bstart;i<pstart;i++) rB+=ech_add(eu,R+(size_t)i*N,ucol);
  int r0=0; for(int i=0;i<nall;i++) if(TYPE0(i)) r0+=ech_add(eu,R+(size_t)i*N,ucol);
  int base0=eu->n;
  int leak1=0; for(int i=0;i<nall;i++) if(ISNC(i)&&!TYPE0(i)){ leak1+=ech_add(eu,R+(size_t)i*N,ucol); eu->n=base0; }
  int leakc=0; for(int i=0;i<nall;i++) if(tag[i]==4&&rfold[i]>=4){ leakc+=ech_add(eu,R+(size_t)i*N,ucol); eu->n=base0; }
  int leakO3=0,leakO45=0; for(int i=0;i<nall;i++) if(tag[i]==5&&rsrc[i]>=6){ int v=ech_add(eu,R+(size_t)i*N,ucol); eu->n=base0; if(rsrc[i]<8) leakO3+=v; else leakO45+=v; }
  printf(" U: rank(B)=%d rank_U(nc0+B)=%d ; outside span_U(nc0+B): type-1 nc rows %d (expect 0), coef rows of folds 4..6 %d (expect 0), O_s of level 3: %d, of level 4,5: %d (expect 0, 0)\n",rB,base0,leak1,leakc,leakO3,leakO45);
  int rc8=0; for(int i=0;i<nall;i++) if(tag[i]==4&&rfold[i]<4) rc8+=ech_add(eu,R+(size_t)i*N,ucol); eu->n=base0;
  int rO=0; for(int i=0;i<nall;i++) if(tag[i]==5&&rsrc[i]<6) rO+=ech_add(eu,R+(size_t)i*N,ucol);
  int baseT=eu->n;
  printf(" U: the 8 coef rows of folds 0..3 modulo nc0+B: rank %d (<= 8) ; O_s of level 0,1,2 modulo nc0+B: %d (claim 6) ; rank_U(T')=%d\n",rc8,rO,baseT);
  int *gainU=malloc(nx*sizeof(int));
  for(int xi=0;xi<nx;xi++){ int g=0; for(int l=0;l<16;l++) g+=ech_add(eu,R+(size_t)(pstart+16*xi+l)*N,ucol); eu->n=baseT; gainU[xi]=g;
    printf(" U x=%d: lanes(x) modulo T' = %d\n",xs_[xi],g); }
  ech_free(eu);

  // ---- matching, Sigma*, Sigma
  int npw=(int)(PADS/16)-A0, nmw=(int)((N-fb)/16), nL=npw+nmw, nRt=(int)PADS-RESV;
  adj=malloc(nL*sizeof(int*)); adjn=calloc(nL,sizeof(int)); int *adjc=malloc((size_t)nL*16*sizeof(int)); mR=malloc(nRt*sizeof(int)); mL=malloc(nL*sizeof(int)); vis=malloc(nRt);
  for(int u=0;u<nL;u++){ adj[u]=adjc+(size_t)u*16; mL[u]=-1; }
  for(int v=0;v<nRt;v++) mR[v]=-1;
  for(int u=0;u<npw;u++){ int w=A0+u; for(int l=0;l<16;l++) adj[u][adjn[u]++]=16*w+l-RESV; }
  int deadw=0;
  for(int u=0;u<nmw;u++){ size_t w=fb/16+u; for(int l=0;l<16;l++){ int pad=padof[16*w+l]; if(pad>=RESV) adj[npw+u][adjn[npw+u]++]=pad-RESV; } if(adjn[npw+u]==0) deadw++; }
  int msize=0; for(int u=nL-1;u>=0;u--){ memset(vis,0,nRt); msize+=try_(u); }   // mixed words first
  int tdef=nL-msize;
  printf(" matching: left %d (pad words %d, mixed words %d), spendable pads %d, maximum matching %d, deficiency t = %d (mixed words with all pads in the reserve: %d)\n",nL,npw,nmw,nRt,msize,tdef,deadw);
  // Sigma* columns (as coordinates of [0,N)) and the flag "in Sigma"
  int *scol=malloc((RESV+nL)*sizeof(int)); char *inS=malloc(RESV+nL); int nS=0;
  for(int j=0;j<RESV;j++){ scol[nS]=j; inS[nS++]=1; }
  for(int u=0;u<npw;u++){ int w=A0+u; if(mL[u]>=0){ scol[nS]=mL[u]+RESV; inS[nS++]=1; } else { scol[nS]=16*w; inS[nS++]=0; } }
  for(int u=0;u<nmw;u++){ size_t w=fb/16+u; int c=-1; if(mL[npw+u]>=0){ for(int l=0;l<16;l++) if(padof[16*w+l]==mL[npw+u]+RESV) c=(int)(16*w+l); scol[nS]=c; inS[nS++]=1; } else { scol[nS]=(int)(16*w); inS[nS++]=0; } }
  // transversality check of Sigma: clusters pairwise distinct
  { char *cu=calloc(PADS,1); int bad=0; for(int i=0;i<nS;i++) if(inS[i]){ int c=scol[i]; int clu= c<(int)PADS? c : padof[c]; if(cu[clu]) bad++; cu[clu]=1; } printf(" Sigma*: %d coordinates ; Sigma: %d coordinates, cluster collisions %d (a partial transversal iff 0)\n",nS,nS-tdef,bad); free(cu); }
  int *scolS=malloc(nS*sizeof(int)); int nSS=0; for(int i=0;i<nS;i++) if(inS[i]) scolS[nSS++]=scol[i];
  Ech *es=ech_new(n_nc0+(int)nUw+64,(size_t)nS), *et=ech_new(n_nc0+(int)nUw+64,(size_t)nSS);
  for(int i=Bstart;i<pstart;i++){ ech_add(es,R+(size_t)i*N,scol); ech_add(et,R+(size_t)i*N,scolS); }
  for(int i=0;i<nall;i++) if(TYPE0(i)||(tag[i]==5&&rsrc[i]<6)){ ech_add(es,R+(size_t)i*N,scol); ech_add(et,R+(size_t)i*N,scolS); }
  int bs=es->n, bt=et->n;
  printf(" Theorem F': rank(T' on Sigma*) = %d, rank_U(T') = %d %s ; rank(T' on Sigma) = %d\n",bs,baseT,bs==baseT?"EQUAL":"DIFFERENT",bt);
  int *gS=malloc(nx*sizeof(int)), *gT=malloc(nx*sizeof(int));
  for(int xi=0;xi<nx;xi++){ int g1=0,g2=0; for(int l=0;l<16;l++){ g1+=ech_add(es,R+(size_t)(pstart+16*xi+l)*N,scol); g2+=ech_add(et,R+(size_t)(pstart+16*xi+l)*N,scolS); } es->n=bs; et->n=bt; gS[xi]=g1; gT[xi]=g2;
    printf(" x=%d: lanes modulo T' on Sigma* = %d (16 - dim Lam_x; on U %d) ; rank(T'' on Sigma) = %d >= rank_U(T'') - t = %d : %s\n",xs_[xi],g1,gainU[xi],bt+g2,baseT+gainU[xi]-tdef,(bt+g2>=baseT+gainU[xi]-tdef)?"ok":"VIOLATED"); }
  ech_free(es); ech_free(et);

  // ---- ranks on the pads (actual scales, actual gamma_0 and q)
  Ech *ep=ech_new((int)PADS+8,PADS);
  for(int i=Bstart;i<pstart;i++) ech_add(ep,PM+(size_t)i*PADS,NULL);
  for(int i=0;i<nall;i++) if(TYPE0(i)) ech_add(ep,PM+(size_t)i*PADS,NULL);
  int pb=ep->n;                                                 // rank((nc0+B)G)
  int pc8=0; for(int i=0;i<nall;i++) if(tag[i]==4) pc8+=ech_add(ep,PM+(size_t)i*PADS,NULL);
  int pVB=ep->n;                                                // rank((V+B)G)
  int extra=0; for(int i=0;i<nall;i++) if(ISNC(i)&&!TYPE0(i)) extra+=ech_add(ep,PM+(size_t)i*PADS,NULL);
  printf(" PADS: rank((nc0+B)G)=%d <= rank_U(nc0+B)=%d ; rank((V+B)G)=%d = that + %d (claim: <= 8) ; type-1 nc rows add %d (expect 0)\n",pb,base0,pVB,pc8,extra);
  int *dB=malloc(nx*sizeof(int)), *rTG=malloc(nx*sizeof(int));
  for(int xi=0;xi<nx;xi++){ int g=0; for(int l=0;l<16;l++) g+=ech_add(ep,PM+(size_t)(pstart+16*xi+l)*PADS,NULL); ep->n=pVB; dB[xi]=g; }
  // rank(T'' G) = rank((nc0+B+O_{<=2}+lanes x) G)
  ep->n=pb; int pO=0; for(int i=0;i<nall;i++) if(tag[i]==5&&rsrc[i]<6) pO+=ech_add(ep,PM+(size_t)i*PADS,NULL); int pT=ep->n;
  for(int xi=0;xi<nx;xi++){ int g=0; for(int l=0;l<16;l++) g+=ech_add(ep,PM+(size_t)(pstart+16*xi+l)*PADS,NULL); ep->n=pT; rTG[xi]=pT+g; }
  ech_free(ep);
  // the actual view: a = rank(VG), d_x
  Ech *ev=ech_new((int)nview+64,PADS); for(int i=0;i<nall;i++) if(ISNC(i)) ech_add(ev,PM+(size_t)i*PADS,NULL); int rnc=ev->n; for(int i=0;i<nall;i++) if(tag[i]==4) ech_add(ev,PM+(size_t)i*PADS,NULL); int a=ev->n;
  printf(" PADS: rank(nc G)=%d a=rank(VG)=%d (coef mod nc %d) ; rank((nc0+B+O_{<=2})G)=%d (O adds %d)\n",rnc,a,a-rnc,pT,pO);
  int allok=1;
  for(int xi=0;xi<nx;xi++){ int d=0; for(int l=0;l<16;l++) d+=ech_add(ev,PM+(size_t)(pstart+16*xi+l)*PADS,NULL); ev->n=a;
    int dimLam=16-gS[xi]; int lhsU=baseT+gS[xi];          // rank(T'' on Sigma*)
    int delta_s=(bt+gT[xi])-rTG[xi]; if(delta_s<0) delta_s=0;   // loss of Theorem R+ relative to rank on Sigma
    int rVBL=pVB+dB[xi];                                  // rank((V+B+L)G)
    int delta_d=rTG[xi]-rVBL; if(delta_d<0) delta_d=0;
    int bound=14-dimLam-tdef-delta_s-delta_d;
    int ok = (d>=dB[xi]) && (pVB<=base0+8) && (rTG[xi]>=lhsU-tdef-delta_s) && (d>=bound) && (bs==baseT);
    allok&=ok;
    printf(" CHAIN x=%d: d_x=%d >= d_x^B=rank((V+B+L)G)-rank((V+B)G)=%d ; rank(T''G)=%d (rank on Sigma %d, on Sigma* %d) ; rank((V+B+L)G)=%d ; dim Lam_x=%d t=%d delta_s=%d delta_d=%d ; bound 14-dimLam-t-delta_s-delta_d=%d : %s\n",
      xs_[xi],d,dB[xi],rTG[xi],bt+gT[xi],lhsU,rVBL,dimLam,tdef,delta_s,delta_d,bound,ok?"ok":"VIOLATED"); }
  ech_free(ev);
  printf("RESULT %s: (A) and the claims on U %s; chain %s; min over probes of d_x listed above\n", allok&&leak1==0&&leakc==0&&leakO45==0&&rO==6?"CONSISTENT":"CHECK", (leak1==0&&leakc==0&&leakO45==0&&rO==6)?"hold":"FAIL", allok?"holds":"VIOLATED");
  return 0; }
