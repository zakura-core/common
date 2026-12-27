// r3k-rederive: own row model of the Hinoki BEEP opening for N = 2^16 (Policy 16/[6,8]/18/3, 3072 pads),
// written from src/pcs/beep/mod.rs and the tables of the note; reads a public datum dumped by the harness
// (mode=x4-dump) and (1) compares every view functional o G with the harness matrix, (2) checks the tensor
// tables, (3) computes the ranks used by the chain of Theorem L0+ at this geometry.
#include <stdio.h>
#include <stdlib.h>
#include <omp.h>
#include "gf.h"
#define DIE(...) do{fprintf(stderr,__VA_ARGS__);exit(1);}while(0)
typedef uint64_t u64;
static FILE*fp;
static u64 rdu(void){u64 x; if(fread(&x,8,1,fp)!=1) DIE("eof\n"); return x;}
static gf rdf(void){u64 x[2]; if(fread(x,8,2,fp)!=2) DIE("eof\n"); return gf_from(x[0],x[1]);}
static void pf(const char*s,gf a){u64 x[2];memcpy(x,&a,16);printf("%s%016llx%016llx",s,(unsigned long long)x[1],(unsigned long long)x[0]);}
static gf *gvec(size_t n){ gf*p=aligned_alloc(16,n*16); if(!p) DIE("oom\n"); for(size_t i=0;i<n;i++)p[i]=gf_zero(); return p; }

// ---- novel basis (commitment.rs NovelBasis): S_i(z) = W_i(z)/W_i(2^i), X_n = prod over set bits
#define LOGMAX 20
static gf NORM[LOGMAX], NINV[LOGMAX];
static void basis_init(void){ for(int i=0;i<LOGMAX;i++){ gf v=gf_from(i<64?1ULL<<i:0,0); for(int k=0;k<i;k++) v=gf_mul(v,gf_add(v,NORM[k])); NORM[i]=v; NINV[i]=gf_inv(v);} }
static void sub_at(gf z, gf*S, int log){ gf v=z; for(int i=0;i<log;i++){ S[i]=gf_mul(v,NINV[i]); v=gf_mul(v,gf_add(v,NORM[i])); } }
static gf Xn(const gf*S, u64 n){ gf r=gf_one(); for(int b=0;n;b++,n>>=1) if(n&1) r=gf_mul(r,S[b]); return r; }
static void basis_at(gf z,int log,gf*out){ gf S[LOGMAX]; sub_at(z,S,log); out[0]=gf_one(); size_t len=1; for(int i=0;i<log;i++){ for(size_t j=0;j<len;j++) out[len+j]=gf_mul(out[j],S[i]); len*=2; } }

// ---- geometry and public datum
static int LOGN,N,PADS,START,FB,DATA,NFOLD,Q0,Q1; static u64 POS0,POS1;
static int fs[16]; static int NU; // U columns
static int *mpos,*mpad; static gf*mscale; static int nmix; static int *pi_of; static gf *sc_of;
static gf *q; static gf *chal; static int nchal; static u64 *idx0,*idx1;
static int nrows_h,padrank_h; static gf *MH; // harness matrix rows x pads
static int np0; static u64 *pr0; static int *pr0rank; static gf *PR0; // probes level 0: np0 x 16 x pads
// challenges
static gf hz[2],g0[3],pts[7][8],xf[7],gam[7][9],pinz[2],gsw[64];
static gf eps[7][2], e0[16], e1[8];
static inline int ucol(int j){ return j<PADS? j : (j>=FB? PADS+(j-FB) : -1); }
static void eqtab(const gf*x,int n,gf*out){ out[0]=gf_one(); int len=1; for(int g=0;g<n;g++){ for(int i=0;i<len;i++){ gf hi=gf_mul(out[i],x[g]); out[len+i]=hi; out[i]=gf_add(out[i],hi);} len*=2; } }

// ---- echelon over an arbitrary column count
typedef struct { int n, cap, ncol; gf **rows; int *piv; } Ech;
static Ech *ech_new(int ncol,int cap){ Ech*e=malloc(sizeof*e); e->n=0; e->cap=cap; e->ncol=ncol; e->rows=malloc(cap*sizeof(gf*)); e->piv=malloc(cap*sizeof(int)); return e; }
static void ech_free(Ech*e){ for(int i=0;i<e->n;i++) free(e->rows[i]); free(e->rows); free(e->piv); free(e); }
// reduce v (destroyed); returns 1 and stores if independent
static int ech_add(Ech*e, gf*v, int store){
  int nc=e->ncol;
  for(int r=0;r<e->n;r++){ gf c=v[e->piv[r]]; if(gf_iszero(c)) continue; const gf*b=e->rows[r];
    #pragma omp parallel for schedule(static)
    for(int j=0;j<nc;j++) v[j]=gf_add(v[j],gf_mul(c,b[j])); }
  int p=-1; for(int j=0;j<nc;j++) if(!gf_iszero(v[j])){p=j;break;}
  if(p<0) return 0;
  if(store){ if(e->n==e->cap) DIE("ech cap\n"); gf inv=gf_inv(v[p]); gf*w=gvec(nc);
    #pragma omp parallel for schedule(static)
    for(int j=0;j<nc;j++) w[j]=gf_mul(inv,v[j]);
    e->rows[e->n]=w; e->piv[e->n]=p; e->n++; }
  return 1;
}
static int ech_addc(Ech*e,const gf*v,int store){ gf*t=gvec(e->ncol); memcpy(t,v,(size_t)e->ncol*16); int r=ech_add(e,t,store); free(t); return r; }

// ---- rows on U (functionals of m_0 restricted to the nonzero region)
// pullback of a functional u on m_f (length N>>f) to m_0, restricted to U
static void pull(const gf*u,int f,gf*outU){ gf eq[128]; eqtab(xf,f,eq); int mask=(1<<f)-1;
  for(int j=0;j<N;j++){ int c=ucol(j); if(c<0) continue; outU[c]=gf_mul(u[j>>f],eq[j&mask]); } }
// apply G: pads -> message. rowU (NU) -> out (PADS)
static void applyG(const gf*rowU,gf*out){ for(int p=0;p<PADS;p++) out[p]=rowU[p];
  for(int i=0;i<nmix;i++){ int c=ucol(mpos[i]); out[mpad[i]]=gf_add(out[mpad[i]],gf_mul(mscale[i],rowU[c])); } }

int main(int argc,char**argv){
  if(argc<2) DIE("usage: model dump.bin [flags]\n");
  int do_ranks=1, nprobe=2; u64 collide=0; int ordermix=0; int firstp=0;
  for(int i=2;i<argc;i++){ if(!strcmp(argv[i],"-noranks")) do_ranks=0; else if(!strcmp(argv[i],"-probes")) nprobe=atoi(argv[++i]); else if(!strcmp(argv[i],"-coll")) collide=atoi(argv[++i]); else if(!strcmp(argv[i],"-kmixlast")) ordermix=1; else if(!strcmp(argv[i],"-first")) firstp=atoi(argv[++i]); else DIE("flag %s\n",argv[i]); }
  // self test of the field
  { gf a=gf_from(0x123456789abcdef1ULL,0xfedcba9876543217ULL), b=gf_from(0x0f1e2d3c4b5a6978ULL,0x8796a5b4c3d2e1f0ULL);
    for(int i=0;i<2000;i++){ gf c=gf_mul(a,b); if(!gf_eq(c,gf_mul_ref(a,b))) DIE("field self test\n"); a=gf_add(c,b); b=gf_mul(b,b); b=gf_add(b,gf_from(i,i*77+1)); }
    gf x=gf_from(2,0), y=gf_one(); for(int i=0;i<128;i++) y=gf_mul(y,x); if(!gf_eq(y,gf_from(0x87,0))) DIE("X^128\n");
    if(!gf_eq(gf_mul(a,gf_inv(a)),gf_one())) DIE("inv\n"); }
  setvbuf(stdout,NULL,_IOLBF,0); basis_init();
  fp=fopen(argv[1],"rb"); if(!fp) DIE("open\n"); char magic[8]; if(fread(magic,8,1,fp)!=1||memcmp(magic,"HNKX4",5)) DIE("magic\n");
  LOGN=rdu(); int ll0=rdu(), ll1=rdu(); DATA=rdu(); PADS=rdu(); START=rdu(); FB=rdu(); int fl=rdu(); POS0=rdu(); POS1=rdu(); int nb=rdu(), lp=rdu(); NFOLD=rdu();
  N=1<<LOGN; if(ll0!=4||ll1!=3||fl!=128||nb!=2||lp!=2||NFOLD!=7) DIE("unexpected geometry\n");
  for(int i=0;i<NFOLD;i++) fs[i]=rdu();
  nmix=rdu(); mpos=malloc(nmix*sizeof(int)); mpad=malloc(nmix*sizeof(int)); mscale=gvec(nmix);
  pi_of=malloc(N*sizeof(int)); sc_of=gvec(N); for(int j=0;j<N;j++) pi_of[j]=-1;
  for(int i=0;i<nmix;i++){ mpos[i]=rdu(); mpad[i]=rdu(); mscale[i]=rdf(); pi_of[mpos[i]]=mpad[i]; sc_of[mpos[i]]=mscale[i]; }
  q=gvec(DATA); for(int i=0;i<DATA;i++) q[i]=rdf();
  nchal=rdu(); chal=gvec(nchal); for(int i=0;i<nchal;i++) chal[i]=rdf();
  Q0=rdu(); idx0=malloc(Q0*8); for(int i=0;i<Q0;i++) idx0[i]=rdu();
  Q1=rdu(); idx1=malloc(Q1*8); for(int i=0;i<Q1;i++) idx1[i]=rdu();
  nrows_h=rdu(); padrank_h=rdu(); MH=gvec((size_t)nrows_h*PADS); for(size_t i=0;i<(size_t)nrows_h*PADS;i++) MH[i]=rdf();
  np0=rdu(); pr0=malloc(np0*8); pr0rank=malloc(np0*sizeof(int)); PR0=gvec((size_t)np0*16*PADS);
  for(int i=0;i<np0;i++){ pr0[i]=rdu(); pr0rank[i]=rdu(); (void)rdu(); for(size_t k=0;k<(size_t)16*PADS;k++) PR0[(size_t)i*16*PADS+k]=rdf(); }
  fclose(fp);
  NU=PADS+(N-FB); int K=N/128, KB=FB/128, PB=PADS/128; // blocks: pads [0,PB), mixed [KB,K)
  printf("geometry: N=2^%d words, pads %d (blocks [0,%d)), zero region [%d,%d), mixed blocks [%d,%d) = %d, data %d, start %d; |U|=%d\n",LOGN,PADS,PB,PADS,FB,KB,K,K-KB,DATA,START,NU);
  printf("level 0: rows 2^%d, queries %d; level 1: rows 2^%d, queries %d; DEEP points per fold:",__builtin_ctzll(POS0),Q0,__builtin_ctzll(POS1),Q1); for(int i=0;i<7;i++) printf(" %d",fs[i]); printf("; challenges %d; mixer triples %d\n",nchal,nmix);
  // mixer sanity: every mixed position once, pad % 128 != pos % 128, distinct pads per final lane
  { int bad=0; for(int j=FB;j<N;j++) if(pi_of[j]<0||pi_of[j]>=PADS||pi_of[j]%128==j%128||gf_iszero(sc_of[j])) bad++; if(nmix!=N-FB) bad++;
    char*seen=calloc((size_t)128*PADS,1); for(int j=FB;j<N;j++){ char*s=&seen[(size_t)(j%128)*PADS+pi_of[j]]; if(*s) bad++; *s=1; } free(seen);
    printf("mixer: %d triples, all in [first_block,N), pad%%128 != lane, injective per final lane, nonzero scales: %s\n",nmix,bad?"FAIL":"ok"); }
  // ---- challenges in transcript order
  { int c=0; hz[0]=chal[c++]; hz[1]=chal[c++]; for(int i=0;i<3;i++) g0[i]=chal[c++];
    for(int f=0;f<4;f++){ for(int i=0;i<fs[f];i++) pts[f][i]=chal[c++]; xf[f]=chal[c++]; for(int i=0;i<=fs[f];i++) gam[f][i]=chal[c++]; }
    pinz[0]=chal[c++]; pinz[1]=chal[c++]; for(int i=0;i<1+2+Q0;i++) gsw[i]=chal[c++];
    for(int f=4;f<7;f++){ for(int i=0;i<fs[f];i++) pts[f][i]=chal[c++]; xf[f]=chal[c++]; for(int i=0;i<=fs[f];i++) gam[f][i]=chal[c++]; }
    if(c!=nchal) DIE("challenge count %d != %d\n",c,nchal); }
  u64 xprobe[64]; int nx=0; for(int i=firstp;i<np0&&nx<nprobe;i++) xprobe[nx++]=pr0[i];
  int modified=0;
  if(collide){ // force a challenge value onto the point of the first probe row (case (ii) of the lane lemma)
    gf ax=gf_from(xprobe[0],0); modified=1;
    if(collide==1) pts[3][4]=ax;                    // a fold-3 DEEP point (not a chosen source) equals alpha_x
    if(collide==2){ gf r=ax; for(int i=0;i<124;i++) r=gf_sqr(r); hz[0]=r; }  // header point with z^16 = alpha_x
    if(collide==3){ gf r=ax; for(int i=0;i<125;i++) r=gf_sqr(r); pts[0][0]=r; } // fold-0 point with z^8 = alpha_x
    if(collide==4) pts[3][0]=ax;                    // a chosen fold-3 point equals alpha_x
    if(collide==5){ gf r=ax; for(int i=0;i<125;i++) r=gf_sqr(r); pts[0][5]=r; pts[3][4]=ax; } // two at once
    printf("MODIFIED challenges: -coll %llu (harness comparison skipped)\n",(unsigned long long)collide); }
  for(int g=0;g<7;g++){ eps[g][0]=gf_add(gf_one(),xf[g]); eps[g][1]=xf[g]; }
  eqtab(xf,4,e0); eqtab(xf+4,3,e1);
  gf gprime=gsw[0], gamma0=g0[0];
  // ---- nc rows from the closed forms of the table (on U)
  int NC=2+2*(fs[0]+fs[1]+fs[2]+fs[3])+16*Q0+2+2*(fs[4]+fs[5]+fs[6])+8*Q1+(N>>7);
  int NV=NC+14; printf("view rows: %d non-coefficient + 14 coefficient = %d (harness matrix has %d)\n",NC,NV,nrows_h);
  if(NV!=nrows_h) DIE("row count\n");
  gf **nc=malloc(NC*sizeof(gf*)); int *nc_h=malloc(NC*sizeof(int)); // index in harness order
  int coef_h[14];
  gf S[LOGMAX]; int r=0, h=0;
  gf *Xa=gvec(1<<16);
  #define NEWROW() (nc[r]=gvec(NU))
  for(int t=0;t<2;t++){ gf z=hz[t], z16=z; for(int i=0;i<4;i++) z16=gf_sqr(z16); basis_at(z16,12,Xa); gf zp[16]; zp[0]=gf_one(); for(int l=1;l<16;l++) zp[l]=gf_mul(zp[l-1],z);
    gf*w=NEWROW(); for(int j=0;j<N;j++){ int c=ucol(j); if(c>=0) w[c]=gf_mul(zp[j&15],Xa[j>>4]); } nc_h[r++]=h++; }
  for(int f=0;f<4;f++){
    for(int i=0;i<fs[f];i++){ gf z=pts[f][i];
      for(int b=0;b<2;b++){ gf*w=NEWROW();
        if(f==0){ gf z8=z; for(int k=0;k<3;k++) z8=gf_sqr(z8); if(b==0) basis_at(z8,12,Xa); gf zp[8]; zp[0]=gf_one(); for(int l=1;l<8;l++) zp[l]=gf_mul(zp[l-1],z);
          for(int j=0;j<N;j++){ int c=ucol(j); int l=j&15; if(c>=0&&(l&1)==b) w[c]=gf_mul(zp[l>>1],Xa[j>>4]); } }
        else { sub_at(z,S,16); gf eq[8]; eqtab(xf,f,eq);
          for(int j=0;j<N;j++){ int c=ucol(j); int l=j&15, a=j>>4; if(c<0||((l>>f)&1)!=b) continue;
            w[c]=gf_mul(gf_mul(eq[l&((1<<f)-1)],Xn(S,l>>(f+1))),Xn(S,(u64)a<<(3-f))); } }
        nc_h[r++]=h++; } }
    coef_h[2*f]=h++; coef_h[2*f+1]=h++; }
  for(int t=0;t<2;t++){ basis_at(pinz[t],12,Xa); gf*w=NEWROW(); for(int j=0;j<N;j++){ int c=ucol(j); if(c>=0) w[c]=gf_mul(e0[j&15],Xa[j>>4]); } nc_h[r++]=h++; }
  for(int p=0;p<Q0;p++){ basis_at(gf_from(idx0[p],0),12,Xa); for(int l0=0;l0<16;l0++){ gf*w=NEWROW(); for(int a=0;a<(N>>4);a++){ int c=ucol(16*a+l0); if(c>=0) w[c]=Xa[a]; } nc_h[r++]=h++; } }
  for(int f=4;f<7;f++){
    for(int i=0;i<fs[f];i++){ gf z=pts[f][i]; sub_at(z,S,16); gf eq[4]; eqtab(xf+4,f-4,eq);
      for(int b=0;b<2;b++){ gf*w=NEWROW();
        for(int j=0;j<N;j++){ int c=ucol(j); int l=j&15, lq=(j>>4)&7, k=j>>7; if(c<0||((lq>>(f-4))&1)!=b) continue;
          gf v=gf_mul(eq[lq&((1<<(f-4))-1)],gf_mul(Xn(S,lq>>(f-3)),Xn(S,(u64)k<<(6-f)))); w[c]=gf_mul(e0[l],v); }
        nc_h[r++]=h++; } }
    coef_h[2*f]=h++; coef_h[2*f+1]=h++; }
  for(int k0=0;k0<(N>>7);k0++){ gf*w=NEWROW(); for(int j=128*k0;j<128*k0+128;j++){ int c=ucol(j); if(c>=0) w[c]=gf_mul(e0[j&15],e1[(j>>4)&7]); } nc_h[r++]=h++; }
  for(int p=0;p<Q1;p++){ basis_at(gf_from(idx1[p],0),9,Xa); for(int l0=0;l0<8;l0++){ gf*w=NEWROW(); for(int j=0;j<N;j++){ int c=ucol(j); if(c>=0&&((j>>4)&7)==l0) w[c]=gf_mul(e0[j&15],Xa[j>>7]); } nc_h[r++]=h++; } }
  if(r!=NC||h!=NV) DIE("row bookkeeping %d %d\n",r,h);
  // ---- coefficient rows by the weight recursion (mod.rs l.797-811, 851-896, 981-997), on full N then to U
  gf *coefU[14]; gf *coefU_d[14];
  // run(delta_source): if ds>=0, add 1 to the batching scalar of chosen source ds (finite difference)
  // chosen sources: 0,1 header; 2,3 fold0 pts 0,1; 4,5 fold1; 6,7 fold2; 8,9 fold3; 10,11,12 fold4 pts 0,1,2
  for(int pass=-1;pass<13;pass++){
    gf lg0[3]; memcpy(lg0,g0,sizeof lg0); gf lgam[7][9]; memcpy(lgam,gam,sizeof lgam);
    if(pass>=0){ if(pass<2) lg0[1+pass]=gf_add(lg0[1+pass],gf_one()); else { int f=(pass-2)/2, i=(pass-2)%2; if(pass>=10){f=4;i=pass-10;} lgam[f][1+i]=gf_add(lgam[f][1+i],gf_one()); } }
    gf *w=gvec(N), *u=gvec(N);
    // ext_s(q)
    for(int i=0;i<DATA;i++) w[START+i]=q[i];
    for(int i=0;i<nmix;i++) if(mpos[i]>=START) w[mpad[i]]=gf_add(w[mpad[i]],gf_mul(mscale[i],q[mpos[i]-START]));
    for(int j=0;j<N;j++) w[j]=gf_mul(lg0[0],w[j]);
    for(int t=0;t<2;t++){ gf z=hz[t], z16=z; for(int i=0;i<4;i++) z16=gf_sqr(z16); basis_at(z16,12,Xa); gf zp=lg0[1+t]; for(int l=0;l<16;l++){ for(int a=0;a<(N>>4);a++) w[16*a+l]=gf_add(w[16*a+l],gf_mul(zp,Xa[a])); zp=gf_mul(zp,z);} }
    int len=N;
    for(int f=0;f<7;f++){
      gf **dst = pass<0? coefU : coefU_d;
      if(pass<0 || 1){ for(int i=0;i<len/2;i++){ u[2*i]=w[2*i]; u[2*i+1]=gf_zero(); } gf*o=gvec(NU); pull(u,f,o); dst[2*f]=o;
        for(int i=0;i<len/2;i++){ gf s=gf_add(w[2*i],w[2*i+1]); u[2*i]=s; u[2*i+1]=s; } o=gvec(NU); pull(u,f,o); dst[2*f+1]=o; }
      // bind_low
      gf x=xf[f]; for(int i=0;i<len/2;i++) w[i]=gf_add(w[2*i],gf_mul(x,gf_add(w[2*i],w[2*i+1]))); len/=2;
      for(int i=0;i<len;i++) w[i]=gf_mul(lgam[f][0],w[i]);
      for(int t=0;t<fs[f];t++){ gf z=pts[f][t], cf=lgam[f][1+t];
        if(f==0){ gf z8=z; for(int k=0;k<3;k++) z8=gf_sqr(z8); basis_at(z8,12,Xa); gf zp=cf; for(int c=0;c<8;c++){ for(int a=0;a<(N>>4);a++) w[8*a+c]=gf_add(w[8*a+c],gf_mul(zp,Xa[a])); zp=gf_mul(zp,z);} }
        else { basis_at(z,LOGN-1-f,Xa); for(int i=0;i<len;i++) w[i]=gf_add(w[i],gf_mul(cf,Xa[i])); } }
      if(f==3){ for(int i=0;i<len;i++) w[i]=gf_mul(gsw[0],w[i]);
        for(int t=0;t<2;t++){ basis_at(pinz[t],12,Xa); for(int i=0;i<len;i++) w[i]=gf_add(w[i],gf_mul(gsw[1+t],Xa[i])); }
        for(int p=0;p<Q0;p++){ basis_at(gf_from(idx0[p],0),12,Xa); for(int i=0;i<len;i++) w[i]=gf_add(w[i],gf_mul(gsw[3+p],Xa[i])); } }
    }
    if(pass>=0){ // keep the difference rows of this source: stored in coefU_d[.] as (new + old)
      static gf **DIFF; if(!DIFF) DIFF=calloc(13*14,sizeof(gf*));
      for(int k=0;k<14;k++){ gf*d=coefU_d[k]; for(int c=0;c<NU;c++) d[c]=gf_add(d[c],coefU[k][c]); DIFF[pass*14+k]=d; }
      if(pass==12){ extern gf **DIFFG; DIFFG=DIFF; } }
    free(w); free(u);
  }
  // ---- (1) comparison with the harness matrix V G
  if(!modified){ long bad=0; gf*t=gvec(PADS);
    for(int i=0;i<NC;i++){ applyG(nc[i],t); for(int p=0;p<PADS;p++) if(!gf_eq(t[p],MH[(size_t)nc_h[i]*PADS+p])) bad++; }
    long badc=0; for(int k=0;k<14;k++){ applyG(coefU[k],t); for(int p=0;p<PADS;p++) if(!gf_eq(t[p],MH[(size_t)coef_h[k]*PADS+p])) badc++; }
    // probe rows
    long badp=0; for(int i=0;i<np0;i++){ basis_at(gf_from(pr0[i],0),12,Xa); gf*w=gvec(NU); for(int l0=0;l0<16;l0++){ for(int c=0;c<NU;c++) w[c]=gf_zero(); for(int a=0;a<(N>>4);a++){ int c=ucol(16*a+l0); if(c>=0) w[c]=Xa[a]; } applyG(w,t); for(int p=0;p<PADS;p++) if(!gf_eq(t[p],PR0[((size_t)i*16+l0)*PADS+p])) badp++; } free(w); }
    printf("VALIDATE against the harness matrix (functionals o G, %d pads): %d nc rows from the closed forms: %ld mismatching entries; 14 coefficient rows from the weight recursion (actual gamma_0, q): %ld; lanes of %d unopened level-0 probe rows: %ld\n",PADS,NC,bad,badc,np0,badp);
    free(t); }
  extern gf **DIFFG; extern int rest(gf**,int,gf**,u64*,int,int,int*,int);
  if(!do_ranks) return 0;
  return rest(nc,NC,coefU,xprobe,nx,ordermix,nc_h,modified);
}
gf **DIFFG;

// ================= ranks =================
static gf chosen_z(int s){ if(s<2) return hz[s]; if(s<10) return pts[(s-2)/2][(s-2)%2]; return pts[4][s-10]; }
static int chosen_lvl(int s){ if(s<2) return 0; if(s<10) return (s-2)/2+1; return 5; }
// O_s from the definition: <odd m_L, even u_s>, pulled back
static gf *O_def(int s){ int L=chosen_lvl(s); gf z=chosen_z(s); int len=N>>L; gf*u=gvec(len), *o=gvec(len), *Xa=gvec(1<<16);
  if(L==0){ gf z16=z; for(int i=0;i<4;i++) z16=gf_sqr(z16); basis_at(z16,12,Xa); gf zp=gf_one(); for(int l=0;l<16;l++){ for(int a=0;a<(N>>4);a++) u[16*a+l]=gf_mul(zp,Xa[a]); zp=gf_mul(zp,z);} }
  else if(L==1){ gf z8=z; for(int i=0;i<3;i++) z8=gf_sqr(z8); basis_at(z8,12,Xa); gf zp=gf_one(); for(int c=0;c<8;c++){ for(int a=0;a<(N>>4);a++) u[8*a+c]=gf_mul(zp,Xa[a]); zp=gf_mul(zp,z);} }
  else { basis_at(z,LOGN-L,Xa); for(int i=0;i<len;i++) u[i]=Xa[i]; }
  for(int i=0;i<len/2;i++) o[2*i+1]=u[2*i];
  gf*out=gvec(NU); pull(o,L,out); free(u); free(o); free(Xa); return out; }
// O_s from the closed forms of the lane tables
static gf *O_tab(int s){ int L=chosen_lvl(s); gf z=chosen_z(s); gf*out=gvec(NU); gf S[LOGMAX]; sub_at(z,S,LOGMAX);
  gf z2=gf_sqr(z), z4=gf_sqr(z2), z8=gf_sqr(z4), z16=gf_sqr(z8); gf one=gf_one(), zero=gf_zero();
  gf lane[16], lq[8]; gf T16[LOGMAX], T8[LOGMAX]; sub_at(z16,T16,LOGMAX); sub_at(z8,T8,LOGMAX);
  for(int l=0;l<16;l++){ int b0=l&1,b1=(l>>1)&1,b2=(l>>2)&1,b3=(l>>3)&1; gf v;
    if(L==0) v=gf_mul(gf_mul(b0?one:zero, b1?z2:one), gf_mul(b2?z4:one, b3?z8:one));
    else if(L==1) v=gf_mul(gf_mul(eps[0][b0], b1?one:zero), gf_mul(b2?z2:one, b3?z4:one));
    else if(L==2) v=gf_mul(gf_mul(eps[0][b0],eps[1][b1]), gf_mul(b2?one:zero, b3?S[1]:one));
    else if(L==3) v=gf_mul(gf_mul(eps[0][b0],eps[1][b1]), gf_mul(eps[2][b2], b3?one:zero));
    else v=e0[l];
    lane[l]=v; }
  for(int l=0;l<8;l++){ int b0=l&1,b1=(l>>1)&1,b2=(l>>2)&1; gf v=one;
    if(L==4) v=gf_mul(b0?one:zero, gf_mul(b1?S[1]:one, b2?S[2]:one));
    if(L==5) v=gf_mul(eps[4][b0], gf_mul(b1?one:zero, b2?S[1]:one));
    lq[l]=v; }
  for(int j=0;j<N;j++){ int c=ucol(j); if(c<0) continue; int l=j&15, a=j>>4, lp=a&7, k=a>>3; gf sl;
    if(L==0) sl=Xn(T16,a); else if(L==1) sl=Xn(T8,a); else if(L==2) sl=Xn(S,(u64)4*a); else if(L==3) sl=Xn(S,(u64)2*a);
    else if(L==4) sl=gf_mul(lq[lp],Xn(S,(u64)8*k)); else sl=gf_mul(lq[lp],Xn(S,(u64)4*k));
    out[c]=gf_mul(lane[l],sl); }
  return out; }
static int in_span(Ech*e,const gf*row){ return !ech_addc(e,row,0); }
static void axpy(gf*y,gf c,const gf*x,int n){ for(int i=0;i<n;i++) y[i]=gf_add(y[i],gf_mul(c,x[i])); }

int rest(gf**nc,int NC,gf**coefU,u64*xprobe,int nx,int ordermix,int*nc_h,int modified){
  (void)nc_h; double t0=omp_get_wtime(); int K=N/128, KB=FB/128, PB=PADS/128;
  // ---- (2) tensor table of the 13 chosen O_s
  gf *O[13]; long badO=0; for(int s=0;s<13;s++){ O[s]=O_def(s); gf*t=O_tab(s); for(int c=0;c<NU;c++) if(!gf_eq(t[c],O[s][c])) badO++; free(t); }
  printf("TENSOR: 13 chosen O_s, definition <odd m_f, even u_s> against (lane vector) x (slice) of the tables, on all %d coordinates of U: %ld mismatches\n",NU,badO);
  // ---- (3) ranks on U
  Ech *eU=ech_new(NU,NC+13+40);
  for(int i=0;i<NC;i++) ech_addc(eU,nc[i],1);
  int r_nc=eU->n; printf("rank_U(nc) = %d (of %d rows; %d identities)   t=%.0fs\n",r_nc,NC,NC-r_nc,omp_get_wtime()-t0); fflush(stdout);
  // finite differences: triangular structure of Proposition C
  { int fail=0, tests=0; gf one=gf_one();
    for(int s=0;s<13;s++){ int L=chosen_lvl(s); gf z=chosen_z(s); gf B=gf_sqr(gf_add(one,z)); gf c= L==4? gsw[0] : one;
      for(int k=0;k<14;k++){ gf*d=gvec(NU); memcpy(d,DIFFG[s*14+k],(size_t)NU*16); int f=k/2, which=k%2; int ok;
        if(f<L){ ok=1; for(int i=0;i<NU;i++) if(!gf_iszero(d[i])) ok=0; }
        else if(f==L){ axpy(d,gf_mul(c,which?B:z),O[s],NU); ok=in_span(eU,d); }
        else if(L==5&&k==13){ gf S[LOGMAX]; sub_at(z,S,4); gf rho6=S[1]; gf A=gf_add(z,gf_mul(gf_mul(xf[5],gf_add(one,xf[5])),B)); gf D=gf_add(xf[6],gf_mul(gf_add(one,xf[6]),rho6));
          axpy(d,gf_mul(gf_mul(gam[5][0],gf_mul(gf_add(one,rho6),A)),gf_inv(D)),O[s],NU); ok=in_span(eU,d); }
        else { free(d); continue; }
        tests++; if(!ok){ fail++; printf("   FD FAIL source %d row %d\n",s,k);} free(d); } }
    printf("FINITE DIFFERENCES (d_s -> d_s+1 for each of the 13 chosen scalars, actual gamma_0 and q): %d checks [rows of lower folds unchanged; (c0_f,c1_f) change by c(z_s,B_s) O_s mod span_U(nc); c1_6 by G_5(1+rho6)A_s/D_s O_s for level 5], failures %d   t=%.0fs\n",tests,fail,omp_get_wtime()-t0); fflush(stdout); }
  int addO=0; for(int s=0;s<13;s++) addO+=ech_addc(eU,O[s],1);
  int r_T=eU->n; printf("rank_U(nc + O) - rank_U(nc) = %d (Lemma 5.1 says 13 under (A),(B7),(C))\n",addO);
  { int c=0; Ech*e2=ech_new(NU,0); (void)e2; for(int k=0;k<14;k++) c+=!in_span(eU,coefU[k]); printf("coefficient rows outside span_U(nc+O): %d of 14 (not used by the proof)\n",c); }
  // lanes of the probe rows on U
  gf *Xa=gvec(1<<16); gf **lanes=malloc(nx*16*sizeof(gf*)); int lamU[64];
  for(int i=0;i<nx;i++){ basis_at(gf_from(xprobe[i],0),12,Xa); int base=eU->n, add=0;
    for(int l0=0;l0<16;l0++){ gf*w=gvec(NU); for(int a=0;a<(N>>4);a++){ int c=ucol(16*a+l0); if(c>=0) w[c]=Xa[a]; } lanes[i*16+l0]=w; add+=ech_addc(eU,w,1); }
    while(eU->n>base){ eU->n--; free(eU->rows[eU->n]); }
    lamU[i]=16-add; printf("probe x=%llu: rank_U(nc+O+lanes x) - rank_U(nc+O) = %d\n",(unsigned long long)xprobe[i],add); }
  fflush(stdout);
  // ---- (4) slices: (A), E_D, D1, K1, (B7)
  int nsl=2+fs[0]+fs[1]+fs[2]+fs[3]+Q0; gf S[LOGMAX];
  { Ech*e=ech_new(nsl,nsl+1); Ech*e64=ech_new(nsl+1,nsl+2); gf*v=gvec(nsl+1); int rk=0;
    #define SLICE(EXPR) do{ for(int a=0;a<=nsl;a++) v[a]=(EXPR); rk+=ech_addc(e,v,1); ech_addc(e64,v,1);}while(0)
    for(int t=0;t<2;t++){ gf z=hz[t]; for(int i=0;i<4;i++) z=gf_sqr(z); sub_at(z,S,LOGMAX); SLICE(Xn(S,a)); }
    for(int i=0;i<fs[0];i++){ gf z=pts[0][i]; for(int k=0;k<3;k++) z=gf_sqr(z); sub_at(z,S,LOGMAX); SLICE(Xn(S,a)); }
    for(int i=0;i<fs[1];i++){ sub_at(pts[1][i],S,LOGMAX); SLICE(Xn(S,4*a)); }
    for(int i=0;i<fs[2];i++){ sub_at(pts[2][i],S,LOGMAX); SLICE(Xn(S,2*a)); }
    for(int i=0;i<fs[3];i++){ sub_at(pts[3][i],S,LOGMAX); SLICE(Xn(S,a)); }
    for(int p=0;p<Q0;p++){ sub_at(gf_from(idx0[p],0),S,LOGMAX); SLICE(Xn(S,a)); }
    printf("(A): rank of the %d slice vectors on the words a < %d: %d\n",nsl,nsl,rk);
    for(int i=0;i<nx;i++){ sub_at(gf_from(xprobe[i],0),S,LOGMAX); for(int a=0;a<=nsl;a++) v[a]=Xn(S,a); printf("     E_D(x=%llu) [ev_x in span of the slices on a < %d]: %s\n",(unsigned long long)xprobe[i],nsl+1,ech_addc(e64,v,0)?"no":"YES"); }
    ech_free(e); ech_free(e64); free(v); }
  // block slices over K_U
  int nKU=PB+(K-KB); int *kcol=malloc(nKU*sizeof(int)); for(int i=0;i<PB;i++) kcol[i]=i; for(int i=0;i<K-KB;i++) kcol[PB+i]= ordermix? (K-1-i) : (KB+i);
  int nbs=nsl+2+fs[4]+fs[5]+fs[6]+Q1; gf **bs=malloc(nbs*sizeof(gf*)); int *is7=calloc(nbs,sizeof(int)); int b=0;
  #define BSL(EXPR) do{ gf*v=gvec(K); for(int k=0;k<K;k++) v[k]=(EXPR); bs[b++]=v; }while(0)
  for(int t=0;t<2;t++){ gf z=hz[t]; for(int i=0;i<4;i++) z=gf_sqr(z); sub_at(z,S,LOGMAX); BSL(Xn(S,8*k)); }
  for(int i=0;i<fs[0];i++){ gf z=pts[0][i]; for(int k=0;k<3;k++) z=gf_sqr(z); sub_at(z,S,LOGMAX); BSL(Xn(S,8*k)); }
  for(int i=0;i<fs[1];i++){ sub_at(pts[1][i],S,LOGMAX); BSL(Xn(S,32*k)); }
  for(int i=0;i<fs[2];i++){ sub_at(pts[2][i],S,LOGMAX); if(i<2) is7[b]=1; BSL(Xn(S,16*k)); }
  for(int i=0;i<fs[3];i++){ sub_at(pts[3][i],S,LOGMAX); if(i<2) is7[b]=1; BSL(Xn(S,8*k)); }
  for(int t=0;t<2;t++){ sub_at(pinz[t],S,LOGMAX); BSL(Xn(S,8*k)); }
  for(int i=0;i<fs[4];i++){ sub_at(pts[4][i],S,LOGMAX); if(i<3) is7[b]=1; BSL(Xn(S,4*k)); }
  for(int i=0;i<fs[5];i++){ sub_at(pts[5][i],S,LOGMAX); BSL(Xn(S,2*k)); }
  for(int i=0;i<fs[6];i++){ sub_at(pts[6][i],S,LOGMAX); BSL(Xn(S,k)); }
  for(int p=0;p<Q0;p++){ sub_at(gf_from(idx0[p],0),S,LOGMAX); BSL(Xn(S,8*k)); }
  for(int p=0;p<Q1;p++){ sub_at(gf_from(idx1[p],0),S,LOGMAX); BSL(Xn(S,k)); }
  if(b!=nbs) DIE("nbs\n");
  // column basis: columns in the order pad blocks, then mixed blocks
  int *inK1=calloc(K,sizeof(int)); int dimD1=0, padsel=0;
  { Ech*e=ech_new(nbs,nbs+1); gf*v=gvec(nbs); for(int c=0;c<nKU;c++){ int k=kcol[c]; for(int i=0;i<nbs;i++) v[i]=bs[i][k]; if(ech_addc(e,v,1)){ inK1[k]=1; dimD1++; if(k<PB) padsel++; } } ech_free(e); free(v); }
  int nkmix=dimD1-padsel; printf("D1: %d block slices (%d challenge + %d positional); rank on K_U (%d blocks) = %d; pad blocks in the column basis: %d of %d; |K_mix| = %d",nbs,nbs-Q0-Q1,Q0+Q1,nKU,dimD1,padsel,PB,nkmix);
  { int lo=K,hi=-1; for(int k=KB;k<K;k++) if(inK1[k]){ if(k<lo)lo=k; if(k>hi)hi=k; } printf(" (mixed blocks %d..%d)\n",lo,hi); }
  { // (B7) on K' = the first nbs blocks of K_U (pad blocks, then mixed from KB)
    int nKp=nbs; Ech*e=ech_new(nKp,nbs+1); gf*v=gvec(nKp); int rS=0,r7=0;
    for(int pass=0;pass<2;pass++) for(int i=0;i<nbs;i++){ if(is7[i]!=pass) continue; for(int c=0;c<nKp;c++){ int k= c<PB? c : KB+(c-PB); v[c]=bs[i][k]; } int a=ech_addc(e,v,1); if(pass) r7+=a; else rS+=a; }
    printf("(B7): on K' = [0,%d) u [%d,%d) (%d blocks, largest index %d): rank(S') = %d (of %d), the 7 block slices add %d\n",PB,KB,KB+nKp-PB,nKp,KB+nKp-PB-1,rS,nbs-7,r7); ech_free(e); free(v); }
  // ---- (5) matching M(pi,K1)
  int RES=1024; int A0W=RES/16; // reserve: words [0,64)
  int nleft=0; int *ltype=malloc((PADS/16+8*K)*sizeof(int)), *lid=malloc((PADS/16+8*K)*sizeof(int));
  for(int a=A0W;a<PADS/16;a++){ ltype[nleft]=0; lid[nleft++]=a; }
  for(int k=KB;k<K;k++){ if(inK1[k]) for(int lp=0;lp<8;lp++){ ltype[nleft]=1; lid[nleft++]=8*k+lp; } else { ltype[nleft]=2; lid[nleft++]=k; } }
  int *matchR=malloc(PADS*sizeof(int)), *coordR=malloc(PADS*sizeof(int)), *matchL=malloc(nleft*sizeof(int)); for(int p=0;p<PADS;p++) matchR[p]=-1; for(int i=0;i<nleft;i++) matchL[i]=-1;
  int *stamp=calloc(PADS,sizeof(int)); int cur=0;
  // iterative-enough Kuhn (recursion depth small)
  int try_aug(int u){ int t=ltype[u], id=lid[u]; int cnt= t==2?128:16; int base= t==0? 16*id : t==1? 16*id : 128*id;
    for(int c=0;c<cnt;c++){ int j=base+c; int p= t==0? j : pi_of[j]; if(p<RES||stamp[p]==cur) continue; stamp[p]=cur;
      if(matchR[p]<0||try_aug(matchR[p])){ matchR[p]=u; coordR[p]=j; matchL[u]=p; return 1; } }
    return 0; }
  int tdef=0; for(int u=0;u<nleft;u++){ cur++; if(!try_aug(u)) tdef++; }
  int dead=0; for(int j=FB;j<N;j+=16){ int all=1; for(int l=0;l<16;l++) if(pi_of[j+l]>=RES) all=0; dead+=all; }
  printf("MATCHING: reserve = pads [0,%d) (words [0,%d)); left vertices %d (%d pad words, %d words of K_mix, %d other mixed blocks); right %d spendable pads; deficiency t = %d; dead mixed words in the whole message: %d\n",RES,A0W,nleft,PADS/16-A0W,8*nkmix,K-KB-nkmix,PADS-RES,tdef,dead);
  // Sigma*: reserve coordinates + one coordinate per left vertex
  int *sig=malloc((RES+nleft)*sizeof(int)); char *keep=malloc(RES+nleft); int ns=0; for(int j=0;j<RES;j++){ keep[ns]=1; sig[ns++]=j; }
  for(int u=0;u<nleft;u++){ int j; if(matchL[u]>=0){ j=coordR[matchL[u]]; keep[ns]=1; } else { j= ltype[u]==2? 128*lid[u] : 16*lid[u]; keep[ns]=0; } sig[ns++]=j; }
  { // transversality of Sigma
    char *used=calloc(PADS,1); int bad=0; for(int i=0;i<ns;i++){ if(!keep[i]) continue; int j=sig[i]; int cl= j<PADS? j : pi_of[j]; if(used[cl]) bad++; used[cl]=1; } free(used);
    printf("Sigma*: %d coordinates; Sigma = Sigma* minus %d unmatched; clusters of Sigma pairwise distinct: %s\n",ns,tdef,bad?"FAIL":"ok"); }
  // ---- (6) ranks on Sigma* and Sigma
  { Ech*eS=ech_new(ns,NC+13+20); gf*v=gvec(ns); int rk=0;
    for(int i=0;i<NC+13;i++){ const gf*row= i<NC? nc[i] : O[i-NC]; for(int c=0;c<ns;c++) v[c]=row[ucol(sig[c])]; rk+=ech_addc(eS,v,1); }
    printf("THEOREM F: rank((nc+O) restricted to Sigma*) = %d, rank_U(nc+O) = %d: %s   t=%.0fs\n",rk,r_T,rk==r_T?"EQUAL":"DIFFERENT",omp_get_wtime()-t0);
    for(int i=0;i<nx;i++){ int base=eS->n, add=0; for(int l0=0;l0<16;l0++){ for(int c=0;c<ns;c++) v[c]=lanes[i*16+l0][ucol(sig[c])]; add+=ech_addc(eS,v,1); }
      while(eS->n>base){ eS->n--; free(eS->rows[eS->n]); }
      printf("   probe x=%llu: lanes add %d on Sigma* (dim Lam_x = %d); on U they add %d\n",(unsigned long long)xprobe[i],add,16-add,16-lamU[i]); lamU[i]=16-add; }
    ech_free(eS); free(v); }
  fflush(stdout);
  // ---- (7) pad ranks at the actual scales and gamma_0
  { Ech*eP=ech_new(PADS,NC+14+13+40); gf*t=gvec(PADS); int rncG=0;
    for(int i=0;i<NC;i++){ applyG(nc[i],t); rncG+=ech_addc(eP,t,1); }
    int base=eP->n, addc=0; for(int k=0;k<14;k++){ applyG(coefU[k],t); addc+=ech_addc(eP,t,1); }
    int a=eP->n; printf("PAD RANKS: rank(nc G) = %d; a = rank(V G) = %d (coefficient rows add %d; bound rank_U(nc)+13 = %d; harness pad-rank %d%s)\n",rncG,a,addc,r_nc+13,padrank_h,modified?" for the unmodified datum":"");
    int aprime[64];
    for(int i=0;i<nx;i++){ int b2=eP->n, add=0; for(int l0=0;l0<16;l0++){ applyG(lanes[i*16+l0],t); add+=ech_addc(eP,t,1); } while(eP->n>b2){ eP->n--; free(eP->rows[eP->n]); } aprime[i]=a+add; }
    // T'' G = (nc + O + lanes) G
    while(eP->n>base){ eP->n--; free(eP->rows[eP->n]); }
    int addOG=0; for(int s=0;s<13;s++){ applyG(O[s],t); addOG+=ech_addc(eP,t,1); }
    printf("   rank((nc+O) G) = %d (O adds %d)\n",eP->n,addOG);
    for(int i=0;i<nx;i++){ int b2=eP->n, add=0; for(int l0=0;l0<16;l0++){ applyG(lanes[i*16+l0],t); add+=ech_addc(eP,t,1); } while(eP->n>b2){ eP->n--; free(eP->rows[eP->n]); }
      int rTG=b2+add; int dx=aprime[i]-a; int lower=16-lamU[i]-tdef;
      int k_sigma=r_T+16-lamU[i]-tdef; // lower bound for rank(T''|Sigma)
      printf("   probe x=%llu: a' = %d, d_x = %d; rank((nc+O+lanes x) G) = %d; delta_d = %d; chain: rank_U(nc)+13+16-dimLam-t = %d <= rank(T''G)+delta_s, delta_s >= %d needed; d_x >= 16 - dimLam - t - delta_s - delta_d holds with delta_s=%d: %s\n",
        (unsigned long long)xprobe[i],aprime[i],dx,rTG,rTG-aprime[i]>0?rTG-aprime[i]:0,k_sigma,k_sigma-rTG>0?k_sigma-rTG:0,k_sigma-rTG>0?k_sigma-rTG:0, dx>=lower-(k_sigma-rTG>0?k_sigma-rTG:0)-(rTG-aprime[i]>0?rTG-aprime[i]:0)?"ok":"VIOLATED"); }
    ech_free(eP); free(t); }
  // ---- (8) the scalar conditions at the actual challenges
  { gf one=gf_one(); int okC=1,okD2=1,okN=1;
    for(int g=0;g<7;g++) if(gf_iszero(xf[g])||gf_eq(xf[g],one)) okN=0;
    for(int s=0;s<13;s++){ int L=chosen_lvl(s); gf z=chosen_z(s); sub_at(z,S,4); gf rho= L<=1? gf_sqr(z) : S[1]; gf x=xf[L+1]; if(gf_iszero(gf_add(x,gf_mul(gf_add(one,x),rho)))) okC=0; }
    for(int f=0;f<5;f++){ gf z=chosen_z(2*f), w=chosen_z(2*f+1); if(gf_iszero(gf_mul(gf_add(z,w),gf_add(one,gf_mul(z,w))))) okD2=0; }
    gf M[3][3]; for(int i=0;i<3;i++){ gf z=chosen_z(10+i); sub_at(z,S,4); gf rho6=S[1]; gf B=gf_sqr(gf_add(one,z)); gf A=gf_add(z,gf_mul(gf_mul(xf[5],gf_add(one,xf[5])),B)); gf D=gf_add(xf[6],gf_mul(gf_add(one,xf[6]),rho6));
      M[0][i]=gf_mul(z,D); M[1][i]=gf_mul(B,D); M[2][i]=gf_mul(gf_add(one,rho6),A); }
    gf det=gf_zero(); for(int i=0;i<3;i++){ int j=(i+1)%3,k=(i+2)%3; det=gf_add(det,gf_mul(M[0][i],gf_add(gf_mul(M[1][j],M[2][k]),gf_mul(M[1][k],M[2][j])))); }
    printf("CONDITIONS at the actual challenges: (N) %s, (C) x13 %s, (D2) x5 %s, G_5 %s, g' %s, (D3) det ",okN?"ok":"FAIL",okC?"ok":"FAIL",okD2?"ok":"FAIL",gf_iszero(gam[5][0])?"ZERO":"nonzero",gf_iszero(gsw[0])?"ZERO":"nonzero"); pf("= ",det); printf(" (%s)\n",gf_iszero(det)?"ZERO":"nonzero"); }
  printf("done t=%.0fs\n",omp_get_wtime()-t0);
  return 0;
}
