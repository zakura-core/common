// rs-mixer: exact model of the scale-free part of the BEEP opening view ("nc" rows: every view row other
// than the 14 fold coefficients) for the pinned geometries, composed with a compact-mask mixer G whose pad
// selection pi can be FORCED (dead words, collapsed blocks, private reserve).
// Measures  rank(nc G)  and  rank[nc G | nc iota]  (rank on the message space M = im G + im iota), i.e. the
// number of pad-free combinations of nc rows that see the data:  leak = rank[ncG | nc iota] - rank(ncG).
// Row formulas: table 1.5 of r3k-rederive.md (validated there against the executing prover at N = 2^16);
// here re-implemented from the table, generic in N. Own field arithmetic gfm.h.
#include <stdio.h>
#include <stdlib.h>
#include "gfm.h"
#define DIE(...) do{ fprintf(stderr,__VA_ARGS__); exit(1);}while(0)
#define LOGMAX 20
static gf NORM[LOGMAX],NINV[LOGMAX];
static void basis_init(void){ for(int i=0;i<LOGMAX;i++){ gf v=(i<64)?gset(1ULL<<i,0):gzero(); for(int k=0;k<i;k++) v=gmul(v,gadd(v,NORM[k])); NORM[i]=v; NINV[i]=ginv(v);} }
// S[b] = S_b(z), b < LOGMAX
static void sub_at(gf z,gf*S){ gf v=z; for(int i=0;i<LOGMAX;i++){ S[i]=gmul(v,NINV[i]); v=gmul(v,gadd(v,NORM[i])); } }
static gf Xn(const gf*S,u64 n){ gf r=gone(); for(int b=0;n;b++,n>>=1) if(n&1) r=gmul(r,S[b]); return r; }
static gf frombits(u64 p){ return gset(p,0); }

static int LOGN,N,NA,NB,PADS=3072,DATA,START,FB,KB,NMB,Q0,Q1,SMP[7],ROWS0,ROWS1;
static int PRIV=0;                      // private reserve: pads [0,PRIV) are never selected by the mixer
static int MAXPAD=3072;                 // forcing device: the mixer selects pads of [PRIV,MAXPAD) only
static int *pi_of; static gf *sc_of;    // for message index j >= FB
static int p0[64],q1[64];
static gf hz[2],pinz[2],pts[7][8],xf[7],e0[16],e1[8];
typedef struct { gf lam[16]; gf *v; } row;   // weight at (a,l) = lam[l]*v[a]
static row *R; static int NR;
static gf *gvec(size_t n){ gf*p=aligned_alloc(16,n*16); if(!p) DIE("oom\n"); memset(p,0,n*16); return p; }
static void eqtab(const gf*x,int n,gf*out){ out[0]=gone(); int len=1; for(int g=0;g<n;g++){ for(int i=0;i<len;i++){ gf hi=gmul(out[i],x[g]); out[len+i]=hi; out[i]=gadd(out[i],hi);} len*=2; } }
static row *newrow(void){ row*r=&R[NR++]; memset(r->lam,0,sizeof r->lam); r->v=gvec(NA); return r; }

static void build_rows(void){
  int maxr=2+2*(SMP[0]+SMP[1]+SMP[2]+SMP[3]+SMP[4]+SMP[5]+SMP[6])+2+16*Q0+NB+8*Q1; R=calloc(maxr,sizeof(row)); NR=0;
  gf S[LOGMAX]; eqtab(xf,4,e0); eqtab(xf+4,3,e1);
  // header binding values
  for(int h=0;h<2;h++){ row*r=newrow(); gf z=hz[h]; gf zp=gone(); for(int l=0;l<16;l++){ r->lam[l]=zp; zp=gmul(zp,z);} gf z16=z; for(int i=0;i<4;i++) z16=gmul(z16,z16); sub_at(z16,S); for(int a=0;a<NA;a++) r->v[a]=Xn(S,a); }
  // fold 0 DEEP pairs
  for(int i=0;i<SMP[0];i++) for(int b=0;b<2;b++){ row*r=newrow(); gf z=pts[0][i]; gf zp[8]; zp[0]=gone(); for(int c=1;c<8;c++) zp[c]=gmul(zp[c-1],z);
    for(int l=0;l<16;l++) if((l&1)==b) r->lam[l]=zp[l>>1]; gf z8=z; for(int t=0;t<3;t++) z8=gmul(z8,z8); sub_at(z8,S); for(int a=0;a<NA;a++) r->v[a]=Xn(S,a); }
  // folds 1..3
  for(int f=1;f<=3;f++){ gf eq[16]; eqtab(xf,f,eq); for(int i=0;i<SMP[f];i++) for(int b=0;b<2;b++){ row*r=newrow(); gf z=pts[f][i]; sub_at(z,S);
      for(int l=0;l<16;l++) if(((l>>f)&1)==b) r->lam[l]=gmul(eq[l&((1<<f)-1)],Xn(S,l>>(f+1)));
      for(int a=0;a<NA;a++) r->v[a]=Xn(S,(u64)a<<(3-f)); } }
  // level-1 pins
  for(int h=0;h<2;h++){ row*r=newrow(); sub_at(pinz[h],S); for(int l=0;l<16;l++) r->lam[l]=e0[l]; for(int a=0;a<NA;a++) r->v[a]=Xn(S,a); }
  // opened level-0 rows
  for(int i=0;i<Q0;i++){ sub_at(frombits(p0[i]),S); gf *ev=gvec(NA); for(int a=0;a<NA;a++) ev[a]=Xn(S,a);
    for(int l=0;l<16;l++){ row*r=newrow(); r->lam[l]=gone(); memcpy(r->v,ev,(size_t)NA*16); } free(ev); }
  // folds 4..6
  for(int f=4;f<=6;f++){ gf eq[8]; eqtab(xf+4,f-4,eq); for(int i=0;i<SMP[f];i++) for(int b=0;b<2;b++){ row*r=newrow(); gf z=pts[f][i]; sub_at(z,S); for(int l=0;l<16;l++) r->lam[l]=e0[l];
      for(int k=0;k<NB;k++){ gf bk=Xn(S,(u64)k<<(6-f)); for(int lp=0;lp<8;lp++) if(((lp>>(f-4))&1)==b) r->v[8*k+lp]=gmul(gmul(eq[lp&((1<<(f-4))-1)],Xn(S,lp>>(f-3))),bk); } } }
  // final words
  for(int k=0;k<NB;k++){ row*r=newrow(); for(int l=0;l<16;l++) r->lam[l]=e0[l]; for(int lp=0;lp<8;lp++) r->v[8*k+lp]=e1[lp]; }
  // opened level-1 rows
  for(int i=0;i<Q1;i++){ sub_at(frombits(q1[i]),S); gf *ev=gvec(NB); for(int k=0;k<NB;k++) ev[k]=Xn(S,k);
    for(int lp=0;lp<8;lp++){ row*r=newrow(); for(int l=0;l<16;l++) r->lam[l]=e0[l]; for(int k=0;k<NB;k++) r->v[8*k+lp]=ev[k]; } free(ev); }
}
static inline gf rowat(const row*r,int j){ return gmul(r->lam[j&15],r->v[j>>4]); }

static int rank_elim(gf **M,int nr,int nc){ int rk=0; for(int c=0;c<nc&&rk<nr;c++){ int p=-1; for(int i=rk;i<nr;i++) if(!giszero(M[i][c])){p=i;break;} if(p<0) continue; gf*t=M[p];M[p]=M[rk];M[rk]=t; gf inv=ginv(M[rk][c]);
    for(int i=rk+1;i<nr;i++){ if(giszero(M[i][c])) continue; gf fct=gmul(M[i][c],inv); gf*a=M[i],*b=M[rk]; for(int cc=c;cc<nc;cc++) a[cc]=gadd(a[cc],gmul(fct,b[cc])); } rk++; } return rk; }

static void gen_positions(prng*G,int mode0,int mode1){
  // level 0. 0: uniform distinct; 1: the Q0 lowest; 2: [0,32) plus random high (needs Q0>=32)
  if(mode0==1) for(int i=0;i<Q0;i++) p0[i]=i;
  else { int n=0; if(mode0==2) for(;n<32;n++) p0[n]=n; while(n<Q0){ int p=(int)prbelow(G,ROWS0); int ok=1; for(int i=0;i<n;i++) if(p0[i]==p) ok=0; if(ok) p0[n++]=p; } }
  // level 1. 0: uniform distinct; 1: lowest; 2: shell [32,64) plus {0..} (needs Q1>=32); 3: shell [16,32) plus random
  if(mode1==1) for(int i=0;i<Q1;i++) q1[i]=i;
  else { int n=0; if(mode1==2){ for(;n<32;n++) q1[n]=32+n; int x=0; while(n<Q1) q1[n++]=x++; }
    else { if(mode1==3) for(;n<16;n++) q1[n]=16+n; while(n<Q1){ int q=(int)prbelow(G,ROWS1); int ok=1; for(int i=0;i<n;i++) if(q1[i]==q) ok=0; if(ok) q1[n++]=q; } } }
}
static void gen_mixer(prng*G){ pi_of=malloc(sizeof(int)*N); sc_of=gvec(N); int *av=malloc(sizeof(int)*PADS);
  for(int lane=0;lane<128;lane++){ int n=0; for(int p=PRIV;p<MAXPAD;p++) if(p%128!=lane) av[n++]=p; if(n<NMB) DIE("too few candidates\n");
    int i=0; for(int pos=FB+lane;pos<N;pos+=128,i++){ int j=i+(int)prbelow(G,n-i); int t=av[i];av[i]=av[j];av[j]=t; pi_of[pos]=av[i]; sc_of[pos]=prgfnz(G); } }
  free(av); }
// force coordinate pos onto a pad of [lo,hi) (or the given pad if pad>=0), keeping the lane injective by a swap
static void force_coord(int pos,int lo,int hi,int pad,prng*G){ int lane=pos&127;
  if(pad<0){ if(pi_of[pos]>=lo&&pi_of[pos]<hi) return; for(;;){ pad=lo+(int)prbelow(G,hi-lo); if(pad%128==lane) continue; break; } }
  else if(pad%128==lane) DIE("force: pad %d in own lane\n",pad);
  for(int q=FB+lane;q<N;q+=128) if(q!=pos&&pi_of[q]==pad){ pi_of[q]=pi_of[pos]; break; }
  pi_of[pos]=pad; }
static void force_word(int k,int lp,int lo,int hi,prng*G){ // never steal a pad from a word already forced into [lo,hi): redraw
  for(int l=0;l<16;l++){ int pos=128*k+16*lp+l; int lane=pos&127; if(pi_of[pos]>=lo&&pi_of[pos]<hi) continue;
    for(;;){ int pad=lo+(int)prbelow(G,hi-lo); if(pad%128==lane) continue; force_coord(pos,lo,hi,pad,G); break; } } }
static int word_dead(int a,int R0){ for(int l=0;l<16;l++) if(pi_of[16*a+l]>=R0) return 0; return 1; }

int main(int argc,char**argv){
  basis_init(); { prng T={12345}; for(int i=0;i<2000;i++){ gf a=prgf(&T),b=prgf(&T); if(!giszero(gadd(gmul(a,b),gmul_bitserial(a,b)))) DIE("gf selftest\n"); }
    gf a=prgfnz(&T); if(!giszero(gadd(gmul(a,ginv(a)),gone()))) DIE("inv selftest\n"); }
  LOGN=13; DATA=3692; u64 seed=1; int mode0=0,mode1=0,ndead=0,dset=1024,collapse=0,full=-1,deadblock=-1,dw_k=-1,dw_l=-1,dw_all=0,datak=-1,datal=-1,rankU=0;
  for(int i=1;i<argc;i++){ char*s=argv[i];
    if(!strncmp(s,"logn=",5)) LOGN=atoi(s+5); else if(!strncmp(s,"data=",5)) DATA=atoi(s+5); else if(!strncmp(s,"seed=",5)) seed=strtoull(s+5,0,10);
    else if(!strncmp(s,"pos0=",5)) mode0=atoi(s+5); else if(!strncmp(s,"pos1=",5)) mode1=atoi(s+5); else if(!strncmp(s,"priv=",5)) PRIV=atoi(s+5);
    else if(!strncmp(s,"ndead=",6)) ndead=atoi(s+6); else if(!strncmp(s,"dset=",5)) dset=atoi(s+5); else if(!strncmp(s,"collapse=",9)) collapse=atoi(s+9);
    else if(!strncmp(s,"full=",5)) full=atoi(s+5); else if(!strncmp(s,"deadblock=",10)) deadblock=atoi(s+10);
    else if(!strncmp(s,"deadword=",9)){ sscanf(s+9,"%d,%d",&dw_k,&dw_l); } else if(!strncmp(s,"deadallin=",10)) dw_all=atoi(s+10)+1000000;
    else if(!strncmp(s,"dataword=",9)){ sscanf(s+9,"%d,%d",&datak,&datal); } else if(!strncmp(s,"ranku=",6)) rankU=atoi(s+6); else if(!strncmp(s,"maxpad=",7)) MAXPAD=atoi(s+7);
    else DIE("arg %s\n",s); }
  if(LOGN==13){ Q0=58;Q1=33; for(int f=0;f<7;f++) SMP[f]=5; ROWS0=1<<13; ROWS1=1<<13; }
  else if(LOGN==16){ Q0=38;Q1=28; int s[7]={6,6,6,5,5,5,5}; memcpy(SMP,s,sizeof s); ROWS0=1<<18; ROWS1=1<<17; }
  else if(LOGN==17){ Q0=38;Q1=28; int s[7]={6,6,6,6,6,5,5}; memcpy(SMP,s,sizeof s); ROWS0=1<<19; ROWS1=1<<18; }
  else DIE("logn\n");
  N=1<<LOGN; NA=N/16; NB=N/128; START=N-DATA; FB=START-START%128; KB=FB/128; NMB=NB-KB; if(FB<PADS) DIE("layout\n");
  if(full<0) full=(LOGN==13);
  prng G={seed};
  gen_positions(&G,mode0,mode1);
  for(int h=0;h<2;h++){ hz[h]=prgf(&G); pinz[h]=prgf(&G); } for(int f=0;f<7;f++){ for(int i=0;i<8;i++) pts[f][i]=prgf(&G); xf[f]=prgfnz(&G); }
  gen_mixer(&G);
  // forcing
  if(dw_k>=0) force_word(dw_k,dw_l,0,dset,&G);
  if(dw_all>=1000000){ int k=dw_all-1000000; for(int lp=1;lp<8;lp++) force_word(k,lp,0,dset,&G); }
  if(deadblock>=0) for(int lp=0;lp<8;lp++) force_word(deadblock,lp,0,dset,&G);
  for(int i=0;i<ndead;i++){ int k=KB+(int)prbelow(&G,NMB), lp=(int)prbelow(&G,8); force_word(k,lp,0,dset,&G); }
  if(collapse>0){ // blocks KB..KB+collapse-1 onto collapse+1 pads with pairwise distinct residues mod 128
    int base=PRIV>dset?PRIV:dset; if(base+collapse+1>PADS||collapse+1>128) DIE("collapse\n"); int *pad=malloc(sizeof(int)*(collapse+1)); for(int i=0;i<=collapse;i++) pad[i]=base+i;
    for(int lane=0;lane<128;lane++){ // first release the lane: move every position of the lane off these pads is not needed: assign and swap
      for(int i=0;i<collapse;i++){ int pos=128*(KB+i)+lane; int t=pad[i]; if(t%128==lane) t=pad[collapse]; force_coord(pos,0,0,t,&G); } } free(pad); }
  // checks on pi
  int ndeadw=0; for(int a=FB/16;a<NA;a++) ndeadw+=word_dead(a,dset);
  for(int lane=0;lane<128;lane++){ char *used=calloc(PADS,1); for(int pos=FB+lane;pos<N;pos+=128){ int p=pi_of[pos]; if(p<PRIV||p>=PADS||p%128==lane||used[p]) DIE("mixer rule violated at %d\n",pos); used[p]=1; } free(used); }
  build_rows();
  int ncol=PADS+(full?DATA:0); gf **M=malloc(sizeof(gf*)*NR); for(int i=0;i<NR;i++) M[i]=gvec(ncol);
  for(int i=0;i<NR;i++){ for(int p=0;p<PADS;p++) M[i][p]=rowat(&R[i],p);
    for(int pos=FB;pos<N;pos++){ gf w=rowat(&R[i],pos); if(giszero(w)) continue; int p=pi_of[pos]; M[i][p]=gadd(M[i][p],gmul(sc_of[pos],w)); }
    if(full) for(int d=0;d<DATA;d++){ int pos=START+d; if(datak>=0 && (pos>>4)!=8*datak+datal) continue; M[i][PADS+d]=rowat(&R[i],pos); } }
  // rank(nc G): eliminate the pad columns first; the rank on M is the total rank
  gf **Mg=malloc(sizeof(gf*)*NR); for(int i=0;i<NR;i++){ Mg[i]=gvec(PADS); memcpy(Mg[i],M[i],(size_t)PADS*16); }
  int rg=rank_elim(Mg,NR,PADS); int rm=full?rank_elim(M,NR,ncol):-1;
  int ru=-1;
  if(rankU){ int nu=PADS+(N-FB); gf **MU=malloc(sizeof(gf*)*NR); for(int i=0;i<NR;i++){ MU[i]=gvec(nu); for(int p=0;p<PADS;p++) MU[i][p]=rowat(&R[i],p); for(int pos=FB;pos<N;pos++) MU[i][PADS+pos-FB]=rowat(&R[i],pos); } ru=rank_elim(MU,NR,nu); }
  int Z=KB-24; int ident=Q1+SMP[6]+Z;
  printf("logn=%d data=%d seed=%llu pos0=%d pos1=%d priv=%d maxpad=%d dset=%d | kb=%d mixedblocks=%d rows=%d structural_identities=%d (rows-ident=%d) | deadwords(wrt [0,%d))=%d | rank(ncG)=%d rank_M(nc)=%d rank_U(nc)=%d LEAK=%d\n",
    LOGN,DATA,(unsigned long long)seed,mode0,mode1,PRIV,MAXPAD,dset,KB,NMB,NR,ident,NR-ident,dset,ndeadw,rg,rm,ru,full?rm-rg:-1);
  return 0; }
