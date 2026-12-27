// geo.c: own exact model of the BEEP opening view for all pinned geometries at PAD_WORDS = 3072.
// Synthetic public data (ideal-law mixer, uniform challenges, uniform distinct positions) or a real-prover dump (x4 format).
// Checks, per transcript: rank(V G) against n - k*; the design of rs-geoms.md (reserve, column basis K1, matching, Sigma);
// rank(T restricted to Sigma), rank(T G).  Shares no code with earlier models.
#include <stdio.h>
#include <stdlib.h>
#include "gf.h"
#define PADS 3072
#define MAXS 8
typedef unsigned long long u64;
static u64 rs_[4];
static u64 splitmix(u64 *x){u64 z=(*x+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static inline u64 rotl(u64 x,int k){return (x<<k)|(x>>(64-k));}
static u64 rnd(void){u64 r=rotl(rs_[1]*5,7)*9,t=rs_[1]<<17;rs_[2]^=rs_[0];rs_[3]^=rs_[1];rs_[1]^=rs_[2];rs_[0]^=rs_[3];rs_[2]^=t;rs_[3]=rotl(rs_[3],45);return r;}
static void seedrng(u64 s){for(int i=0;i<4;i++)rs_[i]=splitmix(&s);}
static u64 rndbelow(u64 n){u64 lim=(~0ULL)-((~0ULL)%n);u64 r;do r=rnd();while(r>=lim);return r%n;}
static F rndf(void){return _mm_set_epi64x((long long)rnd(),(long long)rnd());}
static F rndnz(void){F f;do f=rndf();while(fis0(f));return f;}

// ---------------- geometry
static int n_log,N,A,start,first_block,kb,NB,Bm,Q0,Q1,P0,P1,smp[7],nrows,kstar,nu,nu7,NU;
static F norm_[20],ninv_[20];
static void basis_init(void){for(int i=0;i<n_log;i++){F v=fbits(1ULL<<i);for(int j=0;j<i;j++)v=fmul(v,fadd(v,norm_[j]));norm_[i]=v;ninv_[i]=finv(v);}}
static void svals(F z,F*S){F v=z;for(int i=0;i<n_log;i++){S[i]=fmul(v,ninv_[i]);v=fmul(v,fadd(v,norm_[i]));}}
static F xval(const F*S,unsigned idx){F r=fone();for(int b=0;idx;b++,idx>>=1)if(idx&1)r=fmul(r,S[b]);return r;}
// table X_{i<<sh}(z), i<cnt
static void xtab(const F*S,int sh,int cnt,F*out){out[0]=fone();int len=1;for(int b=0;len<cnt;b++){for(int j=0;j<len&&len+j<cnt;j++)out[len+j]=fmul(out[j],S[b+sh]);len*=2;}}

// ---------------- public datum
static int *pi_;      // pad of mixed coordinate (index j-first_block)
static F *sc_;        // scale
static F zh[2],g0[3],pts[7][MAXS],xf[7],gam[7][MAXS+1],pin1[2],*gq;
static int *pos0,*pos1;
static F *qv; static int have_q=0;
static F eps[7][2],e0[16],e1[8];

// ---------------- rows
typedef struct{int kind;F L[16],Lp[8];F*bk;int k0;F*dense;} Row; // kind 0 tensor, 1 final word, 2 dense(coef)
static Row *rows; static int nr=0; static int *is_coef;
static Row *Orow; // 13
static inline int uidx(int j){return j<PADS?j:PADS+(j-first_block);}
static F *newbk(const F*S,int sh){F*b=malloc(sizeof(F)*NB);xtab(S,sh,NB,b);return b;}
static F eqf(int f,int j){F r=fone();for(int g=0;g<f;g++)r=fmul(r,eps[g][(j>>g)&1]);return r;}
static F eqp(int g,int j){F r=fone();for(int h=0;h<g;h++)r=fmul(r,eps[4+h][(j>>h)&1]);return r;}
static F fpow(F z,int e){F r=fone();for(int i=0;i<e;i++)r=fmul(r,z);return r;}
static Row *addrow(void){Row*r=&rows[nr++];memset(r,0,sizeof *r);return r;}

static void build_rows(void){
  F S[20];
  rows=calloc(nrows+4,sizeof(Row));is_coef=calloc(nrows+4,sizeof(int));Orow=calloc(13,sizeof(Row));int no=0;
  for(int g=0;g<7;g++){eps[g][0]=fadd(fone(),xf[g]);eps[g][1]=xf[g];}
  for(int l=0;l<16;l++)e0[l]=eqf(4,l);
  for(int l=0;l<8;l++)e1[l]=eqp(3,l);
  // weights recursion (coefficient rows)
  F *w=malloc(sizeof(F)*N),*dv=malloc(sizeof(F)*N),*tab=malloc(sizeof(F)*N);
  for(int j=0;j<N;j++)w[j]=fz();
  if(have_q){ for(int i=0;i<A;i++)w[start+i]=fmul(g0[0],qv[i]);
    for(int pos=start;pos<N;pos++){int u=pos-first_block;w[pi_[u]]=fadd(w[pi_[u]],fmul(g0[0],fmul(sc_[u],qv[pos-start])));} }
  // header
  for(int p=0;p<2;p++){F z=zh[p],zeta=z;for(int i=0;i<4;i++)zeta=fsq(zeta);svals(zeta,S);
    Row*r=addrow();for(int l=0;l<16;l++)r->L[l]=fpow(z,l);for(int l=0;l<8;l++)r->Lp[l]=xval(S,l);r->bk=newbk(S,3);
    Row*o=&Orow[no++];*o=*r;for(int l=0;l<16;l++)o->L[l]=(l&1)?fpow(z,l-1):fz();
    xtab(S,0,N>>4,tab);for(int i=0;i<(N>>4);i++)for(int j=0;j<16;j++)w[16*i+j]=fadd(w[16*i+j],fmul(g0[1+p],fmul(tab[i],r->L[j])));
  }
  for(int f=0;f<7;f++){
    int len=N>>f,half=len/2;
    // DEEP rows
    for(int i=0;i<smp[f];i++){F z=pts[f][i];
      for(int b=0;b<2;b++){Row*r=addrow();
        if(f==0){F zeta=z;for(int t=0;t<3;t++)zeta=fsq(zeta);svals(zeta,S);
          for(int l=0;l<16;l++)r->L[l]=((l&1)==b)?fpow(z,l>>1):fz();for(int l=0;l<8;l++)r->Lp[l]=xval(S,l);r->bk=newbk(S,3);
        }else if(f<4){svals(z,S);
          for(int l=0;l<16;l++)r->L[l]=(((l>>f)&1)==b)?fmul(eqf(f,l&((1<<f)-1)),xval(S,l>>(f+1))):fz();
          for(int l=0;l<8;l++)r->Lp[l]=xval(S,l<<(3-f));r->bk=newbk(S,6-f);
        }else{int g=f-4;svals(z,S);
          for(int l=0;l<16;l++)r->L[l]=e0[l];
          for(int l=0;l<8;l++)r->Lp[l]=(((l>>g)&1)==b)?fmul(eqp(g,l&((1<<g)-1)),xval(S,l>>(g+1))):fz();
          r->bk=newbk(S,2-g);
        }
      }
      // chosen sources: first two points of folds 0..3, first three of fold 4
      if((f<4&&i<2)||(f==4&&i<3)){Row*o=&Orow[no++];Row*r=&rows[nr-1];*o=*r;int L=f+1;
        if(f==0){for(int l=0;l<16;l++)o->L[l]=((l>>1)&1)?fmul(eps[0][l&1],fpow(z,(l>>1)-1)):fz();}
        else if(f<3){svals(z,S);for(int l=0;l<16;l++)o->L[l]=((l>>L)&1)?fmul(eqf(L,l&((1<<L)-1)),xval(S,(l>>L)-1)):fz();}
        else if(f==3){svals(z,S);for(int l=0;l<16;l++)o->L[l]=e0[l];for(int l=0;l<8;l++)o->Lp[l]=(l&1)?xval(S,l-1):fz();}
        else{svals(z,S);for(int l=0;l<8;l++)o->Lp[l]=((l>>1)&1)?fmul(eps[4][l&1],xval(S,(l>>1)-1)):fz();}
      }
    }
    // coefficient rows from w_f
    for(int c=0;c<2;c++){Row*r=addrow();r->kind=2;is_coef[nr-1]=1;r->dense=malloc(sizeof(F)*NU);
      F eq[128];for(int j=0;j<(1<<f);j++)eq[j]=eqf(f,j);
      for(int J=0;J<N;J++){if(J>=PADS&&J<first_block)continue;int i=J>>f,j=J&((1<<f)-1);F v;
        if(c==0)v=(i&1)?fz():w[i];else v=fadd(w[i],w[i^1]);
        r->dense[uidx(J)]=fmul(eq[j],v);}
    }
    // bind and batch
    F x=xf[f];for(int i=0;i<half;i++)w[i]=fadd(w[2*i],fmul(x,fadd(w[2*i],w[2*i+1])));
    for(int i=0;i<half;i++)w[i]=fmul(gam[f][0],w[i]);
    for(int p=0;p<smp[f];p++){F z=pts[f][p];
      if(f==0){F zeta=z;for(int t=0;t<3;t++)zeta=fsq(zeta);svals(zeta,S);xtab(S,0,half>>3,tab);F pw[8];for(int c=0;c<8;c++)pw[c]=fpow(z,c);
        for(int a=0;a<(half>>3);a++)for(int c=0;c<8;c++)dv[8*a+c]=fmul(tab[a],pw[c]);}
      else{svals(z,S);xtab(S,0,half,dv);}
      for(int i=0;i<half;i++)w[i]=fadd(w[i],fmul(gam[f][1+p],dv[i]));}
    if(f==3){
      // level-1 pins, opened level-0 rows
      for(int p=0;p<2;p++){svals(pin1[p],S);Row*r=addrow();for(int l=0;l<16;l++)r->L[l]=e0[l];for(int l=0;l<8;l++)r->Lp[l]=xval(S,l);r->bk=newbk(S,3);}
      for(int i=0;i<half;i++)w[i]=fmul(gq[0],w[i]);
      for(int p=0;p<2;p++){svals(pin1[p],S);xtab(S,0,half,dv);for(int i=0;i<half;i++)w[i]=fadd(w[i],fmul(gq[1+p],dv[i]));}
      for(int p=0;p<Q0;p++){svals(fbits(pos0[p]),S);xtab(S,0,half,dv);for(int i=0;i<half;i++)w[i]=fadd(w[i],fmul(gq[3+p],dv[i]));
        F Lp[8];for(int l=0;l<8;l++)Lp[l]=xval(S,l);F*bk=newbk(S,3);
        for(int l0=0;l0<16;l0++){Row*r=addrow();r->L[l0]=fone();memcpy(r->Lp,Lp,sizeof Lp);r->bk=bk;}}
    }
  }
  for(int k=0;k<NB;k++){Row*r=addrow();r->kind=1;r->k0=k;memcpy(r->L,e0,sizeof e0);memcpy(r->Lp,e1,sizeof e1);}
  for(int q=0;q<Q1;q++){svals(fbits(pos1[q]),S);F*bk=newbk(S,0);
    for(int l0=0;l0<8;l0++){Row*r=addrow();memcpy(r->L,e0,sizeof e0);r->Lp[l0]=fone();r->bk=bk;}}
  if(nr!=nrows||no!=13){fprintf(stderr,"row count %d (want %d), O %d\n",nr,nrows,no);exit(1);}
  free(w);free(dv);free(tab);
}
static inline int in_U_block(int k){return k<24||k>=kb;}
// value of a row at coordinate j=128k+16l'+l
static void row_lane_table(const Row*r,F*LL){for(int lp=0;lp<8;lp++)for(int l=0;l<16;l++)LL[16*lp+l]=fmul(r->Lp[lp],r->L[l]);}
// out_vg (PADS) = row*G ; out_sig = row at sigma coords
static void row_apply(const Row*r,F*vg,const int*sig,int nsig,F*sg){
  if(r->kind==2){ if(vg){for(int j=0;j<PADS;j++)vg[j]=r->dense[j];for(int u=0;u<N-first_block;u++)vg[pi_[u]]=fadd(vg[pi_[u]],fmul(sc_[u],r->dense[PADS+u]));}
    if(sg)for(int i=0;i<nsig;i++)sg[i]=r->dense[uidx(sig[i])];return;}
  F LL[128];row_lane_table(r,LL);
  if(vg){for(int j=0;j<PADS;j++)vg[j]=fz();
    if(r->kind==1){int k=r->k0;if(k<24)for(int c=0;c<128;c++)vg[128*k+c]=LL[c];else if(k>=kb)for(int c=0;c<128;c++){int u=128*k+c-first_block;vg[pi_[u]]=fadd(vg[pi_[u]],fmul(sc_[u],LL[c]));}}
    else{for(int k=0;k<24;k++){F b=r->bk[k];if(fis0(b))continue;for(int c=0;c<128;c++)vg[128*k+c]=fmul(b,LL[c]);}
      for(int k=kb;k<NB;k++){F b=r->bk[k];if(fis0(b))continue;for(int c=0;c<128;c++){if(fis0(LL[c]))continue;int u=128*k+c-first_block;vg[pi_[u]]=fadd(vg[pi_[u]],fmul(sc_[u],fmul(b,LL[c])));}}}}
  if(sg)for(int i=0;i<nsig;i++){int j=sig[i],k=j>>7,c=j&127;sg[i]=(r->kind==1)?((k==r->k0)?LL[c]:fz()):fmul(r->bk[k],LL[c]);}
}
// rank by elimination (destroys M: rows x cols)
static int rank_elim(F*M,int R,int C){int r=0;
  for(int c=0;c<C&&r<R;c++){int p=-1;for(int i=r;i<R;i++)if(!fis0(M[(size_t)i*C+c])){p=i;break;}
    if(p<0)continue;
    if(p!=r)for(int j=c;j<C;j++){F t=M[(size_t)p*C+j];M[(size_t)p*C+j]=M[(size_t)r*C+j];M[(size_t)r*C+j]=t;}
    F inv=finv(M[(size_t)r*C+c]);
    for(int i=r+1;i<R;i++){F f=M[(size_t)i*C+c];if(fis0(f))continue;f=fmul(f,inv);F*a=&M[(size_t)i*C],*b=&M[(size_t)r*C];
      for(int j=c;j<C;j++)a[j]=fadd(a[j],fmul(f,b[j]));}
    r++;}
  return r;}

// ---------------- matching
static int nL,nR_;static int **adj,*deg,**adjc;static int *mr,*ml,*mlc,*seen;
static int try_aug(int u,int stamp){for(int e=0;e<deg[u];e++){int v=adj[u][e];if(seen[v]==stamp)continue;seen[v]=stamp;
    if(mr[v]<0||try_aug(mr[v],stamp)){mr[v]=u;ml[u]=v;mlc[u]=adjc[u][e];return 1;}}return 0;}

static int arg_i(int argc,char**argv,const char*k,int d){size_t L=strlen(k);for(int i=1;i<argc;i++)if(!strncmp(argv[i],k,L)&&argv[i][L]=='=')return atoi(argv[i]+L+1);return d;}
static const char*arg_s(int argc,char**argv,const char*k,const char*d){size_t L=strlen(k);for(int i=1;i<argc;i++)if(!strncmp(argv[i],k,L)&&argv[i][L]=='=')return argv[i]+L+1;return d;}
static u64 rd_u(FILE*f){u64 x;if(fread(&x,8,1,f)!=1){fprintf(stderr,"short read\n");exit(1);}return x;}
static F rd_f(FILE*f){u64 x[2];if(fread(x,8,2,f)!=2){fprintf(stderr,"short read\n");exit(1);}return _mm_set_epi64x((long long)x[1],(long long)x[0]);}

int main(int argc,char**argv){
  // self test
  {seedrng(12345);int bad=0;for(int i=0;i<3000;i++){F a=rndf(),b=rndf();if(!feq(fmul(a,b),fmul_ref(a,b)))bad++;}
   F a=rndnz();if(!feq(fmul(a,finv(a)),fone()))bad++;
   F x=fbits(2),p=fone();for(int i=0;i<128;i++)p=fmul(p,x);if(!feq(p,fbits(0x87)))bad++;
   if(bad){fprintf(stderr,"gf self test FAILED\n");return 1;}}
  const char*dump=arg_s(argc,argv,"dump",NULL);
  n_log=arg_i(argc,argv,"n",16);A=arg_i(argc,argv,"data",30916);
  int seed0=arg_i(argc,argv,"seed",1),trials=arg_i(argc,argv,"trials",1),rule=arg_i(argc,argv,"rule",0);
  int posfam=arg_i(argc,argv,"pos",0),dead=arg_i(argc,argv,"dead",0),doTG=arg_i(argc,argv,"tg",1),qrand=arg_i(argc,argv,"q",0),fullres=arg_i(argc,argv,"fullres",0);
  FILE*df=NULL;F*dmat=NULL;int dn=0;
  if(dump){df=fopen(dump,"rb");if(!df){perror(dump);return 1;}char mg[8];if(fread(mg,1,8,df)!=8)return 1;
    u64 h[13];for(int i=0;i<13;i++)h[i]=rd_u(df);n_log=h[0];A=h[3];
    if(h[4]!=PADS||h[1]!=4||h[2]!=3){fprintf(stderr,"unexpected dump header\n");return 1;}
    int nf=h[12];if(nf!=7)return 1;for(int i=0;i<7;i++)smp[i]=rd_u(df);P0=h[8];P1=h[9];trials=1;}
  N=1<<n_log;NB=N>>7;start=N-A;first_block=start-start%128;kb=first_block>>7;Bm=NB-kb;NU=PADS+N-first_block;
  if(!dump){if(n_log==13){Q0=58;Q1=33;P0=1<<13;P1=1<<13;for(int i=0;i<7;i++)smp[i]=5;}
    else if(n_log==16){Q0=38;Q1=28;P0=1<<18;P1=1<<17;int s[7]={6,6,6,5,5,5,5};memcpy(smp,s,sizeof s);}
    else if(n_log==17){Q0=38;Q1=28;P0=1<<19;P1=1<<18;int s[7]={6,6,6,6,6,5,5};memcpy(smp,s,sizeof s);}
    else return 1;}
  basis_init();
  pi_=malloc(sizeof(int)*(N-first_block));sc_=malloc(sizeof(F)*(N-first_block));
  for(int tr=0;tr<trials;tr++){
    int seed=seed0+tr;seedrng(0xabcdef0000ULL+seed);
    if(dump){u64 ml_=rd_u(df);if((int)ml_!=N-first_block){fprintf(stderr,"mixer len\n");return 1;}
      for(u64 i=0;i<ml_;i++){u64 pos=rd_u(df),pad=rd_u(df);F s=rd_f(df);pi_[pos-first_block]=pad;sc_[pos-first_block]=s;}
      qv=malloc(sizeof(F)*A);for(int i=0;i<A;i++)qv[i]=rd_f(df);have_q=1;
      int nc_=rd_u(df);F*ch=malloc(sizeof(F)*nc_);for(int i=0;i<nc_;i++)ch[i]=rd_f(df);
      Q0=rd_u(df);pos0=malloc(sizeof(int)*Q0);for(int i=0;i<Q0;i++)pos0[i]=rd_u(df);
      Q1=rd_u(df);pos1=malloc(sizeof(int)*Q1);for(int i=0;i<Q1;i++)pos1[i]=rd_u(df);
      gq=malloc(sizeof(F)*(3+Q0));int c=0;zh[0]=ch[c++];zh[1]=ch[c++];for(int i=0;i<3;i++)g0[i]=ch[c++];
      for(int f=0;f<7;f++){for(int i=0;i<smp[f];i++)pts[f][i]=ch[c++];xf[f]=ch[c++];for(int i=0;i<=smp[f];i++)gam[f][i]=ch[c++];
        if(f==3){pin1[0]=ch[c++];pin1[1]=ch[c++];for(int i=0;i<3+Q0;i++)gq[i]=ch[c++];}}
      if(c!=nc_){fprintf(stderr,"challenge count %d vs %d\n",c,nc_);return 1;}
      dn=rd_u(df);rd_u(df);dmat=malloc(sizeof(F)*(size_t)dn*PADS);for(size_t i=0;i<(size_t)dn*PADS;i++)dmat[i]=rd_f(df);
    }
    int ns1=2+smp[0]+smp[1]+smp[2]+smp[3];nu=Q0+ns1;nu7=nu-smp[3];
    nrows=2;for(int f=0;f<7;f++)nrows+=2*smp[f]+2;nrows+=2+16*Q0+NB+8*Q1;
    kstar=Q1+smp[6]+(kb-24)+1;
    // reserve
    char *inR0=calloc(PADS,1);int nres=0;
    for(int a=0;a<nu;a++)for(int l=0;l<16;l++)if(fullres||l==0||l>=8||a<nu7){inR0[16*a+l]=1;nres++;}
    if(!dump){
      // mixer: ideal law (uniform injection per final lane); rule=1: candidates exclude the reserve
      int *av=malloc(sizeof(int)*PADS);
      for(int lam=0;lam<128;lam++){int na=0;for(int p=0;p<PADS;p++)if(p%128!=lam&&!(rule&&inR0[p]))av[na++]=p;
        for(int i=0;i<Bm;i++){int j=i+(int)rndbelow(na-i);int t=av[i];av[i]=av[j];av[j]=t;int u=128*i+lam;pi_[u]=av[i];sc_[u]=rndnz();}}
      free(av);
      zh[0]=rndf();zh[1]=rndf();for(int i=0;i<3;i++)g0[i]=rndf();
      for(int f=0;f<7;f++){for(int i=0;i<smp[f];i++)pts[f][i]=rndf();xf[f]=rndnz();for(int i=0;i<=smp[f];i++)gam[f][i]=rndf();}
      pin1[0]=rndf();pin1[1]=rndf();gq=malloc(sizeof(F)*(3+Q0));for(int i=0;i<3+Q0;i++)gq[i]=rndf();
      pos0=malloc(sizeof(int)*Q0);pos1=malloc(sizeof(int)*Q1);
      for(int lev=0;lev<2;lev++){int Q=lev?Q1:Q0,P=lev?P1:P0,*ps=lev?pos1:pos0;int c=0;
        while(c<Q){int p;
          if(posfam==1)p=c;                               // lowest positions
          else if(posfam==2)p=(c<Q/2)?c:(int)rndbelow(P);  // half lowest
          else if(posfam==3)p=(int)rndbelow(lev?256:2048); // low
          else if(posfam==4){static int base[2];if(c==0)base[lev]=(int)rndbelow(P/64)*64;p=base[lev]+c;if(p>=P)p-=P;} // one cluster
          else if(posfam==5){p=lev?c:8*c;}                // related p = 8 q
          else p=(int)rndbelow(P);
          int dup=0;for(int i=0;i<c;i++)if(ps[i]==p)dup=1;if(!dup)ps[c++]=p;}
        for(int i=0;i<Q;i++)for(int j=i+1;j<Q;j++)if(ps[j]<ps[i]){int t=ps[i];ps[i]=ps[j];ps[j]=t;}}
      if(qrand){qv=malloc(sizeof(F)*A);for(int i=0;i<A;i++)qv[i]=rndf();have_q=1;}
    }
    // ---- design objects
    F S[20];
    // (A), (A7)
    int rA,rA7;{F*M=malloc(sizeof(F)*nu*nu);int c=0;F*M7=malloc(sizeof(F)*nu*nu);int c7=0;
      #define SLICE(zeta,sh,is3) {svals(zeta,S);for(int a=0;a<nu;a++){F v=xval(S,(unsigned)a<<(sh));M[c*nu+a]=v;if(!(is3)&&a<nu7)M7[c7*nu7+a]=v;}c++;if(!(is3))c7++;}
      for(int p=0;p<Q0;p++)SLICE(fbits(pos0[p]),0,0)
      for(int p=0;p<2;p++){F z=zh[p];for(int i=0;i<4;i++)z=fsq(z);SLICE(z,0,0)}
      for(int i=0;i<smp[0];i++){F z=pts[0][i];for(int t=0;t<3;t++)z=fsq(z);SLICE(z,0,0)}
      for(int i=0;i<smp[1];i++)SLICE(pts[1][i],2,0)
      for(int i=0;i<smp[2];i++)SLICE(pts[2][i],1,0)
      for(int i=0;i<smp[3];i++)SLICE(pts[3][i],0,1)
      rA=rank_elim(M,nu,nu);rA7=rank_elim(M7,nu7,nu7);free(M);free(M7);}
    // D1 block slices on K_U
    int nsl=ns1+2+smp[4]+smp[5]+smp[6]+Q0+Q1;F*D1=malloc(sizeof(F)*nsl*NB);{int c=0;
      #define BS(zeta,sh) {svals(zeta,S);xtab(S,sh,NB,&D1[c*NB]);c++;}
      for(int p=0;p<2;p++){F z=zh[p];for(int i=0;i<4;i++)z=fsq(z);BS(z,3)}
      for(int i=0;i<smp[0];i++){F z=pts[0][i];for(int t=0;t<3;t++)z=fsq(z);BS(z,3)}
      for(int i=0;i<smp[1];i++)BS(pts[1][i],5)
      for(int i=0;i<smp[2];i++)BS(pts[2][i],4)
      for(int i=0;i<smp[3];i++)BS(pts[3][i],3)
      for(int p=0;p<2;p++)BS(pin1[p],3)
      for(int i=0;i<smp[4];i++)BS(pts[4][i],2)
      for(int i=0;i<smp[5];i++)BS(pts[5][i],1)
      for(int i=0;i<smp[6];i++)BS(pts[6][i],0)
      for(int p=0;p<Q0;p++)BS(fbits(pos0[p]),3)
      for(int q=0;q<Q1;q++)BS(fbits(pos1[q]),0)
      if(c!=nsl)return 2;}
    {int ptau=arg_i(argc,argv,"poscert",0);if(ptau>0){ // certificate d_pos > ptau: remove any ptau of pg groups of mixed blocks
      int pg=arg_i(argc,argv,"pg",11),nP=Q0+Q1,nKU=24+Bm;F*Pm=malloc(sizeof(F)*nP*nKU),*W=malloc(sizeof(F)*nP*nKU);
      for(int r=0;r<nP;r++){int c=0;for(int k=0;k<NB;k++)if(in_U_block(k))Pm[r*nKU+c++]=D1[(nsl-nP+r)*NB+k];}
      memcpy(W,Pm,sizeof(F)*nP*nKU);int rfull=rank_elim(W,nP,nKU);int combos=0,fails=0;
      for(int mask=0;mask<(1<<pg);mask++){if(__builtin_popcount(mask)!=ptau)continue;combos++;int nc2=0;
        for(int c=0;c<nKU;c++){int keep=1;if(c>=24){int g=(int)((long)(c-24)*pg/Bm);if((mask>>g)&1)keep=0;}
          if(keep){for(int r=0;r<nP;r++)W[r*nKU+nc2]=Pm[r*nKU+c];nc2++;}}
        // compact to nP x nc2
        F*W2=malloc(sizeof(F)*nP*nc2);for(int r=0;r<nP;r++)memcpy(&W2[r*nc2],&W[r*nKU],sizeof(F)*nc2);
        if(rank_elim(W2,nP,nc2)!=rfull)fails++;free(W2);}
      printf("POSCERT n=%d data=%d seed=%d pos=%d | rank(P on K_U)=%d groups=%d removed=%d combos=%d fails=%d => %s\n",n_log,A,seed,posfam,rfull,pg,ptau,combos,fails,fails?"NOT certified":"d_pos certified > removed");
      free(Pm);free(W);if(arg_i(argc,argv,"posonly",0)){free(D1);free(inR0);continue;}}}
    // forced dead words are applied after the first basis choice (see loop)
    char *bex=calloc(NB,1);int nbex=0;int *kmix=malloc(sizeof(int)*NB),nk=0,rD1=0,rPad=0;
    int *sig=malloc(sizeof(int)*PADS),nsig=0;int deficiency=-1,iter=0,deadapplied=0,ndeadw=0;
    // count dead words overall (all 16 coordinates in the reserve)
    for(int k=kb;k<NB;k++)for(int lp=0;lp<8;lp++){int alive=0;for(int l=0;l<16;l++)if(!inR0[pi_[128*k+16*lp+l-first_block]])alive++;if(!alive)ndeadw++;}
    for(;;iter++){
      // greedy column basis: pad blocks, then mixed blocks in increasing order skipping bex
      {F*E=malloc(sizeof(F)*nsl*(nsl+1));int *pv=malloc(sizeof(int)*nsl);int nb=0;F*col=malloc(sizeof(F)*nsl);nk=0;rPad=0;
        for(int k=0;k<NB;k++){if(!in_U_block(k)||bex[k])continue;
          for(int s=0;s<nsl;s++)col[s]=D1[s*NB+k];
          for(int b=0;b<nb;b++){F f=col[pv[b]];if(fis0(f))continue;for(int s=0;s<nsl;s++)col[s]=fadd(col[s],fmul(f,E[b*nsl+s]));}
          int p=-1;for(int s=0;s<nsl;s++)if(!fis0(col[s])){p=s;break;}
          if(p<0)continue;F inv=finv(col[p]);for(int s=0;s<nsl;s++)E[nb*nsl+s]=fmul(inv,col[s]);pv[nb++]=p;
          if(k<24)rPad++;else kmix[nk++]=k;}
        rD1=nb;free(E);free(pv);free(col);}
      if(dead&&!deadapplied){deadapplied=1; // reroute all 16 coordinates of `dead` random words of K_mix into the reserve
        for(int d=0;d<dead&&nk>0;d++){int k=kmix[rndbelow(nk)],lp=(int)rndbelow(8);
          for(int l=0;l<16;l++){int lam=16*lp+l,u=128*k+lam-first_block;
            for(;;){int cand=(int)rndbelow(PADS);if(!inR0[cand]||cand%128==lam)continue;int used=0;for(int i=0;i<Bm;i++)if(pi_[128*i+lam]==cand)used=1;if(used)continue;pi_[u]=cand;break;}}}
        ndeadw=0;for(int k=kb;k<NB;k++)for(int lp=0;lp<8;lp++){int alive=0;for(int l=0;l<16;l++)if(!inR0[pi_[128*k+16*lp+l-first_block]])alive++;if(!alive)ndeadw++;}
      }
      // matching graph
      char *isk=calloc(NB,1);for(int i=0;i<nk;i++)isk[kmix[i]]=1;
      nL=(192-nu)+8*nk+(Bm-nk);adj=malloc(sizeof(int*)*nL);adjc=malloc(sizeof(int*)*nL);deg=calloc(nL,sizeof(int));int *lblock=malloc(sizeof(int)*nL),*lkind=malloc(sizeof(int)*nL);int u=0;
      for(int a=nu;a<192;a++){adj[u]=malloc(sizeof(int)*16);adjc[u]=malloc(sizeof(int)*16);for(int l=0;l<16;l++){adj[u][deg[u]]=16*a+l;adjc[u][deg[u]++]=16*a+l;}lkind[u]=0;lblock[u]=a>>3;u++;}
      for(int i=0;i<nk;i++)for(int lp=0;lp<8;lp++){int k=kmix[i];adj[u]=malloc(sizeof(int)*16);adjc[u]=malloc(sizeof(int)*16);
        for(int l=0;l<16;l++){int j=128*k+16*lp+l,p=pi_[j-first_block];if(!inR0[p]){adj[u][deg[u]]=p;adjc[u][deg[u]++]=j;}}lkind[u]=1;lblock[u]=k;u++;}
      for(int k=kb;k<NB;k++){if(isk[k])continue;adj[u]=malloc(sizeof(int)*128);adjc[u]=malloc(sizeof(int)*128);
        for(int c=0;c<128;c++){int j=128*k+c,p=pi_[j-first_block];if(!inR0[p]){adj[u][deg[u]]=p;adjc[u][deg[u]++]=j;}}lkind[u]=2;lblock[u]=k;u++;}
      if(u!=nL)return 3;
      mr=malloc(sizeof(int)*PADS);ml=malloc(sizeof(int)*nL);mlc=malloc(sizeof(int)*nL);seen=calloc(PADS,sizeof(int));
      for(int p=0;p<PADS;p++)mr[p]=-1;for(int i=0;i<nL;i++)ml[i]=-1;
      int matched=0,stamp=0;
      // pad words first, then block vertices, then words (any maximum matching will do)
      for(int i=0;i<nL;i++){stamp++;if(try_aug(i,stamp))matched++;}
      deficiency=nL-matched;int newex=0,badother=0;
      for(int i=0;i<nL;i++)if(ml[i]<0){if(lkind[i]==1){if(!bex[lblock[i]]){bex[lblock[i]]=1;nbex++;newex++;}}else badother++;}
      nsig=0;for(int p=0;p<PADS;p++)if(inR0[p])sig[nsig++]=p;for(int i=0;i<nL;i++)if(ml[i]>=0)sig[nsig++]=mlc[i];
      for(int i=0;i<nL;i++){free(adj[i]);free(adjc[i]);}free(adj);free(adjc);free(deg);free(lblock);free(lkind);free(mr);free(ml);free(mlc);free(seen);free(isk);
      if(deficiency==0||newex==0||iter>20){if(badother)printf("WARNING: %d unmatched pad-word/block vertices\n",badother);break;}
    }
    // partial transversal check
    {char*cl=calloc(PADS,1);int ok=1;for(int i=0;i<nsig;i++){int j=sig[i],c=j<PADS?j:pi_[j-first_block];if(cl[c])ok=0;cl[c]=1;}free(cl);if(!ok){printf("SIGMA NOT A TRANSVERSAL\n");}}
    // ---- rows, V G, T on Sigma
    build_rows();
    F*VG=malloc(sizeof(F)*(size_t)nrows*PADS);F*TS=malloc(sizeof(F)*(size_t)(nrows-1)*nsig);F*TG=doTG?malloc(sizeof(F)*(size_t)(nrows-1)*PADS):NULL;
    int t=0;for(int r=0;r<nrows;r++){
      if(is_coef[r]){row_apply(&rows[r],&VG[(size_t)r*PADS],NULL,0,NULL);}
      else{row_apply(&rows[r],&VG[(size_t)r*PADS],sig,nsig,&TS[(size_t)t*nsig]);if(TG)memcpy(&TG[(size_t)t*PADS],&VG[(size_t)r*PADS],sizeof(F)*PADS);t++;}}
    for(int s=0;s<13;s++){row_apply(&Orow[s],TG?&TG[(size_t)t*PADS]:NULL,sig,nsig,&TS[(size_t)t*nsig]);t++;}
    if(t!=nrows-1)return 4;
    long mism_nc=0,mism_co=0;
    if(dmat){if(dn!=nrows){printf("dump rows %d vs model %d\n",dn,nrows);}else for(int r=0;r<nrows;r++)for(int j=0;j<PADS;j++)if(!feq(VG[(size_t)r*PADS+j],dmat[(size_t)r*PADS+j])){if(is_coef[r])mism_co++;else mism_nc++;}
      printf("DUMP compare: rows=%d mismatches nc=%ld coef=%ld\n",dn,mism_nc,mism_co);}
    // rank of nc G (rows without coefficient rows)
    F*NC=malloc(sizeof(F)*(size_t)(nrows-14)*PADS);{int c=0;for(int r=0;r<nrows;r++)if(!is_coef[r])memcpy(&NC[(size_t)(c++)*PADS],&VG[(size_t)r*PADS],sizeof(F)*PADS);}
    int rUnc=-1,rUT=-1;
    if(arg_i(argc,argv,"uexact",0)){ // exact rank on all U coordinates of nc and of T = nc + 13 O
      F*MU=malloc(sizeof(F)*(size_t)(nrows-1)*NU);int c=0;F LL[128];
      for(int r=0;r<nrows+13;r++){const Row*R=r<nrows?&rows[r]:&Orow[r-nrows];if(r<nrows&&is_coef[r])continue;F*o=&MU[(size_t)c*NU];c++;
        row_lane_table(R,LL);
        for(int J=0;J<N;J++){if(J>=PADS&&J<first_block)continue;int k=J>>7,cc=J&127;o[uidx(J)]=(R->kind==1)?((k==R->k0)?LL[cc]:fz()):fmul(R->bk[k],LL[cc]);}}
      F*M2=malloc(sizeof(F)*(size_t)(nrows-1)*NU);memcpy(M2,MU,sizeof(F)*(size_t)(nrows-1)*NU);
      rUnc=rank_elim(M2,nrows-14,NU);free(M2);rUT=rank_elim(MU,nrows-1,NU);free(MU);
      printf("UEXACT rank_U(nc)=%d rank_U(T)=%d (difference %d)\n",rUnc,rUT,rUT-rUnc);}
    {int wt=arg_i(argc,argv,"wcert",0);if(wt>0){ // word-level code W = {g : e0 (x) g in T on U}; certificate "no nonzero g supported on wt groups of mixed words"
      int wg=arg_i(argc,argv,"wg",6),nW=NU/16,nT=nrows-1,C1=nW*15,C=C1+nW;F*M=malloc(sizeof(F)*(size_t)nT*C);F LL[128];int c=0;
      F*full=malloc(sizeof(F)*NU);
      for(int r=0;r<nrows+13;r++){const Row*R=r<nrows?&rows[r]:&Orow[r-nrows];if(r<nrows&&is_coef[r])continue;F*o=&M[(size_t)c*C];c++;
        row_lane_table(R,LL);
        for(int J=0;J<N;J++){if(J>=PADS&&J<first_block)continue;int k=J>>7,cc=J&127;full[uidx(J)]=(R->kind==1)?((k==R->k0)?LL[cc]:fz()):fmul(R->bk[k],LL[cc]);}
        for(int w=0;w<nW;w++){F f0=full[16*w];for(int l=1;l<16;l++)o[w*15+l-1]=fadd(fmul(e0[0],full[16*w+l]),fmul(e0[l],f0));o[C1+w]=f0;}}
      free(full);
      // eliminate on the first C1 columns
      int r=0;for(int cc=0;cc<C1&&r<nT;cc++){int p=-1;for(int i=r;i<nT;i++)if(!fis0(M[(size_t)i*C+cc])){p=i;break;}if(p<0)continue;
        if(p!=r)for(int j=cc;j<C;j++){F t=M[(size_t)p*C+j];M[(size_t)p*C+j]=M[(size_t)r*C+j];M[(size_t)r*C+j]=t;}
        F inv=finv(M[(size_t)r*C+cc]);
        for(int i=r+1;i<nT;i++){F f=M[(size_t)i*C+cc];if(fis0(f))continue;f=fmul(f,inv);F*a=&M[(size_t)i*C],*b=&M[(size_t)r*C];for(int j=cc;j<C;j++)a[j]=fadd(a[j],fmul(f,b[j]));}
        r++;}
      int nk0=nT-r;F*Wm=malloc(sizeof(F)*(size_t)nk0*nW);for(int i=0;i<nk0;i++)memcpy(&Wm[(size_t)i*nW],&M[(size_t)(r+i)*C+C1],sizeof(F)*nW);free(M);
      // RREF of Wm
      int *pc=malloc(sizeof(int)*nW);int rw=0;char*isp=calloc(nW,1);
      for(int cc=0;cc<nW&&rw<nk0;cc++){int p=-1;for(int i=rw;i<nk0;i++)if(!fis0(Wm[(size_t)i*nW+cc])){p=i;break;}if(p<0)continue;
        if(p!=rw)for(int j=0;j<nW;j++){F t=Wm[(size_t)p*nW+j];Wm[(size_t)p*nW+j]=Wm[(size_t)rw*nW+j];Wm[(size_t)rw*nW+j]=t;}
        F inv=finv(Wm[(size_t)rw*nW+cc]);for(int j=0;j<nW;j++)Wm[(size_t)rw*nW+j]=fmul(Wm[(size_t)rw*nW+j],inv);
        for(int i=0;i<nk0;i++){if(i==rw)continue;F f=Wm[(size_t)i*nW+cc];if(fis0(f))continue;for(int j=0;j<nW;j++)Wm[(size_t)i*nW+j]=fadd(Wm[(size_t)i*nW+j],fmul(f,Wm[(size_t)rw*nW+j]));}
        pc[rw]=cc;isp[cc]=1;rw++;}
      int cod=nW-rw;F*H=calloc((size_t)cod*nW,sizeof(F)); // H[h][w]
      {int h=0;for(int j=0;j<nW;j++){if(isp[j])continue;H[(size_t)h*nW+j]=fone();for(int i=0;i<rw;i++)H[(size_t)h*nW+pc[i]]=Wm[(size_t)i*nW+j];h++;}}
      // sanity: H * (rows of Wm) = 0
      int hbad=0;for(int h=0;h<cod&&h<5;h++)for(int i=0;i<rw;i++){F a=fz();for(int j=0;j<nW;j++)a=fadd(a,fmul(H[(size_t)h*nW+j],Wm[(size_t)i*nW+j]));if(!fis0(a))hbad++;}
      int wmode=arg_i(argc,argv,"wmode",0);int nmix=nW-192,ng=(nmix+wg-1)/wg;long combos=0,fails=0;int nbg=(Bm+wg-1)/wg;if(wmode==1||wmode==3){ng=8*nbg;}int *wperm=malloc(sizeof(int)*nmix);{u64 st=0x5eed0000ULL+arg_i(argc,argv,"wseed",1);for(int i=0;i<nmix;i++)wperm[i]=i;for(int i=nmix-1;i>0;i--){int j=(int)(splitmix(&st)%(u64)(i+1));int t=wperm[i];wperm[i]=wperm[j];wperm[j]=t;}}
      printf("WCODE n=%d data=%d seed=%d pos=%d | words on U=%d rank eta-part=%d dim{e0(x)g in T}=%d dim W=%d codim=%d paritycheck_bad=%d | groups of %d mixed words: %d, removing %d\n",n_log,A,seed,posfam,nW,r,nk0,rw,cod,hbad,wg,ng,wt);
      if(wg*wt<=cod){ // DFS with incremental echelon basis of columns of H
        F*Bs=malloc(sizeof(F)*(size_t)(wt*wg+1)*cod);int *bp=malloc(sizeof(int)*(wt*wg+1));int idx[16];int depth=0;idx[0]=-1;int bsz[17];bsz[0]=0;F*col=malloc(sizeof(F)*cod);
        while(depth>=0){idx[depth]++;if(idx[depth]>ng-(wt-depth)){depth--;continue;}
          int nb=bsz[depth],ok=1;
          for(int ww=0;ww<wg;ww++){int w;if(wmode==2){int q=idx[depth]*wg+ww;if(q>=nmix)break;w=192+wperm[q];}else if(wmode){int bg=idx[depth]/8,ln=idx[depth]%8;int kk=bg*wg+ww;if(kk>=Bm)break;w=192+8*kk+(wmode==3?((ln+ww)&7):ln);}else{w=192+idx[depth]*wg+ww;if(w>=nW)break;}
            for(int h=0;h<cod;h++)col[h]=H[(size_t)h*nW+w];
            for(int b=0;b<nb;b++){F f=col[bp[b]];if(fis0(f))continue;F*e=&Bs[(size_t)b*cod];for(int h=0;h<cod;h++)col[h]=fadd(col[h],fmul(f,e[h]));}
            int p=-1;for(int h=0;h<cod;h++)if(!fis0(col[h])){p=h;break;}
            if(p<0){ok=0;break;}F inv=finv(col[p]);F*e=&Bs[(size_t)nb*cod];for(int h=0;h<cod;h++)e[h]=fmul(col[h],inv);bp[nb++]=p;}
          if(!ok){ // dependent already: every completion fails
            fails++;combos++;if(fails<=12){printf("  dependent prefix:");for(int q=0;q<=depth;q++)printf(" %d(bg%d,lane%d)",idx[q],idx[q]/8,idx[q]%8);printf("\n");}continue;}
          if(depth==wt-1){combos++;continue;}
          bsz[depth+1]=nb;idx[depth+1]=idx[depth];depth++;}
        printf("WCERT n=%d data=%d seed=%d wmode=%d | removed groups=%d (of %d words) leaves checked=%ld dependent prefixes=%ld => %s\n",n_log,A,seed,wmode,wt,wg,combos,fails,(fails==0&&hbad==0)?"no nonzero g supported on that many groups: word distance certified":"NOT certified");
        free(Bs);free(bp);free(col);}
      else printf("WCERT skipped: wg*wt=%d > codim=%d\n",wg*wt,cod);
      free(Wm);free(pc);free(isp);free(H);}}
    int rVG=rank_elim(VG,nrows,PADS);
    int rNC=arg_i(argc,argv,"nc",0)?rank_elim(NC,nrows-14,PADS):-1;
    int rTS=rank_elim(TS,nrows-1,nsig);
    int rTG=TG?rank_elim(TG,nrows-1,PADS):-1;
    int target=nrows-kstar;
    printf("STAT n=%d data=%d seed=%d pos=%d rule=%d q=%d | rows=%d kstar=%d target=%d | rank(VG)=%d rank(ncG)=%d rank(T|Sigma)=%d rank(TG)=%d | (A)=%d/%d (A7)=%d/%d | reserve=%d rankD1=%d padrank=%d Kmix=%d | left=%d deficiency=%d iters=%d excluded_blocks=%d dead_words=%d |Sigma|=%d | %s\n",
      n_log,A,seed,posfam,rule,have_q,nrows,kstar,target,rVG,rNC,rTS,rTG,rA,nu,rA7,nu7,nres,rD1,rPad,nk,nL,deficiency,iter,nbex,ndeadw,nsig,
      (rVG==target&&rTS==target&&(rTG<0||rTG==target)&&deficiency==0)?"OK":((rVG==rTS&&(rTG<0||rTG==rVG)&&deficiency==0&&(rUnc<0||rUnc+13==rVG))?(rUnc<0?"OK-nongeneric(ranks equal, below n-k*; rank_U not computed)":"OK-nongeneric(rank(VG)=rank_U(nc)+13 exact)"):"CHECK"));
    fflush(stdout);
    for(int r=0;r<nrows;r++){if(rows[r].kind==2)free(rows[r].dense);} // bk arrays leak (small)
    free(rows);free(is_coef);free(Orow);free(VG);free(TS);if(TG)free(TG);free(NC);free(D1);free(bex);free(kmix);free(sig);free(inR0);
    if(!dump){free(pos0);free(pos1);free(gq);if(qrand){free(qv);have_q=0;}}
    nr=0;
  }
  return 0;
}
