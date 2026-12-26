// gchigh.c: exhaustive 2-point and 3-point parts of GC-high on C_K (K = [0,16) u [20,256)), all points:
//   c(y) = (X_k(alpha_y))_{k in K}, y < 2^16     (level-1 rows)
//   b(P) = (X_{8k}(alpha_{8P}))_{k in K}, P < 2^14 (level-0 octets)
// pairs:   all pairs of points that are equal on K (coordinate k=0 is 1 for every point, so proportional = equal).
// triples: all linearly dependent triples of points that are pairwise distinct on K.
//   Reduction (proved in the notes): such a triple is collinear, with pairwise distinct projections, in the plane of the
//   coordinates k=1,2, i.e. (xi_0, xi_1); c-points lie on the conic (t, t(t+1)/n_1), b-points on (u, kappa u(u+1)),
//   so no triple is of one type, and for a mixed triple the third point is a rational function of the other two:
//     (b; c,c'):  (t+u)(t'+u) = n_1 v + u + u^2          (b-point (u,v), c-points t, t')
//     (c; b,b'):  (u+t)(u'+t) = w/kappa + t + t^2        (c-point (t,w), b-points u, u')
//   Every candidate is then verified on all 252 coordinates of K by an exact rank computation.
// build: gcc -O3 -march=native -o gchigh gchigh.c
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
typedef __m128i F;
static inline F fz(void){return _mm_setzero_si128();}
static inline F fone(void){return _mm_set_epi64x(0,1);}
static inline F fadd(F a,F b){return _mm_xor_si128(a,b);}
static inline int fis0(F a){return _mm_testz_si128(a,a);}
static inline int feq(F a,F b){ return fis0(fadd(a,b)); }
static inline F fmul(F a,F b){
  F t0=_mm_clmulepi64_si128(a,b,0x00);
  F t1=_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x10),_mm_clmulepi64_si128(a,b,0x01));
  F t2=_mm_clmulepi64_si128(a,b,0x11);
  F lo=_mm_xor_si128(t0,_mm_slli_si128(t1,8));
  F hi=_mm_xor_si128(t2,_mm_srli_si128(t1,8));
  const F P=_mm_set_epi64x(0,0x87);
  F u=_mm_clmulepi64_si128(hi,P,0x01);
  lo=_mm_xor_si128(lo,_mm_slli_si128(u,8));
  F h2=_mm_xor_si128(hi,_mm_srli_si128(u,8));
  F v=_mm_clmulepi64_si128(h2,P,0x00);
  return _mm_xor_si128(lo,v);
}
static F finv(F a){ F r=fone(); F s=a; for(int i=1;i<128;i++){ s=fmul(s,s); r=fmul(r,s);} return r; }
static inline F fbits(uint64_t x){return _mm_set_epi64x(0,(long long)x);}
static inline uint64_t lo64(F a){ return (uint64_t)_mm_cvtsi128_si64(a); }
static inline uint64_t hi64(F a){ return (uint64_t)_mm_extract_epi64(a,1); }
#define MAXLOG 20
static F norm[MAXLOG], ninv[MAXLOG];
static void basis_init(void){ for(int i=0;i<MAXLOG;i++){ F v=fbits(1ULL<<i); for(int j=0;j<i;j++) v=fmul(v,fadd(v,norm[j])); norm[i]=v; ninv[i]=finv(v);} }
static void basis_at(int log,F point,F*out){ out[0]=fone(); F value=point; size_t len=1;
  for(int i=0;i<log;i++){ F n=fmul(value,ninv[i]); for(size_t j=0;j<len;j++) out[len+j]=fmul(out[j],n); len*=2; value=fmul(value,fadd(value,norm[i])); } }
static F Wv(int b,uint64_t p){ F point=fbits(p); for(int j=0;j<b;j++) point=fmul(point,fadd(point,norm[j])); return fmul(point,ninv[b]); }
#define NK 252
static int Kidx[NK];
static void cvec(int y,F*out){ F full[256]; basis_at(8,fbits((uint64_t)y),full); for(int k=0;k<NK;k++) out[k]=full[Kidx[k]]; }
static void bvec(int P,F*out){ static F full[2048]; basis_at(11,fbits((uint64_t)8*P),full); for(int k=0;k<NK;k++) out[k]=full[8*Kidx[k]]; }
static void pvec(int id,F*out){ if(id<65536) cvec(id,out); else bvec(id-65536,out); }
static int rank_small(F*Mx,int r,int c){
  int rk=0; for(int col=0;col<c&&rk<r;col++){ int p=-1; for(int i=rk;i<r;i++) if(!fis0(Mx[i*c+col])){p=i;break;} if(p<0)continue;
    if(p!=rk) for(int j=0;j<c;j++){F t=Mx[p*c+j];Mx[p*c+j]=Mx[rk*c+j];Mx[rk*c+j]=t;}
    F iv=finv(Mx[rk*c+col]); for(int i=rk+1;i<r;i++){ F f=fmul(Mx[i*c+col],iv); if(fis0(f))continue; for(int j=col;j<c;j++) Mx[i*c+j]=fadd(Mx[i*c+j],fmul(f,Mx[rk*c+j])); } rk++; }
  return rk; }
static int rank_ids(const int*ids,int n){ F*M=aligned_alloc(64,(size_t)n*NK*sizeof(F)); for(int i=0;i<n;i++) pvec(ids[i],M+(size_t)i*NK); int r=rank_small(M,n,NK); free(M); return r; }
static void name(int id,char*s){ if(id<65536) sprintf(s,"c(%d)",id); else sprintf(s,"b(%d)",id-65536); }
typedef struct { uint64_t h,l; int id; } Key;
static int cmpk(const void*a,const void*b){ const Key*x=a,*y=b; if(x->h!=y->h) return x->h<y->h?-1:1; if(x->l!=y->l) return x->l<y->l?-1:1; return x->id-y->id; }
// F2-echelon basis of V_b = { W_3(8P) : P < 2^14 }
static F vbas[14]; static int vlead[14]; static int nvb=0;
static int lead(F a){ uint64_t h=hi64(a),l=lo64(a); if(h) return 64+63-__builtin_clzll(h); if(l) return 63-__builtin_clzll(l); return -1; }
static int bit(F a,int i){ return i>=64? (hi64(a)>>(i-64))&1 : (lo64(a)>>i)&1; }
static int in_vb(F a){ for(int i=0;i<nvb;i++) if(bit(a,vlead[i])) a=fadd(a,vbas[i]); return fis0(a); }
int main(void){
  basis_init(); int nk=0; for(int k=0;k<256;k++) if(k<16||k>=20) Kidx[nk++]=k;
  int NC=65536, NB=16384;
  F*tc=aligned_alloc(64,NC*sizeof(F)),*wc=aligned_alloc(64,NC*sizeof(F)),*ub=aligned_alloc(64,NB*sizeof(F)),*vb=aligned_alloc(64,NB*sizeof(F));
  for(int y=0;y<NC;y++){ tc[y]=fbits((uint64_t)y); wc[y]=Wv(1,(uint64_t)y); }
  for(int P=0;P<NB;P++){ ub[P]=Wv(3,(uint64_t)8*P); vb[P]=Wv(4,(uint64_t)8*P); }
  // conic identities (checked on every point): w = t(t+1)/n_1 ; v = kappa u(u+1), kappa = n_3^2/n_4
  F kappa=fmul(fmul(norm[3],norm[3]),ninv[4]); long badc=0,badb=0;
  for(int y=0;y<NC;y++) if(!feq(wc[y],fmul(fmul(tc[y],fadd(tc[y],fone())),ninv[1]))) badc++;
  for(int P=0;P<NB;P++) if(!feq(vb[P],fmul(kappa,fmul(ub[P],fadd(ub[P],fone()))))) badb++;
  printf("conic identities: c-points failing %ld of %d, b-points failing %ld of %d\n",badc,NC,badb,NB);
  // ---- pairs ----
  { int NPT=NC+NB; Key*ks=malloc(NPT*sizeof(Key)); for(int y=0;y<NC;y++){ ks[y].h=hi64(tc[y]); ks[y].l=lo64(tc[y]); ks[y].id=y; } for(int P=0;P<NB;P++){ ks[NC+P].h=hi64(ub[P]); ks[NC+P].l=lo64(ub[P]); ks[NC+P].id=NC+P; }
    qsort(ks,NPT,sizeof(Key),cmpk); long samexi0=0,eqK=0; F a[NK],b[NK]; char s1[32],s2[32];
    for(int i=0;i<NPT;i++) for(int j=i+1;j<NPT && ks[j].h==ks[i].h && ks[j].l==ks[i].l;j++){ samexi0++; pvec(ks[i].id,a); pvec(ks[j].id,b); int eq=1; for(int k=0;k<NK;k++) if(!feq(a[k],b[k])){eq=0;break;}
        name(ks[i].id,s1); name(ks[j].id,s2); printf("  same xi_0: %s %s  equal on K: %s\n",s1,s2,eq?"YES":"no"); if(eq) eqK++; }
    printf("PAIRS: points %d (65536 c + 16384 b); pairs with equal coordinate k=1 (xi_0): %ld; pairs equal on all of K: %ld\n",NPT,samexi0,eqK); free(ks); fflush(stdout); }
  // ---- V_b basis ----
  for(int i=0;i<14;i++){ F a=Wv(3,(uint64_t)8<<i); for(int j=0;j<nvb;j++) if(bit(a,vlead[j])) a=fadd(a,vbas[j]); if(fis0(a)){ printf("V_b degenerate\n"); return 1; } vbas[nvb]=a; vlead[nvb]=lead(a); nvb++; }
  long chk=0; for(int P=0;P<NB;P+=37) if(!in_vb(ub[P])) chk++; printf("V_b membership self-test failures: %ld ; non-member test (1+u): %d\n",chk,in_vb(fadd(ub[5],fbits(1)))+in_vb(kappa));
  // u -> P lookup via sorted keys
  Key*kb=malloc(NB*sizeof(Key)); for(int P=0;P<NB;P++){ kb[P].h=hi64(ub[P]); kb[P].l=lo64(ub[P]); kb[P].id=P; } qsort(kb,NB,sizeof(Key),cmpk);
  long cand1=0,cand2=0,dep1=0,dep2=0,skip1=0,skip2=0,tang1=0,tang2=0; char s1[32],s2[32],s3[32];
  F*pre=aligned_alloc(64,(NC+1)*sizeof(F)); F*den=aligned_alloc(64,NC*sizeof(F));
  // ---- (b; c,c') ----
  for(int P=0;P<NB;P++){ F u=ub[P]; F R=fadd(fmul(norm[1],vb[P]),fadd(u,fmul(u,u)));
    // batch inversion of (t+u)
    F acc=fone(); for(int y=0;y<NC;y++){ den[y]=fadd(tc[y],u); pre[y]=acc; if(!fis0(den[y])) acc=fmul(acc,den[y]); }
    F ia=finv(acc);
    for(int y=NC-1;y>=0;y--){ if(fis0(den[y])){ skip1++; continue; } F iv=fmul(ia,pre[y]); ia=fmul(ia,den[y]);
      F t2=fadd(u,fmul(R,iv));
      if(hi64(t2)==0 && lo64(t2)<65536){ int y2=(int)lo64(t2); if(y2==y){ tang1++; continue; } if(y2<y) continue; cand1++;
        int ids[3]={y,y2,NC+P}; int r=rank_ids(ids,3); if(r<3){ dep1++; name(ids[0],s1);name(ids[1],s2);name(ids[2],s3); printf("  DEPENDENT triple on K: %s %s %s (rank %d)\n",s1,s2,s3,r); } } } }
  printf("TRIPLES (b; c,c'): anchors %d x %d; skipped (t=u) %ld; tangent %ld; plane-collinear candidates %ld; dependent on K %ld\n",NB,NC,skip1,tang1,cand1,dep1); fflush(stdout);
  // ---- (c; b,b') ----
  F ikap=finv(kappa);
  for(int y=0;y<NC;y++){ F t=tc[y]; F R=fadd(fmul(wc[y],ikap),fadd(t,fmul(t,t)));
    F acc=fone(); for(int P=0;P<NB;P++){ den[P]=fadd(ub[P],t); pre[P]=acc; if(!fis0(den[P])) acc=fmul(acc,den[P]); }
    F ia=finv(acc);
    for(int P=NB-1;P>=0;P--){ if(fis0(den[P])){ skip2++; continue; } F iv=fmul(ia,pre[P]); ia=fmul(ia,den[P]);
      F u2=fadd(t,fmul(R,iv));
      if(in_vb(u2)){ Key q={hi64(u2),lo64(u2),0}; int lo=0,hi=NB-1,P2=-1; while(lo<=hi){ int mid=(lo+hi)/2; if(kb[mid].h==q.h&&kb[mid].l==q.l){P2=kb[mid].id;break;} if(kb[mid].h<q.h||(kb[mid].h==q.h&&kb[mid].l<q.l)) lo=mid+1; else hi=mid-1; }
        if(P2<0){ printf("lookup failure\n"); return 1; } if(P2==P){ tang2++; continue; } if(P2<P) continue; cand2++;
        int ids[3]={y,NC+P,NC+P2}; int r=rank_ids(ids,3); if(r<3){ dep2++; name(ids[0],s1);name(ids[1],s2);name(ids[2],s3); printf("  DEPENDENT triple on K: %s %s %s (rank %d)\n",s1,s2,s3,r); } } } }
  printf("TRIPLES (c; b,b'): anchors %d x %d; skipped (u=t) %ld; tangent %ld; plane-collinear candidates %ld; dependent on K %ld\n",NC,NB,skip2,tang2,cand2,dep2);
  return 0;
}
