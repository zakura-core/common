// gcquad.c: exhaustive 4-point part of GC-high on a WINDOW of points: c(y), y < YW and b(P), P < PW, restricted to K.
// Every 4-subset of the window that is linearly dependent on K is found:
//   a dependent 4-set is dependent in the coordinates k = 0,1,2,3 (all in K).  For the two smallest points p1 < p2 (in the
//   order c(0..), b(0..)) the other points q are mapped to the slope phi(q)/psi(q), (phi,psi) a basis of the functionals on
//   F^4 vanishing on p1, p2;  {p1,p2,q,q'} is dependent in these 4 coordinates iff slopes agree (or q is on the line p1p2).
//   Candidates are verified on all 252 coordinates of K (exact rank).
// build: gcc -O3 -march=native -fopenmp -o gcquad gcquad.c ; run: ./gcquad YW PW
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
#include <omp.h>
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
#define NK 252
static int Kidx[NK]; static int YW,PW,NP; static F*V; // V[id*NK+k]
static int rank_small(F*Mx,int r,int c){
  int rk=0; for(int col=0;col<c&&rk<r;col++){ int p=-1; for(int i=rk;i<r;i++) if(!fis0(Mx[i*c+col])){p=i;break;} if(p<0)continue;
    if(p!=rk) for(int j=0;j<c;j++){F t=Mx[p*c+j];Mx[p*c+j]=Mx[rk*c+j];Mx[rk*c+j]=t;}
    F iv=finv(Mx[rk*c+col]); for(int i=rk+1;i<r;i++){ F f=fmul(Mx[i*c+col],iv); if(fis0(f))continue; for(int j=col;j<c;j++) Mx[i*c+j]=fadd(Mx[i*c+j],fmul(f,Mx[rk*c+j])); } rk++; }
  return rk; }
static int rank_ids(const int*ids,int n){ F M[4*NK]; for(int i=0;i<n;i++) memcpy(M+(size_t)i*NK,V+(size_t)ids[i]*NK,NK*sizeof(F)); return rank_small(M,n,NK); }
static void name(int id,char*s){ if(id<YW) sprintf(s,"c(%d)",id); else sprintf(s,"b(%d)",id-YW); }
// known dependent sub-configurations: pairs {c0,b0},{c1,b1}; triples inside {c2,c3,b2,b3}
static int known(const int*ids,int n){ int c0=0,b0=0,c1=0,b1=0,s1=0; for(int i=0;i<n;i++){ int id=ids[i]; if(id==0)c0=1; if(id==1)c1=1; if(id==YW)b0=1; if(id==YW+1)b1=1; if(id==2||id==3||id==YW+2||id==YW+3) s1++; }
  return (c0&&b0)||(c1&&b1)||s1>=3; }
int main(int argc,char**argv){
  YW=argc>1?atoi(argv[1]):1024; PW=argc>2?atoi(argv[2]):512; NP=YW+PW; basis_init(); int nk=0; for(int k=0;k<256;k++) if(k<16||k>=20) Kidx[nk++]=k;
  V=aligned_alloc(64,(size_t)NP*NK*sizeof(F)); F*full=aligned_alloc(64,2048*sizeof(F));
  for(int y=0;y<YW;y++){ basis_at(8,fbits((uint64_t)y),full); for(int k=0;k<NK;k++) V[(size_t)y*NK+k]=full[Kidx[k]]; }
  for(int P=0;P<PW;P++){ basis_at(11,fbits((uint64_t)8*P),full); for(int k=0;k<NK;k++) V[(size_t)(YW+P)*NK+k]=full[8*Kidx[k]]; }
  long npairs=0,nq=0,ncand=0,ndep=0,ndep_unknown=0,ncol=0,ncol_dep=0,skipped=0;
  #pragma omp parallel reduction(+:npairs,nq,ncand,ndep,ndep_unknown,ncol,ncol_dep,skipped)
  { F*ph=aligned_alloc(64,NP*sizeof(F)),*ps=aligned_alloc(64,NP*sizeof(F)),*pre=aligned_alloc(64,(NP+1)*sizeof(F)),*sl=aligned_alloc(64,NP*sizeof(F)); int HT=1; while(HT<4*NP) HT*=2; int*tab=malloc(HT*sizeof(int)); int*nxt=malloc(NP*sizeof(int)); char s[4][32];
    #pragma omp for schedule(dynamic,4)
    for(int p1=0;p1<NP;p1++){ const F*a=V+(size_t)p1*NK;
      for(int p2=p1+1;p2<NP;p2++){ const F*b=V+(size_t)p2*NK; F be[4]; for(int k=1;k<4;k++) be[k]=fadd(b[k],a[k]);
        int t= !fis0(be[1])?1: !fis0(be[2])?2: !fis0(be[3])?3:0; if(!t){ skipped++; continue; } int u= t==1?2:1, v= t==3?2:3; npairs++;
        F acc=fone(); int ninf=0; int inflist[8];
        for(int q=p2+1;q<NP;q++){ const F*c=V+(size_t)q*NK; F dt=fadd(c[t],a[t]); ph[q]=fadd(fmul(fadd(c[u],a[u]),be[t]),fmul(dt,be[u])); ps[q]=fadd(fmul(fadd(c[v],a[v]),be[t]),fmul(dt,be[v])); pre[q]=acc; if(!fis0(ps[q])) acc=fmul(acc,ps[q]); }
        F ia=finv(acc); nq+=NP-p2-1;
        memset(tab,-1,HT*sizeof(int));
        for(int q=NP-1;q>p2;q--){
          if(fis0(ps[q])){
            if(fis0(ph[q])){ ncol++; int ids[3]={p1,p2,q};
              if(rank_ids(ids,3)==3){ // collinear in k<4 only: every 4th point must be tested on K
                for(int r=0;r<NP;r++){ if(r==p1||r==p2||r==q) continue; int id4[4]={p1,p2,q,r}; ncand++;
                  if(rank_ids(id4,4)<4){ ndep++; if(!known(id4,4)){ ndep_unknown++;
                    #pragma omp critical
                    { for(int i=0;i<4;i++) name(id4[i],s[i]); printf("  UNKNOWN dependent quad on K: %s %s %s %s\n",s[0],s[1],s[2],s[3]); } } } } }
              else { ncol_dep++; if(!known(ids,3)){
                    #pragma omp critical
                    { name(p1,s[0]);name(p2,s[1]);name(q,s[2]); printf("  UNKNOWN dependent triple on K: %s %s %s\n",s[0],s[1],s[2]); } } } }
            else if(ninf<8) inflist[ninf++]=q; else ninf++;
            continue; }
          F iv=fmul(ia,pre[q]); ia=fmul(ia,ps[q]); sl[q]=fmul(ph[q],iv);
          uint64_t h=(lo64(sl[q])*0x9E3779B97F4A7C15ULL ^ hi64(sl[q])*0xC2B2AE3D27D4EB4FULL)>>20; int slot=(int)(h&(uint64_t)(HT-1));
          // chain in slot: check equal slopes
          for(int r=tab[slot];r>=0;r=nxt[r]) if(feq(sl[r],sl[q])){ ncand++; int ids[4]={p1,p2,q,r}; if(rank_ids(ids,4)<4){ ndep++; if(!known(ids,4)){ ndep_unknown++;
                  #pragma omp critical
                  { for(int i=0;i<4;i++) name(ids[i],s[i]); printf("  UNKNOWN dependent quad on K: %s %s %s %s\n",s[0],s[1],s[2],s[3]); } } } }
          nxt[q]=tab[slot]; tab[slot]=q; }
        if(ninf>=2){ if(ninf>8){ printf("  too many psi=0 for pair %d %d\n",p1,p2); } else for(int i=0;i<ninf;i++) for(int j=i+1;j<ninf;j++){ ncand++; int ids[4]={p1,p2,inflist[i],inflist[j]}; if(rank_ids(ids,4)<4){ ndep++; if(!known(ids,4)){ ndep_unknown++;
                  #pragma omp critical
                  { for(int k=0;k<4;k++) name(ids[k],s[k]); printf("  UNKNOWN dependent quad on K: %s %s %s %s\n",s[0],s[1],s[2],s[3]); } } } } }
      } }
  }
  printf("QUADS window c(y) y<%d, b(P) P<%d: points %d; anchor pairs %ld (skipped, equal in k=1,2,3: %ld); (pair,q) evaluations %ld\n",YW,PW,NP,npairs,skipped,nq);
  printf("  q on the line p1p2 in coordinates k<4: %ld, of which dependent triples on K: %ld (all containing a known dependent pair/triple unless listed)\n",ncol,ncol_dep);
  printf("  coplanar candidates (k<4): %ld; dependent on K: %ld; dependent on K and NOT containing {c0,b0}, {c1,b1} or 3 of {c2,c3,b2,b3}: %ld\n",ncand,ndep,ndep_unknown);
  return 0;
}
