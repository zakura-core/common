// exh.c -- reviewer's independent exhaustive checks of the positional facts used in l1-rank.md (Theorems C, C2, D, Lemma 6.1)
#include "gf.h"
#include <omp.h>
static F det(F*M,int n){ // destroys M (n x n row-major), returns determinant
  F d=ONE(); for(int c=0;c<n;c++){int p=-1;for(int i=c;i<n;i++)if(!is0(M[i*n+c])){p=i;break;} if(p<0)return Z();
    if(p!=c)for(int k=0;k<n;k++){F t=M[c*n+k];M[c*n+k]=M[p*n+k];M[p*n+k]=t;}
    d=mul(d,M[c*n+c]); F iv=inv(M[c*n+c]);
    for(int i=c+1;i<n;i++){F f=mul(M[i*n+c],iv); if(is0(f))continue; for(int k=c;k<n;k++)M[i*n+k]=add(M[i*n+k],mul(f,M[c*n+k]));} }
  return d; }
static void matinv(F*A,int n,F*out){ // out = A^-1
  F*M=malloc(sizeof(F)*n*2*n); for(int i=0;i<n;i++)for(int j=0;j<2*n;j++)M[i*2*n+j]=j<n?A[i*n+j]:(j-n==i?ONE():Z());
  int r=echelon(M,n,2*n,NULL); if(r!=n){puts("SINGULAR");exit(1);} for(int i=0;i<n;i++)for(int j=0;j<n;j++)out[i*n+j]=M[i*2*n+n+j]; free(M); }
// Theta_c[P][y], P,y in [2^c,2^(c+1)): u'(P) = sum_y Theta u(y), u(y)=(X_j(y))_{j<2^c}, u'(P)=(X_{8j}(8P))_{j<2^c}; by linear solve
static F* theta(int c){
  int n=1<<c; F*U=malloc(sizeof(F)*n*n),*Up=malloc(sizeof(F)*n*n),*Ui=malloc(sizeof(F)*n*n),*T=malloc(sizeof(F)*n*n); F v[256];
  for(int y=0;y<n;y++){cvec(n+y,v);for(int j=0;j<n;j++)U[y*n+j]=v[j];}
  for(int P=0;P<n;P++){bvec(n+P,v);for(int j=0;j<n;j++)Up[P*n+j]=v[j];}
  matinv(U,n,Ui);
  for(int P=0;P<n;P++)for(int y=0;y<n;y++){F s=Z();for(int j=0;j<n;j++)s=add(s,mul(Up[P*n+j],Ui[j*n+y]));T[P*n+y]=s;}
  // verify on all 256 coordinates, and against the product formula prod_{b<c}(1+W_b(y)+W_{b+3}(8P))
  int bad=0,badf=0,zero=0; F cv[256],bv[256];
  for(int P=0;P<n;P++){ bvec(n+P,bv); F acc[256]; for(int k=0;k<256;k++)acc[k]=bv[k];
    F WP[11]; wvals(fb(8ULL*(n+P)),11,WP);
    for(int y=0;y<n;y++){ cvec(n+y,cv); for(int k=0;k<256;k++)acc[k]=add(acc[k],mul(T[P*n+y],cv[k]));
      F WY[8]; wvals(fb(n+y),8,WY); F pr=ONE(); for(int b=0;b<c;b++)pr=mul(pr,add(ONE(),add(WY[b],WP[b+3]))); if(!eq(pr,T[P*n+y]))badf++; if(is0(T[P*n+y]))zero++; }
    for(int k=0;k<256;k++)if(!is0(acc[k]))bad++; }
  printf("Theta_%d (%dx%d): b(P)=sum Theta c(y) on 256 coords: %d violations; product formula mismatches %d; zero entries %d\n",c,n,n,bad,badf,zero);
  free(U);free(Up);free(Ui); return T; }
static long minors2(F*T,int n){ long z=0,cnt=0;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=0;c<n;c++)for(int d=c+1;d<n;d++){cnt++; if(eq(mul(T[a*n+c],T[b*n+d]),mul(T[a*n+d],T[b*n+c])))z++;}
  printf("   2x2 minors: %ld, vanishing %ld\n",cnt,z); return z; }
static long comb_minors(F*G,int k,int n,const char*name){ // all k x k minors of k x n matrix G
  long cnt=0,z=0; int idx[16]; for(int i=0;i<k;i++)idx[i]=i; F M[64];
  for(;;){ for(int i=0;i<k;i++)for(int j=0;j<k;j++)M[i*k+j]=G[i*n+idx[j]]; cnt++; if(is0(det(M,k)))z++;
    int i=k-1; while(i>=0&&idx[i]==n-k+i)i--; if(i<0)break; idx[i]++; for(int j=i+1;j<k;j++)idx[j]=idx[j-1]+1; }
  if(name)printf("%s: %ld minors of size %d, vanishing %ld\n",name,cnt,k,z); return z; }
int main(int argc,char**argv){
  selftest(); puts("field and basis self-test ok (W_b F2-linear on samples, kernel V_b, W_b=1 on y>>b=1, nonzero iff y>>b!=0)");
  // exhaustive version of (F4): W_b(y) depends only on y>>b; zero iff y>>b==0 ; one iff y>>b==1 (all y<2^17, b<=10)
  { long bad=0; static F tab[11][1<<17]; for(uint32_t y=0;y<(1u<<17);y++){F W[11];wvals(fb(y),11,W);for(int b=0;b<11;b++)tab[b][y]=W[b];}
    for(int b=0;b<11;b++)for(uint32_t y=0;y<(1u<<17);y++){ F w=tab[b][y]; if(!eq(w,tab[b][(y>>b)<<b]))bad++; if(is0(w)!=((y>>b)==0))bad++; if(eq(w,ONE())!=((y>>b)==1))bad++; }
    printf("(F4) exhaustive over y<2^17, b<=10: violations %ld\n",bad); }
  // --- Theorem C kernel: F2-rank of the images of basis bits under (y,P)->(W_b(y)+W_{b+3}(8P))_{b=5,6,7}
  { uint64_t rows[30][6]; int nr=0;
    for(int i=0;i<16;i++){F W[8];wvals(fb(1ULL<<i),8,W);for(int b=0;b<3;b++)_mm_storeu_si128((__m128i*)&rows[nr][2*b],W[5+b]);nr++;}
    for(int i=0;i<14;i++){F W[11];wvals(fb(8ULL<<i),11,W);for(int b=0;b<3;b++)_mm_storeu_si128((__m128i*)&rows[nr][2*b],W[8+b]);nr++;}
    // F2 elimination with tracking of combinations
    uint32_t comb[30]; for(int i=0;i<30;i++)comb[i]=1u<<i; int rank=0; int used[30]={0};
    for(int bit=0;bit<384;bit++){ int p=-1; for(int i=0;i<30;i++) if(!used[i]&&((rows[i][bit/64]>>(bit%64))&1)){p=i;break;} if(p<0)continue; used[p]=1; rank++;
      for(int i=0;i<30;i++) if(i!=p&&((rows[i][bit/64]>>(bit%64))&1)){for(int w=0;w<6;w++)rows[i][w]^=rows[p][w];comb[i]^=comb[p];} }
    printf("Theorem C kernel map F2^16 x F2^14 -> F^3: F2-rank %d, kernel dimension %d; kernel generators (bits 0-15 = y, 16-29 = P):",rank,30-rank);
    for(int i=0;i<30;i++) if(!used[i]) printf(" %08x",comb[i]); printf("\n"); }
  // --- Theta shells
  F*T[8]; for(int c=1;c<=6;c++)T[c]=theta(c);
  printf("Theta_5"); long z5=minors2(T[5],32); printf("Theta_6"); long z6=minors2(T[6],64);
  // --- MDS checks (Theorem D, Lemma 6.1)
  { int n=16; F U[256],Up[256],Ui[256],Upi[256],v[256];
    for(int y=0;y<n;y++){cvec(16+y,v);for(int j=0;j<n;j++)U[y*n+j]=v[j];} for(int P=0;P<n;P++){bvec(16+P,v);for(int j=0;j<n;j++)Up[P*n+j]=v[j];}
    matinv(U,n,Ui); matinv(Up,n,Upi);
    // delta^i (i<4): sum_y delta_y u(y) = e_i  => delta^i_y = Ui[i][y]  (row i of U^-1, since Ui*U = I: sum_y Ui[i][y] U[y][j] = [i=j])
    F G[5*16]; for(int i=0;i<4;i++)for(int y=0;y<n;y++)G[i*16+y]=Ui[i*n+y];
    // sanity: the relation really vanishes on K: sum_{y in [16,32)} delta_y c(y) + (terms y<16) ; check that sum_y delta_y c(y) restricted to k in [16,32) equals e_{16+i}
    { int bad=0; for(int i=0;i<4;i++){F acc[256];memset(acc,0,sizeof acc);for(int y=0;y<n;y++){cvec(16+y,v);for(int k=0;k<256;k++)acc[k]=add(acc[k],mul(G[i*16+y],v[k]));}
        for(int k=16;k<256;k++){F want=(k==16+i)?ONE():Z(); if(!eq(acc[k],want))bad++;} } printf("relation space N: sanity violations %d\n",bad); }
    comb_minors(G,4,16,"N restricted to rows [16,32) (c-version, Theorem D)");
    long z=0,cnt=0; for(int P=0;P<16;P++){ for(int y=0;y<n;y++)G[4*16+y]=T[4][P*16+y]; z+=comb_minors(G,5,16,NULL); cnt+=4368; }
    printf("N + Theta_4[P], P in [16,32): %ld minors of size 5, vanishing %ld\n",cnt,z);
    for(int i=0;i<4;i++)for(int P=0;P<n;P++)G[i*16+P]=Upi[i*n+P];
    comb_minors(G,4,16,"nu-space restricted to octets [16,32) (b-version, Lemma 6.1)"); }
  // --- EXH-1 of Theorem C2
  { static F wy[2048][7], wp[512][7];
    for(int c=0;c<2048;c++){F W[8];wvals(fb((uint64_t)c<<5),8,W); F o[8];o[0]=ONE();int len=1;for(int i=0;i<3;i++){for(int j=0;j<len;j++)o[len+j]=mul(o[j],W[5+i]);len*=2;} for(int j=0;j<7;j++)wy[c][j]=o[j+1];}
    for(int c=0;c<512;c++){F W[11];wvals(fb(8ULL*((uint64_t)c<<5)),11,W); F o[8];o[0]=ONE();int len=1;for(int i=0;i<3;i++){for(int j=0;j<len;j++)o[len+j]=mul(o[j],W[8+i]);len*=2;} for(int j=0;j<7;j++)wp[c][j]=o[j+1];}
    long tot=0,hit=0, h_y0=0,h_y1=0,h_y23=0,h_other=0;
    #pragma omp parallel for schedule(dynamic,4) reduction(+:tot,hit,h_y0,h_y1,h_y23,h_other)
    for(int p1=0;p1<512;p1++)for(int p2=p1;p2<512;p2++){
      // echelon basis of span(wp[p1],wp[p2])
      F B[14]; for(int j=0;j<7;j++){B[j]=wp[p1][j];B[7+j]=wp[p2][j];} int piv[2]; int r=echelon(B,2,7,piv);
      for(int y=0;y<2048;y++){ tot++; F v[7]; for(int j=0;j<7;j++)v[j]=wy[y][j];
        for(int i=0;i<r;i++){F f=v[piv[i]]; if(!is0(f))for(int j=0;j<7;j++)v[j]=add(v[j],mul(f,B[i*7+j]));}
        int in=1; for(int j=0;j<7;j++) if(!is0(v[j])){in=0;break;}
        if(in){ hit++; if(y==0)h_y0++; else if(y==1&&(p1==1||p2==1))h_y1++; else if((y==2||y==3)&&p1==2&&p2==3)h_y23++; else { h_other++;
            #pragma omp critical
            printf("  EXH-1 unexpected membership: y>>5=%d P1>>5=%d P2>>5=%d\n",y,p1,p2); } } } }
    printf("EXH-1: %ld class triples; memberships %ld = (y<32: %ld) + (y in [32,64) with some P_i in [32,64): %ld) + (y in [64,128), {P1,P2}>>5={2,3}: %ld) + other %ld\n",tot,hit,h_y0,h_y1,h_y23,h_other); }
  printf("SUMMARY z5=%ld z6=%ld\n",z5,z6);
  return 0; }
