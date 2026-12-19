// T-1967: escape-free folded class walk; absorption step (tail length mu) and period by full-period cycle detection.
// usage: walk A p a r aux Px Py J jseed seed0 nstart capmult
//   A=2 negation, A=3 <beta> (aux=beta), A=4 {1,-1,i,-i} (aux=i)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128; typedef long long i64;
static u64 p,a_,r,aux; static int A;
static inline u64 mulm(u64 x,u64 y){return (u64)((u128)x*y%p);}
static u64 inv(u64 x){i64 t=0,nt=1;i64 rr=(i64)p,nr=(i64)(x%p);while(nr){i64 q=rr/nr;i64 tmp=t-q*nt;t=nt;nt=tmp;tmp=rr-q*nr;rr=nr;nr=tmp;}if(t<0)t+=p;return (u64)t;}
typedef struct{u64 x,y;int inf;}pt;
static pt padd(pt P,pt Q){
  if(P.inf)return Q; if(Q.inf)return P;
  u64 l;
  if(P.x==Q.x){ if((P.y+Q.y)%p==0){pt R={0,0,1};return R;} l=mulm((mulm(3,mulm(P.x,P.x))+a_)%p,inv(2*P.y%p)); }
  else l=mulm((Q.y+p-P.y)%p,inv((Q.x+p-P.x)%p));
  u64 x3=(mulm(l,l)+2*p-P.x-Q.x)%p; u64 y3=(mulm(l,(P.x+p-x3)%p)+p-P.y)%p; pt R={x3,y3,0};return R;
}
static pt pmul(u64 k,pt P){pt R={0,0,1};while(k){if(k&1)R=padd(R,P);P=padd(P,P);k>>=1;}return R;}
static u64 mix(u64 x){u64 z=x+0x9E3779B97F4A7C15ULL;z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline int lt(u64 x1,u64 y1,u64 x2,u64 y2){return x1<x2||(x1==x2&&y1<y2);}
static void canon(pt*P){
  u64 bx=P->x,by=P->y,x=P->x,y=P->y;
  if(A==2){u64 ny=y?p-y:0;if(lt(x,ny,bx,by)){bx=x;by=ny;}}
  else if(A==3){u64 x1=mulm(aux,x),x2=mulm(aux,x1);if(lt(x1,y,bx,by)){bx=x1;by=y;}if(lt(x2,y,bx,by)){bx=x2;by=y;}}
  else{u64 nx=x?p-x:0,ny=y?p-y:0,iy=mulm(aux,y),niy=iy?p-iy:0;
    if(lt(x,ny,bx,by)){bx=x;by=ny;} if(lt(nx,iy,bx,by)){bx=nx;by=iy;} if(lt(nx,niy,bx,by)){bx=nx;by=niy;}}
  P->x=bx;P->y=by;
}
int main(int argc,char**argv){
  A=atoi(argv[1]);p=strtoull(argv[2],0,10);a_=strtoull(argv[3],0,10);r=strtoull(argv[4],0,10);aux=strtoull(argv[5],0,10);
  pt P={strtoull(argv[6],0,10),strtoull(argv[7],0,10),0};int J=atoi(argv[8]);u64 jseed=strtoull(argv[9],0,10),seed0=strtoull(argv[10],0,10);int ns=atoi(argv[11]);int capm=atoi(argv[12]);
  pt*M=malloc(J*sizeof(pt));
  for(int k=0;k<J;k++){u64 c=mix(jseed+1+k)%(r-1)+1;M[k]=pmul(c,P);}
  u64 cap=(u64)capm*A*J;
  u64 hs=1;while(hs<2*cap+16)hs<<=1;
  u64*hx=malloc(hs*8),*hy=malloc(hs*8);i64*hi=malloc(hs*8);
  for(int t=0;t<ns;t++){
    u64 seed=seed0+t;
    memset(hi,0xff,hs*8);
    u64 c0=mix(seed^0x5DEECE66DULL)%(r-1)+1;pt X=pmul(c0,P);canon(&X);
    u64 step=0;int status=0;u64 mu=0,per=0;
    while(1){
      u64 h=(X.x*0x9E3779B97F4A7C15ULL+X.y)*0xD6E8FEB86659FD93ULL;h^=h>>32;h&=hs-1;
      int found=0;
      while(hi[h]>=0){if(hx[h]==X.x&&hy[h]==X.y){found=1;break;}h=(h+1)&(hs-1);}
      if(found){mu=(u64)hi[h];per=step-mu;break;}
      hx[h]=X.x;hy[h]=X.y;hi[h]=step;
      if(step>=cap){status=1;break;}
      u64 idx=mix(X.x*0x9E3779B97F4A7C15ULL+X.y)%J;
      pt Y=padd(X,M[idx]);
      if(Y.inf){status=2;break;}
      canon(&Y);X=Y;step++;
    }
    printf("%llu %d %llu %llu %llu\n",seed,status,mu,per,step);
  }
  return 0;
}
