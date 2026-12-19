// T-1887: balanced MITM for weight-w secrets (positions unknown), all split balances, Gray-code (revolving door) enumeration.
// usage: mitm p b r Px Py w trials seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128; typedef long long i64; typedef unsigned int u32;
static u64 p,A_,r,pinv,R2,ONE;
static inline u64 mm(u64 a,u64 b){u128 t=(u128)a*b;u64 m=(u64)t*pinv;u128 u=(t+(u128)m*p)>>64;u64 v=(u64)u;return v>=p?v-p:v;}
static inline u64 ad(u64 a,u64 b){u64 c=a+b;return c>=p?c-p:c;}
static inline u64 sb(u64 a,u64 b){return a>=b?a-b:a+p-b;}
static u64 tomont(u64 a){return mm(a%p,R2);}
static u64 inv_plain(u64 a,u64 m){i64 t=0,nt=1;i64 rr=(i64)m,nr=(i64)(a%m);while(nr){i64 q=rr/nr;i64 tmp=t-q*nt;t=nt;nt=tmp;tmp=rr-q*nr;rr=nr;nr=tmp;}if(t<0)t+=m;return (u64)t;}
static u64 minv(u64 a){return tomont(inv_plain(mm(a,1),p));}
typedef struct{u64 x,y;int inf;} pt;
static pt INF={0,0,1};
static u64 OPS=0;
static pt padd(pt A,pt C){            // every call is counted as one group addition (also additions with the identity)
  OPS++;
  if(A.inf)return C; if(C.inf)return A;
  u64 l;
  if(A.x==C.x){ if(ad(A.y,C.y)==0)return INF; u64 x2=mm(A.x,A.x);u64 n=ad(ad(ad(x2,x2),x2),A_); l=mm(n,minv(ad(A.y,A.y))); }
  else l=mm(sb(C.y,A.y),minv(sb(C.x,A.x)));
  u64 x3=sb(sb(mm(l,l),A.x),C.x); u64 y3=sb(mm(l,sb(A.x,x3)),A.y);
  pt R={x3,y3,0};return R;
}
static pt pneg(pt A){if(!A.inf&&A.y)A.y=p-A.y;return A;}
static pt pmul(u64 k,pt P){pt R=INF;while(k){if(k&1)R=padd(R,P);P=padd(P,P);k>>=1;}return R;}
static u64 sm_s;static u64 splitmix(void){u64 z=(sm_s+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static pt PW[64],NPW[64];     // 2^j P and its negative (the negation is free: y -> -y)
// revolving-door combinations: all t-subsets of {0..n-1} as masks; consecutive masks differ by one exchange
static u64 binom(int n,int t){if(t<0||t>n)return 0;u64 c=1;for(int i=1;i<=t;i++)c=c*(n-t+i)/i;return c;}
static void gen(int n,int t,u32*out){   // writes binom(n,t) masks
  if(t==0){out[0]=0;return;}
  if(t==n){out[0]=(n==32)?0xFFFFFFFFu:((1u<<n)-1);return;}
  u64 a=binom(n-1,t),b=binom(n-1,t-1);
  gen(n-1,t,out);
  u32*tmp=out+a;gen(n-1,t-1,tmp);
  for(u64 i=0;i<b;i++)out[a+i]=tmp[b-1-i]|(1u<<(n-1)); // placed reversed below
  // the reversal needs a copy: redo properly
}
static void gen2(int n,int t,u32*out){
  if(t==0){out[0]=0;return;}
  if(t==n){out[0]=(1u<<n)-1;return;}
  u64 a=binom(n-1,t),b=binom(n-1,t-1);
  gen2(n-1,t,out);
  u32*tmp=malloc(b*sizeof(u32));gen2(n-1,t-1,tmp);
  for(u64 i=0;i<b;i++)out[a+i]=tmp[b-1-i]|(1u<<(n-1));
  free(tmp);
}
static u64 *tx,*ty;static u32*tm;static u64 tcap;static unsigned char*tused;
static u64 hsh(u64 x){return (x*0x9E3779B97F4A7C15ULL)>>20;}
typedef struct{u64 adds;int found;u64 nT,nE;u64 entries;u64 tab_adds,enum_adds;}res_t;
// split: table side (positions base_t.., m_t bits, weight w_t), enumerated side (base_e, m_e, w_e). sgn: table holds +nT P; enumerated R = Q - nE P.
static res_t run_split(pt Q,int bt,int mt,int wt,int be,int me,int we,u32*bufT,u32*bufE){
  res_t R={0};u64 ops0=OPS;
  u64 CT=binom(mt,wt),CE=binom(me,we);
  gen2(mt,wt,bufT);
  tcap=1;while(tcap<CT*3/2+2)tcap<<=1;
  tx=malloc(tcap*8);ty=malloc(tcap*8);tm=malloc(tcap*4);tused=calloc(tcap,1);
  // table: points with masks (identity stored with x=0,y=0 flagged by y==0&&x==0 -> use special value)
  pt S=INF;u32 prev=0;
  for(u64 i=0;i<CT;i++){
    u32 m=bufT[i];
    if(i==0){S=INF;for(int j=0;j<mt;j++)if(m>>j&1)S=padd(S,PW[bt+j]);}
    else{u32 d=m^prev;u32 rem=d&prev,add=d&m;if(__builtin_popcount(d)!=2){fprintf(stderr,"gray violation\n");exit(3);}
      S=padd(S,NPW[bt+__builtin_ctz(rem)]);S=padd(S,PW[bt+__builtin_ctz(add)]);}
    prev=m;
    u64 kx=S.inf?~0ULL:S.x,ky=S.inf?0:S.y;
    u64 h=hsh(kx)&(tcap-1);while(tused[h])h=(h+1)&(tcap-1);
    tused[h]=1;tx[h]=kx;ty[h]=ky;tm[h]=m;
  }
  R.tab_adds=OPS-ops0;R.entries=CT;u64 ops1=OPS;
  // enumeration: R = Q - nE P, Gray order
  gen2(me,we,bufE);
  pt Rp=Q;prev=0;
  for(u64 i=0;i<CE;i++){
    u32 m=bufE[i];
    if(i==0){Rp=Q;for(int j=0;j<me;j++)if(m>>j&1)Rp=padd(Rp,NPW[be+j]);}
    else{u32 d=m^prev;u32 rem=d&prev,add=d&m;
      Rp=padd(Rp,PW[be+__builtin_ctz(rem)]);Rp=padd(Rp,NPW[be+__builtin_ctz(add)]);}
    prev=m;
    u64 kx=Rp.inf?~0ULL:Rp.x,ky=Rp.inf?0:Rp.y;
    u64 h=hsh(kx)&(tcap-1);
    while(tused[h]){if(tx[h]==kx&&ty[h]==ky){
        u64 nT=0,nE=0;for(int j=0;j<mt;j++)if(tm[h]>>j&1)nT|=1ULL<<(bt+j);for(int j=0;j<me;j++)if(m>>j&1)nE|=1ULL<<(be+j);
        R.found=1;R.nT=nT;R.nE=nE;goto done;}
      h=(h+1)&(tcap-1);}
  }
  done:
  R.enum_adds=OPS-ops1;R.adds=OPS-ops0;
  free(tx);free(ty);free(tm);free(tused);
  return R;
}
int main(int argc,char**argv){
  if(argc<9){fprintf(stderr,"usage\n");return 1;}
  p=strtoull(argv[1],0,10);A_=0;r=strtoull(argv[3],0,10);
  u64 Px=strtoull(argv[4],0,10),Py=strtoull(argv[5],0,10);int w=atoi(argv[6]);int trials=atoi(argv[7]);u64 seed=strtoull(argv[8],0,10);
  u64 pi=1;for(int i=0;i<6;i++)pi*=2-p*pi;pinv=-pi;u128 R1=((u128)1<<64)%p;ONE=(u64)R1;R2=(u64)(((u128)R1*R1)%p);
  pt P={tomont(Px),tomont(Py),0};
  int B=64-__builtin_clzll(r);int hL=B/2,hH=B-hL;
  // 2^j P, j<B  (B-1 doublings), counted as pre
  u64 o0=OPS;PW[0]=P;for(int j=1;j<B;j++)PW[j]=padd(PW[j-1],PW[j-1]);for(int j=0;j<B;j++)NPW[j]=pneg(PW[j]);u64 pre=OPS-o0;
  u32*bufT=malloc(binom(24,12)*4+64),*bufE=malloc(binom(24,12)*4+64);
  for(int t=0;t<trials;t++){
    sm_s=seed*0xD1B54A32D192ED03ULL^((u64)(t+1)*0x9E3779B97F4A7C15ULL);
    u64 n=0;
    while(1){ n=0;int cnt=0;while(cnt<w){int pos=splitmix()%B;if(!(n>>pos&1)){n|=1ULL<<pos;cnt++;}} if(n<r&&n>0)break; }
    u64 oq=OPS;pt Q=pmul(n,P);OPS=oq;           // instance generation not counted
    // split order: descending prior C(hL,i)*C(hH,w-i)
    int idx[64],ns=0;double pr[64];
    for(int i=0;i<=w;i++){if(i>hL||w-i>hH)continue;idx[ns]=i;pr[ns]=(double)binom(hL,i)*(double)binom(hH,w-i);ns++;}
    for(int a=0;a<ns;a++)for(int b=a+1;b<ns;b++)if(pr[b]>pr[a]){double q=pr[a];pr[a]=pr[b];pr[b]=q;int z=idx[a];idx[a]=idx[b];idx[b]=z;}
    int itrue=0;for(int j=0;j<hL;j++)if(n>>j&1)itrue++;
    u64 total=pre,tab=0,enu=0,peak=0,tot_entries=0,true_adds=0,adds_before=0;int tried=0,fnd=0;u64 nfound=0;
    for(int a=0;a<ns;a++){
      int i=idx[a];int wl=i,wh=w-i;u64 cl=binom(hL,wl),ch=binom(hH,wh);
      res_t R;
      if(cl<=ch)R=run_split(Q,0,hL,wl,hL,hH,wh,bufT,bufE);else R=run_split(Q,hL,hH,wh,0,hL,wl,bufT,bufE);
      tried++;total+=R.adds;tab+=R.tab_adds;enu+=R.enum_adds;tot_entries+=R.entries;if(R.entries>peak)peak=R.entries;
      if(i==itrue)true_adds=R.adds;
      if(R.found){fnd=1;nfound=R.nT+R.nE;break;}
      adds_before+=R.adds;
    }
    // analytic full cost over all splits (no early exit), same side choice
    u64 full=pre;for(int a=0;a<ns;a++){int i=idx[a];u64 cl=binom(hL,i),ch=binom(hH,w-i);int tl=(cl<=ch);u64 CT=tl?cl:ch,CE=tl?ch:cl;int wt=tl?i:w-i,we=tl?w-i:i;
      full+=(CT?(u64)(wt+(CT-1)*2):0)+(CE?(u64)(we+(CE-1)*2):0);}
    u64 ov=OPS;pt chk=pmul(nfound,P);u64 verify=OPS-ov;OPS=ov;
    int exact=fnd&&nfound==n;int ok=fnd&&!chk.inf&&chk.x==Q.x&&chk.y==Q.y;
    printf("{\"n\":%llu,\"w\":%d,\"found\":%llu,\"ok\":%d,\"exact\":%d,\"adds\":%llu,\"pre\":%llu,\"tab_adds\":%llu,\"enum_adds\":%llu,\"peak_entries\":%llu,\"tot_entries\":%llu,\"splits_tried\":%d,\"splits_total\":%d,\"itrue\":%d,\"true_split_adds\":%llu,\"before_true\":%llu,\"full_adds\":%llu,\"verify\":%llu,\"B\":%d}\n",n,w,nfound,ok,exact,total,pre,tab,enu,peak,tot_entries,tried,ns,itrue,true_adds,adds_before,full,verify,B);fflush(stdout);
  }
  return 0;
}
