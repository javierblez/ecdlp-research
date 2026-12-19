/* T-1960 own G6 trail-policy engine.
   Walk on mu6 canonical classes of E: y^2=x^3+b over F_p (p<2^48, u128 mulmod),
   S=[a]P+[b]Q, canonical rep: min{x,beta*x,beta^2*x}, then y<=p/2.
   16 lockstep walkers, batch inversion, J jump points, DP = low DB bits of
   canonical x zero, lag<=4 fruitless-cycle escape (different jump index),
   trail cap 8*2^DB steps without DP.
   emode 0 index+1 escape; 1 random-different escape. Trails continue after DP.
   Seed depends only on instance (policy-independent): jump table and initial
   walkers identical across policies.
   Args: p b r beta lam Px Py Qx Qy J DB seed emode maxadds capsteps
   Out: solved k adds dps entries useless escapes capped spawns degen lag2 lag34 reseed_ops */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static u64 Pmod,Rord,Beta,Beta2,Lam,Lam2;
static inline u64 mulm(u64 a,u64 b,u64 m){ return (u64)((u128)a*b % m); }
static inline u64 addm(u64 a,u64 b,u64 m){ u64 s=a+b; if(s>=m) s-=m; return s; }
static inline u64 subm(u64 a,u64 b,u64 m){ return a>=b?a-b:a+m-b; }
static u64 powm(u64 a,u64 e,u64 m){ u64 r=1%m; while(e){ if(e&1)r=mulm(r,a,m); a=mulm(a,a,m); e>>=1;} return r; }
static inline u64 invm(u64 a,u64 m){ return powm(a,m-2,m); }
typedef struct{ u64 x,y; int inf; } Pt;
static u64 reseed_ops;
static Pt pt_add(Pt A,Pt B){
  reseed_ops++;
  if(A.inf) return B; if(B.inf) return A;
  u64 lam;
  if(A.x==B.x){
    if(addm(A.y,B.y,Pmod)==0){ Pt R={0,0,1}; return R; }
    lam=mulm(mulm(3,mulm(A.x,A.x,Pmod),Pmod),invm(addm(A.y,A.y,Pmod),Pmod),Pmod);
  } else lam=mulm(subm(B.y,A.y,Pmod),invm(subm(B.x,A.x,Pmod),Pmod),Pmod);
  u64 x3=subm(subm(mulm(lam,lam,Pmod),A.x,Pmod),B.x,Pmod);
  Pt R={x3,subm(mulm(lam,subm(A.x,x3,Pmod),Pmod),A.y,Pmod),0};
  return R;
}
static Pt pt_mul(u64 k,Pt A){ Pt R={0,0,1}; while(k){ if(k&1)R=pt_add(R,A); A=pt_add(A,A); k>>=1;} return R; }
static u64 rngs;
static inline u64 splitmix(u64 x){ x+=0x9E3779B97F4A7C15ULL; x=(x^(x>>30))*0xBF58476D1CE4E5B9ULL; x=(x^(x>>27))*0x94D049BB133111EBULL; return x^(x>>31); }
static inline u64 nextrand(void){ rngs+=0x9E3779B97F4A7C15ULL; return splitmix(rngs); }
#define W 16
#define HIST 16
#define DPSIZE (1u<<18)
static Pt jpt[4096]; static u64 jc[4096],jd[4096];
static u64 dp_key[DPSIZE],dp_a[DPSIZE],dp_b[DPSIZE]; static unsigned char dp_used[DPSIZE];
static u64 wx[W],wy[W],wa[W],wb[W],hist[W][HIST],since[W];
static int hn[W],esc[W],prevhit[W]; static u64 wrng[W];
static Pt Pbase,Qbase; static u64 spawns;
static void canon(u64*x,u64*y,u64*a,u64*b){
  u64 x1=mulm(Beta,*x,Pmod),x2=mulm(Beta2,*x,Pmod); int i3=0; u64 xc=*x;
  if(x1<xc){xc=x1;i3=1;} if(x2<xc){xc=x2;i3=2;}
  if(i3){ u64 L=i3==1?Lam:Lam2; *a=mulm(*a,L,Rord); *b=mulm(*b,L,Rord); }
  if(*y>(Pmod-1)/2){ *y=Pmod-*y; *a=(Rord-*a)%Rord; *b=(Rord-*b)%Rord; }
  *x=xc;
}
static void reseed(int j){
  u64 a=nextrand()%Rord,b=nextrand()%Rord;
  Pt S=pt_add(pt_mul(a,Pbase),pt_mul(b,Qbase));
  u64 x=S.x,y=S.y; canon(&x,&y,&a,&b);
  wx[j]=x;wy[j]=y;wa[j]=a;wb[j]=b;hn[j]=0;since[j]=0;esc[j]=0;prevhit[j]=0;spawns++;
}
int main(int argc,char**argv){
  if(argc<15){fprintf(stderr,"args p b r beta lam Px Py Qx Qy J DB seed policy maxadds\n");return 2;}
  int ai=1;
  Pmod=strtoull(argv[ai++],0,10); ai++; /* b unused: a=0 curve, doubling uses 3x^2 */
  Rord=strtoull(argv[ai++],0,10);
  Beta=strtoull(argv[ai++],0,10); Lam=strtoull(argv[ai++],0,10);
  Beta2=mulm(Beta,Beta,Pmod); Lam2=mulm(Lam,Lam,Rord);
  Pbase.x=strtoull(argv[ai++],0,10);Pbase.y=strtoull(argv[ai++],0,10);Pbase.inf=0;
  Qbase.x=strtoull(argv[ai++],0,10);Qbase.y=strtoull(argv[ai++],0,10);Qbase.inf=0;
  int J=atoi(argv[ai++]); int DB=atoi(argv[ai++]);
  u64 seed=strtoull(argv[ai++],0,10); int emode=atoi(argv[ai++]);
  u64 maxadds=strtoull(argv[ai++],0,10); u64 capsteps=strtoull(argv[ai++],0,10);
  rngs=seed;
  for(int i=0;i<J;i++){ u64 c=nextrand()%Rord,d=nextrand()%Rord; jc[i]=c;jd[i]=d;
    jpt[i]=pt_add(pt_mul(c,Pbase),pt_mul(d,Qbase)); }
  u64 jump_ops=reseed_ops; reseed_ops=0;
  memset(dp_used,0,sizeof(dp_used));
  u64 cap=capsteps, dpmask=(1ULL<<DB)-1;
  u64 adds=0,dps=0,entries=0,useless=0,escapes=0,capped=0,degen=0,lag2=0,lag34=0;
  int solved=0; u64 kout=0; spawns=0;
  for(int j=0;j<W;j++){ wrng[j]=splitmix(seed^(0xE5CA9EULL+(u64)j*0x9e3779b97f4a7c15ULL)); reseed(j); }
  u64 den[W],pre[W],invd[W]; int idx[W];
  while(adds<maxadds && !solved){
    for(int j=0;j<W;j++){
      int i0=(int)(splitmix(wx[j])%(u64)J); int i=i0;
      if(esc[j]){ if(emode==0){ i=(i0+1)%J; }
        else { wrng[j]+=0x9e3779b97f4a7c15ULL;
          int d2=(int)(splitmix(wrng[j])%(u64)(J-1));
          i=(d2>=i0)?d2+1:d2; }
        esc[j]=0; escapes++; }
      idx[j]=i; den[j]=subm(jpt[i].x,wx[j],Pmod); if(den[j]==0)den[j]=1;
    }
    pre[0]=den[0]; for(int j=1;j<W;j++)pre[j]=mulm(pre[j-1],den[j],Pmod);
    u64 acc=invm(pre[W-1],Pmod);
    for(int j=W-1;j>0;j--){ invd[j]=mulm(acc,pre[j-1],Pmod); acc=mulm(acc,den[j],Pmod); }
    invd[0]=acc;
    for(int j=0;j<W;j++){
      int i=idx[j];
      if(wx[j]==jpt[i].x){ degen++; reseed(j); continue; }
      u64 lam=mulm(subm(jpt[i].y,wy[j],Pmod),invd[j],Pmod);
      u64 nx=subm(subm(mulm(lam,lam,Pmod),wx[j],Pmod),jpt[i].x,Pmod);
      u64 ny=subm(mulm(lam,subm(wx[j],nx,Pmod),Pmod),wy[j],Pmod);
      adds++;
      u64 ea=wa[j]+jc[i]; if(ea>=Rord)ea-=Rord;
      u64 eb=wb[j]+jd[i]; if(eb>=Rord)eb-=Rord;
      canon(&nx,&ny,&ea,&eb);
      wx[j]=nx;wy[j]=ny;wa[j]=ea;wb[j]=eb;since[j]++;
      int hit=0;
      for(int L=2;L<=HIST;L++) if(hn[j]>=L && hist[j][(hn[j]-L)%HIST]==nx){hit=L;break;}
      hist[j][hn[j]%HIST]=nx; hn[j]++;
      if(hit){ if(hit==2)lag2++; else if(hit<=4)lag34++; if(hit<=4)esc[j]=1; }
      prevhit[j]=hit?1:0;
      if((nx&dpmask)==0){
        dps++;
        u64 slot=splitmix(nx^0x1234567ULL)&(DPSIZE-1);
        while(dp_used[slot]&&dp_key[slot]!=nx) slot=(slot+1)&(DPSIZE-1);
        if(dp_used[slot]){
          if(dp_b[slot]==eb) useless++;
          else{
            u64 dbb=subm(dp_b[slot],eb,Rord), daa=subm(ea,dp_a[slot],Rord);
            kout=mulm(daa,invm(dbb,Rord),Rord); solved=1; break;
          }
        }else{ dp_used[slot]=1;dp_key[slot]=nx;dp_a[slot]=ea;dp_b[slot]=eb;entries++; }
        since[j]=0;
      }
      if(since[j]>cap){ capped++; reseed(j); }
    }
  }
  printf("%d %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu\n",solved,
    (unsigned long long)kout,(unsigned long long)adds,(unsigned long long)dps,
    (unsigned long long)entries,(unsigned long long)useless,(unsigned long long)escapes,
    (unsigned long long)capped,(unsigned long long)spawns,(unsigned long long)degen,
    (unsigned long long)lag2,(unsigned long long)lag34,(unsigned long long)reseed_ops);
  (void)jump_ops;
  return 0;
}
