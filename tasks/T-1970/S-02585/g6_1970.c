/* T-1970 own G6 class-walk engine, variable w.
   E: y^2=x^3+b over F_p (p<2^48), S=[a]P+[b]Q, mu6 canonical rep
   min{x,beta*x,beta^2*x} then y<=p/2. J=256 jumps, index=hash(x)%J,
   lag2-4 fruitless-cycle escape = index+1 (deterministic class function).
   w lockstep walkers, batch inversion, DP-continuing: DB10 and DB14
   tables simultaneous on identical trajectories; record adds at each
   solve, walkers never having emitted a DP of that density, mean
   since-last-DP14. Trail cap = cap steps since last DP14 (fixed,
   w/DB independent), restart counted. No reseed on useless collision.
   Args: p b r beta lam Px Py Qx Qy J w seed cap maxadds
   Out: solved10 k10 adds10 never10 solved14 k14 adds14 never14
        mean_since14_x1000 dps10 dps14 useless10 useless14 escapes
        capped spawns degen total_adds */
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
static Pt pt_add(Pt A,Pt B){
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
#define WMAX 256
#define HIST 16
#define DPSIZE (1u<<16)
static Pt jpt[4096]; static u64 jc[4096],jd[4096];
static u64 dp_key[2][DPSIZE],dp_a[2][DPSIZE],dp_b[2][DPSIZE];
static unsigned char dp_used[2][DPSIZE];
static u64 wx[WMAX],wy[WMAX],wa[WMAX],wb[WMAX],hist[WMAX][HIST],since14[WMAX];
static int hn[WMAX],esc[WMAX],ever10[WMAX],ever14[WMAX];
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
  wx[j]=x;wy[j]=y;wa[j]=a;wb[j]=b;hn[j]=0;since14[j]=0;esc[j]=0;
  ever10[j]=0;ever14[j]=0;spawns++;
}
int main(int argc,char**argv){
  if(argc<15){fprintf(stderr,"args p b r beta lam Px Py Qx Qy J w seed cap maxadds\n");return 2;}
  int ai=1;
  Pmod=strtoull(argv[ai++],0,10); ai++;
  Rord=strtoull(argv[ai++],0,10);
  Beta=strtoull(argv[ai++],0,10); Lam=strtoull(argv[ai++],0,10);
  Beta2=mulm(Beta,Beta,Pmod); Lam2=mulm(Lam,Lam,Rord);
  Pbase.x=strtoull(argv[ai++],0,10);Pbase.y=strtoull(argv[ai++],0,10);Pbase.inf=0;
  Qbase.x=strtoull(argv[ai++],0,10);Qbase.y=strtoull(argv[ai++],0,10);Qbase.inf=0;
  int J=atoi(argv[ai++]); int W=atoi(argv[ai++]);
  u64 seed=strtoull(argv[ai++],0,10);
  u64 cap=strtoull(argv[ai++],0,10); u64 maxadds=strtoull(argv[ai++],0,10);
  rngs=seed;
  for(int i=0;i<J;i++){ u64 c=nextrand()%Rord,d=nextrand()%Rord; jc[i]=c;jd[i]=d;
    jpt[i]=pt_add(pt_mul(c,Pbase),pt_mul(d,Qbase)); }
  memset(dp_used,0,sizeof(dp_used));
  u64 adds=0,dps10=0,dps14=0,useless10=0,useless14=0,escapes=0,capped=0,degen=0;
  int solved10=0,solved14=0,never10=0,never14=0;
  u64 k10=0,k14=0,adds10=0,adds14=0,mean_since14=0;
  spawns=0;
  for(int j=0;j<W;j++) reseed(j);
  static u64 den[WMAX],pre[WMAX],invd[WMAX]; static int idx[WMAX];
  while(adds<maxadds && !(solved10&&solved14)){
    for(int j=0;j<W;j++){
      int i0=(int)(splitmix(wx[j])%(u64)J); int i=i0;
      if(esc[j]){ i=(i0+1)%J; esc[j]=0; escapes++; }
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
      wx[j]=nx;wy[j]=ny;wa[j]=ea;wb[j]=eb;since14[j]++;
      int hit=0;
      for(int L=2;L<=4;L++) if(hn[j]>=L && hist[j][(hn[j]-L)%HIST]==nx){hit=L;break;}
      hist[j][hn[j]%HIST]=nx; hn[j]++;
      if(hit) esc[j]=1;
      /* DB10 table (t=0), DB14 table (t=1); DB14 implies DB10 */
      for(int t=0;t<2;t++){
        u64 mask = t? ((1ULL<<14)-1) : ((1ULL<<10)-1);
        if((nx&mask)!=0) continue;
        if(t){ dps14++; ever14[j]=1; since14[j]=0; } else { dps10++; ever10[j]=1; }
        if(t&&solved14) continue;
        if(!t&&solved10) continue;
        u64 slot=splitmix(nx^(t?0x9E3779B9ULL:0x1234567ULL))&(DPSIZE-1);
        while(dp_used[t][slot]&&dp_key[t][slot]!=nx) slot=(slot+1)&(DPSIZE-1);
        if(dp_used[t][slot]){
          if(dp_b[t][slot]==eb){ if(t)useless14++; else useless10++; }
          else{
            u64 dbb=subm(dp_b[t][slot],eb,Rord), daa=subm(ea,dp_a[t][slot],Rord);
            u64 k=mulm(daa,invm(dbb,Rord),Rord);
            int never=0; u64 ss=0;
            for(int q=0;q<W;q++){ if(t?!ever14[q]:!ever10[q]) never++; ss+=since14[q]; }
            if(t){ solved14=1;k14=k;adds14=adds;never14=never;mean_since14=ss*1000/(u64)W; }
            else { solved10=1;k10=k;adds10=adds;never10=never; }
          }
        }else{ dp_used[t][slot]=1;dp_key[t][slot]=nx;dp_a[t][slot]=ea;dp_b[t][slot]=eb; }
      }
      if(since14[j]>cap){ capped++; reseed(j); }
      if(solved10&&solved14) break;
    }
  }
  printf("%d %llu %llu %d %d %llu %llu %d %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu\n",
    solved10,(unsigned long long)k10,(unsigned long long)adds10,never10,
    solved14,(unsigned long long)k14,(unsigned long long)adds14,never14,
    (unsigned long long)mean_since14,(unsigned long long)dps10,(unsigned long long)dps14,
    (unsigned long long)useless10,(unsigned long long)useless14,(unsigned long long)escapes,
    (unsigned long long)capped,(unsigned long long)spawns,(unsigned long long)degen,
    (unsigned long long)adds);
  return 0;
}
