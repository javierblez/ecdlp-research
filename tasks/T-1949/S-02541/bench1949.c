// T-1949: negation-map (A=2) shared-table multi-target DP rho.
// Point = aP + v*Q_i, v in {0 tame, +-1 wild}; canonical {W,-W} rep (y lower
// half), sign folded into (a,v). J=256 jump points s_j*P, index = top byte of
// hash(x_can), index+1 escape on cycle lags 2-4, W=32 walkers (16 tame,
// 16 wild spread over m targets), batch inversion, DP low DB bits of x_can.
// Args: p r Px Py db seed m Q1x Q1y ... Qmx Qmy
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint64_t Pmod,Rmod;
static inline uint64_t mulp(uint64_t a,uint64_t b){return (uint64_t)(((unsigned __int128)a*b)%Pmod);}
static inline uint64_t mulr(uint64_t a,uint64_t b){return (uint64_t)(((unsigned __int128)a*b)%Rmod);}
static inline uint64_t addp(uint64_t a,uint64_t b){uint64_t s=a+b;if(s>=Pmod)s-=Pmod;return s;}
static inline uint64_t subp(uint64_t a,uint64_t b){return a>=b?a-b:a+Pmod-b;}
static inline uint64_t addr(uint64_t a,uint64_t b){uint64_t s=a+b;if(s>=Rmod)s-=Rmod;return s;}
static inline uint64_t subr(uint64_t a,uint64_t b){return a>=b?a-b:a+Rmod-b;}
static uint64_t modinv(uint64_t a,uint64_t mod){
    int64_t t=0,newt=1;uint64_t r=mod,newr=a;
    while(newr){uint64_t q=r/newr;int64_t tmp=(int64_t)((__int128)t-(__int128)q*newt);
        t=newt;newt=tmp;uint64_t tmp2=r-q*newr;r=newr;newr=tmp2;}
    if(t<0)t+=(int64_t)mod;return (uint64_t)t;
}
static uint64_t splitmix64(uint64_t x){
    x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
typedef struct{uint64_t X,Y,Z;} Jac;
static Jac jac_double(Jac A){
    if(A.Z==0||A.Y==0){Jac I={0,1,0};return I;}
    uint64_t YY=mulp(A.Y,A.Y),S=mulp(4,mulp(A.X,YY)),M=mulp(3,mulp(A.X,A.X));
    uint64_t X3=subp(mulp(M,M),addp(S,S));
    uint64_t Y3=subp(mulp(M,subp(S,X3)),mulp(8,mulp(YY,YY)));
    uint64_t Z3=mulp(2,mulp(A.Y,A.Z));Jac R={X3,Y3,Z3};return R;
}
static Jac jac_add_affine(Jac A,uint64_t x2,uint64_t y2){
    if(A.Z==0){Jac R={x2,y2,1};return R;}
    uint64_t Z1Z1=mulp(A.Z,A.Z),U2=mulp(x2,Z1Z1),S2=mulp(y2,mulp(A.Z,Z1Z1));
    uint64_t H=subp(U2,A.X),Rr=subp(S2,A.Y);
    if(H==0){if(Rr==0)return jac_double(A);Jac I={0,1,0};return I;}
    uint64_t HH=mulp(H,H),HHH=mulp(H,HH),X1HH=mulp(A.X,HH);
    uint64_t X3=subp(subp(mulp(Rr,Rr),HHH),addp(X1HH,X1HH));
    uint64_t Y3=subp(mulp(Rr,subp(X1HH,X3)),mulp(A.Y,HHH));
    uint64_t Z3=mulp(A.Z,H);Jac R={X3,Y3,Z3};return R;
}
static uint64_t Px,Py;
static int shamir2(uint64_t a,uint64_t b,uint64_t qx,uint64_t qy,uint64_t*ox,uint64_t*oy){
    Jac R={0,1,0};uint64_t ab=a|b;if(!ab)return 0;
    int top=63-__builtin_clzll(ab);
    for(int i=top;i>=0;i--){R=jac_double(R);
        if((a>>i)&1)R=jac_add_affine(R,Px,Py);
        if((b>>i)&1)R=jac_add_affine(R,qx,qy);}
    if(R.Z==0)return 0;
    uint64_t iz=modinv(R.Z,Pmod),iz2=mulp(iz,iz);
    *ox=mulp(R.X,iz2);*oy=mulp(R.Y,mulp(iz2,iz));return 1;
}
#define J 256
#define W 64
#define MAXM 16
static uint64_t JumpX[J],JumpY[J],JumpA[J];
static uint64_t Qx_[MAXM],Qy_[MAXM],sol[MAXM];static int solved_[MAXM],Mglob;
typedef struct{uint64_t x,y,a;int v,target;uint64_t rng,hist[4],since_dp,trail;} Walker;
static void start_walker(Walker*w){
    while(1){
        uint64_t a=1+splitmix64(w->rng+=0x9e3779b97f4a7c15ULL)%(Rmod-2);
        uint64_t x,y;
        if(w->target<0){ if(!shamir2(a,0,0,0,&x,&y))continue; w->v=0; }
        else { if(!shamir2(a,1,Qx_[w->target],Qy_[w->target],&x,&y))continue; w->v=1; }
        w->x=x;w->y=y;w->a=a;w->since_dp=0;w->trail=0;
        for(int i=0;i<4;i++)w->hist[i]=UINT64_MAX;
        return;
    }
}
typedef struct{uint64_t key,a;int v,target;} DPEnt;
// relation: a1 + v1 n_i = a2 + v2 n_j
typedef struct{int i,j,v1,v2;uint64_t a1,a2;} Rel;
static Rel rels[100000];static int nrel=0,nsolved=0;
static void propagate(void){
    int changed=1;
    while(changed){changed=0;
        for(int t=0;t<nrel;t++){
            Rel*R=&rels[t];
            if(solved_[R->i]&&!solved_[R->j]){
                // v2 n_j = a1-a2+v1 n_i ; v2 = +-1 so divide = multiply
                uint64_t rhs=addr(subr(R->a1,R->a2), R->v1>0?sol[R->i]:(sol[R->i]?Rmod-sol[R->i]:0));
                solved_[R->j]=1;sol[R->j]=R->v2>0?rhs:(rhs?Rmod-rhs:0);nsolved++;changed=1;
            }else if(solved_[R->j]&&!solved_[R->i]){
                uint64_t rhs=addr(subr(R->a2,R->a1), R->v2>0?sol[R->j]:(sol[R->j]?Rmod-sol[R->j]:0));
                solved_[R->i]=1;sol[R->i]=R->v1>0?rhs:(rhs?Rmod-rhs:0);nsolved++;changed=1;
            }
        }
    }
}
static void set_solved(int i,uint64_t n){
    if(solved_[i])return; solved_[i]=1;sol[i]=n;nsolved++;
    propagate();
}
int main(int argc,char**argv){
    if(argc<8){fprintf(stderr,"argc\n");return 2;}
    Pmod=strtoull(argv[1],0,10);Rmod=strtoull(argv[2],0,10);
    Px=strtoull(argv[3],0,10);Py=strtoull(argv[4],0,10);
    int db=atoi(argv[5]);uint64_t seed=strtoull(argv[6],0,10);Mglob=atoi(argv[7]);
    if(argc!=8+2*Mglob){fprintf(stderr,"argc m\n");return 2;}
    for(int i=0;i<Mglob;i++){Qx_[i]=strtoull(argv[8+2*i],0,10);Qy_[i]=strtoull(argv[9+2*i],0,10);}
    for(int j=0;j<J;j++){
        uint64_t s=splitmix64(seed^(0x4a554d50ULL+(uint64_t)j*0x100000001b3ULL));
        uint64_t a=1+splitmix64(s)%(Rmod-2);JumpA[j]=a;
        if(!shamir2(a,0,0,0,&JumpX[j],&JumpY[j])){fprintf(stderr,"jump id\n");return 3;}
    }
    Walker ws[W];
    int ntame=(int)lround(W/(1.0+sqrt((double)Mglob)));
    for(int i=0;i<W;i++){
        ws[i].rng=splitmix64(seed^(0x57414c4bULL+(uint64_t)i*0x9e3779b97f4a7c15ULL));
        ws[i].target=(i<ntame)?-1:(i-ntame)%Mglob;
        start_walker(&ws[i]);
    }
    int dpsz=1<<19;DPEnt*dp=calloc(dpsz,sizeof(DPEnt));
    uint64_t dpmask=(1ULL<<db)-1;
    double sqrtr=sqrt((double)Rmod);
    uint64_t global_cap=(uint64_t)(80.0*sqrtr);
    uint64_t trail_cap=20ULL*(1ULL<<db);
    uint64_t additions=0,cycles=0,escapes=0,dp_count=0,dp_stored=0,useless=0,restarts=0,collisions=0;
    uint64_t dx[W],dy[W],pref[W],invdx[W],xcan[W],ycan[W],acan[W];
    int jidx[W],vcan[W];
    while(nsolved<Mglob && additions<global_cap){
        for(int i=0;i<W;i++){
            Walker*w=&ws[i];
            uint64_t xc=w->x;
            int neg=(w->y>Pmod-w->y);
            uint64_t yc=neg?Pmod-w->y:w->y;
            uint64_t a=neg?(w->a?Rmod-w->a:0):w->a;
            int v=neg?-w->v:w->v;
            xcan[i]=xc;ycan[i]=yc;acan[i]=a;vcan[i]=v;
            int cyc=0;
            for(int lag=1;lag<=3;lag++)if(w->hist[lag]==xc){cyc=1;break;}
            if(cyc)cycles++;
            if((xc&dpmask)==0){
                dp_count++;w->since_dp=0;
                uint64_t h=splitmix64(xc^0x4450ULL)&(dpsz-1);
                while(dp[h].key!=0 && dp[h].key!=xc+1)h=(h+1)&(dpsz-1);
                if(dp[h].key==0){dp[h].key=xc+1;dp[h].a=a;dp[h].v=v;dp[h].target=w->target;dp_stored++;}
                else{
                    collisions++;
                    int t1=dp[h].target,t2=w->target,v1=dp[h].v,v2=v;
                    uint64_t a1=dp[h].a,a2=a;
                    if(t1<0&&t2<0){useless++;}
                    else if(t1<0){ // a1 = a2+v2 n_t2
                        uint64_t rhs=subr(a1,a2);
                        set_solved(t2, v2>0?rhs:(rhs?Rmod-rhs:0));
                    }else if(t2<0){ // a1+v1 n_t1 = a2
                        uint64_t rhs=subr(a2,a1);
                        set_solved(t1, v1>0?rhs:(rhs?Rmod-rhs:0));
                    }else if(t1==t2){
                        if(v1==v2)useless++;
                        else{ // (v1-v2)n = a2-a1, v1-v2=+-2
                            uint64_t rhs=subr(a2,a1);
                            uint64_t n=mulr(rhs,modinv(v1-v2>0?2:Rmod-2,Rmod));
                            set_solved(t1,n);
                        }
                    }else{
                        if(nrel<100000){rels[nrel++]=(Rel){t1,t2,v1,v2,a1,a2};}
                        propagate();
                    }
                }
            }
            int idx=(int)((xc*0x9E3779B97F4A7C15ULL)>>56);
            if(cyc){idx=(idx+1)&255;escapes++;}
            jidx[i]=idx;
            dx[i]=subp(JumpX[idx],xc);dy[i]=subp(JumpY[idx],yc);
            if(dx[i]==0){
                idx=(idx+1)&255;jidx[i]=idx;escapes++;
                dx[i]=subp(JumpX[idx],xc);dy[i]=subp(JumpY[idx],yc);
                if(dx[i]==0){dx[i]=1;dy[i]=0;}
            }
            w->hist[3]=w->hist[2];w->hist[2]=w->hist[1];w->hist[1]=w->hist[0];w->hist[0]=xc;
        }
        if(nsolved>=Mglob)break;
        pref[0]=dx[0];
        for(int i=1;i<W;i++)pref[i]=mulp(pref[i-1],dx[i]);
        uint64_t inv=modinv(pref[W-1],Pmod);
        for(int i=W-1;i>0;i--){invdx[i]=mulp(inv,pref[i-1]);inv=mulp(inv,dx[i]);}
        invdx[0]=inv;
        for(int i=0;i<W;i++){
            int j=jidx[i];
            uint64_t lam=mulp(dy[i],invdx[i]);
            uint64_t x3=subp(subp(mulp(lam,lam),xcan[i]),JumpX[j]);
            uint64_t y3=subp(mulp(lam,subp(xcan[i],x3)),ycan[i]);
            ws[i].x=x3;ws[i].y=y3;
            ws[i].a=addr(acan[i],JumpA[j]);ws[i].v=vcan[i];
            additions++;ws[i].since_dp++;ws[i].trail++;
            if(ws[i].trail>trail_cap){restarts++;start_walker(&ws[i]);}
        }
    }
    int verified=0;
    for(int i=0;i<Mglob;i++)if(solved_[i]){
        uint64_t vx,vy;
        if(shamir2(sol[i],0,0,0,&vx,&vy)&&vx==Qx_[i]&&vy==Qy_[i])verified++;
    }
    printf("{\"solved\":%d,\"verified\":%d,\"additions\":%llu,\"dp_count\":%llu,\"dp_stored\":%llu,\"collisions\":%llu,\"useless\":%llu,\"cycles\":%llu,\"escapes\":%llu,\"restarts\":%llu,\"relations\":%d,\"ks\":[",
        nsolved,verified,(unsigned long long)additions,(unsigned long long)dp_count,(unsigned long long)dp_stored,
        (unsigned long long)collisions,(unsigned long long)useless,(unsigned long long)cycles,
        (unsigned long long)escapes,(unsigned long long)restarts,nrel);
    for(int i=0;i<Mglob;i++)printf("%s%llu",i?",":"",(unsigned long long)(solved_[i]?sol[i]:0));
    printf("]}\n");
    return (nsolved==Mglob&&verified==Mglob)?0:4;
}
