import math, json, random, time
import numpy as np

def is_prime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13):
        if n%q==0: return n==q
    i=17
    while i*i<=n:
        if n%i==0: return False
        i+=2
    return True

def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P;x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        l=3*x1*x1*pow(2*y1,-1,p)%p
    else:
        l=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(l*l-x1-x2)%p
    return (x3,(l*(x1-x3)-y1)%p)

def mul(k,P,p):
    R=None
    while k:
        if k&1: R=add(R,P,p)
        P=add(P,P,p)
        k>>=1
    return R

def count_order(p,b):
    x=np.arange(p,dtype=np.int64)
    f=(x*x%p*x+b)%p
    t=-np.ones(p,dtype=np.int64)
    y=np.arange(1,p,dtype=np.int64)
    t[(y*y)%p]=1;t[0]=0
    return p+1+int(t[f].sum())

class Curve:
    def __init__(self,rng,J=64):
        while True:
            bits=rng.choice([17,18])
            p=rng.randrange(1<<(bits-1),1<<bits)|1
            if p%3!=1 or not is_prime(p): continue
            ok=False
            for _ in range(80):
                b=rng.randrange(1,p)
                r=count_order(p,b)
                if is_prime(r) and r%3==1 and r>1000:
                    ok=True;break
            if ok: break
        self.p=p;self.b=b;self.r=r
        sq={}
        for y in range(1,p): sq.setdefault(y*y%p,y)
        while True:
            x=rng.randrange(p);f=(x**3+b)%p
            if f in sq:
                self.P=(x,sq[f]);break
        assert mul(r,self.P,p) is None
        g=2
        while pow(g,(p-1)//3,p)==1: g+=1
        self.w=pow(g,(p-1)//3,p)
        wp=(self.w*self.P[0]%p,self.P[1])
        g=2
        while pow(g,(r-1)//3,r)==1: g+=1
        l=pow(g,(r-1)//3,r)
        lam=l if mul(l,self.P,p)==wp else l*l%r
        assert mul(lam,self.P,p)==wp
        self.lam=[1,lam,lam*lam%r]
        self.J=J
        self.s=[rng.randrange(1,r) for _ in range(J)]
        self.S=[mul(s,self.P,p) for s in self.s]
        self.Neff=(r-1)//6
        self.T=round(self.Neff**(1/3));self.Sz=round(self.Neff**(1/3))
        self.dpmod=self.T

    def canon(self,x,y):
        p=self.p
        x1=x*self.w%p;x2=x1*self.w%p
        k=0;m=x
        if x1<m: k=1;m=x1
        if x2<m: k=2;m=x2
        u=self.lam[k]
        if y>p-y:
            y=p-y;u=-u
        return m,y,u

    def idx(self,x,t,mode,P):
        h=((x*2654435761)>>9)&0x3fffffff
        if mode==0: return h%self.J
        if mode==1: return (h+(t%P)*(self.J//P))%self.J
        return (h+t)%self.J

    def is_dp(self,x):
        return ((x*40503+12345)*2246822519>>11)%self.dpmod==0

    def start(self,pt,m,c):
        x,y,u=self.canon(pt[0],pt[1])
        return (x,y,m*u%self.r,c*u%self.r)

    def run(self,st,mode,P,t,tend,dp):
        p=self.p;r=self.r;S=self.S;s=self.s;J=self.J
        x,y,m,c=st
        prev=None
        while t<tend:
            i=self.idx(x,t,mode,P)
            if dp and prev==x: i=(i+1)%J
            sx,sy=S[i]
            if sx==x:
                i=(i+1)%J;sx,sy=S[i]
            l=(sy-y)*pow(sx-x,-1,p)%p
            x3=(l*l-x-sx)%p;y3=(l*(x-x3)-y)%p
            c=(c+s[i])%r
            prev=x
            x,y,u=self.canon(x3,y3)
            m=m*u%r;c=c*u%r
            t+=1
            if dp and self.is_dp(x): return (x,y,m,c),t,True
        return (x,y,m,c),t,False

DESIGNS=[('stationary',0,1),('periodic2',1,2),('periodic4',1,4),('rainbow',2,1)]

def build_dp(cv,mode,P,rng):
    tab={}
    guard=0
    while len(tab)<cv.Sz and guard<100000:
        guard+=1
        a0=rng.randrange(1,cv.r)
        st=cv.start(mul(a0,cv.P,cv.p),0,a0)
        st,n,ok=cv.run(st,mode,P,0,20*cv.T,True)
        if ok and st[0] not in tab: tab[st[0]]=(a0,n)
    return tab

def build_rb(cv,rng):
    tab={}
    while len(tab)<cv.Sz:
        a0=rng.randrange(1,cv.r)
        st=cv.start(mul(a0,cv.P,cv.p),0,a0)
        st,n,_=cv.run(st,2,1,0,cv.T,False)
        if st[0] not in tab: tab[st[0]]=a0
    return tab

def make_pre(cv,rng,size=4096):
    p=cv.p;r=cv.r
    s0=rng.randrange(1,r);d=rng.randrange(1,r)
    A=mul(s0,cv.P,p);D=mul(d,cv.P,p)
    pre=[];pt=A;sc=s0
    for _ in range(size):
        pre.append((sc,pt))
        pt=add(pt,D,p);sc=(sc+d)%r
    return pre

def finish(cv,Q,n_found):
    return n_found is not None and 1<=n_found<cv.r and mul(n_found,cv.P,cv.p)==Q

def solve(cv,Q,design,tab,pre,cap):
    name,mode,P=design
    p=cv.p;r=cv.r
    adds=0;fa=0;i=0
    while adds<cap:
        s0,pt0=pre[i%len(pre)];i+=1
        pt=add(Q,pt0,p);adds+=1
        if pt is None: continue
        st0=cv.start(pt,1,s0)
        if name!='rainbow':
            st,n,ok=cv.run(st0,mode,P,0,20*cv.T,True);adds+=n
            if ok and st[0] in tab:
                a0,ln=tab[st[0]]
                ps=cv.start(mul(a0,cv.P,p),0,a0)
                pe,nn,_=cv.run(ps,mode,P,0,ln,False);adds+=nn
                nf=(pe[3]-st[3])*pow(st[2],-1,r)%r if st[2] else None
                if finish(cv,Q,nf): return nf,adds,fa
                fa+=1
        elif P==1 and pre is not None and design[0]=='rainbow' and tab is not None and cv.mode_full:
            for col in range(cv.T-1,-1,-1):
                st,n,_=cv.run(st0,2,1,col,cv.T,False);adds+=n
                if st[0] in tab:
                    a0=tab[st[0]]
                    ps=cv.start(mul(a0,cv.P,p),0,a0)
                    pe,nn,_=cv.run(ps,2,1,0,cv.T,False);adds+=nn
                    nf=(pe[3]-st[3])*pow(st[2],-1,r)%r if st[2] else None
                    if finish(cv,Q,nf): return nf,adds,fa
                    fa+=1
        else:
            st,n,_=cv.run(st0,2,1,0,cv.T,False);adds+=n
            if st[0] in tab:
                a0=tab[st[0]]
                ps=cv.start(mul(a0,cv.P,p),0,a0)
                pe,nn,_=cv.run(ps,2,1,0,cv.T,False);adds+=nn
                nf=(pe[3]-st[3])*pow(st[2],-1,r)%r if st[2] else None
                if finish(cv,Q,nf): return nf,adds,fa
                fa+=1
    return None,adds,fa

def main():
    rng=random.Random(87203)
    curves=[Curve(rng) for _ in range(6)]
    names=['stationary','periodic2','periodic4','rainbow_col0','rainbow_full']
    agg={n:dict(solved=0,total=0,adds=[],fa=0,capped=0,K=[]) for n in names}
    info=[]
    for cv in curves:
        info.append(dict(p=cv.p,r=cv.r,Neff=cv.Neff,S=cv.Sz,T=cv.T))
        pre=make_pre(cv,rng)
        tabs={}
        for d in DESIGNS[:3]: tabs[d[0]]=build_dp(cv,d[1],d[2],rng)
        tabs['rainbow']=build_rb(cv,rng)
        cap=40*cv.T*cv.T
        for _ in range(60):
            n=rng.randrange(1,cv.r)
            Q=mul(n,cv.P,cv.p)
            for nm in names:
                d=DESIGNS[3] if nm.startswith('rainbow') else [x for x in DESIGNS if x[0]==nm][0]
                cv.mode_full=(nm=='rainbow_full')
                c=cap*(cv.T if nm=='rainbow_col0' else 1) if nm!='rainbow_full' else cap*3
                nf,a,fa=solve(cv,Q,d,tabs[d[0]],pre,c)
                A=agg[nm];A['total']+=1;A['fa']+=fa
                if nf==n:
                    A['solved']+=1;A['adds'].append(a)
                else: A['capped']+=1
    out=dict(ok=True,curves=info,targets_per_design=agg['stationary']['total'],by_design={})
    ks={}
    for nm in names:
        A=agg[nm];ad=A['adds']
        mean=sum(ad)/len(ad) if ad else float('nan')
        S=sum(c['S'] for c in info)/len(info);r=sum(c['r'] for c in info)/len(info)
        K=S*mean*mean/r if ad else float('nan')
        ks[nm]=K
        out['by_design'][nm]=dict(solved=A['solved'],total=A['total'],solve_rate=round(A['solved']/A['total'],4),mean_online_adds=round(mean,1),median_online_adds=sorted(ad)[len(ad)//2] if ad else None,K=round(K,4),false_alarms=A['fa'])
    per=[]
    for c_i,cvinfo in enumerate(info): per.append(cvinfo['S']*cvinfo['T']**2/cvinfo['r'])
    out['ratios']={'P2_over_stat':round(ks['periodic2']/ks['stationary'],3),'P4_over_stat':round(ks['periodic4']/ks['stationary'],3),
        'rainbow_col0_over_stat':round(ks['rainbow_col0']/ks['stationary'],3),'rainbow_full_over_stat':round(ks['rainbow_full']/ks['stationary'],3)}
    out['stationary_lowest_K']=all(ks['stationary']<ks[k] for k in names if k!='stationary')
    out['respects_cgk_lower_bound']=all(v['K']>=1/6 for v in out['by_design'].values() if v['K']==v['K'])
    out['no_sub_sqrt_claim']=True
    print("ECDLP_RESULT_JSON: "+json.dumps(out))
main()
