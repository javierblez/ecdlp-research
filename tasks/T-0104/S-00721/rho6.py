import random, json, math, sys
def isprime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P;x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        l=3*x1*x1*pow(2*y1,-1,p)%p
    else: l=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(l*l-x1-x2)%p
    return (x3,(l*(x1-x3)-y1)%p)
def mul(k,P,p):
    R=None
    while k:
        if k&1: R=add(R,P,p)
        P=add(P,P,p);k>>=1
    return R
def sqrtmod(a,p):
    return pow(a,(p+1)//4,p) if p%4==3 else None
def rand_pt(b,p,rng):
    while True:
        x=rng.randrange(p);v=(x**3+b)%p
        if pow(v,(p-1)//2,p)==1:
            # Tonelli-Shanks
            q=p-1;s=0
            while q%2==0:q//=2;s+=1
            z=2
            while pow(z,(p-1)//2,p)!=p-1:z+=1
            m=s;c=pow(z,q,p);t=pow(v,q,p);r=pow(v,(q+1)//2,p)
            while t!=1:
                i=0;tt=t
                while tt!=1: tt=tt*tt%p;i+=1
                bb=pow(c,1<<(m-i-1),p);m=i;c=bb*bb%p;t=t*c%p;r=r*bb%p
            return (x,r)
def make_curve(k,rng):
    c=1
    while True:
        c+=2;p=2**k-c
        if p%3!=1 or not isprime(p): continue
        for _ in range(30):
            b=rng.randrange(1,p);P=rand_pt(b,p,rng)
            # candidate traces from 4p=A^2+3B^2
            cands=set()
            B=0
            while 3*B*B<=4*p:
                A2=4*p-3*B*B;A=math.isqrt(A2)
                if A*A==A2:
                    for sa in (A,-A):
                        for sb in (B,-B):
                            for t in ((sa+3*sb),(sa-3*sb)):
                                if t%2==0: cands.add(t//2)
                            cands.add(sa)
                B+=1
            N=[p+1-t for t in cands if mul(p+1-t,P,p) is None]
            if len(N)==1 and isprime(N[0]): return p,c,b,N[0]
            break
def run(k,seed,trials):
    rng=random.Random(seed)
    p,c,b,r=make_curve(k,rng)
    # generator
    P=rand_pt(b,p,rng)
    beta=pow(rng.choice([g for g in range(2,50) if pow(g,(p-1)//3,p)!=1]),(p-1)//3,p)
    lam=None
    for l in range(0):pass
    # lambda: find via phi(P)=[lam]P by solving root of l^2+l+1 mod r
    def sqrt_r(a):
        # Tonelli for general r
        a%=r
        if pow(a,(r-1)//2,r)!=1: return None
        q=r-1;s=0
        while q%2==0:q//=2;s+=1
        z=2
        while pow(z,(r-1)//2,r)!=r-1:z+=1
        m=s;cc=pow(z,q,r);t=pow(a,q,r);R=pow(a,(q+1)//2,r)
        while t!=1:
            i=0;tt=t
            while tt!=1: tt=tt*tt%r;i+=1
            bb=pow(cc,1<<(m-i-1),r);m=i;cc=bb*bb%r;t=t*cc%r;R=R*bb%r
        return R
    sq=sqrt_r(-3);i2=pow(2,-1,r)
    lam=None
    for l in ((-1+sq)*i2%r,(-1-sq)*i2%r):
        if mul(l,P,p)==(beta*P[0]%p,P[1]): lam=l
    if lam is None:
        beta=beta*beta%p
        for l in ((-1+sq)*i2%r,(-1-sq)*i2%r):
            if mul(l,P,p)==(beta*P[0]%p,P[1]): lam=l
    assert lam is not None and (lam*lam+lam+1)%r==0
    b2=beta*beta%p
    res={}
    for mode in ('plain','class6'):
        counts=[]
        for t in range(trials):
            n=rng.randrange(1,r);Q=mul(n,P,p)
            ops=0;shared={'dp':{},'steps':None}
            while True:
                ok,o=rho(p,r,P,Q,beta,b2,lam,mode,random.Random(rng.random()),shared)
                ops+=o
                if ok is not None:
                    assert ok==n and mul(ok,P,p)==Q,(ok,n)
                    break
                if ops>400*math.sqrt(r): ops=-1;break
            counts.append(ops)
            fails=sum(1 for c_ in counts if c_<0)
        good=[c_ for c_ in counts if c_>0];res[mode]=sum(good)/len(good);res[mode+'_fail']=len(counts)-len(good)
    return dict(k=k,p=p,c=c,b=b,r=r,mean_ops_plain=res['plain'],mean_ops_class6=res['class6'],fails=[res['plain_fail'],res['class6_fail']],
                ratio=res['plain']/res['class6'],pred_plain=math.sqrt(math.pi*r/2),trials=trials)
def rho(p,r,P,Q,beta,b2,lam,mode,rng,shared):
    L=512
    if shared['steps'] is None:
        st=[]
        for _ in range(L):
            a=rng.randrange(1,r);bq=rng.randrange(1,r)
            st.append((add(mul(a,P,p),mul(bq,Q,p),p),a,bq))
        shared['steps']=st
    steps=shared['steps'];cap=10**9
    lam2=lam*lam%r
    def canon(pt,a,bq):
        x,y=pt
        best=None
        for i,xx in enumerate((x,beta*x%p,b2*x%p)):
            f=(1,lam,lam2)[i]
            for s in (1,-1):
                yy=y if s==1 else (-y)%p
                key=(xx,yy)
                if best is None or key<best[0]:
                    best=(key,(a*f*s)%r,(bq*f*s)%r)
        return best
    a=rng.randrange(r);bq=rng.randrange(r)
    pt=add(mul(a,P,p),mul(bq,Q,p),p)
    if pt is None: return None,1
    dp=shared['dp']
    ops=0;mask=(1<<max(1,int(math.log2(math.sqrt(r))/2)))-1
    start=(pt,a,bq)
    if mode=='class6':
        k_,a,bq=canon(pt,a,bq);pt=k_
    local=0
    while ops<cap:
        j=pt[0]%L
        S,sa,sb=steps[j]
        pt=add(pt,S,p);a=(a+sa)%r;bq=(bq+sb)%r;ops+=1;local+=1
        if pt is None: return None,ops
        if mode=='class6':
            pt,a,bq=canon(pt,a,bq)
        if (pt[0]&mask)==0:
            if pt in dp:
                a0,b0=dp[pt]
                if mode=='plain' and (b0-bq)%r!=0 or mode=='class6' and (b0-bq)%r!=0:
                    return ((a-a0)*pow(b0-bq,-1,r))%r,ops
                return None,ops
            dp[pt]=(a,bq);local=0
        elif local>8*(mask+1): return None,ops
    return None,ops
if __name__=='__main__':
    out=[run(k,1000+k,int(sys.argv[2]) if len(sys.argv)>2 else 20) for k in map(int,sys.argv[1].split(','))]
    print(json.dumps({'ok':all(o['ratio']>0 for o in out),'runs':out}))
