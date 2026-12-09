import json,math,random,sys
def isprime(n):
    if n<2:return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0:return n==q
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in(1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True
def add(p,A,B):
    if A is None:return B
    if B is None:return A
    x1,y1=A;x2,y2=B
    if x1==x2:
        if (y1+y2)%p==0:return None
        l=3*x1*x1*pow(2*y1,-1,p)%p
    else:l=(y2-y1)*pow(x2-x1,-1,p)%p
    x=(l*l-x1-x2)%p
    return (x,(l*(x1-x)-y1)%p)
def mul(p,k,A):
    R=None
    while k:
        if k&1:R=add(p,R,A)
        A=add(p,A,A);k>>=1
    return R
def sqrtmod(a,p):
    return pow(a,(p+1)//4,p) if p%4==3 else None
def gen(k,rng):
    c=1
    while True:
        c+=2;p=(1<<k)-c
        if p%3!=1 or not isprime(p):continue
        s=0;cand=set()
        while 3*s*s<=4*p:
            t2=4*p-3*s*s;t=math.isqrt(t2)
            if t*t==t2:
                for tt in (t,-t):
                    cand.add(tt)
                    for sg in(1,-1):
                        v=tt+3*s*sg
                        if v%2==0:cand.add(v//2)
                        v=tt-3*s*sg
                        if v%2==0:cand.add(v//2)
            s+=1
        cand|={-x for x in cand}
        orders=[p+1-t for t in cand]
        pr=[r for r in orders if isprime(r) and r>1000]
        if not pr:continue
        for _ in range(60):
            b=rng.randrange(1,p)
            x=rng.randrange(p);y2=(x**3+b)%p
            if pow(y2,(p-1)//2,p)!=1:continue
            y=pow(y2,(p+1)//4,p) if p%4==3 else None
            if y is None:
                break
            for r in pr:
                P=mul(p,(p+1-0)*0+ (r and 1),(x,y))
            for r in pr:
                h=None
                # find group order by testing r*pt==inf
                pt=(x,y)
                if mul(p,r,pt) is None and pt is not None:
                    return p,c,b,r,pt
        # p%4==1 fallback: skip

def cuberoot_unity(p):
    for g in range(2,p):
        b=pow(g,(p-1)//3,p)
        if b!=1:return b
def lam_for(p,r,P,beta):
    ph=(beta*P[0]%p,P[1])
    for l in range(2,r):
        pass
def find_lambda(p,r,P,beta):
    # lambda solves l^2+l+1=0 mod r; sqrt(-3) mod r via Tonelli-free search using pow if r%4==3 else brute
    d=(-3)%r
    s=None
    if r%4==3:
        s=pow(d,(r+1)//4,r)
        if s*s%r!=d:return None
    else:
        # Tonelli-Shanks
        q=r-1;e=0
        while q%2==0:q//=2;e+=1
        z=2
        while pow(z,(r-1)//2,r)!=r-1:z+=1
        m=e;c=pow(z,q,r);t=pow(d,q,r);R=pow(d,(q+1)//2,r)
        while t!=1:
            i=0;tt=t
            while tt!=1:tt=tt*tt%r;i+=1
            bb=pow(c,1<<(m-i-1),r);m=i;c=bb*bb%r;t=t*c%r;R=R*bb%r
        s=R
    for sg in(1,-1):
        l=(-1+sg*s)*pow(2,-1,r)%r
        if mul(p,l,P)==(beta*P[0]%p,P[1]):return l
    return None
def rho(p,r,P,Q,beta,lam,classes,rng,nwalk_limit=None):
    imgs=[(1,1,1)]  # (beta power mult, sign, coef mult)
    if classes:
        imgs=[(pow(beta,i,p),s,(s*pow(lam,i,r))%r) for i in range(3) for s in(1,-1)]
    def canon(R,a,b):
        x,y=R;best=None
        for bm,s,cm in imgs:
            X=x*bm%p;Y=y if s==1 else (-y)%p
            if best is None or (X,Y)<best[0]:best=((X,Y),cm)
        (X,Y),cm=best
        return (X,Y),a*cm%r,b*cm%r
    NJ=64
    jumps=[]
    for _ in range(NJ):
        u=rng.randrange(1,r);v=rng.randrange(1,r)
        jumps.append((add(p,mul(p,u,P),mul(p,v,Q)),u,v))
    sqrtr=math.sqrt(r)
    m=max(1,int(math.log2(sqrtr/16)))
    mask=(1<<m)-1
    maxlen=int(20*(1<<m))
    table={};steps=0
    while True:
        a=rng.randrange(r);b=rng.randrange(r)
        R=add(p,mul(p,a,P),mul(p,b,Q))
        if R is None:continue
        if classes:R,a,b=canon(R,a,b)
        recent=[]
        for ln in range(maxlen):
            if (R[0]&mask)==0:
                if R in table:
                    a2,b2=table[R]
                    if (a2,b2)!=(a,b) and (b-b2)%r!=0:
                        return steps,((a2-a)*pow(b-b2,-1,r))%r,len(table)
                    break
                table[R]=(a,b);break
            j=(R[0]*2654435761>>7)%NJ if False else (R[0]%NJ)
            if classes:
                if R in recent:
                    j=(R[0]>>7)%NJ;recent=[]
                else:
                    recent.append(R)
                    if len(recent)>12:recent.pop(0)
            Mj,u,v=jumps[j]
            R2=add(p,R,Mj);a=(a+u)%r;b=(b+v)%r;steps+=1
            if R2 is None:break
            R=R2
            if classes:R,a,b=canon(R,a,b)
if __name__=='__main__':
    rng=random.Random(2026);out={}
    for k in (20,24,28,30):
        res={'plain':[],'class6':[]}
        p,c,bb,r,P=gen(k,rng)
        beta=cuberoot_unity(p);lam=find_lambda(p,r,P,beta)
        assert lam is not None and (lam*lam+lam+1)%r==0
        for t in range(100):
            n=rng.randrange(1,r);Q=mul(p,n,P)
            for name,cl in(('plain',False),('class6',True)):
                st,nn,_=rho(p,r,P,Q,beta,lam,cl,rng)
                assert mul(p,nn,P)==Q
                res[name].append(st)
        mean=lambda L:sum(L)/len(L)
        out['k%d'%k]=dict(p=p,c=c,b=bb,r=r,plain_mean=round(mean(res['plain'])),class6_mean=round(mean(res['class6'])),plain_over_sqrtr=round(mean(res['plain'])/math.sqrt(r),3),class6_over_sqrtr=round(mean(res['class6'])/math.sqrt(r),3),ratio=round(mean(res['plain'])/mean(res['class6']),2))
    print(json.dumps(out))
