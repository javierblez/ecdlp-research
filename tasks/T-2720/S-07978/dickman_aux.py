import math, json, random
import numpy as np

def is_prime(n):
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

def add(P,Q,a,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P;x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        l=(3*x1*x1+a)*pow(2*y1,-1,p)%p
    else:
        l=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(l*l-x1-x2)%p
    return (x3,(l*(x1-x3)-y1)%p)

def mul(k,P,a,p):
    R=None
    while k:
        if k&1: R=add(R,P,a,p)
        P=add(P,P,a,p)
        k>>=1
    return R

def rand_point(p,a,b,rng):
    while True:
        x=rng.randrange(p)
        f=(x*x*x+a*x+b)%p
        if f==0: continue
        y=pow(f,(p+1)//4,p)
        if y*y%p==f: return (x,y)

def candidates(P,a,p,lo,hi):
    m=isqrt_ceil(hi-lo+1)
    tbl={}
    R=None
    for j in range(1,m+1):
        R=add(R,P,a,p)
        if R is None: return None
        tbl[R[0]]=(j,R[1])
    mP=R
    Q=mul(lo,P,a,p)
    out=set()
    n=lo
    G=Q
    while n<=hi+m:
        if G is None:
            out.add(n)
        else:
            e=tbl.get(G[0])
            if e is not None:
                j,y=e
                if G[1]==y: out.add(n-j)
                if (G[1]+y)%p==0: out.add(n+j)
        G=add(G,mP,a,p)
        n+=m
    return {N for N in out if lo<=N<=hi}

def isqrt_ceil(n):
    r=math.isqrt(n)
    return r if r*r==n else r+1

def order_bsgs(p,a,b,rng):
    s=math.isqrt(4*p)+1
    lo=p+1-s;hi=p+1+s
    cand=None
    for _ in range(12):
        P=rand_point(p,a,b,rng)
        c=candidates(P,a,p,lo,hi)
        if c is None: continue
        cand=c if cand is None else cand&c
        if len(cand)==1: return next(iter(cand))
    return None

def naive_order(p,a,b):
    x=np.arange(p,dtype=np.int64)
    f=(x*x%p*x+a*x+b)%p
    t=-np.ones(p,dtype=np.int64)
    y=np.arange(1,p,dtype=np.int64)
    t[(y*y)%p]=1;t[0]=0
    return p+1+int(t[f].sum())

SMALL=[q for q in range(2,1<<15) if all(q%d for d in range(2,math.isqrt(q)+1))]

def largest_pf(n):
    if n<2: return 1
    big=1
    for q in SMALL:
        if q*q>n: break
        if n%q==0:
            big=q
            while n%q==0: n//=q
    if n>1: big=max(big,n)
    return big

def wilson(k,n,z=1.96):
    ph=k/n
    d=1+z*z/n
    c=(ph+z*z/(2*n))/d
    h=z*math.sqrt(ph*(1-ph)/n+z*z/(4*n*n))/d
    return c-h,c+h

def main():
    rng=random.Random(2720)
    ok=True
    for _ in range(60):
        p=rng.choice([40009,50021,60013])
        while not (is_prime(p) and p%4==3): p+=2
        a=rng.randrange(p);b=rng.randrange(p)
        if (4*a**3+27*b*b)%p==0: continue
        assert order_bsgs(p,a,b,rng)==naive_order(p,a,b)
    primes=[]
    for bits in (24,28):
        got=[]
        while len(got)<20:
            r=rng.randrange(1<<(bits-1),1<<bits)|3
            if r%4==3 and is_prime(r) and r not in got: got.append(r)
        primes+= [(bits,r) for r in got]
    rho={2.0:0.30685,2.5:0.13032,3.0:0.04861}
    cnt={u:{24:0,28:0} for u in rho}
    tot={24:0,28:0}
    fails=0
    for bits,r in primes:
        for _ in range(200):
            while True:
                a=rng.randrange(r);b=rng.randrange(r)
                if (4*a**3+27*b*b)%r!=0: break
            N=order_bsgs(r,a,b,rng)
            if N is None: fails+=1; continue
            tot[bits]+=1
            lp=largest_pf(N)
            for u in rho:
                if lp<=math.floor(r**(1.0/u)+1e-9): cnt[u][bits]+=1
    n=sum(tot.values())
    stats={}
    covered=0;inband=0;worst=0
    for u in rho:
        k=sum(cnt[u].values())
        lo,hi=wilson(k,n)
        ratio=(k/n)/rho[u]
        cov=lo<=rho[u]<=hi
        covered+=cov
        inband+=0.75<=ratio<=1.25
        worst=max(worst,abs(ratio-1))
        stats[str(u)]=dict(smooth=k,n=n,frac=round(k/n,5),rho=rho[u],ratio=round(ratio,4),wilson_lo=round(lo,5),wilson_hi=round(hi,5),ci_covers_rho=cov,
            ratio_24=round(cnt[u][24]/tot[24]/rho[u],4),ratio_28=round(cnt[u][28]/tot[28]/rho[u],4))
    out=dict(ok=True,primes=len(primes),curves=n,bsgs_failures=fails,validated_vs_naive=60,stats=stats,u_in_band=inband,u_ci_cover=covered,max_abs_rel_dev=round(worst,4),no_sub_sqrt_claim=True)
    print("ECDLP_RESULT_JSON: "+json.dumps(out))
main()
