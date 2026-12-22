import math, random, json, time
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

def tables(p):
    x=np.arange(p,dtype=np.int64)
    sqv=(x*x)%p
    cnt=np.bincount(sqv,minlength=p)
    return x,sqv,cnt

def gen(seed,ng=15,nj=15):
    rng=random.Random(seed); out=[]
    for kind,need in (("generic",ng),("j0",nj)):
        got=0
        while got<need:
            p=rng.randrange(1<<14,1<<17)|1
            if not is_prime(p) or p<=3: continue
            if kind=="j0":
                if p%3!=1: continue
                a=0; b=rng.randrange(1,p)
            else:
                a=rng.randrange(1,p); b=rng.randrange(1,p)
                if (4*a**3+27*b*b)%p==0: continue
            x,sqv,cnt=tables(p)
            f=(x*x%p*x+a*x+b)%p
            r=int(1+cnt[f].sum())
            if not is_prime(r) or r<1000: continue
            out.append(dict(kind=kind,p=p,a=a,b=b,r=r)); got+=1
    return out

def multiples(c):
    p,a,b,r=c['p'],c['a'],c['b'],c['r']
    x,sqv,cnt=tables(p)
    f=(x*x%p*x+a*x+b)%p
    root=np.full(p,-1,dtype=np.int64); root[sqv]=x
    x0=int(next(i for i in range(1,p) if root[f[i]]>0))
    y0=int(root[f[x0]])
    P=(x0,y0); xs=[x0]; Q=P; on_curve=lambda X,Y:(Y*Y-(X**3+a*X+b))%p==0
    assert on_curve(*P)
    for n in range(2,r):
        X,Y=Q
        if n==2:
            l=(3*x0*x0+a)*pow(2*y0,-1,p)%p
            X3=(l*l-2*x0)%p; Y3=(l*(x0-X3)-y0)%p
            Q=(X3,Y3); xs.append(X3); continue
        if X==x0:
            raise RuntimeError("hit inverse early")
        l=(Y-y0)*pow(X-x0,-1,p)%p
        X3=(l*l-X-x0)%p; Y3=(l*(X-X3)-Y)%p
        Q=(X3,Y3); xs.append(X3)
    X,Y=Q
    closes=(X==x0 and (Y+y0)%p==0)
    return np.array(xs,dtype=np.int64),closes,f,x

def M(arr,p):
    m=np.bincount(arr,minlength=p).astype(float)
    return float(np.abs(np.fft.fft(m)[1:]).max())

def run():
    t0=time.time(); cs=gen(90901); rng=np.random.default_rng(90901)
    res=[]; weil=0; wmax=0; direct_ok=True; distinct=True; ordok=True
    for c in cs:
        p,r=c['p'],c['r']
        xs,closes,f,x=multiples(c)
        ordok&=bool(closes)
        distinct&=(len(xs)==r-1 and np.bincount(xs,minlength=p).max()<=2)
        Mfull=M(xs,p)
        chi=np.where(f==0,0,np.where(np.array([pow(int(v),(p-1)//2,p) for v in f])==1,1,-1)).astype(float) if False else None
        sq=np.zeros(p,bool); sq[(x*x)%p]=True
        chi=np.where(f==0,0.0,np.where(sq[f],1.0,-1.0))
        Mdir=float(np.abs(np.fft.fft(chi)[1:]).max())
        direct_ok&=abs(Mdir-Mfull)<1e-6
        ratio=Mfull/math.sqrt(p); wmax=max(wmax,ratio)
        lp=math.log(p); row=dict(kind=c['kind'],p=p,r=r,full_ratio=ratio)
        for name,N in (("N1",r//4),("N2",int(math.isqrt(r)))):
            Mn=M(xs[:N],p)
            base=[M(rng.choice(p,N,replace=False),p) for _ in range(10)]
            den=math.sqrt(N*lp)
            row[name]=Mn/den; row[name+"_base"]=float(np.mean(base))/den
        res.append(row)
    def stats(key,kind=None):
        v=[w[key] for w in res if kind is None or w['kind']==kind]
        return dict(median=round(float(np.median(v)),4),min=round(min(v),4),max=round(max(v),4))
    ps={}
    for name in ("N1","N2"):
        ps[name]=dict(generic=stats(name,"generic"),j0=stats(name,"j0"),base_median=stats(name+"_base"),
            in_band=sum(0.75<=w[name]<=1.85 for w in res),spikes=sum(w[name]>2.5 for w in res),
            median_shift=round(stats(name,"j0")['median']/stats(name,"generic")['median']-1,4))
    out=dict(ok=True,curves=len(cs),order_closes_and_distinct=bool(ordok and distinct),direct_matches_fft=bool(direct_ok),
        weil_max_ratio=round(wmax,4),weil_all_le_3=bool(wmax<=3.0),prefix_stats=ps,no_sub_sqrt_claim=True,secs=round(time.time()-t0,1))
    print("ECDLP_RESULT_JSON:",json.dumps(out))
run()
