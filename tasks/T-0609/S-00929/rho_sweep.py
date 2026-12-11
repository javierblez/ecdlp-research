import json
import json, math, random, statistics, sys
from itertools import product
random.seed(609)
def is_prime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d,s=n-1,0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def factor(n):
    fs={}
    def rec(n):
        if n==1: return
        if is_prime(n): fs[n]=fs.get(n,0)+1; return
        for q in (2,3,5,7,11,13):
            if n%q==0: fs[q]=fs.get(q,0)+1; rec(n//q); return
        while True:
            c=random.randrange(1,n); x=y=random.randrange(n); d=1
            while d==1:
                x=(x*x+c)%n; y=(y*y+c)%n; y=(y*y+c)%n; d=math.gcd(abs(x-y),n)
            if d!=n: rec(d); rec(n//d); return
    rec(n); return fs
def mult_order(a,n,fac_nm1):
    o=n-1
    for q in fac_nm1:
        while o%q==0 and pow(a,o//q,n)==1: o//=q
    return o
def phi(n,fac):
    r=n
    for q in fac: r=r//q*(q-1)
    return r
# ---- curves y^2=x^3+ax+b over F_p
def sqrt_mod(n,p):
    n%=p
    if n==0: return 0
    if pow(n,(p-1)//2,p)!=1: return None
    if p%4==3: return pow(n,(p+1)//4,p)
    q,s=p-1,0
    while q%2==0: q//=2; s+=1
    z=next(t for t in range(2,p) if pow(t,(p-1)//2,p)==p-1)
    c,r,t,m=pow(z,q,p),pow(n,(q+1)//2,p),pow(n,q,p),s
    while t!=1:
        i,tt=0,t
        while tt!=1: tt=tt*tt%p; i+=1
        bb=pow(c,1<<(m-i-1),p); r=r*bb%p; c=bb*bb%p; t=t*c%p; m=i
    return r
def eadd(P,Q,a,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        l=(3*x1*x1+a)*pow(2*y1,-1,p)%p
    else: l=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(l*l-x1-x2)%p; return (x3,(l*(x1-x3)-y1)%p)
def smul(k,P,a,p):
    R=None
    while k:
        if k&1: R=eadd(R,P,a,p)
        P=eadd(P,P,a,p); k>>=1
    return R
def rpoint(a,b,p):
    while True:
        x=random.randrange(p); y=sqrt_mod(x**3+a*x+b,p)
        if y is not None: return (x,y)
def cands(P,a,p):
    w=2*math.isqrt(p)+3; L=p+1-w; U=p+1+w; m=math.isqrt(U-L)+1
    baby={}; T=None
    for j in range(m+1):
        if j==0: baby[None]=0
        else:
            T=eadd(T,P,a,p) if j>1 else P
            if T is None: break          # point of tiny order: candidates are then resolved by intersecting several points
            baby[T]=j; baby[(T[0],(-T[1])%p)]=-j
    G=smul(2*m+1,P,a,p); S=smul(L+m,P,a,p); out=[]
    i=0
    while L+m+i*(2*m+1)-m<=U:
        if S in baby:
            out.append(L+m+i*(2*m+1)-baby[S])
        S=eadd(S,G,a,p); i+=1
    return [n for n in out if L<=n<=U]
def count_points(a,b,p):
    c=None
    for _ in range(6):
        P=rpoint(a,b,p); cs=set(cands(P,a,p)); c=cs if c is None else c&cs
        if len(c)==1: return next(iter(c))
    return None

import statistics, sys, math
MASK=(1<<64)-1
def mix64(x):
    x=(x+0x9E3779B97F4A7C15)&MASK; x=((x^(x>>30))*0xBF58476D1CE4E5B9)&MASK; x=((x^(x>>27))*0x94D049BB133111EB)&MASK
    return x^(x>>31)
def make_curve(bits):
    while True:
        p=random.getrandbits(bits)|(1<<(bits-1))|1
        if not is_prime(p) or p<=7: continue
        a=random.randrange(1,p); b=random.randrange(1,p)
        if (4*a**3+27*b*b)%p==0: continue
        N=count_points(a,b,p)
        if N and is_prime(N) and N!=p:
            return p,a,b,N,rpoint(a,b,p)
HASH={"xmod":lambda x,s,salt:x%s,
      "fib":lambda x,s,salt:(((x^salt)*0x9E3779B97F4A7C15)&MASK)>>40,    # multiplicative hash, high bits (reduced mod table size later)
      "mix":lambda x,s,salt:mix64(x^salt)}
def table_for(s,scheme):
    if scheme=="uniform": return list(range(s))
    t=[]
    for i in range(s): t+= [i]*(1+(s-i)//4)       # geometric skew
    return t
def curve_walk(p,a,r,P,s,hname,scheme,rng):
    """r-adding walk on a real curve: X <- X + M[h(x(X))], steps = number of additions until a point repeats"""
    ms=[rng.randrange(1,r) for _ in range(s)]; M=[smul(m,P,a,p) for m in ms]
    tab=table_for(s,scheme); L=len(tab); salt=rng.randrange(1,1<<62)|1; hf=HASH[hname]
    X=smul(rng.randrange(1,r),P,a,p); seen={X}; n=0
    while True:
        j=tab[hf(X[0],s,salt)%L]
        X=eadd(X,M[j],a,p); n+=1
        if X is None: return n
        if X in seen: return n
        seen.add(X)
def ideal_walk(r,s,weights,rng):
    """same walk in Z/rZ with an ideal hash (validated against curve walks); weights = partition probabilities"""
    ms=[rng.randrange(1,r) for _ in range(s)]; salt=rng.randrange(1,1<<62)|1
    cum=[]; c=0
    for w in weights: c+=w; cum.append(c)
    tot=cum[-1]; import bisect
    x=rng.randrange(r); seen={x}; n=0
    while True:
        u=(mix64(x^salt)>>11)*tot/(1<<53)
        x=(x+ms[min(bisect.bisect_right(cum,u),s-1)])%r; n+=1
        if x in seen: return n
        seen.add(x)
def stat(v):
    m=statistics.mean(v); sd=statistics.stdev(v); return m,sd/math.sqrt(len(v))
TRIALS=50
PARTS=(8,16,20,32,64)
SIZES=(20,24,28,32)
rng=random.Random(609); rows=[]
for bits in SIZES:
    p,a,b,r,P=make_curve(bits); norm=math.sqrt(math.pi*r/2)
    for s in PARTS:
        for hn in HASH:
            for sc in ("uniform","skewed"):
                if bits==32 and (hn!="mix" or sc!="uniform"): continue      # keep the 32-bit run affordable
                v=[curve_walk(p,a,r,P,s,hn,sc,rng)/norm for _ in range(TRIALS)]
                m,se=stat(v)
                rows.append({"bits":bits,"r_bits":round(math.log2(r),2),"s":s,"hash":hn,"mult":sc,"trials":TRIALS,"ratio":round(m,4),"se":round(se,4)})
        print("progress",bits,s,len(rows),file=sys.stderr,flush=True)
# ---- optimisation of partition weights with held-out evaluation (ideal-hash model in Z/rZ, r near 2^22)
def prime_near(n):
    while not is_prime(n): n+=1
    return n
R=prime_near(1<<22); NORM=math.sqrt(math.pi*R/2); opt=[]
for s in (8,16,32):
    orng=random.Random(100+s); w=[1.0]*s
    def ev(w,n,seed):
        er=random.Random(seed); return stat([ideal_walk(R,s,w,er)/NORM for _ in range(n)])
    best=ev(w,40,1)[0]
    for it in range(150):
        w2=[max(0.05,x*math.exp(orng.gauss(0,0.4))) if orng.random()<0.5 else x for x in w]
        v=ev(w2,40,1000+it)[0]
        if v<best: best,w=v,w2
    hm,hse=ev(w,300,777)       # fresh seeds: held-out re-evaluation of the selected weights
    um,use=ev([1.0]*s,300,778)
    opt.append({"s":s,"selected_ratio_in_sample":round(best,4),"heldout_ratio":round(hm,4),"heldout_se":round(hse,4),"uniform_ratio":round(um,4),"uniform_se":round(use,4)})
allr=[x["ratio"] for x in rows]; ses=[x["se"] for x in rows]
below=[x for x in rows if x["ratio"]+2*x["se"]<0.90]
w=[1/x["se"]**2 for x in rows]; pooled=sum(a_*b_ for a_,b_ in zip(w,allr))/sum(w); pooled_se=1/math.sqrt(sum(w))
res={"configs":len(rows),"min_ratio":min(rows,key=lambda x:x["ratio"]),"max_ratio":max(allr),"mean_ratio":round(statistics.mean(allr),4),
     "pooled_ratio":round(pooled,4),"pooled_se":round(pooled_se,4),"n_below_0.90_at_2se":len(below),
     "by_bits":{str(b_):round(statistics.mean(x["ratio"] for x in rows if x["bits"]==b_),3) for b_ in SIZES},
     "by_s_uniform_mix":{str(s_):round(statistics.mean(x["ratio"] for x in rows if x["s"]==s_ and x["mult"]=="uniform"),3) for s_ in PARTS},
     "optimisation":opt,"table":rows}
heldout_ok=all(o["heldout_ratio"]+2*o["heldout_se"]>=0.90 for o in opt)
res["ok"]=bool(len(below)==0 and heldout_ok and all(x["trials"]>=50 for x in rows))
print("TABLE_JSON: "+json.dumps(rows))
print(json.dumps({k:v for k,v in res.items() if k!="table"}))
print("ECDLP_RESULT_JSON: "+json.dumps({"ok":res["ok"],"configs":res["configs"],"pooled_ratio":res["pooled_ratio"],"min_ratio":res["min_ratio"]["ratio"]}))
