import json, random, math
random.seed(599)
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
def cornacchia_3(p):
    """find (t,v) with t^2+3v^2=4p"""
    r0=sqrt_mod(-3,p)
    a,b=p,r0 if r0>p//2*0 else r0
    a,b=2*p,(r0 if r0%2==1 else p-r0)  # sqrt(-3) mod 2p of right parity
    lim=math.isqrt(4*p)
    while b>lim: a,b=b,a%b
    rem=4*p-b*b
    if rem%3: return None
    v2=rem//3; v=math.isqrt(v2)
    return (b,v) if v*v==v2 else None
# --- group law on y^2=x^3+B (a=0), affine, None = infinity
def eadd(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        l=3*x1*x1*pow(2*y1,-1,p)%p
    else: l=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(l*l-x1-x2)%p; return (x3,(l*(x1-x3)-y1)%p)
def smul(k,P,p):
    R=None
    while k:
        if k&1: R=eadd(R,P,p)
        P=eadd(P,P,p); k>>=1
    return R
def find_curve(bits):
    while True:
        p=random.getrandbits(bits)|(1<<(bits-1))|1
        if p%3!=1 or not is_prime(p): continue
        ct=cornacchia_3(p)
        if not ct: continue
        t,v=ct
        traces={t,-t,(t+3*v)//2,-(t+3*v)//2,(t-3*v)//2,-(t-3*v)//2}
        Ns=[p+1-tr for tr in traces if (p+1-tr)>0 and is_prime(p+1-tr)]
        if not Ns: continue
        N=Ns[0]
        for _ in range(60):
            b=random.randrange(1,p); 
            while True:
                x=random.randrange(p); y=sqrt_mod(x**3+b,p)
                if y is not None: break
            if smul(N,(x,y),p) is None and (x,y)!=None: return p,b,N,(x,y)

import statistics, sys
def walk_trial(p,r,P,Q,family,L=0):
    """family: ('classic',) | ('radd',L) | ('radd_neg',L). Returns (ops, n, fruitless)."""
    neg = family[0]=="radd_neg"
    if family[0]=="classic":
        # original 3-partition: x mod 3 -> add Q, double, add P
        def step(X,a,b):
            c=X[0]%3
            if c==0: return eadd(X,Q,p),a,(b+1)%r
            if c==1: return eadd(X,X,p),2*a%r,2*b%r
            return eadd(X,P,p),(a+1)%r,b
        L=3
    else:
        L=family[1]; steps=[]
        for _ in range(L):
            s,t=random.randrange(r),random.randrange(r); steps.append((s,t,eadd(smul(s,P,p),smul(t,Q,p),p)))
        def step(X,a,b):
            s,t,M=steps[X[0]%L]; return eadd(X,M,p),(a+s)%r,(b+t)%r
    ops=0; fruitless=0; esc=0
    while True:
        a,b=random.randrange(r),random.randrange(r)
        X=eadd(smul(a,P,p),smul(b,Q,p),p)
        if X is None: continue
        seen={}
        while True:
            if neg and (p-X[1])%p<X[1]: X=(X[0],(p-X[1])%p); a=(-a)%r; b=(-b)%r
            if X in seen:
                a2,b2=seen[X]
                if (b-b2)%r!=0:
                    n=(a2-a)*pow(b-b2,-1,r)%r
                    if smul(n,P,p)==Q: return ops,n,fruitless
                fruitless+=1
                if family[0]=="classic": break   # classic rho has no escape: restart the walk
                esc=(esc+1)%L; s,t,M=steps[(X[0]+esc+1)%L]; X=eadd(X,M,p); a=(a+s)%r; b=(b+t)%r; ops+=1
                if X is None: break
                continue
            seen[X]=(a,b)
            X,a,b=step(X,a,b); ops+=1
            if X is None: break
TR=20
FAM=[("classic",),("radd",8),("radd",16),("radd",32),("radd_neg",16),("radd_neg",32)]
def name(f): return f[0] if f[0]=="classic" else f"{f[0]}{f[1]}"
rows=[]
for bits in (20,24,28,32,36):
    p,b,r,P=find_curve(bits)
    row={"bits":bits,"r_bits":round(math.log2(r),2),"fam":{}}
    for f in FAM:
        ops=[];fl=[]
        for _ in range(TR):
            n=random.randrange(1,r); Q=smul(n,P,p)
            o,found,fr=walk_trial(p,r,P,Q,f); assert found==n; ops.append(o); fl.append(fr)
        base=math.sqrt(math.pi*r/2)*(1/math.sqrt(2) if f[0]=="radd_neg" else 1)
        row["fam"][name(f)]={"mean_ops":round(statistics.mean(ops)),"median_ops":round(statistics.median(ops)),
            "mean_ratio":round(statistics.mean(ops)/math.sqrt(math.pi*r/2),3),"median_ratio":round(statistics.median(ops)/math.sqrt(math.pi*r/2),3),
            "ratio_to_own_theory":round(statistics.mean(ops)/base,3),
            "fruitless_per_run":round(sum(fl)/TR,2),"fruitless_per_1e3_ops":round(1000*sum(fl)/max(1,sum(ops)),2),
            "runs_with_fruitless":sum(1 for x in fl if x>0)}
    rows.append(row); print("progress",json.dumps(row),file=sys.stderr,flush=True)
def fit(xs,ys):
    n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
    sxx=sum((x-mx)**2 for x in xs); sl=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sxx
    ic=my-sl*mx; res=sum((y-ic-sl*x)**2 for x,y in zip(xs,ys)); return sl,math.sqrt(res/(len(xs)-2)/sxx)
res={"rows":rows,"slopes":{}}
xs=[r_["r_bits"] for r_ in rows]
for f in FAM:
    sl,se=fit(xs,[math.log2(r_["fam"][name(f)]["mean_ops"]) for r_ in rows]); res["slopes"][name(f)]=[round(sl,3),round(se,3)]
res["mean_ratio_by_family"]={name(f):round(statistics.mean(r_["fam"][name(f)]["mean_ratio"] for r_ in rows),3) for f in FAM}
res["ok"]=bool(all(abs(v[0]-0.5)<0.12 for v in res["slopes"].values()))
print(json.dumps(res))
print("ECDLP_RESULT_JSON: "+json.dumps({"ok":res["ok"],"mean_ratio_by_family":res["mean_ratio_by_family"]}))
