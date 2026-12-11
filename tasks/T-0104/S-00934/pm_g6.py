import json, random, math
random.seed(104)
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
def glv_setup(p,b,r,P):
    g=2
    while True:
        lam=pow(g,(r-1)//3,r)
        if lam!=1: break
        g+=1
    beta=pow(random.randrange(2,p-1),(p-1)//3,p)
    while beta==1: beta=pow(random.randrange(2,p-1),(p-1)//3,p)
    for bt in (beta,beta*beta%p):
        for lm in (lam,lam*lam%r):
            if ((bt*P[0])%p,P[1])==smul(lm,P,p): return bt,lm
    raise Exception("no matching lambda")
def glv_decompose(k,lam,r):
    # lattice L={(a,b): a+b*lam=0 mod r}; reduce basis by Euclid (Gauss-Lagrange style)
    u,v=(r,0),(-lam%r,1)
    def n2(w): return w[0]*w[0]+w[1]*w[1]
    while True:
        m=round((u[0]*v[0]+u[1]*v[1])/n2(u)); v=(v[0]-m*u[0],v[1]-m*u[1])
        if n2(v)>=n2(u): break
        u,v=v,u
    # Babai rounding of (k,0)
    det=u[0]*v[1]-u[1]*v[0]
    c1=round(k*v[1]/det); c2=round(-k*u[1]/det)
    k1=k-c1*u[0]-c2*v[0]; k2=-c1*u[1]-c2*v[1]
    return k1,k2

def rho_trial(p,r,P,Q,bt,lam,classes,L=24):
    def images(X):
        x,y=X
        if classes==1: return [(x,y,1)]
        if classes==2: return [(x,y,1),(x,(-y)%p,r-1)]
        out=[]
        for i,mult in enumerate((1,lam,lam*lam%r)):
            xi=x*pow(bt,i,p)%p
            out.append((xi,y,mult)); out.append((xi,(-y)%p,(-mult)%r))
        return out
    steps=[]
    for _ in range(L):
        s,t=random.randrange(r),random.randrange(r); steps.append((s,t,eadd(smul(s,P,p),smul(t,Q,p),p)))
    ops=0; fruitless=0; esc=0
    while True:
        a,b=random.randrange(r),random.randrange(r)
        X=eadd(smul(a,P,p),smul(b,Q,p),p)
        if X is None: continue
        seen={}
        while True:
            im=images(X); c=min(im,key=lambda w:(w[0],w[1])); a=a*c[2]%r; b=b*c[2]%r; X=(c[0],c[1])
            if X in seen:
                a2,b2=seen[X]
                if (b-b2)%r!=0:
                    n=(a2-a)*pow(b-b2,-1,r)%r
                    if smul(n,P,p)==Q: return ops,n,fruitless
                fruitless+=1
                esc=(esc+1)%L; s,t,M=steps[(X[0]+esc+1)%L]; X=eadd(X,M,p); a=(a+s)%r; b=(b+t)%r; ops+=1
                if X is None: break
                continue
            seen[X]=(a,b)
            j=X[0]%L; s,t,M=steps[j]; X=eadd(X,M,p); a=(a+s)%r; b=(b+t)%r; ops+=1
            if X is None: break
def fit(xs,ys):
    n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
    sxx=sum((x-mx)**2 for x in xs); sl=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sxx
    ic=my-sl*mx; res=sum((y-ic-sl*x)**2 for x,y in zip(xs,ys)); se=math.sqrt(res/(n-2)/sxx)
    return sl,se

def find_curve_pm(k):
    """pseudo-Mersenne p = 2^k - c with the smallest c >= 1 such that p is prime, p = 1 mod 3, and some y^2 = x^3 + b has prime order"""
    for c in range(1,10**6):
        p=(1<<k)-c
        if p%3!=1 or not is_prime(p): continue
        ct=cornacchia_3(p)
        if not ct: continue
        t,v=ct
        traces={t,-t,(t+3*v)//2,-(t+3*v)//2,(t-3*v)//2,-(t-3*v)//2}
        Ns=[p+1-tr for tr in traces if (p+1-tr)>0 and is_prime(p+1-tr) and p+1-tr!=p]
        if not Ns: continue
        N=Ns[0]
        for _ in range(60):
            b=random.randrange(1,p)
            while True:
                x=random.randrange(p); y=sqrt_mod(x**3+b,p)
                if y is not None: break
            if smul(N,(x,y),p) is None: return p,b,N,(x,y),c
    raise Exception("no curve")

import statistics, sys
TR=20; rows=[]
for k in (20,24,28,32,36):
    p,b,r,P,c=find_curve_pm(k); bt,lam=glv_setup(p,b,r,P)
    row={"k":k,"c":c,"c_bits":c.bit_length(),"p":p,"r_bits":round(math.log2(r),2),"r_ne_p":r!=p,"trials":TR}
    for cl in (1,6):
        ops=[]
        for _ in range(TR):
            n=random.randrange(1,r); Q=smul(n,P,p)
            o,found,f=rho_trial(p,r,P,Q,bt,lam,cl); assert found==n and smul(n,P,p)==Q; ops.append(o)
        m=statistics.mean(ops)
        row[f"c{cl}"]={"mean_ops":round(m),"rel_se":round(statistics.stdev(ops)/math.sqrt(TR)/m,3),"ratio":round(m/math.sqrt(math.pi*r/(2*cl)),3)}
    row["speedup_6_vs_1"]=round(row["c1"]["mean_ops"]/row["c6"]["mean_ops"],3)
    rows.append(row); print("progress",json.dumps(row),file=sys.stderr,flush=True)
xs=[x["r_bits"] for x in rows]; res={"rows":rows}
for cl in (1,6):
    sl,se=fit(xs,[math.log2(x[f"c{cl}"]["mean_ops"]) for x in rows]); res[f"slope_c{cl}"]=[round(sl,3),round(se,3)]
res["pooled_speedup_6_vs_1"]=round(sum(x["c1"]["mean_ops"] for x in rows)/sum(x["c6"]["mean_ops"] for x in rows),3)
res["ok"]=bool(all(x["r_ne_p"] for x in rows) and abs(res["slope_c6"][0]-0.5)<0.12 and 1.8<res["pooled_speedup_6_vs_1"]<3.2)
print(json.dumps(res)); print("ECDLP_RESULT_JSON: "+json.dumps({"ok":res["ok"],"slope_c6":res["slope_c6"][0],"pooled_speedup":res["pooled_speedup_6_vs_1"]}))
