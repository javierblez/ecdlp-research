import json
import json, random, math
random.seed(630)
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


import statistics, sys, math
def kangaroo(p,P,Q,W,mu,rng,r,ct=3.0):
    """Pollard 1D kangaroo on [0,W): per attempt a fresh random jump table, a tame trap of N_t steps starting at exponent W,
    then the wild kangaroo from Q (offset d = 0). A failed attempt (wild passed the end of the trap) restarts everything with a new
    jump table (merging makes small-shift retries with the same table useless: they fall onto the failed path).
    Returns (n, tame_steps, wild_steps, attempts); all steps of all attempts are counted. Exact hash-table collision detection."""
    mbar=mu*math.sqrt(W); hi=max(2,int(round(2*mbar)))                 # jump sizes uniform in [1, hi], mean about hi/2 = mbar
    L=32; Nt=int(math.ceil(ct*mbar)); tame=0; wild=0; attempts=0
    while attempts<100:
        attempts+=1
        jumps=[rng.randrange(1,hi+1) for _ in range(L)]; JP=[smul(j,P,p) for j in jumps]
        X=smul(W,P,p); e=W; trap={X:e}
        for _ in range(Nt):
            j=X[0]%L; X=eadd(X,JP[j],p); e+=jumps[j]; trap[X]=e; tame+=1
        end_e=e; Y=Q; d=0
        while True:
            if Y in trap: return (trap[Y]-d)%r,tame,wild,attempts
            if d>end_e: break               # wild position n+d >= d is beyond the trap end: attempt failed
            j=Y[0]%L; Y=eadd(Y,JP[j],p); d+=jumps[j]; wild+=1
            if Y is None: break
    return None,tame,wild,attempts
def derived_total(W,mu,ct=3.0):
    """heuristic model: trail density 1/mbar, uniform n, tame N_t = ct*mbar steps, wild must first reach the trail (W-n)/mbar steps"""
    mbar=mu*math.sqrt(W); N=ct*mbar; q=1.0/mbar
    Ps=1-math.exp(-N*q)                                   # P(caught while the wild walks along the trail)
    Es=mbar*(1-math.exp(-N/mbar)*(1+N/mbar))/Ps           # E[steps | caught], continuous approximation
    A=W/(2*mbar)+Ps*Es+(1-Ps)*N                           # expected wild steps of one attempt
    return (N+A)/Ps                                       # failed attempts restart tame and wild with a new jump table
TR=100; rows=[]; failures=0
CONFIGS={20:(14,16),24:(14,16,18,20),28:(14,16,18,20)}
for k,ws in CONFIGS.items():
    p,b,r,P,c=find_curve_pm(k)
    for lw in ws:
        W=1<<lw
        for mu in (0.25,0.5,1.0):
            rng=random.Random(630*1000+k*100+lw*10+int(mu*4)); ops=[];att=[]
            for _ in range(TR):
                n0=rng.randrange(1,W); Q=smul(n0,P,p)
                n,ts,ws_,a=kangaroo(p,P,Q,W,mu,rng,r)
                assert n==n0 and smul(n,P,p)==Q, "unverified solve"
                ops.append(ts+ws_); att.append(a)
            m=statistics.mean(ops); se=statistics.stdev(ops)/math.sqrt(TR); der=derived_total(W,mu)
            rows.append({"k":k,"c":c,"r_bits":round(math.log2(r),2),"W_bits":lw,"mu":mu,"solves":TR,"verified":TR,
                         "mean_ops_over_sqrtW":round(m/math.sqrt(W),3),"se":round(se/math.sqrt(W),3),
                         "derived_over_sqrtW":round(der/math.sqrt(W),3),"gap_measured_minus_derived":round((m-der)/math.sqrt(W),3),
                         "mean_attempts":round(statistics.mean(att),2)})
    print("progress",k,len(rows),file=sys.stderr,flush=True)
best=min(rows,key=lambda x:x["mean_ops_over_sqrtW"])
by_mu={str(mu):round(statistics.mean(x["mean_ops_over_sqrtW"] for x in rows if x["mu"]==mu),3) for mu in (0.25,0.5,1.0)}
res={"configs":len(rows),"solves_total":sum(x["solves"] for x in rows),"all_verified":all(x["verified"]==x["solves"] for x in rows),
     "best":best,"mean_by_mu":by_mu,"mean_gap":round(statistics.mean(x["gap_measured_minus_derived"] for x in rows),3),
     "max_abs_gap":round(max(abs(x["gap_measured_minus_derived"]) for x in rows),3),"table":rows}
res["ok"]=bool(res["all_verified"] and res["configs"]==30 and all(x["solves"]>=100 for x in rows))
print("TABLE_JSON: "+json.dumps(rows))
print(json.dumps({k_:v for k_,v in res.items() if k_!="table"}))
print("ECDLP_RESULT_JSON: "+json.dumps({"ok":res["ok"],"configs":res["configs"],"solves":res["solves_total"],"best_c1d":best["mean_ops_over_sqrtW"],"mean_by_mu":by_mu}))
