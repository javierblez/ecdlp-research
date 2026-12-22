import random, math, json, time
random.seed(2720)
t0=time.time()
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
def rand_prime(bits):
    while True:
        p=random.getrandbits(bits)|(1<<(bits-1))|1
        if isprime(p): return p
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
        P=add(P,P,a,p);k>>=1
    return R
def neg(P,p): return None if P is None else (P[0],(-P[1])%p)
def rand_point(a,b,p):
    while True:
        x=random.randrange(p);r=(x*x*x+a*x+b)%p
        if r==0: return (x,0)
        if pow(r,(p-1)//2,p)==1:
            if p%4==3: y=pow(r,(p+1)//4,p)
            else:
                y=None
                q=p-1;s=0
                while q%2==0:q//=2;s+=1
                z=2
                while pow(z,(p-1)//2,p)!=p-1:z+=1
                M=s;c=pow(z,q,p);t=pow(r,q,p);R=pow(r,(q+1)//2,p)
                while t!=1:
                    i=0;tt=t
                    while tt!=1: tt=tt*tt%p;i+=1
                    bb=pow(c,1<<(M-i-1),p);M=i;c=bb*bb%p;t=t*c%p;R=R*bb%p
                y=R
            return (x,y)
def cands(P,a,p,lo,hi):
    w=hi-lo+1
    m=math.isqrt(w)+1
    base=mul(lo,P,a,p)
    baby={}
    Q=None
    for j in range(m):
        key=None if Q is None else Q
        baby.setdefault(key,[]).append(j)
        Q=add(Q,P,a,p)
    mP=mul(m,P,a,p);nmP=neg(mP,p)
    out=[];G=base
    for i in range((w+m-1)//m+1):
        for j in baby.get(G,[]):
            n=lo+i*m+j
            if lo<=n<=hi: out.append(n)
        G=add(G,nmP,a,p)
    return out
def order(a,b,p):
    s=math.isqrt(p)*2+2
    lo,hi=p+1-s,p+1+s
    cs=None
    for _ in range(30):
        P=rand_point(a,b,p)
        c=set(cands(neg(P,p) if False else P,a,p,lo,hi)) if False else None
        # candidates n with nP=O: baby-step finds lo+i*m+j such that (lo+i*m+j)P=O
        c=set()
        w=hi-lo+1;m=math.isqrt(w)+1
        baby={None:[0]};Q=P
        for j in range(1,m):
            baby.setdefault(Q,[]).append(j);Q=add(Q,P,a,p)
        mP=mul(m,P,a,p);G=mul(lo,P,a,p)
        for i in range((w+m-1)//m+1):
            # (lo+i*m)P + jP = O  <=> G = -jP
            ng=neg(G,p)
            for j in baby.get(ng,[]):
                n=lo+i*m+j
                if lo<=n<=hi:c.add(n)
            G=add(G,mP,a,p)
        cs=c if cs is None else cs&c
        if len(cs)==1: return next(iter(cs))
        if not cs: return None
    return None
def lpf(n,primes):
    best=1
    for q in primes:
        if q*q>n: break
        if n%q==0:
            best=q
            while n%q==0:n//=q
    if n>1: best=max(best,n)
    return best
def sieve(n):
    s=bytearray([1])*(n+1);s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
primes=sieve(1<<14)
us=[2.0,2.5,3.0]
rho={2.0:0.30685,2.5:0.13032,3.0:0.04861}
def wilson(k,n,z=1.96):
    ph=k/n;d=1+z*z/n
    c=(ph+z*z/(2*n))/d;h=z*math.sqrt(ph*(1-ph)/n+z*z/(4*n*n))/d
    return c-h,c+h
res={}
tot={u:[0,0] for u in us}
fails=0
for bits in (24,28):
    ps=set()
    while len(ps)<20: ps.add(rand_prime(bits))
    for u in us: res[(bits,u)]=[0,0]
    for p in sorted(ps):
        done=0
        while done<200:
            a=random.randrange(p);b=random.randrange(p)
            if (4*a**3+27*b*b)%p==0: continue
            N=order(a,b,p)
            if N is None: fails+=1;continue
            done+=1
            L=lpf(N,primes) if N>0 else 1
            for u in us:
                B=int(p**(1/u)+1e-9)
                sm=1 if L<=B else 0
                res[(bits,u)][0]+=sm;res[(bits,u)][1]+=1
                tot[u][0]+=sm;tot[u][1]+=1
out={"curves_per_prime":200,"primes_per_bits":20,"order_failures":fails,"by_bits":{},"pooled":{}}
for (bits,u),(k,n) in res.items():
    out["by_bits"].setdefault(str(bits),{})[str(u)]={"k":k,"n":n,"freq":round(k/n,5)}
sup=0
for u in us:
    k,n=tot[u];f=k/n;lo,hi=wilson(k,n)
    cov=lo<=rho[u]<=hi;ratio=f/rho[u]
    inb=0.75<=ratio<=1.25
    if cov and inb: sup+=1
    out["pooled"][str(u)]={"k":k,"n":n,"freq":round(f,5),"rho":rho[u],"ratio":round(ratio,4),"wilson95":[round(lo,5),round(hi,5)],"ci_covers_rho":cov,"ratio_in_0.75_1.25":inb}
out["u_values_supported"]=sup
out["verdict"]="supports" if sup>=2 else "not_supported"
out["no_sub_sqrt_claim"]=True
out["runtime_s"]=round(time.time()-t0,1)
print("ECDLP_RESULT_JSON: "+json.dumps(out))
