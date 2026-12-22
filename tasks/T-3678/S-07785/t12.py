import random, math, json, time
from fractions import Fraction
rng=random.Random(36780)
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
        p=rng.getrandbits(bits)|(1<<(bits-1))|1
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
def sqrtmod(r,p):
    if p%4==3: return pow(r,(p+1)//4,p)
    q=p-1;s=0
    while q%2==0:q//=2;s+=1
    z=2
    while pow(z,(p-1)//2,p)!=p-1:z+=1
    M=s;c=pow(z,q,p);t=pow(r,q,p);R=pow(r,(q+1)//2,p)
    while t!=1:
        i=0;tt=t
        while tt!=1: tt=tt*tt%p;i+=1
        bb=pow(c,1<<(M-i-1),p);M=i;c=bb*bb%p;t=t*c%p;R=R*bb%p
    return R
def rand_point(a,b,p):
    while True:
        x=rng.randrange(p);r=(x*x*x+a*x+b)%p
        if r==0: return (x,0)
        if pow(r,(p-1)//2,p)==1: return (x,sqrtmod(r,p))
def cand_orders(P,a,p,lo,hi):
    w=hi-lo+1;m=math.isqrt(w)+1
    baby={None:[0]};Q=P
    for j in range(1,m):
        baby.setdefault(Q,[]).append(j);Q=add(Q,P,a,p)
    mP=mul(m,P,a,p);G=mul(lo,P,a,p);c=set()
    for i in range((w+m-1)//m+1):
        for j in baby.get(neg(G,p),[]):
            n=lo+i*m+j
            if lo<=n<=hi:c.add(n)
        G=add(G,mP,a,p)
    return c
def factor(n,primes):
    f={}
    for q in primes:
        if q*q>n: break
        while n%q==0: f[q]=f.get(q,0)+1;n//=q
    if n>1: f[n]=f.get(n,0)+1
    return f
def pt_order(P,N,a,p,primes):
    o=N
    for q in factor(N,primes):
        while o%q==0 and mul(o//q,P,a,p) is None: o//=q
    return o
def certified_order(a,b,p,primes):
    s=2*math.isqrt(p)+2
    lo,hi=p+1-s,p+1+s
    cs=None
    for _ in range(40):
        P=rand_point(a,b,p);c=cand_orders(P,a,p,lo,hi)
        cs=c if cs is None else cs&c
        if len(cs)==1: break
    if cs is None or len(cs)!=1: return None
    N=next(iter(cs))
    for _ in range(40):
        P1=rand_point(a,b,p);P2=rand_point(a,b,p)
        if mul(N,P1,a,p) is not None or mul(N,P2,a,p) is not None: return None
        o1=pt_order(P1,N,a,p,primes);o2=pt_order(P2,N,a,p,primes)
        if o1*o2//math.gcd(o1,o2)>hi-lo+1: return N
    return None
def sieve(n):
    s=bytearray([1])*(n+1);s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
primes=sieve(1<<14)
us=(2.0,2.5,3.0)
def Bof(r,u): return int(r**(1/u)+1e-9)
def lpf(n):
    best=1
    for q in primes:
        if q*q>n: break
        if n%q==0:
            best=q
            while n%q==0:n//=q
    return max(best,n) if n>1 else best
def sieved_counts(r):
    s=math.isqrt(4*r)
    s=int(2*math.sqrt(r))
    lo=-((-(r+1-s))//12);hi=(r+1+s)//12
    n=hi-lo+1
    rem=list(range(lo,hi+1));mx=[1]*n
    for q in primes:
        if q>hi: break
        st=(-lo)%q
        for i in range(st,n,q):
            v=rem[i]
            while v%q==0: v//=q
            rem[i]=v;mx[i]=q
    L=[rem[i] if rem[i]>1 else mx[i] for i in range(n)]
    return n,{u:sum(1 for x in L if x<=Bof(r,u)) for u in us}
P_list=[];
for bits in (24,28):
    ps=set()
    while len(ps)<20: ps.add(rand_prime(bits))
    P_list+=sorted(ps)
v2c={3:0,4:0,5:0};k={u:0 for u in us};ptot={u:Fraction(0) for u in us}
acc={1:[0,0],2:[0,0]};fails=0;nc=0
for p in P_list:
    n,cnt=sieved_counts(p)
    for u in us: ptot[u]+=Fraction(cnt[u],n)
    got=0
    while got<200:
        e1,e2,e3=rng.randrange(p),rng.randrange(p),rng.randrange(p)
        if len({e1,e2,e3})<3: continue
        e3=(-e1-e2)%p
        if len({e1,e2,e3})<3: continue
        a=(e1*e2+e1*e3+e2*e3)%p;b=(-e1*e2*e3)%p
        N=certified_order(a,b,p,primes)
        if N is None: fails+=1;continue
        assert N%4==0
        cl=p%3
        acc[cl][1]+=1
        if N%3: continue
        acc[cl][0]+=1
        assert N%12==0
        got+=1;nc+=1
        for e in v2c:
            if N%(1<<e)==0: v2c[e]+=1
        L=lpf(N)
        for u in us:
            if L<=Bof(p,u): k[u]+=1
base={2.0:2589,2.5:1167,3.0:473}
out={"primes":len(P_list),"curves":nc,"cert_failures":fails,"acceptance":{},"k12":{},"P12":{},"z":{},"gain":{}}
for c,(a_,t_) in acc.items(): out["acceptance"]["r_mod3=%d"%c]={"accepted":a_,"tested":t_,"rate":round(a_/t_,4) if t_ else None}
ok=True;ref=False
for u in us:
    P=ptot[u]/len(P_list);Pf=float(P)
    z=(k[u]-8000*Pf)/math.sqrt(8000*Pf*(1-Pf))
    out["k12"][str(u)]=k[u];out["P12"][str(u)]=round(Pf,5);out["z"][str(u)]=round(z,3);out["gain"][str(u)]=round(k[u]/base[u],3)
    ok=ok and -2<=z<=3
    if z<=-3: ref=True
ok=ok and k[3.0]/473>=1.30
out["frac_divisible_by_2^e"]={str(e):round(v/nc,4) for e,v in v2c.items()}
out["verdict"]="refutes" if ref else ("supports" if ok else "inconclusive")
out["no_sub_sqrt_claim"]=True
out["runtime_s"]=round(time.time()-t0,1)
print("ECDLP_RESULT_JSON: "+json.dumps(out))
