import random, math, json, statistics
from fractions import Fraction
random.seed(3677)
def isprime(n):
    if n<2:return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0:return n==q
    d=n-1;r=0
    while d%2==0:d//=2;r+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in(1,n-1):continue
        for _ in range(r-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True
def nextprime(n):
    n+=1
    while not isprime(n):n+=1
    return n
SP=[q for q in range(2,1<<12) if isprime(q)]
def lpf(n):
    best=1
    for q in SP:
        if q*q>n:break
        if n%q==0:
            best=q
            while n%q==0:n//=q
    return max(best,n) if n>1 else best
def add(P,Q,a,p):
    if P is None:return Q
    if Q is None:return P
    x1,y1=P;x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0:return None
        l=(3*x1*x1+a)*pow(2*y1,-1,p)%p
    else:l=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(l*l-x1-x2)%p
    return (x3,(l*(x1-x3)-y1)%p)
def mul(k,P,a,p):
    R=None
    while k:
        if k&1:R=add(R,P,a,p)
        P=add(P,P,a,p);k>>=1
    return R
def sqrtmod(n,p):
    if pow(n,(p-1)//2,p)!=1:return None
    if p%4==3:return pow(n,(p+1)//4,p)
    q=p-1;s=0
    while q%2==0:q//=2;s+=1
    z=2
    while pow(z,(p-1)//2,p)!=p-1:z+=1
    m=s;c=pow(z,q,p);t=pow(n,q,p);r=pow(n,(q+1)//2,p)
    while t!=1:
        i=0;tt=t
        while tt!=1:tt=tt*tt%p;i+=1
        b=pow(c,1<<(m-i-1),p);m=i;c=b*b%p;t=t*c%p;r=r*b%p
    return r
def cands(P,a,p):
    s=math.isqrt(p);lo=p+1-2*s-2;hi=p+1+2*s+2
    m=math.isqrt(hi-lo)+1
    baby={};R=None
    for j in range(m+1):
        baby.setdefault('O' if R is None else R,j);R=add(R,P,a,p)
    mP=mul(m,P,a,p);cur=mul(lo,P,a,p);res=set();i=0
    while lo+i*m<=hi:
        key='O' if cur is None else (cur[0],(-cur[1])%p)
        if key in baby:
            M=lo+i*m+baby[key]
            if lo<=M<=hi and mul(M,P,a,p) is None:res.add(M)
        cur=add(cur,mP,a,p);i+=1
    return res
def count(a,b,p):
    cs=None;used=0
    for _ in range(20):
        while True:
            x=random.randrange(p);y=sqrtmod((x**3+a*x+b)%p,p)
            if y is not None:break
        c=cands(((x,y)),a,p)
        if not c:continue
        cs=c if cs is None else cs&c;used+=1
        if used>=2 and len(cs)==1:return next(iter(cs))
    return None
def issq(v,p):return v%p!=0 and pow(v,(p-1)//2,p)==1
US=(2.0,2.5,3.0);BASE={2.0:2589,2.5:1167,3.0:473}
primes=[]
for bits in (24,28):
    p=1<<(bits-1)
    for _ in range(20):
        p=nextprime(p+random.randrange(1,1<<(bits-3)));primes.append(p)
k8={u:0 for u in US};N=0;v2={};rates={24:[],28:[]};fail=0
ssum={u:Fraction(0) for u in US}
for p in primes:
    bits=24 if p<(1<<24) else 28
    sel=0;tried=0
    while sel<200:
        e1=random.randrange(p);e2=random.randrange(p);e3=(-e1-e2)%p
        if len({e1,e2,e3})<3:continue
        tried+=1
        es=(e1,e2,e3)
        ok=any(issq(es[i]-es[j],p) and issq(es[i]-es[k],p) for i,j,k in ((0,1,2),(1,0,2),(2,0,1)))
        if not ok:continue
        a=(e1*e2+e1*e3+e2*e3)%p;b=(-e1*e2*e3)%p
        n=count(a,b,p)
        if n is None:fail+=1;continue
        assert n%8==0
        sel+=1;N+=1
        t=(n&-n).bit_length()-1;v2[t]=v2.get(t,0)+1
        g=lpf(n)
        for u in US:
            if g<=int(p**(1/u)):k8[u]+=1
    rates[bits].append(sel/tried)
    s=2*math.isqrt(p);lo=-((-(p+1-s))//8);hi=(p+1+s)//8
    L=hi-lo+1;ls=[lpf(m) if m>1 else 1 for m in range(lo,hi+1)]
    for u in US:
        B=int(p**(1/u));ssum[u]+=Fraction(sum(1 for g in ls if g<=B),L)
out={};sup=True;ref=False
for u in US:
    P8=ssum[u]/40;mu=float(P8)*N;sd=math.sqrt(mu*(1-float(P8)))
    z=(k8[u]-mu)/sd;gain=k8[u]/BASE[u]
    out[str(u)]={"k8":k8[u],"P8":round(float(P8),5),"expected":round(mu,1),"z":round(z,2),"gain":round(gain,3)}
    if not(-2<=z<=3):sup=False
    if z<=-3:ref=True
sup=sup and k8[3.0]/473>=1.20
print("ECDLP_RESULT_JSON: "+json.dumps({"N":N,"count_failures":fail,"by_u":out,"sel_rate_median":{str(b):round(statistics.median(r),4) for b,r in rates.items()},"v2":{str(k):v for k,v in sorted(v2.items())},"supports":sup,"refutes":ref,"no_sub_sqrt_claim":True}))
