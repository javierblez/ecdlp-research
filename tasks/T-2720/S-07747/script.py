import random, math, json, sys, time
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
def primerange(lo,hi):
    return [q for q in range(lo,hi) if isprime(q)]
random.seed(20261222)
RHO={2.0:0.30685,2.5:0.13032,3.0:0.04861}
SP=list(primerange(2,1<<15))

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

def randpoint(a,b,p):
    while True:
        x=random.randrange(p);y=sqrtmod((x**3+a*x+b)%p,p)
        if y is not None:return (x,y)

def order_candidates(P,a,p):
    lo=p+1-2*math.isqrt(p)-2;hi=p+1+2*math.isqrt(p)+2
    m=math.isqrt(hi-lo)+1
    baby={};R=None
    for j in range(m+1):
        if R is None: baby.setdefault('O',j)
        else: baby.setdefault(R,j)
        R=add(R,P,a,p)
    mP=mul(m,P,a,p)
    neg=None if mP is None else (mP[0],(-mP[1])%p)
    sols=[]
    G=mul(lo,P,a,p)
    # find M=lo+i*m+... : M*P=O  <=> (lo+t)P=O ; write t=i*m+j
    for i in range(0,(hi-lo)//m+2):
        base=add(G,mul(i*m,P,a,p) if False else None,a,p) if False else None
    cur=G
    step=mP
    res=[]
    i=0
    while lo+i*m<=hi:
        key='O' if cur is None else (cur[0],(-cur[1])%p)
        if key in baby:
            j=baby[key]
            M=lo+i*m+j
            if lo<=M<=hi and mul(M,P,a,p) is None:res.append(M)
        cur=add(cur,step,a,p) if True else cur
        i+=1
    return sorted(set(res))

def count(a,b,p):
    lo=p+1-2*math.isqrt(p)-2;hi=p+1+2*math.isqrt(p)+2
    cands=None
    for _ in range(12):
        P=randpoint(a,b,p)
        c=order_candidates(P,a,p)
        if not c:continue
        # candidates are multiples of ord(P); take ord via gcd structure
        if len(c)==1:return c[0]
        g=0
        for x in c:g=math.gcd(g,x)
        cands=set(c) if cands is None else cands&set(c)
        if len(cands)==1:return next(iter(cands))
    return None

def smooth(N,B):
    for q in SP:
        if q>B:break
        while N%q==0:N//=q
        if N==1:return True
    return N==1 or (N<=B)

def run(nper,bits_list,ncurves):
    t0=time.time()
    stats={u:[0,0] for u in RHO}
    fail=0;per={}
    for bits in bits_list:
        p=1<<(bits-1)
        for _ in range(nper):
            p=nextprime(p+random.randrange(1,1<<(bits-3)))
            for _ in range(ncurves):
                while True:
                    a=random.randrange(p);b=random.randrange(p)
                    if (4*a**3+27*b*b)%p:break
                N=count(a,b,p)
                if N is None:fail+=1;continue
                for u in RHO:
                    B=int(p**(1/u))
                    stats[u][1]+=1
                    if smooth(N,B):stats[u][0]+=1
        per[bits]=time.time()-t0
    return stats,fail,time.time()-t0

def wilson(k,n,z=1.96):
    ph=k/n;d=1+z*z/n
    c=(ph+z*z/(2*n))/d;h=z*math.sqrt(ph*(1-ph)/n+z*z/(4*n*n))/d
    return c-h,c+h

if __name__=="__main__":
    nper=int(sys.argv[1]) if len(sys.argv)>1 else 20
    nc=int(sys.argv[2]) if len(sys.argv)>2 else 200
    stats,fail,t=run(nper,[24,28],nc)
    out={}
    cover=0;within=0
    for u,(k,n) in stats.items():
        lo,hi=wilson(k,n);r=k/n/RHO[u]
        cv=lo<=RHO[u]<=hi;wi=0.75<=r<=1.25
        cover+=cv;within+=wi
        out[str(u)]={"k":k,"n":n,"emp":round(k/n,5),"rho":RHO[u],"ratio":round(r,3),"wilson":[round(lo,5),round(hi,5)],"ci_covers_rho":cv,"ratio_in_band":wi}
    res={"by_u":out,"ci_cover_count":cover,"band_count":within,"count_failures":fail,"seconds":round(t,1),"no_sub_sqrt_claim":True}
    print("ECDLP_RESULT_JSON: "+json.dumps(res))
