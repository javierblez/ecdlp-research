import random, math, json, statistics, sys
def isprime(n):
    if n<2:return False
    i=2
    while i*i<=n:
        if n%i==0:return False
        i+=1
    return True
def primes_for(bits,seed):
    rng=random.Random(seed*100+bits);lo=1<<(bits-1);hi=(1<<bits)-1
    ps=[]
    while len(ps)<8:
        p=rng.randrange(lo,hi)|1
        if isprime(p) and p not in ps:ps.append(p)
    return sorted(ps)
def lam2(S,r,sym):
    T=[math.cos(2*math.pi*j/r) for j in range(r)];Ts=[math.sin(2*math.pi*j/r) for j in range(r)]
    best=0.0
    if sym:
        for k in range(1,(r-1)//2+1):
            c=0.0
            for a in S:c+=T[(k*a)%r]
            c=abs(c)/len(S)
            if c>best:best=c
    else:
        m=len(S)
        for k in range(1,(r-1)//2+1):
            c=0.0;s=0.0
            for a in S:
                j=(k*a)%r;c+=T[j];s+=Ts[j]
            v=math.sqrt(c*c+s*s)/m
            if v>best:best=v
    return best
def is_sidon(S,r):
    d=set()
    for i in S:
        for j in S:
            if i!=j:
                x=(i-j)%r
                if x in d:return False
                d.add(x)
    return True
def sidon(r,m,rng):
    for _ in range(300):
        S=[];d=set();tries=0
        while len(S)<m and tries<4000:
            tries+=1;a=rng.randrange(r)
            if a in S:continue
            nd=set();ok=True
            for b in S:
                for x in ((a-b)%r,(b-a)%r):
                    if x in d or x in nd:ok=False;break
                    nd.add(x)
                if not ok:break
            if ok:S.append(a);d|=nd
        if len(S)==m:return S
    return None
def sym(S,r):return list(S)+[(-a)%r for a in S]
def cell(r,m,seed):
    rng=random.Random(seed)
    S=sidon(r,m,rng)
    if S is None:return None
    assert is_sidon(S,r)
    rs=[rng.sample(range(r),m) for _ in range(100)]
    out={}
    for name in ("directed","symmetric"):
        f=(lambda X:X) if name=="directed" else (lambda X:sym(X,r))
        ssym=(name=="symmetric")
        gs=1-lam2(f(S),r,ssym)
        gr=sorted(1-lam2(f(X),r,ssym) for X in rs)
        med=(gr[49]+gr[50])/2
        out[name]={"gap_sidon":gs,"gap_med":med,"ratio":gs/med,"beats":gs>med}
    return out
def wilson(k,n,z=1.96):
    ph=k/n;d=1+z*z/n;c=(ph+z*z/(2*n))/d;h=z*math.sqrt(ph*(1-ph)/n+z*z/(4*n*n))/d
    return c-h,c+h
if __name__=="__main__":
    bits=[int(x) for x in sys.argv[1].split(",")]
    res={}
    for b in bits:
        for r in primes_for(b,2536):
            for m in (8,16,32):
                res[f"{b},{r},{m}"]=cell(r,m,r*37+m)
    json.dump(res,open(sys.argv[2],"w"))
