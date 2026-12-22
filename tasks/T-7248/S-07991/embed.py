import math, json, random
from math import isqrt

def is_prime(n):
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

def neg(P,p): return None if P is None else (P[0],(-P[1])%p)

def mul(k,P,a,p):
    R=None
    while k:
        if k&1: R=add(R,P,a,p)
        P=add(P,P,a,p);k>>=1
    return R

def sqrt_mod(n,p):
    n%=p
    if n==0: return 0
    if pow(n,(p-1)//2,p)!=1: return None
    if p%4==3: return pow(n,(p+1)//4,p)
    q=p-1;s=0
    while q%2==0: q//=2;s+=1
    z=2
    while pow(z,(p-1)//2,p)!=p-1: z+=1
    m,c,t,r=s,pow(z,q,p),pow(n,q,p),pow(n,(q+1)//2,p)
    while t!=1:
        i=0;tt=t
        while tt!=1: tt=tt*tt%p;i+=1
        b=pow(c,1<<(m-i-1),p);m=i;c=b*b%p;t=t*c%p;r=r*b%p
    return r

def rand_point(a,b,p,rng):
    while True:
        x=rng.randrange(p);y=sqrt_mod(x**3+a*x+b,p)
        if y is not None and y!=0: return (x,y)

def candidates(P,a,p):
    w=isqrt(4*p)+2
    lo=p+1-w;span=2*w;s=isqrt(span)+1
    baby={};R=None
    for j in range(s):
        baby.setdefault(R,[]).append(j);R=add(R,P,a,p)
    nsP=neg(mul(s,P,a,p),p);G=neg(mul(lo,P,a,p),p);out=set();i=0
    while i*s<=span:
        for j in baby.get(G,()):
            m=i*s+j
            if m<=span: out.add(lo+m)
        G=add(G,nsP,a,p);i+=1
    return out

def prime_order(a,b,p,rng):
    P1=rand_point(a,b,p,rng)
    c1=candidates(P1,a,p)
    pr={N for N in c1 if N!=p and is_prime(N)}
    if not pr: return None
    P2=rand_point(a,b,p,rng)
    c2=candidates(P2,a,p)
    inter=c1&c2
    if len(inter)!=1: return None
    N=next(iter(inter))
    if N==p or not is_prime(N): return None
    if mul(N,P1,a,p) is not None or mul(N,P2,a,p) is not None: return None
    return N

def factor(n):
    f={};d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1;n//=d
        d+=1 if d==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f

def mult_order(p,r,fr):
    k=r-1
    for q in fr:
        while k%q==0 and pow(p,k//q,r)==1: k//=q
    return k

def wilson(k,n,z=1.96):
    ph=k/n;d=1+z*z/n
    c=(ph+z*z/(2*n))/d
    h=z*math.sqrt(ph*(1-ph)/n+z*z/(4*n*n))/d
    return round(c-h,4),round(c+h,4)

def gen(kind,rng,need):
    rows=[]
    while len(rows)<need:
        bits=rng.choice([20,21,22,23,24])
        p=rng.randrange(1<<(bits-1),1<<bits)|1
        if not is_prime(p) or p<=3: continue
        if kind=='j0' and p%3!=1: continue
        for _ in range(12):
            if kind=='generic':
                a=rng.randrange(1,p);b=rng.randrange(p)
            else:
                a=0;b=rng.randrange(1,p)
            if (4*a**3+27*b*b)%p==0: continue
            r=prime_order(a,b,p,rng)
            if r is None: continue
            if kind=='j0': assert r%6==1
            fr=factor(r-1)
            k=mult_order(p,r,fr)
            I=(r-1)//k
            rows.append(dict(p=p,r=r,I=I))
            break
    return rows

def stats(rows):
    n=len(rows)
    k1=sum(x['I']==1 for x in rows)
    k3=sum(x['I']%3==0 for x in rows)
    k2=sum(x['I']%2==0 for x in rows)
    return dict(n=n,P_I1=round(k1/n,4),ci_I1=wilson(k1,n),P_3divI=round(k3/n,4),ci_3divI=wilson(k3,n),P_2divI=round(k2/n,4),ci_2divI=wilson(k2,n))

def main():
    rng=random.Random(41011)
    g=gen('generic',rng,200);j=gen('j0',rng,200)
    sg=stats(g);sj=stats(j)
    A=0.373956;AC=0.299165
    cg=sg['ci_I1'][0]<=A<=sg['ci_I1'][1]
    cj=sj['ci_I1'][0]<=AC<=sj['ci_I1'][1]
    dg=max(0,A-sg['ci_I1'][1],sg['ci_I1'][0]-A)
    dj=max(0,AC-sj['ci_I1'][1],sj['ci_I1'][0]-AC)
    gap=round(sj['P_3divI']-sg['P_3divI'],4)
    out=dict(ok=True,generic_n=len(g),j0_n=len(j),generic=sg,j0=sj,ratio_j0_over_generic_PI1=round(sj['P_I1']/sg['P_I1'],4),
      ci_covers_generic=cg,ci_covers_j0=cj,miss_generic=round(dg,4),miss_j0=round(dj,4),gap_3=gap,
      supports=bool(cg and cj and gap>=0.10),refutes=bool(dg>0.05 or dj>0.05 or gap<0.05),no_sub_sqrt_claim=True)
    print("ECDLP_RESULT_JSON: "+json.dumps(out))
main()
