import math, random, json, time
from math import isqrt, sqrt

def is_prime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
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
    x1,y1=P; x2,y2=Q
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
        P=add(P,P,a,p); k>>=1
    return R

def sqrt_mod(n,p):
    n%=p
    if n==0: return 0
    if pow(n,(p-1)//2,p)!=1: return None
    if p%4==3: return pow(n,(p+1)//4,p)
    q=p-1; s=0
    while q%2==0: q//=2; s+=1
    z=2
    while pow(z,(p-1)//2,p)!=p-1: z+=1
    m,c,t,r=s,pow(z,q,p),pow(n,q,p),pow(n,(q+1)//2,p)
    while t!=1:
        i=0; tt=t
        while tt!=1: tt=tt*tt%p; i+=1
        b=pow(c,1<<(m-i-1),p); m=i; c=b*b%p; t=t*c%p; r=r*b%p
    return r

def rand_point(a,b,p,rng):
    while True:
        x=rng.randrange(p); y=sqrt_mod(x**3+a*x+b,p)
        if y is not None and y!=0: return (x,y)

def candidates(P,a,p):
    w=isqrt(4*p)+2
    lo=p+1-w; span=2*w
    s=isqrt(span)+1
    baby={}; R=None; dup=False
    for j in range(s):
        if R in baby: dup=True
        baby.setdefault(R,[]).append(j); R=add(R,P,a,p)
    sP=mul(s,P,a,p); nsP=neg(sP,p)
    target=neg(mul(lo,P,a,p),p); out=set(); G=target; i=0
    while i*s<=span:
        for j in baby.get(G,()):
            m=i*s+j
            if m<=span: out.add(lo+m)
        G=add(G,nsP,a,p); i+=1
    return out,dup

def order(rng,a,b,p):
    P1=rand_point(a,b,p,rng); P2=rand_point(a,b,p,rng)
    c1,d1=candidates(P1,a,p); c2,d2=candidates(P2,a,p)
    inter=c1&c2
    if len(inter)!=1: return None
    N=next(iter(inter))
    if not is_prime(N) or N==p: return None
    if mul(N,P1,a,p) is not None or mul(N,P2,a,p) is not None: return None
    return N

def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1 if d==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f


import random as _r
from math import gcd

def ord_pt(P,N,a,p,fN):
    o=N
    for q in fN:
        while o%q==0 and mul(o//q,P,a,p) is None: o//=q
    return o

def exact_order(rng,a,b,p):
    for _ in range(6):
        P1=rand_point(a,b,p,rng); P2=rand_point(a,b,p,rng)
        c1,_d=candidates(P1,a,p); c2,_e=candidates(P2,a,p)
        inter=c1&c2
        if len(inter)!=1: continue
        N=next(iter(inter))
        if mul(N,P1,a,p) is not None or mul(N,P2,a,p) is not None: continue
        fN=factor(N)
        o1=ord_pt(P1,N,a,p,fN); o2=ord_pt(P2,N,a,p,fN)
        l=o1*o2//gcd(o1,o2)
        w=isqrt(4*p)+2
        if l>2*w+1: return N,fN
    return None,None

def iroot(n,k):
    x=int(round(n**(1.0/k)))
    while x**k>n: x-=1
    while (x+1)**k<=n: x+=1
    return x

def bound(r,u):
    if u==2.0: return iroot(r,2)
    if u==2.5: return iroot(r*r,5)
    if u==3.0: return iroot(r,3)

def primes_upto(n):
    sv=bytearray([1])*(n+1); sv[0:2]=b"\x00\x00"
    for i in range(2,isqrt(n)+1):
        if sv[i]: sv[i*i::i]=bytearray(len(sv[i*i::i]))
    return [i for i in range(n+1) if sv[i]]

def smooth_density(r,B):
    s=isqrt(4*r)
    lo=-(-(r+1-s)//8); hi=(r+1+s)//8
    rem=list(range(lo,hi+1)); n=len(rem)
    for q in primes_upto(B):
        st=(-lo)%q
        for i in range(st,n,q):
            v=rem[i]
            while v%q==0: v//=q
            rem[i]=v
    cnt=sum(1 for v in rem if v==1)
    return cnt,n

def is_sq(x,r): return x%r!=0 and pow(x,(r-1)//2,r)==1

def select_curves(r,rng,need):
    out=[]; att=0
    while len(out)<need:
        e1,e2=rng.randrange(r),rng.randrange(r)
        e3=(-e1-e2)%r
        if len({e1,e2,e3})<3: continue
        att+=1
        es=[e1,e2,e3]
        if not any(is_sq(es[i]-es[j],r) and is_sq(es[i]-es[k],r) for i,j,k in ((0,1,2),(1,0,2),(2,0,1))): continue
        a=(e1*e2+e1*e3+e2*e3)%r; b=(-e1*e2*e3)%r
        if (4*a**3+27*b*b)%r==0: continue
        out.append((a,b))
    return out,att

def main():
    t0=time.time(); rng=_r.Random(36770); primes=[]
    for bits,need in ((24,20),(28,20)):
        got=set()
        while len(got)<need:
            r=rng.randrange(1<<(bits-1),1<<bits)|1
            if is_prime(r): got.add(r)
        primes+=sorted(got)
    US=(2.0,2.5,3.0); k8={u:0 for u in US}; pred={u:[] for u in US}; v2={}; rate={24:[],28:[]}; fail=0; allok=True; total=0
    for r in primes:
        bits=24 if r<(1<<24) else 28
        cs,att=select_curves(r,rng,200); rate[bits].append(200/att)
        Bs={u:bound(r,u) for u in US}
        for u in US:
            c,n=smooth_density(r,Bs[u]); pred[u].append(c/n)
        for a,b in cs:
            N,fN=exact_order(rng,a,b,r)
            if N is None: fail+=1; continue
            total+=1
            if N%8!=0: allok=False
            e=0; m=N
            while m%2==0: m//=2; e+=1
            v2[e]=v2.get(e,0)+1
            lpf=max(fN)
            for u in US:
                if lpf<=Bs[u]: k8[u]+=1
    base={2.0:2589,2.5:1167,3.0:473}
    res={}; zs=[]
    for u in US:
        P=sum(pred[u])/len(pred[u]); mu=total*P; z=(k8[u]-mu)/math.sqrt(total*P*(1-P))
        res[str(u)]=dict(k8=k8[u],P8=round(P,5),expected=round(mu,1),z=round(z,3),gain_vs_random=round(k8[u]/base[u],3)); zs.append(z)
    med=lambda v:round(sorted(v)[len(v)//2],4)
    out=dict(ok=True,primes=len(primes),curves=total,order_failures=fail,all_divisible_by_8=bool(allok),
      selection_rate_median=dict(bits24=med(rate[24]),bits28=med(rate[28])),by_u=res,
      v2_distribution={str(k):v2[k] for k in sorted(v2)},
      supports=bool(all(-2<=z<=3 for z in zs) and k8[3.0]/473>=1.20),refutes=bool(any(z<=-3 for z in zs)),
      no_sub_sqrt_claim=True,secs=round(time.time()-t0,1))
    print("ECDLP_RESULT_JSON:",json.dumps(out))
main()
