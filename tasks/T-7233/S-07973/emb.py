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
    w=isqrt(4*p)//2+2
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

def gen(seed,kind,need):
    rng=random.Random(seed*10+(1 if kind=="j0" else 0)); out=[]; tried=0
    while len(out)<need:
        p=rng.randrange(1<<19,1<<24)|1
        if p<(1<<19) or not is_prime(p): continue
        if kind=="j0":
            if p%3!=1: continue
            a,b=0,rng.randrange(1,p)
        else:
            a,b=rng.randrange(1,p),rng.randrange(1,p)
            if (4*a**3+27*b*b)%p==0: continue
        tried+=1
        r=order(rng,a,b,p)
        if r is None: continue
        if kind=="j0": assert r%6==1
        out.append((p,a,b,r))
    return out,tried

def embed(p,r):
    f=factor(r-1); k=r-1
    for q in f:
        while k%q==0 and pow(p,k//q,r)==1: k//=q
    assert pow(p,k,r)==1
    for q in factor(k): assert pow(p,k//q,r)!=1
    return k,(r-1)//k

def wilson(c,n,z=1.96):
    ph=c/n; d=1+z*z/n
    cen=(ph+z*z/(2*n))/d; hw=z*sqrt(ph*(1-ph)/n+z*z/(4*n*n))/d
    return [round(cen-hw,4),round(cen+hw,4)]

def stats(rows):
    n=len(rows); Is=[I for _,_,I in rows]; c1=sum(I==1 for I in Is)
    return dict(n=n,c_I1=c1,P_I1=round(c1/n,4),wilson=wilson(c1,n),P_2=round(sum(I%2==0 for I in Is)/n,4),
        P_3=round(sum(I%3==0 for I in Is)/n,4),P_le10=round(sum(I<=10 for I in Is)/n,4),
        median_log10I=round(sorted(math.log10(I) for I in Is)[n//2],4))

def main():
    t0=time.time(); A=0.373956
    fam={}; tried={}
    for kind in ("generic","j0"):
        cs,tr=gen(30301,kind,200); tried[kind]=tr
        fam[kind]=[(p,r)+(embed(p,r)[1],) for p,a,b,r in cs]
    sg,sj=stats(fam["generic"]),stats(fam["j0"])
    p1,p2=sg['c_I1']/200,sj['c_I1']/200; pp=(sg['c_I1']+sj['c_I1'])/400
    z=(p1-p2)/sqrt(pp*(1-pp)*(2/200)) if 0<pp<1 else 0.0
    cov_g=sg['wilson'][0]<=A<=sg['wilson'][1]; cov_j=sj['wilson'][0]<=0.8*A<=sj['wilson'][1]
    d3=round(sj['P_3']-sg['P_3'],4)
    out=dict(ok=True,generic_n=200,j0_n=200,artin_metrics=dict(generic=sg,j0=sj,ratio_I1=round(p2/p1,4) if p1 else None,z_two_prop=round(z,3),
        generic_ci_covers_artin=cov_g,j0_ci_covers_0p8_artin=cov_j,diff_P3=d3,artin=A,target_j0=round(0.8*A,5)),
        no_sub_sqrt_claim=True,secs=round(time.time()-t0,1))
    print("ECDLP_RESULT_JSON:",json.dumps(out))
main()
