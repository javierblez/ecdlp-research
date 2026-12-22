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

def rand_point(a,b,p,rng):
    while True:
        x=rng.randrange(p);f=(x**3+a*x+b)%p
        if f==0: continue
        if pow(f,(p-1)//2,p)==1:
            y=pow(f,(p+1)//4,p)
            return (x,y)

def group_order(a,b,p,rng):
    w=isqrt(4*p)+2;lo=p+1-w;span=2*w;s=isqrt(span)+1
    cs=None
    for _ in range(8):
        P=rand_point(a,b,p,rng)
        baby={};R=None
        for j in range(s):
            baby.setdefault(R,[]).append(j);R=add(R,P,a,p)
        nsP=neg(mul(s,P,a,p),p);G=neg(mul(lo,P,a,p),p);out=set();i=0
        while i*s<=span:
            for j in baby.get(G,()):
                m=i*s+j
                if m<=span: out.add(lo+m)
            G=add(G,nsP,a,p);i+=1
        cs=out if cs is None else cs&out
        if len(cs)==1:
            N=next(iter(cs))
            if mul(N,P,a,p) is None: return N
    return None

def factor_smooth(n,B):
    f={}
    d=2
    while d<=B and d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1;n//=d
        d+=1 if d==2 else 2
    if n>1:
        if n<=B and is_prime(n): f[n]=f.get(n,0)+1
        else: return None
    return f

def crt(rs,ms):
    x=0;M=1
    for r,m in zip(rs,ms):
        t=((r-x)*pow(M,-1,m))%m
        x+=M*t;M*=m
    return x%M,M

def dlog_prime_power(P,Q,q,e,a,p):
    P0=mul(q**(e-1),P,a,p)
    gamma=[mul(j,P0,a,p) for j in range(q)]
    x=0
    for k in range(e):
        Pk=mul(q**(e-1-k),add(Q,neg(mul(x,P,a,p),p),a,p),a,p)
        d=gamma.index(Pk)
        x+=d*q**k
    return x

def ph_solve(P,Q,N,fac,a,p):
    rs=[];ms=[]
    for q,e in fac.items():
        m=q**e;c=N//m
        Pi=mul(c,P,a,p);Qi=mul(c,Q,a,p)
        rs.append(dlog_prime_power(Pi,Qi,q,e,a,p));ms.append(m)
    return crt(rs,ms)

def lift_check(P,Q,q,e,a,p):
    qe=q**e
    x=0
    steps=0
    for k in range(e):
        Pk=mul(q**(e-1-k),add(Q,neg(mul(x,P,a,p),p),a,p),a,p)
        P0=mul(q**(e-1),P,a,p)
        d=None
        for j in range(q):
            if mul(j,P0,a,p)==Pk: d=j;break
        if d is None: return None,0
        x+=d*q**k
        steps+=1
    return x%qe,steps

def main():
    rng=random.Random(5521)
    solved=0;lift_ident=0;tot_steps=0;qes=[];bits=set()
    while len(qes)<24:
        p=rng.randrange(1<<29,1<<30)|3
        if p%4!=3 or not is_prime(p): continue
        a=rng.randrange(1,p);b=rng.randrange(p)
        if (4*a**3+27*b*b)%p==0: continue
        N=group_order(a,b,p,rng)
        if N is None: continue
        fac=factor_smooth(N,1000)
        if fac is None: continue
        cands=[(q,e) for q,e in fac.items() if e>=2]
        if not cands: continue
        q,e=max(cands,key=lambda t:t[1])
        qe=q**e;c=N//qe
        P=mul(c,rand_point(a,b,p,rng),a,p)
        if P is None: continue
        ordP=qe
        while ordP%q==0 and mul(ordP//q,P,a,p) is None: ordP//=q
        if ordP<q*q: continue
        k=rng.randrange(1,ordP);Q=mul(k,P,a,p)
        k0=k%q;k1=k//q
        ident=add(Q,neg(mul(k0,P,a,p),p),a,p)==mul(k1,mul(q,P,a,p),a,p)
        lift_ident+=ident
        n,st=lift_check(P,Q,q,int(round(math.log(ordP,q))),a,p)
        ok=n is not None and mul(n,P,a,p)==Q
        solved+=ok;tot_steps+=st
        qes.append((q,e,ordP));bits.add(p.bit_length())
    out=dict(ok=solved==24 and lift_ident==24,instances=24,solved=solved,identity_checks=lift_ident,lifting_steps=tot_steps,
      prime_powers=sorted(set("%d^%d"%(q,e) for q,e,_ in qes)),min_order=min(o for _,_,o in qes),bits=sorted(bits),no_sub_sqrt_claim=True)
    print("ECDLP_RESULT_JSON: "+json.dumps(out))
main()
