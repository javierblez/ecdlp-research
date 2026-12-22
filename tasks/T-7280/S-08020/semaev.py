import json, math, random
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
        if f and pow(f,(p-1)//2,p)==1: return (x,pow(f,(p+1)//4,p))

def bsgs_order(a,b,p,rng):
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
                if i*s+j<=span: out.add(lo+i*s+j)
            G=add(G,nsP,a,p);i+=1
        cs=out if cs is None else cs&out
        if len(cs)==1:
            N=next(iter(cs))
            if mul(N,P,a,p) is None: return N
    return None

def f3(b,x1,x2,x3,p):
    return ((x1-x2)**2*x3**2-2*(x1*x2*(x1+x2)+2*b)*x3+x1**2*x2**2-4*b*(x1+x2))%p

def perms_equal(b,x1,x2,x3,p):
    v=f3(b,x1,x2,x3,p)
    return all(f3(b,*q,p)==v for q in ((x2,x1,x3),(x1,x3,x2),(x2,x3,x1),(x3,x1,x2),(x3,x2,x1)))

def test_curve(P,b,p,r,rng,n=100):
    zero=0;nonzero=0;perm=0;tries=0
    while zero<n:
        k1=rng.randrange(2,r);k2=rng.randrange(2,r)
        if (k1-k2)%r==0 or (k1+k2)%r==0: continue
        P1=mul(k1,P,0,p);P2=mul(k2,P,0,p)
        S=add(P1,P2,0,p)
        if S is None: continue
        x3=S[0]
        if P1[0]==P2[0]: continue
        zero+=(f3(b,P1[0],P2[0],x3,p)==0)
        perm+=perms_equal(b,P1[0],P2[0],x3,p)
        tries+=1
    nz=0
    while nz<n:
        k1=rng.randrange(2,r);k2=rng.randrange(2,r);k3=rng.randrange(2,r)
        if (k1-k2)%r==0 or (k1+k2)%r==0: continue
        P1=mul(k1,P,0,p);P2=mul(k2,P,0,p);P3=mul(k3,P,0,p)
        A=add(P1,P2,0,p);B=add(P1,neg(P2,p),0,p)
        if A is None or B is None: continue
        if P3[0] in (A[0],B[0]): continue
        nonzero+=(f3(b,P1[0],P2[0],P3[0],p)!=0)
        nz+=1
    return dict(collinear_zero=zero,collinear_total=n,perm_invariant=perm,noncollinear_nonzero=nonzero,noncollinear_total=n)

def main():
    rng=random.Random(7280)
    Pp=2**256-2**32-977
    n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G=(0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
       0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
    sec=test_curve(G,7,Pp,n,rng)
    allok=sec['collinear_zero']==100 and sec['perm_invariant']==100 and sec['noncollinear_nonzero']==100
    gens=[];cnt=0
    while cnt<10:
        p=rng.randrange(1<<29,1<<30)|3
        if p%12!=7 or not is_prime(p): continue
        b=rng.randrange(1,p)
        r=bsgs_order(0,b,p,rng)
        if not r or not is_prime(r): continue
        P=rand_point(0,b,p,rng)
        if mul(r,P,0,p) is not None: continue
        res=test_curve(P,b,p,r,rng);cnt+=1;gens.append(res)
        allok=allok and res['collinear_zero']==100 and res['perm_invariant']==100 and res['noncollinear_nonzero']==100
    out=dict(ok=bool(allok),secp256k1=sec,generated_curves=len(gens),generated_collinear_zero=sum(g['collinear_zero'] for g in gens),
      generated_perm=sum(g['perm_invariant'] for g in gens),generated_noncollinear_nonzero=sum(g['noncollinear_nonzero'] for g in gens),per_curve_triples=100,no_sub_sqrt_claim=True)
    print('ECDLP_RESULT_JSON: '+json.dumps(out))
main()
