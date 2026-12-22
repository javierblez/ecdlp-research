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

def cube_roots(m):
    g=2
    while pow(g,(m-1)//3,m)==1: g+=1
    w=pow(g,(m-1)//3,m)
    return w,w*w%m

def phi_check(P,a,p,beta,lam,r):
    pb=((beta*P[0])%p,P[1])
    lp=mul(lam,P,a,p)
    p2=((beta*beta%p*P[0])%p,P[1])
    tot=add(add(p2,pb,a,p),P,a,p)
    return pb==lp, tot is None

def smul(k,P,a,p):
    if k<0: return neg(mul(-k,P,a,p),p)
    return mul(k,P,a,p)

def rnd(n,d):
    if d<0: n,d=-n,-d
    return (2*n+d)//(2*d)

def gauss_reduce(r,lam):
    v1=(r,0);v2=(-lam,1)
    def n2(v): return v[0]*v[0]+v[1]*v[1]
    while True:
        if n2(v2)<n2(v1): v1,v2=v2,v1
        dot=v1[0]*v2[0]+v1[1]*v2[1]
        m=rnd(dot,n2(v1))
        if m==0: return v1,v2
        v2=(v2[0]-m*v1[0],v2[1]-m*v1[1])

def decompose(k,v1,v2):
    a1,b1=v1;a2,b2=v2
    D=a1*b2-a2*b1
    c1=rnd(k*b2,D);c2=rnd(-k*b1,D)
    return k-c1*a1-c2*a2, -c1*b1-c2*b2

def run_curve(P,a,p,beta,lam,r,rng,nscal=50):
    v1,v2=gauss_reduce(r,lam)
    D=v1[0]*v2[1]-v2[0]*v1[1]
    in_lattice=all((v[0]+v[1]*lam)%r==0 for v in (v1,v2))
    phiP=((beta*P[0])%p,P[1])
    assert phiP==mul(lam,P,a,p)
    okc=0;worst=0.0
    for _ in range(nscal):
        k=rng.randrange(1,r)
        k1,k2=decompose(k,v1,v2)
        cong=(k1+k2*lam-k)%r==0
        pt=add(smul(k1,P,a,p),smul(k2,phiP,a,p),a,p)
        okc+=bool(cong and pt==mul(k,P,a,p))
        worst=max(worst,max(abs(k1),abs(k2))/math.sqrt(r))
    return dict(det_abs_equals_r=abs(D)==r,basis_in_lattice=bool(in_lattice),exact=okc,total=nscal,max_over_sqrt_r=round(worst,4),basis_max_norm_over_sqrt_r=round(max(max(abs(v1[0]),abs(v1[1])),max(abs(v2[0]),abs(v2[1])))/math.sqrt(r),4))

def main():
    rng=random.Random(7268)
    Pp=2**256-2**32-977
    n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G=(0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
       0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
    b1,b2=cube_roots(Pp);l1,l2=cube_roots(n)
    sec=None
    for beta in (b1,b2):
        for lam in (l1,l2):
            if ((beta*G[0])%Pp,G[1])==mul(lam,G,0,Pp):
                sec=run_curve(G,0,Pp,beta,lam,n,rng)
    allok=sec is not None and sec['det_abs_equals_r'] and sec['basis_in_lattice'] and sec['exact']==sec['total']
    gens=[];cnt=0
    while cnt<15:
        p=rng.randrange(1<<29,1<<30)|3
        if p%12!=7 or not is_prime(p): continue
        b=rng.randrange(1,p)
        r=bsgs_order(0,b,p,rng)
        if not r or not is_prime(r) or r%3!=1: continue
        P=rand_point(0,b,p,rng)
        if mul(r,P,0,p) is not None: continue
        be1,be2=cube_roots(p);la1,la2=cube_roots(r)
        res=None
        for beta in (be1,be2):
            for lam in (la1,la2):
                if ((beta*P[0])%p,P[1])==mul(lam,P,0,p): res=run_curve(P,0,p,beta,lam,r,rng)
        cnt+=1
        gens.append(res)
        allok=allok and res is not None and res['det_abs_equals_r'] and res['basis_in_lattice'] and res['exact']==res['total']
    ratios=[g['max_over_sqrt_r'] for g in gens]+[sec['max_over_sqrt_r']]
    out=dict(ok=bool(allok),secp256k1=sec,generated_curves=len(gens),generated_exact=sum(g['exact'] for g in gens),generated_total=sum(g['total'] for g in gens),
      max_k_over_sqrt_r_all=max(ratios),median_k_over_sqrt_r=sorted(ratios)[len(ratios)//2],no_sub_sqrt_claim=True)
    print('ECDLP_RESULT_JSON: '+json.dumps(out))
main()
