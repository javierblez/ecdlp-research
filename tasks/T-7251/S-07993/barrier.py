import json, random

def is_prime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53):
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

def mul(k,P,a,p):
    R=None
    while k:
        if k&1: R=add(R,P,a,p)
        P=add(P,P,a,p);k>>=1
    return R

def divisors_via_trial(n,limit=10**6):
    ds=[]
    d=1
    while d<=limit and d<=n:
        if n%d==0: ds.append(d)
        d+=1
    return ds

def secp256k1():
    p=2**256-2**32-977
    n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G=(0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
       0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
    on=(G[1]**2-(G[0]**3+7))%p==0
    return dict(name="secp256k1",bits=n.bit_length(),prime=is_prime(n),on_curve=on,n_G_is_O=mul(n,G,0,p) is None,hasse_ok=abs(p+1-n)<=2*int(p**0.5)+2,small_divisors=divisors_via_trial(n))

def bn254():
    u=4965661367192848881
    r=36*u**4+36*u**3+18*u**2+6*u+1
    p=36*u**4+36*u**3+24*u**2+6*u+1
    ref=21888242871839275222246405745257275088548364400416034343698204186575808495617
    return dict(name="BN254",bits=r.bit_length(),prime=is_prime(r),p_prime=is_prime(p),matches_published_r=(r==ref),small_divisors=divisors_via_trial(r))

def bls12_381():
    x=-0xd201000000010000
    r=x**4-x**2+1
    p=((x-1)**2*(x**4-x**2+1))//3+x
    ref=0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
    return dict(name="BLS12-381",bits=r.bit_length(),prime=is_prime(r),p_prime=is_prime(p),matches_published_r=(r==ref),small_divisors=divisors_via_trial(r))

def small_curves(rng,need=25):
    import math
    rows=[]
    while len(rows)<need:
        p=rng.randrange(1<<29,1<<30)|3
        if p%4!=3 or not is_prime(p): continue
        a=rng.randrange(1,p);b=rng.randrange(p)
        if (4*a**3+27*b*b)%p==0: continue
        w=math.isqrt(4*p)+2;lo=p+1-w;span=2*w;s=math.isqrt(span)+1
        cs=None
        for _ in range(6):
            while True:
                x=rng.randrange(p);f=(x**3+a*x+b)%p
                if f and pow(f,(p-1)//2,p)==1: P=(x,pow(f,(p+1)//4,p));break
            baby={};R=None
            for j in range(s):
                baby.setdefault(R,[]).append(j);R=add(R,P,a,p)
            sP=mul(s,P,a,p);nsP=None if sP is None else (sP[0],(-sP[1])%p)
            lP=mul(lo,P,a,p);G=None if lP is None else (lP[0],(-lP[1])%p);out=set();i=0
            while i*s<=span:
                for j in baby.get(G,()):
                    if i*s+j<=span: out.add(lo+i*s+j)
                G=add(G,nsP,a,p);i+=1
            cs=out if cs is None else cs&out
            if len(cs)==1:
                N=next(iter(cs))
                if mul(N,P,a,p) is None: break
        else: continue
        if len(cs)!=1: continue
        N=next(iter(cs))
        if mul(N,P,a,p) is not None or not is_prime(N): continue
        divs=divisors_via_trial(N,limit=40000)
        okd=divs==[1]
        x_other=mul(rng.randrange(2,N),P,a,p)
        ordok=x_other is not None
        rows.append(dict(p=p,r=N,prime=True,only_trivial_small_divisors=okd,random_multiple_nonzero=ordok))
    return rows

def main():
    rng=random.Random(7251)
    named=[secp256k1(),bn254(),bls12_381()]
    small=small_curves(rng)
    named_ok=all(c['prime'] and c['small_divisors']==[1] for c in named) and named[0]['n_G_is_O'] and named[0]['on_curve'] and named[1]['matches_published_r'] and named[2]['matches_published_r']
    small_ok=all(c['prime'] and c['only_trivial_small_divisors'] and c['random_multiple_nonzero'] for c in small)
    out=dict(ok=bool(named_ok and small_ok and len(small)==25),named_ok=bool(named_ok),small_curves=len(small),small_ok=bool(small_ok),
      named=[{k:v for k,v in c.items() if k!='small_divisors'} for c in named],no_sub_sqrt_claim=True)
    print("ECDLP_RESULT_JSON: "+json.dumps(out))
main()
