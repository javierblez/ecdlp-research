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

def main():
    rng=random.Random(7267)
    rows=[]
    ok=True
    Pp=2**256-2**32-977
    n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G=(0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
       0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
    b1,b2=cube_roots(Pp);l1,l2=cube_roots(n)
    found=None
    for beta in (b1,b2):
        for lam in (l1,l2):
            e,t=phi_check(G,0,Pp,beta,lam,n)
            if e: found=(beta,lam,t)
    sec=dict(beta_cubed_is_1=pow(b1,3,Pp)==1 and b1!=1,lambda_poly_zero_mod_n=(l1*l1+l1+1)%n==0,
        matching_pair_found=found is not None,phi_G_equals_lambda_G=found is not None,
        phi2_plus_phi_plus_id_is_O=bool(found and found[2]),q=(found[1]**2+found[1]+1)//n if found else None,
        q_times_n_equals=bool(found and (found[1]**2+found[1]+1)==((found[1]**2+found[1]+1)//n)*n),
        beta_hex=hex(found[0]) if found else None,lambda_hex=hex(found[1]) if found else None)
    ok=ok and found is not None and sec['beta_cubed_is_1'] and sec['lambda_poly_zero_mod_n'] and sec['phi2_plus_phi_plus_id_is_O']
    cnt=0;pass_=0
    while cnt<15:
        p=rng.randrange(1<<29,1<<30)|3
        if p%12!=7 or not is_prime(p): continue
        b=rng.randrange(1,p)
        r=bsgs_order(0,b,p,rng)
        if not r or not is_prime(r) or r%3!=1: continue
        P=rand_point(0,b,p,rng)
        if mul(r,P,0,p) is not None: continue
        beta1,beta2=cube_roots(p);lam1,lam2=cube_roots(r)
        good=False;trace_ok=False
        for beta in (beta1,beta2):
            for lam in (lam1,lam2):
                e,t=phi_check(P,0,p,beta,lam,r)
                if e: good=True;trace_ok=t
        cnt+=1
        row_ok=good and trace_ok and pow(beta1,3,p)==1 and (lam1*lam1+lam1+1)%r==0
        pass_+=row_ok
        rows.append(dict(p=p,r=r,ok=bool(row_ok)))
    ok=ok and pass_==15
    out=dict(ok=bool(ok),secp256k1=sec,generated_curves=15,generated_pass=pass_,no_sub_sqrt_claim=True)
    print('ECDLP_RESULT_JSON: '+json.dumps(out))
main()
