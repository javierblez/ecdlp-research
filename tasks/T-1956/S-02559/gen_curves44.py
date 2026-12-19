#!/usr/bin/env python3
"""Generate 20 fresh certified 44-bit j=0 prime-order curves (direct p=a^2+3b^2)."""
import json, math, random, sys, time

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d=n-1; s=0
    while d%2==0: s+=1; d//=2
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0: continue
        x=pow(a,d,n)
        if x==1 or x==n-1: continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True

def tonelli(n,p):
    n%=p
    if n==0: return 0
    if p==2: return n
    if pow(n,(p-1)//2,p)!=1: return None
    if p%4==3: return pow(n,(p+1)//4,p)
    q=p-1; s=0
    while q%2==0: s+=1; q//=2
    z=2
    while pow(z,(p-1)//2,p)!=p-1: z+=1
    m=s; c=pow(z,q,p); t=pow(n,q,p); r=pow(n,(q+1)//2,p)
    while t!=1:
        i=1; tt=t*t%p
        while tt!=1: tt=tt*tt%p; i+=1
        b=pow(c,1<<(m-i-1),p); m=i; c=b*b%p; t=t*c%p; r=r*b%p
    return r

def ec_add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        lam=(3*x1*x1)*pow(2*y1%p,-1,p)%p
    else:
        lam=(y2-y1)*pow((x2-x1)%p,-1,p)%p
    x3=(lam*lam-x1-x2)%p; y3=(lam*(x1-x3)-y1)%p
    return (x3,y3)

def ec_mul(k,P,p):
    if k==0 or P is None: return None
    R=None; B=P
    while k:
        if k&1: R=ec_add(R,B,p)
        B=ec_add(B,B,p); k>>=1
    return R

def find_point(p,b,rng):
    for _ in range(200):
        x=rng.randrange(p); rhs=(x*x%p*x+b)%p
        if rhs==0 or pow(rhs,(p-1)//2,p)!=1: continue
        y=tonelli(rhs,p)
        if y is None: continue
        y=min(y,p-y); return (x,y)
    return None

def main():
    rng=random.Random(20261219_1956)
    lo=1<<43; hi=(1<<44)-1
    curves=[]; t0=time.time(); tries=0
    while len(curves)<20:
        tries+=1
        bcoef=rng.randrange(100_000,1_400_000)
        # a^2 in [lo - 3b^2, hi - 3b^2]
        amin=math.isqrt(max(1,lo-3*bcoef*bcoef))+1
        amax=math.isqrt(max(1,hi-3*bcoef*bcoef))
        if amax<=amin or amax<1: continue
        a=rng.randrange(amin,amax+1)
        p=a*a+3*bcoef*bcoef
        if p%3!=1 or p.bit_length()!=44 or not is_prime(p): continue
        traces=[2*a,-a-3*bcoef,-a+3*bcoef]
        cands=[]
        for t in traces:
            for tr in (t,-t):
                r=p+1-tr
                if r.bit_length()==44 and r>(p+1+2*math.isqrt(p))//2 and is_prime(r):
                    cands.append((r,tr))
        if not cands: continue
        r,tr=cands[0]
        curve_b=None; P=None
        for bt in range(1,200):
            Pt=find_point(p,bt,rng)
            if Pt is not None and ec_mul(r,Pt,p) is None:
                curve_b=bt; P=Pt; break
        if curve_b is None: continue
        beta=None
        for g in range(2,200):
            bt=pow(g,(p-1)//3,p)
            if bt!=1 and pow(bt,3,p)==1: beta=bt; break
        s=tonelli((-3)%r,r); inv2=pow(2,-1,r)
        roots=[(-1+s)*inv2%r,(-1-s)*inv2%r]
        phiP=(beta*P[0]%p,P[1]); lam=None
        for rt in roots:
            if ec_mul(rt,P,p)==phiP: lam=rt; break
        if lam is None: continue
        assert is_prime(p) and is_prime(r) and (beta*beta+beta+1)%p==0 and (lam*lam+lam+1)%r==0
        assert (P[1]*P[1]-(P[0]**3+curve_b))%p==0 and ec_mul(r,P,p) is None
        curves.append({"index":len(curves),"bits":44,"p":p,"a":0,"b":curve_b,"r":r,"trace":tr,
                       "beta":beta,"lambda":lam,"P":[P[0],P[1]]})
        print("curve",len(curves)-1,"p",p,"r",r,"b",curve_b,flush=True)
    out={"seed":20261219_1956,"curves":curves,"attempts":tries,"gen_seconds":round(time.time()-t0,2)}
    path=sys.argv[1] if len(sys.argv)>1 else "curves44.json"
    open(path,"w",encoding="utf-8").write(json.dumps(out,indent=2))
    print("wrote",path,"in",out["gen_seconds"],"s attempts",tries)

if __name__=="__main__": main()
