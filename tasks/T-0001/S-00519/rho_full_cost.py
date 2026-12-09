"""T-0001: full-cost accounting for distinguished-point Pollard rho (plain vs negation map)
on random synthetic toy prime-order curves y^2 = x^3 + a x + b over F_p, 16..20 bit p.
Counts EVERY affine group operation (walk steps, trail starts via double-and-add, escapes,
and final verification) and reports walk-only vs total cost relative to sqrt(r)."""
import json, math, random, sys
from statistics import mean

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n-1, 0
    while d % 2 == 0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def squares(p):
    sq = bytearray(p)
    for i in range(p): sq[i*i % p] = 1
    return sq

def count_points(p,a,b,sq):
    n = 1
    for x in range(p):
        rhs = (x*x*x + a*x + b) % p
        n += 1 if rhs == 0 else (2 if sq[rhs] else 0)
    return n

class Curve:
    def __init__(s,p,a,b): s.p,s.a,s.b=p,a,b; s.ops=0
    def add(s,P,Q):
        p=s.p
        if P is None: return Q
        if Q is None: return P
        s.ops += 1
        x1,y1=P; x2,y2=Q
        if x1==x2:
            if (y1+y2)%p==0: return None
            l=(3*x1*x1+s.a)*pow(2*y1%p,-1,p)%p
        else:
            l=(y2-y1)*pow((x2-x1)%p,-1,p)%p
        x3=(l*l-x1-x2)%p
        return (x3,(l*(x1-x3)-y1)%p)
    def mul(s,k,P):
        R=None
        while k:
            if k&1: R=s.add(R,P)
            P=s.add(P,P); k>>=1
        return R
    def rand_point(s,rng):
        while True:
            x=rng.randrange(s.p); rhs=(x**3+s.a*x+s.b)%s.p
            if pow(rhs,(s.p-1)//2,s.p)==1 and rhs:
                if s.p%4==3: y=pow(rhs,(s.p+1)//4,s.p)
                else:
                    # Tonelli-Shanks
                    q,e=s.p-1,0
                    while q%2==0: q//=2; e+=1
                    z=2
                    while pow(z,(s.p-1)//2,s.p)!=s.p-1: z+=1
                    c=pow(z,q,s.p); y=pow(rhs,(q+1)//2,s.p); t=pow(rhs,q,s.p); m=e
                    while t!=1:
                        i,t2=0,t
                        while t2!=1: t2=t2*t2%s.p; i+=1
                        bb=pow(c,1<<(m-i-1),s.p); y=y*bb%s.p; c=bb*bb%s.p; t=t*c%s.p; m=i
                return (x,y)

def make_curve(k,rng):
    while True:
        p=rng.randrange(1<<(k-1),1<<k)
        if not is_prime(p) or p<=3: continue
        sq=squares(p)
        for _ in range(60):
            a,b=rng.randrange(p),rng.randrange(1,p)
            if (4*a**3+27*b*b)%p==0: continue
            n=count_points(p,a,b,sq)
            if is_prime(n) and n!=p and n>1000: return Curve(p,a,b),n

def solve(E,P,Q,r,neg,rng,dp_bits,nbr=16,max_trail_mult=20):
    p=E.p; mask=(1<<dp_bits)-1
    M=[];
    for _ in range(nbr):
        a,b=rng.randrange(1,r),rng.randrange(1,r)
        M.append((a,b,E.add(E.mul(a,P),E.mul(b,Q))))
    def canon(X,u,v):
        if neg and X is not None and X[1]>p-X[1]:
            return (X[0],p-X[1]),(-u)%r,(-v)%r
        return X,u,v
    table={}; trails=0; walk=0; E.ops=0
    maxlen=max_trail_mult<<dp_bits
    while True:
        trails+=1
        u,v=rng.randrange(1,r),rng.randrange(1,r)
        X=E.add(E.mul(u,P),E.mul(v,Q)); X,u,v=canon(X,u,v)
        recent=[]
        for _ in range(maxlen):
            if X is None: break
            i=X[0]%nbr
            a,b,Mi=M[i]
            X=E.add(X,Mi); walk+=1; u=(u+a)%r; v=(v+b)%r
            X,u,v=canon(X,u,v)
            if X is None: break
            if neg:
                if X[0] in recent[-8:]:        # short fruitless cycle: abandon trail
                    break
                recent.append(X[0])
            if X[0]&mask==0:
                if X in table:
                    u0,v0=table[X]
                    if (v0-v)%r:
                        k=(u-u0)*pow((v0-v)%r,-1,r)%r
                        if E.mul(k,P)==Q: return k,walk,E.ops,trails
                else: table[X]=(u,v)
                break

def main(seed=20261209,trials=20,sizes=(16,18,20)):
    rng=random.Random(seed); out=[]; allok=True
    for k in sizes:
        E,r=make_curve(k,rng)
        P=None
        while P is None or E.mul(r,P) is not None:  # prime order: any non-identity point
            P=E.rand_point(rng)
        res={False:[],True:[]}
        for neg in (False,True):
            for t in range(trials):
                n=rng.randrange(1,r); Q=E.mul(n,P)
                kk,w,tot,tr=solve(E,P,Q,r,neg,rng,dp_bits=max(2,int(math.log2(math.sqrt(r)))//2))
                if E.mul(kk,P)!=Q: allok=False
                res[neg].append((w,tot,tr))
        sr=math.sqrt(r)
        row={"k":k,"r":r}
        for neg,name in ((False,"plain"),(True,"neg")):
            W=mean([x[0] for x in res[neg]]);T=mean([x[1] for x in res[neg]]);C=mean([x[2] for x in res[neg]])
            row[name]={"walk_over_sqrt_r":round(W/sr,3),"total_over_sqrt_r":round(T/sr,3),"mean_trails":round(C,1)}
        row["speedup_walk_only"]=round(row["plain"]["walk_over_sqrt_r"]/row["neg"]["walk_over_sqrt_r"],3)
        row["speedup_total"]=round(row["plain"]["total_over_sqrt_r"]/row["neg"]["total_over_sqrt_r"],3)
        out.append(row)
    print(json.dumps({"ok":allok,"seed":seed,"trials":trials,"rows":out}),file=sys.stderr)
    s=json.dumps({"ok":allok,"all_dlogs_verified":allok,"rows":len(out),
      "max_total_over_walk_gap":round(max(r_["neg"]["total_over_sqrt_r"]/max(1e-9,r_["neg"]["walk_over_sqrt_r"]) for r_ in out),3)})
    print(s)
if __name__=="__main__": main()
