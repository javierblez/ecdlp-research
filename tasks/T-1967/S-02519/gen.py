import random, math, json, sys
def is_prime(n):
    if n<2:return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0:return n==q
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in(1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True
def sqrtmod(a,p):
    a%=p
    if a==0:return 0
    if pow(a,(p-1)//2,p)!=1:return None
    if p%4==3:return pow(a,(p+1)//4,p)
    q=p-1;s=0
    while q%2==0:q//=2;s+=1
    z=2
    while pow(z,(p-1)//2,p)!=p-1:z+=1
    m=s;c=pow(z,q,p);t=pow(a,q,p);r=pow(a,(q+1)//2,p)
    while t!=1:
        i=0;tt=t
        while tt!=1:tt=tt*tt%p;i+=1
        b=pow(c,1<<(m-i-1),p);m=i;c=b*b%p;t=t*c%p;r=r*b%p
    return r
def cornacchia(d,m):
    """x^2+d y^2=m"""
    # m may be composite factor; here m=p or 4p handled by caller
    r0=sqrtmod(-d%m,m) if is_prime(m) else None
    return None
def rep_1728(p):
    # p = u^2+v^2
    r0=sqrtmod(p-1,p); a,b=p,r0
    while b*b>p:a,b=b,a%b
    u=b;v=math.isqrt(p-u*u)
    assert u*u+v*v==p
    return u,v
def rep_j0(p):
    # 4p = t^2+3v^2 : find p = x^2+x y+y^2 via x^2+3y^2=4p
    r0=sqrtmod(-3%p,p)
    if r0 is None:return None
    # Cornacchia for x^2+3y^2=4p with m=4p: need sqrt(-3) mod 4p ; use p: solve x^2+3y^2=p*? use lattice reduction
    a,b=p,r0
    lim=math.isqrt(4*p)
    # standard: run Euclid on (2p? ) use m=4p, root mod 4p via CRT-free trick: try both parities
    for rr in (r0,p-r0):
        for r1 in (rr,rr+p,rr+2*p,rr+3*p):
            if (r1*r1+3)%(4*p)==0:
                a,b=4*p,r1
                while b>lim:a,b=b,a%b
                t=b;rem=4*p-t*t
                if rem>0 and rem%3==0:
                    v2=rem//3;v=math.isqrt(v2)
                    if v*v==v2:return t,v
    return None
def add(P,Q,p,a):
    if P is None:return Q
    if Q is None:return P
    if P[0]==Q[0]:
        if (P[1]+Q[1])%p==0:return None
        l=(3*P[0]*P[0]+a)*pow(2*P[1],-1,p)%p
    else:l=(Q[1]-P[1])*pow(Q[0]-P[0],-1,p)%p
    x=(l*l-P[0]-Q[0])%p;return (x,(l*(P[0]-x)-P[1])%p)
def mul(k,P,p,a):
    R=None
    while k:
        if k&1:R=add(R,P,p,a)
        P=add(P,P,p,a);k>>=1
    return R
def rand_point(p,a,b,rng):
    while True:
        x=rng.randrange(p);y2=(x**3+a*x+b)%p;y=sqrtmod(y2,p)
        if y is not None and y!=0:return (x,y)
def gen_curve(kind,bits,rng,nummod):
    """kind 1728 or 0; returns dict with certificate."""
    while True:
        p=rng.randrange(1<<(bits-1),1<<bits)|1
        if not is_prime(p):continue
        if kind==1728:
            if p%4!=1:continue
            u,v=rep_1728(p);traces=[2*u,-2*u,2*v,-2*v];cert={"u":u,"v":v}
        else:
            if p%3!=1:continue
            tv=rep_j0(p)
            if tv is None:continue
            t,v=tv;cert={"t":t,"v":v}
            traces=[t,-t,(t+3*v)//2,-(t+3*v)//2,(t-3*v)//2,-(t-3*v)//2]
            assert all(4*p==tt*tt+3*vv*vv for tt,vv in [(t,v)])
        cands=[]
        for tr in traces:
            N=p+1-tr
            for h in (1,2,3,4,6,8,12):
                if N%h==0:
                    r=N//h
                    if r.bit_length()>=bits-2 and r%nummod==1 and is_prime(r):cands.append((N,h,r,tr))
        if not cands:continue
        N,h,r,tr=cands[0]
        # find curve with this order
        for _ in range(60):
            if kind==1728:
                a=rng.randrange(1,p);b=0
            else:
                a=0;b=rng.randrange(1,p)
            Rpt=rand_point(p,a,b,rng)
            if mul(N,Rpt,p,a) is None:
                # make sure the order is N not smaller multiples that also kill (twist ambiguity) : check h*Rpt order r
                Pp=mul(h,Rpt,p,a)
                if Pp is not None and mul(r,Pp,p,a) is None:
                    c={"kind":kind,"p":p,"a":a,"b":b,"N":N,"h":h,"r":r,"trace":tr,"cert":cert,"P":list(Pp)}
                    if kind==1728:
                        i=sqrtmod(p-1,p);lam_=sqrtmod(r-1,r)
                        phi=lambda Pt,ii:((-Pt[0])%p,ii*Pt[1]%p)
                        ok=False
                        for ii in (i,p-i):
                            q=phi(Pp,ii)
                            for l in (lam_,r-lam_):
                                if mul(l,Pp,p,a)==q:c["i"]=ii;c["lam"]=l;ok=True
                        if not ok:continue
                    else:
                        be=None
                        # primitive cube root of unity mod p
                        g=2
                        while True:
                            be=pow(g,(p-1)//3,p)
                            if be!=1:break
                            g+=1
                        lam_=(-1+sqrtmod(-3%r,r))*pow(2,-1,r)%r
                        ok=False
                        for bb in (be,be*be%p):
                            q=(bb*Pp[0]%p,Pp[1])
                            for l in (lam_,r-1-lam_):
                                if mul(l%r,Pp,p,a)==q:c["beta"]=bb;c["lam"]=l%r;ok=True
                        if not ok:continue
                    return c
if __name__=="__main__":
    out={}
    for kind,nm in ((1728,4),(0,3)):
        for bits in (40,44):
            rng=random.Random(1967*1000+kind+bits)
            cs=[];seen=set()
            while len(cs)<20:
                c=gen_curve(kind,bits,rng,nm)
                if c["p"] in seen:continue
                seen.add(c["p"]);cs.append(c)
            out[f"{kind}_{bits}"]=cs;print(kind,bits,[ (c["r"].bit_length(),c["h"]) for c in cs],flush=True)
    json.dump(out,open("curves.json","w"))
