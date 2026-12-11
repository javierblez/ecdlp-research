import json
import json, math, random, statistics, sys
from itertools import product
random.seed(1)
def is_prime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d,s=n-1,0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def factor(n):
    fs={}
    def rec(n):
        if n==1: return
        if is_prime(n): fs[n]=fs.get(n,0)+1; return
        for q in (2,3,5,7,11,13):
            if n%q==0: fs[q]=fs.get(q,0)+1; rec(n//q); return
        while True:
            c=random.randrange(1,n); x=y=random.randrange(n); d=1
            while d==1:
                x=(x*x+c)%n; y=(y*y+c)%n; y=(y*y+c)%n; d=math.gcd(abs(x-y),n)
            if d!=n: rec(d); rec(n//d); return
    rec(n); return fs
def mult_order(a,n,fac_nm1):
    o=n-1
    for q in fac_nm1:
        while o%q==0 and pow(a,o//q,n)==1: o//=q
    return o
def phi(n,fac):
    r=n
    for q in fac: r=r//q*(q-1)
    return r
# ---- curves y^2=x^3+ax+b over F_p
def sqrt_mod(n,p):
    n%=p
    if n==0: return 0
    if pow(n,(p-1)//2,p)!=1: return None
    if p%4==3: return pow(n,(p+1)//4,p)
    q,s=p-1,0
    while q%2==0: q//=2; s+=1
    z=next(t for t in range(2,p) if pow(t,(p-1)//2,p)==p-1)
    c,r,t,m=pow(z,q,p),pow(n,(q+1)//2,p),pow(n,q,p),s
    while t!=1:
        i,tt=0,t
        while tt!=1: tt=tt*tt%p; i+=1
        bb=pow(c,1<<(m-i-1),p); r=r*bb%p; c=bb*bb%p; t=t*c%p; m=i
    return r
def eadd(P,Q,a,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        l=(3*x1*x1+a)*pow(2*y1,-1,p)%p
    else: l=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(l*l-x1-x2)%p; return (x3,(l*(x1-x3)-y1)%p)
def smul(k,P,a,p):
    R=None
    while k:
        if k&1: R=eadd(R,P,a,p)
        P=eadd(P,P,a,p); k>>=1
    return R
def rpoint(a,b,p):
    while True:
        x=random.randrange(p); y=sqrt_mod(x**3+a*x+b,p)
        if y is not None: return (x,y)
def cands(P,a,p):
    w=2*math.isqrt(p)+3; L=p+1-w; U=p+1+w; m=math.isqrt(U-L)+1
    baby={}; T=None
    for j in range(m+1):
        if j==0: baby[None]=0
        else:
            T=eadd(T,P,a,p) if j>1 else P
            if T is None: break          # point of tiny order: candidates are then resolved by intersecting several points
            baby[T]=j; baby[(T[0],(-T[1])%p)]=-j
    G=smul(2*m+1,P,a,p); S=smul(L+m,P,a,p); out=[]
    i=0
    while L+m+i*(2*m+1)-m<=U:
        if S in baby:
            out.append(L+m+i*(2*m+1)-baby[S])
        S=eadd(S,G,a,p); i+=1
    return [n for n in out if L<=n<=U]
def count_points(a,b,p):
    c=None
    for _ in range(6):
        P=rpoint(a,b,p); cs=set(cands(P,a,p)); c=cs if c is None else c&cs
        if len(c)==1: return next(iter(c))
    return None

import statistics, sys, math
MASK=(1<<64)-1
def mix64(x):
    x=(x+0x9E3779B97F4A7C15)&MASK; x=((x^(x>>30))*0xBF58476D1CE4E5B9)&MASK; x=((x^(x>>27))*0x94D049BB133111EB)&MASK
    return x^(x>>31)
def make_curve(bits):
    while True:
        p=random.getrandbits(bits)|(1<<(bits-1))|1
        if not is_prime(p) or p<=7: continue
        a=random.randrange(1,p); b=random.randrange(1,p)
        if (4*a**3+27*b*b)%p==0: continue
        N=count_points(a,b,p)
        if N and is_prime(N) and N!=p:
            return p,a,b,N,rpoint(a,b,p)

def bsgs(P,Q,r,a,p):
    """baby-step giant-step; returns (n, group operations)"""
    m=math.isqrt(r)+1; ops=0; baby={}; T=None
    for j in range(m):
        baby[T]=j                       # T = jP (None = infinity)
        T=eadd(T,P,a,p); ops+=1
    G=smul(m,P,a,p); ops+=2*m.bit_length()   # [m]P: about log m doublings plus additions
    neg=(G[0],(-G[1])%p); R=Q
    for i in range(m+1):
        if R in baby: return (i*m+baby[R])%r,ops
        R=eadd(R,neg,a,p); ops+=1
    return None,ops
def rho_neg(P,Q,r,a,p,rng,L=16):
    """r-adding walk with the negation map (canonical y), hash-table collision detection, fruitless-cycle escape"""
    steps=[]
    for _ in range(L):
        s,t=rng.randrange(r),rng.randrange(r); steps.append((s,t,eadd(smul(s,P,a,p),smul(t,Q,a,p),a,p)))
    ops=0
    while True:
        al,be=rng.randrange(r),rng.randrange(r); X=eadd(smul(al,P,a,p),smul(be,Q,a,p),a,p)
        if X is None: continue
        seen={}; esc=0
        while True:
            if (p-X[1])%p<X[1]: X=(X[0],(p-X[1])%p); al=(-al)%r; be=(-be)%r
            if X in seen:
                a2,b2=seen[X]
                if (be-b2)%r:
                    n=(a2-al)*pow(be-b2,-1,r)%r
                    if smul(n,P,a,p)==Q: return n,ops
                esc=(esc+1)%L; s,t,M=steps[(X[0]+esc+1)%L]; X=eadd(X,M,a,p); al=(al+s)%r; be=(be+t)%r; ops+=1
                if X is None: break
                continue
            seen[X]=(al,be); s,t,M=steps[X[0]%L]; X=eadd(X,M,a,p); al=(al+s)%r; be=(be+t)%r; ops+=1
            if X is None: break
def fit(xs,ys):
    n=len(xs); mx=sum(xs)/n; my=sum(ys)/n; sxx=sum((x-mx)**2 for x in xs)
    sl=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sxx; ic=my-sl*mx
    se=math.sqrt(sum((y-ic-sl*x)**2 for x,y in zip(xs,ys))/(n-2)/sxx); return sl,se,ic
TR=20; rng=random.Random(1); rows=[]
for bits in (20,24,28,32,36):
    p,a,b,r,P=make_curve(bits); b_ops=[];r_ops=[]
    for _ in range(TR):
        n=rng.randrange(1,r); Q=smul(n,P,a,p)
        nb,ob=bsgs(P,Q,r,a,p); assert nb==n; b_ops.append(ob)
        nr,orr=rho_neg(P,Q,r,a,p,rng); assert nr==n; r_ops.append(orr)
    rows.append({"bits":bits,"r_bits":round(math.log2(r),2),"bsgs_mean":round(statistics.mean(b_ops)),"bsgs_over_sqrt_r":round(statistics.mean(b_ops)/math.sqrt(r),3),
                 "rho_neg_mean":round(statistics.mean(r_ops)),"rho_over_sqrt_pi_r_2":round(statistics.mean(r_ops)/math.sqrt(math.pi*r/2),3),
                 "rho_rel_se":round(statistics.stdev(r_ops)/math.sqrt(TR)/statistics.mean(r_ops),3)})
    print("progress",rows[-1],file=sys.stderr,flush=True)
xs=[x["r_bits"] for x in rows]; res={"rows":rows}
for key in ("bsgs_mean","rho_neg_mean"):
    sl,se,ic=fit(xs,[math.log2(x[key]) for x in rows]); res["slope_"+key]=[round(sl,3),round(se,3)]
res["ok"]=bool(all(abs(res["slope_"+k][0]-0.5)<0.1 for k in ("bsgs_mean","rho_neg_mean")))
print(json.dumps(res)); print("ECDLP_RESULT_JSON: "+json.dumps({"ok":res["ok"],"slope_bsgs":res["slope_bsgs_mean"][0],"slope_rho":res["slope_rho_neg_mean"][0]}))
