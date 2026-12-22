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


import random as _r
from math import comb

def nonres(r):
    d=2
    while pow(d,(r-1)//2,r)!=r-1: d+=1
    return d

def fmul(x,y,dl,r): return ((x[0]*y[0]+dl*x[1]*y[1])%r,(x[0]*y[1]+x[1]*y[0])%r)
def fpow(x,e,dl,r):
    R=(1,0)
    while e:
        if e&1: R=fmul(R,x,dl,r)
        x=fmul(x,x,dl,r); e>>=1
    return R
def finv_torus(x,r): return (x[0],(-x[1])%r)

def gen_curves(seed,count):
    rng=_r.Random(seed); out=[]
    while len(out)<count:
        p=rng.randrange(1<<19,1<<26)|1
        if p<(1<<19) or not is_prime(p): continue
        a,b=rng.randrange(1,p),rng.randrange(1,p)
        if (4*a**3+27*b*b)%p==0: continue
        r=order(rng,a,b,p)
        if r is None or r<(1<<19): continue
        ds=[d for d in range(16,257) if (r+1)%d==0]
        if not ds: continue
        P=rand_point(a,b,p,rng)
        out.append(dict(p=p,a=a,b=b,r=r,d=max(ds),P=P))
    return out

def Acoef(d,dl,r): return [(2*d-2*j, comb(2*d,2*j)*pow(dl,j,r)%r) for j in range(d+1)]
def Bcoef(d,dl,r): return [(2*d-2*j-1, comb(2*d,2*j+1)*pow(dl,j,r)%r) for j in range(d)]
def Ccoef(d,dl,r): return [(2*d-2*j, comb(d,j)*pow(-dl,j,r)%r) for j in range(d+1)]
def peval(co,n,r): return sum(c*pow(n,e,r) for e,c in co)%r
def combo(co,Q,a,p,r):
    R=None
    for e,c in co: R=add(R,mul(c,Q[e],a,p),a,p)
    return R

def solve(cv,n,rng):
    p,a,b,r,d,P=cv['p'],cv['a'],cv['b'],cv['r'],cv['d'],cv['P']
    dl=nonres(r); m=(r+1)//d
    Q=[P]; pw=1
    for k in range(1,2*d+1):
        pw=pw*n%r; Q.append(mul(pw,P,a,p))
    RA=combo(Acoef(d,dl,r),Q,a,p,r); RB=combo(Bcoef(d,dl,r),Q,a,p,r); RC=combo(Ccoef(d,dl,r),Q,a,p,r)
    okABC=(RA==mul(peval(Acoef(d,dl,r),n,r),P,a,p) and RB==mul(peval(Bcoef(d,dl,r),n,r),P,a,p) and RC==mul(peval(Ccoef(d,dl,r),n,r),P,a,p))
    fr=factor(r+1)
    while True:
        w=(rng.randrange(r),rng.randrange(1,r))
        z=fpow(w,r-1,dl,r)
        if all(fpow(z,(r+1)//q,dl,r)!=(1,0) for q in fr): break
    zeta=z; g=fpow(zeta,d,dl,r)
    Bs=isqrt(m//2)+1; L=2*Bs+1
    baby={}; cur=(1,0); mults=0; ims=[]
    for j in range(Bs+1):
        baby.setdefault(mul(cur[0],RC,a,p),(j,cur[1])); mults+=1
        ims.append(cur[1]); cur=fmul(cur,g,dl,r)
    h=finv_torus(fpow(g,L,dl,r),r)
    cg=(1,0); u=None; gi=0; nI=(m+Bs)//L+2
    for i in range(nI):
        gi+=1
        T=add(mul(cg[0],RA,a,p),mul(dl*cg[1]%r,RB,a,p),a,p); mults+=2
        hit=baby.get(T)
        if hit is not None:
            j,sj=hit
            I=add(mul(cg[1],RA,a,p),mul(cg[0],RB,a,p),a,p)
            plus=mul(sj,RC,a,p)
            if I==plus: u=(i*L+j)%m; break
            if I==neg(plus,p): u=(i*L-j)%m; break
        cg=fmul(cg,h,dl,r)
    if u is None: return dict(ok=False,okABC=okABC)
    Q1=Q[1]; found=None; agree=True
    for k in range(d):
        x,y=fpow(zeta,u+k*m,dl,r)
        if y==0 or (x-1)%r==0: continue
        n1=(x+1)*pow(y,-1,r)%r; n2=dl*y*pow(x-1,-1,r)%r
        agree&=(n1==n2)
        if mul(n1,P,a,p)==Q1 and found is None: found=n1
    full=found is not None and all(mul(pow(found,k,r),P,a,p)==Q[k] for k in range(1,2*d+1))
    return dict(ok=bool(full),found=found==n,okABC=okABC,agree=agree,m=m,baby=Bs+1,giant=gi,mults=mults)

def main():
    t0=time.time(); rng=_r.Random(95601)
    cvs=gen_curves(95601,15); rs=[]
    for cv in cvs:
        for _ in range(4):
            n=rng.randrange(2,cv['r']-1)
            res=solve(cv,n,rng); res['d']=cv['d']; res['r']=cv['r']; rs.append(res)
    solved=sum(x['ok'] and x['found'] for x in rs)
    ratio=lambda f:round(sum(f(x)/math.sqrt(x['m']) for x in rs)/len(rs),4)
    out=dict(ok=solved==len(rs),solved=solved,total=len(rs),curves=len(cvs),
      algebra_and_inverse_ok=all(x['okABC'] and x['agree'] for x in rs),
      d_range=[min(c['d'] for c in cvs),max(c['d'] for c in cvs)],
      m_range=[min(x['m'] for x in rs),max(x['m'] for x in rs)],
      mean_s1_over_sqrt_m=ratio(lambda x:x['baby']+x['giant']),
      mean_s1_scalar_mults_over_sqrt_m=ratio(lambda x:x['mults']),
      sqrt2m_over_sqrt_m=round(math.sqrt(2),4),unsym_2sqrt_m_over_sqrt_m=2.0,
      no_sub_sqrt_without_aux_claim=True,secs=round(time.time()-t0,1))
    print("ECDLP_RESULT_JSON:",json.dumps(out))
main()
