import math, random, json, time
import numpy as np
from math import gcd, isqrt

def is_prime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13):
        if n%q==0: return n==q
    i=17
    while i*i<=n:
        if n%i==0: return False
        i+=2
    return True

def count_points(p,a,b):
    x=np.arange(p,dtype=np.int64)
    sq=np.bincount((x*x)%p,minlength=p)
    f=(x*x%p*x+a*x+b)%p
    return int(1+sq[f].sum())

def xgcd(a,b):
    x0,x1,y0,y1=1,0,0,1
    while b:
        q=a//b
        a,b=b,a-q*b
        x0,x1=x1,x0-q*x1
        y0,y1=y1,y0-q*y1
    return a,x0,y0

def reduce_form(a,b,c):
    while True:
        if not (-a<b<=a):
            k=(a-b)//(2*a)
            b,c=b+2*k*a,c+k*b+k*k*a
        if a>c:
            a,b,c=c,-b,a
        else:
            break
    if a==c and b<0: b=-b
    return (a,b,c)

def compose(f1,f2):
    a1,b1,c1=f1; a2,b2,c2=f2
    if a1>a2: a1,b1,c1,a2,b2,c2=a2,b2,c2,a1,b1,c1
    s=(b1+b2)//2; n=b2-s
    if a2%a1==0: y1=0; d=a1
    else:
        d,u,v=xgcd(a2,a1); y1=u
    if s%d==0: y2=-1; x2=0; d1=d
    else:
        d1,u,v=xgcd(s,d); x2=u; y2=-v
    v1=a1//d1; v2=a2//d1
    r=(y1*y2*n-x2*c2)%v1
    b3=b2+2*v2*r
    a3=v1*v2
    c3=(c2*d1+r*(b2+v2*r))//v1
    return reduce_form(a3,b3,c3)

def class_forms(D):
    forms=[]
    a=1
    while 3*a*a<=-D:
        for b in range(-a+1,a+1):
            if (b*b-D)%(4*a): continue
            c=(b*b-D)//(4*a)
            if c<a: continue
            if a==c and b<0: continue
            if gcd(gcd(a,abs(b)),c)!=1: continue
            forms.append((a,b,c))
        a+=1
    return forms

def prime_form(l,D):
    for b in range(0,2*l):
        if (b-D)%2==0 and (b*b-D)%(4*l)==0:
            return reduce_form(l,b,(b*b-D)//(4*l))
    return None

def legendre(D,l):
    r=pow(D%l,(l-1)//2,l)
    return -1 if r==l-1 else r

def split_primes(D,k):
    out=[]; l=3
    while len(out)<k:
        if is_prime(l) and D%l!=0 and legendre(D,l)==1: out.append(l)
        l+=1
    return out

def gen_curves(seed,count,hlo=25,hhi=350):
    rng=random.Random(seed)
    res=[]; tried=0
    while len(res)<count:
        bits=rng.randint(16,20)
        p=rng.randrange(1<<(bits-1),1<<bits)|1
        if not is_prime(p) or p<=3: continue
        a=rng.randrange(1,p); b=rng.randrange(1,p)
        if (4*a**3+27*b*b)%p==0: continue
        tried+=1
        r=count_points(p,a,b)
        if not is_prime(r): continue
        t=p+1-r; D=t*t-4*p
        if t==0 or D>=0: continue
        if -D>3*350*350*1.0*40: pass
        h=len(class_forms(D))
        if hlo<=h<=hhi:
            res.append(dict(p=p,a=a,b=b,r=r,t=t,D=D,h=h))
    return res,tried

def analyze(c,k):
    D=c['D']; forms=class_forms(D); idx={f:i for i,f in enumerate(forms)}; h=len(forms)
    primes=split_primes(D,k)
    gens=[]
    for l in primes:
        g=prime_form(l,D); assert g[1]**2-4*g[0]*g[2]==D
        gens.append(g); gens.append(reduce_form(g[0],-g[1],g[2]))
    A=np.zeros((h,h))
    for f in forms:
        for g in gens:
            A[idx[f],idx[compose(f,g)]]+=1
    assert np.allclose(A,A.T)
    ev=np.sort(np.linalg.eigvalsh(A))[::-1]
    deg=2*k
    conn=abs(ev[1]-deg)>1e-8
    rho2=1.0 if not conn else float(max(abs(ev[1:]))/deg)
    P=A/deg
    v=np.zeros(h); v[0]=1.0; tmix=None
    for t in range(1,3001):
        v=P@v
        if 0.5*np.abs(v-1.0/h).sum()<=0.05: tmix=t; break
    return dict(h=h,primes=primes,conn=bool(conn),rho2=rho2,tmix=tmix,ram=2*math.sqrt(deg-1)/deg)

def check_group(c):
    D=c['D']; forms=class_forms(D); rng=random.Random(5)
    e=reduce_form(1,D%2,(D%2-D)//4)
    ok=all(compose(f,e)==f for f in forms)
    ok&=all(compose(f,reduce_form(f[0],-f[1],f[2]))==e for f in forms)
    ok&=all(compose(f,g)==compose(g,f) for f,g in [(rng.choice(forms),rng.choice(forms)) for _ in range(50)])
    for _ in range(50):
        f,g,k=[rng.choice(forms) for _ in range(3)]
        ok&=compose(compose(f,g),k)==compose(f,compose(g,k))
    return bool(ok)

if __name__=="__main__":
    t0=time.time()
    curves,tried=gen_curves(70701,40)
    grp=all(check_group(c) for c in curves)
    by={}
    for k in (4,6):
        rs=[analyze(c,k) for c in curves]
        rho=[x['rho2'] for x in rs]
        okc=[x['conn'] and x['rho2']<=0.72 and x['tmix'] is not None and x['tmix']<=math.ceil(2.5*math.log(x['h'])) for x in rs]
        by[k]=dict(connected=sum(x['conn'] for x in rs),median_rho2=round(float(np.median(rho)),4),p90_rho2=round(float(np.percentile(rho,90)),4),ramanujan=round(rs[0]['ram'],4),median_tmix_over_lnh=round(float(np.median([x['tmix']/math.log(x['h']) for x in rs if x['tmix']]) ),3),tmix_none=sum(x['tmix'] is None for x in rs),pass_count=sum(okc))
    print("ECDLP_RESULT_JSON:",json.dumps(dict(ok=True,curves=len(curves),tried=tried,group_axioms=grp,pass_count_k6=by[6]['pass_count'],by_k=by,h_range=[min(c['h'] for c in curves),max(c['h'] for c in curves)],no_sub_sqrt_claim=True,secs=round(time.time()-t0,1))))
