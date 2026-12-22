import math, json, random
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

def egcd(a,b):
    if b==0: return (a,1,0) if a>=0 else (-a,-1,0)
    g,x,y=egcd(b,a%b)
    return g,y,x-(a//b)*y

def reduce_form(a,b,c):
    while True:
        if not (-a<b<=a):
            k=(a-b)//(2*a)
            c=a*k*k+b*k+c
            b=b+2*a*k
        if a>c:
            a,b,c=c,-b,a
            continue
        if a==c and b<0:
            b=-b
        if -a<b<=a and a<=c:
            return (a,b,c)

def compose_cohen(f,g,D):
    a1,b1,c1=f; a2,b2,c2=g
    if a1>a2: a1,b1,c1,a2,b2,c2=a2,b2,c2,a1,b1,c1
    s=(b1+b2)//2; n=b2-s
    if a2%a1==0:
        y1=0; d=a1
    else:
        d,u,v=egcd(a2,a1); y1=u
    if s%d==0:
        y2=-1; x2=0; d=d
    else:
        d2,x2,y2=egcd(s,d); d=d2; y2=-y2
    v1=a1//d; v2=a2//d
    r=(y1*y2*n-x2*c2)%v1
    b=b2+2*v2*r
    a=v1*v2
    c=(c2*d+r*(b2+v2*r))//v1
    return reduce_form(a,b,c)

def inverse(f):
    a,b,c=f
    return reduce_form(a,-b,c)

def reduced_forms(D):
    forms=[]
    amax=isqrt(-D//3)
    for a in range(1,amax+1):
        for b in range(-a+1,a+1):
            if (b*b-D)%(4*a)!=0: continue
            c=(b*b-D)//(4*a)
            if c<a: continue
            if a==c and b<0: continue
            if gcd(gcd(a,abs(b)),c)!=1: continue
            forms.append((a,b,c))
    return forms

def prime_form(l,D):
    for b in range(0,l+1):
        if (b*b-D)%(4*l)==0 and (b*b-D)//(4*l)>0:
            return reduce_form(l,b,(b*b-D)//(4*l))
    return None

def legendre(n,l):
    r=pow(n%l,(l-1)//2,l)
    return 0 if r==0 else (1 if r==1 else -1)

def small_split_primes(D,k):
    out=[];l=3
    while len(out)<k:
        if is_prime(l) and D%l!=0 and legendre(D,l)==1: out.append(l)
        l+=2
    return out

def count_points(p,a,b,qr):
    x=np.arange(p,dtype=np.int64)
    f=(x*x%p*x+a*x+b)%p
    chi=qr[f]
    return p+1+int(chi.sum())

def qr_table(p):
    t=-np.ones(p,dtype=np.int64)
    y=np.arange(1,p,dtype=np.int64)
    t[(y*y)%p]=1
    t[0]=0
    return t

def gen_curves(seed,n):
    rng=random.Random(seed)
    curves=[]
    tried=0
    while len(curves)<n:
        bits=rng.choice([16,17,18,19,20])
        p=rng.randrange(1<<(bits-1),1<<bits)|1
        if not is_prime(p) or p<=3: continue
        qr=qr_table(p)
        for _ in range(4):
            a=rng.randrange(p);b=rng.randrange(p)
            if (4*a**3+27*b*b)%p==0: continue
            tried+=1
            r=count_points(p,a,b,qr)
            if not is_prime(r): continue
            t=p+1-r
            D=t*t-4*p
            if D>=0 or r==p: continue
            h=len(reduced_forms(D))
            if 25<=h<=350:
                curves.append(dict(p=p,a=a,b=b,r=r,t=t,D=D,h=h))
                break
    return curves,tried

def build_cayley(D,k):
    forms=sorted(reduced_forms(D))
    idx={f:i for i,f in enumerate(forms)}
    h=len(forms)
    ls=small_split_primes(D,k)
    gens=[]
    for l in ls:
        pf=prime_form(l,D)
        assert pf is not None and pf[1]**2-4*pf[0]*pf[2]==D
        gens.append(pf); gens.append(inverse(pf))
    A=np.zeros((h,h))
    for f in forms:
        for g in gens:
            A[idx[f],idx[compose_cohen(f,g,D)]]+=1
    return forms,idx,gens,A,ls

def check_group(forms,idx,D,rng):
    ident=reduce_form(1,D%2,(( D%2)**2-D)//4)
    assert ident in idx
    for f in forms:
        assert compose_cohen(f,ident,D)==f
        assert compose_cohen(f,inverse(f),D)==ident
    for _ in range(300):
        f,g,h=rng.choice(forms),rng.choice(forms),rng.choice(forms)
        assert compose_cohen(f,g,D)==compose_cohen(g,f,D)
        assert compose_cohen(compose_cohen(f,g,D),h,D)==compose_cohen(f,compose_cohen(g,h,D),D)
        assert (compose_cohen(f,g,D)) in idx

def analyze(A,deg,h):
    ev=np.sort(np.linalg.eigvalsh(A))[::-1]/deg
    comps=int(np.sum(np.abs(ev-1)<1e-9))
    rho2=float(np.max(np.abs(ev[1:]))) if h>1 else 0.0
    P=A/deg
    v=np.zeros(h);v[0]=1
    tmix=None
    for t in range(1,2000):
        v=v@P
        if 0.5*np.abs(v-1.0/h).sum()<=0.05:
            tmix=t;break
    return comps,rho2,tmix

def main():
    rng=random.Random(1)
    curves,tried=gen_curves(70701,40)
    res={4:[],6:[]}
    for c in curves:
        D=c['D']
        for k in (4,6):
            forms,idx,gens,A,ls=build_cayley(D,k)
            if k==6: check_group(forms,idx,D,rng)
            deg=2*k
            comps,rho2,tmix=analyze(A,deg,len(forms))
            bound=math.ceil(2.5*math.log(len(forms)))
            ram=2*math.sqrt(deg-1)/deg
            ok=(comps==1 and rho2<=0.72 and tmix is not None and tmix<=bound)
            res[k].append(dict(h=len(forms),conn=comps==1,rho2=rho2,tmix=tmix,bound=bound,ok=ok,ram=ram))
    out={'ok':True,'curves':len(curves),'no_sub_sqrt_claim':True,'by_k':{}}
    for k in (4,6):
        r=res[k]
        rh=[x['rho2'] for x in r]
        out['by_k'][str(k)]=dict(connected=sum(x['conn'] for x in r),pass_count=sum(x['ok'] for x in r),
            median_rho2=round(float(np.median(rh)),4),p90_rho2=round(float(np.percentile(rh,90)),4),
            ramanujan=round(r[0]['ram'],4),
            median_tmix_over_lnh=round(float(np.median([x['tmix']/math.log(x['h']) for x in r if x['tmix']])),3))
    out['pass_count_k6']=out['by_k']['6']['pass_count']
    out['h_range']=[min(c['h'] for c in curves),max(c['h'] for c in curves)]
    out['bits']=sorted(set(c['p'].bit_length() for c in curves))
    out['failures_k6']=[dict(h=x['h'],rho2=round(x['rho2'],3),tmix=x['tmix'],bound=x['bound'],conn=x['conn']) for x in res[6] if not x['ok']]
    print("ECDLP_RESULT_JSON: "+json.dumps(out))
main()
