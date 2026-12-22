import json, math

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

def sqrt_mod(n,p):
    n%=p
    if pow(n,(p-1)//2,p)!=1: return None
    if p%4==3: return pow(n,(p+1)//4,p)
    q=p-1;s=0
    while q%2==0: q//=2;s+=1
    z=2
    while pow(z,(p-1)//2,p)!=p-1: z+=1
    m,c,t,r=s,pow(z,q,p),pow(n,q,p),pow(n,(q+1)//2,p)
    while t!=1:
        i=0;tt=t
        while tt!=1: tt=tt*tt%p;i+=1
        b=pow(c,1<<(m-i-1),p);m=i;c=b*b%p;t=t*c%p;r=r*b%p
    return r

def cornacchia3(p):
    r0=sqrt_mod(-3,p)
    if r0 is None: return None
    if r0<=p//2: r0=p-r0
    a,b=p,r0
    lim=math.isqrt(p)
    while b>lim: a,b=b,a%b
    x=b
    rest=p-x*x
    if rest%3: return None
    y=math.isqrt(rest//3)
    return (x,y) if x*x+3*y*y==p else None

def identities(p,t,u):
    return ((p+1-t)*(p+1+t)==(p-1)**2+3*u*u and
            (2*(p+1)-(t+3*u))*(2*(p+1)+(t+3*u))==4*(p-1)**2+3*(t-u)**2 and
            (2*(p+1)-(t-3*u))*(2*(p+1)+(t-3*u))==4*(p-1)**2+3*(t+u)**2)

from fractions import Fraction

def six_traces(p):
    x,y=cornacchia3(p)
    return sorted([2*x,-2*x,x+3*y,-(x+3*y),x-3*y,-(x-3*y)]),x,y

def check_prime(p,actual_t=None):
    tr,x,y=six_traces(p)
    Ns=[p+1-t for t in tr]
    prod=1
    for N in Ns: prod*=N
    t=2*x;u=2*y
    A=(p-1)**2+3*u*u
    B=4*(p-1)**2+3*(t-u)**2
    C=4*(p-1)**2+3*(t+u)**2
    exact=(16*prod==A*B*C)
    bound=prod>=(p-1)**6
    ratio=Fraction(prod,(p-1)**6)
    return exact,bound,ratio,(actual_t is None or actual_t in tr)

def main():
    primes=[];p=1000
    while len(primes)<25:
        p+=1
        if p%3==1 and is_prime(p): primes.append(p)
    ok=True;minr=None;rows=0
    for p in primes:
        e,b,r,_=check_prime(p)
        ok=ok and e and b
        minr=r if minr is None or r<minr else minr
        rows+=1
    P=2**256-2**32-977
    n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    e,b,r,tin=check_prime(P,P+1-n)
    out=dict(ok=bool(ok and e and b and tin),primes=rows,all_exact_equalities=bool(ok),all_bounds=bool(ok),min_ratio_primes=round(float(minr),6),
      secp256k1=dict(exact_16prod_equals_ABC=e,product_ge_bound=b,ratio=round(float(r),12),secp_order_among_six=tin),no_sub_sqrt_claim=True)
    print("ECDLP_RESULT_JSON: "+json.dumps(out))
main()
