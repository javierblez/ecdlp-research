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

def small_profile(N,limit=10**6):
    fs={};n=N;d=2
    while d<=limit:
        if n%d==0:
            while n%d==0: fs[d]=fs.get(d,0)+1;n//=d
        d+=1 if d==2 else 2
    return dict(small_factors={str(k):v for k,v in fs.items()},cofactor_bits=n.bit_length(),cofactor_is_prime=is_prime(n) if n>1 else None,
        small_part_bits=round(math.log2(N//n),2) if N//n>1 else 0.0)

def main():
    primes=[];p=1000
    while len(primes)<25:
        p+=1
        if p%3==1 and is_prime(p): primes.append(p)
    ok=True;reps=0
    for p in primes:
        c=cornacchia3(p)
        ok=ok and c is not None and (c[0]**2+3*c[1]**2==p)
        for u in range(0,math.isqrt(4*p//3)+1):
            tt=4*p-3*u*u
            t=math.isqrt(tt)
            if t*t==tt:
                for st in (1,-1):
                    for su in (1,-1):
                        reps+=1
                        ok=ok and identities(p,st*t,su*u)
    P=2**256-2**32-977
    n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    t=P+1-n
    x,y=cornacchia3(P)
    traces=sorted([2*x,-2*x,x+3*y,-(x+3*y),x-3*y,-(x-3*y)])
    t_in=t in traces
    u2=(4*P-t*t)
    u_ok=u2%3==0 and math.isqrt(u2//3)**2==u2//3
    u=math.isqrt(u2//3)
    sec_ident=identities(P,t,u)
    orders=sorted(P+1-tt for tt in traces)
    prof={}
    for tt in traces:
        N=P+1-tt
        prof[str(tt)]=dict(order_bits=N.bit_length(),is_secp256k1_order=(N==n),**small_profile(N))
    out=dict(ok=bool(ok and t_in and u_ok and sec_ident and n in orders),primes=len(primes),representations_checked=reps,
      secp256k1=dict(p_mod_3=P%3,t_in_cornacchia_trace_set=t_in,norm_form_exact=u_ok,identities_hold=sec_ident,n_among_six_orders=n in orders,twist_profiles=prof),
      no_sub_sqrt_claim=True)
    print("ECDLP_RESULT_JSON: "+json.dumps(out))
main()
