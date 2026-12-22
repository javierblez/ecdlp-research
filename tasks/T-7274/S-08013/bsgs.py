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

def bsgs(P,Q,N,m,a,p):
    baby={}
    R=None
    for i in range(m):
        baby.setdefault(R,i)
        R=add(R,P,a,p)
    ops=m
    mP=R
    nmP=neg(mP,p)
    G=Q
    q=0
    while q*m<N:
        if G in baby:
            return q*m+baby[G],ops
        G=add(G,nmP,a,p);ops+=1;q+=1
    return None,ops

def main():
    rng=random.Random(7320)
    while True:
        p=rng.randrange(1<<17,1<<18)|3
        if p%4!=3 or not is_prime(p): continue
        a=rng.randrange(1,p);b=rng.randrange(p)
        if (4*a**3+27*b*b)%p==0: continue
        N=bsgs_order(a,b,p,rng)
        if N and is_prime(N) and N>(1<<17): break
    P=rand_point(a,b,p,rng)
    assert mul(N,P,a,p) is None
    sq=math.sqrt(N)
    ms=[int(sq/4),int(sq/2),math.isqrt(N)+(0 if math.isqrt(N)**2==N else 1),2*(math.isqrt(N)+(0 if math.isqrt(N)**2==N else 1))]
    res={};allok=True
    for m in ms:
        okc=0;opss=[]
        for _ in range(30):
            k=rng.randrange(0,N)
            Q=mul(k,P,a,p)
            kf,ops=bsgs(P,Q,N,m,a,p)
            okc+=(kf==k and mul(kf,P,a,p)==Q)
            opss.append(ops)
        allok=allok and okc==30
        mo=sum(opss)/30
        pred=m+N/(2*m)
        res[str(m)]=dict(m=m,m_over_sqrtN=round(m/sq,3),recovered=okc,trials=30,mean_ops=round(mo,1),mean_ops_over_sqrtN=round(mo/sq,3),model_ops_m_plus_N_over_2m=round(pred,1),ratio_to_model=round(mo/pred,3),max_ops=max(opss),worst_case_m_plus_N_over_m=round(m+N/m,1))
    out=dict(ok=bool(allok),p=p,N=N,sqrtN=round(sq,2),by_m=res,recovered_total=sum(v['recovered'] for v in res.values()),total=120,no_sub_sqrt_claim=True)
    print('ECDLP_RESULT_JSON: '+json.dumps(out))
main()
