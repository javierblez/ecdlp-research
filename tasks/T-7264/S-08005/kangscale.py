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

def kangaroo(P,Q,lo,W,a,p,table,L,rng,mean):
    ops=0
    tame={}
    pos=mul(lo+W,P,a,p);d=0
    N=2*isqrt(W)
    tame[pos]=d
    for _ in range(N):
        j=pos[0]%L
        pos=add(pos,table[j][1],a,p);d+=table[j][0];ops+=1
        tame[pos]=d
    dmax=d
    restarts=0
    while True:
        r0=rng.randrange(0,max(1,isqrt(W)))
        w=r0
        pos=add(Q,mul(r0,P,a,p),a,p)
        steps=0
        while w<=W+dmax+W:
            if pos in tame:
                k=lo+W+tame[pos]-w
                return k,ops,restarts
            j=pos[0]%L
            pos=add(pos,table[j][1],a,p);w+=table[j][0];ops+=1;steps+=1
        restarts+=1

def kangaroo2(P,Q,lo,W,a,p,table,L,rng,cap_ops):
    ops=0
    tame={}
    pos=mul(lo+W,P,a,p);d=0
    N=3*isqrt(W)
    tame[pos]=d
    for _ in range(N):
        j=pos[0]%L
        pos=add(pos,table[j][1],a,p);d+=table[j][0];ops+=1
        tame[pos]=d
    dmax=d
    restarts=0
    while ops<cap_ops:
        w=rng.randrange(0,max(2,W//8))
        pos=add(Q,mul(w,P,a,p),a,p)
        while w<=W+dmax+W and ops<cap_ops:
            if pos in tame:
                return lo+W+tame[pos]-w,ops,restarts
            j=pos[0]%L
            pos=add(pos,table[j][1],a,p);w+=table[j][0];ops+=1
        restarts+=1
    return None,ops,restarts

def pick_L(W):
    target=math.sqrt(W)/2
    return min(range(4,16),key=lambda L:abs((1<<L)/L-target))

def slope(xs,ys):
    n=len(xs);mx=sum(xs)/n;my=sum(ys)/n
    return sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)

def main():
    rng=random.Random(7264)
    while True:
        p=rng.randrange(1<<29,1<<30)|3
        if p%4!=3 or not is_prime(p): continue
        a=rng.randrange(1,p);b=rng.randrange(p)
        if (4*a**3+27*b*b)%p==0: continue
        r=bsgs_order(a,b,p,rng)
        if r and is_prime(r): break
    P=rand_point(a,b,p,rng)
    assert mul(r,P,a,p) is None
    trials=40
    res={};allok=True;samples={}
    for e in (12,14,16,18):
        W=1<<e;L=pick_L(W)
        table=[(1<<i,mul(1<<i,P,a,p)) for i in range(L)]
        mean=sum(t[0] for t in table)/L
        opss=[];okc=0;rst=0
        for _ in range(trials):
            lo=rng.randrange(0,r-W-1);k=lo+rng.randrange(0,W+1)
            Q=mul(k,P,a,p)
            kf,ops,rest=kangaroo2(P,Q,lo,W,a,p,table,L,rng,int(200*math.sqrt(W)))
            okc+=(kf is not None and kf==k and mul(kf,P,a,p)==Q);rst+=rest
            opss.append(ops)
        allok=allok and okc==trials
        samples[e]=opss
        mo=sum(opss)/trials
        res[str(e)]=dict(W=W,L=L,mean_step=round(mean,1),recovered=okc,trials=trials,restarts=rst,mean_ops=round(mo,1),mean_ops_over_sqrtW=round(mo/math.sqrt(W),3))
    xs=[float(e) for e in samples];ys=[math.log2(sum(v)/len(v)) for v in samples.values()]
    sl=slope(xs,ys)
    bs=[]
    for _ in range(2000):
        yb=[math.log2(sum(rng.choice(v) for _ in v)/len(v)) for v in samples.values()]
        bs.append(slope(xs,yb))
    bs.sort()
    lo_ci,hi_ci=bs[int(0.025*len(bs))],bs[int(0.975*len(bs))]
    out=dict(ok=bool(allok),p=p,r=r,by_W=res,loglog_slope_vs_W=round(sl*0.5/0.5,4),slope_ci95=[round(lo_ci,4),round(hi_ci,4)],slope_ci_contains_half=bool(lo_ci<=0.5<=hi_ci),slope_within_0p1_of_half=bool(abs(sl-0.5)<=0.1),no_sub_sqrt_claim=True)
    print('ECDLP_RESULT_JSON: '+json.dumps(out))
main()
