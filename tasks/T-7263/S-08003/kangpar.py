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

def par_kangaroo(P,Q,lo,W,a,p,table,L,M,D,rng,cap):
    half=M//2
    ks=[]
    for i in range(half):
        s=lo+W//2+rng.randrange(-W//4,W//4+1)
        ks.append(['t',mul(s,P,a,p),s])
    for i in range(half):
        o=rng.randrange(0,W//4+1)
        ks.append(['w',add(Q,mul(o,P,a,p),a,p),o])
    dps={}
    ndp=0
    for rounds in range(1,cap+1):
        for kg in ks:
            typ,pos,val=kg
            j=(pos[0]//D)%L
            pos=add(pos,table[j][1],a,p)
            val+=table[j][0]
            kg[1]=pos;kg[2]=val
            if pos[0]%D==0:
                e=dps.get(pos)
                if e is None:
                    dps[pos]=(typ,val);ndp+=1
                else:
                    t2,v2=e
                    if t2!=typ:
                        k=(val-v2) if typ=='t' else (v2-val)
                        return k,rounds,ndp,True
                    if v2!=val:
                        off=rng.randrange(1,W//4)
                        kg[1]=add(pos,mul(off,P,a,p),a,p);kg[2]=val+off
    return None,cap,ndp,False

def main():
    rng=random.Random(3190)
    p=1000003
    while True:
        a=rng.randrange(1,p);b=rng.randrange(p)
        if (4*a**3+27*b*b)%p==0: continue
        r=bsgs_order(a,b,p,rng)
        if r and is_prime(r): break
    P=rand_point(a,b,p,rng)
    assert mul(r,P,a,p) is None
    L=10
    table=[(1<<i,mul(1<<i,P,a,p)) for i in range(L)]
    W=1<<16;D=16;trials=12
    res={}
    allok=True
    for M in (2,4,8):
        walls=[];tots=[];dpc=[];okc=0
        for _ in range(trials):
            lo=rng.randrange(0,r-W-1)
            k=lo+rng.randrange(0,W+1)
            Q=mul(k,P,a,p)
            kf,rounds,ndp,found=par_kangaroo(P,Q,lo,W,a,p,table,L,M,D,rng,200000)
            ok=found and kf==k and mul(kf,P,a,p)==Q
            okc+=ok
            walls.append(rounds);tots.append(rounds*M);dpc.append(ndp)
        allok=allok and okc==trials
        res[str(M)]=dict(trials=trials,recovered=okc,mean_wall_steps=round(sum(walls)/trials,1),mean_total_steps=round(sum(tots)/trials,1),
            mean_total_over_sqrtW=round(sum(tots)/trials/math.sqrt(W),3),mean_dps=round(sum(dpc)/trials,1))
    base=res['2']['mean_wall_steps']
    for M in res: res[M]['speedup_vs_M2']=round(base/res[M]['mean_wall_steps'],3)
    out=dict(ok=bool(allok),p=p,r=r,W=W,D=D,by_M=res,no_sub_sqrt_claim=True)
    print('ECDLP_RESULT_JSON: '+json.dumps(out))
main()
