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

def f3(b,x1,x2,x3,p):
    return ((x1-x2)**2*x3**2-2*(x1*x2*(x1+x2)+2*b)*x3+x1**2*x2**2-4*b*(x1+x2))%p

def perms_equal(b,x1,x2,x3,p):
    v=f3(b,x1,x2,x3,p)
    return all(f3(b,*q,p)==v for q in ((x2,x1,x3),(x1,x3,x2),(x2,x3,x1),(x3,x1,x2),(x3,x2,x1)))

def valid_table(p,b,B):
    ys={}
    for x in range(B):
        f=(x*x*x+b)%p
        y=pow(f,(p+1)//4,p)
        if y*y%p==f and y!=0: ys[x]=y
    return ys

def relations(p,b,B,ys):
    xs=sorted(ys)
    rels=[]
    for i,x1 in enumerate(xs):
        y1=ys[x1]
        for x2 in xs[i+1:]:
            y2=ys[x2]
            D=(x1-x2)*(x1-x2)%p
            if D==0: continue
            c=(x1*x2*(x1+x2)+2*b)%p
            Di=pow(D,-1,p)
            for sg in (1,-1):
                x3=((c+sg*2*y1*y2)*Di)%p
                if x3<B: rels.append((x1,x2,x3))
    return rels

def check_relation(p,b,rel,ys3):
    x1,x2,x3=rel
    if f3(b,x1,x2,x3,p)!=0: return False
    f=(x3**3+b)%p
    y3=pow(f,(p+1)//4,p)
    if y3*y3%p!=f: return False
    P1=(x1,pow((x1**3+b)%p,(p+1)//4,p));P2=(x2,pow((x2**3+b)%p,(p+1)//4,p));P3=(x3,y3)
    for e2 in (1,-1):
        Q2=P2 if e2==1 else neg(P2,p)
        S=add(P1,Q2,0,p)
        if S is None: continue
        for e3 in (1,-1):
            Q3=P3 if e3==1 else neg(P3,p)
            if add(S,Q3,0,p) is None: return True
    return False

def brute(p,b,B,ys):
    n=0
    for x1 in range(B):
        for x2 in range(x1+1,B):
            for x3 in range(B):
                if x1 in ys and x2 in ys and x3 in ys and f3(b,x1,x2,x3,p)==0: n+=1
    return n

def main():
    rng=random.Random(7282)
    rows=[];allok=True
    cur=[]
    for bits in (14,15,16,17,18):
        while True:
            p=rng.randrange(1<<(bits-1),1<<bits)|3
            if p%12!=7 or not is_prime(p): continue
            b=rng.randrange(1,p)
            r=bsgs_order(0,b,p,rng)
            if r and is_prime(r) and r%3==1:
                P=rand_point(0,b,p,rng)
                if mul(r,P,0,p) is None: break
        cur.append((p,b,r))
    pb,bb,rb=cur[0]
    Bs=60
    ysb=valid_table(pb,bb,Bs)
    formula_small=len(relations(pb,bb,Bs,ysb))
    brute_small=brute(pb,bb,Bs,ysb)
    for p,b,r in cur:
        B=round((1200*p)**(1/3))
        ys=valid_table(p,b,B)
        rels=relations(p,b,B,ys)
        okc=sum(check_relation(p,b,rl,ys) for rl in rels)
        distinct=len({tuple(sorted(rl)) for rl in rels})
        allok=allok and okc==len(rels)
        pred=B**3/(4*p)
        rows.append(dict(p=p,r=r,B=B,valid_x=len(ys),relations=len(rels),exact_group_check=okc,distinct_unordered_triples=distinct,events_per_triple=round(len(rels)/distinct,3),pred_B3_over_4p=round(pred,1),ratio_obs_to_pred=round(len(rels)/pred,3),obs_over_B3_over_p=round(len(rels)/(B**3/p),3)))
    ratios=[x['ratio_obs_to_pred'] for x in rows]
    dist_ratios=[x['distinct_unordered_triples']/(x['pred_B3_over_4p']/3) for x in rows]
    out=dict(ok=bool(allok and formula_small==brute_small),curves=rows,small_check=dict(p=pb,B=Bs,formula=formula_small,brute=brute_small),
      ratio_min=min(ratios),ratio_max=max(ratios),ratio_mean=round(sum(ratios)/len(ratios),3),distinct_ratio_min=round(min(dist_ratios),3),distinct_ratio_max=round(max(dist_ratios),3),no_sub_sqrt_claim=True)
    print('ECDLP_RESULT_JSON: '+json.dumps(out))
main()
