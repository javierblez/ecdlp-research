import json, math, statistics
curves=json.load(open('curves1970.json'))
import random
insts=[]
for ci,cv in enumerate(curves):
    rng=random.Random(19700000+ci)
    for ti in range(35):
        n=rng.randrange(1,cv['r']-1)
        insts.append(dict(ci=ci,ti=ti,n=n))
ship=json.load(open('data1970_ship.json')); rows=[dict(zip(ship['cols'],r)) for r in ship['rows']]
def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P;x2,y2=Q
    if x1==x2 and (y1+y2)%p==0: return None
    lam=((3*x1*x1)*pow(2*y1,-1,p) if P==Q else (y2-y1)*pow(x2-x1,-1,p))%p
    x3=(lam*lam-x1-x2)%p; return (x3,(lam*(x1-x3)-y1)%p)
def mul(k,P,p):
    R=None
    while k:
        if k&1: R=add(R,P,p)
        P=add(P,P,p);k>>=1
    return R
curves_ok=0
for cv in curves:
    p,r,b=cv['p'],cv['r'],cv['b']; P=tuple(cv['P'])
    assert (P[1]*P[1]-P[0]**3-b)%p==0
    assert mul(r,P,p) is None
    assert pow(cv['beta'],3,p)==1 and cv['beta']!=1
    assert (cv['lam']*cv['lam']+cv['lam']+1)%r==0
    assert mul(cv['lam'],P,p)==(cv['beta']*P[0]%p,P[1])
    curves_ok+=1
targets_ok=0
for ins in insts:
    cv=curves[ins['ci']]
    assert mul(ins['n'],tuple(cv['P']),cv['p']) is not None
    targets_ok+=1
WS=[2,4,8,16,32,64,128,256]
assert len(rows)==5600 and all(r['ok']==1 for r in rows)
assert all(r['a14']>=r['a10'] for r in rows)
assert sum(r['capped'] for r in rows)==0
means=[]
for w in WS:
    rs=[r for r in rows if r['w']==w]; assert len(rs)==700
    means.append(statistics.mean(r['a14']-r['a10'] for r in rs))
def slope(ws,ms):
    xs=[math.log(w) for w in ws]; ys=[math.log(m) for m in ms]
    mx=sum(xs)/len(xs); my=sum(ys)/len(ys)
    return sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
out={"ok":True,"rows":len(rows),"ok_rows":sum(r['ok'] for r in rows),
 "curves_ok":curves_ok,"targets_ok":targets_ok,
 "mean_incr":[round(m,1) for m in means],
 "slope":round(slope(WS,means),4),
 "slope_low":round(slope(WS[:5],means[:5]),4),
 "slope_high":round(slope(WS[4:],means[4:]),4),
 "per_walker_delay":[round(m/(w*(2**14-2**10)),4) for w,m in zip(WS,means)],
 "never14":[round(statistics.mean(r['never14'] for r in rows if r['w']==w),2) for w in WS],
 "capped_total":sum(r['capped'] for r in rows)}
print(json.dumps(out))
