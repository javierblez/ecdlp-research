#!/usr/bin/env python3
"""T-1960 verifier: certifies 44-bit j=0 curves, checks planted targets,
seed equality across policies, recomputes cell means / paired ratios with
cluster-bootstrap CIs / spawn-inclusive totals from shipped rows."""
import json,math,random,os,statistics
HERE=os.path.dirname(os.path.abspath(__file__))
D=json.load(open(os.path.join(HERE,"data1960_ship.json")))
curves,insts,rows=D["curves"],D["instances"],D["rows"]
# rows: pol,DB,idx,seed,ok,k,adds,dps,entries,useless,escapes,capped,spawns,degen,dp_end,cyc,reseed_ops
def is_prime(n):
    if n<2:return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0:return n==q
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True
def add(P,Q,p):
    if P is None:return Q
    if Q is None:return P
    x1,y1=P;x2,y2=Q
    if x1==x2 and (y1+y2)%p==0:return None
    lam=((3*x1*x1)*pow(2*y1,-1,p) if P==Q else (y2-y1)*pow(x2-x1,-1,p))%p
    x3=(lam*lam-x1-x2)%p;return (x3,(lam*(x1-x3)-y1)%p)
def mul(k,P,p):
    R=None
    while k:
        if k&1:R=add(R,P,p)
        P=add(P,P,p);k>>=1
    return R
out={}
cok=0
for cv in curves:
    p,b,r,beta,lam=cv["p"],cv["b"],cv["r"],cv["beta"],cv["lam"];P=tuple(cv["P"])
    assert is_prime(p) and is_prime(r) and p%3==1
    assert (P[1]*P[1]-P[0]**3-b)%p==0 and mul(r,P,p) is None
    assert beta!=1 and pow(beta,3,p)==1 and (lam*lam+lam+1)%r==0
    assert mul(lam,P,p)==(beta*P[0]%p,P[1]); cok+=1
out["curves_ok"]=cok
tok=0
for ci,Qx,Qy,n in insts:
    cv=curves[ci]
    assert mul(n,tuple(cv["P"]),cv["p"])==(Qx,Qy); tok+=1
out["targets_ok"]=tok
out["rows"]=len(rows); out["ok_rows"]=sum(r[4] for r in rows)
# seed equality: same seed for same idx across all pol/DB
seeds={}
for r in rows: seeds.setdefault(r[2],set()).add(r[3])
out["seed_equal_instances"]=sum(1 for v in seeds.values() if len(v)==1)
cells={}
for r in rows: cells.setdefault((r[0],r[1]),[]).append(r)
def mean(v):return sum(v)/len(v)
tab={}
for (pol,DB),rs in sorted(cells.items()):
    rs=sorted(rs,key=lambda r:r[2])
    tab[(pol,DB)]=dict(n=len(rs),ok=sum(r[4] for r in rs),adds=mean([r[6] for r in rs]),
        dps=sum(r[7] for r in rs),entries=sum(r[8] for r in rs),useless=sum(r[9] for r in rs),
        escapes=sum(r[10] for r in rs),capped=sum(r[11] for r in rs),spawns=sum(r[12] for r in rs),
        degen=sum(r[13] for r in rs),dp_end=sum(r[14] for r in rs),cyc=sum(r[15] for r in rs),
        reseed_ops=sum(r[16] for r in rs),per=[r[6] for r in rs],sp_per=[r[12] for r in rs])
    out[f"adds_{pol}_{DB}"]=round(tab[(pol,DB)]["adds"])
    out[f"spawns_{pol}_{DB}"]=tab[(pol,DB)]["spawns"]
# paired ratios, cluster bootstrap over 10 curves (idx//20)
rng=random.Random(1960)
for pol in (1,2):
    for DB in (10,12,14):
        con=tab[(0,DB)]["per"]; res=tab[(pol,DB)]["per"]
        ratio=sum(res)/sum(con); sl=[]
        for _ in range(2000):
            sc=sr=0
            for _ in range(10):
                c=rng.randrange(10)
                sc+=sum(con[c*20:c*20+20]); sr+=sum(res[c*20:c*20+20])
            sl.append(sr/sc)
        sl.sort()
        out[f"ratio_{pol}_{DB}"]=round(ratio,4)
        out[f"ci_{pol}_{DB}"]=[round(sl[50],4),round(sl[1949],4)]
        # spawn-inclusive ratio at prices
        for price in (0,50,100,200,500,1000):
            tc=sum(con)+price*sum(tab[(0,DB)]["sp_per"])
            tr=sum(res)+price*sum(tab[(pol,DB)]["sp_per"])
            out[f"spawnratio_{pol}_{DB}_{price}"]=round(tr/tc,4)
        saved=sum(con)-sum(res); extra=sum(tab[(pol,DB)]["sp_per"])-sum(tab[(0,DB)]["sp_per"])
        out[f"breakeven_{pol}_{DB}"]=round(saved/extra,1) if extra>0 else None
out["reseed_ops_per_spawn"]=round(sum(r[16] for r in rows)/sum(r[12] for r in rows),2)
out["ok"]=bool(out["rows"]==1800 and out["ok_rows"]==1800 and out["curves_ok"]==10
               and out["targets_ok"]==200 and out["seed_equal_instances"]==200
               and all(v["n"]==200 and v["ok"]==200 for v in tab.values()))
print(json.dumps(out))
