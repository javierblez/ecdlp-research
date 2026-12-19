#!/usr/bin/env python3
"""T-2021 verifier (stdlib only): certifies 10 curves + 300 targets
([n]P=Q), checks 2100 rows all ok / zero cap restarts, recomputes
per-arm mean DB14-DB10 increments, log-log slopes vs w, paired-seed
and curve-cluster bootstrap 95% CIs (B=4000, seed 2021), arm slope
differences, and mean never-DP14 counts, from data2021_ship.json."""
import json, math, random, sys
D=json.load(open("data2021_ship.json"))
WS=[2,4,8,16,32,64,128]; ARMS=["S","Dpriv","Dpair"]
def isprime(n):
    if n<2: return False
    for q in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n%q==0: return n==q
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in [2,325,9375,28178,450775,9780504,1795265022]:
        if a%n==0: continue
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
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
curves=D["curves"]; assert len(curves)==10
for cv in curves:
    p,r,b=cv["p"],cv["r"],cv["b"]; P=tuple(cv["P"])
    assert isprime(p) and isprime(r) and p.bit_length()==40 and r.bit_length()==40
    assert (P[1]*P[1]-P[0]**3-b)%p==0
    assert mul(r,P,p) is None
    assert pow(cv["beta"],3,p)==1 and cv["beta"]!=1
    assert (cv["lam"]*cv["lam"]+cv["lam"]+1)%r==0
    assert mul(cv["lam"],P,p)==(cv["beta"]*P[0]%p,P[1])
targets=D["targets"]; assert len(targets)==300
for ci,ti,n,Q in targets:
    cv=curves[ci]
    assert mul(n,tuple(cv["P"]),cv["p"])==tuple(Q)
rows=D["rows"]; assert len(rows)==2100
# row: [w,idx,ci, S10,S14,Dpriv10,Dpriv14,Dpair10,Dpair14,
#       S14never,Dpriv14never,Dpair14never, S14dps,Dpriv14dps,Dpair14dps,
#       capped,ok]
assert all(r[16]==1 for r in rows), "not all rows ok (k=n in all 6 arm/densities)"
assert sum(r[15] for r in rows)==0, "cap restarts nonzero"
incr={a:{w:[0]*300 for w in WS} for a in ARMS}
never14={a:{w:[0]*300 for w in WS} for a in ARMS}
for r in rows:
    w,idx=r[0],r[1]
    for ai,a in enumerate(ARMS):
        incr[a][w][idx]=r[3+2*ai+1]-r[3+2*ai]
        never14[a][w][idx]=r[9+ai]
def means(samp):
    return {a:[sum(map(incr[a][w].__getitem__,samp))/len(samp) for w in WS] for a in ARMS}
def slope(ms):
    xs=[math.log(w) for w in WS]; ys=[math.log(m) for m in ms]
    mx=sum(xs)/7; my=sum(ys)/7
    return sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
base=means(list(range(300)))
slopes={a:slope(base[a]) for a in ARMS}
rng=random.Random(2021); B=4000
boot={a:[] for a in ARMS}; diffs={"Dpriv-S":[],"Dpair-S":[]}
for _ in range(B):
    samp=[rng.randrange(300) for _ in range(300)]
    m=means(samp); sl={a:slope(m[a]) for a in ARMS}
    for a in ARMS: boot[a].append(sl[a])
    diffs["Dpriv-S"].append(sl["Dpriv"]-sl["S"]); diffs["Dpair-S"].append(sl["Dpair"]-sl["S"])
bootc={a:[] for a in ARMS}; diffc={"Dpriv-S":[],"Dpair-S":[]}
for _ in range(B):
    samp=[]
    for _ in range(10):
        c=rng.randrange(10); samp+=list(range(c*30,c*30+30))
    m=means(samp); sl={a:slope(m[a]) for a in ARMS}
    for a in ARMS: bootc[a].append(sl[a])
    diffc["Dpriv-S"].append(sl["Dpriv"]-sl["S"]); diffc["Dpair-S"].append(sl["Dpair"]-sl["S"])
def ci(v): v=sorted(v); return [round(v[int(0.025*len(v))],4),round(v[int(0.975*len(v))],4)]
out={"ok":True,"rows":len(rows),"curves_ok":10,"targets_ok":300,"capped_total":0,
 "slopes":{a:round(slopes[a],4) for a in ARMS},
 "paired_ci":{a:ci(boot[a]) for a in ARMS},"cluster_ci":{a:ci(bootc[a]) for a in ARMS},
 "diff_paired":{k:ci(v) for k,v in diffs.items()},"diff_cluster":{k:ci(v) for k,v in diffc.items()},
 "mean_incr":{a:[round(m) for m in base[a]] for a in ARMS},
 "mean_never14":{a:[round(sum(never14[a][w])/300,2) for w in WS] for a in ARMS}}
print(json.dumps(out,indent=1))
