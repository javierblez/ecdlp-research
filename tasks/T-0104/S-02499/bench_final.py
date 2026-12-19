import json, random, time, math, statistics
from rho import rho_plain, rho_autom, emul
insts=[i for i in json.load(open('instances.json')) if i.get('verified')]
res=[]
for inst in insts:
    rb=inst['r'].bit_length()
    trials = 20 if rb<=30 else 8
    p,r,b=inst['p'],inst['r'],inst['b']
    rng=random.Random(99)
    P=None
    while P is None:
        x=rng.randrange(p); v=(x*x*x+b)%p
        y=pow(v,(p+1)//4,p)
        if y*y%p==v: P=(x,y)
    opsA=[];opsB=[];ok=True
    t0=time.time()
    for s in range(trials):
        n=rng.randrange(r); Q=emul(n,P,p)
        nA,oA=rho_plain(P,Q,p,r,seed=s)
        nB,oB=rho_autom(P,Q,p,r,inst['beta'],inst['lambda'],seed=s)
        if not (nA==n and nB==n): ok=False; break
        opsA.append(oA);opsB.append(oB)
    if not ok:
        print(json.dumps({"k":inst["k"],"error":"fail"}),flush=True); continue
    mA=sum(opsA)/len(opsA); mB=sum(opsB)/len(opsB)
    rec={"k":inst["k"],"r_bits":rb,"trials":trials,
         "mean_plain_ops":round(mA),"mean_auto_ops":round(mB),
         "median_plain":round(statistics.median(opsA)),"median_auto":round(statistics.median(opsB)),
         "ratio_medians":round(statistics.median(opsA)/max(1,statistics.median(opsB)),3),
         "speedup_mean":round(mA/mB,3),"sqrt6":round(math.sqrt(6),3),
         "wall_s":round(time.time()-t0,1)}
    print(json.dumps(rec),flush=True)
    res.append(rec)
json.dump(res,open('rho_results.json','w'),indent=1)
print("done")
