import json,subprocess,sys,os
from concurrent.futures import ThreadPoolExecutor
old=json.load(open("raw_pass1.json"))
NC=8;NT=5
CUR={b:json.load(open(f"curves{b}.json"))[:NC] for b in (24,32,40,48)}
groups={}
for x in old: groups.setdefault((x["b"],x["curve"],x["w"]),[]).append(x)
def job(key):
    b,ci,w=key; xs=sorted(groups[key],key=lambda x:x["inst"]); c=CUR[b][ci]; seed=7000*b+100*ci+w
    args=[str(c["p"]),str(c["b"]),str(c["r"]),str(c["P"][0]),str(c["P"][1])]
    nf=f"nl2_{b}_{ci}_{w}.txt"; open(nf,"w").write("\n".join(str(x["n"]) for x in xs)+"\n")
    db=max(1,b//2-10)
    o=subprocess.run(["./rho28"]+args+[str(c["beta"]),str(c["lam"]),str(NT),str(seed),str(db),"32","0","0","12","0","0","2","0","2",nf],capture_output=True,text=True)
    assert o.returncode==0 and not o.stderr,(key,o.stderr)
    rs=[json.loads(l) for l in o.stdout.splitlines()]; os.remove(nf)
    ms=None
    if any(not x["m_ok"] for x in xs) or True:
        o=subprocess.run(["./mitm"]+args+[str(w),str(NT),str(seed)],capture_output=True,text=True) if (b<=32 or w<=12 or any(not x["m_ok"] for x in xs)) else None
        if o is not None:
            assert o.returncode==0,(key,o.stderr); ms=[json.loads(l) for l in o.stdout.splitlines()]
    out=[]
    for k,(x,r) in enumerate(zip(xs,rs)):
        assert x["n"]==r["n"]
        y=dict(x); y.update(r_ok=r["ok"],r_walk=r["adds"],r_ops=r["ops"],r_pre=r["pre"],r_restarts=r["restarts"],r_dps=r["dps"],r_db=db,r_aborts=r["aborts"])
        if ms is not None:
            m=ms[k]; assert m["n"]==x["n"] and m["adds"]==x["m_adds"]
            y["m_ok"]=m["ok"]; y["m_exact"]=m["exact"]
        else: y["m_exact"]=x["m_ok"]
        out.append(y)
    return out
if __name__=="__main__":
    keys=sorted(groups,key=lambda k:-(k[0]*100+k[2]))
    with ThreadPoolExecutor(int(sys.argv[1])) as ex: out=list(ex.map(job,keys))
    res=[x for r in out for x in r]; json.dump(res,open("raw.json","w"),separators=(",",":"))
    print(len(res),sum(x["m_ok"] for x in res),sum(x["m_exact"] for x in res),sum(x["r_ok"] for x in res))
