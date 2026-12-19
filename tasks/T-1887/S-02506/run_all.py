import json,subprocess,sys,os
from concurrent.futures import ThreadPoolExecutor
NC=8; NT=5
WS={24:[2,4,6,8,10,12,14,16],32:[2,4,6,8,10,12,14,16,18,20],40:[2,4,6,8,10,12,14,16,18,20,22,24],48:[2,4,6,8,10,12,14,16,18,20,22,24,26,28]}
CUR={b:json.load(open(f"curves{b}.json"))[:NC] for b in WS}
def job(a):
    b,ci,w=a; c=CUR[b][ci]; seed=7000*b+100*ci+w
    args=[str(c["p"]),str(c["b"]),str(c["r"]),str(c["P"][0]),str(c["P"][1])]
    o=subprocess.run(["./mitm"]+args+[str(w),str(NT),str(seed)],capture_output=True,text=True)
    assert o.returncode==0,(a,o.stderr)
    ms=[json.loads(l) for l in o.stdout.splitlines()]
    nf=f"nl_{b}_{ci}_{w}.txt"; open(nf,"w").write("\n".join(str(m["n"]) for m in ms)+"\n")
    db=max(1,b//2-9)
    o=subprocess.run(["./rho28"]+args+[str(c["beta"]),str(c["lam"]),str(NT),str(seed),str(db),"32","0","0","4","0","0","2","0","2",nf],capture_output=True,text=True)
    assert o.returncode==0 and not o.stderr,(a,o.stderr)
    rs=[json.loads(l) for l in o.stdout.splitlines()]
    os.remove(nf)
    out=[]
    for k,(m,r) in enumerate(zip(ms,rs)):
        assert m["n"]==r["n"]
        out.append(dict(b=b,curve=ci,w=w,inst=k,r=c["r"],n=m["n"],m_ok=m["ok"],m_adds=m["adds"],m_pre=m["pre"],m_tab=m["tab_adds"],m_enum=m["enum_adds"],m_peak=m["peak_entries"],m_totent=m["tot_entries"],m_tried=m["splits_tried"],m_splits=m["splits_total"],m_itrue=m["itrue"],m_true=m["true_split_adds"],m_before=m["before_true"],m_full=m["full_adds"],m_verify=m["verify"],
            r_ok=r["ok"],r_walk=r["adds"],r_ops=r["ops"],r_pre=r["pre"],r_restarts=r["restarts"],r_dps=r["dps"],r_db=db))
    return out
if __name__=="__main__":
    jobs=[(b,ci,w) for b in WS for w in WS[b] for ci in range(NC)]
    jobs.sort(key=lambda a:-(a[0]*100+a[2]))   # heavy first
    with ThreadPoolExecutor(int(sys.argv[1])) as ex: out=list(ex.map(job,jobs))
    res=[x for r in out for x in r]; json.dump(res,open("raw.json","w"),separators=(",",":"))
    print(len(res),sum(x["m_ok"] for x in res),sum(x["r_ok"] for x in res))
