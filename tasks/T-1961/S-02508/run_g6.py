import json,subprocess,sys,os
from concurrent.futures import ThreadPoolExecutor
old=json.load(open("raw.json"))
WS={40:range(8,21,2),48:range(8,23,2)}
CUR={b:json.load(open(f"curves{b}.json"))[:8] for b in WS}
DB={40:9,48:12};J=256
groups={}
for x in old:
    if x["b"] in WS and x["w"] in WS[x["b"]]: groups.setdefault((x["b"],x["curve"],x["w"]),[]).append(x)
def job(key):
    b,ci,w=key; xs=sorted(groups[key],key=lambda x:x["inst"]); c=CUR[b][ci]; seed=9000*b+100*ci+w
    args=[str(c["p"]),str(c["b"]),str(c["r"]),str(c["P"][0]),str(c["P"][1])]
    nf=f"nl_{b}_{ci}_{w}.txt"; open(nf,"w").write("\n".join(str(x["n"]) for x in xs)+"\n")
    o=subprocess.run(["./rho28"]+args+[str(c["beta"]),str(c["lam"]),"5",str(seed),str(DB[b]),str(J),"0","0","12","0","0","2","0","0",nf],capture_output=True,text=True)
    assert o.returncode==0 and not o.stderr,(key,o.stderr)
    rs=[json.loads(l) for l in o.stdout.splitlines()]; os.remove(nf)
    out=[]
    for x,r in zip(xs,rs):
        assert x["n"]==r["n"]
        out.append(dict(b=b,curve=ci,w=w,inst=x["inst"],r=x["r"],n=x["n"],m_ok=x["m_ok"],m_exact=x["m_exact"],m_adds=x["m_adds"],m_peak=x["m_peak"],m_tried=x["m_tried"],m_full=x["m_full"],m_true=x["m_true"],m_pre=x["m_pre"],
          n_tot=x["r_walk"]+x["r_ops"],n_ok=x["r_ok"],g_walk=r["adds"],g_ops=r["ops"],g_ok=r["ok"],g_dps=r["dps"],g_aborts=r["aborts"],g_restarts=r["restarts"]))
    return out
with ThreadPoolExecutor(10) as ex: out=list(ex.map(job,sorted(groups)))
res=[x for r in out for x in r]; json.dump(res,open("raw_g6.json","w"),separators=(",",":")); print(len(res),sum(x["g_ok"] for x in res))
