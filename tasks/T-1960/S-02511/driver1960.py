import json,subprocess,sys,time,os
from concurrent.futures import ProcessPoolExecutor
HERE="/home/hatch/workspace/ecdlp"
curves=json.load(open(f"{HERE}/curves1566.json"))["44"]
insts=[i for i in json.load(open(f"{HERE}/instances1597.json")) if i["bits"]==44]
assert len(curves)==10 and len(insts)==200
def one(job):
    pol,DB,idx=job; ins=insts[idx]; cv=curves[ins["ci"]]
    seed=1960000+idx  # policy- and DB-independent
    args=[str(cv["p"]),str(cv["b"]),str(cv["r"]),str(cv["beta"]),str(cv["lam"]),
          str(cv["P"][0]),str(cv["P"][1]),str(ins["Q"][0]),str(ins["Q"][1]),
          "256",str(DB),str(seed),str(pol),"200000000"]
    t=time.time()
    out=subprocess.run([f"{HERE}/g6_1960"]+args,capture_output=True,text=True)
    wall=time.time()-t
    f=out.stdout.split()
    if len(f)!=13: return None
    solved,k,adds,dps,entries,useless,esc,capped,spawns,degen,dp_end,cyc,rops=map(int,f)
    return dict(pol=pol,DB=DB,idx=idx,ci=ins["ci"],seed=seed,solved=solved,k=k,n=ins["n"],
                ok=int(solved==1 and k==ins["n"]),adds=adds,dps=dps,entries=entries,useless=useless,
                escapes=esc,capped=capped,spawns=spawns,degen=degen,dp_end=dp_end,cyc=cyc,
                reseed_ops=rops,wall=round(wall,4))
if __name__=="__main__":
    jobs=[(pol,DB,idx) for pol in (0,1,2) for DB in (10,12,14) for idx in range(200)]
    path=f"{HERE}/data1960.jsonl"; have=set()
    if os.path.exists(path):
        for l in open(path):
            r=json.loads(l); have.add((r["pol"],r["DB"],r["idx"]))
    jobs=[j for j in jobs if j not in have]
    print("have",len(have),"queued",len(jobs),flush=True)
    done=0
    with open(path,"a") as fh, ProcessPoolExecutor(max_workers=4) as ex:
        for r in ex.map(one,jobs,chunksize=4):
            if r: fh.write(json.dumps(r)+"\n"); fh.flush()
            done+=1
            if done%200==0: print(done,flush=True)
    print("done",done)
