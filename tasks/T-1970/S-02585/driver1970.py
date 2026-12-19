import json,subprocess,sys,time,os,math,random
from concurrent.futures import ProcessPoolExecutor
HERE="/home/hatch/workspace/ecdlp"
curves=json.load(open(f"{HERE}/curves1970.json"))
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
def make_instances():
    insts=[]
    for ci,cv in enumerate(curves):
        p,r,b=cv["p"],cv["r"],cv["b"]; P=tuple(cv["P"])
        assert (P[1]*P[1]-P[0]**3-b)%p==0
        assert mul(r,P,p) is None
        assert pow(cv["beta"],3,p)==1 and cv["beta"]!=1
        assert (cv["lam"]*cv["lam"]+cv["lam"]+1)%r==0
        assert mul(cv["lam"],P,p)==(cv["beta"]*P[0]%p,P[1])
        rng=random.Random(19700000+ci)
        for ti in range(35):
            n=rng.randrange(1,r-1); Q=mul(n,P,p)
            insts.append(dict(ci=ci,ti=ti,n=n,Q=list(Q),seed=197000000+ci*1000+ti))
    return insts
INSTS=None
def one(job):
    w,idx=job; ins=INSTS[idx]; cv=curves[ins["ci"]]
    cap=math.isqrt(cv["r"])  # 1*sqrt(r), w/DB independent
    maxadds=40*math.isqrt(cv["r"])
    args=[str(cv["p"]),str(cv["b"]),str(cv["r"]),str(cv["beta"]),str(cv["lam"]),
          str(cv["P"][0]),str(cv["P"][1]),str(ins["Q"][0]),str(ins["Q"][1]),
          "256",str(w),str(ins["seed"]),str(cap),str(maxadds)]
    t=time.time()
    out=subprocess.run([f"{HERE}/g6_1970"]+args,capture_output=True,text=True)
    wall=time.time()-t
    f=out.stdout.split()
    if len(f)!=18: return dict(w=w,idx=idx,ci=ins["ci"],error=out.stdout[-300:]+out.stderr[-300:])
    (s10,k10,a10,nv10,s14,k14,a14,nv14,msince,dps10,dps14,u10,u14,esc,capped,spawns,degen,total)=map(int,f)
    return dict(w=w,idx=idx,ci=ins["ci"],ti=ins["ti"],seed=ins["seed"],n=ins["n"],
      s10=s10,k10=k10,a10=a10,never10=nv10,s14=s14,k14=k14,a14=a14,never14=nv14,
      mean_since14=msince/1000.0,dps10=dps10,dps14=dps14,useless10=u10,useless14=u14,
      escapes=esc,capped=capped,spawns=spawns,degen=degen,total=total,
      ok=int(s10==1 and s14==1 and k10==ins["n"] and k14==ins["n"]),wall=round(wall,4))
def init(insts):
    global INSTS; INSTS=insts
if __name__=="__main__":
    insts=make_instances(); init(insts)
    json.dump(insts,open(f"{HERE}/instances1970.json","w"))
    print("curves verified",len(curves),"instances",len(insts),flush=True)
    if len(sys.argv)>1 and sys.argv[1]=="pilot":
        for w in (2,4,8,16,32,64,128,256):
            print(one((w,0)),flush=True)
        sys.exit()
    jobs=[(w,idx) for w in (2,4,8,16,32,64,128,256) for idx in range(len(insts))]
    path=f"{HERE}/data1970.jsonl"; have=set()
    if os.path.exists(path):
        for l in open(path):
            r=json.loads(l)
            if "error" not in r: have.add((r["w"],r["idx"]))
    jobs=[j for j in jobs if j not in have]
    print("have",len(have),"queued",len(jobs),flush=True)
    done=0; t0=time.time()
    with open(path,"a") as fh, ProcessPoolExecutor(max_workers=4,initializer=init,initargs=(insts,)) as ex:
        for r in ex.map(one,jobs,chunksize=8):
            fh.write(json.dumps(r)+"\n"); fh.flush(); done+=1
            if done%400==0: print(done,"elapsed",round(time.time()-t0),flush=True)
    print("done",done,"elapsed",round(time.time()-t0))
