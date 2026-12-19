import json, random, subprocess, sys, time, os
from concurrent.futures import ProcessPoolExecutor, as_completed
HERE="/home/hatch/workspace/ecdlp"
curves=json.load(open(f"{HERE}/curves1949.json"))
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
def instance(ci,ti):
    cv=curves[ci]; rng=random.Random(192300000+ci*1000+ti)
    n=rng.randrange(1,cv['r']-1); Q=mul(n,tuple(cv['P']),cv['p'])
    return n,Q
def run_one(job):
    ci,ti,J,DB,emode,cap=job
    cv=curves[ci]; n,Q=instance(ci,ti)
    seed=1923000+ci*100+ti
    args=[f"{HERE}/g6_1923",str(cv['p']),str(cv['b']),str(cv['r']),str(cv['beta']),str(cv['lam']),
          str(cv['P'][0]),str(cv['P'][1]),str(Q[0]),str(Q[1]),
          str(J),str(DB),str(seed),str(emode),"200000000",str(cap)]
    t0=time.time()
    out=subprocess.run(args,capture_output=True,text=True)
    dt=time.time()-t0
    f=out.stdout.split()
    if len(f)!=13:
        return dict(ci=ci,ti=ti,J=J,DB=DB,emode=emode,cap=cap,ok=0,error=(out.stdout+out.stderr)[-300:])
    solved,k,adds,dps,entries,useless,esc,capped,spawns,degen,lag2,lag34,rops=map(int,f)
    return dict(ci=ci,ti=ti,J=J,DB=DB,emode=emode,cap=cap,seed=seed,solved=solved,k=k,n=n,
                ok=int(solved==1 and k==n),adds=adds,dps=dps,entries=entries,useless=useless,
                escapes=esc,capped=capped,spawns=spawns,degen=degen,lag2=lag2,lag34=lag34,
                wall=round(dt,3))
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='test':
        for job in [(0,0,16,7,0,1<<18),(0,0,16,7,1,1<<18),(0,0,16,13,0,1<<18),(0,0,16,13,1,1<<18),
                    (0,0,256,13,1,1<<18),(0,0,1024,13,0,1<<18)]:
            r=run_one(job); print(job,r['ok'],r.get('adds'),r.get('wall'),r.get('capped'),r.get('lag2'),flush=True)
        sys.exit()
    jobs=[(ci,ti,J,DB,emode,1<<18) for emode in (0,1) for J in (16,32,64,128,256,1024)
          for DB in (7,13) for ci in range(20) for ti in range(10)]
    # cap ladder subset: J in {16,32}, random arm, caps 2^16 and 2^20, both DB
    jobs+=[(ci,ti,J,DB,1,cap) for cap,J in ((1<<16,16),(1<<16,32),(1<<20,32)) for DB in (7,13)
           for ci in range(20) for ti in range(10)]
    path=f"{HERE}/data1923.jsonl"; have=set()
    if os.path.exists(path):
        for l in open(path):
            r=json.loads(l); have.add((r['ci'],r['ti'],r['J'],r['DB'],r['emode'],r['cap']))
    jobs=[j for j in jobs if j not in have]
    print('have',len(have),'queued',len(jobs),flush=True)
    done=0; t0=time.time()
    with open(path,'a') as fh, ProcessPoolExecutor(max_workers=4) as ex:
        futs=[ex.submit(run_one,j) for j in jobs]
        for fut in as_completed(futs):
            r=fut.result(); fh.write(json.dumps(r)+'\n'); fh.flush(); done+=1
            if done%200==0: print(done,'elapsed',round(time.time()-t0),'ok',r['ok'],flush=True)
    print('done',done,'elapsed',round(time.time()-t0))
