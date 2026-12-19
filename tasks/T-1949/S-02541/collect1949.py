import json, random, subprocess, sys, time, os
from concurrent.futures import ProcessPoolExecutor, as_completed
HERE="/home/hatch/workspace/ecdlp"
curves=json.load(open(f"{HERE}/curves1949.json"))
assert len(curves)==20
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
# nested target scalars: (ci, sess, i) independent of m
def targets(ci,sess):
    cv=curves[ci]; rng=random.Random(194900000+ci*10000+sess)
    ns=[rng.randrange(1,cv['r']-1) for _ in range(16)]
    Qs=[list(mul(n,tuple(cv['P']),cv['p'])) for n in ns]
    return ns,Qs
def run_one(job):
    ci,sess,m=job
    cv=curves[ci]; ns,Qs=targets(ci,sess)
    seed=1949000+ci*1000+sess  # paired across m
    args=[f"{HERE}/bench1949",str(cv['p']),str(cv['r']),str(cv['P'][0]),str(cv['P'][1]),
          "8",str(seed),str(m)]
    for i in range(m): args+=[str(Qs[i][0]),str(Qs[i][1])]
    t0=time.time()
    out=subprocess.run(args,capture_output=True,text=True)
    dt=time.time()-t0
    try: res=json.loads(out.stdout.strip().splitlines()[-1])
    except Exception: res=dict(solved=0,error=(out.stdout+out.stderr)[-500:])
    res.update(ci=ci,sess=sess,m=m,seed=seed,db=8,ns=ns[:m],wall=round(dt,3),
               ok=int(res.get('solved')==m and res.get('verified')==m and res.get('ks')==ns[:m]))
    return res
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='test':
        for job in [(0,0,1),(0,0,2),(0,0,16),(1,0,16)]:
            r=run_one(job); print(job,r['ok'],r.get('additions'),r['wall'],r.get('dp_stored'),r.get('restarts'),flush=True)
        sys.exit()
    jobs=[(ci,sess,m) for m in (1,2,4,8,16) for ci in range(20) for sess in range(40)]
    path=f"{HERE}/data1949.jsonl"; have=set()
    if os.path.exists(path):
        for l in open(path):
            r=json.loads(l); have.add((r['ci'],r['sess'],r['m']))
    jobs=[j for j in jobs if j not in have]
    print('have',len(have),'queued',len(jobs),flush=True)
    done=0; t0=time.time()
    with open(path,'a') as fh, ProcessPoolExecutor(max_workers=4) as ex:
        futs=[ex.submit(run_one,j) for j in jobs]
        for fut in as_completed(futs):
            r=fut.result(); fh.write(json.dumps(r)+'\n'); fh.flush(); done+=1
            if done%100==0: print(done,'elapsed',round(time.time()-t0),'ok',r['ok'],flush=True)
    print('done',done,'elapsed',round(time.time()-t0))
