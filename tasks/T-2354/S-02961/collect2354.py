import json, random, subprocess, time, os
from concurrent.futures import ProcessPoolExecutor, as_completed
HERE="/home/hatch/workspace/ecdlp"
def isprime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1 if i==2 else 2
    return True
primes=[]; x=2**28+1
while len(primes)<5:
    if isprime(x): primes.append(x)
    x+=2
print("primes",primes,flush=True)
insts=[]
for ci,r in enumerate(primes):
    rng=random.Random(23540000+ci)
    for ti in range(500):
        insts.append(dict(ci=ci,ti=ti,r=r,n=rng.randrange(1,r-1),seed=rng.randrange(1<<62)))
json.dump(dict(primes=primes,instances=insts),open(f"{HERE}/instances2354.json","w"))
def run_one(job):
    inst,db,mode=job
    out=subprocess.run([f"{HERE}/scalar2349",str(inst['r']),str(inst['n']),str(inst['seed']),'256',str(mode),str(db)],capture_output=True,text=True)
    try: res=json.loads(out.stdout.strip().splitlines()[-1])
    except Exception: res=dict(found=0,k_ok=0,error=(out.stdout+out.stderr)[-300:])
    res.update(ci=inst['ci'],ti=inst['ti'],db=db,mode=mode)
    return res
if __name__=='__main__':
    jobs=[(i,db,m) for db in (4,6,8,10,12) for m in (0,1) for i in insts]
    path=f"{HERE}/data2354.jsonl"; have=set()
    if os.path.exists(path):
        for l in open(path):
            d=json.loads(l); have.add((d['ci'],d['ti'],d['db'],d['mode']))
    jobs=[j for j in jobs if (j[0]['ci'],j[0]['ti'],j[1],j[2]) not in have]
    print('have',len(have),'queued',len(jobs),flush=True)
    done=0;t0=time.time()
    with open(path,'a') as fh, ProcessPoolExecutor(max_workers=4) as ex:
        futs=[ex.submit(run_one,j) for j in jobs]
        for fut in as_completed(futs):
            r=fut.result(); fh.write(json.dumps(r)+'\n'); fh.flush(); done+=1
            if done%5000==0: print(done,'elapsed',round(time.time()-t0),flush=True)
    print('done',done,'elapsed',round(time.time()-t0))
