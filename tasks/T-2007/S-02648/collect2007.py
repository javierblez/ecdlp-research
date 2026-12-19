import json,sys,time,os
sys.path.insert(0,'/home/hatch/workspace/ecdlp')
from collect1923 import run_one
from concurrent.futures import ProcessPoolExecutor,as_completed
jobs=[(ci,ti,16,DB,0,cap) for cap in (1<<16,1<<20,1<<22) for DB in (7,13) for ci in range(20) for ti in range(10)]
path="data2007.jsonl"; have=set()
if os.path.exists(path):
    for l in open(path):
        r=json.loads(l); have.add((r['ci'],r['ti'],r['J'],r['DB'],r['emode'],r['cap']))
jobs=[j for j in jobs if j not in have]
print('have',len(have),'queued',len(jobs),flush=True)
# hardest first: large cap DB13 first for early failure signal
jobs.sort(key=lambda j:(-j[5],-j[3]))
done=0;t0=time.time()
with open(path,'a') as fh, ProcessPoolExecutor(max_workers=4) as ex:
    futs=[ex.submit(run_one,j) for j in jobs]
    for fut in as_completed(futs):
        r=fut.result(); fh.write(json.dumps(r)+'\n'); fh.flush(); done+=1
        if done%100==0: print(done,'elapsed',round(time.time()-t0),'ok',r['ok'],flush=True)
print('done',done,'elapsed',round(time.time()-t0))
