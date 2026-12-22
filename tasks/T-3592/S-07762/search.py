import numpy as np, json, random, sys
from multiprocessing import Pool
CELLS=[(r,m) for r in (4093,8209,16363) for m in (8,16)]
def one(args):
    r,m,run=args
    rng=random.Random(r*1000+m*10+run)
    K=(r-1)//2
    ks=np.arange(1,K+1,dtype=np.int64)
    T=np.exp(2j*np.pi*np.arange(r)/r)
    def spec(S):
        s=np.zeros(K,dtype=complex)
        for a in S:s+=T[(ks*a)%r]
        return s
    best=None;bestM=9.0;evals=0
    while evals<20000:
        S=rng.sample(range(r),m);s=spec(S);cur=np.abs(s).max();evals+=1;stall=0
        while evals<20000 and stall<600:
            i=rng.randrange(m);new=rng.randrange(r)
            if new in S:continue
            s2=s-T[(ks*S[i])%r]+T[(ks*new)%r]
            v=np.abs(s2).max();evals+=1
            if v<cur-1e-12:
                S[i]=new;s=s2;cur=v;stall=0
            else:stall+=1
        sv=sorted(S);val=(np.abs(spec(sv)).max()/m)**2
        if val<bestM:bestM=val;best=sv
    return (r,m,run,best)
if __name__=="__main__":
    jobs=[(r,m,i) for r,m in CELLS for i in range(20)]
    with Pool(10) as p:res=p.map(one,jobs,chunksize=1)
    out={}
    for r,m,run,S in res:out.setdefault(f"{r},{m}",[]).append(S)
    json.dump(out,open('sets.json','w'))
    print("done")
