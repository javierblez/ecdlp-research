import json, math, random, statistics as st
HERE="/home/hatch/workspace/ecdlp"
curves=json.load(open(f"{HERE}/curves1949.json"))
rows=[json.loads(l) for l in open(f"{HERE}/data1949.jsonl")]
print('rows',len(rows),'ok',sum(r['ok'] for r in rows))
SQ=math.sqrt(math.pi/2); CVR=math.sqrt(4/math.pi-1); SDF=math.sqrt((4-math.pi)/2)
def ks(xs,cdf):
    xs=sorted(xs); n=len(xs); d=0.0
    for i,x in enumerate(xs):
        f=cdf(x); d=max(d,abs((i+1)/n-f),abs(f-i/n))
    return d
def fit_pure(xs):
    mean=st.mean(xs); sig=mean/SQ
    return mean,sig,ks(xs,lambda x:1-math.exp(-x*x/(2*sig*sig)) if x>0 else 0.0)
def fit_shift(xs):
    mean=st.mean(xs); sd=st.pstdev(xs); sig=sd/SDF; d=mean-sig*SQ
    def cdf(x):
        return 0.0 if x<=d else 1-math.exp(-(x-d)**2/(2*sig*sig))
    return d,sig,ks(xs,cdf)
def boot_p(xs,kind,B=999,seed=1949):
    rng=random.Random(seed)
    if kind=='pure':
        mean,sig,D=fit_pure(xs); d0=0.0; s0=sig
    else:
        d0,s0,D=fit_shift(xs)
    cnt=0
    for _ in range(B):
        sim=[d0+s0*math.sqrt(-2*math.log(1-rng.random())) for _ in range(len(xs))]
        Db=fit_pure(sim)[2] if kind=='pure' else fit_shift(sim)[2]
        if Db>=D: cnt+=1
    return D,(cnt+1)/(B+1)
out={}
for m in (1,2,4,8,16):
    cell=[r for r in rows if r['m']==m]
    xs=[r['additions']/m/math.sqrt(curves[r['ci']]['r']) for r in cell]
    mean=st.mean(xs); sd=st.pstdev(xs); cv=sd/mean
    Dp,pp=boot_p(xs,'pure',seed=194900+m)
    d,sig,Ds=fit_shift(xs)
    _,ps=boot_p(xs,'shift',seed=195900+m)
    # curve-cluster bootstrap for CV and shift
    by={}
    for r,x in zip(cell,xs): by.setdefault(r['ci'],[]).append(x)
    rng=random.Random(196900+m); cvs=[]; ds=[]
    cis=list(by)
    for _ in range(2000):
        samp=[]
        for _ in cis: samp+=by[rng.choice(cis)]
        cvs.append(st.pstdev(samp)/st.mean(samp)); ds.append(fit_shift(samp)[0])
    cvs.sort(); ds.sort()
    out[m]=dict(n=len(xs),mean=mean,sd=sd,cv=cv,cv_ci=[cvs[50],cvs[1949]],
                min=min(xs),q05=sorted(xs)[int(.05*len(xs))],median=st.median(xs),max=max(xs),
                pure_D=Dp,pure_p=pp,shift=d,shift_ci=[ds[50],ds[1949]],shift_sigma=sig,
                shift_D=Ds,shift_p=ps,shift_over_mean=d/mean,total_shift=m*d,
                mean_raw_per_target=st.mean([r['additions']/m for r in cell]),
                dp_stored_mean=st.mean([r['dp_stored'] for r in cell]),
                restarts_mean=st.mean([r['restarts'] for r in cell]),
                escapes_mean=st.mean([r['escapes'] for r in cell]),
                cycles_mean=st.mean([r['cycles'] for r in cell]),
                useless_mean=st.mean([r['useless'] for r in cell]))
    print(m,json.dumps(out[m],indent=1))
json.dump(out,open(f"{HERE}/stats1949.json",'w'),indent=1)
