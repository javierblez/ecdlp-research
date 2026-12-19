import json, math, random, statistics as st
HERE="/home/hatch/workspace/ecdlp"
curves=json.load(open(f"{HERE}/curves1949.json"))
rows=[json.loads(l) for l in open(f"{HERE}/data1923.jsonl")]
print('rows',len(rows),'ok',sum(r['ok'] for r in rows))
W=16
def cell(emode,J,DB,cap=1<<18):
    return [r for r in rows if r['emode']==emode and r['J']==J and r['DB']==DB and r['cap']==cap]
def paired_ratio(emode,J,cap=1<<18):
    lo={(r['ci'],r['ti']):r['adds'] for r in cell(emode,J,7,cap)}
    hi={(r['ci'],r['ti']):r['adds'] for r in cell(emode,J,13,cap)}
    keys=sorted(lo)
    ratio=sum(hi[k] for k in keys)/sum(lo[k] for k in keys)
    by={}
    for k in keys: by.setdefault(k[0],[]).append(k)
    rng=random.Random(192300+emode*1000+J); cis=list(by); vals=[]
    for _ in range(2000):
        ks=[]
        for _ in cis: ks+=by[rng.choice(cis)]
        vals.append(sum(hi[k] for k in ks)/sum(lo[k] for k in ks))
    vals.sort()
    return ratio,[vals[50],vals[1949]]
out={'cells':{},'ratios':{},'kappa':{}}
for emode in (0,1):
    for J in (16,32,64,128,256,1024):
        for DB in (7,13):
            c=cell(emode,J,DB)
            out['cells'][f"{emode}/{J}/{DB}"]=dict(
                n=len(c),mean=st.mean([r['adds'] for r in c]),
                mean_sqrtr6=st.mean([r['adds']/math.sqrt(curves[r['ci']]['r']/6) for r in c]),
                lag2_rate=sum(r['lag2'] for r in c)/sum(r['adds'] for r in c),
                esc_rate=sum(r['escapes'] for r in c)/sum(r['adds'] for r in c),
                capped=sum(r['capped'] for r in c))
        ratio,ci=paired_ratio(emode,J)
        xlo=128/(6*J); xhi=8192/(6*J)
        mean_lo=out['cells'][f"{emode}/{J}/7"]['mean']
        def pred(kappa,f):
            return ((mean_lo-kappa*W*128)*f(xhi)/f(xlo)+kappa*W*8192)/mean_lo
        out['ratios'][f"{emode}/{J}"]=dict(ratio=ratio,ci=ci,xlo=xlo,xhi=xhi,
            pred_xfree_kband=[pred(0.43,lambda x:1.0),pred(1.26,lambda x:1.0)],
            pred_sqrt_kband=[pred(1.26,lambda x:math.sqrt(1+x)),pred(0.43,lambda x:math.sqrt(1+x))])
        print(emode,J,'ratio',round(ratio,4),[round(v,4) for v in ci],
              'xfree_pred',[round(v,3) for v in out['ratios'][f"{emode}/{J}"]['pred_xfree_kband']],
              'sqrt_pred',[round(v,3) for v in out['ratios'][f"{emode}/{J}"]['pred_sqrt_kband']],
              'mean_lo',round(mean_lo),'mean_hi',round(out['cells'][f"{emode}/{J}/13"]['mean']),
              'lag2_lo',round(out['cells'][f"{emode}/{J}/7"]['lag2_rate'],5),
              'lag2_hi',round(out['cells'][f"{emode}/{J}/13"]['lag2_rate'],5))
for J in (16,32,64,128,256,1024):
    lo=out['cells'][f"0/{J}/7"]['mean']; hi=out['cells'][f"0/{J}/13"]['mean']
    out['kappa'][str(J)]=(hi-lo)/(W*(8192-128))
print('kappa by J',{k:round(v,3) for k,v in out['kappa'].items()})
# cap ladder random arm
out['cap_ladder']={}
for J,caps in ((16,(1<<16,1<<18)),(32,(1<<16,1<<18,1<<20))):
    for cap in caps:
        ratio,ci=paired_ratio(1,J,cap)
        out['cap_ladder'][f"{J}/{cap}"]=dict(ratio=ratio,ci=ci,
            capped_lo=sum(r['capped'] for r in cell(1,J,7,cap)),
            capped_hi=sum(r['capped'] for r in cell(1,J,13,cap)))
        print('capladder',J,cap,round(ratio,4),[round(v,4) for v in ci],
              out['cap_ladder'][f"{J}/{cap}"]['capped_lo'],out['cap_ladder'][f"{J}/{cap}"]['capped_hi'])
# split-half per-curve (index, J=256, DB=7)
c=cell(0,256,7)
first={};second={}
for r in c:
    (first if r['ti']<5 else second).setdefault(r['ci'],[]).append(r['adds'])
f=[st.mean(first[ci]) for ci in range(20)]; s=[st.mean(second[ci]) for ci in range(20)]
mf,ms=st.mean(f),st.mean(s)
corr=sum((a-mf)*(b-ms) for a,b in zip(f,s))/math.sqrt(sum((a-mf)**2 for a in f)*sum((b-ms)**2 for b in s))
out['split_half']=dict(corr=corr,spread_first=max(f)/min(f),spread_second=max(s)/min(s))
print('split_half',out['split_half'])
json.dump(out,open(f"{HERE}/stats1923.json",'w'),indent=1)
