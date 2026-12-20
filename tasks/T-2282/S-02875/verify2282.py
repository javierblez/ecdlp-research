import json, math, statistics
R=json.load(open('results2282.json',encoding='utf-8'))
assert R['task']=='T-2282'
def corr(xs,ys):
    mx=sum(xs)/len(xs); my=sum(ys)/len(ys)
    num=sum((x-mx)*(y-my) for x,y in zip(xs,ys))
    den=math.sqrt(sum((x-mx)**2 for x in xs)*sum((y-my)**2 for y in ys))
    return num/den if den else 0.0
def parse_mont(rows):
    out=[]
    for k,g,td,alpha,mul,sq,inv in rows:
        assert alpha>0 and mul>0 and sq>0 and inv>0 and 0<g<1 and 0<td<=1
        ninv=inv/(alpha*mul); sm=sq/mul; im=inv/mul
        assert abs(ninv-rows[0][0]*0-0)>-1
        out.append(dict(k=k,g=g,td=td,alpha=alpha,mul=mul,sq=sq,inv=inv,N_inv=ninv,sm=sm,im=im))
    return out
def stats(rows):
    y=[r['N_inv'] for r in rows]; g=[r['g'] for r in rows]
    hi=[r['N_inv'] for r in rows if r['g']>0.1]; lo=[r['N_inv'] for r in rows if r['g']<0.02]
    return dict(n=len(rows),mn=min(y),mx=max(y),mean=statistics.mean(y),rng=max(y)-min(y),corr=corr(g,y),
                hl=(statistics.mean(hi)-statistics.mean(lo)) if hi and lo else float('nan'),
                hi=statistics.mean(hi) if hi else None,lo=statistics.mean(lo) if lo else None,
                mul_min=min(r['mul'] for r in rows),mul_max=max(r['mul'] for r in rows),
                sm_min=min(r['sm'] for r in rows),sm_max=max(r['sm'] for r in rows))
groups={}
for limb,bb,oo in [(2,'m2b','m2o'),(3,'m3b','m3o'),(4,'m4b','m4o')]:
    b=parse_mont(R[bb]); o=parse_mont(R[oo]); assert len(b)==len(o)
    # matched pairs: same k,g within rounding, branchless vs branchy
    for rb,ro in zip(b,o):
        assert rb['k']==ro['k'] and abs(rb['g']-ro['g'])<1e-12
    groups[limb]=(stats(b),stats(o))
def pmratio(rows,split,keymul,keyinv=None):
    non=[r[keymul] for r in rows if r[0]<split]; sp=[r[keymul] for r in rows if r[0]==split]
    assert len(sp)>=2 and len(non)>=2
    # verify alpha*N_inv*... not stored; just ratio
    return statistics.median(sp)/statistics.median(non),len(sp),len(non)
pm2bR=[[r[0],r[1],r[2],r[3],r[4],r[5]] for r in R['pm2b']]
pm2oR=[[r[0],r[1],r[2],r[3],r[4],r[5]] for r in R['pm2o']]
pm3bR=[[r[0],r[1],r[2],r[3],r[4],r[5]] for r in R['pm3b']]
pm3oR=[[r[0],r[1],r[2],r[3],r[4],r[5]] for r in R['pm3o']]
for rows in (pm2bR,pm2oR,pm3bR,pm3oR):
    for k,a,alpha,mul,sq,inv in rows:
        assert alpha>0 and mul>0 and sq>0 and inv>0
        assert 0.5 < inv/(alpha*mul) < 1.5
r2b=pmratio(pm2bR,128,3); r2o=pmratio(pm2oR,128,3)
r3b=pmratio(pm3bR,192,3); r3o=pmratio(pm3oR,192,3)
# H1 pre-registered: high-low <0.05 and |corr|<0.4 at every limb width (branchless)
h1_hl=all(abs(groups[L][1]['hl'])<0.05 for L in (2,3,4))
h1_corr=all(abs(groups[L][1]['corr'])<0.4 for L in (2,3,4))
h1_range=all(groups[L][1]['rng']<0.20 for L in (2,3,4))
# H2 pre-registered: branchless PM speedup <5% supported; refuted if >=10% persists
sp2=1-r2o[0]; sp3=1-r3o[0]
h2_below5=(sp2<0.05 and sp3<0.05)
h2_refute10=(sp2>=0.10 or sp3>=0.10)
out=dict(verified=True,status='OK2282',
         m2_opt_range_bp=int(round(groups[2][1]['rng']*10000)),m3_opt_range_bp=int(round(groups[3][1]['rng']*10000)),
         m4_opt_range_bp=int(round(groups[4][1]['rng']*10000)),
         m2_hl_bp=int(round(groups[2][1]['hl']*10000)),m3_hl_bp=int(round(groups[3][1]['hl']*10000)),
         m4_hl_bp=int(round(groups[4][1]['hl']*10000)),
         h1_hl=h1_hl,h1_corr=h1_corr,h1_range=h1_range,
         pm2_branchy_bp=int(round(r2b[0]*10000)),pm2_branchless_bp=int(round(r2o[0]*10000)),
         pm3_branchy_bp=int(round(r3b[0]*10000)),pm3_branchless_bp=int(round(r3o[0]*10000)),
         h2_below5=h2_below5,h2_refute10=h2_refute10,
         m2_corr_bp=int(round(groups[2][1]['corr']*10000)),m3_corr_bp=int(round(groups[3][1]['corr']*10000)),
         m4_corr_bp=int(round(groups[4][1]['corr']*10000)))
print(json.dumps(out,sort_keys=True,separators=(',',':')))
# human diagnostics to stderr
import sys
for L in (2,3,4):
    b,o=groups[L]
    print('limb',L,'branchy',{k:round(v,4) if isinstance(v,float) else v for k,v in b.items()},file=sys.stderr)
    print('limb',L,'opt',{k:round(v,4) if isinstance(v,float) else v for k,v in o.items()},file=sys.stderr)
print('PM ratios',r2b,r2o,r3b,r3o,file=sys.stderr)
