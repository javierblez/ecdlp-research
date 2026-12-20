import json, statistics, math
R=json.load(open('results2295.json',encoding='utf-8'))
assert R['task']=='T-2295'
def mont_ops(n):
    return dict(mul=2*n*n+n, add=5*n*n+5*n, shift=3*n*n+2*n, logic=4*n+2)
def pm_ops(n):
    L=6 if n<=3 else 8
    mul=n*n; add=2*n*n+n*(n+1)//2; shift=n*n+n*(n+1)//2; logic=0
    for _ in range(2):
        add+=2*L; shift+=L; logic+=3*L
        shift+=2*L+1; logic+=2*L+3; add+=1
        shift+=2*L+1; logic+=2*L+3; add+=1
        add+=4*L; shift+=2*L
    add+=3*n; logic+=4*n+(L-n)+2
    return dict(mul=mul,add=add,shift=shift,logic=logic)
# check rows and derived metrics
expect_counts={'m2':6,'pm2':7,'m3':6,'pm3':8,'m4':14,'pm4':7}
for key,cnt in expect_counts.items():
    rows=R['rows'][key]; assert len(rows)==cnt,(key,len(rows))
    for k,p,alpha,mul,sq,inv in rows:
        assert alpha>0 and mul>0 and sq>0 and inv>0
        assert 0.5 < inv/(alpha*mul) < 1.5
        assert 0.8 < sq/mul < 1.1
# check prime sets k ranges and all available PM offsets count claims
assert set(x[0] for x in R['rows']['m2'])|set(x[0] for x in R['rows']['pm2'])=={124,126,128}
assert set(x[0] for x in R['rows']['m3'])|set(x[0] for x in R['rows']['pm3'])=={188,190,192}
assert set(x[0] for x in R['rows']['m4'])|set(x[0] for x in R['rows']['pm4'])=={250,252,254,256}
# check op counts
ops={}
for n in (2,3,4):
    ops[str(n)]={}
    for kind,fn in [('mont',mont_ops),('pm',pm_ops)]:
        c=fn(n); c['total']=sum(c.values())
        ops[str(n)][kind]=c
        saved=R['opcounts'][str(n)][kind]
        for kk in ('mul','add','shift','logic','total'):
            assert saved[kk]==c[kk],(n,kind,kk,saved[kk],c[kk])
# raw medians from round data
rounds=R['rounds']; assert len(rounds)==9
raw={}
for idx,n in [(1,'2'),(2,'3'),(3,'4')]:
    vals=[r[idx] for r in rounds]
    raw[n]=statistics.median(vals)
    assert abs(raw[n]-R['raw_median_ratios'][n])<1e-3
    assert max(vals)-min(vals)<0.1
# op ratios and normalized
norm={}
for n in ('2','3','4'):
    opr=ops[n]['pm']['total']/ops[n]['mont']['total']
    assert abs(opr-R['op_ratios'][n])<1e-3
    norm[n]=raw[n]/opr
    assert abs(norm[n]-R['normalized_ratios'][n])<1e-3
h1=all(0.9<=norm[n]<=1.1 for n in ('2','3','4'))
h2=all(abs(norm[n]-1.0)<=0.20 for n in ('2','3','4')) and not (norm['2']<norm['3']<norm['4'] or norm['2']>norm['3']>norm['4'])
assert h1==R['verdict']['h1_equal_work_within_10pct'] and h2==R['verdict']['h2_tracks_opcount_not_width']
# square ratios check from rows
for n,(mk,pk) in {'2':('m2','pm2'),'3':('m3','pm3'),'4':('m4','pm4')}.items():
    msq=statistics.median(x[4] for x in R['rows'][mk]); psq=statistics.median(x[4] for x in R['rows'][pk])
    assert abs(psq/msq-R['square_ratios'][n])<1e-3
    assert abs(psq/msq-raw[n])<0.3*raw[n]
# N_inv ranges not occupied by positive monotone g; just ensure non-negative and sane
out=dict(verified=True,status='OK2295',rows=sum(expect_counts.values()),
         raw2_bp=int(round(raw['2']*10000)),raw3_bp=int(round(raw['3']*10000)),raw4_bp=int(round(raw['4']*10000)),
         norm2_bp=int(round(norm['2']*10000)),norm3_bp=int(round(norm['3']*10000)),norm4_bp=int(round(norm['4']*10000)),
         h1=h1,h2=h2)
print(json.dumps(out,sort_keys=True,separators=(',',':')))
