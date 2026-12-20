import json, math, statistics, sys
R = json.load(open('results_compact.json', encoding='utf-8'))
def med(v): return statistics.median(v)
def corr(xs, ys):
    mx=sum(xs)/len(xs); my=sum(ys)/len(ys)
    num=sum((x-mx)*(y-my) for x,y in zip(xs,ys))
    den=math.sqrt(sum((x-mx)**2 for x in xs)*sum((y-my)**2 for y in ys))
    return num/den if den else 0.0
def solve(A,b):
    n=len(b); M=[row[:]+[b[i]] for i,row in enumerate(A)]
    for col in range(n):
        piv=max(range(col,n),key=lambda r:abs(M[r][col])); M[col],M[piv]=M[piv],M[col]
        d=M[col][col]
        for j in range(col,n+1): M[col][j]/=d
        for r in range(n):
            if r!=col and M[r][col]!=0:
                f=M[r][col]
                for j in range(col,n+1): M[r][j]-=f*M[col][j]
    return [M[i][n] for i in range(n)]
def lsq(X,y):
    p=len(X[0]); n=len(y)
    A=[[sum(X[r][i]*X[r][j] for r in range(n)) for j in range(p)] for i in range(p)]
    b=[sum(X[r][i]*y[r] for r in range(n)) for i in range(p)]
    c=solve(A,b); pr=[sum(ci*xi for ci,xi in zip(c,row)) for row in X]
    return c, math.sqrt(sum((a-bb)**2 for a,bb in zip(pr,y))/n)
def td(p):
    hi=p>>64; return hi.bit_count()/hi.bit_length()
raw=open('results_compact.json','rb').read()
assert len(raw)<65536 and R['task']=='T-2266'
r2=[dict(k=x[0],type=x[1],prime=x[2],alpha=x[3],mul=x[4],sq=x[5],inv=x[6]) for x in R['r2']]
assert len(r2)==44
dense2=[]; pm2=[]
for r in r2:
    p=int(r['prime'],16); r['g']=p/float(1<<128)
    r['N_inv']=r['inv']/(r['alpha']*r['mul'])
    r['sm']=r['sq']/r['mul']; r['im']=r['inv']/r['mul']
    r['B']=(r['im']-3.0)/(2.0+3.0*r['sm'])
    assert abs(r['sm']-r.get('sm',r['sm']))<1e-9
    if r['type']=='mont': dense2.append(r)
    elif r['type']=='pm': pm2.append(r)
    else: raise AssertionError('type')
assert len(dense2)==31 and len(pm2)==13
for k in range(120,129):
    d=[r for r in dense2 if r['k']==k]
    assert len(set(r['prime'] for r in d))>=3, ('dense',k,len(d))
pm_non=[r for r in pm2 if r['k']<=126]; pm128=[r for r in pm2 if r['k']==128]
assert len(pm128)==3 and len(pm_non)==10
ratio=med([r['mul'] for r in pm128])/med([r['mul'] for r in pm_non])
assert ratio<0.85 and all(r['mul']<min(x['mul'] for x in pm_non) for r in pm128)
byk={k:[r for r in dense2 if r['k']==k] for k in range(120,129)}
pmk={k:[r for r in pm2 if r['k']==k] for k in range(120,129)}
first_neg=None
gaps={}
for k in range(120,129):
    if pmk[k]:
        gap=med([r['B'] for r in pmk[k]])-med([r['B'] for r in byk[k]])
        gaps[k]=round(gap,3)
        if gap<0 and first_neg is None: first_neg=k
assert first_neg==126, (first_neg,gaps)
r3m=[]
for x in R['r3m']:
    p=int(x[2],16); alpha,mul,sq,inv=x[3],x[4],x[5],x[6]
    r3m.append(dict(k=x[0],rep=x[1],prime=x[2],alpha=alpha,mul=mul,sq=sq,inv=inv,
                    g=p/float(1<<192),N_inv=inv/(alpha*mul),td=td(p)))
assert len(r3m)==12
for k in [184,186,188,190,191,192]:
    sub=[r for r in r3m if r['k']==k]; assert len(sub)==2
r3p=[]
for x in R['r3p']:
    pmh=R['pm3_primes'][x[3]]; p=int(pmh,16)
    alpha,mul,sq,inv=x[4],x[5],x[6],x[7]
    r3p.append(dict(k=x[0],a=x[1],rep=x[2],prime=pmh,alpha=alpha,mul=mul,sq=sq,inv=inv,
                    g=p/float(1<<192),N_inv=inv/(alpha*mul),td=td(p),sm=sq/mul))
assert len(r3p)==26 and len(set(r['prime'] for r in r3p))==13
comb=dense2+r3m
g=[r['g'] for r in comb]; y=[r['N_inv'] for r in comb]
lg=[math.log2(x) for x in g]
cor=dict(g=corr(g,y),log2g=corr(lg,y),k=corr([r['k'] for r in comb],y),
         alpha=corr([r['alpha'] for r in comb],y),td=corr([td(int(r['prime'],16)) for r in comb],y))
assert cor['g']>0.95 and cor['log2g']>0.8 and cor['k']<0.5 and abs(cor['alpha'])<0.3 and cor['td']<0.2, cor
qc,qrm=lsq([[1.0,x,x*x] for x in g],y)
ld,ldrm=lsq([[1.0,x,x*x,1.0 if r in r3m else 0.0] for r,x in zip(comb,g)],y)
best=None
for j in range(701):
    g0=0.15+0.20*j/700.0; cf,rm=lsq([[1.0,math.log1p(x/g0)] for x in g],y)
    if best is None or rm<best[2]: best=(g0,cf,rm)
g0,lc,lrm=best
assert lrm<qrm and lrm<0.04 and abs(ld[3])<0.05
for passno in (2,3):
    rs=[r for r in r3p if r['rep']==passno]; assert len(rs)==13
    base=med([r['mul'] for r in rs if r['k']<192]); k192=[r for r in rs if r['k']==192]
    assert len(k192)==2 and all(r['mul']<base*0.95 for r in k192)
mnon=[r['mul'] for r in r3p if r['k']<192]; m192=[r['mul'] for r in r3p if r['k']==192]
pm3ratio=med(m192)/med(mnon)
assert pm3ratio<0.92
nin=[r['N_inv'] for r in r3p]; assert max(nin)-min(nin)<0.08
out={"verified":True,"status":"VERIFIED_OK","rows":len(r2)+len(r3m)+len(r3p),
     "pm_ratio_bp":int(round(ratio*10000)),"first_neg_gap_k":first_neg,
     "corr_g_bp":int(round(cor['g']*10000)),"corr_log2g_bp":int(round(cor['log2g']*10000)),
     "corr_k_bp":int(round(cor['k']*10000)),"log_shift_rmse_bp":int(round(lrm*10000)),
     "pm3_ratio_bp":int(round(pm3ratio*10000))}
print(json.dumps(out,sort_keys=True,separators=(',',':')))
