#!/usr/bin/env python3
# Independent stdlib verifier for T-2287. No peer code executed.
import base64,lzma,struct,json,math,statistics,collections,random,csv,os,sys
D=os.path.dirname(os.path.abspath(__file__))
T=16_000_000
raw=lzma.decompress(base64.b85decode(''.join(open(os.path.join(D,'rows2287.lzma.b85')).read().split())))
assert raw[:8]==b'T2287D1\x00'; magic,n=struct.unpack_from('<8sQ',raw,0); assert n==4800 and len(raw)==16+4800*14
rows=[]
for k in range(n):
    o=16+k*14; l4=int.from_bytes(raw[o:o+3],'little'); l8=int.from_bytes(raw[o+3:o+6],'little'); l16=int.from_bytes(raw[o+6:o+9],'little'); P,S=struct.unpack_from('<BI',raw,o+9)
    idx=k//12; seed=k%12; J=32 if idx<200 else 64; curve=(idx%200)//10; table=(6000 if J==32 else 6200)+curve*10+(idx%10)
    prod=J*l16; deep=prod>32_000_000
    rows.append({'idx':idx,'seed':seed,'curve':curve,'J':J,'table':table,'P':P,'S':S,'l4':l4,'l8':l8,'l16':l16,'prod':prod,'deep':deep,'dead':l16==l8,'active':l16>l8,'cls':'deep' if deep else ('clean' if prod<=3_200_000 else 'mild')})
# checkpoint pack vs shipped T-2037 expected six stats
ckraw=lzma.decompress(base64.b85decode(''.join(open(os.path.join(D,'rows_checkpoints_2287.lzma.b85')).read().split())))
assert ckraw[:8]==b'T2287CK\x00'; _,nck=struct.unpack_from('<8sQ',ckraw,0); assert nck==118 and len(ckraw)==16+118*52
ck={}
for i in range(118):
    v=struct.unpack_from('<I6Q',ckraw,16+i*52); ck[v[0]]=v[1:]
exp=list(csv.DictReader(open(os.path.join(D,'t2037_s0_checkpoints.csv')))); assert len(exp)==118
fields=['lag2_200k','esc_200k','lag2_4m','esc_4m','lag2_16m','esc_16m']; checks=mis=0
for c in exp:
    v=ck[int(c['idx'])]
    for j,f in enumerate(fields):
        checks+=1
        if v[j]!=int(c[f]): mis+=1
assert checks==708 and mis==0
p0=[r for r in rows if r['P']==0 and r['active'] and r['S']==0]
act6=[r for r in rows if r['P']>=6 and r['active']]
dead4=[r for r in rows if r['P']==4 and r['dead'] and r['l4']>0 and r['S']>0]
for r in p0: r['lograte']=math.log(r['l16']/T)
for r in dead4: r['zD']=math.log(r['l4'])-(-2.187+0.979*math.log(r['S'])-0.579*math.log2(r['J']))
for r in act6:
    r['m']=math.ceil(r['P']*r['l16']/T); r['tau']=T-r['l16']*r['P']/r['m']; r['delta']=r['S']-r['tau']
actA=[r for r in act6 if r['delta']>0]
for r in actA: r['zA']=math.log(r['delta'])-(0.276+0.669*math.log(r['S']))
def group(rs):
    d=collections.defaultdict(list)
    for r in rs: d[(r['J'],r['idx'])].append(r)
    return d
G0=group(p0); GD=group(dead4); GA=group(actA)
P0_tab={k:statistics.mean(r['lograte'] for r in v) for k,v in G0.items()}
ZD_tab={k:statistics.mean(r['zD'] for r in v) for k,v in GD.items()}
ZA_tab={k:statistics.mean(r['zA'] for r in v) for k,v in GA.items()}
curve_of={(r['J'],r['idx']):r['curve'] for r in rows}
shared04=sorted(set(P0_tab)&set(ZD_tab)); shared0A=sorted(set(P0_tab)&set(ZA_tab))
def rank(v):
    order=sorted(range(len(v)),key=lambda i:v[i]); r=[0.0]*len(v); i=0
    while i<len(v):
        j=i
        while j+1<len(v) and v[order[j+1]]==v[order[i]]: j+=1
        avg=(i+j)/2.0+1.0
        for k in range(i,j+1): r[order[k]]=avg
        i=j+1
    return r
def pear(x,y):
    mx=sum(x)/len(x);my=sum(y)/len(y); den=math.sqrt(sum((a-mx)**2 for a in x)*sum((c-my)**2 for c in y)); return 0.0 if den==0 else sum((a-mx)*(c-my) for a,c in zip(x,y))/den
def spear(x,y): return pear(rank(x),rank(y))
def pct(v,q):
    v=sorted(v); pos=(len(v)-1)*q; lo=int(pos); hi=math.ceil(pos); return v[lo] if lo==hi else v[lo]+(v[hi]-v[lo])*(pos-lo)
def boot_shared(shared,keyA,keyB,mode):
    x=[keyA[k] for k in shared]; y=[keyB[k] for k in shared]; rng=random.Random(20261219); vals=[]
    if mode=='table':
        for _ in range(2000):
            inds=[rng.randrange(len(shared)) for _ in shared]; vals.append(spear([x[i] for i in inds],[y[i] for i in inds]))
    else:
        groups={}
        for i,k in enumerate(shared): groups.setdefault(curve_of[k],[]).append((x[i],y[i]))
        curves=sorted(groups)
        for _ in range(2000):
            cs=[curves[rng.randrange(len(curves))] for _ in curves]; xx=[]; yy=[]
            for c in cs:
                for xv,yv in groups[c]: xx.append(xv); yy.append(yv)
            vals.append(spear(xx,yy))
    return [round(pct(vals,.025),4),round(pct(vals,.975),4)]
out={'fresh_rows':400,'primary_runs':4800,'validation':'708/708','classes':dict(collections.Counter(r['cls'] for r in rows)),'deep_by_J':{str(J):sum(r['deep'] for r in rows if r['J']==J) for J in [32,64]},'branch_counts':{'P0_active':len(p0),'active_Pge6':len(act6),'active_Pge6_delta_pos':len(actA),'dead_P4_l4pos_Spos':len(dead4),'P4_dead_all':sum(r['P']==4 and r['dead'] for r in rows)}}
x=[P0_tab[k] for k in shared04]; y=[ZD_tab[k] for k in shared04]
out['P0_P4']={'n_tables':len(shared04),'tables_P0':len(P0_tab),'tables_dead4':len(ZD_tab),'spearman':round(spear(x,y),4),'pearson':round(pear(x,y),4),'ci_table':boot_shared(shared04,P0_tab,ZD_tab,'table'),'ci_curve':boot_shared(shared04,P0_tab,ZD_tab,'curve')}
if shared0A:
    x=[P0_tab[k] for k in shared0A]; y=[ZA_tab[k] for k in shared0A]
    out['P0_active_overlap']={'n_tables':len(shared0A),'tables_actA':len(ZA_tab),'spearman':round(spear(x,y),4),'pearson':round(pear(x,y),4),'ci_table':boot_shared(shared0A,P0_tab,ZA_tab,'table'),'ci_curve':boot_shared(shared0A,P0_tab,ZA_tab,'curve')}
multi=[v for v in G0.values() if len(v)>=2]; vals=[r['lograte'] for v in multi for r in v]; N=len(vals);k=len(multi);gm=sum(vals)/N
ssb=sum(len(v)*(sum(r['lograte'] for r in v)/len(v)-gm)**2 for v in multi); ssw=sum(sum((r['lograte']-sum(q['lograte'] for q in v)/len(v))**2 for r in v) for v in multi)
msb=ssb/(k-1);msw=ssw/(N-k);n0=(N-sum(len(v)**2 for v in multi)/N)/(k-1); out['P0_ICC']={'icc':round((msb-msw)/(msb+(n0-1)*msw),4),'k':k,'N':N}
for J in [32,64]:
    v=sorted(r['l16']/T for r in p0 if r['J']==J); out['P0_rate_J'+str(J)]={'n':len(v),'median':round(v[len(v)//2],6) if v else None}
def ols(X,y):
    p=len(X[0]); A=[[sum(row[i]*row[j] for row in X) for j in range(p)]+[sum(row[i]*yy for row,yy in zip(X,y))] for i in range(p)]
    for i in range(p):
        piv=max(range(i,p),key=lambda k:abs(A[k][i])); A[i],A[piv]=A[piv],A[i]; pv=A[i][i]
        for j in range(i,p+1):A[i][j]/=pv
        for r in range(p):
            if r!=i:
                f=A[r][i]
                for j in range(i,p+1):A[r][j]-=f*A[i][j]
    coef=[A[i][p] for i in range(p)]; pred=[sum(c*v for c,v in zip(coef,row)) for row in X]; my=sum(y)/len(y); r2=1-sum((yy-pp)**2 for yy,pp in zip(y,pred))/sum((yy-my)**2 for yy in y); return [round(c,4) for c in coef]+[round(r2,4)]
out['dead_fit']=ols([[1,math.log(r['S']),math.log2(r['J'])] for r in dead4],[math.log(r['l4']) for r in dead4])
out['active_fit']=ols([[1,math.log(r['S'])] for r in actA],[math.log(r['delta']) for r in actA])
bothDA=sorted(set(ZD_tab)&set(ZA_tab)); x=[ZD_tab[k] for k in bothDA]; y=[ZA_tab[k] for k in bothDA]
out['dead_active_overlap']={'n':len(bothDA),'spearman':round(spear(x,y),4),'pearson':round(pear(x,y),4)}
p=out['P0_P4']; out['conditions']={'shared_ge20':p['n_tables']>=20,'spearman_ge35':p['spearman']>=0.35,'ci_table_lower_gt0':p['ci_table'][0]>0,'ci_curve_lower_gt0':p['ci_curve'][0]>0}
out['refute_triggers']={'spearman_le10':p['spearman']<=0.10,'ci_table_upper_le15':p['ci_table'][1]<=0.15,'ci_curve_upper_le15':p['ci_curve'][1]<=0.15}
supports=all(out['conditions'].values()); refutes=(p['n_tables']>=20 and (out['refute_triggers']['spearman_le10'] or (out['refute_triggers']['ci_table_upper_le15'] and out['refute_triggers']['ci_curve_upper_le15'])))
out['verdict']='supports' if supports and not refutes else ('refutes' if refutes else 'inconclusive')
out['scope']='scalar-class G6 only; no wall-clock/o(sqrt(r)) claim'
js=json.dumps(out,separators=(',',':'))
assert len(js)<6000,len(js)
print('ECDLP_RESULT_JSON: '+js)
