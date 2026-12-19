#!/usr/bin/env python3
"""T-1948 verifier: certifies the curves, checks every solve [k]P==Q, then analyses the paired end-game increment
inc = (additions at DB=14 - additions at DB=10) / sqrt(pi r / 12) on identical instances (order-6 class walk, J=256, index+1 escape),
its dispersion against w, its correlation with the baseline cost, with the DP-count difference and with cap restarts; cluster bootstrap over curves."""
import os,zlib,base64,json,math,random
here=os.path.dirname(os.path.abspath(__file__))
txt=zlib.decompress(base64.b64decode(open(os.path.join(here,'data.b64')).read())).decode().split('\n')
def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    if P[0]==Q[0]:
        if (P[1]+Q[1])%p==0: return None
        l=3*P[0]*P[0]*pow(2*P[1],-1,p)%p
    else: l=(Q[1]-P[1])*pow(Q[0]-P[0],-1,p)%p
    x=(l*l-P[0]-Q[0])%p; return (x,(l*(P[0]-x)-P[1])%p)
def mul(k,P,p):
    R=None
    while k:
        if k&1: R=add(R,P,p)
        P=add(P,P,p); k>>=1
    return R
def isprime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
inst={};rows=[];sec=None
for ln in txt:
    if not ln: continue
    if ln[0]=='@': sec=ln[1:].split(); continue
    f=[int(x) for x in ln.split()]
    if sec[0]=='inst': inst[f[0]]=f
    else: rows.append((int(sec[1]),f))
curves=set();ncert=0
for idx,f in sorted(inst.items()):
    _,p,b,r,px,py,qx,qy,beta,lam,seed=f
    if (p,b) not in curves:
        curves.add((p,b))
        assert isprime(p) and p%12==7 and isprime(r) and abs(p+1-r)<=2*math.isqrt(p)+2
        P=(px,py); assert (py*py-px**3-b)%p==0 and mul(r,P,p) is None
        assert pow(beta,3,p)==1 and beta!=1 and pow(lam,3,r)==1 and lam!=1
        L=mul(lam,P,p); assert L in ((beta*px%p,py),(beta*beta%p*px%p,py)); ncert+=1
    assert (qy*qy-qx**3-b)%p==0
D={}; nver=0; ncens=0
for w,f in rows:
    idx,var,J,esc,DB,r,adds,escs,rs,dps,badc,secs,found=f
    _,p,b,rr,px,py,qx,qy,*_=inst[idx]
    assert rr==r and var==1 and J==256 and esc==2
    ok=found>=0 and mul(found,(px,py),p)==(qx,qy)
    nver+=ok; ncens+=(not ok)
    D[(w,DB,idx)]=dict(ok=ok,adds=adds,dps=dps,rs=rs,escs=escs,r=r,cu=idx//40)
rnd=random.Random(1948)
Ws=(4,16,64)
def pearson(x,y):
    n=len(x); mx=sum(x)/n; my=sum(y)/n; sx=math.sqrt(sum((a-mx)**2 for a in x)); sy=math.sqrt(sum((b-my)**2 for b in y))
    return sum((a-mx)*(b-my) for a,b in zip(x,y))/(sx*sy) if sx>0 and sy>0 else float('nan')
def rank(v):
    o=sorted(range(len(v)),key=lambda i:v[i]); r=[0]*len(v); i=0
    while i<len(o):
        j=i
        while j+1<len(o) and v[o[j+1]]==v[o[i]]: j+=1
        for k in range(i,j+1): r[o[k]]=(i+j)/2
        i=j+1
    return r
def pairs(w):
    out=[]
    for idx in sorted(inst):
        a=D[(w,10,idx)]; b=D[(w,14,idx)]
        if a['ok'] and b['ok']:
            ideal=math.sqrt(math.pi*a['r']/12)
            out.append(dict(cu=a['cu'],inc=(b['adds']-a['adds'])/ideal,base=a['adds']/ideal,full=b['adds']/ideal,ddp=b['dps']-a['dps'],rs=a['rs']+b['rs'],w=w,ideal=ideal))
    return out
def st(P):
    v=[x['inc'] for x in P]; m=sum(v)/len(v); sd=math.sqrt(sum((a-m)**2 for a in v)/(len(v)-1))
    sv=sorted(v)
    return dict(mean=m,sd=sd,cv=sd/m,p5=sv[int(0.05*len(sv))],low=sum(1 for a in v if a<0.1*m)/len(v),neg=sum(1 for a in v if a<0)/len(v))
def boot(P,fn,B=400):
    cs={}
    for x in P: cs.setdefault(x['cu'],[]).append(x)
    ks=sorted(cs); res=[]
    for _ in range(B):
        S=[x for _ in ks for x in cs[rnd.choice(ks)]]; res.append(fn(S))
    res=[r for r in res if r==r]; res.sort(); return res[int(0.025*len(res))],res[int(0.975*len(res))]
print('paired end-game increment inc=(adds(DB=14)-adds(DB=10))/sqrt(pi r/12), 40 bits, A=6, J=256, index+1 escape; 800 instances (20 curves x 40 targets) per cell; 95%% cluster bootstrap over curves (400)')
print('unsolved (censored at 30 sqrt r) runs: %d of %d'%(ncens,len(rows)))
res={}
print('w  n   mean  sd   CV [CI]   tail-model CV=1/sqrt(3w)  tail-model mean=w(2^14-2^10)/2/ideal | p5  frac<0.1mean  frac<0')
for w in Ws:
    P=pairs(w); s=st(P); ci=boot(P,lambda S:st(S)['cv'])
    tm=sum(w*(2**14-2**10)/2/x['ideal'] for x in P)/len(P)
    print('%2d %4d %.4f %.4f %.3f [%.3f,%.3f]  %.3f  %.4f | %.4f %.3f %.3f'%(w,len(P),s['mean'],s['sd'],s['cv'],ci[0],ci[1],1/math.sqrt(3*w),tm,s['p5'],s['low'],s['neg']))
    res[w]=dict(P=P,s=s)
print('CV ratio CV(w=4)/CV(w=64) [CI]: %.3f'%(res[4]['s']['cv']/res[64]['s']['cv']),'; tail model predicts %.2f, completion-count model ~1'%math.sqrt(16))
cvboot=[]
for _ in range(400):
    ks=sorted(set(x['cu'] for x in res[4]['P'])); pick=[rnd.choice(ks) for _ in ks]
    r=[]
    for w in (4,64):
        S=[x for c in pick for x in res[w]['P'] if x['cu']==c]; r.append(st(S)['cv'])
    cvboot.append(r[0]/r[1])
cvboot.sort(); print('  CV(4)/CV(64) 95%% CI [%.3f,%.3f]'%(cvboot[10],cvboot[389]))
print('end-game delay per walker in steps D = (adds(DB=14)-adds(DB=10))/w: if the solve waits for ONE trail to reach the next distinguished point downstream of the merge, D is about exponential with mean 2^14 (CV 1, median/mean 0.693, p90/mean 2.303, fraction below 0.1 mean 0.095)')
dly={}
for w in Ws:
    v=sorted((a['inc']*a['ideal'])/w for a in res[w]['P']); n=len(v); m=sum(v)/n; sd=math.sqrt(sum((a-m)**2 for a in v)/(n-1))
    dly[w]=(m,sd/m)
    print('  w=%2d  mean D %.0f (2^14=16384)  CV %.3f  median/mean %.3f  p90/mean %.3f  frac<0.1 mean %.3f'%(w,m,sd/m,v[n//2]/m,v[int(0.9*n)]/m,sum(1 for a in v if a<0.1*m)/n))
print('correlation of the increment with the baseline cost at DB=10 (mechanism b: strongly negative), Pearson and Spearman')
for w in Ws:
    P=res[w]['P']; x=[a['base'] for a in P]; y=[a['inc'] for a in P]
    ci=boot(P,lambda S:pearson([a['base'] for a in S],[a['inc'] for a in S]))
    sp=pearson(rank(x),rank(y)); cs=boot(P,lambda S:pearson(rank([a['base'] for a in S]),rank([a['inc'] for a in S])))
    print('  w=%2d  Pearson %.3f [%.3f,%.3f]  Spearman %.3f [%.3f,%.3f]'%(w,pearson(x,y),ci[0],ci[1],sp,cs[0],cs[1]))
    res[w]['rb']=pearson(x,y)
print('correlation of the increment with the extra distinguished points DB=14 minus DB=10 (mechanism a: completions owed)')
for w in Ws:
    P=res[w]['P']; ci=boot(P,lambda S:pearson([a['ddp'] for a in S],[a['inc'] for a in S]))
    print('  w=%2d  Pearson %.3f [%.3f,%.3f]  mean dDP %.1f'%(w,pearson([a['ddp'] for a in P],[a['inc'] for a in P]),ci[0],ci[1],sum(a['ddp'] for a in P)/len(P)))
print('cap restarts (reseeds, summed over the two runs of an instance): nonzero in')
for w in Ws:
    P=res[w]['P']; nz=sum(1 for a in P if a['rs']>0); print('  w=%2d  %d of %d instances (max %d)'%(w,nz,len(P),max(a['rs'] for a in P)))
    if nz>=5:
        # partial correlation of inc with restarts given baseline: residualize both on base
        def resid(y,x):
            mx=sum(x)/len(x); my=sum(y)/len(y); b=sum((a-mx)*(c-my) for a,c in zip(x,y))/sum((a-mx)**2 for a in x); return [c-my-b*(a-mx) for a,c in zip(x,y)]
        pc=pearson(resid([a['inc'] for a in P],[a['base'] for a in P]),resid([a['rs'] for a in P],[a['base'] for a in P]))
        print('     partial correlation of increment with restarts at fixed baseline: %.3f'%pc)
print('curves certified',ncert,'solves verified',nver,'of',len(rows))
last={'curves':ncert,'rows':len(rows),'verified':nver,'unsolved':ncens}
for w in Ws:
    last['cv_w%d'%w]=round(res[w]['s']['cv'],3); last['rbase_w%d'%w]=round(res[w]['rb'],3); last['D_mean_w%d'%w]=round(dly[w][0])
print(json.dumps(last,sort_keys=True))
