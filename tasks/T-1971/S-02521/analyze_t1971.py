#!/usr/bin/env python3
"""T-1971 verifier: certifies the 6 curves, checks every solve [k]P==Q, recomputes the curve-attached variance component (ICC), its bootstrap intervals,
the achieved minimum detectable ratio, max/min per-curve mean vs noise-only, a >=2000-permutation F test and covariate correlations from the shipped rows."""
import os,zlib,base64,json,math,random,itertools
here=os.path.dirname(os.path.abspath(__file__))
import struct
raw=zlib.decompress(base64.b64decode(open(os.path.join(here,'data.b64')).read()))   # 15000 records: adds (u32 LE), found scalar (u48 LE)
def inv(a,p): return pow(a,-1,p)
def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    if P[0]==Q[0]:
        if (P[1]+Q[1])%p==0: return None
        l=3*P[0]*P[0]*inv(2*P[1],p)%p
    else: l=(Q[1]-P[1])*inv(Q[0]-P[0],p)%p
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
from gen_j0 import make_instances   # shipped generator, deterministic: 6 curves x 2500 targets from seed 1971
_gen=make_instances(44,6,2500,1971)
inst={i:[i,d['p'],d['b'],d['r'],d['P'][0],d['P'][1],d['Q'][0],d['Q'][1],d['beta'],d['lam'],d['seed']] for i,d in enumerate(_gen)}
kk={i:d['k'] for i,d in enumerate(_gen)}
rows=[]
assert len(raw)==15000*10
for i in range(15000):
    ad=struct.unpack('<I',raw[10*i:10*i+4])[0]; fo=int.from_bytes(raw[10*i+4:10*i+10],'little')
    rows.append([i,1,256,2,10,inst[i][3],ad,0,0,0,0,0,fo])
# certify curves, group instances by curve
curves={}
for idx,f in sorted(inst.items()):
    _,p,b,r,px,py,qx,qy,beta,lam,seed=f
    key=(p,b,r,px,py)
    if key not in curves:
        assert isprime(p) and p%12==7 and isprime(r) and abs(p+1-r)<=2*math.isqrt(p)+2
        P=(px,py); assert (py*py-px**3-b)%p==0 and mul(r,P,p) is None
        assert pow(beta,3,p)==1 and beta!=1 and pow(lam,3,r)==1 and lam!=1
        L=mul(lam,P,p); assert L in ((beta*px%p,py),(beta*beta%p*px%p,py))
        curves[key]=len(curves)
    assert (qy*qy-qx**3-b)%p==0
assert len(inst)==15000
keys=sorted(curves,key=lambda k:curves[k]); ncur=len(keys)
assert ncur==6
seen=set(); data=[[] for _ in range(ncur)]; nver=0; ncens=0
for f in rows:
    idx,var,J,esc,DB,r,adds,escs,rs,dps,badc,secs,found=f
    assert idx not in seen and var==1 and J==256 and esc==2 and DB==10; seen.add(idx)
    _,p,b,rr,px,py,qx,qy,*_=inst[idx]; assert rr==r
    ok=found>=0 and found==kk[idx] and mul(found,(px,py),p)==(qx,qy)
    if not ok: ncens+=1; continue
    nver+=1
    data[curves[(p,b,r,px,py)]].append(adds/math.sqrt(r))   # cost in units of sqrt(r)
ns=[len(d) for d in data]
rnd=random.Random(1971)
def mean(v): return sum(v)/len(v)
def anova(groups):
    k=len(groups); n=[len(g) for g in groups]; N=sum(n); gm=sum(sum(g) for g in groups)/N
    ms=[mean(g) for g in groups]
    ssb=sum(n[i]*(ms[i]-gm)**2 for i in range(k)); ssw=sum(sum((x-ms[i])**2 for x in groups[i]) for i in range(k))
    msb=ssb/(k-1); msw=ssw/(N-k); n0=(N-sum(m*m for m in n)/N)/(k-1)
    return msb,msw,(msb-msw)/(msb+(n0-1)*msw),msb/msw,ms,gm
msb,msw,icc,F,cm,gm=anova(data)
cv=math.sqrt(msw)/gm
# 1) bootstrap of targets inside each curve (curve fixed), 2) cluster bootstrap over curves (6 clusters)
def q(v,a): v=sorted(v); return v[int(a*(len(v)-1))]
b1=[]
for _ in range(1000):
    g=[[x[rnd.randrange(len(x))] for _ in x] for x in data]; b1.append(anova(g)[2])
b2=[]
for _ in range(1000):
    g=[data[rnd.randrange(ncur)] for _ in range(ncur)]
    b2.append(anova(g)[2])
# permutation F (pooled shuffle of curve labels)
pool=[x for g in data for x in g]; perm=5000; cnt=0; ccount=0; maxmin=[]
obs_mm=max(cm)/min(cm)
for _ in range(perm):
    rnd.shuffle(pool); g=[];s=0
    for n in ns: g.append(pool[s:s+n]); s+=n
    r_=anova(g); cnt+= r_[3]>=F; m=r_[4]; maxmin.append(max(m)/min(m)); ccount+= (max(m)/min(m))>=obs_mm
maxmin.sort()
# achieved minimum detectable per-curve ratio at 3 standard errors (realised within-curve dispersion)
se_rel=[math.sqrt(sum((x-cm[i])**2 for x in data[i])/(ns[i]-1)/ns[i])/gm for i in range(ncur)]
mde=1+3*max(se_rel); mde_pair=1+3*math.sqrt(2)*max(se_rel)
# covariates: trace of Frobenius, r/p, log2 r vs per-curve mean; exact permutation over 720 labelings, Spearman
def rank(v):
    o=sorted(range(len(v)),key=lambda i:v[i]); rk=[0]*len(v)
    for i,j in enumerate(o): rk[j]=i+1
    return rk
def spear(a,b):
    ra,rb=rank(a),rank(b); n=len(a); d=sum((x-y)**2 for x,y in zip(ra,rb)); return 1-6*d/(n*(n*n-1))
cov={'trace_t':[k[0]+1-k[2] for k in keys],'abs_trace':[abs(k[0]+1-k[2]) for k in keys],'r_over_p':[k[2]/k[0] for k in keys],'log2_r':[math.log2(k[2]) for k in keys]}
covres={}
for name,v in cov.items():
    s=spear(v,cm); ge=sum(1 for pm in itertools.permutations(range(ncur)) if abs(spear(v,[cm[i] for i in pm]))>=abs(s)-1e-12)
    covres[name]=(round(s,3),round(ge/720,3))
print('T-1971: curve-attached component of class-walk cost, 44 bits, A=6, J=256, DB=10, class-functional (index+1) escape; cost = additions/sqrt(r)')
print('curves %d, targets per curve %s, verified %d of %d, unsolved %d'%(ncur,ns,nver,len(rows),ncens))
print('per-curve mean cost: '+' '.join('%.4f'%m for m in cm)+'  grand mean %.4f  within-curve CV %.4f'%(gm,cv))
print('per-curve mean / grand mean: '+' '.join('%.4f'%(m/gm) for m in cm))
print('ICC(1) %.5f ; targets-bootstrap 95%% [%.5f, %.5f] ; curve-cluster bootstrap (6 clusters) 95%% [%.5f, %.5f]'%(icc,q(b1,.025),q(b1,.975),q(b2,.025),q(b2,.975)))
print('between-curve F %.4f (df 5, %d) ; permutation p (%d perms) %.4f'%(F,sum(ns)-ncur,perm,(cnt+1)/(perm+1)))
print('largest/smallest per-curve mean %.4f ; noise-only (permutation) median %.4f, 95%% upper %.4f, P(>=obs) %.4f'%(obs_mm,maxmin[perm//2],maxmin[int(.95*perm)],(ccount+1)/(perm+1)))
print('achieved 3-SE minimum detectable per-curve ratio (vs grand mean) %.4f ; between two curves %.4f'%(mde,mde_pair))
print('covariate Spearman (rho, exact permutation p over 720 labelings): '+'; '.join('%s %s'%(k,v) for k,v in covres.items()))
print(json.dumps({'curves':ncur,'rows':len(rows),'verified':nver,'unsolved':ncens,'min_targets':min(ns),'icc':round(icc,4),'perm_p_gt_0.01':((cnt+1)/(perm+1))>0.01,'mde_lt_1.05':mde<1.05,'icc_ci_contains_zero':q(b1,.025)<=0<=q(b1,.975),'covariates':len(covres)}))
