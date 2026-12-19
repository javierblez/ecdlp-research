#!/usr/bin/env python3
"""T-1832 verifier: certifies the curves, checks every solve [k]P==Q, and measures where the DP-rho overhead stops collapsing onto
one value at fixed theta = w*psi/c as psi = (DP spacing)/sqrt(r) grows (negation walk A=2, c = sqrt(pi/4), J=256, index+1 escape)."""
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
    if ln[0]=='@':
        sec=ln[1:].split(); continue
    t=ln.split()
    if sec[0]=='inst': inst[(int(sec[1]),int(t[0]))]=[int(x) for x in t]
    else: rows.append(((int(sec[1]),int(sec[2]),float(sec[3]),int(sec[4])),[int(x) for x in t]))
cs=set();ncert=0
for (bits,idx),f in sorted(inst.items()):
    _,p,b,r,px,py,qx,qy,beta,lam,seed=f
    if (bits,p,b) not in cs:
        cs.add((bits,p,b))
        assert isprime(p) and p%12==7 and isprime(r) and abs(p+1-r)<=2*math.isqrt(p)+2
        P=(px,py); assert (py*py-px**3-b)%p==0 and mul(r,P,p) is None
        assert pow(beta,3,p)==1 and beta!=1 and pow(lam,3,r)==1 and lam!=1
        L=mul(lam,P,p); assert L in ((beta*px%p,py),(beta*beta%p*px%p,py)); ncert+=1
    assert (qy*qy-qx**3-b)%p==0
C=math.sqrt(math.pi/4)
cells={}; nver=0; ncens=0
for (bits,k,psi,w),f in rows:
    idx,var,J,esc,DPM,r,adds,escs,rs,dps,badc,secs,found=f
    _,p,b,rr,px,py,qx,qy,*_=inst[(bits,idx)]
    assert rr==r and var==2 and J==256 and esc==2
    ok=found>=0 and mul(found,(px,py),p)==(qx,qy)
    nver+=ok; ncens+=(not ok)
    sq=math.sqrt(r)
    cells.setdefault((bits,k),dict(psi=psi,w=w,rs=[]))['rs'].append(dict(idx=idx,cu=idx//8,ok=ok,F=adds/(C*sq),trail=(adds/dps/sq if dps else float('nan')),capsh=rs*40*DPM/adds,bad=badc,theta=w*DPM/sq/C,adds=adds))
rnd=random.Random(1832)
def mean(v): return sum(v)/len(v)
def cellstat(rs):
    ok=[x for x in rs if x['ok']]
    tr=[x['trail'] for x in rs if x['trail']==x['trail']]
    return dict(F=mean([x['F'] for x in rs]),trail=mean(tr),capsh=mean([x['capsh'] for x in rs]),useless=sum(x['bad'] for x in rs)/(sum(x['bad'] for x in rs)+len(ok)),cens=len(rs)-len(ok),theta=mean([x['theta'] for x in rs]))
def byc(rs):
    d={}
    for x in rs: d.setdefault(x['cu'],[]).append(x)
    return d
def boot(fn,B=400):
    res=[]
    for _ in range(B): res.append(fn())
    res.sort(); return res[int(0.025*B)],res[int(0.975*B)-1]
psis=[1/64,1/32,1/16,1/11,1/8,1/6,1/4,1/2]
summary={}
print('F = additions/(c sqrt r), c=sqrt(pi/4); cells at fixed nominal theta=0.6 (w integer, actual theta shown); 160 paired instances (20 curves x 8) per cell; 95%% bootstrap over curves (400); censored runs enter at their 30 sqrt(r) cap (lower bounds)')
for bits in (36,40,44):
    ks=sorted(k for (b,k) in cells if b==bits)
    st={k:cellstat(cells[(bits,k)]['rs']) for k in ks}
    print('--- %d bits'%bits)
    print(' psi     w  theta  F [CI]  | ratio to F(psi<=1/32) [CI] | mean trail (sqrt r)  capped share  useless frac  censored')
    cu=byc(cells[(bits,0)]['rs']); kc=sorted(cu)
    refidx=lambda S,k:[x for c in S for x in byc(cells[(bits,k)]['rs'])[c]]
    # pre-index by curve
    idx={k:byc(cells[(bits,k)]['rs']) for k in ks}
    def Fref(pick): return mean([x['F'] for kk in (0,1) for c in pick for x in idx[kk][c]])
    pick0=kc; fr0=Fref(pick0)
    brs=[[rnd.choice(kc) for _ in kc] for _ in range(400)]
    bounds=None; first_bad=None; last_ok=None
    seq=[]
    for k in ks:
        Fk=st[k]['F']
        bF=sorted(mean([x['F'] for c in pick for x in idx[k][c]]) for pick in brs)
        bR=sorted(mean([x['F'] for c in pick for x in idx[k][c]])/Fref(pick) for pick in brs)
        ratio=Fk/fr0
        lo,hi=bR[10],bR[389]
        seq.append((k,ratio,lo,hi))
        print(' %.4f %3d  %.3f  %.3f [%.3f,%.3f] | %.3f [%.3f,%.3f] | %.4f  %.4f  %.4f  %d'%(cells[(bits,k)]['psi'],cells[(bits,k)]['w'],st[k]['theta'],Fk,bF[10],bF[389],ratio,lo,hi,st[k]['trail'],st[k]['capsh'],st[k]['useless'],st[k]['cens']))
    # boundary: first psi (k>=2) whose ratio CI excludes 1
    fb=[k for k,r_,lo,hi in seq if k>=2 and (lo>1 or hi<1)]
    first_bad=fb[0] if fb else None
    last_ok=max([k for k,r_,lo,hi in seq if k>=2 and lo<=1<=hi and (first_bad is None or k<first_bad)],default=1)
    # local log-log slopes d ln F / d ln psi between adjacent cells
    sl=[]
    for a,b in zip(ks[:-1],ks[1:]):
        sa=math.log(st[b]['F']/st[a]['F'])/math.log(cells[(bits,b)]['psi']/cells[(bits,a)]['psi']); sl.append(sa)
    print(' local d ln F / d ln psi between adjacent cells: '+' '.join('%.2f'%s for s in sl))
    print(' first psi whose ratio CI excludes 1: %s ; last psi consistent with 1: %.4f'%(('%.4f'%cells[(bits,first_bad)]['psi']) if first_bad is not None else 'none',cells[(bits,last_ok)]['psi']))
    summary[bits]=dict(first_bad=None if first_bad is None else round(cells[(bits,first_bad)]['psi'],4),last_ok=round(cells[(bits,last_ok)]['psi'],4),F_ref=round(fr0,3),F_half=round(st[7]['F'],3),F_quarter=round(st[6]['F'],3))
print('curves certified',ncert,'solves verified',nver,'of',len(rows),'censored',ncens)
last={'curves':ncert,'rows':len(rows),'verified':nver,'censored':ncens}
for bits in (36,40,44): last['fb%d'%bits]=summary[bits]['first_bad']; last['Fq%d'%bits]=summary[bits]['F_quarter']; last['Fh%d'%bits]=summary[bits]['F_half']
print(json.dumps(last,sort_keys=True))
