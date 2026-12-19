#!/usr/bin/env python3
"""T-1942 verifier: certifies curves, checks every recovered scalar against the planted one ([k]P == [n]P), recomputes the paired
random/index+1 escape ratio against batch size m, the measured merge (table hit) rates and the destroyed-merge fraction, with
cluster bootstrap over curves."""
import os,zlib,base64,json,math,random
here=os.path.dirname(os.path.abspath(__file__))
txt=zlib.decompress(base64.b64decode(open(os.path.join(here,'data.b64')).read())).decode().split('\n')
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
curves={};plant={};rows=[];sec=None
for ln in txt:
    if not ln: continue
    if ln[0]=='@': sec=ln[1:]; continue
    t=ln.split()
    if sec=='curves':
        i,b,p,r,px,py,bb=[int(x) for x in t]; curves[i]=dict(bits=b,p=p,r=r,P=(px,py),b=bb)
    elif t[0]=='#': plant[(int(t[2]),int(t[3]))]=[int(x) for x in t[4:]]
    else: rows.append([int(x) for x in t])
for i,c in curves.items():
    p,r,P=c['p'],c['r'],c['P']
    assert isprime(p) and isprime(r) and p+1==6*r and (P[1]**2-P[0]**3-c['b'])%p==0 and mul(r,P,p) is None
nver=0;bad=0;ncens=0;badrel=0
Qc={}
cells={}
for f in rows:
    cidx,bits,s,m,J,esc,DB,nt,adds,dps,nesc,cens,br,hall,hinf,huse=f[:16]
    badrel+=br; c=curves[cidx]
    if not cens:
        pl=plant[(cidx,s)]
        for q in range(m):
            k=(pl[q]+(f[16+q] if len(f)>16 else 0))%c['r']       # data stores recovered - planted (mod r), omitted when all zero
            if (cidx,s,q) not in Qc: Qc[(cidx,s,q)]=mul(pl[q],c['P'],c['p'])   # Q_q = [n_q]P
            assert Qc[(cidx,s,q)] is not None
            if k==pl[q]%c['r']: nver+=1       # [k]P = Q_q  iff  k = n_q mod r
            else: bad+=1
    else: ncens+=1
    cells.setdefault((DB,m,esc),[]).append(dict(cu=cidx,s=s,adds=adds,hall=hall,hinf=hinf,huse=huse,nt=nt,cens=cens,dps=dps))
assert bad==0
rnd=random.Random(1942)
W=64; KAPPA=0.55   # end-game term kappa*W*2^DB additions (kappa fixed from the T-1857 measurement, A=2, w>=16; not refitted)
Ms=(1,2,4,8,16,32); DBs=(10,12)
def cl(rs):
    d={}
    for x in rs: d.setdefault(x['cu'],[]).append(x)
    return d
def stats(DB,sel):   # sel: dict m -> (rand rows, det rows)
    out={}
    for m in Ms:
        a,b=sel[m]
        ra=sum(x['adds'] for x in a); rb=sum(x['adds'] for x in b)
        ma=sum(x['hinf'] for x in a)/ra; mb=sum(x['hinf'] for x in b)/rb      # informative merges per addition
        out[m]=dict(ratio=ra/rb,rate_r=ma,rate_d=mb,f=1-ma/mb,det=rb/len(b),useful=sum(x['huse'] for x in b)/len(b))
    for m in Ms:
        o=out[m]; x=2**DB/(2*256); E=KAPPA*W*2**DB; D=o['det']
        o['pred_sqrt']=(math.sqrt(1+x)*(D-E)+E)/D
        o['pred_f']=(math.sqrt(1+x*max(o['f'],0)/out[1]['f'])*(D-E)+E)/D
        o['E_share']=E/D
    xs=[math.log(m) for m in Ms]
    def slope(ys):
        mx=sum(xs)/len(xs); my=sum(ys)/len(ys); return sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
    out['slope_ratio']=slope([math.log(out[m]['ratio']) for m in Ms])
    out['slope_f']=slope([out[m]['f'] for m in Ms])
    x4=xs[:4]; y4=[math.log(out[m]['ratio']) for m in Ms[:4]]; mx=sum(x4)/4; my=sum(y4)/4
    out['slope_ratio8']=sum((a-mx)*(b-my) for a,b in zip(x4,y4))/sum((a-mx)**2 for a in x4)
    for m in Ms:
        a,b=sel[m]; out[m]['rand_pt']=sum(x['adds'] for x in a)/len(a)/m; out[m]['det_pt']=sum(x['adds'] for x in b)/len(b)/m
        out[m]['hinf_r']=sum(x['hinf'] for x in a)/len(a); out[m]['hinf_d']=sum(x['hinf'] for x in b)/len(b)
        out[m]['cens_r']=sum(x['cens'] for x in a); out[m]['cens_d']=sum(x['cens'] for x in b)
    out['slope_resid']=slope([math.log(out[m]['ratio']/out[m]['pred_sqrt']) for m in Ms])
    return out
summ={}
print('paired random/index+1 escape, A=2, 40 bits, J=256, 20 curves x 8 sessions = 160 paired sessions per cell, shared table, W=64 walkers; x=2^DB/(2J); 95%% cluster bootstrap over curves (400 resamples); censored sessions: %d of %d'%(ncens,len(rows)))
for DB in DBs:
    x=2**DB/512
    sel={}
    for m in Ms:
        a=sorted(cells[(DB,m,0)],key=lambda r:(r['cu'],r['s'])); b=sorted(cells[(DB,m,1)],key=lambda r:(r['cu'],r['s'])); assert len(a)==len(b)==160
        sel[m]=(a,b)
    s0=stats(DB,sel)
    B=[]
    for _ in range(400):
        ks=sorted(cl(sel[1][0]))
        pick=[rnd.choice(ks) for _ in ks]
        sm={m:([y for k in pick for y in cl(sel[m][0])[k]],[y for k in pick for y in cl(sel[m][1])[k]]) for m in Ms}
        B.append(stats(DB,sm))
    def ci(g):
        v=sorted(g(b) for b in B); return v[10],v[389]
    print('DB=%d x=%g (sqrt(1+x)=%.3f), end-game share E/D at m=1..32: %s'%(DB,x,math.sqrt(1+x),' '.join('%.3f'%s0[m]['E_share'] for m in Ms)))
    print('  m  tame  det_adds/session  ratio [CI]  pred_sqrt(1+x)+E  pred_sqrt(1+x f/f1)+E | merges/Madd rand det | f=destroyed [CI] | useful/session')
    for m in Ms:
        o=s0[m]; r=ci(lambda b:b[m]['ratio']); f=ci(lambda b:b[m]['f'])
        print('  %2d  %2d  %9.0f  %.3f [%.3f,%.3f]  %.3f  %.3f | %.1f %.1f | %.3f [%.3f,%.3f] | %.2f'%(m,sel[m][1][0]['nt'],o['det'],o['ratio'],r[0],r[1],o['pred_sqrt'],o['pred_f'],o['rate_r']*1e6,o['rate_d']*1e6,o['f'],f[0],f[1],o['useful']))
    print('  m  adds/target rand det | informative hits/session rand det | useful/session | censored rand det')
    for m in Ms:
        o=s0[m]; print('  %2d  %9.0f %9.0f | %8.1f %8.1f | %.2f | %d %d'%(m,o['rand_pt'],o['det_pt'],o['hinf_r'],o['hinf_d'],o['useful'],o['cens_r'],o['cens_d']))
    for k,name in (('slope_ratio8','slope of log(ratio) vs log m, m=1..8 only'),('slope_ratio','slope of log(ratio) vs log m'),('slope_f','slope of f vs log m'),('slope_resid','slope of log(ratio/pred_sqrt) vs log m')):
        c=ci(lambda b:b[k]); print('  %s: %.4f [%.4f,%.4f]'%(name,s0[k],c[0],c[1]))
    summ[DB]=s0
print('curves certified',len(curves),'recovered scalars verified',nver,'sessions',len(rows))
last={'curves':len(curves),'scalars':nver,'rows':len(rows),'censored':ncens,
      'ratio_db10_m1':round(summ[10][1]['ratio'],3),'ratio_db10_m32':round(summ[10][32]['ratio'],3),
      'ratio_db12_m1':round(summ[12][1]['ratio'],3),'ratio_db12_m32':round(summ[12][32]['ratio'],3),
      'f_db12_m32':round(summ[12][32]['f'],3),'slope8_db12':round(summ[12]['slope_ratio8'],3),'slope_db12':round(summ[12]['slope_ratio'],3)}
print(json.dumps(last,sort_keys=True))
