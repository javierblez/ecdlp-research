#!/usr/bin/env python3
"""T-2064 verifier: Arm B matched-density end-game fits from 14400 rows; Arm A refits of the
shipped T-2052 D per-curve table (data only; no peer code executed). Stdlib only."""
import base64, json, lzma, math, os, random, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
BITS = (24, 32, 36); NCURV = 5; NREP = 80; CELLS = 36; NROWS = 14400; BOOT = 2000
DBMAP = {24: (6, 8, 10), 32: (10, 12, 14), 36: (12, 14, 16)}


def ff(name):
    for base in (HERE, os.getcwd()):
        p = os.path.join(base, name)
        if os.path.exists(p): return p
    raise FileNotFoundError(name)


def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        a%=n
        if a==0: continue
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True


def eca(P,Q,p,a):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        lam=(3*x1*x1+a)%p*pow(2*y1%p,-1,p)%p
    else:
        lam=(y2-y1)%p*pow((x2-x1)%p,-1,p)%p
    x3=(lam*lam-x1-x2)%p
    return (x3,(lam*(x1-x3)-y1)%p)


def ecm(k,P,p,a):
    R=None; B=P
    while k:
        if k&1: R=eca(R,B,p,a)
        B=eca(B,B,p,a); k>>=1
    return R


def pct(v,q):
    n=len(v); pos=(n-1)*q; lo=int(math.floor(pos)); hi=int(math.ceil(pos))
    return v[lo] if lo==hi else v[lo]+(v[hi]-v[lo])*(pos-lo)


def gamma_from_b(bm):
    lws=[math.log(w) for w in bm]; lbs=[math.log(bm[w]) for w in bm]
    mw=sum(lws)/len(lws); mb=sum(lbs)/len(lbs)
    return sum((x-mw)*(y-mb) for x,y in zip(lws,lbs))/sum((x-mw)**2 for x in lws)


def fit_forms(Dcell, bitslist, dbs, idx):
    out={}
    for mode in ('origin','intercept'):
        bm={}; ab={}
        for w in (1,4,16,64):
            xs=[float(1<<db) for db in dbs]; ys=[sum(Dcell[(b,w,db)][j] for j in idx)/len(idx) for db in dbs]
            if mode=='origin':
                b=sum(x*y for x,y in zip(xs,ys))/sum(x*x for x in xs); a=0.0
            else:
                n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
                b=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs); a=my-b*mx
            bm[w]=b; ab[w]=a
        ok=all(bm[w]>0 for w in bm)
        gamma=gamma_from_b(bm) if ok else None
        out[mode]={'a':ab,'b':bm,'gamma':gamma,'alpha':(1.0+gamma) if gamma is not None else None}
    return out


def main():
    t0=time.time()
    cdoc=json.load(open(ff('curves2052.json'))); cfgdoc=json.load(open(ff('configs2064.json')))
    curves=cdoc['curves']; cells=sorted(cfgdoc['cells'],key=lambda c:c['cell'])
    cby={(c['bits'],c['id']):c for c in curves}; cfg={c['cell']:c for c in cells}
    # certify 15 curves + targets
    qmap={}
    for c in curves:
        b,ci=c['bits'],c['id']; p,a,bb,r=c['p'],c['a'],c['b'],c['r']; P=tuple(c['P'])
        assert p.bit_length()==b and is_prime(p) and is_prime(r)
        assert (4*a*a*a+27*bb*bb)%p!=0 and (P[1]*P[1]-(P[0]**3+a*P[0]+bb))%p==0
        assert P!=(0,0) and ecm(r,P,p,a) is None
        up=p+1+2*math.isqrt(p)+2; lo=p+1-2*math.isqrt(p)-2
        assert lo<=r<=up and 2*r>up and len(c['targets'])==NREP
        for rep,kt in enumerate(c['targets']):
            assert 0<kt<r; qmap[(b,ci,rep)]=ecm(kt,P,p,a)
    raw=lzma.decompress(base64.b85decode(open(ff('rows2064.lzma.b85'),'rb').read()))
    assert len(raw)==NROWS*17
    rows=[]; bad=0; seen=set()
    for i in range(NROWS):
        off=i*17; b,cell,curve,rep,flags=raw[off:off+5]
        k=int.from_bytes(raw[off+5:off+10],'little'); adds=int.from_bytes(raw[off+10:off+13],'little')
        ent=int.from_bytes(raw[off+13:off+15],'little'); cap=int.from_bytes(raw[off+15:off+17],'little')
        seen.add((cell,curve,rep)); c=cby.get((b,curve)); cf=cfg.get(cell)
        if c is None or cf is None or cf['bits']!=b or (flags&3)!=3 or adds<20 or ent<1: bad+=1; continue
        if not (0<k<c['r']) or ecm(k,tuple(c['P']),c['p'],c['a'])!=qmap[(b,curve,rep)]: bad+=1
        w=cf['w']; rounds=(adds+w-1)//w
        rows.append((b,cell,curve,rounds,ent,cap,adds))
    cov=len(seen)==NROWS and all((c,ci,rp) in seen for c in range(CELLS) for ci in range(NCURV) for rp in range(NREP))
    verified=(bad==0 and cov)
    # Arm B per curve cell D
    acc={}
    for b,cell,curve,rounds,ent,cap,adds in rows:
        w=cfg[cell]['w']; lead=math.sqrt(math.pi*cby[(b,curve)]['r']/2.0)/w
        acc.setdefault((cell,curve),[]).append(rounds-lead)
    Dc={}
    for cf in cells:
        cid=cf['cell']; Dc[(cf['bits'],cf['w'],cf['db'])]=[sum(acc[(cid,ci)])/len(acc[(cid,ci)]) for ci in range(NCURV)]
    # Arm B point fits (matched psi, each bits its own DB list)
    point={}
    for b in BITS:
        # treat DB list scaled; fit_forms uses dbs passed; we fit per bits separately below
        pass
    def fit_bits_all(idx, use_what='matched'):
        out={}
        for b in BITS:
            dbs=DBMAP[b] if use_what=='matched' else (6,8,10,12)
            # per-bits fit
            for mode in ('origin','intercept'):
                bm={}
                for w in (1,4,16,64):
                    xs=[float(1<<db) for db in dbs]; ys=[sum(Dc[(b,w,db)][j] for j in idx)/len(idx) for db in dbs]
                    if mode=='origin':
                        bcoef=sum(x*y for x,y in zip(xs,ys))/sum(x*x for x in xs)
                    else:
                        n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
                        bcoef=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
                    bm[w]=bcoef
                ok=all(v>0 for v in bm.values())
                g=gamma_from_b(bm) if ok else None
                out[(b,mode)]={'b':bm,'gamma':g,'alpha':(1+g) if g is not None else None}
        return out
    fp=fit_bits_all(list(range(5)))
    rng=random.Random(20261219); bidx=[[rng.randrange(5) for _ in range(5)] for _ in range(BOOT)]
    boots={(b,mode):[] for b in BITS for mode in ('origin','intercept')}
    diffs={}
    for idx in bidx:
        fr=fit_bits_all(idx)
        for b in BITS:
            for mode in ('origin','intercept'):
                boots[(b,mode)].append(fr[(b,mode)]['alpha'] if fr[(b,mode)]['alpha'] is not None else float('nan'))
    # Arm A refits from shipped T-2052 D table (data only)
    armA=json.load(open(ff('armA_D.json')))['cells']
    ad={}
    for c in armA:
        ad[(c['bits'],c['w'],c['db'])]=c['D_curve']
    def fit_armA(use_dbs, mode):
        out={}
        for b in BITS:
            bm={}
            for w in (1,4,16,64):
                xs=[float(1<<db) for db in use_dbs]; ys=[sum(ad[(b,w,db)])/5 for db in use_dbs]
                if mode=='origin':
                    bcoef=sum(x*y for x,y in zip(xs,ys))/sum(x*x for x in xs)
                else:
                    n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
                    den=sum((x-mx)**2 for x in xs)
                    bcoef=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/den if den>0 else float('nan')
                bm[w]=bcoef
            ok=all(v==v and v>0 for v in bm.values())
            g=gamma_from_b(bm) if ok else None
            out[b]={'b':bm,'gamma':g,'alpha':(1+g) if g is not None else None}
        return out
    armA_res={
        'allDB_origin':fit_armA((6,8,10,12),'origin'),
        'allDB_intercept':fit_armA((6,8,10,12),'intercept'),
        'noDB12_origin':fit_armA((6,8,10),'origin'),
        'noDB12_intercept':fit_armA((6,8,10),'intercept'),
    }
    print('T-2064 verifier rows=%d bad=%d coverage_ok=%s' % (NROWS,bad,cov))
    print('ARM B matched psi fits:')
    for mode in ('origin','intercept'):
        for b in BITS:
            x=fp[(b,mode)]; vals=sorted(v for v in boots[(b,mode)] if v==v)
            ci=[pct(vals,.025),pct(vals,.975)] if len(vals)>100 else [None,None]
            print(' %-9s bits %d gamma=%s alpha=%s CI_alpha=%s b=%s' % (mode,b,round(x['gamma'],4) if x['gamma'] is not None else None,round(x['alpha'],4) if x['alpha'] is not None else None,[round(ci[0],4),round(ci[1],4)] if ci[0] is not None else None,{w:round(x['b'][w],3) for w in x['b']}))
    print('ALPHA DIFFS intercept:')
    adiff={}
    for (b1,b0) in ((32,24),(36,24),(36,32)):
        p1=fp[(b1,'intercept')]['alpha']; p0=fp[(b0,'intercept')]['alpha']
        vals=[]
        for idx in bidx:
            fr=fit_bits_all(idx)
            a1=fr[(b1,'intercept')]['alpha']; a0=fr[(b0,'intercept')]['alpha']
            if a1 is not None and a0 is not None: vals.append(a1-a0)
        vals.sort(); pt=(p1-p0) if (p1 is not None and p0 is not None) else None
        ci=[pct(vals,.025),pct(vals,.975)] if len(vals)>100 else [None,None]
        adiff['%d_%d'%(b1,b0)]=[round(pt,4) if pt is not None else None, round(ci[0],4) if ci[0] is not None else None, round(ci[1],4) if ci[1] is not None else None]
        print(' %d-%d'%(b1,b0),adiff['%d_%d'%(b1,b0)],'valid_boot',len(vals))
    print('ARM A T-2052 refits:')
    for name,r in armA_res.items():
        print(' ',name,{b:(round(r[b]['alpha'],4) if r[b]['alpha'] is not None else None) for b in BITS})
    final={
      'ok':bool(verified),'rows':NROWS,'curves_certified':15,'cells':CELLS,'scalar_verified':NROWS-bad,'scalar_bad':bad,'coverage_ok':bool(cov),
      'armB':{mode:{str(b):{'alpha':(round(fp[(b,mode)]['alpha'],4) if fp[(b,mode)]['alpha'] is not None else None),'gamma':(round(fp[(b,mode)]['gamma'],4) if fp[(b,mode)]['gamma'] is not None else None)} for b in BITS} for mode in ('origin','intercept')},
      'armB_alpha_diff_intercept':adiff,
      'armA':{name:{str(b):(round(r[b]['alpha'],4) if r[b]['alpha'] is not None else None) for b in BITS} for name,r in armA_res.items()},
      'psi_levels':{'24':[round((1<<d)/3712.0,4) for d in DBMAP[24]],'32':[round((1<<d)/60000.0,4) for d in DBMAP[32]],'36':[round((1<<d)/245000.0,4) for d in DBMAP[36]]},
      'verifier_seconds':round(time.time()-t0,2),
    }
    print(json.dumps(final,separators=(',',':')))
    return 0 if verified else 1


if __name__=='__main__':
    sys.exit(main())
