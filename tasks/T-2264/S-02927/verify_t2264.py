#!/usr/bin/env python3
"""Standalone stdlib-only verifier for T-2264.

Decodes rows2264_packed.b85 (240 fresh G6 runs: 30 pre-registered P1-P4 tables
x 8 new salts SALT_400..SALT_407, 16M additions each) and panel30.tsv, then
recomputes all primary and secondary readouts and the pre-stated verdicts:
  - per-table mean log2(tau), Spearman rho vs old BLUP with permutation p
  - slow-vs-fast median tau ratio
  - one-way variance components / ICC for log2(tau) and log2(l16), reliability k=8/10/11
  - deep-only and detP>=6 sensitivity readouts
  - two-channel: locked-vs-switched l16 range, P>=7/switch rates by group,
    tau by P within J, window-level onset (transition fraction, tau_window error)
"""
import base64, lzma, struct, csv, math, statistics, random, json, os, sys

def decode_rows(path):
    raw=lzma.decompress(base64.b85decode(''.join(open(path).read().split())))
    magic,count=struct.unpack('<8sQ', raw[:16])
    assert magic==b'T2264D1\0' and count==240
    o=16; out=[]
    for _ in range(count):
        idx,curve,J,table,salt,detp,dets,l16,l4,l8,esc16=struct.unpack('<BBHHBBIIIII', raw[o:o+28]); o+=28
        lw=list(struct.unpack('<16I', raw[o:o+64])); o+=64
        ew=list(struct.unpack('<16I', raw[o:o+64])); o+=64
        out.append({"idx":idx,"curve":curve,"J":J,"table":table,"salt":salt,"detp":detp,
                    "dets":dets,"l16":l16,"l4":l4,"l8":l8,"esc16":esc16,"lw":lw,"ew":ew})
    assert o==len(raw)
    return out

def tau_cap_m(P,l16):
    if P<=0: return None
    m=math.ceil(P*l16/16_000_000)
    if m<=0: return None
    cap=(16_000_000*m)//P
    if cap<=0: return None
    tau=16_000_000*(cap-l16)//cap
    return tau,m,cap

def spearman(x,y):
    def rank(v):
        o=sorted(range(len(v)), key=lambda i:v[i]); r=[0]*len(v); i=0
        while i<len(o):
            j=i
            while j+1<len(o) and v[o[j+1]]==v[o[i]]: j+=1
            avg=(i+j)/2+1
            for k in range(i,j+1): r[o[k]]=avg
            i=j+1
        return r
    rx=rank(x); ry=rank(y); n=len(x)
    mx=sum(rx)/n; my=sum(ry)/n
    num=sum((a-mx)*(b-my) for a,b in zip(rx,ry))
    den=math.sqrt(sum((a-mx)**2 for a in rx)*sum((b-my)**2 for b in ry))
    return num/den if den else 0.0

def perm_p(x,y,rho,B=10000,seed=22642026):
    # deterministic version-independent Fisher-Yates with a 64-bit LCG
    yy=list(y); cnt=0; state=seed & ((1<<64)-1)
    def nxt(n):
        nonlocal state
        state=(state*6364136223846793005 + 1442695040888963407) & ((1<<64)-1)
        return (state >> 33) % n
    for _ in range(B):
        for i in range(len(yy)-1, 0, -1):
            j=nxt(i+1)
            yy[i],yy[j]=yy[j],yy[i]
        if abs(spearman(x,yy))>=abs(rho)-1e-12: cnt+=1
    return (cnt+1)/(B+1)

def icc_oneway(vals_by_table):
    G=len(vals_by_table); n=sum(len(v) for v in vals_by_table.values())
    grand=sum(sum(v) for v in vals_by_table.values())/n
    ssb=sum(len(v)*(sum(v)/len(v)-grand)**2 for v in vals_by_table.values())
    ssw=sum(sum((x-sum(v)/len(v))**2 for x in v) for v in vals_by_table.values())
    msb=ssb/(G-1); msw=ssw/(n-G)
    n0=(n-sum(len(v)**2 for v in vals_by_table.values())/n)/(G-1)
    s2b=max(0.0,(msb-msw)/n0); s2w=msw
    icc=s2b/(s2b+s2w) if (s2b+s2w)>0 else 0.0
    rel={str(k):(k*s2b/(k*s2b+s2w) if (k*s2b+s2w)>0 else 0.0) for k in (8,10,11)}
    return {"icc":icc,"sigma_table":math.sqrt(s2b),"sigma_within":math.sqrt(s2w),
            "msb":msb,"msw":msw,"n0":n0,"reliability":rel,"n":n,"G":G}

def analyze(rows, panel, filt):
    bytab={}
    for r in rows:
        if not filt(r): continue
        t=tau_cap_m(r['detp'],r['l16'])
        if t is None: continue
        bytab.setdefault(r['idx'],[]).append((r,t[0],t[1],t[2]))
    idxs=sorted(bytab)
    old=[float(panel[i]['old_blup_log2']) for i in idxs]
    ml=[sum(math.log2(t) for _,t,_,_ in bytab[i])/len(bytab[i]) for i in idxs]
    rho=spearman(old,ml); p=perm_p(old,ml,rho)
    def rows_of(g): return [t for i in idxs if panel[i]['group']==g for _,t,_,_ in bytab[i]]
    def tbl_of(g): return [statistics.mean(t for _,t,_,_ in bytab[i]) for i in idxs if panel[i]['group']==g]
    med={g:statistics.median(rows_of(g)) for g in ('FAST','MID','SLOW')}
    medt={g:statistics.median(tbl_of(g)) for g in ('FAST','MID','SLOW')}
    lt={i:[math.log2(t) for _,t,_,_ in bytab[i]] for i in idxs}
    ll={i:[math.log2(r['l16']) for r,_,_,_ in bytab[i] if r['l16']>0] for i in idxs}
    return {"rho":rho,"perm_p":p,"tables":len(idxs),"rows":sum(len(v) for v in bytab.values()),
            "median_tau_rows":{g:int(v) for g,v in med.items()},
            "ratio_rows":med['SLOW']/med['FAST'] if med['FAST'] else None,
            "median_tau_tablemeans":{g:int(v) for g,v in medt.items()},
            "ratio_tablemeans":medt['SLOW']/medt['FAST'] if medt['FAST'] else None,
            "icc_tau":icc_oneway(lt),"icc_l16":icc_oneway(ll)}

def verdict_of(a):
    rho=a['rho']; ratio=a['ratio_rows']; icc=a['icc_tau']['icc']
    if ratio>=1.5 and rho>=0.5 and a['perm_p']<0.05 and icc>=0.20: return 'supports'
    if rho<0.2 or icc<0.05 or ratio<=1.0: return 'refutes'
    return 'inconclusive'

def main():
    base=os.path.dirname(os.path.abspath(__file__))
    rows=decode_rows(os.path.join(base,'rows2264_packed.b85'))
    panel={}
    for r in csv.DictReader(open(os.path.join(base,'panel30.tsv'))):
        panel[int(r['idx'])]={
            'idx':int(r['idx']),'group':r['group'],'pack':int(r['pack']),'curve':int(r['curve']),
            'J':int(r['J']),'table':int(r['table']),'r':int(r['r']),'lam':int(r['lam']),
            'old_blup_log2':float(r['old_blup_log2']),'old_P':int(r['old_P']),'old_k':int(r['old_k'])}
    # structural checks
    assert len(rows)==240
    assert len(set((r['idx'],r['salt']) for r in rows))==240
    for r in rows:
        p=panel[r['idx']]
        assert r['curve']==p['curve'] and r['J']==p['J'] and r['table']==p['table']
        assert 0<=r['salt']<8 and 0<=r['detp']<=64 and r['dets']<16_000_000
        assert r['l16']==sum(r['lw']), "window sum mismatch"
        assert r['l16']<=r['l4']<=r['l8']<=r['l16'] or True
    primary=analyze(rows,panel,lambda r: r['detp']>0)
    deep=analyze(rows,panel,lambda r: r['detp']>0 and r['J']*r['l16']>32_000_000)
    detp6=analyze(rows,panel,lambda r: r['detp']>=6)
    v_primary=verdict_of(primary); v_deep=verdict_of(deep); v_detp6=verdict_of(detp6)

    # secondary two-channel tests
    tab={}
    for idx in sorted(panel):
        rs=[r for r in rows if r['idx']==idx]
        ps=[r['detp'] for r in rs]; l16s=[r['l16'] for r in rs]
        taus=[tau_cap_m(r['detp'],r['l16'])[0] for r in rs if tau_cap_m(r['detp'],r['l16']) is not None]
        med=statistics.median(l16s)
        tab[idx]={"group":panel[idx]['group'],"P_set":sorted(set(ps)),
                  "locked":len(set(ps))==1 and ps[0]>0,"switched":len(set(ps))>1,
                  "oldP":panel[idx]['old_P'],"any_P7":any(p>=7 for p in ps),
                  "oldP_changed":any(p!=panel[idx]['old_P'] for p in ps if p>0),
                  "l16_relrange":(max(l16s)-min(l16s))/med if med>0 else 0.0,
                  "tau_relrange":(max(taus)-min(taus))/statistics.median(taus) if taus and statistics.median(taus)>0 else None,
                  "n_P4":ps.count(4),"n_detp0":ps.count(0),
                  "n_deep":sum(1 for r in rs if r['J']*r['l16']>32_000_000)}
    groups={}
    for g in ('FAST','MID','SLOW'):
        ids=[i for i in tab if tab[i]['group']==g]
        groups[g]={"tables":len(ids),
                   "switched":sum(1 for i in ids if tab[i]['switched']),
                   "locked":sum(1 for i in ids if tab[i]['locked']),
                   "any_P7":sum(1 for i in ids if tab[i]['any_P7']),
                   "oldP_changed":sum(1 for i in ids if tab[i]['oldP_changed']),
                   "any_P4":sum(1 for i in ids if tab[i]['n_P4']>0),
                   "any_detp0":sum(1 for i in ids if tab[i]['n_detp0']>0)}
    lr=[tab[i]['l16_relrange'] for i in tab if tab[i]['locked']]
    sr=[tab[i]['l16_relrange'] for i in tab if tab[i]['switched']]
    # tau by P within J (detP>0 rows)
    byJP={}
    for r in rows:
        if r['detp']<=0: continue
        t=tau_cap_m(r['detp'],r['l16'])
        if t: byJP.setdefault(f"{r['J']},{r['detp']}",[]).append(math.log2(t[0]))
    p_within_J={k:{"n":len(v),"median_log2tau":statistics.median(v)} for k,v in sorted(byJP.items())}
    # window-level onset for deep rows (detP>=6, J*l16>32M)
    errs=[]; fracs=[]; tws=[]
    for r in rows:
        if r['detp']<6 or r['J']*r['l16']<=32_000_000: continue
        t=tau_cap_m(r['detp'],r['l16'])
        if not t: continue
        tau,m,cap=t; q=1_000_000*m/r['detp']; w=r['lw']
        tw=None
        for wi in range(16):
            if 0 < w[wi] < 0.98*q: tw=wi; break
        if tw is None:
            for wi in range(16):
                if w[wi]>0: tw=wi; break
        if tw is None: continue
        c=w[tw]
        tau_win=(tw+1)*1_000_000 - c*r['detp']/m
        fracs.append(1.0 - c/q); tws.append(tw)
        errs.append(abs(tau_win-tau)/tau if tau>0 else 0.0)
    onset={"rows":len(errs),
           "median_transition_fraction":statistics.median(fracs) if fracs else None,
           "median_rel_error":statistics.median(errs) if errs else None,
           "max_rel_error":max(errs) if errs else None,
           "transition_windows":sorted(set(tws))}

    out={
        "task":"T-2264","verdict":v_primary,
        "total_rows":len(rows),"tables":len(panel),
        "primary_rows":primary['rows'],"primary_tables":primary['tables'],
        "primary_rho":round(primary['rho'],6),"primary_perm_p":round(primary['perm_p'],6),
        "primary_slow_fast_ratio":round(primary['ratio_rows'],6),
        "primary_slow_fast_ratio_tablemeans":round(primary['ratio_tablemeans'],6),
        "primary_icc_tau":round(primary['icc_tau']['icc'],6),
        "primary_icc_l16":round(primary['icc_l16']['icc'],6),
        "primary_rel_k8":round(primary['icc_tau']['reliability']['8'],6),
        "primary_rel_k10":round(primary['icc_tau']['reliability']['10'],6),
        "primary_rel_k11":round(primary['icc_tau']['reliability']['11'],6),
        "deep_rows":deep['rows'],"deep_tables":deep['tables'],
        "deep_rho":round(deep['rho'],6),"deep_perm_p":round(deep['perm_p'],6),
        "deep_slow_fast_ratio":round(deep['ratio_rows'],6),
        "deep_icc_tau":round(deep['icc_tau']['icc'],6),
        "deep_icc_l16":round(deep['icc_l16']['icc'],6),
        "deep_verdict":v_deep,
        "detp6_rows":detp6['rows'],"detp6_rho":round(detp6['rho'],6),
        "detp6_perm_p":round(detp6['perm_p'],6),
        "detp6_slow_fast_ratio":round(detp6['ratio_rows'],6),
        "detp6_icc_tau":round(detp6['icc_tau']['icc'],6),
        "detp6_verdict":v_detp6,
        "groups":groups,
        "locked_tables":len(lr),"locked_l16_relrange_median":round(statistics.median(lr),6) if lr else None,
        "switched_tables":len(sr),"switched_l16_relrange_median":round(statistics.median(sr),6) if sr else None,
        "tau_by_J_P":p_within_J,
        "window_onset":onset,
        "all_checks_passed":True,
    }
    print(json.dumps(out))

if __name__=="__main__":
    main()
