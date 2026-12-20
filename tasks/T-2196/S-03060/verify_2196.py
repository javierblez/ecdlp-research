#!/usr/bin/env python3
"""Stdlib verifier for T-2196 activity-gated detector census.
Packed rows: rows2196.lzma.b85, magic T2196M01, 1200 rows spec-major
salt-inner (start0/salt219/salt220), each lag2_8m u32, lag2_16m u32,
detP u8. Classes: prod=J*lag2_16m; clean<=3.2e6, mild<=32e6, deep>32e6.
Recomputes checkpoint checks, confusions, precisions, FP breakdowns and
the pre-stated verdict. Prints one compact JSON object."""
import base64, collections, csv, json, lzma, os, struct
HERE=os.path.dirname(os.path.abspath(__file__))
JS=[8,16,32,64]; SALTS=['start0','salt219','salt220']
def cls_of(p): return 'clean' if p<=3_200_000 else ('mild' if p<=32_000_000 else 'deep')
def conf(rs,thr,gate):
    tp=sum(1 for x in rs if x['cls']=='deep' and x['det']>=thr and (not gate or x['l16']>x['l8']))
    fp=sum(1 for x in rs if x['cls']!='deep' and x['det']>=thr and (not gate or x['l16']>x['l8']))
    deep=sum(1 for x in rs if x['cls']=='deep'); non=len(rs)-deep
    return [tp,deep-tp,fp,non-fp]
def met(c):
    return {'conf':c,'recall':round(c[0]/(c[0]+c[1]),4) if c[0]+c[1] else None,
            'precision':round(c[0]/(c[0]+c[2]),4) if c[0]+c[2] else None,
            'nondeep_fp_rate':round(c[2]/(c[2]+c[3]),4) if c[2]+c[3] else None}
def stats(rs):
    out={'n':len(rs),'clean':sum(x['cls']=='clean' for x in rs),
         'mild':sum(x['cls']=='mild' for x in rs),'deep':sum(x['cls']=='deep' for x in rs)}
    for thr in (5,6,7):
        out[f'ungated_ge{thr}']=met(conf(rs,thr,False))
        out[f'gated_ge{thr}']=met(conf(rs,thr,True))
    fps=[x for x in rs if x['cls']!='deep' and x['det']>=6 and x['l16']>x['l8']]
    out['gate_fp_breakdown']={'class':dict(collections.Counter(x['cls'] for x in fps)),
        'detp':{str(k):v for k,v in sorted(collections.Counter(x['det'] for x in fps).items())},
        'dead':sum(x['l16']==x['l8'] for x in fps),'active':sum(x['l16']>x['l8'] for x in fps)}
    return out
def main():
    ck=list(csv.DictReader(open(os.path.join(HERE,'t2037_s0_checkpoints.csv'))))
    rawc=lzma.decompress(base64.b85decode(open(os.path.join(HERE,'rows_checkpoints_2196.lzma.b85'),'rb').read()))
    magic,n=struct.unpack_from('<8sQ',rawc,0); assert magic==b'T2196MC1' and n==118
    ckrows={}
    for i in range(118):
        v=struct.unpack_from('<IQQQQQQ',rawc,16+i*52); ckrows[v[0]]=v[1:]
    checks=mism=0
    for c in ck:
        v=ckrows[int(c['idx'])]
        for j,f in enumerate(['lag2_200k','esc_200k','lag2_4m','esc_4m','lag2_16m','esc_16m']):
            checks+=1; mism += int(c[f])!=v[j]
    specs=list(csv.DictReader(open(os.path.join(HERE,'specs2196.tsv'))))
    assert len(specs)==400
    assert collections.Counter(int(r['J']) for r in specs)=={J:100 for J in JS}
    assert sorted(set(int(r['table']) for r in specs))==list(range(2240,2640))
    raw=lzma.decompress(base64.b85decode(open(os.path.join(HERE,'rows2196.lzma.b85'),'rb').read()))
    magic,nr=struct.unpack_from('<8sQ',raw,0); assert magic==b'T2196M01' and nr==1200
    rows=[]
    for i in range(1200):
        l8,l16,det=struct.unpack_from('<IIB',raw,16+i*9)
        sp=specs[i//3]; J=int(sp['J']); prod=J*l16
        rows.append({'J':J,'curve':int(sp['curve']),'salt':SALTS[i%3],'l8':l8,'l16':l16,
                     'det':det,'prod':prod,'cls':cls_of(prod)})
    byJ={str(J):stats([x for x in rows if x['J']==J]) for J in JS}
    strata={f"{J}_{s}":stats([x for x in rows if x['J']==J and x['salt']==s]) for J in JS for s in SALTS}
    pool=stats(rows); pool16=stats([x for x in rows if x['J']>=16])
    deep=[x for x in rows if x['cls']=='deep']
    gate_fp=[x for x in rows if x['cls']!='deep' and x['det']>=6 and x['l16']>x['l8']]
    ungated_fp=[x for x in rows if x['cls']!='deep' and x['det']>=6]
    dead_fp=[x for x in ungated_fp if x['l16']==x['l8']]
    active_fp=[x for x in ungated_fp if x['l16']>x['l8']]
    def hist(xs): return {str(k):v for k,v in sorted(collections.Counter(x['det'] for x in xs).items())}
    support=(all(byJ[str(J)]['gated_ge6']['recall']==1.0 for J in JS)
        and pool16['gated_ge6']['precision']>=0.95 and pool['gated_ge6']['precision']>=0.85
        and byJ['8']['gated_ge6']['precision']>=0.38
        and all(x['cls']=='mild' and x['l16']>x['l8'] for x in gate_fp))
    refute_reasons=[]
    if any(x['l16']<=x['l8'] for x in deep): refute_reasons.append('deep_dead_or_inactive')
    if pool16['gated_ge6']['precision']<0.90: refute_reasons.append('Jge16_precision_lt90')
    if byJ['8']['gated_ge6']['precision']<0.34: refute_reasons.append('J8_precision_lt34')
    if any(x['l16']==x['l8'] for x in gate_fp): refute_reasons.append('dead_gate_fp')
    verdict='supports' if support else ('refutes' if refute_reasons else 'inconclusive')
    out={'ok':True,'task':'T-2196','verdict':verdict,'checkpoint_checks':checks,
      'checkpoint_mismatches':mism,'rows':len(rows),
      'byJ':{str(J):{'classes':[byJ[str(J)]['clean'],byJ[str(J)]['mild'],byJ[str(J)]['deep']],
        'ungated6':byJ[str(J)]['ungated_ge6'],'gated6':byJ[str(J)]['gated_ge6'],
        'gate_fp':byJ[str(J)]['gate_fp_breakdown']} for J in JS},
      'strata_gated6':{k:{'deep':v['deep'],'conf':v['gated_ge6']['conf'],
        'precision':v['gated_ge6']['precision'],'recall':v['gated_ge6']['recall']} for k,v in strata.items()},
      'pooled':{'classes':[pool['clean'],pool['mild'],pool['deep']],
        'ungated6':pool['ungated_ge6'],'gated6':pool['gated_ge6']},
      'pooled_Jge16':{'classes':[pool16['clean'],pool16['mild'],pool16['deep']],
        'ungated6':pool16['ungated_ge6'],'gated6':pool16['gated_ge6']},
      'thresholds':{f'ge{thr}':{'ungated':pool[f'ungated_ge{thr}'],'gated':pool[f'gated_ge{thr}']} for thr in (5,6,7)},
      'deep_dead_or_inactive':sum(x['l16']<=x['l8'] for x in deep),
      'ungated_fp_dead':len(dead_fp),'ungated_fp_active':len(active_fp),
      'fp_period_hist_dead':hist(dead_fp),'fp_period_hist_active':hist(active_fp),
      'gate_fp_class':dict(collections.Counter(x['cls'] for x in gate_fp)),
      'support':support,'refute_reasons':refute_reasons}
    print(json.dumps(out,separators=(',',':'),sort_keys=True))
if __name__=='__main__': main()
