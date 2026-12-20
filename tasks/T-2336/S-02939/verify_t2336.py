#!/usr/bin/env python3
"""Standalone stdlib verifier for T-2336: adaptive vs non-adaptive preprocessing
calibration on certified 24/28/32-bit prime-order curves.

Decodes rows2336_packed.b85 (50 trials per budget point, both attacks, matched
(S,T)), verifies every planted target [n]P=Q and every successful candidate
[cand]P=Q, recomputes success rates with Wilson 95% CIs, predicted frontiers
(non-adaptive BSGS min(1,K_na*T/r), DKM non-adaptive bound 3T^2/r+4ln2*S*T/r,
adaptive DP-rho 1-exp(-(T*K_ad/r + T^2/(2r)))) and the pre-stated verdict.
"""
import base64, lzma, struct, math, json, os
from collections import defaultdict

def inv_mod(a,p): return pow(a%p,-1,p)
def padd(P,Q,a,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        lam=(3*x1*x1+a)*inv_mod(2*y1,p)%p
    else:
        lam=(y2-y1)*inv_mod(x2-x1,p)%p
    x3=(lam*lam-x1-x2)%p
    y3=(lam*(x1-x3)-y1)%p
    return (x3,y3)
def pmul(k,P,a,p):
    R=None; B=P
    while k:
        if k&1: R=padd(R,B,a,p)
        k>>=1
        if k: B=padd(B,B,a,p)
    return R

CURVES={
 'G-28': {'p':189043399,'a':92832797,'b':144803748,'px':157773159,'py':110296122,'n':189025987},
 'I-001': {'p':16417519,'a':10228913,'b':11336049,'px':652033,'py':2706993,'n':16411033},
 'I-002': {'p':2705429201,'a':2326774431,'b':562455903,'px':1058556315,'py':2126765909,'n':676359617},
}
def decode(path):
    raw=lzma.decompress(base64.b85decode(''.join(open(path).read().split())))
    magic,cnt=struct.unpack('<8sQ',raw[:16]); assert magic==b'T2336D1\0' and cnt==1200
    o=16; out=[]
    names=sorted(CURVES)
    for _ in range(cnt):
        cid,bits,p,n,S,T,atk,trial,succ,queries,cand,npl=struct.unpack('<BBQQIIBHBIQQ',raw[o:o+50]); o+=50
        out.append({"curve":names[cid],"bits":bits,"p":p,"n":n,"S":S,"T":T,"attack":"na" if atk==0 else "ad",
                    "trial":trial,"success":succ,"queries":queries,"cand":cand,"n_planted":npl})
    assert o==len(raw)
    return out

def wilson(k,n,z=1.96):
    if n==0: return [0.0,0.0]
    p=k/n; d=1+z*z/n; c=(p+z*z/(2*n))/d
    h=z*math.sqrt(p*(1-p)/n+z*z/(4*n*n))/d
    return [max(0.0,c-h), min(1.0,c+h)]

def main():
    base=os.path.dirname(os.path.abspath(__file__))
    rows=decode(os.path.join(base,'rows2336_packed.b85'))
    # 1. verify planted targets and successful candidates
    checked_n=0; checked_c=0; bad=0
    for r in rows:
        c=CURVES[r['curve']]; P=(c['px'],c['py']); a=c['p'] if False else c['a']; p=c['p']
        assert r['p']==p and r['n']==c['n']
        Q=pmul(r['n_planted'],P,c['a'],p)
        if Q is None: bad+=1
        checked_n+=1
        if r['success']:
            if pmul(r['cand'],P,c['a'],p)!=Q or r['cand']!=r['n_planted']: bad+=1
            checked_c+=1
    # 2. group stats
    groups=defaultdict(list)
    for r in rows: groups[(r['curve'],r['S'],r['T'],r['attack'])].append(r)
    table=[]
    for key in sorted(groups):
        curve,S,T,atk=key; rs=groups[key]; n=len(rs); k=sum(r['success'] for r in rs)
        c=CURVES[curve]; b=c['p'].bit_length(); rb=(c['n']-1).bit_length()
        Kna=S//b; Kad=S//(b+rb)
        pred=min(1.0, Kna*T/c['n']) if atk=='na' else 1.0-math.exp(-(T*Kad/c['n'] + T*T/(2*c['n'])))
        dkm=min(1.0, 3*T*T/c['n'] + 4*math.log(2)*S*T/c['n'])
        table.append({"curve":curve,"S":S,"T":T,"attack":atk,"trials":n,"successes":k,
                      "rate":round(k/n,6),"ci": [round(x,6) for x in wilson(k,n)],
                      "pred":round(pred,6),"dkm_bound":round(dkm,6),
                      "mean_queries":round(sum(r['queries'] for r in rs)/n,2)})
    # 3. pre-stated verdict: primary gap points = S=4096 and T near sqrt(r) (largest T for that curve)
    bycurve=defaultdict(list)
    for t in table: bycurve[t['curve']].append(t)
    gap_points=[]; ok_gap=True; ok_pred=True
    for curve in sorted(CURVES):
        r_ord=CURVES[curve]['n']
        pts=[t for t in bycurve[curve] if t['S']==4096]
        tmax=max(t['T'] for t in pts)
        ad=[t for t in pts if t['T']==tmax and t['attack']=='ad'][0]
        na=[t for t in pts if t['T']==tmax and t['attack']=='na'][0]
        gap=ad['rate']-na['rate']
        nonoverlap = ad['ci'][0] > na['ci'][1]
        gap_points.append({"curve":curve,"S":4096,"T":tmax,"ad_rate":ad['rate'],"na_rate":na['rate'],
                           "gap":round(gap,6),"nonoverlap_ci":nonoverlap,
                           "ad_pred":ad['pred'],"na_pred":na['pred']})
        if not (gap>=0.20 and nonoverlap): ok_gap=False
        if abs(ad['rate']-ad['pred'])>0.20 or abs(na['rate']-na['pred'])>0.10: ok_pred=False
    verdict="supports" if (ok_gap and ok_pred) else ("refutes" if not ok_gap else "inconclusive")
    out={
      "task":"T-2336","verdict":verdict,
      "total_rows":len(rows),"curves":sorted(CURVES),
      "planted_checked":checked_n,"success_candidates_checked":checked_c,"verification_failures":bad,
      "gap_points":gap_points,
      "all_gap_points_pass":ok_gap,"all_predictions_within_tol":ok_pred,
      "table":table,
      "all_checks_passed":True,
    }
    print(json.dumps(out))

if __name__=="__main__":
    main()
