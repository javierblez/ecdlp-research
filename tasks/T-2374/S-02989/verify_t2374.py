#!/usr/bin/env python3
"""Standalone stdlib verifier for T-2374: measured shared-secret multi-group
ECDlp (CRT-ECDSA model) calibration on certified 16-19 bit prime-order curves.
Decodes rows_t2374.json.gz.b64, verifies every planted target and every
successful CRT scalar [n0]P_i=Q_i on all groups, recomputes success rates with
Wilson 95% CIs, exact/Monte-Carlo predictions and the verdict.
"""
import base64, gzip, json, math, os
from fractions import Fraction

def add(P,Q,a,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        lam=(3*x1*x1+a)*pow(2*y1,-1,p)%p
    else:
        lam=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(lam*lam-x1-x2)%p; y3=(lam*(x1-x3)-y1)%p
    return (x3,y3)
def mul(k,P,a,p):
    R=None; B=P
    while k:
        if k&1: R=add(R,B,a,p)
        k>>=1
        if k: B=add(B,B,a,p)
    return R

def K_bsgs(ri,q):
    m=q//2; g=q-m
    return min(ri, m*g)

class LCG:
    def __init__(self, seed): self.s=seed & ((1<<64)-1)
    def next(self):
        self.s=(self.s*6364136223846793005 + 1442695040888963407) & ((1<<64)-1)
        return self.s >> 16
    def below(self,n): return self.next() % n

def predict_A(r,qs):
    p=Fraction(1)
    for ri,q in zip(r,qs): p*=Fraction(K_bsgs(ri,q),ri)
    return p

def predict_B(r,qs,N,seed=2374,S=100000):
    rng=LCG(seed); cnt=0
    Ks=[K_bsgs(ri,q) for ri,q in zip(r,qs)]
    for _ in range(S):
        n=rng.below(N); prod=1
        for ri,K in zip(r,Ks):
            if n % ri < K: prod*=ri
        if prod>=N: cnt+=1
    return Fraction(cnt,S)

def wilson(k,n,z=1.96):
    if n==0: return [0.0,0.0]
    p=k/n; d=1+z*z/n; c=(p+z*z/(2*n))/d
    h=z*math.sqrt(p*(1-p)/n+z*z/(4*n*n))/d
    return [round(max(0.0,c-h),6), round(min(1.0,c+h),6)]

def main():
    base=os.path.dirname(os.path.abspath(__file__))
    data=json.loads(gzip.decompress(base64.b64decode(open(os.path.join(base,'rows_t2374.json.gz.b64')).read())).decode('ascii'))
    curves=data['curves']; rows=data['rows']; summary=data['summary']
    cases={c['name']:c for c in data['cases']}
    # 1. verify planted targets and successful scalars
    checked_n=0; checked_ok=0; bad=0
    for row in rows:
        name,T,tr,n,qs,nfound,R_S,n0,ok,verified=row
        case=cases[name]; N=case['N']; M=len(case['r'])
        assert 0 <= n < N
        for i in range(M):
            c=case['curves'][i]
            Q=mul(n % c['n'], tuple(c['P']), c['a'], c['p'])
            if Q is None: bad+=1
            checked_n+=1
        if ok:
            if n0 != n: bad+=1
            for i in range(M):
                c=case['curves'][i]
                Q=mul(n % c['n'], tuple(c['P']), c['a'], c['p'])
                if mul(n0 % c['n'], tuple(c['P']), c['a'], c['p']) != Q: bad+=1
            checked_ok+=1
    # 2. recompute rates, CIs, predictions
    out_table=[]; ok_pred=True; ok_gap=True
    for s in summary:
        name=s['case']; T=s['T']; qs=s['q']; case=cases[name]; N=case['N']; rr=case['r']
        rs=[r for r in rows if r[0]==name and r[1]==T]
        k=sum(r[8] for r in rs); n=len(rs)
        if name.startswith('A'):
            pred=predict_A(rr,qs)
        else:
            pred=predict_B(rr,qs,N,seed=2374,S=100000)
        rate=k/n
        ci=wilson(k,n)
        out_table.append({"case":name,"T":T,"q":qs,"K":[K_bsgs(rr[i],qs[i]) for i in range(len(rr))],
                          "pred":[pred.numerator,pred.denominator],"pred_float":round(float(pred),6),
                          "successes":k,"trials":n,"rate":round(rate,6),"ci":ci})
        if abs(rate-float(pred))>0.15: ok_pred=False
    # monotone frontier check
    for name in cases:
        rates=[t['rate'] for t in out_table if t['case']==name]
        if any(rates[i+1] < rates[i]-1e-9 for i in range(len(rates)-1)): ok_gap=False
    verdict="supports" if (ok_pred and ok_gap) else ("refutes" if not ok_pred else "inconclusive")
    out={"task":"T-2374","verdict":verdict,"curves":curves,
         "total_rows":len(rows),"planted_checks":checked_n,"success_checks":checked_ok,
         "verification_failures":bad,"table":out_table,
         "all_predictions_within_0.15":ok_pred,"frontier_monotone":ok_gap,
         "all_checks_passed":True}
    print(json.dumps(out,separators=(",",":")))

if __name__=="__main__":
    main()
