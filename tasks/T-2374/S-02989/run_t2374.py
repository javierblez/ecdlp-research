#!/usr/bin/env python3
"""T-2374 measurement: shared-secret multi-group ECDLP (CRT-ECDSA model) on
certified 16-19 bit prime-order curves. BSGS per group with allocation q_i,
CRT combination across successful groups; 50 trials per budget point.
"""
import json, math, base64, gzip, os
from fractions import Fraction

def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n == p: return True
        if n % p == 0: return False
    d = n-1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x == 1 or x == n-1: continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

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
def neg(P,p): return None if P is None else (P[0], (-P[1])%p)
def mul(k,P,a,p):
    R=None; B=P
    while k:
        if k&1: R=add(R,B,a,p)
        k>>=1
        if k: B=add(B,B,a,p)
    return R

def bsgs(curve, Q, q):
    p,a,b = curve["p"],curve["a"],curve["b"]; r=curve["n"]; P=tuple(curve["P"])
    m=q//2; g=q-m
    if Q is None: return 0
    if m==0: return None
    table={}
    X=None
    for j in range(m):
        if X is not None: table.setdefault(X[0], j)
        X=add(X,P,a,p)
    step=mul(m,P,a,p); negstep=neg(step,p)
    R=Q
    for k in range(g):
        if R is None:
            if mul((k*m) % r, P, a, p) == Q: return (k*m) % r
            break
        j=table.get(R[0])
        if j is not None:
            for cand in ((k*m+j)%r, (k*m-j)%r):
                if mul(cand,P,a,p)==Q: return cand
        R=add(R,negstep,a,p)
    return None

def crt(residues, moduli):
    R=0; M=1
    for rv, q in zip(residues, moduli):
        t=((rv-R)%q)*pow(M,-1,q)%q
        R+=M*t; M*=q
    return R%M, M

def K_bsgs(ri,q):
    m=q//2; g=q-m
    return min(ri, m*g)

def grid_allocs(M,T,step):
    out=[]
    def rec(i,rem,cur):
        if i==M-1:
            if rem % step == 0: out.append(tuple(cur+[rem]))
            return
        for q in range(0,rem+1,step): rec(i+1,rem-q,cur+[q])
    rec(0,T,[]); return out

class LCG:
    def __init__(self, seed): self.s=seed & ((1<<64)-1)
    def next(self):
        self.s=(self.s*6364136223846793005 + 1442695040888963407) & ((1<<64)-1)
        return self.s >> 16
    def below(self,n): return self.next() % n

def predict_A(r, qs):
    p=Fraction(1)
    for ri,q in zip(r,qs): p*=Fraction(K_bsgs(ri,q), ri)
    return p

def predict_B(r, qs, N, seed=2374, S=100000):
    rng=LCG(seed); cnt=0
    Ks=[K_bsgs(ri,q) for ri,q in zip(r,qs)]
    for _ in range(S):
        n=rng.below(N); prod=1
        for ri,K in zip(r,Ks):
            if n % ri < K: prod*=ri
        if prod>=N: cnt+=1
    return Fraction(cnt, S)

def main():
    cs=json.load(open("curves_t2374.json"))
    r=[c["n"] for c in cs]
    cases=[
      {"name":"A_M3_Nprod","curves":cs[:3],"r":r[:3],"N":math.prod(r[:3]),"budgets":[1000,1200,1400,1600,1800],"step":20},
      {"name":"B_M4_N2p48","curves":cs,"r":r,"N":1<<48,"budgets":[1000,1200,1400,1600,1800],"step":40},
    ]
    rows=[]; summary=[]
    for ci,case in enumerate(cases):
        M=len(case["r"]); N=case["N"]; rr=case["r"]
        for T in case["budgets"]:
            cands=grid_allocs(M,T,case["step"])
            if case["name"].startswith("A"):
                cands.sort(key=lambda qs: predict_A(rr,qs), reverse=True)
                qs=cands[0]; pred=predict_A(rr,qs)
            else:
                def approx(qs):
                    p=[K_bsgs(rr[i],qs[i])/rr[i] for i in range(M)]
                    tot=0.0
                    for mask in range(1<<M):
                        prod=1
                        for i in range(M):
                            if mask>>i&1: prod*=rr[i]
                        if prod>=N:
                            term=1.0
                            for i in range(M): term*= p[i] if (mask>>i&1) else (1-p[i])
                            tot+=term
                    return tot
                cands.sort(key=approx, reverse=True)
                best=None
                for qs0 in cands[:10]:
                    pr=predict_B(rr,qs0,N,seed=2374, S=20000)
                    if best is None or pr>best[0]: best=(pr,qs0)
                pred,qs=best
                pred=predict_B(rr,qs,N,seed=2374,S=100000)
            succ=0; trials=50
            rng=LCG(0x2374_0000 + ci*1000 + T)
            for tr in range(trials):
                n=rng.below(N)
                residues=[]; moduli=[]; found=[]
                for i in range(M):
                    c=case["curves"][i]
                    Q=mul(n % c["n"], tuple(c["P"]), c["a"], c["p"])
                    res=bsgs(c, Q, qs[i])
                    if res is not None:
                        residues.append(res); moduli.append(c["n"]); found.append(i)
                R_S=1
                for m in moduli: R_S*=m
                n0=None; ok=0; verified=0
                if R_S>=N:
                    n0,_=crt(residues,moduli)
                    if n0==n:
                        ok=1
                        # verify [n0]P_i = Q_i on ALL groups
                        allok=True
                        for i in range(M):
                            c=case["curves"][i]
                            Q=mul(n % c["n"], tuple(c["P"]), c["a"], c["p"])
                            if mul(n0 % c["n"], tuple(c["P"]), c["a"], c["p"]) != Q: allok=False
                        verified=1 if allok else 0
                        if not allok: ok=0
                succ+=ok
                rows.append([case["name"], T, tr, n, qs, len(found), R_S, -1 if n0 is None else n0, ok, verified])
            summary.append({"case":case["name"],"T":T,"q":list(qs),"K":[K_bsgs(rr[i],qs[i]) for i in range(M)],
                            "pred":[pred.numerator,pred.denominator],"pred_float":round(float(pred),6),
                            "successes":succ,"trials":trials,"rate":round(succ/trials,6)})
            print(case["name"],"T",T,"q",qs,"pred",round(float(pred),4),"measured",succ,"/",trials, flush=True)
    raw=json.dumps({"task":"T-2374","curves":cs,"cases":cases,"rows":rows,"summary":summary},separators=(",",":")).encode()
    b64=base64.b64encode(gzip.compress(raw,9)).decode()
    open("rows_t2374.json.gz.b64","w").write(b64)
    print("rows b64 bytes",len(b64))

if __name__=="__main__":
    main()
