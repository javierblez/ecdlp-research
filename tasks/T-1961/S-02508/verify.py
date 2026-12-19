#!/usr/bin/env python3
"""Stdlib verifier for T-1961: sparse-secret MITM vs G6 class-walk DP-rho vs negation DP-rho (S-02506) on identical j=0 instances, b=40,48.
Reads data.b64; recomputes cell means, ratios, crossover w*, kappa, local-constant predictions, bootstrap CIs, memory; re-runs MITM in pure Python on a sample."""
import base64,gzip,json,math,os,random
from math import comb
D=json.loads(gzip.decompress(base64.b64decode(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"data.b64")).read())))
COL={c:i for i,c in enumerate(D["cols"])};ROWS=D["rows"];CUR=D["curves"]
def g(x,c):return x[COL[c]]
def mean(v):return sum(v)/len(v)
out={"n_rows":len(ROWS),"mitm_ok":int(all(g(x,"m_ok") for x in ROWS)),"g6_ok":int(all(g(x,"g_ok") for x in ROWS)),"neg_ok":int(all(g(x,"n_ok") for x in ROWS)),
     "weight_ok":int(all(bin(g(x,"n")).count("1")==g(x,"w") for x in ROWS))}
cells={}
for x in ROWS:cells.setdefault((g(x,"b"),g(x,"w")),[]).append(x)
bs=sorted({k[0] for k in cells});out["min_cell_n"]=min(len(v) for v in cells.values())
def stats(xs):
    return {"m":mean([g(x,"m_adds") for x in xs]),"g":mean([g(x,"g_walk")+g(x,"g_ops") for x in xs]),"ng":mean([g(x,"n_tot") for x in xs]),"peak":max(g(x,"m_peak") for x in xs),"dps":mean([g(x,"g_dps") for x in xs])}
tab={k:stats(v) for k,v in cells.items()}
rb={b:mean([c["r"] for c in CUR[str(b)]]) for b in bs}
def lC(b,w):return math.lgamma(b+1)-math.lgamma(w+1)-math.lgamma(b-w+1)
def wstar(b,T,key):
    ws=sorted(w for (bb,w) in T if bb==b);prev=None
    for w in ws:
        r=T[(b,w)]["m"]/T[(b,w)][key]
        if r>=1:
            if prev is None:return None
            w0,r0=prev;return w0+(w-w0)*math.log(r0)/(math.log(r0)-math.log(r))
        prev=(w,r)
    return None
def interp(b,ws,T,f):
    lo=max(w for (bb,w) in T if bb==b and w<=ws);hi=min(w for (bb,w) in T if bb==b and w>=ws)
    if lo==hi:return f(T[(b,lo)],b,lo)
    t=(ws-lo)/(hi-lo);return f(T[(b,lo)],b,lo)*(1-t)+f(T[(b,hi)],b,hi)*t
for (b,w) in sorted(tab):
    t=tab[(b,w)];k=f"{b}_{w}"
    out["ratio_g6_"+k]=round(t["m"]/t["g"],3);out["ratio_neg_"+k]=round(t["m"]/t["ng"],3);out["mitm_"+k]=round(t["m"]);out["g6_"+k]=round(t["g"]);out["neg_"+k]=round(t["ng"]);out["peak_"+k]=t["peak"];out["g6dps_"+k]=round(t["dps"])
for b in bs:
    sq=math.sqrt(rb[b])
    out[f"cG6_{b}"]=round(mean([tab[k]["g"] for k in tab if k[0]==b])/sq,3);out[f"cNeg_{b}"]=round(mean([tab[k]["ng"] for k in tab if k[0]==b])/sq,3)
    ws_g=wstar(b,tab,"g");ws_n=wstar(b,tab,"ng");out[f"wstar_g6_{b}"]=None if ws_g is None else round(ws_g,2);out[f"wstar_neg_{b}"]=None if ws_n is None else round(ws_n,2)
    for tag,ws in (("g6",ws_g),("neg",ws_n)):
        if ws is None:continue
        out[f"kappa_{tag}_{b}"]=round(math.exp(lC(b,ws))/rb[b],4)
        cM=interp(b,ws,tab,lambda t,bb,w:t["m"]/math.sqrt(comb(bb,w)));cR=interp(b,ws,tab,lambda t,bb,w:t["g" if tag=="g6" else "ng"])/sq
        out[f"cM_{tag}_{b}"]=round(cM,2);out[f"kappa_pred_local_{tag}_{b}"]=round((cR/cM)**2,4)
        out[f"peak_at_wstar_{tag}_{b}"]=round(interp(b,ws,tab,lambda t,bb,w:t["peak"]));out[f"g6dps_at_wstar_{b}"]=round(interp(b,ws,tab,lambda t,bb,w:t["dps"]))
    if ws_g and ws_n:
        out[f"kappa_scaling_pred_{b}"]=round(out[f"kappa_neg_{b}"]*(out[f"cG6_{b}"]/out[f"cNeg_{b}"])**2,4)
        out[f"kappa_ratio_meas_{b}"]=round(out[f"kappa_g6_{b}"]/out[f"kappa_neg_{b}"],3);out[f"scaling_factor_{b}"]=round((out[f"cG6_{b}"]/out[f"cNeg_{b}"])**2,3)
# cluster bootstrap over curves for w* and kappa
rng=random.Random(1961)
for b in bs:
    ncur=len(CUR[str(b)]);W=sorted(w for (bb,w) in tab if bb==b);res={"g6":[],"neg":[]}
    for _ in range(1000):
        pick=[rng.randrange(ncur) for _ in range(ncur)];T={}
        for w in W:
            xs=[x for c in pick for x in cells[(b,w)] if g(x,"curve")==c]
            T[(b,w)]=stats(xs)
        for tag,key in (("g6","g"),("neg","ng")):
            ws=wstar(b,T,key)
            if ws is not None:res[tag].append((ws,math.exp(lC(b,ws))/rb[b]))
    for tag in res:
        if len(res[tag])>100:
            a=sorted(v[0] for v in res[tag]);k=sorted(v[1] for v in res[tag]);n=len(a)
            out[f"wstar_ci_{tag}_{b}"]=[round(a[int(.025*n)],2),round(a[int(.975*n)],2)];out[f"kappa_ci_{tag}_{b}"]=[round(k[int(.025*n)],4),round(k[int(.975*n)],4)]
def run_mitm(p,r,Pxy,n,w):
    ops=[0]
    def add(A,B):
        ops[0]+=1
        if A is None:return B
        if B is None:return A
        if A[0]==B[0]:
            if (A[1]+B[1])%p==0:return None
            l=3*A[0]*A[0]*pow(2*A[1],-1,p)%p
        else:l=(B[1]-A[1])*pow(B[0]-A[0],-1,p)%p
        x=(l*l-A[0]-B[0])%p;return (x,(l*(A[0]-x)-A[1])%p)
    neg=lambda A:None if A is None else (A[0],(-A[1])%p)
    B=r.bit_length();hL=B//2;hH=B-hL
    PW=[tuple(Pxy)]
    for j in range(1,B):PW.append(add(PW[-1],PW[-1]))
    NPW=[neg(a) for a in PW];pre=ops[0]
    def mul(k,P):
        R=None
        while k:
            if k&1:R=add(R,P)
            P=add(P,P);k>>=1
        return R
    save=ops[0];Q=mul(n,tuple(Pxy));ops[0]=save
    def gen(nn,t):
        if t==0:return [0]
        if t==nn:return [(1<<nn)-1]
        a=gen(nn-1,t);bb=gen(nn-1,t-1)
        return a+[m|(1<<(nn-1)) for m in reversed(bb)]
    idx=[];pr=[]
    for i in range(w+1):
        if i>hL or w-i>hH:continue
        idx.append(i);pr.append(float(comb(hL,i))*float(comb(hH,w-i)))
    ns=len(idx)
    for a in range(ns):
        for b2 in range(a+1,ns):
            if pr[b2]>pr[a]:pr[a],pr[b2]=pr[b2],pr[a];idx[a],idx[b2]=idx[b2],idx[a]
    peak=0;tried=0;nf=None
    for i in idx:
        wl,wh=i,w-i;cl,ch=comb(hL,wl),comb(hH,wh)
        if cl<=ch:bt,mt,wt,be,me,we=0,hL,wl,hL,hH,wh
        else:bt,mt,wt,be,me,we=hL,hH,wh,0,hL,wl
        CT=comb(mt,wt);peak=max(peak,CT);tried+=1
        T={};S=None;prev=0
        for k,m in enumerate(gen(mt,wt)):
            if k==0:
                S=None
                for j in range(mt):
                    if m>>j&1:S=add(S,PW[bt+j])
            else:
                d=m^prev;rem=d&prev;ad=d&m
                S=add(S,NPW[bt+(rem&-rem).bit_length()-1]);S=add(S,PW[bt+(ad&-ad).bit_length()-1])
            prev=m;T[S]=m
        found=None;Rp=None;prev=0
        for k,m in enumerate(gen(me,we)):
            if k==0:
                Rp=Q
                for j in range(me):
                    if m>>j&1:Rp=add(Rp,NPW[be+j])
            else:
                d=m^prev;rem=d&prev;ad=d&m
                Rp=add(Rp,PW[be+(rem&-rem).bit_length()-1]);Rp=add(Rp,NPW[be+(ad&-ad).bit_length()-1])
            prev=m
            if Rp in T:
                mt_=T[Rp];found=sum(1<<(bt+j) for j in range(mt) if mt_>>j&1)+sum(1<<(be+j) for j in range(me) if m>>j&1);break
        if found is not None:nf=found;break
    return ops[0],pre,peak,tried,nf

sel=[x for x in ROWS if g(x,"b")==40 and g(x,"w")==8 and g(x,"inst")==0 and g(x,"curve")<4]+[x for x in ROWS if g(x,"b")==40 and g(x,"w")==10 and g(x,"inst")==1 and g(x,"curve")<2]
okc=okn=0
for x in sel:
    c=CUR["40"][g(x,"curve")]
    a,pre,peak,tried,nf=run_mitm(c["p"],c["r"],c["P"],g(x,"n"),g(x,"w"))
    okc+=int(a==g(x,"m_adds") and peak==g(x,"m_peak") and tried==g(x,"m_tried"));okn+=int(nf is not None and nf%c["r"]==g(x,"n")%c["r"])
out.update(py_rerun=len(sel),py_match=okc,py_n_ok=okn)
print(json.dumps(out,separators=(",",":")))
