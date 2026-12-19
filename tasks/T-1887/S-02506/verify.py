#!/usr/bin/env python3
"""Stdlib verifier for T-1887: balanced MITM for weight-w secrets vs DP-rho on identical instances (sizes 24/32/40/48 bits).
Reads data.b64; (1) recomputes per-cell means, crossover w*, C(b,w)/r constants and memory; (2) re-runs the exact MITM
(same split order, same revolving-door Gray code, every group addition counted) in pure Python on a sample of instances and checks
that the engine's addition counts, table sizes and recovered n agree exactly. One flat JSON line."""
import base64,gzip,json,math,os
from math import comb
D=json.loads(gzip.decompress(base64.b64decode(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"data.b64")).read())))
COL={c:i for i,c in enumerate(D["cols"])};ROWS=D["rows"];CUR=D["curves"]
def g(x,c):return x[COL[c]]
out={}
out["n_rows"]=len(ROWS)
out["mitm_all_ok"]=int(all(g(x,"m_ok")==1 for x in ROWS));out["rho_all_ok"]=int(all(g(x,"r_ok")==1 for x in ROWS))
out["weight_ok"]=int(all(bin(g(x,"n")).count("1")==g(x,"w") and 0<g(x,"n")<CUR[str(g(x,"b"))][g(x,"curve")]["r"] for x in ROWS))
cells={}
for x in ROWS:cells.setdefault((g(x,"b"),g(x,"w")),[]).append(x)
def mean(v):return sum(v)/len(v)
bs=sorted({k[0] for k in cells})
tab={}
for (b,w),xs in sorted(cells.items()):
    t={"n":len(xs),"mitm":mean([g(x,"m_adds") for x in xs]),"full":mean([g(x,"m_full") for x in xs]),"rho":mean([g(x,"r_walk")+g(x,"r_ops") for x in xs]),
       "rho_walk":mean([g(x,"r_walk") for x in xs]),"peak":max(g(x,"m_peak") for x in xs),"known":mean([g(x,"m_true")+g(x,"m_pre") for x in xs]),
       "tried":mean([g(x,"m_tried") for x in xs]),"splits":g(xs[0],"m_splits")}
    t["ratio"]=t["mitm"]/t["rho"];t["ratio_full"]=t["full"]/t["rho"];t["gap"]=t["mitm"]/t["known"]
    # exact full-cost formula check
    hL=b//2;hH=b-hL
    F=g(xs[0],"m_pre");cnt=0
    tab[(b,w)]=t
for b in bs:
    for w in sorted(w for (bb,w) in tab if bb==b):
        t=tab[(b,w)];k=f"{b}_{w}"
        out["mitm_"+k]=round(t["mitm"]);out["rho_"+k]=round(t["rho"]);out["ratio_"+k]=round(t["ratio"],3);out["full_"+k]=round(t["full"]);out["peak_"+k]=t["peak"]
        out["known_"+k]=round(t["known"]);out["gap_"+k]=round(t["gap"],3);out["tried_"+k]=round(t["tried"],2)
# crossover: first even w where mean MITM >= mean rho; interpolate in log(ratio) vs w
def cross(b,key):
    ws=sorted(w for (bb,w) in tab if bb==b);prev=None
    for w in ws:
        r=tab[(b,w)][key]
        if r>=1:
            if prev is None:return float(w),w
            w0,r0=prev;lw=math.log(r0)/(math.log(r0)-math.log(r)) if r0!=r else 0
            return w0+(w-w0)*lw,w
        prev=(w,r)
    return None,None
for b in bs:
    r=CUR[str(b)][0]["r"]
    for key,tag in (("ratio","found"),("ratio_full","full")):
        ws,wint=cross(b,key)
        out[f"wstar_{tag}_{b}"]=None if ws is None else round(ws,2)
        out[f"wstar_int_{tag}_{b}"]=wint
        if ws is not None:
            # C(b,w) at fractional w by log-linear interpolation of lgamma
            lb=lambda ww:math.lgamma(b+1)-math.lgamma(ww+1)-math.lgamma(b-ww+1)
            rr=mean([CUR[str(b)][c]["r"] for c in range(8)])
            out[f"kappa_{tag}_{b}"]=round(math.exp(lb(ws))/rr,4)
    # constants: mitm / sqrt(C(b,w)) per w, and full / formula
for b in bs:
    r=mean([CUR[str(b)][c]["r"] for c in range(8)])
    for w in (6,12):
        if (b,w) in tab:out[f"c_sqrtC_{b}_{w}"]=round(tab[(b,w)]["full"]/math.sqrt(comb(b,w)),3)
    out[f"rho_over_sqrt_r_{b}"]=round(tab[(b,2)]["rho"]/math.sqrt(r),3)
    out[f"rho_walk_over_sqrt_r_{b}"]=round(tab[(b,2)]["rho_walk"]/math.sqrt(r),3)
# predicted vs measured kappa from local constants: MITM ~ cM*sqrt(C(b,w)), rho ~ cR*sqrt(r)  =>  C(b,w*) = (cR/cM)^2 r
def interp(b,ws,f):
    lo=max(w for (bb,w) in tab if bb==b and w<=ws);hi=min(w for (bb,w) in tab if bb==b and w>=ws)
    if lo==hi:return f(b,lo)
    t=(ws-lo)/(hi-lo);return f(b,lo)*(1-t)+f(b,hi)*t
for b in bs:
    ws=out.get(f"wstar_found_{b}")
    if ws is None:continue
    rr=mean([CUR[str(b)][c]["r"] for c in range(8)])
    cM=interp(b,ws,lambda bb,w:tab[(bb,w)]["mitm"]/math.sqrt(comb(bb,w)));cR=interp(b,ws,lambda bb,w:tab[(bb,w)]["rho"])/math.sqrt(rr)
    out[f"cM_at_wstar_{b}"]=round(cM,2);out[f"cR_{b}"]=round(cR,3);out[f"kappa_pred_{b}"]=round((cR/cM)**2,4)
    out[f"peak_at_wstar_{b}"]=round(interp(b,ws,lambda bb,w:tab[(bb,w)]["peak"]))
for b in bs:
    xs=[x for x in ROWS if g(x,"b")==b]
    out[f"rho_dp_entries_{b}"]=round(mean([g(x,"r_dps") for x in xs]));out[f"rho_aborts_{b}"]=round(mean([g(x,"r_aborts") for x in xs]),2);out[f"rho_J_{b}"]=g(xs[0],"r_J");out[f"rho_db_{b}"]=g(xs[0],"r_db")
out["alias_solves"]=sum(1 for x in ROWS if g(x,"m_exact")==0)
out["m_over_sqrtC_max"]=round(max(tab[k]["mitm"]/math.sqrt(comb(*k)) for k in tab),2);out["m_over_sqrtC_min"]=round(min(tab[k]["mitm"]/math.sqrt(comb(*k)) for k in tab if k[1]>=8),2)
out["full_over_4S_ok"]=int(all(abs(tab[(b,w)]["full"]/(4*sum(comb((b+1)//2,i) for i in range(w+1)))-1)<0.12 for (b,w) in tab))
# ---------- independent Python MITM re-run ----------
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
sel=[x for x in ROWS if (g(x,"b")==24 and g(x,"w")<=10 and g(x,"inst")<2 and g(x,"curve")<3) or (g(x,"b")==32 and g(x,"w")<=8 and g(x,"inst")==0 and g(x,"curve")<3)]
okc=0;okp=0;oks=0;okn=0
for x in sel:
    c=CUR[str(g(x,"b"))][g(x,"curve")]
    a,pre,peak,tried,nf=run_mitm(c["p"],c["r"],c["P"],g(x,"n"),g(x,"w"))
    okc+=int(a==g(x,"m_adds"));okp+=int(peak==g(x,"m_peak"));oks+=int(tried==g(x,"m_tried"));okn+=int(nf==g(x,"n"))
out.update(py_rerun=len(sel),py_adds_match=okc,py_peak_match=okp,py_splits_match=oks,py_n_match=okn)
print(json.dumps(out,separators=(",",":")))
