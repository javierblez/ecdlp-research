#!/usr/bin/env python3
"""T-1967 verifier (pure stdlib). Re-certifies 80 CM curves, re-simulates a sample of shipped walks
bit-exactly, recomputes all statistics from the embedded rows, prints one flat JSON line."""
import json,gzip,base64,math,random,os,sys,time
M64=(1<<64)-1
here=os.path.dirname(os.path.abspath(__file__))
D=json.loads(gzip.decompress(base64.b64decode(open(os.path.join(here,"data.b64")).read())))
CS=D["curves"];ROWS=D["rows"]
# ---------- number theory ----------
def is_prime(n):
    if n<2:return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0:return n==q
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in(1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True
def add(P,Q,p,a):
    if P is None:return Q
    if Q is None:return P
    if P[0]==Q[0]:
        if (P[1]+Q[1])%p==0:return None
        l=(3*P[0]*P[0]+a)*pow(2*P[1],-1,p)%p
    else:l=(Q[1]-P[1])*pow(Q[0]-P[0],-1,p)%p
    x=(l*l-P[0]-Q[0])%p;return (x,(l*(P[0]-x)-P[1])%p)
def mul(k,P,p,a):
    R=None
    while k:
        if k&1:R=add(R,P,p,a)
        P=add(P,P,p,a);k>>=1
    return R
def certify(c):
    p,a,b,r,h,N,t=c["p"],c["a"],c["b"],c["r"],c["h"],c["N"],c["trace"]
    if not(is_prime(p) and is_prime(r) and N==h*r and N==p+1-t):return False
    P=tuple(c["P"])
    if (P[1]*P[1]-P[0]**3-a*P[0]-b)%p:return False
    if mul(r,P,p,a) is not None or P is None:return False
    if abs(t)>=2*math.isqrt(p)+2:return False
    if c["kind"]==1728:
        if b!=0:return False
        u,v=c["cert"]["u"],c["cert"]["v"]
        if u*u+v*v!=p or abs(t) not in(2*u,2*v):return False
        i=c["i"]
        if (i*i+1)%p:return False
        lam=c["lam"]
        if (lam*lam+1)%r:return False
        # phi(x,y)=(-x,i y) must act as [lam] on P (or its inverse-consistent partner)
        Q=((-P[0])%p,i*P[1]%p)
        return Q in (mul(lam,P,p,a),mul(r-lam,P,p,a)) and (Q==mul(lam,P,p,a))
    else:
        if a!=0:return False
        tt,v=c["cert"]["t"],c["cert"]["v"]
        if tt*tt+3*v*v!=4*p:return False
        if t not in {tt,-tt,(tt+3*v)//2,-(tt+3*v)//2,(tt-3*v)//2,-(tt-3*v)//2}:return False
        be=c["beta"]
        if (be*be+be+1)%p or be==1:return False
        lam=c["lam"]
        if (lam*lam+lam+1)%r:return False
        return (be*P[0]%p,P[1])==mul(lam,P,p,a)
cert_ok=0;cert_n=0
for k,L in CS.items():
    for c in L:
        cert_n+=1;cert_ok+=bool(certify(c))
# ---------- re-simulation ----------
def mix(x):
    z=(x+0x9E3779B97F4A7C15)&M64
    z=((z^(z>>30))*0xBF58476D1CE4E5B9)&M64
    z=((z^(z>>27))*0x94D049BB133111EB)&M64
    return z^(z>>31)
def canon(A,p,aux,x,y):
    if A==2:
        return min((x,y),(x,(-y)%p))
    if A==3:
        x1=aux*x%p;x2=aux*x1%p
        return min((x,y),(x1,y),(x2,y))
    nx=(-x)%p;ny=(-y)%p;iy=aux*y%p;niy=(-iy)%p
    return min((x,y),(x,ny),(nx,iy),(nx,niy))
def walk(A,c,aux,J,jseed,seed,capm):
    p,a,r=c["p"],c["a"],c["r"];P=tuple(c["P"])
    Ms=[mul(mix(jseed+1+k)%(r-1)+1,P,p,a) for k in range(J)]
    cap=capm*A*J
    X=mul(mix(seed^0x5DEECE66D)%(r-1)+1,P,p,a);X=canon(A,p,aux,*X)
    seen={};step=0
    while True:
        if X in seen:
            mu=seen[X];return (0,mu,step-mu,step)
        seen[X]=step
        if step>=cap:return (1,0,0,step)
        idx=mix((X[0]*0x9E3779B97F4A7C15+X[1])&M64)%J
        Y=add(X,Ms[idx],p,a)
        if Y is None:return (2,0,0,step)
        X=canon(A,p,aux,*Y);step+=1
def curve_of(A,bits,ci):
    c=CS[("1728" if A==4 else "0")+f"_{bits}"][ci]
    aux={2:0,3:c.get("beta"),4:c.get("i")}[A]
    return c,aux
# ---------- statistics ----------
cells={}
for row in ROWS:
    A,bits,J,ci,seed,st,mu,per,step=row
    cells.setdefault((A,bits,J),{}).setdefault(ci,[]).append((st,mu,per,step,A))
def hazard(rows):
    # class-walk events: period-2 return (A=2,4) or period-3 return (A=3); long cycles are random collisions
    ev=sum(1 for r in rows if r[0]==0 and r[2]==(3 if r[4]==3 else 2));ex=sum(r[3] for r in rows)
    return ev/ex if ex else float("nan")
def ratio(A,J,curves):
    rows=[r for ci in curves for r in cells_cur[ci]]
    h=hazard(rows)
    return h*A*J if A!=3 else h*J*J/(2/9)
rng=random.Random(20261219)
out={"n_rows":len(ROWS),"curves_certified":cert_ok,"curves_total":cert_n}
def pct(v,q):
    v=sorted(v);return v[min(len(v)-1,int(q*len(v)))]
res={}
for key in sorted(cells):
    A,bits,J=key;cur=cells[key]
    global_cells=cur
    ids=sorted(cur)
    def stat(sample):
        rows=[r for ci in sample for r in cur[ci]]
        h=hazard(rows)
        return h*A*J if A!=3 else h*J*J/(2/9)
    pt=stat(ids)
    bs=[stat([rng.choice(ids) for _ in ids]) for _ in range(400)]
    lo,hi=pct(bs,.025),pct(bs,.975)
    n=sum(len(v) for v in cur.values())
    cens=sum(1 for v in cur.values() for r in v if r[0]!=0)
    res[key]=(pt,lo,hi,n,cens)
    out[f"A{A}_b{bits}_J{J}_ratio"]=round(pt,3)
    out[f"A{A}_b{bits}_J{J}_lo"]=round(lo,3);out[f"A{A}_b{bits}_J{J}_hi"]=round(hi,3)
    out[f"A{A}_b{bits}_J{J}_cens"]=cens
    out[f"A{A}_b{bits}_J{J}_long"]=sum(1 for v in cur.values() for r in v if r[0]==0 and r[2]!=(3 if A==3 else 2))
for A in (2,3,4):
    ks=[k for k in res if k[0]==A]
    out[f"A{A}_cells_ratio_min"]=round(min(res[k][0] for k in ks),3)
    out[f"A{A}_cells_ratio_max"]=round(max(res[k][0] for k in ks),3)
    out[f"A{A}_cells_in_ci"]=sum(1 for k in ks if res[k][1]<=1<=res[k][2])
    out[f"A{A}_cells_total"]=len(ks)
    out[f"A{A}_censored"]=sum(res[k][4] for k in ks)
# c_A = hazard*J ; ratios to c_2 at matching (bits,J)
def cA_sample(A,bits,J,sample):
    cur=cells[(A,bits,J)]
    rows=[r for ci in sample for r in cur[ci]];return hazard(rows)*J
for A,pred in ((3,2/3),(4,1/2)):
    for bits in (40,44):
        for J in (64,128,256,512):
            ids=list(range(20))
            pt=cA_sample(A,bits,J,ids)/cA_sample(2,bits,J,ids)
            bs=[]
            for _ in range(400):
                s1=[rng.choice(ids) for _ in ids];s2=[rng.choice(ids) for _ in ids]
                bs.append(cA_sample(A,bits,J,s1)/cA_sample(2,bits,J,s2))
            out[f"c{A}_over_c2_b{bits}_J{J}"]=round(pt,4)
            out[f"c{A}_over_c2_b{bits}_J{J}_lo"]=round(pct(bs,.025),4);out[f"c{A}_over_c2_b{bits}_J{J}_hi"]=round(pct(bs,.975),4)
    # pooled over J for A=4 (J-independent prediction)
for A,pred in ((4,0.5),):
    vals=[out[f"c4_over_c2_b{b}_J{J}"] for b in (40,44) for J in (64,128,256,512)]
    out["c4_over_c2_mean"]=round(sum(vals)/len(vals),4)
    out["c4_over_c2_in_ci_cells"]=sum(1 for b in (40,44) for J in (64,128,256,512) if out[f"c4_over_c2_b{b}_J{J}_lo"]<=0.5<=out[f"c4_over_c2_b{b}_J{J}_hi"])
out["c3_over_c2_max_cell"]=max(out[f"c3_over_c2_b{b}_J{J}"] for b in (40,44) for J in (64,128,256,512))
out["c3_over_c2_pred_excluded_cells"]=sum(1 for b in (40,44) for J in (64,128,256,512) if out[f"c3_over_c2_b{b}_J{J}_hi"]<2/3)
# period histograms
for A in (2,3,4):
    H={}
    for k,cur in cells.items():
        if k[0]!=A:continue
        for v in cur.values():
            for r in v:
                if r[0]==0:H[r[2]]=H.get(r[2],0)+1
    out[f"A{A}_period_hist"]=" ".join(f"{p}:{n}" for p,n in sorted(H.items())[:8])
    out[f"A{A}_period_modal"]=max(H,key=H.get)
# KS vs Exp (A=2,4: rate 1/(A J); A=3: 2/(9 J^2)) with Monte-Carlo null
def ks(u):
    u=sorted(u);n=len(u)
    return max(max((i+1)/n-x,x-i/n) for i,x in enumerate(u))
for A in (2,3,4):
    u=[]
    for k,cur in cells.items():
        if k[0]!=A:continue
        J=k[2]
        if A==3 and J>128:continue
        h=1/(A*J) if A!=3 else 2/(9*J*J);cap=(100*A*J) if A!=3 else 30*J*J
        F=1-math.exp(-h*cap)
        for v in cur.values():
            for r in v:
                if r[0]==0:u.append((1-math.exp(-h*r[3]))/F)
    d=ks(u);n=len(u)
    null=[ks([rng.random() for _ in range(n)]) for _ in range(200)]
    out[f"A{A}_ks_n"]=n;out[f"A{A}_ks_D"]=round(d,4);out[f"A{A}_ks_null95"]=round(pct(null,.95),4)
    out[f"A{A}_ks_p"]=round((1+sum(1 for x in null if x>=d))/201,3)
# re-simulation of a deterministic sample of shipped rows
sample=[]
for A in (2,3,4):
    for bits in (40,44):
        ok=[r for r in ROWS if r[0]==A and r[1]==bits and r[2]==64]
        ok=[r for r in ok if r[8]<(6000 if A!=3 else 40000)]
        ok.sort(key=lambda r:(r[3],r[4]))
        sample+=ok[::max(1,len(ok)//5)][:5]
sim_ok=0
for A,bits,J,ci,seed,st,mu,per,step in sample:
    c,aux=curve_of(A,bits,ci)
    capm=100 if A!=3 or J<0 else 10*J
    jseed=A*10**9+bits*10**6+ci*1000+J
    got=walk(A,c,aux,J,jseed,seed,100 if A!=3 else 10*J)
    sim_ok+=(got==(st,mu,per,step)) 
out["resim_n"]=len(sample);out["resim_exact"]=sim_ok
print(json.dumps(out,separators=(",",":")))
