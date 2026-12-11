import itertools, json, random
random.seed(613)
def monos(n,d): return [m for m in itertools.product(range(d+1),repeat=n) if sum(m)<=d]
def deg(f): return max(sum(k) for k in f)
def pmul(f,g,p):
    r={}
    for a,c in f.items():
        for b,e in g.items():
            k=(a[0]+b[0],a[1]+b[1]); r[k]=(r.get(k,0)+c*e)%p
    return {k:v for k,v in r.items() if v}
def padd(f,g,p,s=1):
    r=dict(f)
    for k,v in g.items(): r[k]=(r.get(k,0)+s*v)%p
    return {k:v for k,v in r.items() if v}
def const(c,p): return {(0,0):c%p} if c%p else {}
def sc(f,c,p): return {k:v*c%p for k,v in f.items() if v*c%p}
X1={(1,0):1}; X2={(0,1):1}
def s3(a,b,xr,p):
    """S_3(x1,x2,xr) = (x1-x2)^2 xr^2 - 2((x1+x2)(x1x2+a)+2b) xr + (x1x2-a)^2 - 4b(x1+x2)"""
    A=padd(X1,X2,p,-1); t1=pmul(pmul(A,A,p),const(xr*xr,p),p)
    s=padd(X1,X2,p); x12=pmul(X1,X2,p)
    m=padd(pmul(s,padd(x12,const(a,p),p),p),const(2*b,p),p); t2=sc(m,-2*xr,p)
    u=padd(x12,const(-a,p),p); t3=padd(pmul(u,u,p),sc(s,4*b,p),p,-1)
    return padd(padd(t1,t2,p),t3,p)
def fb(B,p):
    r={(0,0):1}
    for f in range(B): r=pmul(r,padd(X1,const(f,p),p,-1),p)
    return r
def rand_poly(d,p): return {m:random.randrange(p) for m in monos(2,d)}
def echelon(gens,d,p):
    """Macaulay matrix at degree d (all monomial multiples of degree <= d); columns ordered by descending degree.
    Returns (rank, fall) with fall[k] = dim( span ∩ polynomials of degree <= k ), k = 0..d."""
    key=lambda m:(-sum(m),m); piv={}
    for g in gens:
        for m in monos(2,d-deg(g)):
            row=pmul(g,{m:1},p)
            while row:
                c=min(row,key=key)
                if c in piv:
                    f=row[c]; pr=piv[c]
                    for k,v in pr.items():
                        nv=(row.get(k,0)-f*v)%p
                        if nv: row[k]=nv
                        else: row.pop(k,None)
                else:
                    inv=pow(row[c],-1,p); piv[c]={k:v*inv%p for k,v in row.items()}; break
    return len(piv),[sum(1 for c in piv if sum(c)<=k) for k in range(d+1)]
def froberg_full(degs,n,N=40):
    """coefficients of prod(1-z^d_i)/(1-z)^n (complete-intersection case: finite, sums to prod d_i)"""
    s=[1]+[0]*N
    for d in degs:
        t=s[:]
        for i in range(N+1-d): t[i+d]-=s[i]
        s=t
    for _ in range(n):
        for i in range(1,N+1): s[i]+=s[i-1]
    return s
PRIMES=[10007,10009,32003,50021,65537]; BS=(2,3,4); TRIALS=3; DMAX=14
rows=[]; allok=True
for p in PRIMES:
  for B in BS:
    for t in range(TRIALS):
        while True:
            a,b=random.randrange(p),random.randrange(p)
            if (4*a**3+27*b*b)%p: break
        xr=random.randrange(p)
        obs=[s3(a,b,xr,p),fb(B,p)]; degs=[deg(f) for f in obs]            # (4, B)
        ctrl=[rand_poly(d,p) for d in degs]
        h=froberg_full(degs,2); bez=sum(h)                                # = 4B for a regular sequence
        res={"p":p,"B":B,"degs":degs,"froberg_dim":bez,"ranks_obs":[],"ranks_ctrl":[],"ranks_pred":[]}
        for d in range(2,7):
            ro,_=echelon(obs,d,p); rc,_=echelon(ctrl,d,p)
            pred=len(monos(2,d))-sum(h[:d+1])
            res["ranks_obs"].append(ro); res["ranks_ctrl"].append(rc); res["ranks_pred"].append(pred)
        ro,fo=echelon(obs,DMAX,p); rc,fc=echelon(ctrl,DMAX,p)
        res["quotient_dim_obs"]=len(monos(2,DMAX))-ro; res["quotient_dim_ctrl"]=len(monos(2,DMAX))-rc
        res["affine_HF_obs"]=[len(monos(2,k))-fo[k] for k in range(DMAX+1)]
        res["affine_HF_ctrl"]=[len(monos(2,k))-fc[k] for k in range(DMAX+1)]
        res["ctrl_matches_froberg"]=bool(res["ranks_ctrl"]==res["ranks_pred"] and res["quotient_dim_ctrl"]==bez)
        res["obs_matches_froberg"]=bool(res["ranks_obs"]==res["ranks_pred"] and res["quotient_dim_obs"]==bez)
        res["hf_plateau_obs"]=res["affine_HF_obs"][6]; res["hf_plateau_ctrl"]=res["affine_HF_ctrl"][8]
        res["obs_dim_is_2B"]=bool(res["hf_plateau_obs"]==2*B and all(v==2*B for v in res["affine_HF_obs"][6:9]))
        res["ctrl_plateau_is_4B"]=bool(res["hf_plateau_ctrl"]==bez and all(v==bez for v in res["affine_HF_ctrl"][8:11]))
        res["first_k_obs_below_ctrl"]=next(k for k in range(DMAX+1) if res["affine_HF_obs"][k]<res["affine_HF_ctrl"][k])
        # first d at which the observed span contains an element of degree < degree of its generating rows (degree fall)
        _,f4=echelon(obs,B+2,p); _,c4=echelon(ctrl,B+2,p)
        res["fall_at_B+2"]=[f4[B+1],c4[B+1]]   # dim of span ∩ P_<=B+1 : obs vs ctrl
        rows.append(res)
n=len(rows)
summary={"systems":n,"ctrl_matches_froberg":sum(r["ctrl_matches_froberg"] for r in rows),"obs_matches_froberg":sum(r["obs_matches_froberg"] for r in rows),
         "obs_dim_is_2B":sum(r["obs_dim_is_2B"] for r in rows),"ctrl_plateau_is_4B":sum(r["ctrl_plateau_is_4B"] for r in rows),
         "first_k_obs_below_ctrl":sorted(set((r["B"],r["first_k_obs_below_ctrl"]) for r in rows)),
         "ranks_d2_6_obs_equal_ctrl":sum(r["ranks_obs"]==r["ranks_ctrl"] for r in rows),
         "fall_obs_gt_ctrl":sum(r["fall_at_B+2"][0]>r["fall_at_B+2"][1] for r in rows)}
ex={B:next(r for r in rows if r["B"]==B) for B in BS}
summary["examples"]={str(B):{k:ex[B][k] for k in ("p","degs","froberg_dim","ranks_obs","ranks_ctrl","ranks_pred","quotient_dim_obs","quotient_dim_ctrl","hf_plateau_obs","hf_plateau_ctrl","affine_HF_obs","affine_HF_ctrl","fall_at_B+2")} for B in BS}
# hypothesis is refuted if: controls match Froberg everywhere, S_3 systems never do, and S_3 quotient dim is 2B everywhere
summary["ok"]=bool(summary["ctrl_matches_froberg"]==n and summary["ctrl_plateau_is_4B"]==n and summary["obs_dim_is_2B"]==n)
top_ok=True
for _ in range(50):
    p=random.choice(PRIMES); a,b,xr=[random.randrange(p) for _ in range(3)]
    top_ok&={k:v for k,v in s3(a,b,xr,p).items() if sum(k)==4}=={(2,2):1}
summary["top_form_is_x1^2x2^2"]=top_ok
summary["ok"]=bool(summary["ok"] and top_ok)
print(json.dumps(summary))
print("ECDLP_RESULT_JSON: "+json.dumps({"ok":summary["ok"],"systems":n,"ranks_obs_match_froberg":summary["obs_matches_froberg"],"ctrl_matches_froberg":summary["ctrl_matches_froberg"],"obs_dim_is_2B":summary["obs_dim_is_2B"]}))
