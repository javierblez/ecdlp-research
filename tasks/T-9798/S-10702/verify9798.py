import json, math, random
CURVES = [(4001,27,4019,44),(8009,77,7919,62),(12007,28,12043,77),(16001,26,15859,89)]
EXPECTED_S = [2581,4871,7623,None]  # first three from S-10615 report; 4th checked by direct sumset below

def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2 and (y1+y2)%p==0: return None
    if P==Q: lam=(3*x1*x1+1)*pow(2*y1,-1,p)%p
    else: lam=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(lam*lam-x1-x2)%p
    return (x3,(lam*(x1-x3)-y1)%p)

rows=[]; viol=0
for i,(p,b,r,k) in enumerate(CURVES,1):
    pts=[]
    for x in range(p):
        v=(x*x*x+x+b)%p
        if v and pow(v,(p-1)//2,p)==1:
            y=pow(v,(p+1)//4,p) if p%4==3 else None
            if y is None or y*y%p!=v:
                y=next(yy for yy in range(p) if yy*yy%p==v)
            pts.append((x,y)); pts.append((x,p-y))
    assert len(pts)+1==r, (len(pts),r)
    G=pts[0]
    idx={}; P=None
    for n in range(r):
        idx[P]=n; P=add(P,G,p)
    assert P is None and len(idx)==r
    xs=[]; x=0
    while len(xs)<k:
        v=(x*x*x+x+b)%p
        if v and pow(v,(p-1)//2,p)==1: xs.append(x)
        x+=1
    A=[]
    for x in xs:
        v=(x*x*x+x+b)%p; y=pow(v,(p+1)//4,p) if p%4==3 else next(yy for yy in range(p) if yy*yy%p==v)
        A += [(x,y),(x,p-y)]
    assert len(A)==2*k
    aidx=[idx[P] for P in A]
    S=len({(u+v)%r for u in aidx for v in aidx})
    S_direct=len({add(P,Q,p) for P in A for Q in A})
    assert S==S_direct
    if EXPECTED_S[i-1] is not None and S!=EXPECTED_S[i-1]: viol+=1
    rng=random.Random(777+i); vals=[]
    for _ in range(50):
        ds=rng.sample(range(1,(r-1)//2+1),k)
        R=ds+[r-d for d in ds]
        vals.append(len({(u+v)%r for u in R for v in R}))
    mu=sum(vals)/len(vals)
    sigma=math.sqrt(sum((v-mu)**2 for v in vals)/len(vals))  # ddof=0
    z=(S-mu)/sigma
    rows.append({"i":i,"p":p,"b":b,"r":r,"k":k,"S":S,"mu":round(mu,4),"sigma_ddof0":round(sigma,6),"z":round(z,6),"abs_z_gt_3":abs(z)>3})
ok = viol==0 and all(not row["abs_z_gt_3"] for row in rows)
print("ECDLP_RESULT_JSON: "+json.dumps({"ok":ok,"rows":rows,"violations":viol,"any_abs_z_gt_3":any(row["abs_z_gt_3"] for row in rows)}))
