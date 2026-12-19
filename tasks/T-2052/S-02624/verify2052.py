# T-2052 stdlib verifier: certifies 15 curves, decodes rows2052.b85, checks
# every recovered scalar [k]P=Q, recomputes cell metrics, end-game exponents
# alpha/gamma with curve-cluster bootstrap CIs, pairwise bit-size differences,
# and paired capmult=1 vs 4 deltas with CIs.
import base64, json, math, os, random, zlib
HERE = os.path.dirname(os.path.abspath(__file__))
B_BOOT = 1000
SEED = 20261219
BITS = (24, 32, 36)
DBS = (6, 8, 10, 12)
WS = (1, 4, 16, 64)
PAIR_DBS = (6, 8)
PAIR_WS = (1, 4, 16)

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d=n-1; s=0
    while d % 2 == 0: d//=2; s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a % n == 0: continue
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True

def ec_add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2 and (y1+y2)%p==0: return None
    lam=(3*x1*x1)*pow((2*y1)%p,p-2,p)%p if P==Q else (y2-y1)*pow((x2-x1)%p,p-2,p)%p
    x3=(lam*lam-x1-x2)%p
    return (x3,(lam*(x1-x3)-y1)%p)
def ec_mul(k,P,p):
    R=None; B=P
    while k:
        if k&1: R=ec_add(R,B,p)
        B=ec_add(B,B,p); k>>=1
    return R

def jdbl(P,p):
    if P is None: return None
    X,Y,Z=P
    if Y==0: return None
    A=X*X%p; B=Y*Y%p; C=B*B%p
    D=(2*(((X+B)*(X+B)-A-C)%p))%p
    E=3*A%p; F=E*E%p
    X3=(F-2*D)%p
    Y3=(E*(D-X3)-8*C)%p
    Z3=2*Y*Z%p
    return (X3,Y3,Z3)
def jadd(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    X1,Y1,Z1=P; X2,Y2,Z2=Q
    Z1Z1=Z1*Z1%p; Z2Z2=Z2*Z2%p
    U1=X1*Z2Z2%p; U2=X2*Z1Z1%p
    S1=Y1*Z2%p*Z2Z2%p; S2=Y2*Z1%p*Z1Z1%p
    if U1==U2:
        if S1!=S2: return None
        return jdbl(P,p)
    H=(U2-U1)%p; R=(S2-S1)%p
    H2=H*H%p; H3=H2*H%p; U1H2=U1*H2%p
    X3=(R*R-H3-2*U1H2)%p
    Y3=(R*(U1H2-X3)-S1*H3)%p
    Z3=H*Z1%p*Z2%p
    return (X3,Y3,Z3)
def jmul(k,Px,Py,p):
    R=None; Q=(Px%p,Py%p,1)
    while k:
        if k&1: R=jadd(R,Q,p)
        Q=jdbl(Q,p); k>>=1
    return R
def jeq(P,Q,p):
    if P is None or Q is None: return P is None and Q is None
    X1,Y1,Z1=P; X2,Y2,Z2=Q
    return (X1*Z2*Z2 - X2*Z1*Z1)%p==0 and (Y1*Z2*Z2*Z2 - Y2*Z1*Z1*Z1)%p==0

def sm64(x):
    MASK=(1<<64)-1
    x=(x+0x9e3779b97f4a7c15)&MASK
    z=x
    z=((z^(z>>30))*0xbf58476d1ce4e5b9)&MASK
    z=((z^(z>>27))*0x94d049bb133111eb)&MASK
    return z^(z>>31)

def read_varint(buf,pos):
    v=0; sh=0
    while True:
        b=buf[pos]; pos+=1
        v |= (b&0x7f)<<sh
        if b<0x80: return v,pos
        sh+=7

def unzz(u): return (u>>1) if (u&1)==0 else -((u+1)>>1)

def main():
    curves=json.load(open(os.path.join(HERE,"curves2052.json"),encoding="ascii"))["curves"]
    cert={}
    for b in BITS:
        assert len(curves[str(b)])==5
        for ci,c in enumerate(curves[str(b)]):
            p,r=c["p"],c["r"]
            assert p.bit_length()==b and p==(1<<b)-c["c"] and is_prime(p) and is_prime(r)
            assert p%3==1 and p+1-r==c["t"] and abs(c["t"])<=2*math.isqrt(p)+1
            assert 2*r>p+1+2*math.isqrt(p)
            beta,lam=c["beta"]%p,c["lam"]%r
            assert pow(beta,3,p)==1 and beta!=1 and (beta*beta+beta+1)%p==0
            assert pow(lam,3,r)==1 and lam!=1 and (lam*lam+lam+1)%r==0
            P=tuple(c["P"]); assert (P[1]*P[1]-P[0]**3-c["b"])%p==0
            assert ec_mul(r,P,p) is None and ec_mul(lam,P,p)==((beta*P[0])%p,P[1])
            cert[(b,ci)]=c

    # decode packed rows
    txt=open(os.path.join(HERE,"rows2052.b85"),encoding="ascii").read().splitlines()
    meta=json.loads(txt[0][6:])
    enc="".join(x.strip() for x in txt[1:])
    raw=zlib.decompress(base64.b85decode(enc.encode("ascii")))
    cell_meta=[tuple(x) for x in meta["cells"]]
    assert len(cell_meta)==66
    pos=0; rows=[]
    scalar_ok=0; zero_delta=0
    for ci,(bits,db,w,cm) in enumerate(cell_meta):
        for si in range(400):
            delta,pos=read_varint(raw,pos)
            entries,pos=read_varint(raw,pos)
            pd,pos=read_varint(raw,pos); peak=entries+unzz(pd)
            adds,pos=read_varint(raw,pos)
            rd,pos=read_varint(raw,pos); rounds=(adds+w-1)//w+unzz(rd)
            capr,pos=read_varint(raw,pos); useless,pos=read_varint(raw,pos)
            ok=raw[pos]; pos+=1
            curve=si%5
            c=cert[(bits,curve)]; r=c["r"]; p=c["p"]
            ks=(2052*1000003+bits*7919+curve*131071+db*1013+w*131+si*7919)&((1<<64)-1)
            kt=1+sm64(ks)%(r-1)
            kout=(kt+delta)%r
            assert ok==1 and adds>0 and rounds>0 and entries>0 and peak>=entries and capr>=0
            if delta==0: zero_delta+=1
            # every recovered scalar checked [kout]P = Q where Q = [kt]P
            Px,Py=c["P"]
            A=jmul(kout,Px,Py,p); B=jmul(kt,Px,Py,p)
            assert jeq(A,B,p), (bits,curve,si,delta)
            scalar_ok+=1
            rows.append({"cell":ci,"bits":bits,"curve":curve,"db":db,"w":w,"capmult":cm,"si":si,
                         "entries":entries,"peak":peak,"adds":adds,"rounds":rounds,"cap_restarts":capr,
                         "useless":useless,"kout":kout})
    assert pos==len(raw) and len(rows)==26400 and scalar_ok==26400 and zero_delta==meta["zero_delta"]
    print("CERT curves=15 rows=%d scalars_point_checked=%d zero_delta=%d" % (len(rows),scalar_ok,zero_delta))

    # organize per cell and curve
    bycell={i:[] for i in range(66)}
    for r in rows: bycell[r["cell"]].append(r)
    # baseline per curve
    baseD={}; baseD_w={}
    for b in BITS:
        for ci in range(5):
            r=cert[(b,ci)]["r"]
            baseD[(b,ci)]=math.sqrt(math.pi*r/2.0)
    def cell_stats(ci, subset_curves=None):
        data=bycell[ci]; bits,db,w,cm=cell_meta[ci]
        if subset_curves is not None:
            data=[r for r in data if r["curve"] in subset_curves]
        n=len(data)
        def mean(k): return sum(r[k] for r in data)/n
        # X and D relative to curve baseline; each entry uses its own curve baseline
        X=sum(r["adds"]-baseD[(bits,r["curve"])] for r in data)/n
        D=sum(r["rounds"]-baseD[(bits,r["curve"])]/w for r in data)/n
        return {"bits":bits,"db":db,"w":w,"capmult":cm,"n":n,
                "mean_entries":mean("entries"),"mean_peak":mean("peak"),"mean_adds":mean("adds"),
                "mean_rounds":mean("rounds"),"mean_cap_restarts":mean("cap_restarts"),
                "mean_useless":mean("useless"),"X":X,"D":D}
    cells=[cell_stats(i) for i in range(66)]
    for c in cells:
        if c["capmult"]==4:
            print("CELL4 bits=%d DB=%d w=%d entries=%.2f peak=%.2f adds=%.1f rounds=%.1f cap_restarts=%.2f useless=%.2f X=%.1f D=%.1f" % (
                c["bits"],c["db"],c["w"],c["mean_entries"],c["mean_peak"],c["mean_adds"],c["mean_rounds"],
                c["mean_cap_restarts"],c["mean_useless"],c["X"],c["D"]))

    # OLS fit helpers: primary X = c * 2^DB * w^alpha  => y=log2(X/2^DB) = log2 c + alpha log2 w
    def ols(xs,ys):
        n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
        den=sum((x-mx)**2 for x in xs)
        slope=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/den if den>0 else 0.0
        inter=my-slope*mx
        res=[y-(inter+slope*x) for x,y in zip(xs,ys)]
        return slope,inter,res
    cell_map={(cm[0],cm[1],cm[2],cm[3]):i for i,cm in enumerate(cell_meta)}
    fits={}
    for b in BITS:
        xs=[]; ys=[]; ys_free_db=[]; xs_blend=[]
        for db in DBS:
            for w in WS:
                c=cells[cell_map[(b,db,w,4)]]
                assert c["X"]>0
                xs.append(math.log2(w)); ys.append(math.log2(c["X"]/(1<<db)))
                xs_blend.append(math.log2(w*(1<<db))); ys_free_db.append(math.log2(c["X"]))
        alpha,inter,res=ols(xs,ys)
        # free multiple regression log2 X = c0 + beta*db + alpha2*log2 w
        # solve normal equations 3x3 via Gaussian
        Xrows=[[1.0,float(db),math.log2(w)] for db in DBS for w in WS]
        yv=[math.log2(cells[cell_map[(b,db,w,4)]]["X"]) for db in DBS for w in WS]
        p=3; A=[[sum(x[i]*x[j] for x in Xrows) for j in range(p)]+[sum(x[i]*y for x,y in zip(Xrows,yv))] for i in range(p)]
        for i in range(p):
            piv=max(range(i,p),key=lambda k:abs(A[k][i])); A[i],A[piv]=A[piv],A[i]
            for k in range(i+1,p):
                f=A[k][i]/A[i][i]
                for j in range(i,p+1): A[k][j]-=f*A[i][j]
        beta=[0.0]*p
        for i in reversed(range(p)):
            beta[i]=(A[i][p]-sum(A[i][j]*beta[j] for j in range(i+1,p)))/A[i][i]
        alpha_free=beta[2]; db_exp=beta[1]
        blend_slope,_,_=ols(xs_blend,ys_free_db)
        fits[b]={"alpha":alpha,"gamma":alpha-1,"intercept":inter,"res":res,"alpha_free":alpha_free,"db_exp":db_exp,"blend_slope":blend_slope}
        print("FIT bits=%d alpha=%.4f gamma=%.4f intercept=%.4f residuals=%s free_alpha=%.4f db_exp=%.4f blend_slope=%.4f" % (
            b,alpha,alpha-1,inter,[round(x,4) for x in res],alpha_free,db_exp,blend_slope))

    # curve-cluster bootstrap: resample 5 curves per bits across all cells; refit alpha; pairwise differences
    rng=random.Random(SEED)
    alpha_boot={b:[] for b in BITS}
    diff_boot={(a,b):[] for a,b in ((24,32),(24,36),(32,36))}
    for _ in range(B_BOOT):
        alphas={}
        for b in BITS:
            picks=[rng.randrange(5) for _ in range(5)]
            xs=[]; ys=[]
            for db in DBS:
                for w in WS:
                    ci=cell_map[(b,db,w,4)]
                    data=bycell[ci]
                    vals=[]
                    for pi in picks:
                        cv=[r for r in data if r["curve"]==pi]
                        base=baseD[(b,pi)]
                        vals.extend(r["adds"]-base for r in cv)
                    X=sum(vals)/len(vals)
                    xs.append(math.log2(w)); ys.append(math.log2(X/(1<<db)))
            a,_,_=ols(xs,ys)
            alphas[b]=a; alpha_boot[b].append(a)
        for a,b in diff_boot: diff_boot[(a,b)].append(alphas[a]-alphas[b])
    alpha_ci={}; diff_ci={}
    for b in BITS:
        v=sorted(alpha_boot[b]); alpha_ci[b]=[v[int(0.025*len(v))],v[int(0.975*len(v))]]
        print("ALPHA_CI bits=%d alpha=%.4f gamma=%.4f gamma_CI=[%.4f,%.4f] excludes_minus1=%s in_0_1=%s" % (
            b,fits[b]["alpha"],fits[b]["gamma"],alpha_ci[b][0]-1,alpha_ci[b][1]-1,
            alpha_ci[b][0]>0 or alpha_ci[b][1]<0, 0<fits[b]["alpha"]<1))
    for a,b in ((24,32),(24,36),(32,36)):
        v=sorted(diff_boot[(a,b)]); ci=[v[int(0.025*len(v))],v[int(0.975*len(v))]]
        diff_ci[(a,b)]=ci
        print("ALPHA_DIFF %d-%d = %.4f CI=[%.4f,%.4f]" % (a,b,fits[a]["alpha"]-fits[b]["alpha"],ci[0],ci[1]))

    # paired capmult=1 vs 4
    pair_res={}
    verify_cap_ok=True
    for b in BITS:
        for db in PAIR_DBS:
            for w in PAIR_WS:
                i4=cell_map[(b,db,w,4)]; i1=cell_map[(b,db,w,1)]
                c4=cells[i4]; c1=cells[i1]
                # per row pairing by (curve,si)
                map4={(r["curve"],r["si"]):r for r in bycell[i4]}
                map1={(r["curve"],r["si"]):r for r in bycell[i1]}
                pairs=[(map1[k],map4[k]) for k in sorted(map4) if k in map1]
                assert len(pairs)==400
                def deltastat(key, subset=None):
                    ps=pairs if subset is None else [(a,b_) for a,b_ in pairs if a["curve"] in subset]
                    return sum(a[key]-b_[key] for a,b_ in ps)/len(ps)
                def boot_delta(key):
                    vals=[]
                    for _ in range(B_BOOT):
                        picks=[rng.randrange(5) for _ in range(5)]
                        # expand picks with multiplicity
                        s=0.0; n=0
                        for pi in picks:
                            for a,b_ in pairs:
                                if a["curve"]==pi:
                                    s+=a[key]-b_[key]; n+=1
                        vals.append(s/n)
                    vals.sort(); return [vals[int(0.025*len(vals))],vals[int(0.975*len(vals))]]
                de=deltastat("entries"); ci_de=boot_delta("entries")
                da=deltastat("adds"); ci_da=boot_delta("adds")
                dr=deltastat("rounds"); ci_dr=boot_delta("rounds")
                rk=f"{b}_{db}_{w}"
                pair_res[rk]={"cap1_entries":c1["mean_entries"],"cap4_entries":c4["mean_entries"],
                              "delta_entries":de,"ci_delta_entries":ci_de,
                              "cap1_adds":c1["mean_adds"],"cap4_adds":c4["mean_adds"],"delta_adds":da,"ci_delta_adds":ci_da,
                              "cap1_rounds":c1["mean_rounds"],"cap4_rounds":c4["mean_rounds"],"delta_rounds":dr,"ci_delta_rounds":ci_dr,
                              "cap1_restarts":c1["mean_cap_restarts"],"cap4_restarts":c4["mean_cap_restarts"],
                              "cap1_useless":c1["mean_useless"],"cap4_useless":c4["mean_useless"]}
                binds=(c1["mean_cap_restarts"]>0 or c4["mean_cap_restarts"]>0)
                if binds and de<0: verify_cap_ok=False
                print("CAPPAIR bits=%d DB=%d w=%d entries1=%.2f entries4=%.2f dE=%.2f CI=[%.2f,%.2f] dAdds=%.1f CI=[%.1f,%.1f] dRounds=%.2f restarts1=%.2f restarts4=%.2f binds=%s" % (
                    b,db,w,c1["mean_entries"],c4["mean_entries"],de,ci_de[0],ci_de[1],da,ci_da[0],ci_da[1],dr,c1["mean_cap_restarts"],c4["mean_cap_restarts"],binds))
    gamma_excl_minus1={b:not (alpha_ci[b][0]<=0<=alpha_ci[b][1]) for b in BITS}
    alpha_in_0_1={b:0<fits[b]["alpha"]<1 for b in BITS}
    out={
        "ok":True,"task":"T-2052","curves":15,"rows":26400,"scalars_point_checked":26400,"zero_delta":zero_delta,
        "fits":{str(b):{"alpha":round(fits[b]["alpha"],4),"gamma":round(fits[b]["gamma"],4),
                        "alpha_ci":[round(alpha_ci[b][0],4),round(alpha_ci[b][1],4)],
                        "alpha_free_db":round(fits[b]["alpha_free"],4),"db_exp":round(fits[b]["db_exp"],4),
                        "blend_slope":round(fits[b]["blend_slope"],4)} for b in BITS},
        "alpha_diffs":{"%d_%d"%(a,b):round(fits[a]["alpha"]-fits[b]["alpha"],4) for a,b in ((24,32),(24,36),(32,36))},
        "alpha_diff_ci":{"%d_%d"%(a,b):[round(x,4) for x in diff_ci[(a,b)]] for a,b in ((24,32),(24,36),(32,36))},
        "gamma_ci_excludes_minus1":{str(b):gamma_excl_minus1[b] for b in BITS},
        "alpha_in_0_1":{str(b):alpha_in_0_1[b] for b in BITS},
        "cap_mult1_never_lowers_entries_when_binding":verify_cap_ok,
        "cap_pairs":{k:{"delta_entries":round(v["delta_entries"],2),"ci_delta_entries":[round(x,2) for x in v["ci_delta_entries"]],
                        "delta_adds":round(v["delta_adds"],1),"delta_rounds":round(v["delta_rounds"],2),
                        "cap1_restarts":round(v["cap1_restarts"],2),"cap4_restarts":round(v["cap4_restarts"],2)} for k,v in pair_res.items()},
    }
    print(json.dumps(out,separators=(",",":")))

if __name__=="__main__":
    main()
