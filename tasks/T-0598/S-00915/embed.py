import json, math, random, statistics, sys
from itertools import product
random.seed(598)
def is_prime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d,s=n-1,0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def factor(n):
    fs={}
    def rec(n):
        if n==1: return
        if is_prime(n): fs[n]=fs.get(n,0)+1; return
        for q in (2,3,5,7,11,13):
            if n%q==0: fs[q]=fs.get(q,0)+1; rec(n//q); return
        while True:
            c=random.randrange(1,n); x=y=random.randrange(n); d=1
            while d==1:
                x=(x*x+c)%n; y=(y*y+c)%n; y=(y*y+c)%n; d=math.gcd(abs(x-y),n)
            if d!=n: rec(d); rec(n//d); return
    rec(n); return fs
def mult_order(a,n,fac_nm1):
    o=n-1
    for q in fac_nm1:
        while o%q==0 and pow(a,o//q,n)==1: o//=q
    return o
def phi(n,fac):
    r=n
    for q in fac: r=r//q*(q-1)
    return r
# ---- curves y^2=x^3+ax+b over F_p
def sqrt_mod(n,p):
    n%=p
    if n==0: return 0
    if pow(n,(p-1)//2,p)!=1: return None
    if p%4==3: return pow(n,(p+1)//4,p)
    q,s=p-1,0
    while q%2==0: q//=2; s+=1
    z=next(t for t in range(2,p) if pow(t,(p-1)//2,p)==p-1)
    c,r,t,m=pow(z,q,p),pow(n,(q+1)//2,p),pow(n,q,p),s
    while t!=1:
        i,tt=0,t
        while tt!=1: tt=tt*tt%p; i+=1
        bb=pow(c,1<<(m-i-1),p); r=r*bb%p; c=bb*bb%p; t=t*c%p; m=i
    return r
def eadd(P,Q,a,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        l=(3*x1*x1+a)*pow(2*y1,-1,p)%p
    else: l=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(l*l-x1-x2)%p; return (x3,(l*(x1-x3)-y1)%p)
def smul(k,P,a,p):
    R=None
    while k:
        if k&1: R=eadd(R,P,a,p)
        P=eadd(P,P,a,p); k>>=1
    return R
def rpoint(a,b,p):
    while True:
        x=random.randrange(p); y=sqrt_mod(x**3+a*x+b,p)
        if y is not None: return (x,y)
def cands(P,a,p):
    w=2*math.isqrt(p)+3; L=p+1-w; U=p+1+w; m=math.isqrt(U-L)+1
    baby={}; T=None
    for j in range(m+1):
        if j==0: baby[None]=0
        else:
            T=eadd(T,P,a,p) if j>1 else P
            if T is None: break          # point of tiny order: candidates are then resolved by intersecting several points
            baby[T]=j; baby[(T[0],(-T[1])%p)]=-j
    G=smul(2*m+1,P,a,p); S=smul(L+m,P,a,p); out=[]
    i=0
    while L+m+i*(2*m+1)-m<=U:
        if S in baby:
            out.append(L+m+i*(2*m+1)-baby[S])
        S=eadd(S,G,a,p); i+=1
    return [n for n in out if L<=n<=U]
def count_points(a,b,p):
    c=None
    for _ in range(6):
        P=rpoint(a,b,p); cs=set(cands(P,a,p)); c=cs if c is None else c&cs
        if len(c)==1: return next(iter(c))
    return None
# ---- division polynomials over F_p
def trim(f):
    while f and f[-1]==0: f.pop()
    return f
def padd(f,g,p):
    n=max(len(f),len(g)); return trim([((f[i] if i<len(f) else 0)+(g[i] if i<len(g) else 0))%p for i in range(n)])
def psub(f,g,p):
    n=max(len(f),len(g)); return trim([((f[i] if i<len(f) else 0)-(g[i] if i<len(g) else 0))%p for i in range(n)])
def pmul(f,g,p):
    if not f or not g: return []
    r=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        if x:
            for j,y in enumerate(g): r[i+j]=(r[i+j]+x*y)%p
    return trim(r)
def pdivmod(f,g,p):
    f=list(f); q=[0]*max(len(f)-len(g)+1,1); inv=pow(g[-1],-1,p)
    while len(f)>=len(g) and f:
        c=f[-1]*inv%p; d=len(f)-len(g); q[d]=c
        for i,y in enumerate(g): f[d+i]=(f[d+i]-c*y)%p
        trim(f)
    return trim(q),f
def pmod(f,g,p): return pdivmod(f,g,p)[1]
def pgcd(f,g,p):
    while g: f,g=g,pmod(f,g,p)
    if f:
        inv=pow(f[-1],-1,p); f=[x*inv%p for x in f]
    return f
def ppowmod(base,e,mod,p):
    r=[1]; base=pmod(base,mod,p)
    while e:
        if e&1: r=pmod(pmul(r,base,p),mod,p)
        base=pmod(pmul(base,base,p),mod,p); e>>=1
    return r
def divpolys(a,b,p,lmax):
    f=[b%p,a%p,0,1]; f2=pmul(f,f,p)
    F={0:[],1:[1],2:[2],3:[(-a*a)%p,12*b%p,6*a%p,0,3],
       4:[(4*(-8*b*b-a**3))%p,4*(-4*a*b)%p,4*(-5*a*a)%p,4*20*b%p,4*5*a%p,0,4]}
    def mulc(*fs):
        r=[1]
        for g in fs: r=pmul(r,g,p)
        return r
    for n in range(5,lmax+1):
        m=(n-1)//2 if n%2==1 else None
        if n%2==1:
            A=mulc(F[m+2],F[m],F[m],F[m]); B=mulc(F[m-1],F[m+1],F[m+1],F[m+1])
            if m%2==0: A=pmul(A,f2,p)
            else: B=pmul(B,f2,p)
            F[n]=psub(A,B,p)
        else:
            m=n//2
            # psi_{2m} = psi_m (psi_{m+2} psi_{m-1}^2 - psi_{m-2} psi_{m+1}^2) / (2y); in F-form (y factored out)
            A=mulc(F[m+2],F[m-1],F[m-1]); B=mulc(F[m-2],F[m+1],F[m+1])
            if m%2==0: A=pmul(A,f2,p) if False else A
            raise NotImplementedError
    return F
def ddf_pattern(poly,p):
    """degree pattern of squarefree poly: sorted list of (d, number of irreducible factors of degree d)"""
    out=[]; h=[0,1]; f=list(poly); d=0
    xp=[0,1]
    while len(f)>1:
        d+=1; h=ppowmod(h,p,f,p) if d>1 else ppowmod([0,1],p,f,p)
        g=pgcd(f,psub(h,[0,1],p),p)
        if len(g)>1:
            out.append((d,(len(g)-1)//d)); f=pdivmod(f,g,p)[0]; h=pmod(h,f,p)
        if d>len(f): 
            if len(f)>1: out.append((len(f)-1,1)); 
            break
    return out
# ---- Chebotarev expectation over GL2(F_l)
def gl2_frac(l):
    tot=ev=full=0
    for a_,b_,c_,d_ in product(range(l),repeat=4):
        if (a_*d_-b_*c_)%l==0: continue
        tot+=1
        det_m=lambda s: ((a_-s)*(d_-s)-b_*c_)%l==0
        ev+= det_m(1) or det_m(-1)
        full+= (b_==0 and c_==0 and a_==d_ and a_ in (1,l-1))
    return ev/tot, full/tot
rows=[];allcurves=[]
SIZES=(20,24,30,36,40); PER=36
def make_curve(bits):
    while True:
        p=random.getrandbits(bits)|(1<<(bits-1))|1
        if not is_prime(p) or p<=7: continue
        a=random.randrange(1,p); b=random.randrange(1,p)
        if (4*a**3+27*b*b)%p==0: continue
        N=count_points(a,b,p)
        if N and is_prime(N) and N!=p: return p,a,b,N
for bits in SIZES:
    for _ in range(PER):
        p,a,b,N=make_curve(bits); fac=factor(N-1); k=mult_order(p%N,N,fac)
        idx=(N-1)//k
        pat={}
        for l in (3,5):
            F=divpolys(a,b,p,5)[l]; pat[l]=ddf_pattern(F,p)
        allcurves.append({"bits":bits,"p":p,"r":N,"k":k,"index":idx,"k_over_rm1":k/(N-1),
                          "pexp_idx_le_?":None,"psi3":pat[3],"psi5":pat[5],"fac_nm1":fac})
    print("done",bits,file=sys.stderr,flush=True)
n=len(allcurves)
# --- embedding degree statistics
kr=[c["k_over_rm1"] for c in allcurves]
res={"curves":n,"per_size":PER,"sizes":list(SIZES)}
res["k_over_rm1"]={"min":round(min(kr),4),"median":round(statistics.median(kr),4),"mean":round(statistics.mean(kr),4)}
res["index_hist"]={str(j):sum(1 for c in allcurves if c["index"]==j) for j in (1,2,3,4,6)}
res["index_gt6"]=sum(1 for c in allcurves if c["index"]>6)
# exact expectation: Pr(index=j) = phi((r-1)/j)/(r-1) if j | r-1, averaged over sampled r
def exp_idx(j):
    s=0
    for c in allcurves:
        if (c["r"]-1)%j==0:
            nm=(c["r"]-1)//j; fn=factor(nm) if nm>1 else {}
            s+=phi(nm,fn)/(c["r"]-1)
    return s
res["index_expected"]={str(j):round(exp_idx(j),2) for j in (1,2,3,4,6)}
res["min_k"]=min(c["k"] for c in allcurves)
res["weak_k_le_log2r_sq"]=sum(1 for c in allcurves if c["k"]<=math.log2(c["r"])**2)
res["weak_k_le_12"]=sum(1 for c in allcurves if c["k"]<=12)
# --- psi_l splitting statistics vs Chebotarev, conditioned on prime group order (no eigenvalue 1 of Frobenius mod l)
from collections import Counter
def gl2_patterns(l):
    """pattern of psi_l over F_p for each Frobenius matrix g in GL2(F_l) with no eigenvalue 1 (l does not divide #E):
    x-coordinates of l-torsion = nonzero vectors modulo +-1; degrees = orbit lengths of g on them"""
    vecs=[(x,y) for x in range(l) for y in range(l) if (x,y)!=(0,0)]
    cls={}
    for v in vecs: cls[v]=min(v,((-v[0])%l,(-v[1])%l))
    reps=sorted(set(cls.values())); cnt=Counter(); tot=0
    for a_,b_,c_,d_ in product(range(l),repeat=4):
        if (a_*d_-b_*c_)%l==0: continue
        if ((a_-1)*(d_-1)-b_*c_)%l==0: continue      # eigenvalue 1 -> l | #E, excluded by prime order
        tot+=1; seen=set(); pat=Counter()
        for v in reps:
            if v in seen: continue
            u=v; ln=0
            while True:
                seen.add(u); ln+=1
                w=((a_*u[0]+b_*u[1])%l,(c_*u[0]+d_*u[1])%l); u=cls[w]
                if u==v: break
            pat[ln]+=1
        cnt[str(sorted(pat.items()))]+=1
    return {k_:v/tot for k_,v in cnt.items()}
for l in (3,5):
    expd=gl2_patterns(l); obs=Counter(str(c[f"psi{l}"]) for c in allcurves)
    keys=sorted(set(expd)|set(obs))
    chi=sum((obs.get(k_,0)-expd.get(k_,0)*n)**2/(expd.get(k_,0)*n) for k_ in keys if expd.get(k_,0)*n>=5)
    dof=sum(1 for k_ in keys if expd.get(k_,0)*n>=5)-1
    res[f"psi{l}"]={"patterns":{k_:{"observed":obs.get(k_,0),"expected":round(expd.get(k_,0)*n,1)} for k_ in keys},"chi2":round(chi,2),"dof":dof}
# --- weak-embedding boundary: supersingular j=0 curves y^2=x^3+b, p = 2 mod 3, #E = p+1, subgroup r | p+1 has k = 2
ss=[]
while len(ss)<30:
    p=random.getrandbits(36)|(1<<35)|1
    if p%3!=2 or not is_prime(p): continue
    r=max(factor(p+1)); 
    if r<2**20: continue
    ss.append({"p":p,"r":r,"k":mult_order(p%r,r,factor(r-1))})
res["supersingular_j0"]={"curves":len(ss),"all_k_equal_2":all(c["k"]==2 for c in ss),"min_r_bits":round(min(math.log2(c["r"]) for c in ss),1)}
# sanity: embedding degree check r | p^k-1
assert all(pow(c["p"],c["k"],c["r"])==1 for c in allcurves)
res["ok"]=bool(n>=30 and res["min_k"]>12 and res["weak_k_le_12"]==0 and res["supersingular_j0"]["all_k_equal_2"])
print(json.dumps(res))
print("ECDLP_RESULT_JSON: "+json.dumps({"ok":res["ok"],"curves":n,"min_k":res["min_k"],"weak_k_le_12":res["weak_k_le_12"]}))
