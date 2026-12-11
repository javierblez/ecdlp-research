import json, math, random
from fractions import Fraction
random.seed(600)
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
def dot(u,v): return sum(a*b for a,b in zip(u,v))
def lll(B,delta=Fraction(99,100)):
    """exact-arithmetic LLL on integer row basis B (list of lists)"""
    B=[list(b) for b in B]; n=len(B)
    def gso():
        Bs=[]; mu=[[Fraction(0)]*n for _ in range(n)]
        for i in range(n):
            v=[Fraction(x) for x in B[i]]
            for j in range(i):
                mu[i][j]=dot(B[i],Bs[j])/dot(Bs[j],Bs[j])
                v=[a-mu[i][j]*b for a,b in zip(v,Bs[j])]
            Bs.append(v)
        return Bs,mu
    Bs,mu=gso(); k=1
    while k<n:
        for j in range(k-1,-1,-1):
            q=round(mu[k][j])
            if q:
                B[k]=[a-q*b for a,b in zip(B[k],B[j])]; Bs,mu=gso()
        if dot(Bs[k],Bs[k])>=(delta-mu[k][k-1]**2)*dot(Bs[k-1],Bs[k-1]): k+=1
        else:
            B[k],B[k-1]=B[k-1],B[k]; Bs,mu=gso(); k=max(k-1,1)
    return B
def norm(v): return math.sqrt(sum(x*x for x in v))
def lattice(lams,r):
    d=len(lams); B=[[r]+[0]*(d-1)]
    for i in range(1,d):
        row=[0]*d; row[0]=(-lams[i])%r; row[i]=1; B.append(row)
    return B   # {x: x_0*lams0 + ... }, lams[0]=1 normalised
def gh(d,r): return math.sqrt(d/(2*math.pi*math.e))*r**(1.0/d)
def prime_with(m,bits):
    while True:
        r=random.getrandbits(bits)|(1<<(bits-1))
        r=r-(r%m)+1
        if is_prime(r): return r
def prim_root_m(r,m):
    while True:
        g=random.randrange(2,r-1); lam=pow(g,(r-1)//m,r)
        if all(pow(lam,m//q,r)!=1 for q in range(2,m+1) if m%q==0 and is_prime(q)) and lam!=1: return lam
M={2:3,4:5,6:7,8:15}   # cyclotomic index m with phi(m)=d
BITS=96; TR=20
out=[]
for d in (2,4,6,8):
    row={"d":d}
    for kind in ("random","cyclotomic","planted"):
        ratios=[]; first_gh=[]; succ=0
        for _ in range(TR):
            if kind=="cyclotomic":
                r=prime_with(M[d],BITS); lam=prim_root_m(r,M[d]); lams=[pow(lam,i,r) for i in range(d)]
            else:
                r=prime_with(2,BITS); lams=[1]+[random.randrange(1,r) for _ in range(d-1)]
            if kind=="planted":
                xs=[random.randrange(-255,256) for _ in range(d)]
                while xs[0]==0: xs[0]=random.randrange(-255,256)
                # solve sum xs[i]*lams[i] = 0 mod r for lams[0]: require xs[0] invertible, then renormalise
                s=sum(xs[i]*lams[i] for i in range(1,d))%r
                lams[0]=(-s*pow(xs[0],-1,r))%r
                inv=pow(lams[0],-1,r); lams=[l*inv%r for l in lams]
                planted_norm=norm(xs)
            R=lll(lattice(lams,r)); n1=min(norm(v) for v in R if any(v))
            # verify lattice membership of the reduced vectors
            assert all(sum(x*l for x,l in zip(v,lams))%r==0 for v in R)
            ratios.append(n1/gh(d,r)); first_gh.append(n1/r**(1.0/d))
            if kind=="planted": succ+=(n1<=planted_norm*1.0001+1e-9)
        ratios.sort()
        row[kind]={"mean_ratio_to_GH":round(sum(ratios)/TR,3),"min":round(ratios[0],3),"max":round(ratios[-1],3),
                   "mean_norm_over_r^(1/d)":round(sum(first_gh)/TR,3)}
        if kind=="planted": row[kind]["recovered_planted"]=f"{succ}/{TR}"
    out.append(row)
alpha=1/(0.99-0.25)   # LLL guarantee: |b1| <= alpha^((d-1)/4) * det^(1/d), det = r
ok=all(r[k]["mean_norm_over_r^(1/d)"]<=alpha**((r["d"]-1)/4) for r in out for k in ("random","cyclotomic")) and all(r["planted"]["recovered_planted"]==f"{TR}/{TR}" for r in out)
res={"bits_r":BITS,"trials":TR,"rows":out,"ok":bool(ok)}
print(json.dumps(res))
print("ECDLP_RESULT_JSON: "+json.dumps({"ok":res["ok"],"dims":[2,4,6,8]}))
