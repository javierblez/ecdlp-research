import json, random
from math import comb
NV=6  # x1..x4, a, b
def add(P,Q,c=1):
    R=dict(P)
    for m,v in Q.items():
        R[m]=R.get(m,0)+c*v
        if R[m]==0: del R[m]
    return R
def mul(P,Q):
    R={}
    for m,v in P.items():
        for n,w in Q.items():
            k=tuple(i+j for i,j in zip(m,n)); R[k]=R.get(k,0)+v*w
    return {k:v for k,v in R.items() if v}
def sc(P,c): return {m:c*v for m,v in P.items()} if c else {}
def var(i): m=[0]*NV; m[i]=1; return {tuple(m):1}
V=[var(i) for i in range(NV)]; A,B=V[4],V[5]
def S3coef(u,v):
    # S_3(u,v,z) = c2 z^2 + c1 z + c0 as polynomials in u,v,a,b
    d=add(u,v,-1); c2=mul(d,d); s=add(u,v); p=mul(u,v)
    c1=sc(add(mul(s,add(p,A)),sc(B,2)),-2); q=add(p,A,-1)
    c0=add(mul(q,q),sc(mul(B,s),4),-1); return c2,c1,c0
def S4():
    # eliminate z: S_3(x1,x2,z)=0, S_3(z,x3,x4)=0
    a_,b_,c_=S3coef(V[0],V[1]); d_,e_,f_=S3coef(V[2],V[3])   # second is symmetric in (z,x3,x4)
    t1=add(mul(a_,f_),mul(c_,d_),-1); t2=add(mul(a_,e_),mul(b_,d_),-1); t3=add(mul(b_,f_),mul(c_,e_),-1)
    return add(mul(t1,t1),mul(t2,t3),-1)
from math import comb
c2,c1,c0=S3coef(V[0],V[1]); z=V[2]
F=S4()
def stats(P): return {"monomials":len(P),"total_deg":max(sum(m[:4]) for m in P),"per_var":[max(m[i] for m in P) for i in range(4)]}
def isprime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True
def rank_mod(rows,p):
    piv={}; rk=0
    for r in rows:
        r=dict(r)
        while r:
            c=min(r)
            if c in piv:
                pr=piv[c]; f=r[c]*pow(pr[c],-1,p)%p
                for k,v in pr.items():
                    nv=(r.get(k,0)-f*v)%p
                    if nv: r[k]=nv
                    else: r.pop(k,None)
            else: piv[c]=r; rk+=1; break
    return rk
def monos(nv,d):
    out=[]
    def rec(i,left,cur):
        if i==nv: out.append(tuple(cur)); return
        for e in range(left+1): rec(i+1,left-e,cur+[e])
    rec(0,d,[]); return out
def spec(P,p,a,b,c):
    f={}
    for m,v in P.items():
        cc=v*pow(a,m[4],p)*pow(b,m[5],p)*pow(c,m[3],p)%p
        f[m[:3]]=(f.get(m[:3],0)+cc)%p
    return {k:v for k,v in f.items() if v}
def macaulay(fs,D,d,p):
    """affine Macaulay matrix: all shifts of each f_i of total degree <= d - D, columns = monomials of degree <= d"""
    allcols=monos(3,d)   # monos(nv,d) enumerates all exponent vectors with total degree <= d
    idx={m:i for i,m in enumerate(allcols)}; rows=[]
    for f in fs:
        for sh in monos(3,d-D):
            rows.append({idx[tuple(i+j for i,j in zip(k,sh))]:v for k,v in f.items()})
    return rows,len(allcols)
def S4_a0(): return {m:v for m,v in F.items() if m[4]==0}
F0=S4_a0()
res={"S4_generic":stats(F),"S4_a0":stats(F0)}
# grading test: for c=0 the a=0 system is homogeneous mod 3 (weights), for c!=0 it is not
random.seed(11)
rows_out=[]
primes=[]
while len(primes)<6:
    p=random.randrange(2**10,2**18)
    if isprime(p) and p%3==1: primes.append(p)
D=12
for p in primes:
    ent={"p":p}
    for name,P,aa in (("a0",F0,0),("generic",F,random.randrange(1,p))):
        b=random.randrange(1,p); c1_,c2_=random.randrange(1,p),random.randrange(1,p)
        fs=[spec(P,p,aa,b,c1_),spec(P,p,aa,b,c2_)]
        out=[]
        for d in (12,14,16,18):
            rows,nc=macaulay(fs,D,d,p); rk=rank_mod(rows,p)
            out.append({"d":d,"rows":len(rows),"cols":nc,"rank":rk,"rank_def":len(rows)-rk,"nnz":sum(len(r) for r in rows)})
        ent[name]=out
    # grading check: for the a=0 curve with c=0 count column-degree classes mod 3 touched by each row
    b=random.randrange(1,p); f0=spec(F0,p,0,b,0)
    degs={sum(k)%3 for k in f0}; ent["a0_c0_row_grades_mod3"]=sorted(degs)
    fc=spec(F0,p,0,b,random.randrange(1,p)); ent["a0_cnz_row_grades_mod3"]=sorted({sum(k)%3 for k in fc})
    rows_out.append(ent)
res["runs"]=rows_out
ok=True
for e in rows_out:
    for nm in ("a0","generic"):
        for m in e[nm]: ok=ok and m["rank_def"]==0
res["no_syzygy_drop_in_tested_degrees"]=ok
res["ok"]=bool(ok and len(primes)>=5)
print(json.dumps(res)[:1500])
print("ECDLP_RESULT_JSON: "+json.dumps({"ok":res["ok"],"primes":len(primes),"S4_a0_monomials":res["S4_a0"]["monomials"],"S4_generic_monomials":res["S4_generic"]["monomials"]}))
