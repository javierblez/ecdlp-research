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
S3p=lambda: None
def stats(P,nv):
    return {"total_deg":max(sum(m[:nv]) for m in P),"per_var":[max(m[i] for m in P) for i in range(nv)],"monomials":len(P)}
c2,c1,c0=S3coef(V[0],V[1])
# build S_3 in variables (x1,x2,x3): z -> x3 (index 2)
z=V[2]; S3=add(add(mul(c2,mul(z,z)),mul(c1,z)),c0)
F=S4()
def swap(P,i,j):
    R={}
    for m,v in P.items():
        l=list(m); l[i],l[j]=l[j],l[i]; R[tuple(l)]=v
    return R
res={"S3":stats(S3,3),"S4":stats(F,4),"S4_symmetric":all(swap(F,i,j)==F for i,j in((0,1),(1,2),(2,3)))}
def sqrt_mod(n,p):
    n%=p
    if n==0: return 0
    if pow(n,(p-1)//2,p)!=1: return None
    if p%4==3: return pow(n,(p+1)//4,p)
    q,s=p-1,0
    while q%2==0: q//=2; s+=1
    zz=next(t for t in range(2,p) if pow(t,(p-1)//2,p)==p-1)
    c,r,t,m=pow(zz,q,p),pow(n,(q+1)//2,p),pow(n,q,p),s
    while t!=1:
        i,tt=0,t
        while tt!=1: tt=tt*tt%p; i+=1
        bb=pow(c,1<<(m-i-1),p); r=r*bb%p; c=bb*bb%p; t=t*c%p; m=i
    return r
def isprime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True
def ev(P,vals,p):
    t=0
    for m,v in P.items():
        r=v
        for e,x in zip(m,vals): 
            if e: r=r*pow(x,e,p)%p
        t+=r
    return t%p
def eadd(P,Q,p):
    (a1,b1),(a2,b2)=P,Q
    if a1==a2 and (b1+b2)%p==0: return None
    l=(3*a1*a1+CA)*pow(2*b1,-1,p)%p if P==Q else (b2-b1)*pow(a2-a1,-1,p)%p
    x3=(l*l-a1-a2)%p; return (x3,(l*(a1-x3)-b1)%p)
def rank_mod(rows,p):
    rows=[dict(r) for r in rows]; piv={}; rk=0
    for r in rows:
        while r:
            c=min(r)
            if c in piv:
                f=r[c]*pow(piv[c][c],-1,p)%p; pr=piv[c]
                for k,v in pr.items():
                    nv=(r.get(k,0)-f*v)%p
                    if nv: r[k]=nv
                    else: r.pop(k,None)
            else:
                piv[c]=r; rk+=1; break
    return rk
def monos(nv,d):
    out=[]
    def rec(i,left,cur):
        if i==nv: out.append(tuple(cur)); return
        for e in range(left+1): rec(i+1,left-e,cur+[e])
    rec(0,d,[]); return out
random.seed(7); per=[]
while len(per)<12:
    p=random.randrange(2**10,2**16)
    if not isprime(p): continue
    CA=random.randrange(1,p); CB=random.randrange(1,p)
    if (4*CA**3+27*CB**2)%p==0: continue
    def pt():
        while True:
            x=random.randrange(p); y=sqrt_mod(x**3+CA*x+CB,p)
            if y: return (x,y)
    t3=t4=n3=n4=0
    for _ in range(25):
        P,Q,R=pt(),pt(),pt()
        PQ=eadd(P,Q,p)
        if PQ and P[0]!=Q[0]:
            n3+=1; t3+=(ev(S3,[P[0],Q[0],PQ[0],0,CA,CB],p)==0)
            S=eadd(PQ,R,p)
            if S and PQ[0]!=R[0]:
                n4+=1; t4+=(ev(F,[P[0],Q[0],R[0],S[0],CA,CB],p)==0)
    per.append({"p":p,"n3":n3,"ok3":t3,"n4":n4,"ok4":t4})
res["numeric"]=per
# Macaulay: principal ideal <S_4(x1,x2,x3,c)> in 3 vars, deg 8; rank of Macaulay matrix at degree d
mac=[]
p=per[0]["p"]; CA=random.randrange(1,p); CB=random.randrange(1,p); c=random.randrange(p)
f3={}
for m,v in F.items():
    k=m[:3]; cc=v*pow(CA,m[4],p)*pow(CB,m[5],p)*pow(c,m[3],p)%p
    f3[k]=(f3.get(k,0)+cc)%p
f3={k:v for k,v in f3.items() if v}
D=max(sum(k) for k in f3); res["S4_spec_deg"]=D
for d in range(D,D+3):
    cols={m:i for i,m in enumerate(monos(3,d))}; rows=[]
    for sh in monos(3,d-D):
        rows.append({cols[tuple(i+j for i,j in zip(k,sh))]:v for k,v in f3.items()})
    rk=rank_mod(rows,p)
    mac.append({"d":d,"rows":len(rows),"cols":len(cols),"rank":rk,"bezout_rows_binom":comb(d-D+3,3),"drop":len(rows)-rk})
res["macaulay_S4_x4_fixed"]=mac
res["ok"]=bool(res["S4_symmetric"] and all(d["ok3"]==d["n3"]>=10 and d["ok4"]==d["n4"]>=10 for d in per) and all(m["drop"]==0 for m in mac))
print(json.dumps(res)[:1500])
print("ECDLP_RESULT_JSON: "+json.dumps({"ok":res["ok"],"S3_monomials":res["S3"]["monomials"],"S4_monomials":res["S4"]["monomials"],"S4_per_var":res["S4"]["per_var"],"S4_total_deg":res["S4"]["total_deg"],"curves":len(per)}))
