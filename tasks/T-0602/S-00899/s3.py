import json, random
# Pure-Python sparse polynomials: dict {(e_x1,e_x2,e_x3,e_a,e_b): int}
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
def var(i): m=[0]*5; m[i]=1; return {tuple(m):1}
X1,X2,X3,A,B=[var(i) for i in range(5)]; ONE={(0,)*5:1}
def S3():
    d=add(X1,X2,-1); t1=mul(mul(d,d),mul(X3,X3))
    s=add(X1,X2); p=mul(X1,X2)
    t2=sc(mul(add(mul(s,add(p,A)),sc(B,2)),X3),-2)
    q=add(p,A,-1); t3=add(mul(q,q),sc(mul(B,s),4),-1)
    return add(add(t1,t2),t3)
G=S3()
def stats(P,idx):
    return {"total_deg":max(sum(m[:3]) for m in P),
            "per_var":[max(m[i] for m in P) for i in range(3)],"monomials":len(P)}
S0={m:v for m,v in G.items() if m[3]==0}          # a = 0 specialization
def swap(P,i,j):
    R={}
    for m,v in P.items():
        l=list(m); l[i],l[j]=l[j],l[i]; R[tuple(l)]=v
    return R
res={"general":stats(G,0),"a0":stats(S0,0)}
res["symmetric"]=all(swap(G,i,j)==G for i,j in((0,1),(0,2),(1,2)))
# quasi-homogeneity: weights wt(x)=1, wt(b)=3 (a=0): every monomial has weight 4
res["a0_weights"]=sorted({m[0]+m[1]+m[2]+3*m[4] for m in S0})
res["general_weights_wt(a)=2"]=sorted({m[0]+m[1]+m[2]+2*m[3]+3*m[4] for m in G})
# Under phi: x->beta x (beta^3=1), b fixed: S3 -> beta^(weight mod 3)*S3; a=0 weight 4 => factor beta
res["a0_x_degree_by_b_power"]={str(k):sorted({sum(m[:3]) for m in S0 if m[4]==k}) for k in (0,1)}
# Compressed form: S3 = F4(x) + b*F1(x) + b*2... split by b-power: x-degree 4, 1, 0 (b^1 terms: -4b(x1+x2)-4b x3(...)).
parts={}
for m,v in S0.items(): parts.setdefault(m[4],{})[m]=v
res["a0_b_power_terms"]={str(k):len(v) for k,v in parts.items()}
# Invariant-ring count: G_6 acts on x by mu_3 (x->beta x) and y->-y (trivial on x); on x-only
# the diagonal mu_3 gives monomials graded by degree mod 3. S3(b) has degrees 4 (=1), 1 (=1), 0 with b (b deg 3 =0 -> 0 mod 3 +? )
def sqrt_mod(n,p):
    n%=p
    if n==0: return 0
    if pow(n,(p-1)//2,p)!=1: return None
    if p%4==3: return pow(n,(p+1)//4,p)
    q,s=p-1,0
    while q%2==0: q//=2; s+=1
    z=next(z for z in range(2,p) if pow(z,(p-1)//2,p)==p-1)
    c,r,t,m=pow(z,q,p),pow(n,(q+1)//2,p),pow(n,q,p),s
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
def ev(P,x1,x2,x3,b,p):
    return sum(v*pow(x1,m[0],p)*pow(x2,m[1],p)*pow(x3,m[2],p)*pow(b,m[4],p) for m,v in P.items())%p
def ec_add(P,Q,p):
    (a1,b1),(a2,b2)=P,Q
    if a1==a2 and (b1+b2)%p==0: return None
    l=3*a1*a1*pow(2*b1,-1,p)%p if P==Q else (b2-b1)*pow(a2-a1,-1,p)%p
    x3=(l*l-a1-a2)%p; return (x3,(l*(a1-x3)-b1)%p)
random.seed(20261211); per=[]
while len(per)<12:
    p=random.randrange(10**4,10**6)
    if not(isprime(p) and p%3==1): continue
    b=random.randrange(1,p)
    beta=next(g for g in range(2,p) if pow(g,3,p)==1)
    tested=van=eq=neg=0
    for _ in range(60):
        pts=[]
        while len(pts)<2:
            x=random.randrange(p); y=sqrt_mod(x**3+b,p)
            if y: pts.append((x,y))
        P,Q=pts
        if P[0]==Q[0]: continue
        R=ec_add(P,Q,p)
        if R is None: continue
        tested+=1
        v=ev(S0,P[0],Q[0],R[0],b,p); van+=(v==0)
        v2=ev(S0,beta*P[0]%p,beta*Q[0]%p,beta*R[0]%p,b,p); eq+=(v2==beta*v%p)
        neg+=(ev(S0,P[0],Q[0],(R[0]+1)%p,b,p)!=0)   # control: wrong x3 must not vanish
    per.append({"p":p,"b":b,"tested":tested,"vanish":van,"phi_equivariant":eq,"neg_control":neg})
res["numeric"]=per
allok=all(d["tested"]>=40 and d["vanish"]==d["tested"] and d["phi_equivariant"]==d["tested"] and d["neg_control"]>=d["tested"]-1 for d in per)
res["ok"]=bool(res["symmetric"] and res["a0_weights"]==[4] and allok)
print(json.dumps(res)[:1800])
print("ECDLP_RESULT_JSON: "+json.dumps({"ok":res["ok"],"curves":len(per),"a0_monomials":res["a0"]["monomials"],"general_monomials":res["general"]["monomials"],"a0_total_deg":res["a0"]["total_deg"],"per_var":res["a0"]["per_var"]}))
