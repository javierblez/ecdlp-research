import json, random, time
t0=time.time()
def padd(P,Q,s=1):
    R=dict(P)
    for m,c in Q.items():
        v=R.get(m,0)+s*c
        if v: R[m]=v
        else: R.pop(m,None)
    return R
def pmul(P,Q):
    R={}
    for m1,c1 in P.items():
        for m2,c2 in Q.items():
            m=tuple(a+b for a,b in zip(m1,m2)); R[m]=R.get(m,0)+c1*c2
    return {m:c for m,c in R.items() if c}
def pc(c): return {(0,0,0,0):c} if c else {}
def ppow(P,n):
    R=pc(1)
    for _ in range(n): R=pmul(R,P)
    return R
Bv={(1,0,0,0):1}
Y=[{(0,1,0,0):1},{(0,0,1,0):1},{(0,0,0,1):1}]
def build():
    u=[padd(pmul(y,y),Bv,-1) for y in Y]
    d=[padd(Y[1],Y[2],-1),padd(Y[2],Y[0],-1),padd(Y[0],Y[1],-1)]
    A=[pmul(u[i],ppow(d[i],3)) for i in range(3)]
    T=padd(padd(A[0],A[1]),A[2])
    return padd(ppow(T,3),pmul(pc(27),pmul(A[0],pmul(A[1],A[2]))),-1)
def divlin(P,i,j):
    D=max(m[i] for m in P)
    coef=[{} for _ in range(D+1)]
    for m,c in P.items():
        mm=list(m); mm[i]=0; coef[m[i]][tuple(mm)]=c
    t={tuple(1 if k==j else 0 for k in range(4)):1}
    q=[None]*D; carry={}
    for k in range(D,0,-1):
        carry=padd(coef[k],pmul(t,carry)) if carry else dict(coef[k])
        q[k-1]=carry
    if padd(coef[0],pmul(t,carry)): return None
    Q={}
    for k,ck in enumerate(q):
        for m,c in ck.items():
            mm=list(m); mm[i]=k; Q[tuple(mm)]=c
    return Q
def ev(P,vals,p):
    s=0
    for m,c in P.items():
        t=c
        for e,v in zip(m,vals): t=t*pow(v,e,p)
        s+=t
    return s%p
def flip(P,signs):
    return {m:(-c if sum(m[1+k] for k in range(3) if signs[k]<0)%2 else c) for m,c in P.items()}
def stats(P):
    return dict(terms=len(P),total_deg=max(sum(m[1:]) for m in P),deg_b=max(m[0] for m in P),
                per_var=[max(m[i] for m in P) for i in (1,2,3)])
S=build()
G=S
for (i,j) in ((1,2),(2,3),(3,1)):
    for _ in range(3):
        G=divlin(G,i,j); assert G is not None
    assert divlin(G,i,j) is None
sq=padd(S,pmul(G,pmul(pmul(padd(Y[0],Y[1],-1),padd(Y[0],Y[1],-1)),pc(1))),-1) if False else None
D3=pmul(padd(Y[0],Y[1],-1),pmul(padd(Y[1],Y[2],-1),padd(Y[2],Y[0],-1)))
assert pmul(ppow(D3,3),G)==S
assert flip(G,(-1,-1,-1))==G
perm=lambda P,pi:{(m[0],)+tuple(m[1+pi[k]] for k in range(3)):c for m,c in P.items()}
sym=all(perm(G,pi)==G for pi in ((1,0,2),(0,2,1),(2,1,0)))
N=pmul(pmul(G,flip(G,(-1,1,1))),pmul(flip(G,(1,-1,1)),flip(G,(1,1,-1))))
R={}
for m,c in N.items():
    term=pmul(pc(c),{(m[0],0,0,0):1})
    for k in range(3):
        base=padd({tuple(1 if t==k+1 else 0 for t in range(4)):1},Bv)
        term=pmul(term,ppow(base,m[1+k]//2))
    R=padd(R,term)
sg=stats(G); sr=stats(R); ss=stats(S)
# modular helpers
def inv(a,p): return pow(a,p-2,p)
def add(P,Q,p,b):
    if P is None: return Q
    if Q is None: return P
    if P[0]==Q[0]:
        if (P[1]+Q[1])%p==0: return None
        l=3*P[0]*P[0]*inv(2*P[1],p)%p
    else: l=(Q[1]-P[1])*inv(Q[0]-P[0],p)%p
    x=(l*l-P[0]-Q[0])%p; return (x,(l*(P[0]-x)-P[1])%p)
def is_prime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True
def rand_point(p,b,rng):
    while True:
        x=rng.randrange(p); r=(x**3+b)%p
        if r and pow(r,(p-1)//2,p)==1:
            for y in range(1,p) if p<200 else ():
                if y*y%p==r: return (x,y)
            if p%4==3: return (x,pow(r,(p+1)//4,p))
def sqrt_mod(r,p):
    if p%4==3: return pow(r,(p+1)//4,p)
    q=p-1; s=0
    while q%2==0: q//=2; s+=1
    z=2
    while pow(z,(p-1)//2,p)!=p-1: z+=1
    m,c,t,rr=s,pow(z,q,p),pow(r,q,p),pow(r,(q+1)//2,p)
    while t!=1:
        i,tt=0,t
        while tt!=1: tt=tt*tt%p; i+=1
        bb=pow(c,1<<(m-i-1),p); m,c,t,rr=i,bb*bb%p,t*bb*bb%p,rr*bb%p
    return rr
rng=random.Random(20261210)
primes=[]
cand=100003
while len(primes)<12:
    cand+=1
    if cand%3==1 and cand%4==3 and is_prime(cand): primes.append(cand)
trip=0; bad=0; curves=0; nonvan=0
for p in primes:
    for _ in range(2):
        b=rng.randrange(1,p); curves+=1
        for _ in range(10):
            while True:
                x=rng.randrange(p); r=(x**3+b)%p
                if r and pow(r,(p-1)//2,p)==1: P1=(x,sqrt_mod(r,p)); break
            while True:
                x=rng.randrange(p); r=(x**3+b)%p
                if r and pow(r,(p-1)//2,p)==1: P2=(x,sqrt_mod(r,p)); break
            if P1[0]==P2[0]: continue
            R3=add(P1,P2,p,b)
            if R3 is None: continue
            R3=(R3[0],(-R3[1])%p)
            assert (R3[1]**2-R3[0]**3-b)%p==0
            ys=(P1[1],P2[1],R3[1])
            trip+=1
            if ev(G,(b,)+ys,p)!=0: bad+=1
            if ev(S,(b,)+ys,p)!=0: bad+=1
            r2=[rng.randrange(p) for _ in range(3)]
            if ev(G,(b,)+tuple(r2),p)!=0: nonvan+=1
exh_p=61
def cuberoots(v,p,beta):
    for x in range(p):
        if x**3%p==v: return [x,x*beta%p,x*beta*beta%p]
    return []
beta=[g for g in range(2,exh_p) if pow(g,3,exh_p)==1][0]
mism=0; checked=0; zeros=0
for b in (1,2,5):
    cb={}
    for v in range(exh_p): cb[v]=cuberoots(v,exh_p,beta)
    for y1 in range(exh_p):
        for y2 in range(exh_p):
            for y3 in range(exh_p):
                if y1==y2 or y2==y3 or y1==y3: continue
                r1,r2_,r3=cb[(y1*y1-b)%exh_p],cb[(y2*y2-b)%exh_p],cb[(y3*y3-b)%exh_p]
                if not(r1 and r2_ and r3): continue
                ex=any((a*(y2-y3)+c*(y3-y1)+d*(y1-y2))%exh_p==0 for a in r1 for c in r2_ for d in [r3[0]])
                z=(ev(G,(b,y1,y2,y3),exh_p)==0)
                checked+=1; zeros+=z
                if z!=ex: mism+=1
fb=lambda B:(2*B*3+3*2*B, B*6+6*B)
out=dict(ok=(bad==0 and mism==0 and sg['terms']==22 and sr['terms']==175 and sym),
  G_terms=sg['terms'],G_total_deg=sg['total_deg'],G_per_var_deg=sg['per_var'][0],G_deg_b=sg['deg_b'],
  S_terms=ss['terms'],S_total_deg=ss['total_deg'],
  S6_terms_from_G=sr['terms'],S6_u_total_deg=sr['total_deg'],S6_per_var_deg=sr['per_var'][0],S6_deg_b=sr['deg_b'],
  collinear_triples=trip,collinear_failures=bad,random_nonvanishing=nonvan,curves=curves,
  exhaustive_triples=checked,exhaustive_mismatches=mism,exhaustive_zero_triples=zeros)
print("sorted G terms (b,y1,y2,y3):coef", sorted(G.items()))
print(json.dumps(out))
