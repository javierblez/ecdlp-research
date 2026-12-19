# Stdlib verifier for T-2136: degree-of-gcd law beyond wild A<=200.
# 1) Tame-source scan: all primes p, m>=3, p not | m, p*m<=660, c in {-1,0,1},
#    (a,b) in [0,m)^2 up to unit orbits (weighted): compare
#    v_p Res(Phi_m, x^{a+b}+c x^b+1) with deg gcd(Phi_m, f mod p).
#    Result: no excess with p*m<660; excess at p*m=660 (p=11,m=60).
# 2) Lifts: A=660 (tame p=11) f=x^121+x^110+1: v11 Res=40, deg gcd=20.
#    A=7260 (wild p=11) f=x^1331+x^1210+1: deg gcd=220, fiber 110,
#    v11 Res=110*4=440 by fiber argument.
# 3) Universal zero pairs checked exhaustively for A<=60, c in {-1,0,1}.
import json
from math import gcd

def mobius(n):
    r=1; d=2
    while d*d<=n:
        if n%d==0:
            n//=d
            if n%d==0: return 0
            r=-r
        d+=1
    return -r if n>1 else r

def trim(p):
    p=p[:]
    while len(p)>1 and p[-1]==0: p.pop()
    return p

def poly_div_exact(num,den):
    num=num[:]; q=[0]*max(1,len(num)-len(den)+1)
    for k in range(len(num)-len(den),-1,-1):
        c=num[k+len(den)-1]; q[k]=c
        if c:
            for j in range(len(den)): num[k+j]-=c*den[j]
    assert all(v==0 for v in num)
    return trim(q)

def cyclotomic(A):
    def mul(p,q):
        r=[0]*(len(p)+len(q)-1)
        for i,a in enumerate(p):
            if a:
                for j,b in enumerate(q): r[i+j]+=a*b
        return r
    num=[1]; den=[1]
    for d in range(1,A+1):
        if A%d: continue
        mu=mobius(A//d)
        if mu==0: continue
        term=[0]*(d+1); term[0]=-1; term[d]=1
        if mu==1: num=mul(num,term)
        else: den=mul(den,term)
    return poly_div_exact(num,den)

def fp_mod(a,b,p):
    a=trim([c%p for c in a]); inv=pow(b[-1],-1,p)
    while len(a)>=len(b) and any(a):
        k=len(a)-len(b); c=a[-1]*inv%p
        if c:
            for j in range(len(b)): a[k+j]=(a[k+j]-c*b[j])%p
        a=trim(a)
    return a

def fp_gcd_deg(a,b,p):
    a=trim([c%p for c in a]); b=trim([c%p for c in b])
    if not any(b): return len(a)-1
    while any(b):
        a,b=b,fp_mod(a,b,p)
    return len(a)-1

def prem(a,b):
    a=trim(a); b=trim(b); lc=b[-1]; r=a[:]
    for k in range(len(a)-len(b),-1,-1):
        coeff=r[k+len(b)-1] if k+len(b)-1<len(r) else 0
        r=[lc*x for x in r]
        if coeff:
            for j in range(len(b)): r[k+j]-=coeff*b[j]
        r=trim(r)
    return r

def resultant(A,B):
    A=trim(A); B=trim(B)
    if not any(B): return 0
    if len(B)==1: return B[0]**(len(A)-1)
    if len(A)==1: return A[0]**(len(B)-1)
    if len(A)<len(B):
        return ((-1)**((len(A)-1)*(len(B)-1)))*resultant(B,A)
    degA=len(A)-1; degB=len(B)-1; lc=B[-1]
    R=prem(A,B)
    if not any(R): return 0
    degR=len(R)-1
    cont=0
    for x in R: cont=gcd(cont,x)
    Rp=[x//cont for x in R] if cont>1 else R
    exp=degA-degR-(degA-degB+1)*degB
    val=((-1)**(degR*degB))*(cont**degB)*resultant(B,Rp)
    if exp>=0: return (lc**exp)*val
    den=lc**(-exp); assert val%den==0
    return val//den

def vp(n,p):
    n=abs(n); v=0
    while n%p==0: n//=p; v+=1
    return v

def poly_c(a,b,c):
    f=[0]*(a+b+1); f[0]+=1; f[b]+=c; f[a+b]+=1
    return f

def orbits(A):
    units=[u for u in range(1,A) if gcd(u,A)==1]
    seen=set(); out=[]
    for a in range(A):
        for b in range(A):
            if (a,b) in seen: continue
            orb={(u*a%A,u*b%A) for u in units}
            seen|=orb; out.append((min(orb),len(orb)))
    return out

def primes_upto(n):
    sieve=[True]*(n+1); out=[]
    for i in range(2,n+1):
        if sieve[i]:
            out.append(i)
            for j in range(i*i,n+1,i): sieve[j]=False
    return out

def phi_euler(n):
    r=n; d=2
    while d*d<=n:
        if n%d==0:
            while n%d==0: n//=d
            r-=r//d
        d+=1
    if n>1: r-=r//n
    return r

# 1) tame-source scan p*m<=660
bad=[]; cells=0; cand=0
for m in range(3,221):
    phi=cyclotomic(m); orbs=orbits(m)
    ps=[p for p in primes_upto(660//m) if m%p!=0]
    if not ps: continue
    for c in [1,-1,0]:
        for (a,b),w in orbs:
            f=poly_c(a,b,c)
            degs={p:fp_gcd_deg(phi,f,p) for p in ps}
            cells+=w*len(ps)
            if not any(degs.values()): continue
            r=resultant(phi,f)
            if r==0: continue
            for p,deg in degs.items():
                if deg: cand+=w
                if deg and vp(r,p)>deg:
                    bad.append([p,m,a,b,c,deg,vp(r,p),w,p*m])
bad_below=[x for x in bad if x[8]<660]
bad_at=[x for x in bad if x[8]==660]
assert bad_below==[] and [11,60,1,10,1,2,4,16,660] in bad_at

# 2) lifts
phi60=cyclotomic(60); g=poly_c(1,10,1); res60=resultant(phi60,g)
assert res60==11**4
phi660=cyclotomic(660); f660=poly_c(11,110,1); res660=resultant(phi660,f660)
lift1=dict(A=660,p=11,a=11,b=110,c=1,res_v11=vp(res660,11),
           gcd_deg=fp_gcd_deg(phi660,f660,11),res_eq_res60_pow10=(res660==res60**10),
           other_p={str(p):[vp(res660,p),fp_gcd_deg(phi660,f660,p)] for p in [2,3,5]})
assert lift1['res_v11']==40 and lift1['gcd_deg']==20
phi7260=cyclotomic(7260); f7260=poly_c(121,1210,1)
fiber=phi_euler(7260)//phi_euler(60)
lift2=dict(A=7260,p=11,a=121,b=1210,c=1,fiber=fiber,res_v11=fiber*vp(res60,11),
           gcd_deg=fp_gcd_deg(phi7260,f7260,11))
assert lift2['res_v11']==440 and lift2['gcd_deg']==220

# 3) universal zero classification, A<=60 exhaustive (orbit-expanded)
zero_bad=0
for A in range(3,61):
    phi=cyclotomic(A); units=[u for u in range(1,A) if gcd(u,A)==1]
    for c in [1,-1,0]:
        zeros=set()
        for (a,b),w in orbits(A):
            if resultant(phi,poly_c(a,b,c))==0:
                zeros|={(u*a%A,u*b%A) for u in units}
        if c==1:
            exp={(A//3,A//3),(2*A//3,2*A//3)} if A%3==0 else set()
        elif c==-1:
            exp={(A//6,A//6),(5*A//6,5*A//6)} if A%6==0 else set()
        else:
            exp={(a,b) for a in range(A) for b in range(A)
                 if A%2==0 and (a+b)%A==A//2}
        if zeros!=exp: zero_bad+=1
assert zero_bad==0

print(json.dumps(dict(ok=True,scan_cells=cells,scan_candidates=cand,
  bad_below_660=bad_below,bad_at_660=bad_at,lift_tame=lift1,lift_wild=lift2,
  zero_classification_bad=zero_bad,verdict='completed'),separators=(',',':')))
