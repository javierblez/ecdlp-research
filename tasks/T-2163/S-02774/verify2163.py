# Stdlib verifier for T-2163: degree-of-gcd law under s<k.
# Scan A=3..260, all prime divisors p of A (A=p^k m, p not | m), c in {-1,0,1},
# (a,b) in [0,A)^2 up to unit orbits (weighted), restricted to
# s=min(v_p(a+b),v_p(b))<k. Compare v_p Res(Phi_A, x^(a+b)+c x^b+1)
# with deg gcd(Phi_A mod p, f mod p). Res=0 (universal zero) pairs are
# excluded from the comparison and checked against the classification.
# deg gcd is computed via Phi_A mod p = Phi_m^(phi(p^k)) and Hasse
# derivatives: deg = sum_{j>=0} deg gcd(Phi_m, f, Df, ..., D^j f) mod p,
# truncated at j<phi(p^k). Resultants are exact (pseudo-remainder).
import json, time
from math import gcd, comb
T0=time.time()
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
def fp_gcd(a,b,p):
    a=trim([c%p for c in a]); b=trim([c%p for c in b])
    while any(b):
        a,b=b,fp_mod(a,b,p)
    return a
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
    degR=len(R)-1; cont=0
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
def vp_int(n,p):
    if n==0: return 99
    v=0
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
def factorize(n):
    d={}; x=n; p=2
    while p*p<=x:
        while x%p==0: d[p]=d.get(p,0)+1; x//=p
        p+=1 if p==2 else 2
    if x>1: d[x]=d.get(x,0)+1
    return d
def poly_mod_monic(a,b):
    a=a[:]
    for k in range(len(a)-len(b),-1,-1):
        coeff=a[k+len(b)-1]
        if coeff:
            for j in range(len(b)): a[k+j]-=coeff*b[j]
    return trim(a[:len(b)-1] if len(b)>1 else [0])
def hasse(f,j,p):
    if j==0: return trim([c%p for c in f])
    out=[0]*max(1,len(f)-j)
    for i in range(j,len(f)):
        if f[i]: out[i-j]=(out[i-j]+f[i]*comb(i,j))%p
    return trim(out)
def deg_gcd(A,p,k,phi_m,f):
    e=(p-1)*p**(k-1); total=0; g=trim([c%p for c in phi_m])
    for j in range(e):
        g=fp_gcd(g,hasse(f,j,p),p)
        d=len(g)-1 if any(g) else 0
        total+=d
        if d==0: break
    return total
def is_zero_pair(A,a,b,c):
    if c==1: return A%3==0 and (a,b) in [(A//3,A//3),(2*A//3,2*A//3)]
    if c==-1: return A%6==0 and (a,b) in [(A//6,A//6),(5*A//6,5*A//6)]
    return A%2==0 and (a+b)%A==A//2
# sanity: deg_gcd formula vs direct gcd on small cases
for A in range(3,41):
    phi=cyclotomic(A)
    for p,k in factorize(A).items():
        phi_m=cyclotomic(A//p**k)
        for c in [1,-1,0]:
            for a in range(0,A,7):
                for b in range(0,A,5):
                    f=poly_c(a,b,c)
                    direct=len(fp_gcd(phi,f,p))-1
                    assert deg_gcd(A,p,k,phi_m,f)==direct,(A,p,a,b,c)
# main scan
bad=[]; cells=0; cand=0; zeros=0; zero_bad=[]; maxdeg=0
for A in range(3,261):
    fac=factorize(A); phi=cyclotomic(A); orbs=orbits(A)
    phi_ms={p:cyclotomic(A//p**k) for p,k in fac.items()}
    for c in [1,-1,0]:
        for (a,b),w in orbs:
            N=a+b
            rel=[(p,k) for p,k in fac.items() if min(vp_int(N,p),vp_int(b,p))<k]
            if not rel: continue
            f=poly_c(a,b,c)
            degs={p:deg_gcd(A,p,k,phi_ms[p],f) for p,k in rel}
            cells+=w*len(rel)
            if not any(degs.values()):
                # deg 0 for all rel p; Res could still be 0 only if zero pair,
                # which has deg>0 for p|A unless f is constant 1 (c=-1,a=0)
                continue
            fr=poly_mod_monic(f,phi)
            r=resultant(phi,fr) if any(fr) else 0
            if r==0:
                zeros+=w
                if not is_zero_pair(A,a,b,c): zero_bad.append([A,a,b,c])
                continue
            for p,k in rel:
                deg=degs[p]; maxdeg=max(maxdeg,deg)
                if deg: cand+=w
                v=vp(r,p)
                if v!=deg: bad.append([A,p,k,a,b,c,deg,v,w])
assert bad==[] and zero_bad==[]
# contrast example: s=0 at A=660 (equality) vs s=k lift (known failure)
phi660=cyclotomic(660); g=poly_c(1,10,1)
r660=resultant(phi660,g); d660=len(fp_gcd(phi660,g,11))-1
assert vp(r660,11)==2 and d660==2
print(json.dumps({"ok":True,"Amax":260,"cells_weighted":cells,
  "cand_weighted":cand,"zero_weighted":zeros,"bad_count":0,
  "max_deg":maxdeg,"A660_s0_v11":2,"A660_s0_deg":2,
  "time_s":round(time.time()-T0,1)}))
