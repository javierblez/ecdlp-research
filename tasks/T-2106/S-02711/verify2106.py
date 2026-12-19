# Stdlib verifier for T-2106. Fresh exact arithmetic, no peer code.
# Law tested: v_p(Res(Phi_A, x^{a+b}+c x^b+1)) = deg gcd(Phi_A mod p, f mod p)
# for p|A, a,b in [0,A). Arms:
#  big:  c=1, wild A (some p^2|A) with 82<=A<=200
#  cvar: c=-7..7, wild A with 4<=A<=64
# Unit-orbit cache: Res invariant under (a,b)->(ua,ub) mod A, u coprime to A
# (f_{ua,ub}(zeta_A)=f_{a,b}(zeta_A^u)). deg gcd invariant too: Phi_A mod p
# roots are primitive m-th roots (A=p^k m, p not | m) each of multiplicity
# phi(p^k)<p^k, while the two trinomials differ by a multiple of x^A-1,
# which has multiplicity p^k at each such root mod p; hence
# min(phi(p^k), ord) is preserved. Counts are orbit-size weighted.
# Resultants: primitive polynomial remainder sequence (exact integer),
# cross-checked against Bareiss determinant on a small exhaustive subset.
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

def resultant_bareiss(phi,f):
    n=len(phi)-1; cols=[]
    for i in range(n):
        p=[0]*(i+len(f))
        for j,c in enumerate(f): p[i+j]=c
        for k in range(len(p)-1,n-1,-1):
            c=p[k]
            if c:
                for j in range(n+1): p[k-n+j]-=c*phi[j]
        cols.append((p+[0]*n)[:n])
    M=[[cols[j][i] for j in range(n)] for i in range(n)]
    sign=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            sw=next((i for i in range(k+1,n) if M[i][k]!=0),None)
            if sw is None: return 0
            M[k],M[sw]=M[sw],M[k]; sign=-sign
        for i in range(k+1,n):
            Mik=M[i][k]
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-Mik*M[k][j])//prev
            M[i][k]=0
        prev=M[k][k]
        if prev==0: return 0
    return sign*M[n-1][n-1]

def vp(n,p):
    n=abs(n); v=0
    while n%p==0: n//=p; v+=1
    return v

def prime_divs(n):
    out=[]; d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0: n//=d
        d+=1
    if n>1: out.append(n)
    return out

def wild(A): return any(A%(p*p)==0 for p in prime_divs(A))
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

def scan(A_list,c_list):
    per_c={}
    for A in A_list:
        phi=cyclotomic(A); orbs=orbits(A)
        for c in c_list:
            d=per_c.setdefault(c,dict(pairs=0,common=0,eq=0,gt=0,lt=0,zero=0,
                                      counter=0,example=None))
            res={ab:resultant(phi,poly_c(ab[0],ab[1],c)) for ab,w in orbs}
            for p in prime_divs(A):
                for (a,b),w in orbs:
                    r=res[(a,b)]; deg=fp_gcd_deg(phi,poly_c(a,b,c),p)
                    d['pairs']+=w
                    if r==0: d['zero']+=w; continue
                    v=vp(r,p)
                    if deg>0:
                        d['common']+=w
                        if v==deg: d['eq']+=w
                        elif v>deg: d['gt']+=w; d['counter']+=w
                        else: d['lt']+=w; d['counter']+=w
                    elif v!=0:
                        d['counter']+=w
                    if (deg>0 and v!=deg) or (deg==0 and v!=0):
                        if a>0 and b>0 and d['example'] is None:
                            d['example']=[A,p,a,b,deg,v]
    return per_c

# sanity: cyclotomic + PRS vs Bareiss exhaustive small subset
assert cyclotomic(6)==[1,-1,1] and cyclotomic(12)==[1,0,-1,0,1]
assert resultant(cyclotomic(6),poly_c(1,1,1))==4
cross=0
for A in range(3,28):
    phi=cyclotomic(A)
    for c in range(-4,5):
        for a in range(A):
            for b in range(A):
                f=poly_c(a,b,c); cross+=1
                assert resultant(phi,f)==resultant_bareiss(phi,f),(A,c,a,b)

big_A=[a for a in range(82,201) if wild(a)]
cvar_A=[a for a in range(4,65) if wild(a)]
big=scan(big_A,[1])[1]
cvar=scan(cvar_A,list(range(-7,8)))

# universal zero pairs, c=1, big arm: exactly (A/3,A/3),(2A/3,2A/3) if 3|A
zero_pairs=0; zero_bad=0
for A in big_A:
    phi=cyclotomic(A)
    units=[u for u in range(1,A) if gcd(u,A)==1]
    zeros=set()
    for (a,b),w in orbits(A):
        if resultant(phi,poly_c(a,b,1))==0:
            zeros|={(u*a%A,u*b%A) for u in units}
    exp={(A//3,A//3),(2*A//3,2*A//3)} if A%3==0 else set()
    zero_pairs+=len(zeros)
    if zeros!=exp: zero_bad+=1

# general-f failure: Phi_9 vs (x-1)^7
phi9=cyclotomic(9)
f7=[1]
for _ in range(7):
    g=[0]*(len(f7)+1)
    for i,x in enumerate(f7): g[i]-=x; g[i+1]+=x
    f7=g
gen=dict(res=resultant(phi9,f7),v3=vp(resultant(phi9,f7),3),
         deg=fp_gcd_deg(phi9,f7,3))

# explicit |c|>=2 counterexample families (spot values c=-7..7 excl -1,0,1)
fam=[]
for c in range(-7,8):
    if c in (-1,0,1): continue
    if c%4==0:   A,p,a,b=8,2,1,3
    elif c%2==0: A,p,a,b=4,2,1,3
    elif c%4==3: A,p,a,b=12,2,2,2
    else:        A,p,a,b=12,2,4,4
    phi=cyclotomic(A); r=resultant(phi,poly_c(a,b,c))
    fam.append([c,A,p,a,b,fp_gcd_deg(phi,poly_c(a,b,c),p),vp(r,p),r])

print(json.dumps({
 "cross_checked":cross,
 "big_A_count":len(big_A),"big":big,
 "cvar_A_count":len(cvar_A),
 "cvar":{str(c):cvar[c] for c in sorted(cvar)},
 "zero_pairs_big_c1":zero_pairs,"zero_classification_bad_A":zero_bad,
 "general_f_Phi9_(x-1)^7":gen,
 "counterexample_families":fam,
 "verdict":"completed"},separators=(",",":")))
