# Stdlib verifier for T-2135: counterexample to the local Smith-valuation lemma.
# Source tame example: p=11, m=60, g=x^11+x^10+1.
#   Res(Phi_60,g)=11^4, deg gcd(Phi_60,g mod 11)=2, g simple roots mod 11.
# Lift k=1: A=660, f=x^121+x^110+1=g(x^11): v11 Res=40, deg gcd mod11=20.
# Lift k=2: A=7260, f=g(x^121): deg gcd mod11=220, fiber count 110,
#   so v11 Res = 110*v11 Res(Phi_60,g) = 440 by the fiber argument in report.
# Also: extended tame scan m<=120, p in {3,5,7,11}, c in {-1,0,1}:
#   v_p Res(Phi_m, x^{a+b}+c x^b+1) vs deg gcd mod p (orbit-weighted).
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

def phi_euler(n):
    r=n; d=2
    while d*d<=n:
        if n%d==0:
            while n%d==0: n//=d
            r-=r//d
        d+=1
    if n>1: r-=r//n
    return r

# --- source tame example ---
phi60=cyclotomic(60); g=poly_c(1,10,1)          # x^11+x^10+1
res60=resultant(phi60,g)
gp=trim([i*g[i] for i in range(1,len(g))])      # g'
src=dict(res60=res60, v11_res60=vp(res60,11),
         gcd_deg_60_11=fp_gcd_deg(phi60,g,11),
         gcd_deg_g_gprime_11=fp_gcd_deg(g,gp,11),
         order_11_mod_60=2 if (11*11)%60==1 else None)
assert res60==11**4 and src['gcd_deg_60_11']==2 and src['gcd_deg_g_gprime_11']==0

# --- lift k=1: A=660, f=g(x^11)=x^121+x^110+1 ---
phi660=cyclotomic(660); f660=poly_c(11,110,1)
res660=resultant(phi660,f660)
lift1=dict(A=660,a=11,b=110,e=10,r=11,min_e_r=10,local_product_v11=20,
           res_v11=vp(res660,11), gcd_deg_11=fp_gcd_deg(phi660,f660,11),
           res_eq_res60_pow10=(res660==res60**10))
assert lift1['res_v11']==40 and lift1['gcd_deg_11']==20 and lift1['res_eq_res60_pow10']

# --- lift k=2 (wild): A=7260, f=g(x^121)=x^1331+x^1210+1 ---
phi7260=cyclotomic(7260); f7260=poly_c(121,1210,1)
fiber=phi_euler(7260)//phi_euler(60)
lift2=dict(A=7260,a=121,b=1210,e=110,r=121,min_e_r=110,local_product_v11=220,
           fiber=fiber, res_v11_by_fiber=fiber*vp(res60,11),
           gcd_deg_11=fp_gcd_deg(phi7260,f7260,11))
assert fiber==110 and lift2['gcd_deg_11']==220 and lift2['res_v11_by_fiber']==440

# --- extended tame scan: first (and only, in range) v_p > deg gcd cases ---
scan={}
for p in [3,5,7,11]:
    for c in [1,-1,0]:
        bad=[]; cand=0
        for m in range(3,121):
            if m%p==0: continue
            phi=cyclotomic(m)
            for (a,b),w in orbits(m):
                f=poly_c(a,b,c)
                deg=fp_gcd_deg(phi,f,p)
                if deg==0: continue
                cand+=w
                r=resultant(phi,f)
                if r!=0 and vp(r,p)>deg:
                    bad.append([m,a,b,deg,vp(r,p),w])
        scan[f'p{p}_c{c}']=dict(candidates=cand,bad=bad)
assert scan['p11_c1']['bad'][0][:5]==[60,1,10,2,4]
assert all(not v['bad'] for k,v in scan.items() if not k.startswith('p11'))

print(json.dumps(dict(ok=True,source=src,lift_k1=lift1,lift_k2=lift2,
                      scan_bad={k:v['bad'] for k,v in scan.items() if v['bad']},
                      verdict='refutes'),separators=(',',':')))
