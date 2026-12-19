# Stdlib verifier for T-2102: recomputes Phi_A, F_p gcd degrees for every
# (A,p,a,b) cell pair and exact resultants (Bareiss determinant of the
# multiplication-by-f matrix mod Phi_A), using invariance of
# Res(Phi_A, f_{a,b}) under simultaneous unit scaling (a,b)->(ua,ub),
# u coprime to A, as a cache only. Fresh code, no peer code.
import json, collections
from math import gcd

A_LIST=[16,18,20,24,25,27,28,30,32,36,40,42,44,45,48,49,50,54,60,63,64,72,75,80,81]

def mobius(n):
    r=1; d=2
    while d*d<=n:
        if n%d==0:
            n//=d
            if n%d==0: return 0
            r=-r
        d+=1
    if n>1: r=-r
    return r

def poly_div_exact(num,den):
    num=num[:]; q=[0]*max(1,len(num)-len(den)+1)
    for k in range(len(num)-len(den),-1,-1):
        c=num[k+len(den)-1]; q[k]=c
        if c:
            for j in range(len(den)): num[k+j]-=c*den[j]
    assert all(v==0 for v in num)
    while len(q)>1 and q[-1]==0: q.pop()
    return q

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

def fp_trim(p):
    while len(p)>1 and p[-1]==0: p.pop()
    return p

def fp_mod(a,b,p):
    a=[c%p for c in a]; inv=pow(b[-1],-1,p)
    while len(a)>=len(b) and not (len(a)==1 and a[0]==0):
        k=len(a)-len(b); c=a[-1]*inv%p
        for j in range(len(b)): a[k+j]=(a[k+j]-c*b[j])%p
        fp_trim(a)
    return a

def fp_gcd_deg(a,b,p):
    a=fp_trim([c%p for c in a]); b=fp_trim([c%p for c in b])
    while not (len(b)==1 and b[0]==0):
        a,b=b,fp_mod(a,b,p)
    return len(a)-1

def trinomial(a,b):
    f=[0]*(a+b+1); f[0]+=1; f[b]+=1; f[a+b]+=1
    return f

def resultant_phi(phi,f):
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
            sw=None
            for i in range(k+1,n):
                if M[i][k]!=0: sw=i; break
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

cells=[]; counter=0; total_pairs=0; total_common=0; total_eq=0; total_zero=0
for A in A_LIST:
    phi=cyclotomic(A)
    units=[u for u in range(1,A) if gcd(u,A)==1]
    cache={}
    def res_ab(a,b):
        key=min((u*a%A,u*b%A) for u in units)
        if key not in cache:
            cache[key]=resultant_phi(phi,trinomial(key[0],key[1]))
        return cache[key]
    res={(a,b):res_ab(a,b) for a in range(A) for b in range(A)}
    for p in prime_divs(A):
        hist=collections.Counter(); eq=gt=lt=common=zero=0
        for a in range(A):
            for b in range(A):
                total_pairs+=1; r=res[(a,b)]
                deg=fp_gcd_deg(phi,trinomial(a,b),p)
                if r==0:
                    zero+=1; continue
                v=vp(r,p)
                if deg>0:
                    common+=1; hist[v]+=1
                    if v==deg: eq+=1
                    elif v>deg: gt+=1; counter+=1
                    else: lt+=1; counter+=1
                elif v!=0:
                    counter+=1
        cells.append([A,p,A*A,zero,common,eq,gt,lt,sorted(hist.items())])
        total_common+=common; total_eq+=eq; total_zero+=zero
print(json.dumps({"cells":len(cells),"total_cell_pairs":total_pairs,
 "total_common":total_common,"total_eq":total_eq,"total_zero":total_zero,
 "counterexamples":counter,"verdict":"supports" if counter==0 and total_eq==total_common else "refutes",
 "cell_rows":cells}))
