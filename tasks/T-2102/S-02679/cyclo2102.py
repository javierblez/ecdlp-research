# Fresh exact arithmetic for T-2102: cyclotomic polynomials, F_p gcd, resultants.
from math import gcd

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
    # integer polys as coeff lists low->high, den monic
    num=num[:]
    q=[0]*max(1,len(num)-len(den)+1)
    for k in range(len(num)-len(den),-1,-1):
        c=num[k+len(den)-1]  # den monic
        q[k]=c
        if c:
            for j in range(len(den)):
                num[k+j]-=c*den[j]
    assert all(v==0 for v in num), "inexact division"
    while len(q)>1 and q[-1]==0: q.pop()
    return q

def cyclotomic(A):
    # Phi_A = prod_{d|A} (x^d-1)^{mu(A/d)}
    num=[1]; den=[1]
    divs=[d for d in range(1,A+1) if A%d==0]
    for d in divs:
        mu=mobius(A//d)
        if mu==0: continue
        term=[0]*(d+1); term[0]=-1; term[d]=1
        # multiply
        def mul(p,q):
            r=[0]*(len(p)+len(q)-1)
            for i,a in enumerate(p):
                if a:
                    for j,b in enumerate(q): r[i+j]+=a*b
            return r
        if mu==1: num=mul(num,term)
        else: den=mul(den,term)
    return poly_div_exact(num,den)

def fp_trim(p):
    while len(p)>1 and p[-1]==0: p.pop()
    return p

def fp_mod(a,b,p):
    a=[c%p for c in a]
    inv_lead=pow(b[-1],-1,p)
    while len(a)>=len(b) and not (len(a)==1 and a[0]==0):
        k=len(a)-len(b); c=a[-1]*inv_lead%p
        for j in range(len(b)):
            a[k+j]=(a[k+j]-c*b[j])%p
        fp_trim(a)
    return a

def fp_gcd_deg(a,b,p):
    a=fp_trim([c%p for c in a]); b=fp_trim([c%p for c in b])
    while not (len(b)==1 and b[0]==0):
        a,b=b,fp_mod(a,b,p)
    if len(a)==1 and a[0]==0: return -1
    return len(a)-1

def trinomial(a,b):
    f=[0]*(a+b+1)
    f[0]+=1; f[b]+=1; f[a+b]+=1
    return f

def resultant_phi(phi,f):
    # Res(phi,f) = det(multiplication by f mod phi), phi monic. Bareiss.
    n=len(phi)-1
    # columns: x^i * f mod phi
    cols=[]
    for i in range(n):
        # poly x^i f, reduce mod phi
        p=[0]*(i+len(f))
        for j,c in enumerate(f): p[i+j]=c
        for k in range(len(p)-1,n-1,-1):
            c=p[k]
            if c:
                for j in range(n+1):
                    p[k-n+j]-=c*phi[j]
        cols.append((p+[0]*n)[:n])
    # matrix rows
    M=[[cols[j][i] for j in range(n)] for i in range(n)]
    # Bareiss fraction-free
    sign=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            sw=None
            for i in range(k+1,n):
                if M[i][k]!=0: sw=i; break
            if sw is None: return 0
            M[k],M[sw]=M[sw],M[k]; sign=-sign
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
            M[i][k]=0
        prev=M[k][k]
        if prev==0: return 0
    return sign*M[n-1][n-1]

def vp(n,p):
    if n==0: return None
    n=abs(n); v=0
    while n%p==0: n//=p; v+=1
    return v
