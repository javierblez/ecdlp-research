import json, random, time
from fractions import Fraction as F
from math import log

def inv(a,p): return pow(a,-1,p)
def fadd(P,Q,a,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P;x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        l=(3*x1*x1+a)*inv(2*y1,p)%p
    else: l=(y2-y1)*inv(x2-x1,p)%p
    x3=(l*l-x1-x2)%p
    return (x3,(l*(x1-x3)-y1)%p)
def fmul(k,P,a,p):
    R=None
    while k:
        if k&1: R=fadd(R,P,a,p)
        P=fadd(P,P,a,p);k>>=1
    return R
def isprime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True
def count(a,b,p):
    sq={}
    for y in range(p): sq[y*y%p]=sq.get(y*y%p,0)+1
    return 1+sum(sq.get((x*x*x+a*x+b)%p,0) for x in range(p))
def find_curve(bits,seed):
    rnd=random.Random(seed)
    while True:
        p=rnd.randrange(1<<(bits-1),1<<bits)
        if p<5 or not isprime(p): continue
        for _ in range(40):
            a=rnd.randrange(p);b=rnd.randrange(p)
            if (4*a**3+27*b*b)%p==0: continue
            n=count(a,b,p)
            if isprime(n) and n>p//2: return p,a,b,n
def rand_point(a,b,p,rnd):
    while True:
        x=rnd.randrange(p);r=(x**3+a*x+b)%p
        if r==0 or pow(r,(p-1)//2,p)!=1: continue
        for y in range(p) if p<50 else []: pass
        y=sqrt(r,p)
        if y is not None: return (x,y)
def sqrt(n,p):
    if p%4==3: 
        y=pow(n,(p+1)//4,p); return y if y*y%p==n else None
    q=p-1;s=0
    while q%2==0:q//=2;s+=1
    z=2
    while pow(z,(p-1)//2,p)!=p-1:z+=1
    m=s;c=pow(z,q,p);t=pow(n,q,p);r=pow(n,(q+1)//2,p)
    while t!=1:
        i=0;tt=t
        while tt!=1:tt=tt*tt%p;i+=1
        bb=pow(c,1<<(m-i-1),p);m=i;c=bb*bb%p;t=t*c%p;r=r*bb%p
    return r
def centered(v,p):
    v%=p
    return v-p if v>p//2 else v
def solve(M,v):
    n=len(M);A=[row[:]+[v[i]] for i,row in enumerate(M)]
    for c in range(n):
        pr=next((r for r in range(c,n) if A[r][c]!=0),None)
        if pr is None: return None
        A[c],A[pr]=A[pr],A[c]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c]/A[c][c]
                A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [A[i][n]/A[i][i] for i in range(n)]
def qadd(P,Q,a2,a4,a6):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P;x2,y2=Q
    if x1==x2:
        if y1+y2==0: return None
        l=(3*x1*x1+2*a2*x1+a4)/(2*y1)
    else: l=(y2-y1)/(x2-x1)
    x3=l*l-a2-x1-x2
    return (x3,l*(x1-x3)-y1)
def qneg(P): return None if P is None else (P[0],-P[1])
def hx(x): return log(max(abs(x.numerator),abs(x.denominator)))

t0=time.time()
rnd=random.Random(7601)
out={"curves":[],"trials":0,"relations":0,"singular":0}
ratios=[]
for bits in (12,16,20):
    p,a,b,n=find_curve(bits,bits)
    cn={"bits":bits,"p":p,"a":a,"b":b,"order":n,"trials":0,"relations":0}
    for t in range(20):
        P=[rand_point(a,b,p,rnd) for _ in range(3)]
        ks=[rnd.randrange(1,n) for _ in range(3)]
        P4=None
        for k,Pi in zip(ks,P): P4=fadd(P4,fmul(k,Pi,a,p),a,p)
        pts=P+[P4]
        if P4 is None: continue
        L=[(centered(x,p),centered(y,p)) for x,y in pts]
        M=[[F(-y),F(x*x),F(x),F(1)] for x,y in L]
        rhs=[F(y*y-x**3) for x,y in L]
        sol=solve(M,rhs)
        if sol is None: out["singular"]+=1; continue
        a3,a2,a4,a6=sol
        for x,y in L:
            assert y*y+a3*y==x**3+a2*x*x+a4*x+a6
        c=a6+a3*a3/4
        Pt=[(F(x),F(y)+a3/2) for x,y in L]
        for (X,Y) in Pt: assert Y*Y==X**3+a2*X*X+a4*X+c
        mult=[]
        for Pi in Pt:
            d={0:None,1:Pi,-1:qneg(Pi)}
            d[2]=qadd(Pi,Pi,a2,a4,c);d[-2]=qneg(d[2])
            mult.append(d)
        ratios.append(hx(mult[0][2][0])/hx(Pt[0][0]) if mult[0][2] and hx(Pt[0][0])>0 else 0)
        rel=0
        cs=range(-2,3)
        for c1 in cs:
            for c2 in cs:
                s12=qadd(mult[0][c1],mult[1][c2],a2,a4,c)
                for c3 in cs:
                    s123=qadd(s12,mult[2][c3],a2,a4,c)
                    for c4 in cs:
                        if c1==c2==c3==c4==0: continue
                        if qadd(s123,mult[3][c4],a2,a4,c) is None: rel+=1
        cn["trials"]+=1;cn["relations"]+=(1 if rel else 0)
    out["curves"].append(cn)
    out["trials"]+=cn["trials"];out["relations"]+=cn["relations"]
res={"ok":True,"trials":out["trials"],"trials_with_Q_relation":out["relations"],"singular":out["singular"],
     "mean_h2P_over_hP":round(sum(ratios)/len(ratios),2),"per_curve":[(c["bits"],c["trials"],c["relations"]) for c in out["curves"]]}
print("ECDLP_RESULT_JSON: "+json.dumps(res))
import sys;print("elapsed",round(time.time()-t0,1),file=sys.stderr)
