import json, math, random
from math import isqrt

def is_prime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True

def aff_add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P;x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        l=3*x1*x1*pow(2*y1,-1,p)%p
    else:
        l=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(l*l-x1-x2)%p
    return (x3,(l*(x1-x3)-y1)%p)

def aff_mul(k,P,p):
    R=None
    while k:
        if k&1: R=aff_add(R,P,p)
        P=aff_add(P,P,p);k>>=1
    return R

def bsgs_order(b,p,rng):
    w=isqrt(4*p)+2;lo=p+1-w;span=2*w;s=isqrt(span)+1
    def rp():
        while True:
            x=rng.randrange(p);f=(x**3+b)%p
            if f and pow(f,(p-1)//2,p)==1: return (x,pow(f,(p+1)//4,p))
    cs=None
    for _ in range(8):
        P=rp()
        baby={};R=None
        for j in range(s):
            baby.setdefault(R,[]).append(j);R=aff_add(R,P,p)
        sP=aff_mul(s,P,p);nsP=None if sP is None else (sP[0],(-sP[1])%p)
        lP=aff_mul(lo,P,p);G=None if lP is None else (lP[0],(-lP[1])%p);out=set();i=0
        while i*s<=span:
            for j in baby.get(G,()):
                if i*s+j<=span: out.add(lo+i*s+j)
            G=aff_add(G,nsP,p);i+=1
        cs=out if cs is None else cs&out
        if len(cs)==1:
            N=next(iter(cs))
            if aff_mul(N,P,p) is None: return N,rp
    return None,rp

class ProjZ:
    def __init__(self,p,b):
        self.p=p;self.m=p*p;self.b3=3*b%(p*p)
    def add(self,A,B):
        m=self.m;b3=self.b3
        X1,Y1,Z1=A;X2,Y2,Z2=B
        t0=X1*X2%m;t1=Y1*Y2%m;t2=Z1*Z2%m
        t3=(X1+Y1)*(X2+Y2)%m;t4=(t0+t1)%m;t3=(t3-t4)%m
        t4=(Y1+Z1)*(Y2+Z2)%m;X3=(t1+t2)%m;t4=(t4-X3)%m
        X3=(X1+Z1)*(X2+Z2)%m;Y3=(t0+t2)%m;Y3=(X3-Y3)%m
        X3=(t0+t0)%m;t0=(X3+t0)%m;t2=b3*t2%m
        Z3=(t1+t2)%m;t1=(t1-t2)%m;Y3=b3*Y3%m
        X3=t4*Y3%m;t2=t3*t1%m;X3=(t2-X3)%m
        Y3=Y3*t0%m;t1=t1*Z3%m;Y3=(t1+Y3)%m
        t0=t0*t3%m;Z3=Z3*t4%m;Z3=(Z3+t0)%m
        return (X3,Y3,Z3)
    def ident(self): return (0,1,0)
    def mul(self,k,A):
        R=self.ident()
        while k:
            if k&1: R=self.add(R,A)
            A=self.add(A,A);k>>=1
        return R
    def to_aff(self,A):
        X,Y,Z=A
        if Z%self.p==0: return None
        zi=pow(Z,-1,self.m)
        return (X*zi%self.m,Y*zi%self.m)
    def on_curve(self,A,b):
        X,Y,Z=A;m=self.m
        return (Y*Y*Z-(X**3+b*Z**3))%m==0
    def psi(self,A):
        X,Y,Z=A;p=self.p
        assert X%p==0 and Z%p==0 and Y%p!=0
        return (-(X//p)*pow(Y,-1,p))%p

def lift(Z,x0,y0,delta,b):
    p=Z.p;m=Z.m
    x=(x0+delta*p)%m
    f=(x**3+b)%m
    t=((f-y0*y0)//p)*pow(2*y0,-1,p)%p
    y=(y0+t*p)%m
    return (x,y,1)

def cube_roots(mod):
    g=2
    while pow(g,(mod-1)//3,mod)==1: g+=1
    w=pow(g,(mod-1)//3,mod)
    return w,w*w%mod

def run_curve(p,b,r,x0,y0,rng,name):
    Z=ProjZ(p,b);m=Z.m
    P0=(x0,y0,1)
    res=dict(name=name,p_bits=p.bit_length(),r_bits=r.bit_length())
    P0l=lift(Z,x0,y0,0,b)
    assert Z.on_curve(P0l,b)
    ar=Z.mul(r,P0l)
    res['rP0_in_kernel']=bool(ar[0]%p==0 and ar[2]%p==0 and ar[1]%p!=0)
    psi0=Z.psi(ar)
    inv2y=pow(2*y0,-1,p)
    match=0;onc=True
    for _ in range(20):
        d=rng.randrange(p)
        Pd=lift(Z,x0,y0,d,b)
        onc=onc and Z.on_curve(Pd,b)
        v=Z.psi(Z.mul(r,Pd))
        match+=(v==(psi0+r*inv2y*d)%p)
    res['shift_law_matches']=match;res['shift_law_total']=20;res['lifts_on_curve']=bool(onc)
    dcan=(-2*y0*pow(r,-1,p)*psi0)%p
    Pcan=lift(Z,x0,y0,dcan,b)
    res['psi_rPcan_zero']=Z.psi(Z.mul(r,Pcan))==0
    proj=Z.mul(p*pow(p,-1,r)%(p*r),P0l)
    sz=Z.to_aff(proj)
    res['sz_projector_equals_Pcan']=bool(sz==(Pcan[0],Pcan[1]))
    res['rPcan_is_identity_mod_p2']=Z.mul(r,Pcan)[0]%m==0 and Z.mul(r,Pcan)[2]%m==0
    w1,w2=cube_roots(p);l1,l2=cube_roots(r)
    eq=False;psi_eq=False;found=False
    for w in (w1,w2):
        for lam in (l1,l2):
            T=Z.mul(lam,P0l);Ta=Z.to_aff(T)
            if Ta is not None and Ta[0]%p==w*x0%p and Ta[1]%p==y0:
                found=True
                wt=pow(w,p,m)
                assert pow(wt,3,m)==1
                def phit(A): return (wt*A[0]%m,A[1],A[2])
                psi_eq=(Z.psi(phit(ar))==(w*psi0)%p)
                lamP=Z.mul(lam,Pcan)
                eq=(Z.to_aff(phit(Pcan))==Z.to_aff(lamP))
    res['lambda_beta_pair_found']=found
    res['cm_psi_equivariance']=bool(psi_eq)
    res['cm_section_equivariance']=bool(eq)
    ok=(res['rP0_in_kernel'] and match==20 and res['lifts_on_curve'] and res['psi_rPcan_zero'] and res['sz_projector_equals_Pcan'] and found and psi_eq and eq)
    res['ok']=bool(ok)
    return res

def group_law_sanity(p,b,P,rng):
    Z=ProjZ(p,b)
    ok=True
    for _ in range(30):
        i=rng.randrange(2,200);j=rng.randrange(2,200)
        Ai=Z.mul(i,(P[0],P[1],1));Aj=Z.mul(j,(P[0],P[1],1))
        S=Z.add(Ai,Aj)
        ref=aff_mul(i+j,P,p)
        sa=Z.to_aff(S)
        ok=ok and ((sa[0]%p,sa[1]%p)==ref)
    Ai=Z.mul(5,(P[0],P[1],1));Aj=Z.mul(7,(P[0],P[1],1));Ak=Z.mul(11,(P[0],P[1],1))
    ass=Z.to_aff(Z.add(Z.add(Ai,Aj),Ak))==Z.to_aff(Z.add(Ai,Z.add(Aj,Ak)))
    return bool(ok and ass)

def main():
    rng=random.Random(87601)
    rows=[]
    Ps=2**256-2**32-977
    n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G=(0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
       0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
    sanity=[group_law_sanity(Ps,7,G,rng)]
    rows.append(run_curve(Ps,7,n,G[0],G[1],rng,'secp256k1'))
    cnt=0
    while cnt<10:
        p=rng.randrange(1<<19,1<<20)|3
        if p%12!=7 or not is_prime(p): continue
        b=rng.randrange(1,p)
        r,rp=bsgs_order(b,p,rng)
        if not r or not is_prime(r) or r==p or r<5: continue
        P=rp()
        if aff_mul(r,P,p) is not None: continue
        sanity.append(group_law_sanity(p,b,P,rng))
        rows.append(run_curve(p,b,r,P[0],P[1],rng,'j0_20bit_%d'%cnt))
        cnt+=1
    total_matches=sum(x['shift_law_matches'] for x in rows)
    out=dict(ok=bool(all(x['ok'] for x in rows) and all(sanity)),curves=len(rows),shift_law_matches=total_matches,shift_law_total=sum(x['shift_law_total'] for x in rows),
      sz_equal=sum(x['sz_projector_equals_Pcan'] for x in rows),psi_zero=sum(x['psi_rPcan_zero'] for x in rows),
      cm_psi=sum(x['cm_psi_equivariance'] for x in rows),cm_section=sum(x['cm_section_equivariance'] for x in rows),group_law_sanity_ok=bool(all(sanity)),
      per_curve=[{k:v for k,v in x.items() if k in('name','p_bits','ok')} for x in rows],no_sub_sqrt_claim=True)
    print('ECDLP_RESULT_JSON: '+json.dumps(out))
main()
