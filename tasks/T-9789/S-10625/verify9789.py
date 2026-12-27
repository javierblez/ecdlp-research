import json, math
CURVES=[(4001,27,4019),(8009,77,7919),(12007,28,12043),(16001,26,15859)]
def is_prime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1 if i==2 else 2
    return True
def legendre(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2 and (y1+y2)%p==0: return None
    if P==Q: lam=(3*x1*x1+1)*pow(2*y1,-1,p)%p
    else: lam=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(lam*lam-x1-x2)%p; y3=(lam*(x1-x3)-y1)%p
    return (x3,y3)
def mul(n,P,p):
    R=None
    while n:
        if n&1: R=add(R,P,p)
        P=add(P,P,p); n>>=1
    return R

# sanity: Q formula equals S3(x,x+1,xR) definition (deterministic grid)
for (p,b,r) in CURVES:
    for x1 in range(0,p,997):
        for x3 in range(0,p,991):
            x2=x1+1
            S3=((x1-x2)**2*x3**2-2*((x1+x2)*(x1*x2+1)+2*b)*x3+(x1*x2-1)**2-4*b*(x1+x2))%p
            Q=((x1*x1+x1-1)**2-2*x3*(2*x1+1)*(x1*x1+x1+1)-4*b*(2*x1+1)-4*b*x3+x3*x3)%p
            assert S3==Q
rows=[]; viol=0; twist_viol=0
for (p,b,r) in CURVES:
    assert is_prime(p) and is_prime(r)
    assert (4+27*b*b)%p!=0
    # base point smallest x, 0<y<p/2
    P=None
    for x in range(p):
        rhs=(x*x*x+x+b)%p
        if legendre(rhs,p)==1:
            y=pow(rhs,(p+1)//4,p) if p%4==3 else None
            if y is None or y*y%p!=rhs:
                # generic sqrt search (small p)
                y=next(yy for yy in range(1,p) if yy*yy%p==rhs)
            if y>p//2: y=p-y
            P=(x,y); break
    assert P and mul(r,P,p) is None and P is not None  # exact order r (prime)
    # precompute A,B: Q(x1)=A[x1]+B[x1]*xR+xR^2 (mod p), a=1
    A=[];B=[];chi1=[];chi2=[]
    for x in range(p):
        t=(x*x+x-1)%p
        A.append((t*t-4*b*(2*x+1))%p)
        B.append((-2*(2*x+1)*(x*x+x+1)-4*b)%p)
        chi1.append(legendre(x*x*x+x+b,p))
        x2=x+1
        chi2.append(legendre(x2*x2*x2+x2+b,p))
    M=0;V=0;zeros=0
    R=None
    for k in range(1,501):
        R=add(R,P,p); xR=R[0]; c=xR*xR%p
        for x in range(p):
            if (A[x]+B[x]*xR+c)%p==0:
                M+=1
                c1,c2=chi1[x],chi2[x]
                if c1==0 or c2==0: zeros+=1
                # twist symmetry: same character, or zero counts as lift
                if not (c1==c2 or c1==0 or c2==0): twist_viol+=1
                if c1>=0 and c2>=0: V+=1
    f=V/M if M else 0.0
    z=2*(f-0.5)*math.sqrt(M) if M else 0.0
    rows.append({"p":p,"b":b,"r":r,"P":list(P),"M":M,"V":V,"mean_roots":M/500,"f":round(f,6),"z":round(z,4),"zero_rhs_roots":zeros})
hits=sum(1 for row in rows if abs(row["z"])>3)
print(json.dumps({"ok":twist_viol==0,"curves":rows,"twist_violations":twist_viol,"curves_abs_z_gt_3":hits,"threshold_met":hits>=3}))
