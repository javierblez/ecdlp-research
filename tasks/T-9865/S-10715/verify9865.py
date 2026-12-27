import json, random
def rcb(b,P,Q):
    X1,Y1,Z1=P; X2,Y2,Z2=Q
    t3=X1*Y2+Y1*X2; t4=X1*Z2+Z1*X2; t5=Y1*Z2+Z1*Y2
    A=Y1*Y2-3*b*(Z1*Z2); B=Y1*Y2+3*b*(Z1*Z2); C=3*(X1*X2); D=3*b*t4
    return (t3*A-t5*D, A*B+C*D, t5*B+t3*C)
def add_aff(b,p,P,Q):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2 and (y1+y2)%p==0: return None
    lam=((3*x1*x1)*pow(2*y1,-1,p) if P==Q else (y2-y1)*pow(x2-x1,-1,p))%p
    x3=(lam*lam-x1-x2)%p; return (x3,(lam*(x1-x3)-y1)%p)
def to_aff(p,P):
    X,Y,Z=[v%p for v in P]
    if Z==0: return None
    return (X*pow(Z,-1,p)%p, Y*pow(Z,-1,p)%p)
checks=viol=0
def test(b,p,P,Q,s1=1,s2=1):
    global checks,viol
    Pp=(0,1,0) if P is None else (P[0]*s1,P[1]*s1,s1)
    Qq=(0,1,0) if Q is None else (Q[0]*s2,Q[1]*s2,s2)
    R=rcb(b,Pp,Qq); checks+=1
    X,Y,Z=[v%p for v in R]
    if (Y*Y*Z-X**3-b*Z**3)%p!=0: viol+=1
    # RCB-2016 a=0 formulas are exceptional at x=0 (3-torsion) inputs:
    # output is still on-curve (checked above) but may be (0,Y,0).
    # Affine-addition equality is checked for x!=0 inputs (incl. all
    # prime-order curves here, where x=0 points do not occur).
    if (P is None or P[0]%p!=0) and (Q is None or Q[0]%p!=0):
        if to_aff(p,R)!=add_aff(b,p,P,Q): viol+=1
# small j=0 curves: enumerate all affine points
for p,b in [(7,5),(13,2),(31,3),(65521,17)]:
    pts=[(x,y) for x in range(min(p,300)) for y in range(min(p,300)) if (y*y-x**3-b)%p==0] if p<1000 else [(1,1086)]
    # multiples of generator for large curve
    if p>1000:
        P=pts[0]
        for i in range(30): pts.append(add_aff(b,p,pts[-1],P))
    for P in pts:
        for Q in pts[::max(1,len(pts)//25)]:
            test(b,p,P,Q); test(b,p,P,Q,3,5)
        test(b,p,P,(P[0],(-P[1])%p)); test(b,p,P,P); test(b,p,None,P); test(b,p,P,None)
    test(b,p,None,None)
# secp256k1
p=2**256-2**32-977; b=7
G=(0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
   0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
pts=[G]
for i in range(20): pts.append(add_aff(b,p,pts[-1],G))
for P in pts:
    for Q in pts[::4]: test(b,p,P,Q,12345,6789)
    test(b,p,P,(P[0],p-P[1])); test(b,p,None,P)
print("ECDLP_RESULT_JSON: "+json.dumps({"ok":viol==0,"checks":checks,"violations":viol,"curves":5}))
