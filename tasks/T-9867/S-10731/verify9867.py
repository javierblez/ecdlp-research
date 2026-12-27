import json,random
def add(b,X1,Y1,Z1,X2,Y2,Z2,p):
    X3=((X1*Y2+Y1*X2)*(Y1*Y2-3*b*Z1*Z2)-(Y1*Z2+Z1*Y2)*(3*b*(X1*Z2+Z1*X2)))%p
    Y3=((Y1*Y2-3*b*Z1*Z2)*(Y1*Y2+3*b*Z1*Z2)+9*b*X1*X2*(X1*Z2+Z1*X2))%p
    Z3=((Y1*Z2+Z1*Y2)*(Y1*Y2+3*b*Z1*Z2)+(X1*Y2+Y1*X2)*(3*X1*X2))%p
    return X3,Y3,Z3
def beta_of(p):
    for g in range(2,500):
        c=pow(g,(p-1)//3,p)
        if c!=1: return c
    raise RuntimeError
def rand_point(b,p,rng):
    while True:
        x=rng.randrange(p); rhs=(x**3+b)%p
        if rhs==0: return x,0
        if pow(rhs,(p-1)//2,p)==1:
            y=pow(rhs,(p+1)//4,p) if p%4==3 else None
            if y is None:  # Tonelli-Shanks generic fallback via brute for small p
                y=next(yy for yy in range(p) if yy*yy%p==rhs)
            assert y*y%p==rhs
            return x,y
def run(p,b,label,rng):
    beta=beta_of(p); assert (beta*beta+beta+1)%p==0
    bad=0; checks=0
    for _ in range(1500):  # arbitrary triples, incl Z=0
        v=[rng.randrange(p) for _ in range(6)]; X1,Y1,Z1,X2,Y2,Z2=v
        X3,Y3,Z3=add(b,*v,p); checks+=2
        if add(b,beta*X1%p,Y1,Z1,beta*X2%p,Y2,Z2,p)!=(beta*X3%p,Y3,Z3): bad+=1
        if add(b,-beta*X1%p,Y1,-Z1%p,-beta*X2%p,Y2,-Z2%p,p)!=(-beta*X3%p,Y3,-Z3%p): bad+=1
    for i in range(600):  # on-curve, scalings, doubling, inverses
        x1,y1=rand_point(b,p,rng)
        if i%3==0: x2,y2=x1,y1
        elif i%3==1: x2,y2=x1,(-y1)%p
        else: x2,y2=rand_point(b,p,rng)
        z1,z2=rng.randrange(1,p),rng.randrange(1,p)
        P=(x1*z1%p,y1*z1%p,z1); Q=(x2*z2%p,y2*z2%p,z2)
        X3,Y3,Z3=add(b,*P,*Q,p); checks+=3
        if (Y3*Y3*Z3-(X3**3+b*Z3**3))%p!=0: bad+=1
        if add(b,beta*P[0]%p,P[1],P[2],beta*Q[0]%p,Q[1],Q[2],p)!=(beta*X3%p,Y3,Z3): bad+=1
        if add(b,-beta*P[0]%p,P[1],-P[2]%p,-beta*Q[0]%p,Q[1],-Q[2]%p,p)!=(-beta*X3%p,Y3,-Z3%p): bad+=1
        if (y1*y1-((beta*x1%p)**3+b))%p!=0: bad+=1
    return {"label":label,"p_bits":p.bit_length(),"b":b,"checks":checks,"bad":bad}
rng=random.Random(9867)
rows=[run(2**256-2**32-977,7,"secp256k1",rng),run(1009,11,"prime-order j0 p=1009 b=11 r=967",rng)]
# certify r=967 by naive count
cnt=1+sum(1 if (x**3+11)%1009==0 else 2 if pow((x**3+11)%1009,504,1009)==1 else 0 for x in range(1009))
res={"ok":all(r["bad"]==0 for r in rows) and cnt==967,"violations":sum(r["bad"] for r in rows),
     "checks":sum(r["checks"] for r in rows),"count_p1009_b11":cnt,"curves":rows}
print("ECDLP_RESULT_JSON: "+json.dumps(res,sort_keys=True))
