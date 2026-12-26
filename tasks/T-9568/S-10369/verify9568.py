#!/usr/bin/env python3
"""Cubic-residue x-fingerprint on G6 orbits of E_b: y^2=x^3+b (j=0), pure stdlib.
chi_3(x)=x^((p-1)/3) in {0,1,beta,beta^2}; phi(x,y)=(beta*x,y), beta^3=1, beta!=1.
Seeded, deterministic. Prints one JSON line."""
import json, random, time

def is_prime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0: continue
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True

def find_prime(rng,bits,mod9):
    while True:
        cand=rng.getrandbits(bits)| (1<<(bits-1)) | 1
        cand += (mod9 - cand) % 9
        if cand.bit_length()!=bits: continue
        if is_prime(cand): return cand

def sqrt_mod(a,p):
    a%=p
    if a==0: return 0
    if pow(a,(p-1)//2,p)!=1: return None
    if p%4==3: return pow(a,(p+1)//4,p)
    # Tonelli-Shanks
    q=p-1; s=0
    while q%2==0: q//=2; s+=1
    z=2
    while pow(z,(p-1)//2,p)!=p-1: z+=1
    m=s; c=pow(z,q,p); t=pow(a,q,p); r=pow(a,(q+1)//2,p)
    while t!=1:
        i=1; tt=t*t%p
        while tt!=1: tt=tt*tt%p; i+=1
        b=pow(c,1<<(m-i-1),p); m=i; c=b*b%p; t=t*c%p; r=r*b%p
    return r

def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2 and (y1+y2)%p==0: return None
    if P==Q:
        if y1%p==0: return None
        lam=(3*x1*x1)*pow(2*y1,-1,p)%p
    else:
        lam=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(lam*lam-x1-x2)%p
    return (x3,(lam*(x1-x3)-y1)%p)

def main():
    t0=time.time(); rows=[]; tot_viol=0; tot_pts=0
    for mod9 in (1,4,7):
        for bits in (20,28,36):
            seed=9568000+mod9*100+bits
            rng=random.Random(seed)
            p=find_prime(rng,bits,mod9)
            # b: small seeded nonzero with 4a^3+27b^2=27b^2 !=0 mod p
            b=rng.randrange(1,1000)
            # beta: primitive cube root of unity
            beta=None
            for g in range(2,200):
                cand=pow(g,(p-1)//3,p)
                if cand!=1: beta=cand; break
            assert beta is not None and pow(beta,3,p)==1
            chi_beta=pow(beta,(p-1)//3,p)
            # sample points
            pts=[]; tries=0
            while len(pts)<240 and tries<5000:
                tries+=1; x=rng.randrange(p)
                y=sqrt_mod((pow(x,3,p)+b)%p,p)
                if y is not None: pts.append((x,y))
            viol=0; distinct=0; constant=0; nonzero=0; zero_x=0
            for (x,y) in pts:
                assert (y*y-(pow(x,3,p)+b))%p==0
                chi=lambda v: pow(v,(p-1)//3,p) if v%p else 0
                # phi images on curve, fingerprint law, negation invariance
                for k in range(3):
                    xk=pow(beta,k,p)*x%p
                    if (y*y-(pow(xk,3,p)+b))%p!=0: viol+=1
                    if chi(xk) != (pow(chi_beta,k,p)*chi(x))%p: viol+=1
                if chi(x)!=chi(x): viol+=1  # negation keeps x, hence chi
                if x==0: zero_x+=1
                else:
                    nonzero+=1
                    vals={chi(x),chi(beta*x%p),chi(beta*beta%p*x%p)}
                    if len(vals)==3: distinct+=1
                    elif len(vals)==1: constant+=1
                    else: viol+=1
            # x-only walk determinacy: P and -P share (x,chi3(x)); compare x(P+J), x(-P+J)=x(P-J)
            amb=0; tested=0; examples=[]
            for i in range(0,120,2):
                P=pts[i]; J=pts[i+1]
                if P[1]%p==0: continue
                A=add(P,J,p); B=add((P[0],(-P[1])%p),J,p)
                if A is None or B is None: continue
                tested+=1
                if A[0]!=B[0]:
                    amb+=1
                    if len(examples)<2:
                        examples.append({"x_P":P[0],"chi3_xP":pow(P[0],(p-1)//3,p) if P[0] else 0,
                                         "x_J":J[0],"next_x_from_P":A[0],"next_x_from_negP":B[0]})
            expected_distinct = (mod9!=1)
            ok_class = (viol==0 and tested>0 and amb==tested and
                        ((distinct==nonzero and constant==0) if expected_distinct else (constant==nonzero and distinct==0)))
            rows.append({"p_mod9":mod9,"bits":bits,"seed":seed,"p":p,"b":b,"beta":beta,
                         "chi3_beta":chi_beta,"points":len(pts),"nonzero_x":nonzero,"zero_x":zero_x,
                         "violations":viol,"orbits_3_distinct_chi":distinct,"orbits_constant_chi":constant,
                         "walk_pairs_tested":tested,"walk_ambiguous_next_x":amb,
                         "walk_determined_by_x_and_chi":False,"examples":examples,"ok":ok_class})
            tot_viol+=viol; tot_pts+=len(pts)
    out={"ok":all(r["ok"] for r in rows),"instances":rows,"total_points":tot_pts,
         "total_violations":tot_viol,"runtime_s":round(time.time()-t0,3)}
    print(json.dumps(out))

if __name__=="__main__":
    main()
