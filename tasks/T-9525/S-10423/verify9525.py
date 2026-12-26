#!/usr/bin/env python3
"""T-9525 spot-check: phi-orbit partition of 3-torsion on j=0 curves over
toy fields F_p, p = 1 mod 3. Enumerates full group law, finds points of
order exactly 3, checks: x=0 or x^3=-4b; phi(x,y)=(beta*x,y) fixes exactly
the x=0 points; remaining orbits have size 3, constant y, x-coords exactly
the roots of X^3=-4b. Prints JSON + final {"ok": true}."""
import json

def add(Pt, Qt, p, b):
    if Pt is None: return Qt
    if Qt is None: return Pt
    x1,y1=Pt; x2,y2=Qt
    if x1==x2 and (y1+y2)%p==0: return None
    if Pt==Qt: lam=(3*x1*x1)*pow(2*y1,-1,p)%p
    else: lam=(y2-y1)*pow((x2-x1)%p,-1,p)%p
    x3=(lam*lam-x1-x2)%p
    return (x3,(lam*(x1-x3)-y1)%p)

def order(Pt,p,b):
    R=None
    for i in range(1,10000):
        R=add(R,Pt,p,b)
        if R is None: return i
    raise AssertionError

def main():
    cases=[]
    total3=0; fixed=0; orbits3=0; viol=0
    for p in [7,13,19,31,37,43,61,73]:
        assert p%3==1
        beta=[t for t in range(p) if t!=1 and (t*t+t+1)%p==0][0]
        for b in range(1,p):
            pts=[(x,y) for x in range(p) for y in range(p) if (y*y-x**3-b)%p==0]
            tors=[Pt for Pt in pts if order(Pt,p,b)==3]
            total3+=len(tors)
            seen=set(); case_orbits=[]
            for Pt in tors:
                x,y=Pt
                if not (x==0 or (x**3+4*b)%p==0): viol+=1
                if Pt in seen: continue
                orb=[]; cur=Pt
                for _ in range(3):
                    orb.append(cur); seen.add(cur)
                    cur=(beta*cur[0]%p,cur[1])
                assert cur==Pt
                uniq=list(dict.fromkeys(orb))
                case_orbits.append(len(uniq))
                if len(uniq)==1:
                    fixed+=1
                    if x!=0: viol+=1
                elif len(uniq)==3:
                    orbits3+=1
                    if len({q[1] for q in uniq})!=1: viol+=1
                    roots={t for t in range(p) if (t**3+4*b)%p==0}
                    if {q[0] for q in uniq}!=roots: viol+=1
                else: viol+=1
            if tors: cases.append({"p":p,"b":b,"beta":beta,"n_3tors":len(tors),
                                   "orbit_sizes":sorted(case_orbits)})
    out={"primes":[7,13,19,31,37,43,61,73],"curves_with_3tors":len(cases),
         "total_3torsion_points":total3,"phi_fixed_points":fixed,
         "size3_orbits":orbits3,"violations":viol,
         "example_full":next((c for c in cases if c["n_3tors"]==8),None)}
    print(json.dumps(out))
    print(json.dumps({"ok": viol==0 and total3==fixed+3*orbits3}))

if __name__=="__main__": main()
