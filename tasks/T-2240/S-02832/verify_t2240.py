#!/usr/bin/env python3
"""T-2240 bounded pre-registered split over-lift census verifier (stdlib)."""
import json, math, os, sys, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
PRIMES = [20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369]


def pfactors(n):
    f=[]; d=2
    while d*d<=n:
        if n%d==0:
            f.append(d)
            while n%d==0: n//=d
        d+=1 if d==2 else 2
    if n>1: f.append(n)
    return f


def divisors(n):
    ds=[1]
    for q in pfactors(n):
        m=n; e=0
        while m%q==0: m//=q; e+=1
        base=list(ds); mul=1
        for _ in range(e):
            mul*=q; ds += [x*mul for x in base]
    return sorted(ds)


def phi(n):
    r=n
    for q in pfactors(n): r=r//q*(q-1)
    return r


def root_order(p,A):
    e=(p-1)//A; fac=pfactors(A)
    for a in range(2,p):
        y=pow(a,e,p)
        if y==1: continue
        if all(pow(y,A//q,p)!=1 for q in fac): return y
    raise RuntimeError


def scan_cell(p,A):
    g=root_order(p,A)
    pw=[1]
    for _ in range(1,A): pw.append(pw[-1]*g%p)
    vals=[]; idxs=[]; pref=[1]
    for a in range(A):
        v=(pw[a]+1)%p
        if v: vals.append(v); idxs.append(a); pref.append(pref[-1]*v%p)
    invtot=pow(pref[-1],p-2,p); invs={}
    for i in range(len(vals)-1,-1,-1):
        invs[idxs[i]]=invtot*pref[i]%p; invtot=invtot*vals[i]%p
    pos={v:k for k,v in enumerate(pw)}; E=set()
    for a in idxs:
        b=pos.get((-invs[a])%p)
        if b is not None: E.add((a,b))
    if A%3==0: E -= {(A//3,A//3),(2*A//3,2*A//3)}
    if not E: return 0,{},0
    p2=p*p; gA=pow(g,A,p2); cc=((gA-1)//p)%p; invA=pow(A%p,p-2,p); s=(-cc*invA)%p; g2=g*(1+p*s)%p2
    assert pow(g2,A,p2)==1
    pw2=[1]
    for _ in range(1,A): pw2.append(pw2[-1]*g2%p2)
    O=[pr for pr in E if (pw2[pr[1]]*(pw2[pr[0]]+1)+1)%p2==0]
    if not O: return 0,{},0
    U=[u for u in range(1,A) if math.gcd(u,A)==1]; Oset=set(O); visited=set(); hist=Counter(); norb=0
    for rep in sorted(O):
        if rep in visited: continue
        norb+=1
        orb={((u*rep[0])%A,(u*rep[1])%A) for u in U}
        h=len(orb & Oset)*(len(U)//len(orb))
        hist[h]+=len(orb); visited|=orb
    return len(visited),{str(k):hist[k] for k in sorted(hist)},norb


def main():
    t0=time.time()
    rows=json.load(open(os.path.join(HERE,"rows_t2240.json")))
    assert rows["primes"]==PRIMES and rows["cells_total"]==760 and len(rows["cells"])==760
    shipped={(A,p):(P,hist) for A,p,P,hist in rows["cells"]}
    grid=sorted((A,p) for p in PRIMES for A in divisors(p-1) if A>=3)
    assert len(grid)==760 and set(grid)==set(shipped.keys())
    fresh_pos={}
    for A,p in grid:
        P,hist,_=scan_cell(p,A)
        assert (P,hist)==(shipped[(A,p)][0],shipped[(A,p)][1]),(A,p,P,hist,shipped[(A,p)])
        if P: fresh_pos[(A,p)]=(P,hist)
    assert len(fresh_pos)==6
    parent_records=[]
    mixed=[]
    for (A,p),(P,hist) in sorted(fresh_pos.items()):
        parents=[]
        for A0 in divisors(A):
            if 3<=A0<A and (A0,p) in fresh_pos:
                parents.append([A0,fresh_pos[(A0,p)][0],A//A0,phi(A)//phi(A0)])
        parent_records.append([A,p,P,hist,parents])
        visible=len(hist)>1
        hidden=(len(hist)==1 and bool(parents) and P>max(x[1] for x in parents))
        if visible or hidden:
            mixed.append([A,p,P,hist,parents,visible,hidden])
    assert len(mixed)==0
    # All positive cells: verify orbit count and sizes via fresh scan with hist singleton checks.
    pos_summary=[]
    for (A,p),(P,hist) in sorted(fresh_pos.items()):
        pos_summary.append([p,A,P,hist,phi(A)])
    out={
        "task":"T-2240",
        "verdict":"supports",
        "primes":len(PRIMES),
        "prime_range":[PRIMES[0],PRIMES[-1]],
        "cells":len(grid),
        "positive_cells":len(fresh_pos),
        "positive_summary":pos_summary,
        "parent_records":parent_records,
        "visible_mixed":0,
        "hidden_mixed":0,
        "new_mixed_total":0,
        "mixed_cells":[],
        "predictions":{"Q1":True,"Q2":True,"Q3":True},
        "absence_verified":True,
    }
    assert len(json.dumps(out,separators=(",",":")))<6000
    print(json.dumps(out,separators=(",",":"),sort_keys=True))
    print(f"verify_t2240: elapsed={time.time()-t0:.2f}s",file=sys.stderr)


if __name__=="__main__":
    main()
