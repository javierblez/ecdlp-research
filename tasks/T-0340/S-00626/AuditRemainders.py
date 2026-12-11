"""Macaulay matrices of the actual universal monic remainder over F_p."""

import json
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb


@lru_cache(maxsize=None)
def monomials(m,d):
    """Monomials of weighted degree d with variable weights 1,...,m."""
    if not m:
        return ((),) if d==0 else ()
    return tuple(e+(j,) for j in range(d//m+1)
                 for e in monomials(m-1,d-m*j))


@lru_cache(maxsize=None)
def remainder(m,c):
    """Coefficients of X^(m+c) modulo X^m+a_1 X^(m-1)+...+a_m over Z."""
    r=[Counter() for _ in range(m)]
    r[0][(0,)*m]=1
    for _ in range(m+c):
        lead=r[-1]
        r=[Counter()]+r[:-1]
        for i in range(m):
            for mon,coeff in lead.items():
                t=list(mon)
                t[i]+=1
                r[m-1-i][tuple(t)]-=coeff
    return tuple((m+c-j,dict((k,v) for k,v in poly.items() if v))
                 for j,poly in enumerate(r))


@lru_cache(maxsize=None)
def rectangle(m,c):
    return Counter(map(sum,combinations_with_replacement(range(c+1),m)))


def reduce_row(row,basis,p):
    while row:
        j=min(row)
        if j not in basis:
            break
        x=row[j]
        for i,y in basis[j].items():
            val=(row.get(i,0)-x*y)%p
            if val:
                row[i]=val
            else:
                row.pop(i,None)
    return row


def insert(row,basis,p):
    reduce_row(row,basis,p)
    if row:
        j=min(row)
        inv=pow(row[j],-1,p)
        basis[j]={i:v*inv%p for i,v in row.items()}


def build(m,p,d,relations):
    mons=monomials(m,d)
    indices={e:i for i,e in enumerate(mons)}
    basis={}
    for degree,poly in relations:
        if degree>d:
            continue
        for multiple in monomials(m,d-degree):
            row={indices[tuple(x+y for x,y in zip(e,multiple))]:a%p
                 for e,a in poly.items() if a%p}
            insert(row,basis,p)
    return indices,basis


def audit(m,c,p,stats):
    ordinary=rectangle(m,c)
    assert sum(ordinary.values())==comb(m+c,c)
    relations=remainder(m,c)
    series=[[] for _ in range(c+3)]
    for d in range(m*c+m+1):
        loc,basis=build(m,p,d,relations)
        h=len(loc)-len(basis)
        assert h==ordinary[d],(m,c,p,d,h)
        stats['ordinary_pieces']+=1
        for q in range(c+3):
            extended=basis.copy()
            # a_m^q times every available monomial, no input Hilbert formula.
            for mon,j in loc.items():
                if mon[-1]>=q:
                    insert({j:1},extended,p)
            actual=len(loc)-len(extended)
            shifted=rectangle(m,c-q)[d-m*q] if q<=c else 0
            assert actual==ordinary[d]-shifted,(m,c,p,d,q,actual)
            series[q].append(actual)
            stats['power_quotient_pieces']+=1
            # Direct generator membership for a_m^q * I_(m,c-q) in I_(m,c).
            if q<=c:
                for degree,poly in remainder(m,c-q):
                    if degree+m*q!=d:
                        continue
                    row={loc[e[:-1]+(e[-1]+q,)]:v%p for e,v in poly.items() if v%p}
                    assert not reduce_row(row,basis,p)
                    stats['colon_generator_inclusions']+=1
    for q,h in enumerate(series):
        assert sum(h)==comb(m+c,c)-(comb(m+c-q,m) if q<=c else 0)
        assert h[-m:]==[0]*m
    stats['ordinary_models']+=1
    stats['power_quotient_models']+=len(series)
    if (m,c,p)==(3,3,2):
        return {q:h[:m*c+1] for q,h in enumerate(series)}


def main():
    stats=Counter()
    example=None
    for p in (2,3,5,7):
        for m,cmax in [(1,5),(2,6),(3,5),(4,3)]:
            for c in range(cmax+1):
                result=audit(m,c,p,stats)
                if result:
                    example=result
    print(json.dumps(dict(stats=stats,example_m3_c3_p2=example)))


if __name__=='__main__':
    main()
