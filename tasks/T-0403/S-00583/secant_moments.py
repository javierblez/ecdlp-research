"""Verify fixed-sample secant moments using homogeneous lines, group arithmetic and subsets."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def points(p, a, b):
    return [(0,1,0)] + [(x,y,1) for x in range(p) for y in range(p)
                         if (y*y-x**3-a*x-b) % p == 0]


def edges(p, pts):
    lines = ([(1,B,C) for B in range(p) for C in range(p)] +
             [(0,1,C) for C in range(p)] + [(0,0,1)])
    triples = []
    for A, B, C in lines:
        incident = [i for i,(x,y,z) in enumerate(pts) if (A*x+B*y+C*z) % p == 0]
        if len(incident) == 3:
            triples.append(frozenset(incident))
    return triples


def add(P, Q, p, a):
    if not P[2] or not Q[2]:
        return Q if not P[2] else P
    x,y,_ = P
    X,Y,_ = Q
    if x == X and (y+Y) % p == 0:
        return (0,1,0)
    if P == Q:
        slope = (3*x*x+a)*pow(2*y,-1,p) % p
    else:
        slope = (Y-y)*pow(X-x,-1,p) % p
    xx = (slope*slope-x-X) % p
    return xx,(slope*(x-xx)-y) % p,1


def inc_prob(N, m, l):
    return Fraction(comb(m,l),comb(N,l)) if l <= m and l <= N else Fraction(0)


def check_curve(p, a, b):
    pts = points(p,a,b)
    N = len(pts)
    triples = edges(p,pts)
    doubles = [add(P,P,p,a) for P in pts]
    h = doubles.count(pts[0])
    flex = [add(P,Q,p,a) == pts[0] for P,Q in zip(pts,doubles)]
    f = sum(flex)
    assert all(not flag or P in doubles for P,flag in zip(pts,flex))
    deg = [sum(i in edge for edge in triples) for i in range(N)]
    for i, P in enumerate(pts):
        assert 2*deg[i] == N-h*(P in doubles)-2+2*flex[i]
    B = (N*N-3*N+2*f)//6
    A = sum(comb(z,2) for z in deg)
    assert 8*A == N*(N*N-8*N+14+h)+4*f*(N-2-h)
    overlaps = Counter(len(t & u) for t,u in combinations(triples,2))
    assert B == len(triples) and overlaps[1] == A and max(overlaps,default=0) <= 1
    D = comb(B,2)-A
    assert D == overlaps[0]
    masks = [sum(1 << v for v in edge) for edge in triples]
    sums = [0]*(N+1)
    sums2 = [0]*(N+1)
    for subset in range(1 << N):
        m = subset.bit_count()
        X = sum(subset & mask == mask for mask in masks)
        sums[m] += X
        sums2[m] += X*X
    witness = None
    for m in range(N+1):
        q3, q5, q6 = [inc_prob(N,m,l) for l in (3,5,6)]
        mean = B*q3
        second = mean + 2*A*q5 + 2*D*q6
        assert Fraction(sums[m],comb(N,m)) == mean
        assert Fraction(sums2[m],comb(N,m)) == second
        if (p,a,b,m) == (7,0,2,5):
            witness = {"N":N,"h":h,"f":f,"B":B,"A":A,"D":D,"m":m,
                       "mean":str(mean),"variance":str(second-mean*mean),
                       "independent_variance":str(B*q3*(1-q3))}
    return N, witness


def main():
    models = subsets = sizes = 0
    witness = None
    profiles = set()
    for p in (5,7):
        for a in range(p):
            for b in range(p):
                if (4*a**3+27*b*b) % p == 0:
                    continue
                N, example = check_curve(p,a,b)
                models += 1
                subsets += 1 << N
                sizes += N+1
                profiles.add(N)
                if example is not None:
                    witness = example
    print(json.dumps({"ok":True,"models":models,"subsets":subsets,"sample_sizes":sizes,
                      "tested_group_orders":sorted(profiles),"example":witness}))


if __name__ == "__main__":
    main()
