"""Independent exact support counts and small-prime energy moments."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def support_counts(r):
    C = [0] * 5
    incidence = [Counter() for _ in range(5)]
    orb = [min(x, r - x) for x in range(r)]
    for a in range(1, r):
        for b in range(1, r):
            for c in range(1, r):
                d = (a + b - c) % r
                if d:
                    key = tuple(sorted({orb[a], orb[b], orb[c], orb[d]}))
                    j = len(key)
                    C[j] += 1
                    if j >= 2:
                        for pair in combinations(key, 2):
                            incidence[j][pair] += 1
    M = (r - 1) // 2
    for a,b in combinations(range(1, M+1), 2):
        z2 = b == orb[(2*a) % r] or a == orb[(2*b) % r]
        z3 = b == orb[(3*a) % r] or a == orb[(3*b) % r]
        assert incidence[2][a,b] == 24 + 8*z3
        assert incidence[3][a,b] == 144 - 24*z2 - 48*z3
        assert incidence[4][a,b] == 48*(r-9) + 48*(z2+z3)
    return C


def energy(r, selected):
    S = [x for i in selected for x in (i, r - i)]
    counts = [0] * r
    for a in S:
        for b in S:
            counts[(a + b) % r] += 1
    return sum(v * v for v in counts)


def moments(r):
    M = (r - 1) // 2
    C = support_counts(r)
    assert C[1:] == [3*(r-1), (r-1)*(3*r-5),
                     6*(r-1)*(r-5), (r-1)*(r-5)*(r-7)]
    out = []
    for m in range(M + 1):
        n = 2 * m
        v = [energy(r, ss) for ss in combinations(range(1, M + 1), m)]
        mean = Fraction(sum(v), len(v))
        var = Fraction(sum(x * x for x in v), len(v)) - mean * mean
        prediction = sum(Fraction(C[j] * comb(m, j), comb(M, j))
                         for j in range(1, min(4, m) + 1))
        assert mean == prediction
        assert mean == 3*n*(n-1) + Fraction(n*(n-2)**3, r-3)
        out.append({"N": n, "mean": str(mean), "var": str(var),
                    "var_ratio": str(var * r / n**4) if n else None})
    return {"r": r, "support_counts": C, "moments": out}


if __name__ == "__main__":
    result = [moments(r) for r in (17, 19, 23, 29)]
    special = next(row for cell in result if cell["r"] == 23
                   for row in cell["moments"] if row["N"] == 10)
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True,
                                            "primes": [17,19,23,29],
                                            "r23_N10_mean": special["mean"],
                                            "r23_N10_var": special["var"],
                                            "cells": result},
                                            separators=(",", ":")))
