"""Explore exact fixed-size energy variances via support incidence moments."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
import json
import sys


def pair_support_weights(r):
    weights = {2: Counter(), 3: Counter(), 4: Counter()}
    for a in range(1, r):
        for b in range(1, r):
            for c in range(1, r):
                d = (-a - b - c) % r
                if d == 0:
                    continue
                values = (a, b, c, d)
                if any((values[i] + values[j]) % r == 0 and
                       (values[k] + values[l]) % r == 0
                       for i, j, k, l in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))):
                    continue
                support = tuple(sorted({min(x, r - x) for x in values}))
                weights[len(support)][support] += 1
    return weights


def degree_tables(weights):
    degrees = {}
    for k in (2, 3, 4):
        for j in range(2, k + 1):
            table = Counter()
            for support, weight in weights[k].items():
                for subset in combinations(support, j):
                    table[subset] += weight
            degrees[k, j] = table
    return degrees


def centered_dot(degrees, weights, h, k, l, j):
    x = degrees[k, j]
    y = degrees[l, j]
    dot = sum(value * y.get(label, 0) for label, value in x.items())
    sx = comb(k, j) * sum(weights[k].values())
    sy = comb(l, j) * sum(weights[l].values())
    return Fraction(dot) - Fraction(sx * sy, comb(h, j))


def inclusion_probability(h, m, size):
    if size > m or size > h:
        return Fraction(0)
    return Fraction(comb(h - size, m - size), comb(h, m))


def exact_variance(weights, degrees, r, m):
    h = (r - 1) // 2
    total = Fraction(0)
    for k in (2, 3, 4):
        for l in (2, 3, 4):
            for j in range(2, min(k, l) + 1):
                coeff = sum((-1) ** i * comb(j, i) *
                            inclusion_probability(h, m, k + l - j + i)
                            for i in range(j + 1))
                total += coeff * centered_dot(degrees, weights, h, k, l, j)
    return total


def main():
    primes = tuple(int(x) for x in sys.argv[1:]) or (17, 19, 23, 29)
    output = []
    for r in primes:
        weights = pair_support_weights(r)
        degrees = degree_tables(weights)
        h = (r - 1) // 2
        data = []
        for m in range(1, h + 1):
            variance = exact_variance(weights, degrees, r, m)
            assert variance >= 0
            data.append(str(variance))
        output.append({"r": r, "variances": data})
    print(json.dumps({"ok": True, "data": output}))


if __name__ == "__main__":
    main()
