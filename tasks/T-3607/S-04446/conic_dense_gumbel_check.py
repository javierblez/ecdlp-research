"""Verify quadratic chord scores and check the dense normal-tail scale."""

import json
from fractions import Fraction
from itertools import combinations
from math import ceil, comb, erfc, log, pi, sqrt

from conic_moderate_maximum_check import binary_tail, poisson_tail
from conic_moment_direct_oracle import PlaneChordOracle


def chord_count(mask, chords):
    return sum(mask & edge == edge for edge in chords)


def score(mask, chords, p):
    value = Fraction()
    for edge in chords:
        first = edge & -edge
        second = edge ^ first
        value += (bool(mask & first)-p) * (bool(mask & second)-p)
    return value


def quadratic_checks():
    variance_checks = 0
    increment_checks = 0
    for q in (5, 7, 8, 9):
        oracle = PlaneChordOracle(q)
        centers = [edges for edges in oracle.center_chords if edges]
        left, right = next((a, b) for a, b in combinations(centers, 2) if set(a) & set(b))
        other = next(c for c in centers if not(set(c) & set(left)))
        selected = (left, right, other)
        n_total = q+1
        full = (1 << n_total)-1
        for p in (Fraction(1, 4), Fraction(1, 2), Fraction(2, 3)):
            scores = {edges: [score(mask, edges, p) for mask in range(1 << n_total)]
                      for edges in selected}
            weight = [p**mask.bit_count()*(1-p)**(n_total-mask.bit_count())
                      for mask in range(1 << n_total)]
            for edges in selected:
                assert sum(w*v for w, v in zip(weight, scores[edges])) == 0
            for a in selected:
                for b in selected:
                    actual = sum(w*x*y for w, x, y in zip(weight, scores[a], scores[b]))
                    assert actual == len(set(a) & set(b))*p**2*(1-p)**2
                    variance_checks += 1
            for edges in selected:
                mates = {bit: edge ^ bit for edge in edges for bit in (edge & -edge, edge ^ (edge & -edge))}
                for mask in range(1 << n_total):
                    available = full ^ mask
                    for first, second in combinations((1 << i for i in range(n_total) if (available >> i) & 1), 2):
                        extra = first | second
                        change = (sum((bool(mask & mates[bit])-p for bit in (first, second) if bit in mates), Fraction())
                                  + chord_count(extra, edges))
                        assert change == scores[edges][mask | extra] - scores[edges][mask]
                        increment_checks += 1
    return variance_checks, increment_checks


def tail_checks():
    rows = []
    for q, density in ((4096, Fraction(1, 4)), (16384, Fraction(1, 4)), (65536, Fraction(1, 3))):
        n_total = q+1
        n = round(n_total*density)
        p = n/n_total
        mean = n*n/(2*n_total)
        sigma = sqrt(mean)*(1-p)
        log_centers = log(q*q-1)
        a = sqrt(2*log_centers) - (log(log_centers)+log(4*pi))/(2*sqrt(2*log_centers))
        r = ceil(mean+sigma*a)
        exact = Fraction(binary_tail(q, n, r), comb(n_total, n))
        u = (r-mean)/sigma
        approximate = erfc(u/sqrt(2))/2
        rows.append({"q": q, "n": n, "r": r, "normal_score": u,
                     "exact_over_normal": float(exact)/approximate,
                     "exact_over_poisson": float(exact)/poisson_tail(mean, r)})
    return rows


if __name__ == "__main__":
    variance, increment = quadratic_checks()
    print(json.dumps({"ok": True, "covariance_checks": variance,
                      "increment_checks": increment, "tail_checks": tail_checks()}, sort_keys=True))
