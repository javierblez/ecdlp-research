"""Check a conjectured universal orbit-incidence Gram table exactly."""

from fractions import Fraction
from itertools import combinations, product
from math import comb
import json

from variance_formula import pair_support_weights, degree_tables, exact_variance
from line_certificate import certificate, relevant_lines
from check_line_mod import census
from check_gram_bruteforce import census as brute_census


PRIMES = (11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 59, 73, 101, 127, 149, 199)
TRIPLES = ((2, 2, 2), (2, 3, 2), (2, 4, 2), (3, 3, 2), (3, 4, 2),
           (4, 4, 2), (3, 3, 3), (3, 4, 3), (4, 4, 3), (4, 4, 4))


def predicted_rawdot(r, triple):
    formulas = {
        (2, 2, 2): 32 * (r - 1),
        (2, 3, 2): 384 * (r - 1),
        (2, 4, 2): 192 * (r - 1) * (r - 8),
        (3, 3, 2): (r - 1) * (2592 * r - 16704),
        (3, 4, 2): 864 * (r - 1) * (r * r - 14 * r + 51),
        (4, 4, 2): 288 * (r - 1) * (r**3 - 21 * r * r + 151 * r - 379),
        (3, 3, 3): 144 * (r - 1) ** 2,
        (3, 4, 3): 864 * (r - 1) * (r - 7),
        (4, 4, 3): 768 * (r - 1) * (r - 7) * (r - 8),
        (4, 4, 4): 48 * (r - 1) * (r - 5) * (r - 7),
    }
    return formulas[triple]


def probability(h, m, size):
    if size > m or size > h:
        return Fraction(0)
    return Fraction(comb(h - size, m - size), comb(h, m))


def variance_from_polynomials(r, m):
    h = (r - 1) // 2
    totals = {2: 4 * (r - 1), 3: 6 * (r - 1) * (r - 5),
              4: (r - 1) * (r - 5) * (r - 7)}
    result = Fraction(0)
    for k in (2, 3, 4):
        for l in (2, 3, 4):
            for j in range(2, min(k, l) + 1):
                triple = (min(k, l), max(k, l), j)
                rawdot = predicted_rawdot(r, triple)
                sx = comb(k, j) * totals[k]
                sy = comb(l, j) * totals[l]
                centered = Fraction(rawdot) - Fraction(sx * sy, comb(h, j))
                coefficient = sum((-1) ** i * comb(j, i) *
                                  probability(h, m, k + l - j + i)
                                  for i in range(j + 1))
                result += coefficient * centered
    return result


def main():
    expected_lines = {
        (0, 0, 1), (0, 1, -1), (0, 1, 0), (0, 1, 1),
        (1, -1, 0), (1, 1, 0), (1, 0, -1), (1, 0, 1),
    }
    for s, t in product((-1, 1), repeat=2):
        expected_lines.update(((1, s, t), (1, 2 * s, t),
                               (1, s, 2 * t), (2, s, t)))
    assert set(relevant_lines()) == expected_lines
    arrangement = certificate()
    assert arrangement["lines"] == 24
    assert arrangement["intersections"] == 89
    assert arrangement["possible_exceptional_primes"] == [2, 3, 5, 7]
    assert arrangement["off_line_type"] == "(0, 192)"
    assert arrangement["generic_line_types"] == {"(0, 144)": 4, "(24, 144)": 12, "None": 8}
    assert arrangement["intersection_types"] == {"(24, 96)": 24, "(48, 96)": 24, "None": 41}
    assert arrangement["line_intersection_counts"] == {
        "(0, 144)": {11: 4}, "(24, 144)": {11: 12}, "None": {7: 8}
    }
    size_cells = 0
    normalized_pairs_checked = 0
    pair_degrees_checked = 0
    for r in PRIMES:
        normalized_pairs_checked += census(r)
        weights = pair_support_weights(r)
        degrees = degree_tables(weights)
        h = (r - 1) // 2
        for pair in combinations(range(1, h + 1), 2):
            a, b = pair
            r2 = int(b == min(2 * a % r, (-2 * a) % r) or
                     a == min(2 * b % r, (-2 * b) % r))
            r3 = int(b == min(3 * a % r, (-3 * a) % r) or
                     a == min(3 * b % r, (-3 * b) % r))
            assert degrees[2, 2].get(pair, 0) == 8 * r3
            assert degrees[3, 2].get(pair, 0) == 144 - 24 * r2 - 48 * r3
            assert degrees[4, 2].get(pair, 0) == 48 * (r - 9) + 48 * (r2 + r3)
            pair_degrees_checked += 1
        for k, l, j in TRIPLES:
            x = degrees[k, j]
            y = degrees[l, j]
            actual = sum(value * y.get(label, 0) for label, value in x.items())
            predicted = predicted_rawdot(r, (k, l, j))
            assert actual == predicted, (r, k, l, j, actual, predicted)
        for m in range(1, h + 1):
            assert variance_from_polynomials(r, m) == exact_variance(weights, degrees, r, m)
            size_cells += 1
    assert variance_from_polynomials(23, 5) == Fraction(26816, 21)
    brute_cells, brute_subsets = brute_census(variance_from_polynomials)
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": True,
        "primes": len(PRIMES),
        "largest_prime": max(PRIMES),
        "gram_entries": len(PRIMES) * len(TRIPLES),
        "size_cells": size_cells,
        "r23_n10_variance": str(variance_from_polynomials(23, 5)),
        "brute_cells": brute_cells,
        "brute_subsets": brute_subsets,
        "normalized_pairs_checked": normalized_pairs_checked,
        "pair_degrees_checked": pair_degrees_checked,
        "arrangement_lines": arrangement["lines"],
        "arrangement_intersections": arrangement["intersections"],
    }, sort_keys=True))


if __name__ == "__main__":
    main()
