"""Verify fixed-size top witness moments by union sizes and direct geometry."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

from conic_general_center_moments import involution_fixed_points, prime_characteristic
from conic_moment_direct_oracle import PlaneChordOracle
from conic_sqrt_fluctuations_check import choose, distinct_pair_counts, union_counts


def factorial_probability(total, selected, width):
    return Fraction(choose(selected, width), comb(total, width))


def centered_radial_moments(total, selected, limit):
    p = Fraction(selected, total)
    return [sum(comb(width, j)*(-p)**(width-j)*factorial_probability(total, selected, j)
                for j in range(width+1)) for width in range(limit+1)]


def witness_union_counts(q, observed, t, s):
    totals = union_counts(q, observed, t, s)
    types = involution_fixed_points(q, prime_characteristic(q))
    for fixed, multiplicity in types.items():
        chords = (q+1-fixed)//2
        for overlap in range(min(t, s)+1):
            union = t+s-overlap
            coefficient = multiplicity*choose(chords, s)*choose(s, overlap)*choose(chords-s, t-overlap)
            if coefficient:
                totals[2*union] += coefficient
    return totals


def covariance(q, n, observed, t, s):
    p = Fraction(n, q+1)
    central = centered_radial_moments(q+1, n, min(q+1, 2*(t+s)))
    types = involution_fixed_points(q, prime_characteristic(q))
    mean_t = central[2*t]*sum(m*choose((q+1-f)//2, t) for f, m in types.items())
    mean_s = central[2*s]*sum(m*choose((q+1-f)//2, s) for f, m in types.items())
    square = p*(1-p)
    twice = 2*(t+s)
    mixed = Fraction()
    for union, volume in enumerate(witness_union_counts(q, observed, t, s)):
        if not volume:
            continue
        overlap = twice-union
        expectation = sum(comb(overlap, j)*(1-2*p)**j*square**(overlap-j)
                          * central[twice-2*overlap+j] for j in range(overlap+1))
        mixed += volume*expectation
    return mixed-mean_t*mean_s


def elementary_scores(edges, mask, n, total, cap):
    """Coefficients after clearing the denominator N^(2j) at order j."""
    state = [1] + [0]*cap
    for e in edges:
        completed = (e & mask).bit_count()
        weight = (total-n)**2 if completed == 2 else (-n*(total-n) if completed == 1 else n*n)
        for j in range(cap, 0, -1):
            state[j] += weight*state[j-1]
    return state


def direct_checks():
    cases = 0
    table_checks = 0
    for q in (7, 8, 9, 11):
        oracle = PlaneChordOracle(q)
        total = q+1
        full = (1 << total)-1
        centers = [(full ^ sum(edges), edges) for edges in oracle.center_chords if edges]
        cap = min(4, (q-1)//2)
        observed = distinct_pair_counts(q, min(total, 4*cap))
        for n in (total//3, total//2):
            first = Counter()
            second = Counter()
            deterministic = set()
            samples = comb(total, n)
            for vertices in combinations(range(total), n):
                mask = sum(1 << x for x in vertices)
                sums = [0]*(cap+1)
                squares = 0
                fixed_pairs = 0
                for fixed, edges in centers:
                    scores = elementary_scores(edges, mask, n, total, cap)
                    for j, value in enumerate(scores):
                        sums[j] += value
                    squares += scores[1]**2
                    fixed_pairs += (fixed & mask).bit_count()*sum(e & mask == e for e in edges)
                assert fixed_pairs == 3*choose(n, 3)
                deterministic.add((sums[1], squares))
                for t in range(3, cap+1):
                    first[t] += sums[t]
                    for s in range(t, cap+1):
                        second[t, s] += sums[t]*sums[s]
                cases += 1
            assert len(deterministic) == 1
            for (t, s), value in second.items():
                exact = Fraction(value*samples-first[t]*first[s], samples**2*total**(2*(t+s)))
                assert exact == covariance(q, n, observed, t, s), (q, n, t, s)
                table_checks += 1
    return cases, table_checks


def numerical_rows():
    output = []
    for q in (64, 256, 1024):
        observed = distinct_pair_counts(q, 16)
        n = (q+1)//3
        p = Fraction(n, q+1)
        sigma_squared = Fraction(q+1, 2)*p*p*(1-p)**2
        rows = {}
        for t, s in ((3, 3), (3, 4), (4, 4)):
            normalized = covariance(q, n, observed, t, s)/(q*q*sigma_squared**((t+s)//2))
            if (t+s) % 2:
                rows[f"{t},{s}"] = float(normalized)/float(sigma_squared)**0.5
            else:
                rows[f"{t},{s}"] = float(normalized)
        output.append({"q": q, "n": n, "normalized_covariance": rows})
    return output


if __name__ == "__main__":
    direct, tables = direct_checks()
    print(json.dumps({"ok": True, "deterministic_supports": direct,
                      "direct_covariances": tables, "numerical": numerical_rows()}, sort_keys=True))
