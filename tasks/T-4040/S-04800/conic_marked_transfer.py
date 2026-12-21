"""Exact joint chord-and-fixed-label counts from colored orbit graphs."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb

from conic_general_center_moments import (
    alternating_matrix, component_polynomial, involution_fixed_points, pair_graphs,
    prime_characteristic,
)


def endpoint(color):
    return (0, 1) if color == 0 else (1, 0)


def fixed_counts(signature):
    fixed_red = fixed_blue = 0
    for kind, size, color, copies in signature:
        if kind == "isolated":
            fixed_red += copies
            fixed_blue += copies
        elif kind == "path":
            first = endpoint(color)
            last = endpoint((color+size-2) % 2)
            fixed_red += copies*(first[0]+last[0])
            fixed_blue += copies*(first[1]+last[1])
    return fixed_red, fixed_blue


@lru_cache(maxsize=512)
def component(kind, size, color, limit, caps):
    if kind == "isolated":
        return {(0, 0, 0, 0, 0): 1, (1, 0, 0, 1, 1): 1}
    if kind != "path":
        raw = component_polynomial(kind, size, color, limit, caps)
        return {(*key, 0, 0): value for key, value in raw.items()}

    start_marks = endpoint(color)
    end_marks = endpoint((color+size-2) % 2)
    matrix = alternating_matrix(size-1, color, limit, caps)
    result = Counter()
    for start, end in product((0, 1), repeat=2):
        red_fixed = start*start_marks[0] + end*end_marks[0]
        blue_fixed = start*start_marks[1] + end*end_marks[1]
        for (used, red, blue), number in matrix[start][end].items():
            if used+start <= limit:
                result[used+start, red, blue, red_fixed, blue_fixed] += number
    return result


def multiply(left, right, limit, caps):
    counts = Counter()
    for (n, red, blue, f, g), a in left.items():
        for (m, r, s, h, k), b in right.items():
            if n+m <= limit:
                key = (n+m, min(caps[0], red+r), min(caps[1], blue+s), f+h, g+k)
                counts[key] += a*b
    return counts


def marked_pair_polynomial(signature, limit, caps):
    result = {(0, 0, 0, 0, 0): 1}
    for kind, size, color, copies in signature:
        power = component(kind, size, color, limit, caps)
        while copies:
            if copies % 2:
                result = multiply(result, power, limit, caps)
            copies //= 2
            if copies:
                power = multiply(power, power, limit, caps)
    return result


def one_center_rows(q, n):
    """The per-sample first counts by available fixed labels, chords, fixed labels in sample."""
    for fixed, multiplicity in involution_fixed_points(q, prime_characteristic(q)).items():
        chords = (q+1-fixed)//2
        for red in range(min(chords, n//2)+1):
            for placed in range(fixed+1):
                single = n-2*red-placed
                if 0 <= single <= chords-red:
                    count = (multiplicity*comb(chords, red)*comb(chords-red, single)
                             * 2**single*comb(fixed, placed))
                    yield (fixed, red, placed), count


def marked_tables(q, sizes, caps=None):
    """Aggregate ordered distinct pairs by their two types and two sample profiles."""
    sizes = frozenset(sizes)
    if not sizes or min(sizes) < 0 or max(sizes) > q+1:
        raise ValueError("sample sizes must lie between zero and q+1")
    limit = max(sizes)
    caps = (limit//2, limit//2) if caps is None else caps
    totals = {n: Counter() for n in sizes}
    for signature, multiplicity in pair_graphs(q, prime_characteristic(q)).items():
        a, b = fixed_counts(signature)
        for (n, red, blue, f, g), number in marked_pair_polynomial(signature, limit, caps).items():
            if n in sizes:
                totals[n][(a, red, f), (b, blue, g)] += multiplicity*number
    return totals


def moments(q, n, pair_rows, left, right):
    """Exact expectations and covariance for two weights on the types and marks."""
    samples = comb(q+1, n)
    one = tuple(one_center_rows(q, n))
    a = sum(left(key)*count for key, count in one)
    b = sum(right(key)*count for key, count in one)
    diagonal = sum(left(key)*right(key)*count for key, count in one)
    distinct = sum(left(red)*right(blue)*count for (red, blue), count in pair_rows.items())
    return Fraction(a, samples), Fraction(b, samples), Fraction((diagonal+distinct)*samples-a*b, samples**2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--field", type=int, required=True)
    parser.add_argument("--size", type=int, required=True)
    parser.add_argument("--threshold", type=int, required=True)
    args = parser.parse_args()
    q, n, threshold = args.field, args.size, args.threshold
    table = marked_tables(q, [n])[n]

    def ordinary(state):
        return state[1] >= threshold

    def complement(state):
        fixed, chords, sampled = state
        return chords+sampled-fixed//2 >= threshold

    means = moments(q, n, table, ordinary, complement)
    print(json.dumps({"ok": True, "field": q, "sample_size": n, "threshold": threshold,
                      "sample_mean": str(means[0]), "complement_mean": str(means[1]),
                      "covariance": str(means[2])}, sort_keys=True))


if __name__ == "__main__":
    main()
