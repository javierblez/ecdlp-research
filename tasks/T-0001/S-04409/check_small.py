"""Independent exact census for fixed-size negation-symmetric subsets."""

from fractions import Fraction
from itertools import combinations
import json


def energy(values, modulus):
    counts = [0] * modulus
    for x in values:
        for y in values:
            counts[(x + y) % modulus] += 1
    return sum(c * c for c in counts)


def mean_formula(r, n):
    return Fraction(3 * n * (n - 1), 1) + Fraction(n * (n - 2) ** 3, r - 3)


def run():
    cells = 0
    subsets = 0
    largest_ratio = Fraction(0)
    examples = []
    for r in (17, 19, 23, 29):
        labels = list(range(1, (r + 1) // 2))
        for m in range(1, len(labels) + 1):
            n = 2 * m
            data = []
            for chosen in combinations(labels, m):
                values = [x for a in chosen for x in (a, r - a)]
                data.append(energy(values, r))
            mean = Fraction(sum(data), len(data))
            second = Fraction(sum(x * x for x in data), len(data))
            variance = second - mean * mean
            assert mean == mean_formula(r, n), (r, n, mean)
            assert variance >= 0
            assert variance <= Fraction(610000 * n**4, r)
            ratio = variance * r / n**4
            largest_ratio = max(largest_ratio, ratio)
            if (r, n) in ((17, 8), (23, 10), (29, 10), (29, 14), (29, 28)):
                examples.append([r, n, str(variance), str(ratio)])
            cells += 1
            subsets += len(data)
    result = {
        "ok": True,
        "cells": cells,
        "subsets": subsets,
        "largest_variance_ratio": str(largest_ratio),
        "examples": examples,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    run()
