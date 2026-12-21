"""Independent pair-sum census against the finite Gram variance formula."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


FIELDS = (11, 13, 17, 19, 23, 29)


def direct_energy(r, labels):
    values = tuple(value for label in labels for value in (label, r - label))
    counts = Counter((x + y) % r for x in values for y in values)
    return sum(value * value for value in counts.values())


def census(variance_formula):
    subsets = 0
    cells = 0
    for r in FIELDS:
        h = (r - 1) // 2
        for m in range(1, h + 1):
            data = [direct_energy(r, labels) for labels in combinations(range(1, h + 1), m)]
            average = Fraction(sum(data), len(data))
            second = Fraction(sum(x * x for x in data), len(data))
            assert second - average * average == variance_formula(r, m)
            subsets += len(data)
            cells += 1
    return cells, subsets
