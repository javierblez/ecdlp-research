"""Classify collisions among the nine forbidden linear forms per relative sign."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json


def forms(sign):
    half = Fraction(1, 2)
    return ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1),
            (-1, -sign), (-2, -sign), (-1, -2 * sign),
            (-half, -sign * half))


def main():
    result = {}
    for sign in (1, -1):
        exceptional = defaultdict(list)
        values = forms(sign)
        for (i, x), (j, y) in combinations(enumerate(values), 2):
            a = Fraction(x[0]) - Fraction(y[0])
            b = Fraction(x[1]) - Fraction(y[1])
            if b == 0:
                continue
            ratio = -a / b
            if ratio not in (0, 1, -1):
                exceptional[str(ratio)].append([i, j])
        result[str(sign)] = dict(exceptional)
    print(json.dumps({"ok": True, "ratios": result}, sort_keys=True))


if __name__ == "__main__":
    main()
