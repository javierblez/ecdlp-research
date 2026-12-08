"""Verify translate incidences in small finite abelian groups using exact arithmetic."""

import json
from collections import Counter
from fractions import Fraction
from itertools import product


def check_group(moduli):
    points = list(product(*(range(n) for n in moduli)))
    size = len(points)
    addition = {
        (a, b): tuple((x + y) % n for x, y, n in zip(a, b, moduli))
        for a in points for b in points
    }

    def profile(subset):
        pair_sums = [addition[a, b] for a, b in product(subset, repeat=2)]
        triple_sums = [addition[ab, c] for ab in pair_sums for c in subset]
        counts = []
        for h in points:
            target = {addition[c, h] for c in subset}
            counts.append(sum(ab in target for ab in pair_sums))
        return counts, pair_sums, triple_sums

    chosen = None
    for mask in range(1 << size):
        subset = {p for i, p in enumerate(points) if mask & (1 << i)}
        counts, pair_sums, triple_sums = profile(subset)
        e3 = sum(n * n for n in Counter(triple_sums).values())
        mean = Fraction(len(subset) ** 3, size)
        variance = Fraction(e3, size) - mean ** 2
        assert sum(counts) == len(subset) ** 3
        assert sum(y * y for y in counts) == e3
        assert sum((y - mean) ** 2 for y in counts) / size == variance
        if not subset:
            assert counts == [0] * size
        if len(subset) == size:
            assert counts == [size ** 2] * size
        thresholds = {abs(y - mean) for y in counts} | {Fraction(1), Fraction(2)}
        for threshold in thresholds - {0}:
            number = sum(abs(y - mean) >= threshold for y in counts)
            assert number <= min(size, size * variance // threshold ** 2)
        if moduli == (7,) and subset == {(0,), (1,), (3,)}:
            assert e3 == sum(a == b for a, b in product(triple_sums, repeat=2))
            chosen = {
                "profile": counts,
                "E2": sum(n * n for n in Counter(pair_sums).values()),
                "T": sum(s in subset for s in triple_sums),
                "E3": e3,
                "mean": str(mean),
                "variance": str(variance),
            }
    return 1 << size, chosen


def main():
    total = 0
    witness = None
    for moduli in [(1,), (5,), (7,), (2, 2)]:
        checked, example = check_group(moduli)
        total += checked
        if example is not None:
            witness = example
    print(json.dumps({"ok": True, "subsets_checked": total, "witness": witness}))


if __name__ == "__main__":
    main()
