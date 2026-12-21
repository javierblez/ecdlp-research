"""Check exact chord-count cumulants and a one-center moderate-tail expansion."""

import json
from collections import Counter
from fractions import Fraction
from math import ceil, comb, erfc, exp, log, pi, sqrt

from conic_general_center_moments import fixed_one
from derive_half_density_cumulant import cumulant


def falling(value, order):
    result = 1
    for offset in range(order):
        result *= value - offset
    return result


def moments(q, n, fixed):
    size = q + 1
    pairs = (size - fixed) // 2
    factorial_moments = [Fraction(falling(pairs, j) * falling(n, 2 * j), falling(size, 2 * j))
                         if size >= 2 * j else Fraction()
                         for j in (1, 2, 3)]
    first, second, third = factorial_moments
    mean = first
    variance = second + first - mean**2
    third_cumulant = third + 3 * second + first - 3 * (second + first) * mean + 2 * mean**3
    return mean, variance, third_cumulant


def direct_checks():
    cases = 0
    for q, fixed_types in ((3, (0, 2)), (4, (1,)), (5, (0, 2)),
                           (7, (0, 2)), (8, (1,)), (9, (0, 2))):
        size = q + 1
        for fixed in fixed_types:
            pairs = (size - fixed) // 2
            counts = {n: Counter() for n in range(size + 1)}
            for mask in range(1 << size):
                n = mask.bit_count()
                k = sum(mask & (3 << (2 * j)) == 3 << (2 * j) for j in range(pairs))
                counts[n][k] += 1
            for n, histogram in counts.items():
                total = comb(size, n)
                mean, variance, third = moments(q, n, fixed)
                raw1 = sum(k * count for k, count in histogram.items())
                raw2 = sum(k**2 * count for k, count in histogram.items())
                raw3 = sum(k**3 * count for k, count in histogram.items())
                assert mean == Fraction(raw1, total)
                assert variance == Fraction(raw2, total) - mean**2
                assert third == (Fraction(raw3, total)
                                 - 3 * Fraction(raw2, total) * mean + 2 * mean**3)
                for threshold in range(pairs + 2):
                    assert fixed_one(q, n, threshold, fixed) == sum(
                        count for k, count in histogram.items() if k >= threshold)
                    cases += 1
    return cases


def tail_rows():
    rows = []
    cases = ((256, 1, Fraction(1, 4), None),
             (1024, 1, Fraction(1, 3), None),
             (4096, 1, Fraction(1, 4), None),
             (4096, 1, Fraction(1, 2), None),
             (16384, 1, Fraction(1, 4), None),
             (257, 0, Fraction(1, 3), None),
             (257, 2, Fraction(1, 3), None),
             (256, 1, Fraction(1, 4), 2.5),
             (1024, 1, Fraction(1, 4), 2.5),
             (4096, 1, Fraction(1, 4), 2.5),
             (16384, 1, Fraction(1, 4), 2.5))
    for q, fixed, proportion, target_score in cases:
        size = q + 1
        n = round(size * proportion)
        mean, variance, third = moments(q, n, fixed)
        sd = sqrt(float(variance))
        center = sqrt(2 * log(q * q)) if target_score is None else target_score
        threshold = ceil(float(mean) + sd * center)
        z = (threshold - Fraction(1, 2) - mean) / sd
        z = float(z)
        normal = erfc(z / sqrt(2)) / 2
        density = exp(-z * z / 2) / sqrt(2 * pi)
        edgeworth = normal + float(third) / (6 * sd**3) * (z * z - 1) * density
        exact = Fraction(fixed_one(q, n, threshold, fixed), comb(size, n))
        rows.append({"q": q, "fixed": fixed, "n": n, "r": threshold,
                     "target_score": center,
                     "third_cumulant_per_label": float(third / size),
                     "exact_over_normal": float(exact) / normal,
                     "exact_over_edgeworth": float(exact) / edgeworth})
    return rows


def half_density_check():
    limits = {}
    for fixed_half, expected in ((0, Fraction(-1, 32)),
                                 (1, Fraction(1, 8))):
        gap, leading, _, _ = cumulant(fixed_half)
        assert gap == -1
        limit = 2 * leading
        assert limit == expected
        limits[f"f{2 * fixed_half}_N_kappa3"] = str(limit)
    return limits


if __name__ == "__main__":
    print(json.dumps({"ok": True, "exact_distribution_checks": direct_checks(),
                      "moderate_tail_rows": tail_rows(),
                      "half_density_limits": half_density_check()}, sort_keys=True))
