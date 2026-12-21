"""Check exact cross-size covariance for uniformly nested symmetric samples."""

from collections import Counter
from fractions import Fraction
from math import comb
import json

from check_gram_bruteforce import direct_energy
from verify_gram import predicted_rawdot, probability, variance_from_polynomials


FIELDS = (11, 13, 17, 19, 23, 29)


def falling(n, k):
    value = 1
    for i in range(k):
        value *= n - i
    return value


def predicted_covariance(r, m, n):
    assert 1 <= m <= n <= (r - 1) // 2
    h = (r - 1) // 2
    totals = {2: 4 * (r - 1), 3: 6 * (r - 1) * (r - 5),
              4: (r - 1) * (r - 5) * (r - 7)}
    answer = Fraction(0)
    for k in (2, 3, 4):
        if m < k:
            continue
        conditional = Fraction(falling(m, k), falling(n, k))
        for l in (2, 3, 4):
            for j in range(2, min(k, l) + 1):
                triple = (min(k, l), max(k, l), j)
                raw = predicted_rawdot(r, triple)
                centered = Fraction(raw) - Fraction(
                    comb(k, j) * totals[k] * comb(l, j) * totals[l], comb(h, j))
                coefficient = sum((-1) ** i * comb(j, i) *
                                  probability(h, n, k + l - j + i)
                                  for i in range(j + 1))
                answer += conditional * coefficient * centered
    return answer


def census(r):
    h = (r - 1) // 2
    energies = []
    buckets = {m: [] for m in range(1, h + 1)}
    for mask in range(1 << h):
        labels = [i + 1 for i in range(h) if mask & (1 << i)]
        value = direct_energy(r, labels)
        energies.append(value)
        if labels:
            buckets[len(labels)].append(value)
    means = {m: Fraction(sum(bucket), len(bucket)) for m, bucket in buckets.items()}
    sums = Counter()
    counts = Counter()
    for large in range(1, 1 << h):
        n = large.bit_count()
        small = large
        while small:
            m = small.bit_count()
            sums[m, n] += energies[small] * energies[large]
            counts[m, n] += 1
            small = (small - 1) & large
    for n in range(1, h + 1):
        for m in range(1, n + 1):
            direct = Fraction(sums[m, n], counts[m, n]) - means[m] * means[n]
            predicted = predicted_covariance(r, m, n)
            assert direct == predicted, (r, m, n, direct, predicted)
            if m == n:
                assert predicted == variance_from_polynomials(r, m)
    return h * (h + 1) // 2, sum(counts.values())


def main():
    cells = 0
    pairs = 0
    for r in FIELDS:
        c, p = census(r)
        cells += c
        pairs += p
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": True,
        "nested_fields": len(FIELDS),
        "nested_size_cells": cells,
        "nested_pairs": pairs,
        "r19_m3_n6_covariance": str(predicted_covariance(19, 3, 6)),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
