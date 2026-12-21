"""Reproduce sparse threshold covariances from exact colored-graph moments."""

from fractions import Fraction
from math import comb

from conic_general_center_moments import (
    fixed_one, involution_fixed_points, joint_polynomial, pair_graphs, prime_characteristic,
)


def exact_tables(q, n):
    p = prime_characteristic(q)
    cap = n // 2
    counts = [[0] * (cap + 1) for _ in range(cap + 1)]
    for signature, pairs in pair_graphs(q, p).items():
        for (size, red, blue), amount in joint_polynomial(signature, n, (cap, cap)).items():
            if size == n:
                counts[red][blue] += pairs * amount
    first = [0] * (cap + 2)
    for k in range(cap + 1):
        first[k] = sum(mult * fixed_one(q, n, k, fixed)
                       for fixed, mult in involution_fixed_points(q, p).items())
    singles = [first[k] - first[k+1] for k in range(cap + 1)]
    for k in range(cap + 1):
        counts[k][k] += singles[k]
    return counts, singles


def weighted_covariances(q, n):
    second, first = exact_tables(q, n)
    total = comb(q + 1, n)
    cap = n // 2
    mean = {}
    cov = {}
    for method in ('X', 'W'):
        values = {t: [(k >= t) if method == 'X' else comb(k, t) for k in range(cap + 1)]
                  for t in range(1, cap + 1)}
        for t, weights in values.items():
            mean[method, t] = Fraction(sum(x*y for x, y in zip(weights, first)), total)
        for t, left in values.items():
            for s, right in values.items():
                product = sum(a * b * second[i][j] for i, a in enumerate(left)
                              for j, b in enumerate(right))
                cov[method, t, s] = Fraction(product, total) - mean[method, t] * mean[method, s]
    return mean, cov


def inversion(t, i):
    return (-1) ** (i - t) * comb(i - 1, t - 1)


def run(verbose=False):
    checks = 0
    for q in (64, 127, 256, 509):
        n = 8
        cap = n // 2
        mean, cov = weighted_covariances(q, n)
        for t in range(1, cap + 1):
            for s in range(t, cap + 1):
                inverted = sum(inversion(t, i) * inversion(s, j) * cov['W', i, j]
                               for i in range(t, cap + 1) for j in range(s, cap + 1))
                assert inverted == cov['X', t, s]
                checks += 1
        if verbose:
            ratios = [float(cov['X', t, 4] / mean['W', 4]) for t in (1, 2, 3, 4)]
            print(f'q={q}, n=8: Cov(X_t,X_4)/mu_4: ' + ', '.join(f'{v:.6f}' for v in ratios))
    return checks


if __name__ == '__main__':
    run(verbose=True)
