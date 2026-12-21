"""Verify the finite-population codegree covariance identity for conic witnesses."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial

from conic_moment_direct_oracle import PlaneChordOracle


def falling(n, k):
    return comb(n, k) * factorial(k) if n >= k else 0


def witness_weights(oracle, threshold):
    weights = Counter()
    for chords in oracle.center_chords:
        for selected in combinations(chords, threshold):
            mask = sum(selected)
            vertices = tuple(i for i in range(oracle.q + 1) if mask & (1 << i))
            weights[vertices] += 1
    return weights


def codegrees(weights, size):
    counts = Counter()
    for witness, weight in weights.items():
        for subset in combinations(witness, size):
            counts[subset] += weight
    return counts


def covariance_by_degrees(N, n, k, l, w, v):
    out = Fraction(0)
    for j in range(min(k, l) + 1):
        red, blue = codegrees(w, j), codegrees(v, j)
        cross = sum(a * blue[A] for A, a in red.items())
        centered = cross - Fraction(sum(red.values()) * sum(blue.values()), comb(N, j))
        if j <= 3:
            assert centered == 0
        out += centered * Fraction(falling(n, k + l - j) * falling(N - n, j), falling(N, k + l))
    return out


def run():
    checks = 0
    for q in (11, 13, 16):
        oracle = PlaneChordOracle(q)
        thresholds = list(range(1, min(4, (q + 1) // 4) + 1))
        witnesses = {t: witness_weights(oracle, t) for t in thresholds}
        N = q + 1
        for n in (6, 8):
            first = Counter()
            second = Counter()
            for S in combinations(range(N), n):
                counts = {t: sum(witnesses[t][A] for A in combinations(S, 2 * t)) for t in thresholds}
                assert counts[1] == (q - 1) * comb(n, 2)
                assert counts[2] == 3 * comb(n, 4)
                first.update(counts)
                for t in thresholds:
                    for s in thresholds:
                        if t <= s:
                            second[t, s] += counts[t] * counts[s]
            total = comb(N, n)
            for (t, s), product_sum in second.items():
                raw = Fraction(product_sum, total) - Fraction(first[t] * first[s], total ** 2)
                certificate = covariance_by_degrees(N, n, 2*t, 2*s, witnesses[t], witnesses[s])
                assert raw == certificate
                checks += 1
    return checks


if __name__ == '__main__':
    print(f'{run()} exact codegree covariances checked by complete subset enumeration')
