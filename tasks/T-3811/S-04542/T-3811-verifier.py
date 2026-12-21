"""Exact small-prime variance census and seeded sparse-regime simulation."""

import json
import math
import random
import time
from fractions import Fraction


SMALL_PRIMES = (17, 19, 23, 29)
LARGE_PRIMES = (1009, 5003, 10007)
TRIALS = 300


def energy(values, prime):
    counts = [0] * prime
    for a in values:
        for b in values:
            counts[(a + b) % prime] += 1
    return sum(c * c for c in counts)


def symmetric_values(labels, prime):
    return [x for a in labels for x in (a, prime - a)]


def exact_census(prime):
    h = (prime - 1) // 2
    sums = [0] * (h + 1)
    squares = [0] * (h + 1)
    counts = [0] * (h + 1)
    for mask in range(1, 1 << h):
        labels = [a for a in range(1, h + 1) if mask & (1 << (a - 1))]
        m = len(labels)
        e = energy(symmetric_values(labels, prime), prime)
        sums[m] += e
        squares[m] += e * e
        counts[m] += 1
    rows = []
    for m in range(1, h + 1):
        n = 2 * m
        assert counts[m] == math.comb(h, m)
        mean = Fraction(sums[m], counts[m])
        variance = Fraction(squares[m], counts[m]) - mean * mean
        expected_mean = 3 * n * (n - 1) + Fraction(n * (n - 2) ** 3, prime - 3)
        assert mean == expected_mean, (prime, n, mean, expected_mean)
        rows.append({"r": prime, "N": n, "mean_num": mean.numerator,
                     "mean_den": mean.denominator, "variance_num": variance.numerator,
                     "variance_den": variance.denominator})
    return rows


def sparse_simulation(prime):
    h = (prime - 1) // 2
    m = 2 * math.isqrt(prime)
    assert 4 < m < h
    n = 2 * m
    rng = random.Random(3811_20261221 + prime)
    sums = 0
    squares = 0
    for _ in range(TRIALS):
        labels = rng.sample(range(1, h + 1), m)
        e = energy(symmetric_values(labels, prime), prime)
        sums += e
        squares += e * e
    sample_variance = Fraction(TRIALS * squares - sums * sums, TRIALS * (TRIALS - 1))
    target_scale = Fraction(n ** 4, prime)
    return {"r": prime, "N": n, "N_over_r": round(n / prime, 6),
            "trials": TRIALS, "seed": 3811_20261221 + prime,
            "sample_mean": round(sums / TRIALS, 4),
            "variance_over_N4_by_r": round(float(sample_variance / target_scale), 4),
            "asymptotic_dense_factor": round(48 * (1 - n / prime) ** 4, 4)}


def run():
    started = time.monotonic()
    exact = [row for prime in SMALL_PRIMES for row in exact_census(prime)]
    expected_variances = {(17, 6): Fraction(9728, 49),
                          (19, 8): Fraction(4080, 7),
                          (23, 10): Fraction(26816, 21),
                          (29, 12): Fraction(4990720, 1859)}
    for row in exact:
        key = (row["r"], row["N"])
        if key in expected_variances:
            assert Fraction(row["variance_num"], row["variance_den"]) == expected_variances[key]
    simulations = [sparse_simulation(prime) for prime in LARGE_PRIMES]
    out = {"ok": True, "task": "T-3811", "exact_primes": list(SMALL_PRIMES),
           "exact_cells": len(exact), "exact": exact,
           "simulation_primes": list(LARGE_PRIMES), "trials_per_prime": TRIALS,
           "simulations": simulations,
           "no_sub_sqrt_claim": True,
           "runtime_s": round(time.monotonic() - started, 3)}
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    run()
