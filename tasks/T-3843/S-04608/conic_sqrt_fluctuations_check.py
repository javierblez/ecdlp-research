"""Verify square-root-scale witness covariances by exact finite-field counts."""

import argparse
import json
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial, isqrt

from conic_critical_window_lower import covariance_by_degrees, witness_weights
from conic_general_center_moments import (
    fixed_one, involution_fixed_points, joint_polynomial, pair_graphs, prime_characteristic,
)
from conic_moment_direct_oracle import PlaneChordOracle


THRESHOLD_PAIRS = tuple(combinations_with_replacement((3, 4), 2))
FIELDS = (16, 17, 256, 1024, 4096, 6561, 16384, 65536)


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def distinct_pair_counts(q, sample_limit):
    target = Counter()
    caps = (sample_limit // 2, sample_limit // 2)
    for signature, multiplicity in pair_graphs(q, prime_characteristic(q)).items():
        counts = joint_polynomial(signature, sample_limit, caps)
        for state, number in counts.items():
            target[state] += multiplicity * number
    return target


def union_counts(q, observed, t, s):
    """Extract union sizes from counts on samples of sizes through 2(t+s)."""
    limit = min(q+1, 2 * (t + s))
    small = [0] * (limit + 1)
    for (m, red, blue), count in observed.items():
        if m <= limit and red >= t and blue >= s:
            small[m] += comb(red, t) * comb(blue, s) * count
    unions = []
    for m in range(limit + 1):
        used = sum(count * comb(q + 1 - v, m - v) for v, count in enumerate(unions))
        value = small[m] - used
        assert value >= 0
        unions.append(value)
    return unions


def exact_covariances(q, n, pairs=THRESHOLD_PAIRS):
    n_total = q + 1
    limit = max(2 * (t + s) for t, s in pairs)
    observed = distinct_pair_counts(q, limit)
    types = involution_fixed_points(q, prime_characteristic(q))
    samples = comb(n_total, n)
    one = {}
    for t in {t for pair in pairs for t in pair}:
        witnesses = sum(number * choose((n_total - f) // 2, t) for f, number in types.items())
        one[t] = Fraction(witnesses * choose(n_total - 2*t, n - 2*t), samples)

    answer = {}
    for t, s in pairs:
        distinct = sum(number * choose(n_total - v, n - v)
                       for v, number in enumerate(union_counts(q, observed, t, s)))
        same = 0
        for f, number in types.items():
            chords = (n_total - f) // 2
            for overlap in range(min(t, s) + 1):
                union = t + s - overlap
                same += (number * choose(chords, s) * choose(s, overlap)
                         * choose(chords - s, t - overlap)
                         * choose(n_total - 2*union, n - 2*union))
        answer[t, s] = Fraction(distinct + same, samples) - one[t] * one[s]
    return answer


def covariance_formula(lam, t, s, n=None):
    estimate = Fraction()
    for i in range(3, min(t, s) + 1):
        scale = lam**(t+s-i) / (factorial(i)*factorial(t-i)*factorial(s-i))
        if n is not None:
            correction = comb(2*(t+s-i), 2) + 4*i*lam - 4*(t-i)*(s-i)
            scale *= 1 - correction/n
        estimate += scale
    return estimate


def zero_bin_mean_error(q, n):
    """Compare the exact empty-center fraction with its four-term centering."""
    n_total = q + 1
    types = involution_fixed_points(q, prime_characteristic(q))
    exact = Fraction(sum(m * (fixed_one(q, n, 0, f) - fixed_one(q, n, 1, f))
                         for f, m in types.items()), sum(types.values()) * comb(n_total, n))
    with localcontext() as context:
        context.prec = 40
        lam = Decimal(n*n) / (2*n_total)
        approximate = (-lam).exp() * (
            1 + (lam - 2*lam**2)/n + lam**2/n_total
            + (Decimal(11)/2*lam**2 - Decimal(26)/3*lam**3 + 2*lam**4)/(n*n))
        return float(abs(Decimal(exact.numerator)/exact.denominator - approximate)
                     * n_total * Decimal(n_total).sqrt())


def direct_checks():
    cases = 0
    for q in (16, 17):
        n = 8
        oracle = PlaneChordOracle(q)
        weights = {t: witness_weights(oracle, t) for t in range(1, 5)}
        pairs = tuple(combinations_with_replacement(range(1, 5), 2))
        measured = exact_covariances(q, n, pairs)
        for t, s in pairs:
            direct = covariance_by_degrees(q+1, n, 2*t, 2*s, weights[t], weights[s])
            assert direct == measured[t, s], (q, t, s, direct, measured[t, s])
            cases += 1
    return cases


def run(fields=FIELDS):
    cases = direct_checks()
    rows = []
    for q in fields:
        n = max(8, isqrt(q+1))
        lam = Fraction(n*n, 2*(q+1))
        actual = exact_covariances(q, n)
        scaled = {f"{t},{s}": float(value / (q*q)) for (t, s), value in actual.items()}
        expected = {f"{t},{s}": float(covariance_formula(lam, t, s)) for t, s in actual}
        corrected = {f"{t},{s}": float(covariance_formula(lam, t, s, n)) for t, s in actual}
        residual = {f"{t},{s}": float(q*(value / (q*q) - covariance_formula(lam, t, s, n)))
                    for (t, s), value in actual.items()}
        assert all(value >= 0 for (t, s), value in actual.items() if t == s)
        rows.append({"q": q, "n": n, "witness_covariance_by_q2": scaled,
                     "limiting_formula": expected, "first_correction": corrected,
                     "scaled_corrected_residual": residual,
                     "zero_bin_scaled_mean_error": zero_bin_mean_error(q, n)})
    return {"ok": True, "exact_projective_comparisons": cases, "samples": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--field", type=int)
    args = parser.parse_args()
    print(json.dumps(run((args.field,) if args.field else FIELDS), sort_keys=True))


if __name__ == "__main__":
    main()
