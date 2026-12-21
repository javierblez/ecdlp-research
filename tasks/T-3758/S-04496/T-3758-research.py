"""Finite checks for the Poisson first-relation window (T-3758)."""

import itertools
import json
import math
import random
import time
from fractions import Fraction


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for q in range(3, math.isqrt(n) + 1, 2):
        if n % q == 0:
            return False
    return True


def next_prime_at_least(n):
    while not is_prime(n):
        n += 1
    return n


def canonical(x, p):
    x %= p
    return min(x, p - x)


def support_has_relation(a, b, c, d, p):
    for value in (a + b + c, a + b - c, a - b + c, a - b - c):
        if canonical(value, p) == d:
            return True
    return False


def relation_count(labels, p):
    """Count four-pair supports with a signed zero sum, once per support."""
    chosen = set(labels)
    count = 0
    for a, b, c in itertools.combinations(labels, 3):
        targets = {
            canonical(a + b + c, p),
            canonical(a + b - c, p),
            canonical(a - b + c, p),
            canonical(a - b - c, p),
        }
        for d in targets:
            if d > c and d in chosen:
                count += 1
    return count


def brute_relation_count(labels, p):
    return sum(support_has_relation(*v, p) for v in itertools.combinations(labels, 4))


def exact_ambient_check(p):
    labels = range(1, (p - 1) // 2 + 1)
    count = 0
    max_patterns = 0
    for a, b, c, d in itertools.combinations(labels, 4):
        patterns = sum(canonical(value, p) == d for value in
                       (a + b + c, a + b - c, a - b + c, a - b - c))
        count += patterns > 0
        max_patterns = max(max_patterns, patterns)
    formula = (p - 1) * (p - 5) * (p - 7) // 48
    assert count == formula and max_patterns <= 1, (p, count, formula, max_patterns)
    return count


def falling(n, k):
    out = 1
    for j in range(k):
        out *= n - j
    return out


def run(samples=5000):
    started = time.monotonic()
    small_checks = {str(p): exact_ambient_check(p) for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)}
    primes = [next_prime_at_least(x) for x in (1000, 5000, 10000, 50000, 99900)]
    assert len(set(primes)) == 5 and all(1000 <= p <= 100000 and is_prime(p) for p in primes)
    entries = []
    for p in primes:
        n = (p - 1) // 2
        m = max(4, round(p ** 0.25))
        N = 2 * m
        H = (p - 1) * (p - 5) * (p - 7) // 48
        exact_mean = Fraction(H * falling(m, 4), falling(n, 4))
        rng = random.Random(3758_20261221 + p)
        zeros = ones = total = 0
        max_x = 0
        for j in range(samples):
            labels = sorted(rng.sample(range(1, n + 1), m))
            x = relation_count(labels, p)
            if j < 20:
                assert x == brute_relation_count(labels, p), (p, j, x)
            zeros += x == 0
            ones += x == 1
            total += x
            max_x = max(max_x, x)
        lam = float(exact_mean)
        entry = {
            "p": p,
            "n_pairs": n,
            "m_selected_pairs": m,
            "N_selected_elements": N,
            "c_effective": N / (p ** 0.25),
            "ambient_supports": H,
            "exact_mean_numerator": exact_mean.numerator,
            "exact_mean_denominator": exact_mean.denominator,
            "exact_mean": lam,
            "empirical_mean": total / samples,
            "zero_count": zeros,
            "one_count": ones,
            "empirical_p0": zeros / samples,
            "empirical_p1": ones / samples,
            "poisson_p0_at_finite_mean": math.exp(-lam),
            "poisson_p1_at_finite_mean": lam * math.exp(-lam),
            "max_X": max_x,
        }
        entries.append(entry)
        print(f"p={p} m={m} samples={samples} exact_mean={lam:.5f} empirical_mean={total/samples:.5f} elapsed={time.monotonic()-started:.1f}s", flush=True)
    result = {
        "ok": True,
        "task": "T-3758",
        "no_sub_sqrt_claim": True,
        "samples_per_prime": samples,
        "prime_count": len(primes),
        "small_ambient_checks": small_checks,
        "c_limit": 2.0,
        "poisson_lambda_limit": 1 / 3,
        "entries": entries,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    return result


if __name__ == "__main__":
    run()
