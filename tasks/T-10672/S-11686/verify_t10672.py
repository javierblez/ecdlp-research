#!/usr/bin/env python3
"""T-10672: Prime-twist incidence per prime-p candidate for even k in [52,80].

For each even k in [52,80], scan c = 3, 9, 15, ... from c = 3 through the first
c with a prime twist order.  Keep every c for which p = 2^k - c is prime.  For
each such p, compute the six j=0 sextic-twist orders using 4p = A^2 + 27 B^2
with A = 1 (mod 3), and test all six orders for primality.  Report N_k (number
of prime-p candidates tested up to and including the first prime twist),
per-k and aggregate prime-twist incidence, and geometric heuristic comparisons.

Pure Python standard library; sympy is used only as an optional independent
primality cross-check when available.
"""

import json
import math

K_LIST = list(range(52, 81, 2))

# Previously verified S-11574 / T-10632 values used as cross-checks:
# k -> (literal_c, first_prime_twist_c, prime_p_candidates_in_scan_inclusive)
PRIOR = {
    52: (183, 669, 5),
    54: (33, 165, 2),
    56: (27, 93, 3),
    58: (27, 1035, 20),
    60: (93, 399, 4),
    62: (57, 495, 9),
    64: (189, 453, 4),
    66: (45, 927, 10),
    68: (147, 693, 11),
    70: (267, 735, 6),
    72: (93, 843, 9),
    74: (45, 237, 5),
    76: (15, 63, 2),
    78: (111, 1563, 17),
    80: (93, 4755, 33),
}

# Deterministic Miller-Rabin bases: the first 13 prime bases through 41 are
# deterministic for n < 3,317,044,064,679,887,385,961,981 (~2^81.46).
# All numbers tested here are below 2^81.  We use all 20 bases through 71.
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

try:
    from sympy import isprime as _sympy_isprime
except Exception:  # pragma: no cover
    _sympy_isprime = None

SYMPY_CHECKED = 0


def is_prime(n):
    """Deterministic Miller-Rabin for n < 2^81; optional sympy cross-check."""
    global SYMPY_CHECKED
    if n < 2:
        return False
    for sp in SMALL:
        if n == sp:
            if _sympy_isprime is not None:
                assert _sympy_isprime(n)
                SYMPY_CHECKED += 1
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    result = True
    for a in MR_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            result = False
            break
    if _sympy_isprime is not None:
        assert _sympy_isprime(n) == result, n
        SYMPY_CHECKED += 1
    return result


def sqrt_minus_three(p):
    """Return t with t^2 == -3 (mod p) for prime p == 1 (mod 3)."""
    e = (p - 1) // 3
    g = 2
    while True:
        w = pow(g, e, p)
        if w != 1:
            break
        g += 1
    # w is a nontrivial cube root of unity, so w^2 + w + 1 == 0.
    t = (2 * w + 1) % p
    assert (t * t + 3) % p == 0
    return t


def cornacchia_3(p):
    """Solve p = x^2 + 3 y^2 for prime p == 1 (mod 3)."""
    t = sqrt_minus_three(p)
    if t > p // 2:
        t = p - t
    r0, r1 = p, t
    while r1 * r1 > p:
        r0, r1 = r1, r0 % r1
    x = r1
    rem = p - x * x
    assert rem % 3 == 0
    y2 = rem // 3
    y = math.isqrt(y2)
    assert y * y == y2
    assert x * x + 3 * y * y == p
    return x, y


def ab_from_xy(x, y, p):
    """Convert p = x^2 + 3y^2 to 4p = A^2 + 27B^2 with A == 1 (mod 3)."""
    u, v = 2 * x, 2 * y
    assert u * u + 3 * v * v == 4 * p
    candidates = [
        (u, v),
        ((-u - 3 * v) // 2, (u - v) // 2),
        ((u + 3 * v) // 2, (-u + v) // 2),
        ((-u + 3 * v) // 2, (-u - v) // 2),
        ((u - 3 * v) // 2, (u + v) // 2),
        (-u, -v),
    ]
    for A, W in candidates:
        if W % 3 == 0:
            B = W // 3
            if A % 3 != 1:
                A, B = -A, -B
            if A % 3 == 1 and A * A + 27 * B * B == 4 * p:
                return A, B
    raise AssertionError("no valid 4p = A^2 + 27B^2 representation")


def twist_orders(p):
    """Six sextic-twist orders of y^2 = x^3 + b over F_p, for p == 1 (mod 6)."""
    A, B = ab_from_xy(*cornacchia_3(p), p)
    assert (A + 9 * B) % 2 == 0
    assert (A - 9 * B) % 2 == 0
    traces = [
        A,
        -A,
        (A + 9 * B) // 2,
        -(A + 9 * B) // 2,
        (A - 9 * B) // 2,
        -(A - 9 * B) // 2,
    ]
    orders = [p + 1 - t for t in traces]
    assert sum(orders) == 6 * (p + 1)
    assert sum(t * t for t in traces) == 12 * p
    assert all(o > 0 for o in orders)
    return orders


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def brute_curve_order(p, b):
    total = 1
    for x in range(p):
        total += 1 + legendre((x * x * x + b) % p, p)
    return total


def formula_validation():
    """Compare predicted six orders with direct counts for small p == 1 mod 6."""
    checked = []
    for p in range(7, 150):
        if p % 6 != 1 or not is_prime(p):
            continue
        predicted = sorted(twist_orders(p))
        observed = sorted({brute_curve_order(p, b) for b in range(1, p)})
        assert predicted == observed, (p, predicted, observed)
        checked.append(p)
    return checked


def scan_k(k):
    n = 1 << k
    c = 3
    candidates = []
    while True:
        p = n - c
        if p > 2 and is_prime(p):
            orders = twist_orders(p)
            flags = [bool(is_prime(o)) for o in orders]
            hits = [str(o) for o, f in zip(orders, flags) if f]
            candidates.append({
                "c": c,
                "p": str(p),
                "orders": [str(o) for o in orders],
                "prime_flags": flags,
                "num_prime_twist_orders": len(hits),
                "prime_twist_orders": hits,
                "has_prime_twist": len(hits) > 0,
            })
            if hits:
                break
        c += 6
        assert c < 1000000
    literal_c = candidates[0]["c"]
    first_c = candidates[-1]["c"]
    N = len(candidates)
    successes = sum(1 for r in candidates if r["has_prime_twist"])
    assert successes == 1
    assert all(not r["has_prime_twist"] for r in candidates[:-1])
    assert literal_c == PRIOR[k][0]
    assert first_c == PRIOR[k][1]
    assert N == PRIOR[k][2]
    ln_p = k * math.log(2.0)
    q_exact = 1.0 - (1.0 - 1.0 / ln_p) ** 6
    q_linear = 6.0 / ln_p
    E_exact = 1.0 / q_exact
    E_linear = 1.0 / q_linear
    return {
        "k": k,
        "literal_c": literal_c,
        "p_at_literal": candidates[0]["p"],
        "N_k": N,
        "successes_k": successes,
        "fraction_k": successes / N,
        "first_prime_twist_c": first_c,
        "gap": first_c - literal_c,
        "ln_p_upper": ln_p,
        "q_exact_model": q_exact,
        "q_linear_model_6_over_log": q_linear,
        "expected_N_exact": E_exact,
        "expected_N_linear": E_linear,
        "ratio_N_to_expected_exact": N / E_exact,
        "ratio_N_to_expected_linear": N / E_linear,
        "survival_exact_at_N": (1.0 - q_exact) ** N,
        "survival_linear_at_N": (1.0 - q_linear) ** N,
        "probability_N_ge_observed_exact": (1.0 - q_exact) ** (N - 1),
        "probability_N_ge_observed_linear": (1.0 - q_linear) ** (N - 1),
        "candidates": candidates,
    }


def main():
    validated_prime_list = formula_validation()
    rows = [scan_k(k) for k in K_LIST]
    total_candidates = sum(r["N_k"] for r in rows)
    total_successes = sum(r["successes_k"] for r in rows)
    assert total_candidates == 140
    assert total_successes == 15
    incidences = [r["num_prime_twist_orders"] for r in rows for r in r["candidates"]]
    histogram = {str(j): incidences.count(j) for j in range(0, 7) if incidences.count(j)}
    pooled_fraction = total_successes / total_candidates
    # Expected successes summed over the actual tested candidate k-values.
    expected_successes_given_scan_exact = 0.0
    expected_successes_given_scan_linear = 0.0
    for r in rows:
        for _ in r["candidates"]:
            expected_successes_given_scan_exact += r["q_exact_model"]
            expected_successes_given_scan_linear += r["q_linear_model_6_over_log"]
    sum_expected_N_exact = sum(r["expected_N_exact"] for r in rows)
    sum_expected_N_linear = sum(r["expected_N_linear"] for r in rows)
    sum_var_N_exact = sum((1.0 - r["q_exact_model"]) / (r["q_exact_model"] ** 2) for r in rows)
    total_N = sum(r["N_k"] for r in rows)
    z_total_delay = (total_N - sum_expected_N_exact) / math.sqrt(sum_var_N_exact)
    geometric_loglik_exact = sum(
        math.log(r["q_exact_model"]) + (r["N_k"] - 1) * math.log(1.0 - r["q_exact_model"])
        for r in rows
    )
    geometric_loglik_linear = sum(
        math.log(r["q_linear_model_6_over_log"])
        + (r["N_k"] - 1) * math.log(1.0 - r["q_linear_model_6_over_log"])
        for r in rows
    )
    out = {
        "ok": True,
        "task": "T-10672",
        "k_range": [52, 80],
        "ks": K_LIST,
        "prior_cross_check": "S-11574 literal_c, first_prime_twist_c, and N_k matched 15/15",
        "small_prime_formula_validation": {
            "checked_primes": validated_prime_list,
            "count": len(validated_prime_list),
            "all_matched_brute_force": True,
        },
        "sympy_primality_cross_checks": SYMPY_CHECKED,
        "aggregate": {
            "total_prime_p_candidates": total_candidates,
            "total_successes": total_successes,
            "pooled_incidence_fraction": pooled_fraction,
            "mean_per_k_fraction": sum(r["fraction_k"] for r in rows) / len(rows),
            "num_prime_twist_orders_histogram": histogram,
            "sum_expected_N_exact": sum_expected_N_exact,
            "sum_expected_N_linear": sum_expected_N_linear,
            "mean_N_over_expected_exact": sum(r["N_k"] / r["expected_N_exact"] for r in rows) / len(rows),
            "expected_successes_given_observed_candidates_exact": expected_successes_given_scan_exact,
            "expected_successes_given_observed_candidates_linear": expected_successes_given_scan_linear,
            "total_N_observed": total_N,
            "sum_variance_N_exact": sum_var_N_exact,
            "z_total_delay_vs_exact_geometric": z_total_delay,
            "geometric_loglik_exact": geometric_loglik_exact,
            "geometric_loglik_linear": geometric_loglik_linear,
        },
        "rows": rows,
    }
    assert out["ok"] is True
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
