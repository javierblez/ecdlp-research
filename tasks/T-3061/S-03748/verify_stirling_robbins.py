#!/usr/bin/env python3
"""Independent numerical verifier for Stirling's Formula (1730) & Robbins' Bounds (1955)."""

import json
import math
import sys


def main() -> int:
    # 1. Verify log-ratio calculus bounds on (0, 1)
    for k in range(1, 50):
        t = k / 50.0
        lo = 2 * t + (2.0 / 3.0) * (t ** 3)
        mid = math.log((1.0 + t) / (1.0 - t))
        hi = 2 * t + 2 * (t ** 3) / (3.0 * (1.0 - t ** 2))
        assert lo < mid < hi, f"log ratio bound failed at t={t}"

    # 2. Verify Robbins' sharp factorial bounds for n = 1..170
    max_lo_gap = 0.0
    max_hi_gap = 0.0
    for n in range(1, 171):
        log_fac = math.lgamma(n + 1)
        stirling_log_main = 0.5 * math.log(2.0 * math.pi * n) + n * math.log(n) - n
        err = log_fac - stirling_log_main
        lo = 1.0 / (12 * n + 1)
        hi = 1.0 / (12 * n)
        assert lo < err < hi, f"Robbins bound failed at n={n}: {lo} < {err} < {hi}"
        if n == 1:
            r1 = err
        max_lo_gap = max(max_lo_gap, err - lo)
        max_hi_gap = max(max_hi_gap, hi - err)

    # 3. Verify Wallis integrals via recurrence and closed forms for n = 0..25
    W = [math.pi / 2.0, 1.0]
    for k in range(2, 54):
        W.append(((k - 1) / k) * W[k - 2])
    for n in range(26):
        even_closed = (math.factorial(2 * n) / ((4 ** n) * (math.factorial(n) ** 2))) * (math.pi / 2.0)
        odd_closed = ((4 ** n) * (math.factorial(n) ** 2)) / math.factorial(2 * n + 1)
        assert abs(W[2 * n] - even_closed) < 1e-12
        assert abs(W[2 * n + 1] - odd_closed) < 1e-12
        assert W[2 * n + 2] <= W[2 * n + 1] <= W[2 * n]

    # 4. Verify Wallis product convergence at n = 500
    n_w = 500
    log_wallis = 2 * (n_w * math.log(4) + 2 * math.lgamma(n_w + 1) - math.lgamma(2 * n_w + 1)) - math.log(n_w)
    wallis_500 = math.exp(log_wallis)
    assert abs(wallis_500 - math.pi) < 2e-3

    # 5. Verify central binomial sharp bounds for n = 1..150
    for n in range(1, 151):
        log_c = math.lgamma(2 * n + 1) - 2 * math.lgamma(n + 1)
        log_main = n * math.log(4.0) - 0.5 * math.log(math.pi * n)
        diff = log_c - log_main
        lo = 1.0 / (24 * n + 1) - 1.0 / (6 * n)
        hi = 1.0 / (24 * n) - 2.0 / (12 * n + 1)
        assert lo < diff < hi < 0.0, f"Central binomial bound failed at n={n}"

    print(json.dumps({
        "all_checks_pass": True,
        "log_ratio_checks": 49,
        "robbins_bounds_checked_up_to": 170,
        "R_1": round(r1, 8),
        "wallis_closed_forms_checked": 26,
        "wallis_500": round(wallis_500, 6),
        "central_binom_bounds_checked": 150,
    }))
    return 0


if __name__ == "__main__":
    sys.exit(main())
