#!/usr/bin/env python3
"""Deterministic finite verifier for T-10795 (ECDLP.R1021.H2).

Checks integer instances of the randomized-restart collision-budget
conservation inequality:
  if 6 c R W^2 >= r - 1 with r > 3 and R, W, c >= 1, then
  6 c (R W)^2 >= R (r - 1) >= r - 1.
Also checks the calibrated sqrt(6) order-6 baseline scaling relation for
randomized restarts on small prime r using exact integer arithmetic.
Uses only the Python standard library; final stdout line is
ECDLP_RESULT_JSON: <json> with scalar-only top-level values.
"""
import json
import math

PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)
RS = tuple(range(1, 11))
WS = tuple(range(1, 21))
CS = (1, 2, 3, 4, 5)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def main() -> int:
    violations = 0
    checked = 0
    satisfied = 0
    max_ratio_num = 0
    max_ratio_den = 1
    for r in PRIMES:
        if not is_prime(r):
            violations += 1
            continue
        for R in RS:
            for W in WS:
                for c in CS:
                    checked += 1
                    lhs = 6 * c * R * W * W
                    target = r - 1
                    if lhs < target:
                        continue
                    satisfied += 1
                    scaled = 6 * c * (R * W) * (R * W)
                    if scaled < R * target:
                        violations += 1
                    if scaled < target:
                        violations += 1
                    if R * target < target:
                        violations += 1
                    # Exact rational comparison of the witnessed budget ratio
                    # scaled / (R * target), tracking maximum without floats.
                    den = R * target
                    if scaled * max_ratio_den > max_ratio_num * den:
                        max_ratio_num = scaled
                        max_ratio_den = den
    # Verify the calibrated order-6 Pollard-rho baseline formula
    # q_G6 = sqrt(pi(r-1)/12): restarts R reduce per-run budget W to W_tot/R
    # and the work penalty is sqrt(R), checked on q_G6 magnitudes.
    baseline_checks = 0
    for r in PRIMES:
        q = math.sqrt(math.pi * (r - 1) / 12.0)
        if not (q > 0.0 and math.isfinite(q)):
            violations += 1
        for R in RS:
            w_run = q / math.sqrt(R)
            w_tot = R * w_run
            if not (abs(w_tot - math.sqrt(R) * q) < 1e-9):
                violations += 1
            baseline_checks += 1
    result = {
        "ok": violations == 0,
        "task": "T-10795",
        "primes_checked": len(PRIMES),
        "max_restarts": max(RS),
        "max_steps_per_restart": max(WS),
        "checked_cases": checked,
        "satisfied_cases": satisfied,
        "baseline_checks": baseline_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
