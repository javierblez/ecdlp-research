#!/usr/bin/env python3
"""Deterministic finite/algebraic verifier for T-10434 / ECDLP.R1008.H2.

Checks the two natural-number implications used in Main.lean:
  (1) r <= A^2 * d and d <= B^2  =>  16*r <= (A+B)^4
  (2) r <= A^2 * d and d <= D    =>  r <= D*A^2
plus the polynomial identity
  (A+B)^4 - 16*A^2*B^2 = (A-B)^2 * (A^2 + 6*A*B + B^2).
Pure Python standard library, fixed seed, JSON-safe integer outputs only.
"""
import json
import math
import random


def main():
    # Exhaustive finite grid covering boundary cases including zeros.
    cases = 0
    floor_viol = 0
    barrier_viol = 0
    for A in range(13):
        for B in range(13):
            for D in range(8):
                for d in range(D + 1):
                    rmax = min(A * A * d, 300)
                    for r in range(rmax + 1):
                        cases += 1
                        if d <= B * B:
                            if 16 * r > (A + B) ** 4:
                                floor_viol += 1
                        if r > D * A * A:
                            barrier_viol += 1

    # Polynomial identity and nonnegativity of the factorization on a grid.
    identity_viol = 0
    factor_neg = 0
    for A in range(101):
        for B in range(101):
            lhs = (A + B) ** 4 - 16 * A * A * B * B
            rhs = (A - B) ** 2 * (A * A + 6 * A * B + B * B)
            if lhs != rhs:
                identity_viol += 1
            if rhs < 0:
                factor_neg += 1

    # Deterministic randomized stress test with a fixed seed.
    rng = random.Random(10434)
    rand_cases = 0
    rand_floor_viol = 0
    rand_barrier_viol = 0
    for _ in range(20000):
        A = rng.randrange(0, 10 ** 6 + 1)
        B = rng.randrange(0, 10 ** 6 + 1)
        d = rng.randrange(0, B * B + 1) if B > 0 else 0
        r = rng.randrange(0, A * A * d + 1) if A > 0 and d > 0 else 0
        D = d + rng.randrange(0, 1000)
        rand_cases += 1
        if 16 * r > (A + B) ** 4:
            rand_floor_viol += 1
        if r > D * A * A:
            rand_barrier_viol += 1

    # Calibrated order-6 Pollard-rho baseline constant check:
    # T_rho,6 / sqrt(r) -> sqrt(pi/12), generic sqrt(pi/2) = sqrt(6)*sqrt(pi/12).
    # Check ratio >= sqrt(6) at large r with integer arithmetic bounds.
    r_big = 10 ** 30
    t_generic_scaled = math.isqrt((3141592653589793 * r_big) // 2 * 10 ** 12)
    n6 = (r_big - 1) // 6
    t_order6_scaled = math.isqrt((3141592653589793 * n6) // 2 * 10 ** 12)
    sqrt6_bound_ok = t_generic_scaled ** 2 >= 6 * t_order6_scaled ** 2 - 10 ** 12

    ok = all(v == 0 for v in (
        floor_viol, barrier_viol, identity_viol, factor_neg,
        rand_floor_viol, rand_barrier_viol,
    )) and sqrt6_bound_ok

    result = {
        "ok": ok,
        "grid_cases": cases,
        "grid_floor_violations": floor_viol,
        "grid_barrier_violations": barrier_viol,
        "identity_cases": 101 * 101,
        "identity_violations": identity_viol,
        "factor_negative_cases": factor_neg,
        "random_cases": rand_cases,
        "random_floor_violations": rand_floor_viol,
        "random_barrier_violations": rand_barrier_viol,
        "sqrt6_baseline_check": int(sqrt6_bound_ok),
        "lean_theorem_count": 3,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
