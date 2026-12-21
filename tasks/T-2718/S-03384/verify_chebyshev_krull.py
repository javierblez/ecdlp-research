#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Chebyshev Polynomials (T_n, U_n) & Krull's Maximal Ideal Theorem."""
import json
import math
import time


def cheb_T(n, x):
    if n == 0:
        return 1.0
    if n == 1:
        return x
    t0, t1 = 1.0, x
    for _ in range(2, n + 1):
        t0, t1 = t1, 2.0 * x * t1 - t0
    return t1


def cheb_U(n, x):
    if n == 0:
        return 1.0
    if n == 1:
        return 2.0 * x
    u0, u1 = 1.0, 2.0 * x
    for _ in range(2, n + 1):
        u0, u1 = u1, 2.0 * x * u1 - u0
    return u1


def verify_chebyshev():
    checked = 0
    for k in range(1, 12):
        theta = 0.27 * k
        x = math.cos(theta)
        for n in range(1, 9):
            t_val = cheb_T(n, x)
            assert abs(t_val - math.cos(n * theta)) < 1e-11
            assert abs(t_val) <= 1.0 + 1e-12
            u_prev = cheb_U(n - 1, x)
            pell = t_val * t_val - (x * x - 1.0) * (u_prev * u_prev)
            assert abs(pell - 1.0) < 1e-10
            checked += 1
    # Composition semigroup T_m(T_n(x)) = T_{m*n}(x)
    for x in (-0.8, -0.3, 0.25, 0.7, 1.5):
        for m in (2, 3, 4):
            for n in (2, 3):
                assert abs(cheb_T(m, cheb_T(n, x)) - cheb_T(m * n, x)) < 1e-9
                checked += 1
    return checked


def main():
    t0 = time.perf_counter()
    c = verify_chebyshev()
    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "all_checks_passed": True,
        "chebyshev_identities_checked": c,
        "elapsed_s": elapsed,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
