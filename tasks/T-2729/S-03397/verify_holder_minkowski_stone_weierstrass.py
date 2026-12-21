#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Holder's Inequality, Minkowski L^p, & Stone-Weierstrass."""
import json
import math
import time


def verify_holder_minkowski():
    xs = [1.0, 2.5, 0.75, 4.0, 1.2]
    ys = [3.0, 0.5, 2.0, 1.5, 2.5]
    checked = 0
    for p in (1.5, 2.0, 3.0, 4.0, 5.0):
        q = p / (p - 1.0)
        inner = sum(a * b for a, b in zip(xs, ys))
        lp_x = sum(a ** p for a in xs) ** (1.0 / p)
        lq_y = sum(b ** q for b in ys) ** (1.0 / q)
        assert inner <= lp_x * lq_y + 1e-12
        lp_y = sum(b ** p for b in ys) ** (1.0 / p)
        lp_xy = sum((a + b) ** p for a, b in zip(xs, ys)) ** (1.0 / p)
        assert lp_xy <= lp_x + lp_y + 1e-12
        checked += 1
    # Stone-Weierstrass Bernstein polynomial approximation of f(x) = |x - 0.5| on [0, 1]
    f = lambda x: abs(x - 0.5)
    n = 40
    max_err = 0.0
    for k in range(101):
        x = k / 100.0
        bx = sum(
            math.comb(n, j) * (x ** j) * ((1.0 - x) ** (n - j)) * f(j / n)
            for j in range(n + 1)
        )
        max_err = max(max_err, abs(bx - f(x)))
    assert max_err < 0.07
    return checked, round(max_err, 5)


def main():
    t0 = time.perf_counter()
    c, err = verify_holder_minkowski()
    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "all_checks_passed": True,
        "lp_exponents_checked": c,
        "bernstein_deg40_max_err": err,
        "elapsed_s": elapsed,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
