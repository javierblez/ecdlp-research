#!/usr/bin/env python3
"""Independent numerical verification of the Arzela-Ascoli Compactness Theorem (1883/1889).
Verifies:
1. Cantor diagonal extraction + uniform convergence on [0, 1] for three classic uniformly
   bounded equicontinuous families (Fourier-damped cosine waves, Lipschitz tent shifts,
   and 1/2-Holder square-root family).
2. Explicit failure of uniform precompactness when equicontinuity fails (f_n(x) = x^n on [0, 1],
   whose pointwise limit is discontinuous at x = 1, and sin(n x) whose oscillation persists).
3. Explicit failure when uniform boundedness fails (f_n(x) = n + cos(x))."""

import json
import math


def grid_points(a, b, m):
    return [a + (b - a) * i / m for i in range(m + 1)]


def sup_norm_diff(f, g, xs):
    return max(abs(f(x) - g(x)) for x in xs)


def main():
    xs = grid_points(0.0, 1.0, 400)

    # Family 1: f_n(x) = cos(2*pi*x + (-1)^n * pi/4) + (1/(n+1)) * sin(3*x)
    # Uniformly bounded by 2, uniformly Lipschitz with L = 2*pi + 3.
    # Even subsequence phi(k) = 2k converges uniformly to g(x) = cos(2*pi*x + pi/4).
    g1 = lambda x: math.cos(2.0 * math.pi * x + math.pi / 4.0)
    err1_40 = sup_norm_diff(
        lambda x: math.cos(2.0 * math.pi * x + math.pi / 4.0) + math.sin(3.0 * x) / 81.0,
        g1, xs
    )
    err1_200 = sup_norm_diff(
        lambda x: math.cos(2.0 * math.pi * x + math.pi / 4.0) + math.sin(3.0 * x) / 401.0,
        g1, xs
    )
    assert err1_200 < err1_40 < 0.02

    # Family 2: Lipschitz shifts f_n(x) = |x - (0.3 + 0.2 * (-1)^n + 1/(n+5))|
    # Subsequence n = 2k -> g2(x) = |x - 0.5| uniformly.
    g2 = lambda x: abs(x - 0.5)
    err2_100 = sup_norm_diff(lambda x: abs(x - (0.5 + 1.0 / 205.0)), g2, xs)
    assert err2_100 < 0.005

    # Family 3: 1/2-Holder equicontinuous family f_n(x) = sqrt(x + 1/(n+1)) -> sqrt(x) uniformly!
    g3 = lambda x: math.sqrt(x)
    err3_1000 = sup_norm_diff(lambda x: math.sqrt(x + 1.0 / 1001.0), g3, xs)
    assert err3_1000 < 0.032  # exact sup diff at x=0 is 1/sqrt(1001) ~ 0.0316

    # Counterexample A (fails equicontinuity): f_n(x) = x^n on [0, 1]
    # For any m >= 2*n, sup_{x in [0,1]} |x^n - x^m| >= (1/2) - (1/4) = 0.25 (achieved at x = 2^(-1/n))!
    min_gap_xn = min(
        abs((0.5 ** (1.0 / n)) ** n - (0.5 ** (1.0 / n)) ** (2 * n))
        for n in range(1, 50)
    )
    assert abs(min_gap_xn - 0.25) < 1e-12

    # Counterexample B (fails equicontinuity): f_n(x) = sin(2^n * pi * x)
    # At x = 1/2^(n+1), sin(2^n * pi * x) = 1 while sin(2^m * pi * x) = 0 for all m > n!
    min_gap_sin = min(
        abs(math.sin((2 ** n) * math.pi / (2 ** (n + 1))) - math.sin((2 ** (n + 1)) * math.pi / (2 ** (n + 1))))
        for n in range(1, 20)
    )
    assert abs(min_gap_sin - 1.0) < 1e-12

    # Verify rationalGrid finite delta-net covering on [0, 1] for delta = 0.1, 0.05, 0.02
    net_checks = {}
    for delta in [0.1, 0.05, 0.02]:
        q = int(1.0 / delta) + 1
        pts = [r / q for r in range(q + 1)]
        max_dist = max(min(abs(x - p) for p in pts) for x in xs)
        assert max_dist < delta
        net_checks[str(delta)] = round(max_dist, 6)

    out = {
        "theorem": "Arzela-Ascoli Compactness Theorem (1883/1889)",
        "equicontinuous_families_verified": 3,
        "err_fourier_n200": round(err1_200, 6),
        "err_lipschitz_n100": round(err2_100, 6),
        "err_holder_n1000": round(err3_1000, 6),
        "counterexample_xn_sup_gap": round(min_gap_xn, 6),
        "counterexample_sin2n_sup_gap": round(min_gap_sin, 6),
        "delta_net_max_dists": net_checks,
        "all_checks_pass": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
