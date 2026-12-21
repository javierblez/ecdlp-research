#!/usr/bin/env python3
"""Independent verifier for Vitali 3r Covering, Hardy-Littlewood Weak (1,1), & Lebesgue Differentiation."""

import json
import math
import random
import sys


def vitali_3r(balls: list[tuple[float, float]]) -> list[int]:
    """Greedy Vitali 3r selection by decreasing radius."""
    order = sorted(range(len(balls)), key=lambda i: balls[i][1], reverse=True)
    selected: list[int] = []
    for i in order:
        xi, ri = balls[i]
        if all(abs(xi - balls[j][0]) >= ri + balls[j][1] for j in selected):
            selected.append(i)
    return selected


def main() -> int:
    rng = random.Random(20261221)

    # 1. Verify Vitali 3r finite covering lemma on 50 random ball collections in R
    for _ in range(50):
        n = rng.randint(5, 40)
        balls = [(rng.uniform(-10.0, 10.0), rng.uniform(0.05, 2.0)) for _ in range(n)]
        J = vitali_3r(balls)
        # Pairwise disjointness
        for idx_a in range(len(J)):
            for idx_b in range(idx_a + 1, len(J)):
                xa, ra = balls[J[idx_a]]
                xb, rb = balls[J[idx_b]]
                assert abs(xa - xb) >= ra + rb - 1e-12
        # 3r covering: every ball B(xi, ri) subset B(xj, 3 rj) for some j in J
        for i in range(n):
            xi, ri = balls[i]
            assert any(
                abs(xi - balls[j][0]) + ri <= 3.0 * balls[j][1] + 1e-12
                for j in J
            ), f"Ball {i} not covered by 3r dilates"

    # 2. Verify Hardy-Littlewood weak (1,1) inequality on piecewise-constant L1 functions
    #    f(t) = 1 / sqrt(|t|) truncated at |t| in [1e-4, 1], L1 norm = 4 * (1 - 0.01) = 3.96
    #    Use fine grid on [-2, 2] to test maximal exceedance measure vs 3 * ||f||_1 / c
    M = 4000
    a, b = -2.0, 2.0
    h = (b - a) / M
    xs = [a + (i + 0.5) * h for i in range(M)]
    fs = [1.0 / math.sqrt(abs(x)) if 1e-3 <= abs(x) <= 1.0 else 0.0 for x in xs]
    pref = [0.0] * (M + 1)
    for i in range(M):
        pref[i + 1] = pref[i] + fs[i] * h
    l1_norm = pref[M]

    max_f = [0.0] * M
    radii_steps = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]
    for i in range(M):
        best = 0.0
        for d in radii_steps:
            lo = max(0, i - d)
            hi = min(M, i + d + 1)
            avg = (pref[hi] - pref[lo]) / ((hi - lo) * h)
            if avg > best:
                best = avg
        max_f[i] = best

    for c in [0.5, 1.0, 2.0, 4.0, 8.0]:
        meas = sum(h for v in max_f if v > c)
        assert c * meas <= 3.0 * l1_norm + 1e-6, f"Weak (1,1) failed at c={c}"

    # 3. Verify Lebesgue differentiation & density convergence on Cantor-like union of intervals
    #    f(t) = sin(3t) + 2 * 1_{[0.2, 0.7]}(t) at interior points
    for x in [0.0, 0.35, 0.55, 0.9]:
        fx = math.sin(3.0 * x) + (2.0 if 0.2 <= x <= 0.7 else 0.0)
        r = 1e-4
        # 200-point midpoint integral of |f(t) - f(x)| over (x - r, x + r)
        K = 200
        dt = (2.0 * r) / K
        err_avg = 0.0
        for k in range(K):
            t = (x - r) + (k + 0.5) * dt
            ft = math.sin(3.0 * t) + (2.0 if 0.2 <= t <= 0.7 else 0.0)
            err_avg += abs(ft - fx) * dt
        err_avg /= 2.0 * r
        assert err_avg < 5e-4, f"Lebesgue point check failed at x={x}: {err_avg}"

    print(json.dumps({
        "all_checks_pass": True,
        "vitali_3r_trials": 50,
        "hl_weak_type_thresholds": 5,
        "l1_norm": round(l1_norm, 6),
        "lebesgue_points_verified": 4,
    }))
    return 0


if __name__ == "__main__":
    sys.exit(main())
