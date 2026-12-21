#!/usr/bin/env python3
"""Independent numerical verification of Picard-Lindelof Global ODE Existence/Uniqueness
(1890/1894), factorial Picard contraction bounds, and Gronwall stability inequality (1919)."""

import json
import math


def trapezoid_integrate(vals, dt):
    out = [0.0] * len(vals)
    for i in range(len(vals) - 1):
        out[i + 1] = out[i] + 0.5 * dt * (vals[i] + vals[i + 1])
    return out


def run_picard(f, t0, y0, T, n_grid, n_iter):
    dt = T / n_grid
    ts = [t0 + i * dt for i in range(n_grid + 1)]
    y = [y0] * (n_grid + 1)
    diffs = []
    for _ in range(n_iter):
        fvals = [f(ts[i], y[i]) for i in range(n_grid + 1)]
        integ = trapezoid_integrate(fvals, dt)
        y_next = [y0 + integ[i] for i in range(n_grid + 1)]
        diffs.append(max(abs(y_next[i] - y[i]) for i in range(n_grid + 1)))
        y = y_next
    return ts, y, diffs


def main():
    # Test 1: Linear growth y' = 2y, y(0) = 1 on [0, 1.5] (note L*T = 3 > 1, testing global factorial convergence!)
    ts1, y1, diffs1 = run_picard(lambda t, y: 2.0 * y, 0.0, 1.0, 1.5, 1500, 22)
    err1 = max(abs(y1[i] - math.exp(2.0 * ts1[i])) for i in range(len(ts1)))
    assert err1 < 5e-5
    # Verify exact factorial contraction bound M * L^n * T^(n+1) / (n+1)! with M=2, L=2, T=1.5
    for n, d in enumerate(diffs1[:12]):
        bound = 2.0 * (2.0 ** n) * (1.5 ** (n + 1)) / math.factorial(n + 1)
        assert d <= bound + 1e-5

    # Test 2: Non-autonomous Lipschitz ODE y' = cos(t) - y, y(0) = 0 on [0, 2.0]
    # Exact solution: y(t) = 0.5 * (sin(t) + cos(t) - exp(-t))
    ts2, y2, _ = run_picard(lambda t, y: math.cos(t) - y, 0.0, 0.0, 2.0, 1000, 20)
    err2 = max(
        abs(y2[i] - 0.5 * (math.sin(ts2[i]) + math.cos(ts2[i]) - math.exp(-ts2[i])))
        for i in range(len(ts2))
    )
    assert err2 < 5e-5

    # Test 3: Nonlinear globally Lipschitz ODE y' = sin(y) + t, L = 1 on [0, 2.0]
    # Verify Gronwall continuous dependence |y_a(t) - y_b(t)| <= |y_a(0) - y_b(0)| * exp(L * t)!
    ts3a, y3a, _ = run_picard(lambda t, y: math.sin(y) + t, 0.0, 0.5, 2.0, 400, 18)
    ts3b, y3b, _ = run_picard(lambda t, y: math.sin(y) + t, 0.0, 0.8, 2.0, 400, 18)
    max_gronwall_ratio = 0.0
    for i in range(len(ts3a)):
        gap = abs(y3a[i] - y3b[i])
        bound = 0.3 * math.exp(1.0 * ts3a[i])
        assert gap <= bound + 1e-9
        max_gronwall_ratio = max(max_gronwall_ratio, gap / bound)

    out = {
        "theorem": "Picard-Lindelof (1890/1894) & Gronwall's Inequality (1919)",
        "odes_verified": 3,
        "global_LT_exceeds_one_err": round(err1, 7),
        "non_autonomous_err": round(err2, 7),
        "picard_final_step_diff": round(diffs1[-1], 12),
        "max_gronwall_stability_ratio": round(max_gronwall_ratio, 6),
        "all_checks_pass": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
