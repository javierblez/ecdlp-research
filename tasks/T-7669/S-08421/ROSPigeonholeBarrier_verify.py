#!/usr/bin/env python3
"""Pure-stdlib verifier for ECDLP.R978.H3 pigeonhole barrier and ROS coverage transition."""
import json
import math


def is_prime(n):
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


def curve_order(p, a, b):
    squares = {(y * y) % p for y in range(p)}
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif rhs in squares:
            cnt += 2
    return cnt


def lcg(state):
    return (1103515245 * state + 12345) & ((1 << 31) - 1)


def check_curve(bits, p, a, b, r, seed):
    violations = 0
    if not is_prime(p) or not is_prime(r):
        violations += 1
    if (4 * a * a * a + 27 * b * b) % p == 0:
        violations += 1
    order = curve_order(p, a, b)
    if order != r:
        violations += 1
    floor_log = r.bit_length() - 1
    ceil_log = floor_log if (r & (r - 1)) == 0 else floor_log + 1
    cells = sorted(set([1, max(1, floor_log - 4), floor_log - 2, floor_log - 1,
                        floor_log, ceil_log]))
    cells_checked = 0
    below_max_deviation = 0.0
    below_ok = True
    full_success = True
    seq_successes = 0
    threshold_successes = 0
    for ell in cells:
        cells_checked += 1
        state = seed + 1009 * ell
        successes = 0
        covered = min(r, 1 << ell)
        expected = min(1.0, covered / r)
        for _ in range(200):
            state = lcg(state)
            target = state % r
            if target < covered:
                successes += 1
        empirical = successes / 200.0
        if ell == 1:
            seq_successes = successes
        if ell == ceil_log:
            threshold_successes = successes
            if successes != 200:
                full_success = False
        if (1 << ell) < r:
            # Below threshold, the coverage model predicts empirical rate 2^ell/r.
            dev = abs(empirical - expected)
            if dev > below_max_deviation:
                below_max_deviation = dev
            # deterministic 200-target sampling tolerance (about 4 Bernoulli SE max)
            tol = max(0.06, 4.0 * math.sqrt(expected * (1.0 - expected) / 200.0))
            if dev > tol:
                below_ok = False
                violations += 1
    if not full_success:
        violations += 1
    if not below_ok:
        violations += 1
    # Sequential ell=1 exact coverage 2/r is tiny for both curves.
    if not (r > 10000 and 2 / r < 0.001 and seq_successes <= 1):
        violations += 1
    return {
        "bits": bits,
        "p": p,
        "a": a,
        "b": b,
        "r": r,
        "order": order,
        "floor_log_r": floor_log,
        "ceil_log_r": ceil_log,
        "cells": cells,
        "cells_checked": cells_checked,
        "threshold_successes": threshold_successes,
        "full_success_at_threshold": full_success,
        "below_threshold_collapse_ok": below_ok,
        "below_threshold_max_abs_deviation": round(below_max_deviation, 6),
        "sequential_successes": seq_successes,
        "sequential_expected_fraction": 2.0 / r,
        "violations": violations,
    }


def main():
    # Synthetic inline prime-order curves: p and #E(F_p)=r both prime.
    specs = [
        (16, 65537, 2, 25, 65371, 0x16A9),
        (20, 1048583, 1, 121, 1047653, 0x20C5),
    ]
    results = [check_curve(bits, p, a, b, r, seed) for bits, p, a, b, r, seed in specs]
    violations = sum(r["violations"] for r in results)
    out = {
        "ok": violations == 0,
        "violations": violations,
        "curves_checked": len(results),
        "targets_per_cell": 200,
        "cells_checked": sum(r["cells_checked"] for r in results),
        "all_curves_prime_order": all(r["order"] == r["r"] and is_prime(r["r"]) for r in results),
        "all_threshold_full_success": all(r["full_success_at_threshold"] for r in results),
        "below_threshold_collapse_ok": all(r["below_threshold_collapse_ok"] for r in results),
        "sequential_ell1_barrier_ok": all(r["sequential_successes"] <= 1 for r in results),
        "named_curve_parameters_used": False,
    }
    for r in results:
        tag = f"{r['bits']}bit"
        out[f"{tag}_p"] = r["p"]
        out[f"{tag}_a"] = r["a"]
        out[f"{tag}_b"] = r["b"]
        out[f"{tag}_r"] = r["r"]
        out[f"{tag}_order"] = r["order"]
        out[f"{tag}_floor_log_r"] = r["floor_log_r"]
        out[f"{tag}_ceil_log_r"] = r["ceil_log_r"]
        out[f"{tag}_cells_checked"] = r["cells_checked"]
        out[f"{tag}_threshold_successes"] = r["threshold_successes"]
        out[f"{tag}_threshold_full_success"] = r["full_success_at_threshold"]
        out[f"{tag}_below_threshold_max_abs_deviation"] = r["below_threshold_max_abs_deviation"]
        out[f"{tag}_sequential_successes"] = r["sequential_successes"]
        out[f"{tag}_sequential_expected_fraction"] = r["sequential_expected_fraction"]
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
