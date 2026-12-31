#!/usr/bin/env python3
"""Deterministic pure-stdlib checks for ECDLP.R1118.H2 inequalities and harmonic scaling."""
import json
import math


def check_h2_cases():
    """Exhaustively test the four H2 clauses on bounded natural-number data."""
    tested = 0
    for M in range(1, 13):
        for r in range(1, 13):
            for S in range(M, M + 6):
                # Wall satisfying Wall^2 >= M*r; use ceil(sqrt(M*r)) plus slack.
                base = math.isqrt(M * r)
                if base * base < M * r:
                    base += 1
                for wall in range(base, base + 4):
                    for Wtot in range(wall + S, wall + S + 4):
                        for Wavg in range((wall + M - 1) // M, (wall + M - 1) // M + 4):
                            assert wall * wall >= M * r
                            assert S >= M
                            assert Wtot >= wall + S
                            assert M * Wavg >= wall
                            assert wall * wall >= r                        # (a)
                            assert Wtot * Wtot >= M * r + M * M            # (b)
                            assert Wtot * Wtot >= r + 1                    # (c)
                            assert M * Wavg * Wavg >= r                    # (d)
                            tested += 1
    return tested


def harmonic_scaling_checks():
    """Check sum_{k=1}^M sqrt(r/k) is Theta(sqrt(M*r))."""
    rows = []
    for r in (101, 10007, 1000003):
        for M in (10, 100, 1000, 10000):
            H = sum(math.sqrt(r / k) for k in range(1, M + 1))
            scale = math.sqrt(M * r)
            ratio = H / scale
            # Asymptotically H / sqrt(M*r) -> 2 (Euler-Maclaurin constant zeta(1/2)).
            # For every M >= 10 and r >= 1 the ratio is strictly between 1.2 and 2.1.
            assert 1.2 < ratio < 2.1, (r, M, ratio)
            # Harmonic total-work lower bound: W_all(M) >= sum stages floor.
            rows.append({
                "r": r,
                "M": M,
                "ratio_H_over_sqrt_Mr": round(ratio, 6),
            })
    return rows


def main():
    tested = check_h2_cases()
    scaling = harmonic_scaling_checks()
    # Verify monotone growth in M of total work Theta(sqrt(M*r)) at fixed r.
    r = 10007
    prev_scale = 0.0
    for M in (1, 4, 16, 64, 256):
        ideal = 2.0 * math.sqrt(M * r) + M  # sqrt(M r) search + M storage
        assert ideal > prev_scale
        prev_scale = ideal
    result = {
        "ok": True,
        "h2_cases_tested": tested,
        "scaling_samples": len(scaling),
        "scaling_ratio_min": min(x["ratio_H_over_sqrt_Mr"] for x in scaling),
        "scaling_ratio_max": max(x["ratio_H_over_sqrt_Mr"] for x in scaling),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
