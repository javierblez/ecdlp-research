#!/usr/bin/env python3
"""Pure-stdlib deterministic calibration for ECDLP.R985.H3.

Checks the central-binomial lower bound, the exact finite-variance identity and
Chebyshev tail bound (by exhaustive subset enumeration for small n), and sweeps
low Hamming weights w in [2..n/2] across n in {16,24,32,64,128} with the
Stinson cyclic-window MITM table-work model m*C(m, ceil(w/2)), m=n/2, compared
against sqrt(2^n).  Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import math


def main():
    violations = 0

    # 1. Central-binomial lower bound for k=0..64 and exact central work bound.
    central_checks = 0
    for k in range(0, 65):
        central_checks += 1
        if 2 ** (2 * k) > (2 * k + 1) * math.comb(2 * k, k):
            violations += 1

    # 2. Exact finite variance and Chebyshev tail via exhaustive subsets for n=0..16.
    empirical_subsets = 0
    variance_checks = 0
    tail_checks = 0
    for n in range(0, 17):
        weight_counts = [0] * (n + 1)
        for mask in range(1 << n):
            w = mask.bit_count()
            weight_counts[w] += 1
            empirical_subsets += 1
        variance_sum = sum(cnt * (2 * w - n) ** 2 for w, cnt in enumerate(weight_counts))
        variance_checks += 1
        if variance_sum != n * (1 << n):
            violations += 1
        for d in range(0, n + 1):
            tail_count = sum(cnt for w, cnt in enumerate(weight_counts)
                             if d <= abs(2 * w - n))
            tail_checks += 1
            if d * d * tail_count > n * (1 << n):
                violations += 1

    # 3. Weight sweep and crossover against sqrt(2^n).
    n_values = [16, 24, 32, 64, 128]
    sweep_cases = 0
    sub_sqrt_cases = 0
    wall_cases = 0
    crossover_count = 0
    crossover_weights = {}
    for n in n_values:
        m = n // 2
        threshold_sq = 1 << n  # compare work^2 with 2^n
        first_wall_w = None
        for w in range(2, m + 1):
            t = (w + 1) // 2  # balanced half-window weight estimate
            if t > m:
                t = m
            work = m * math.comb(m, t)
            sweep_cases += 1
            if work * work < threshold_sq:
                sub_sqrt_cases += 1
            else:
                wall_cases += 1
                if first_wall_w is None:
                    first_wall_w = w
        if first_wall_w is None:
            violations += 1
            crossover_weights[n] = -1
        else:
            crossover_count += 1
            crossover_weights[n] = first_wall_w

    out = {
        "ok": violations == 0,
        "violations": violations,
        "central_binom_bound_checks": central_checks,
        "empirical_subsets_enumerated": empirical_subsets,
        "empirical_variance_checks": variance_checks,
        "empirical_chebyshev_tail_checks": tail_checks,
        "weight_sweep_n_values": len(n_values),
        "weight_sweep_cases": sweep_cases,
        "sub_sqrt_cases": sub_sqrt_cases,
        "central_wall_cases": wall_cases,
        "crossover_count": crossover_count,
        "crossover_weight_n16": crossover_weights[16],
        "crossover_weight_n24": crossover_weights[24],
        "crossover_weight_n32": crossover_weights[32],
        "crossover_weight_n64": crossover_weights[64],
        "crossover_weight_n128": crossover_weights[128],
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_claim": True,
    }
    print("T-7832 H3 calibration: central-binomial/variance/Chebyshev and weight sweep.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
