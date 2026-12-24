#!/usr/bin/env python3
"""T-7735 pure-stdlib deterministic verifier for imaginary quadratic order norm
identity and exact minimum non-scalar degree ceil(|Delta|/4).

Enumerates thousands of negative discriminants Delta = 4*k + tau < 0 (tau in {0,1})
and integer coefficient pairs (a, b), checking:
1. Exact identity 4*N(a,b) = (2*a + tau*b)^2 + b^2*(-Delta),
2. Integrality (tau - Delta) % 4 == 0 and (tau - Delta)//4 == -k,
3. Lower bound 4*N(a,b) >= |Delta| and N(a,b) >= ceil(|Delta|/4) = -k for b != 0,
4. Attainment at (0, 1) and exact minimizer counts (2 for tau=0, 4 for tau=1),
5. Degree barrier |Delta| > 4*B => N(a,b) > B for all b != 0,
6. Boundary cases Delta in {-3, -4, -7, -8, -11} and norm multiplicativity.
Scope: abstract imaginary quadratic orders; no curve-specific or o(sqrt(r)) claim.
"""

import json


def order_norm(k, tau, a, b):
    return a * a + tau * a * b + (-k) * b * b


def order_mul(k, tau, a1, b1, a2, b2):
    return (a1 * a2 + k * b1 * b2, a1 * b2 + b1 * a2 + tau * b1 * b2)


def verify_all():
    violations = 0
    discriminants_checked = 0
    pair_checks = 0
    nonscalar_bound_checks = 0
    attainment_checks = 0
    minimizer_set_checks = 0
    barrier_checks = 0
    multiplicativity_checks = 0

    # (A) Enumerate 2,000 negative discriminants: k in [-1000, -1], tau in {0, 1}
    #     covering Delta in [-4000, -3]
    for k in range(-1000, 0):
        for tau in (0, 1):
            Delta = 4 * k + tau
            discriminants_checked += 1
            if not (Delta < 0 and (tau - Delta) % 4 == 0 and (tau - Delta) // 4 == -k):
                violations += 1
            ceil_val = (-Delta + 3) // 4
            if ceil_val != -k:
                violations += 1

            # Attainment at (0, 1)
            attainment_checks += 1
            if order_norm(k, tau, 0, 1) != ceil_val:
                violations += 1

            # Check coefficient grid a in [-5, 5], b in [-4, 4] (99 pairs per discriminant -> 198,000 pairs)
            minimizers = []
            for a in range(-5, 6):
                for b in range(-4, 5):
                    pair_checks += 1
                    N = order_norm(k, tau, a, b)
                    if 4 * N != (2 * a + tau * b) ** 2 + b * b * (-Delta):
                        violations += 1
                    if N < 0 or ((N == 0) != (a == 0 and b == 0)):
                        violations += 1
                    if b != 0:
                        nonscalar_bound_checks += 1
                        if 4 * N < -Delta or N < ceil_val:
                            violations += 1
                        if N == ceil_val:
                            minimizers.append((a, b))

            # Exact minimizer set check
            minimizer_set_checks += 1
            expected_min = (
                {(0, 1), (0, -1)}
                if tau == 0
                else {(0, 1), (-1, 1), (0, -1), (1, -1)}
            )
            if set(minimizers) != expected_min:
                violations += 1

            # Barrier check: B = (-Delta - 1) // 4 satisfies 4*B < |Delta|
            B = (-Delta - 1) // 4
            if 4 * B < -Delta:
                barrier_checks += 1
                if not (order_norm(k, tau, 0, 1) > B):
                    violations += 1

    # (B) Dedicated boundary cases Delta in {-3, -4, -7, -8, -11} with wide box a,b in [-15, 15]
    boundary_specs = [(-1, 1, -3, 1, 4), (-1, 0, -4, 1, 2), (-2, 1, -7, 2, 4), (-2, 0, -8, 2, 2), (-3, 1, -11, 3, 4)]
    boundary_ok = True
    for k, tau, expected_delta, expected_min_deg, expected_count in boundary_specs:
        Delta = 4 * k + tau
        if Delta != expected_delta:
            boundary_ok = False
            violations += 1
        mins = []
        for a in range(-15, 16):
            for b in range(-15, 16):
                if b == 0:
                    continue
                N = order_norm(k, tau, a, b)
                if N < expected_min_deg:
                    boundary_ok = False
                    violations += 1
                if N == expected_min_deg:
                    mins.append((a, b))
        if len(mins) != expected_count:
            boundary_ok = False
            violations += 1

    # (C) Norm multiplicativity checks
    for k in (-1, -2, -3, -7, -19, -43):
        for tau in (0, 1):
            for a1 in (-3, -1, 0, 2):
                for b1 in (-2, 1, 3):
                    for a2 in (-2, 1, 4):
                        for b2 in (-1, 2):
                            multiplicativity_checks += 1
                            p1, p2 = order_mul(k, tau, a1, b1, a2, b2)
                            if order_norm(k, tau, p1, p2) != order_norm(k, tau, a1, b1) * order_norm(k, tau, a2, b2):
                                violations += 1

    result = {
        "ok": violations == 0 and boundary_ok and discriminants_checked == 2000,
        "violations": violations,
        "discriminants_checked": discriminants_checked,
        "pair_checks": pair_checks,
        "nonscalar_bound_checks": nonscalar_bound_checks,
        "attainment_checks": attainment_checks,
        "minimizer_set_checks": minimizer_set_checks,
        "barrier_checks": barrier_checks,
        "boundary_cases_checked": len(boundary_specs),
        "boundary_cases_ok": boundary_ok,
        "multiplicativity_checks": multiplicativity_checks,
        "abstract_order_scope_only": True,
        "no_sub_sqrt_ecdlp_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    verify_all()
