#!/usr/bin/env python3
"""T-7718 pure-stdlib deterministic verifier for ECDLP.R981.H2.

Checks exact integer inequality S^2 <= q*M*F + q*M*S and rational
probability inequality acc*(acc/q - 1/h) <= frk over q in {1,2,4,8,16,32}
on uniform, slot-skewed, prefix-skewed, and boundary profiles.
"""
from fractions import Fraction
import json


def total_acc(a_slot):
    return sum(a_slot)


def fork_pairs(a_slot):
    return sum(v * (v - 1) for v in a_slot)


def make_profiles(q, M, h):
    profiles = {}
    # uniform: constant accepting count across all slots and tapes
    c_uniform = h
    profiles["uniform_full"] = [[c_uniform for _ in range(M)] for _ in range(q)]
    c_mid = h // 2
    profiles["uniform_mid"] = [[c_mid for _ in range(M)] for _ in range(q)]

    # slot-skewed: constant within each slot, strongly varying across slots
    profiles["slot_skewed"] = [
        [((i * 3 + 1) % (h + 1)) for _ in range(M)] for i in range(q)
    ]

    # prefix-skewed: within each slot a prefix of tapes accepts h challenges
    profiles["prefix_skewed"] = [
        [h if x < ((i * (M + 1)) // (q + 1)) else 0 for x in range(M)]
        for i in range(q)
    ]

    # boundary: zero, one saturated slot/tape, near-constant boundary
    zero = [[0 for _ in range(M)] for _ in range(q)]
    profiles["boundary_zero"] = zero
    one = [[0 for _ in range(M)] for _ in range(q)]
    one[0][0] = h
    profiles["boundary_single"] = one
    deck = [[h if (i == 0 or (i == q - 1 and x == M - 1)) else 0 for x in range(M)]
            for i in range(q)]
    profiles["boundary_deck"] = deck
    return profiles


def main():
    q_values = [1, 2, 4, 8, 16, 32]
    M_values = [1, 2, 3, 4, 7]
    h_values = [1, 2, 3, 5, 8]
    integer_checks = 0
    rational_checks = 0
    violations = 0
    profiles_checked = 0
    cells_checked = 0
    profile_names = set()
    max_S = 0
    max_F = 0
    for q in q_values:
        for M in M_values:
            for h in h_values:
                profiles = make_profiles(q, M, h)
                for name, rows in profiles.items():
                    profile_names.add(name)
                    profiles_checked += 1
                    cells_checked += 1
                    S = sum(total_acc(row) for row in rows)
                    F = sum(fork_pairs(row) for row in rows)
                    max_S = max(max_S, S)
                    max_F = max(max_F, F)
                    # Exact integer inequality
                    integer_checks += 1
                    lhs_int = S * S
                    rhs_int = q * M * F + q * M * S
                    if lhs_int > rhs_int:
                        violations += 1
                    # Per-slot H1 bounds too
                    for row in rows:
                        s_i = total_acc(row)
                        f_i = fork_pairs(row)
                        integer_checks += 1
                        if s_i * s_i > M * f_i + M * s_i:
                            violations += 1
                    # Exact rational probability inequality
                    rational_checks += 1
                    acc = Fraction(S, M * h)
                    frk = Fraction(F, M * h * h)
                    lhs_rat = acc * (acc / q - Fraction(1, h))
                    if lhs_rat > frk:
                        violations += 1
                    # Exact intersection with multiplied integer form
                    if lhs_rat * (M * h * h) != Fraction(S * S, q * M) - S:
                        violations += 1
    out = {
        "ok": violations == 0 and profiles_checked > 0 and rational_checks > 0,
        "violations": violations,
        "q_values_checked": len(q_values),
        "profile_families": len(profile_names),
        "profiles_checked": profiles_checked,
        "cells_checked": cells_checked,
        "integer_checks": integer_checks,
        "rational_checks": rational_checks,
        "max_S": max_S,
        "max_F": max_F,
        "signature_forking_model_only": True,
        "no_o_sqrt_r_ecdlp_claim": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
