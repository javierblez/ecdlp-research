#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7595 Lagarias lattice determinant/membership/bound."""
from fractions import Fraction
import itertools
import json


def det_int(mat):
    """Exact integer determinant by Bareiss fraction-free elimination."""
    n = len(mat)
    a = [row[:] for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            for r in range(k + 1, n):
                if a[r][k] != 0:
                    a[k], a[r] = a[r], a[k]
                    sign = -sign
                    break
        pivot = a[k][k]
        if pivot == 0:
            return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * pivot - a[i][k] * a[k][j]) // prev
            a[i][k] = 0
        prev = pivot
    return sign * a[n - 1][n - 1]


def basis_matrix(m, p, v):
    n = m + 1
    B = [[0] * n for _ in range(n)]
    B[0][0] = 1
    for j in range(m):
        B[0][j + 1] = v[j]
    for j in range(m):
        B[j + 1][j + 1] = p
    return B


def in_lattice_by_coeffs(c, B):
    n = len(B)
    return [sum(c[i] * B[i][j] for i in range(n)) for j in range(n)]


def membership_condition(u, p, v):
    return all((u[j + 1] - u[0] * v[j]) % p == 0 for j in range(len(v)))


def main():
    violations = 0
    det_cases = 0
    member_forward = 0
    member_reverse = 0
    bound_checks = 0
    approx_checks = 0

    cases = [
        (0, 3, []),
        (1, 5, [2]),
        (2, 5, [1, 3]),
        (2, 7, [-2, 5]),
        (3, 3, [1, -1, 2]),
    ]
    for m, p, v in cases:
        B = basis_matrix(m, p, v)
        if det_int(B) != p ** m:
            violations += 1
        det_cases += 1

        # Forward: integer combinations of rows satisfy the modular condition.
        for c in itertools.product(range(-2, 3), repeat=m + 1):
            u = in_lattice_by_coeffs(c, B)
            member_forward += 1
            if not membership_condition(u, p, v):
                violations += 1

        # Reverse: for all u satisfying the condition in a small box, build c.
        if m <= 2 and p <= 5:
            for u in itertools.product(range(-3, 4), repeat=m + 1):
                if membership_condition(u, p, v):
                    c = [u[0]] + [(u[j + 1] - u[0] * v[j]) // p for j in range(m)]
                    reconstructed = in_lattice_by_coeffs(c, B)
                    member_reverse += 1
                    if reconstructed != list(u):
                        violations += 1

        # Non-degeneracy and approximation on all lattice vectors with sum sq < p^2.
        limit = p - 1
        for u in itertools.product(range(-limit, limit + 1), repeat=m + 1):
            if all(x == 0 for x in u):
                continue
            if sum(x * x for x in u) >= p * p:
                continue
            if not membership_condition(u, p, v):
                continue
            bound_checks += 1
            if not (0 < abs(u[0]) < p):
                violations += 1
            for j in range(m):
                # Integer form of |u0 * (v_j / p) - a_j| < 1.
                k = (u[j + 1] - u[0] * v[j]) // p
                a = -k
                if abs(Fraction(u[0] * v[j], p) - a) >= 1:
                    violations += 1
                approx_checks += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "determinant_cases": det_cases,
        "membership_forward_checks": member_forward,
        "membership_reverse_checks": member_reverse,
        "nondegeneracy_box_checks": bound_checks,
        "approximation_checks": approx_checks,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
