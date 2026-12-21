#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Bessel's Inequality, Parseval's Identity, & Wallis Product."""
import json
import math


def main():
    # 1. Discrete Fourier / Hadamard orthonormal basis in R^8 -> Parseval & Bessel
    n = 8
    basis = []
    for k in range(n):
        row = []
        for j in range(n):
            val = 1.0 if ((k & j).bit_count() % 2 == 0) else -1.0
            row.append(val / math.sqrt(n))
        basis.append(row)
    # Verify orthonormality
    for i in range(n):
        for j in range(n):
            ip = sum(basis[i][m] * basis[j][m] for m in range(n))
            assert abs(ip - (1.0 if i == j else 0.0)) < 1e-12
    x = [1.5, -2.0, 0.5, 3.0, -1.0, 2.5, -0.5, 4.0]
    y = [-1.0, 0.5, 2.0, -1.5, 3.5, 0.0, 1.0, -2.0]
    nx2 = sum(v * v for v in x)
    coeffs_x = [sum(basis[i][m] * x[m] for m in range(n)) for i in range(n)]
    coeffs_y = [sum(basis[i][m] * y[m] for m in range(n)) for i in range(n)]
    # Parseval full sum
    assert abs(sum(c * c for c in coeffs_x) - nx2) < 1e-11
    assert abs(sum(cx * cy for cx, cy in zip(coeffs_x, coeffs_y)) - sum(a * b for a, b in zip(x, y))) < 1e-11
    # Bessel partial sums and exact residual identity
    bessel_checks = 0
    for s in range(1, n + 1):
        partial_sq = sum(coeffs_x[i] ** 2 for i in range(s))
        assert partial_sq <= nx2 + 1e-12
        proj = [sum(coeffs_x[i] * basis[i][m] for i in range(s)) for m in range(n)]
        res_sq = sum((x[m] - proj[m]) ** 2 for m in range(n))
        assert abs(res_sq - (nx2 - partial_sq)) < 1e-11
        bessel_checks += 1
    # 2. Wallis infinite product converging to pi / 2 + exact Wallis integral recurrence
    prod = 1.0
    for i in range(5000):
        num = 2.0 * i + 2.0
        prod *= (num / (num - 1.0)) * (num / (num + 1.0))
    err_wallis = abs(prod - math.pi / 2.0)
    assert err_wallis < 1e-4
    # Exact Simpson check of I_{n+2} = ((n+1)/(n+2)) * I_n on [0, pi]
    def simpson_sin_pow(p, steps=1000):
        h = math.pi / steps
        s = 0.0
        for k in range(steps + 1):
            w = 1 if (k == 0 or k == steps) else (4 if k % 2 == 1 else 2)
            s += w * (math.sin(k * h) ** p)
        return s * h / 3.0

    rec_checks = 0
    for p in range(0, 10):
        lhs = simpson_sin_pow(p + 2)
        rhs = ((p + 1) / (p + 2)) * simpson_sin_pow(p)
        assert abs(lhs - rhs) < 1e-9
        rec_checks += 1
    out = {
        "bessel_partial_checks": bessel_checks,
        "parseval_verified": True,
        "wallis_5000_err_lt_1e4": err_wallis < 1e-4,
        "wallis_recurrence_checks": rec_checks,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
